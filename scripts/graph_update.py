#!/usr/bin/env python3
"""scripts/graph_update.py — bring dag/graph.jsonl and dag/routes.jsonl up to date with the Lean files on disk.

Tom 2026-12-23: "there has to be fucking easier we already have a dag"; 2026-12-29: "i'm concerned we havne't been updateding the
dag and state here properly". The full run (scripts/graph.lean, scripts/routes.lean) needs every module of `Vendor` to import
together and walks Mathlib once per door, so nobody ran it after 23 December and the map stood still. This script reads only the
modules that are new or changed since they were last read, in batches, and takes everything about reachability from the edges:
  - a module is read again when its source differs from the one recorded in dag/graph_modules.tsv (module, git blob id, rows);
  - scripts/graph_part.lean reads a batch: for each theorem its edges, whether it uses `sorry`, whether it is a door or an
    equivalence with the Riemann hypothesis, its hypotheses and its conclusion;
  - modules that cannot be imported together (two declarations of one name) are split into separate batches;
  - scripts/graph_ports.lean reads the edges between the port theorems (Ports/) that this workspace uses directly;
  - used_by_doors, live and reaches_open are the closure of the edges (checked 2026-12-29 against the full run of 2026-12-23:
    the same on all 23,800 rows).
Usage (repository root, after the day's modules are compiled):
  /usr/bin/python3 scripts/graph_update.py             read what changed, merge, write the two files and the ledger
  /usr/bin/python3 scripts/graph_update.py --check     read nothing: list the modules with theorems the map does not have, and the
                                                       folders since 23 December that dag/STATE.md never names; exit 1 if any
  options: --all (read every module again), --only PREFIX (modules under this name), --committed (leave out files git does not know,
           which are another session's work in progress), --jobs N (Lean processes at once, default 2)
Then: /usr/bin/python3 scripts/routes.py && /usr/bin/python3 scripts/viewer.py && /usr/bin/python3 scripts/viewer_nav.py
Each Lean process runs inside scripts/memguard.sh. A run that is stopped keeps its finished batches (.lake/graph_part/)."""
import argparse, collections, concurrent.futures as cf, glob, hashlib, json, os, re, shutil, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
GRAPH, ROUTES, LEDGER = 'dag/graph.jsonl', 'dag/routes.jsonl', 'dag/graph_modules.tsv'
WORK = '.lake/graph_part'
LIB = '.lake/build/lib/lean/'
HOLE = 'Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core'
RULES = '2026-12-29'      # change it when scripts/graph_part.lean reads something else, so that kept batches are read again
THM = re.compile(r'\b(?:theorem|lemma)\b')
MORE = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*(?:instance|structure|class)\b', re.M)   # Lean makes statements of these too (a field that is a proof)


def blob(path):
    b = open(path, 'rb').read()
    return hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()


def rows_of(path):
    if not os.path.exists(path):
        return []
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def modules():
    """Every module of Theorems/ and Vendor/Whole/ whose source makes a statement: name -> (blob id, theorems written, compiled).
    The files that only print axioms (Axioms.lean, Axioms/) make none."""
    out = {}
    for f in sorted(glob.glob('Theorems/*.lean') + glob.glob('Vendor/Whole/**/*.lean', recursive=True)):
        if re.search(r'/Axioms(/|\w*\.lean$)', f):
            continue
        s = open(f, encoding='utf-8', errors='replace').read()
        n = len(THM.findall(s)) or len(MORE.findall(s))
        if n:
            m = f[:-5].replace('/', '.')
            out[m] = (blob(f), n, os.path.exists(LIB + f[:-5] + '.olean'))
    return out


def ledger():
    if not os.path.exists(LEDGER):
        return {}
    return {c[0]: c[1] for c in (l.rstrip('\n').split('\t') for l in open(LEDGER) if not l.startswith('#')) if len(c) >= 2}


def run_lean(tag, template, imports, targets, known, env0):
    d = os.path.join(WORK, tag)
    os.makedirs(d, exist_ok=True)
    src, tf, out = d + '/part.lean', d + '/targets.txt', d + '/out.jsonl'
    open(src, 'w').write(open(template, encoding='utf-8').read().replace('--IMPORTS--', '\n'.join('import ' + m for m in imports)))
    open(tf, 'w').write('\n'.join(targets) + '\n')
    env = dict(env0, GRAPH_TARGETS=tf, GRAPH_KNOWN=known, GRAPH_OUT=out + '.tmp')
    t = time.time()
    p = subprocess.run(['sh', 'scripts/memguard.sh', '1500', '0', '3600', 'lean', '--tstack=400000', src], env=env,
                       stdin=subprocess.DEVNULL, capture_output=True, text=True)
    log = p.stdout + p.stderr
    open(d + '/log', 'w').write(log)
    ok = p.returncode == 0 and 'error' not in log and os.path.exists(out + '.tmp')
    if ok:
        os.replace(out + '.tmp', out)
    return ok, log, time.time() - t, out


def read_batches(todo, mods, known, env0, jobs):
    """Read the modules `todo`; returns rows, port theorems (name -> module), modules read, failures (module -> message)."""
    rows, ports, done, bad = [], {}, {}, {}
    groups = collections.OrderedDict()
    for m in todo:
        groups.setdefault('.'.join(m.split('.')[:4 if m.startswith('Vendor') else 1]), []).append(m)
    batches, cur, w = [], [], 0
    for g in groups.values():
        for m in g:
            k = mods[m][1] + 4
            if cur and (w + k > 2500 or len(cur) >= 400):
                batches.append(cur); cur, w = [], 0
            cur.append(m); w += k
    if cur:
        batches.append(cur)
    print(f'{len(todo)} modules in {len(batches)} batches, {jobs} at a time', flush=True)

    def take(out):
        for r in rows_of(out):
            if 'port' in r:
                ports[r['port']] = r['module']
            else:
                rows.append(r)

    def one(b, hole=True):
        key = hashlib.sha1('\n'.join([RULES] + [m + mods[m][0] for m in b]).encode()).hexdigest()[:16]
        out = os.path.join(WORK, key, 'out.jsonl')
        if os.path.exists(out):
            return b, True, '', 0, out, hole
        return (b,) + run_lean(key, 'scripts/graph_part.lean', ([HOLE] if hole else []) + b, b, known, env0) + (hole,)

    n = 0
    with cf.ThreadPoolExecutor(jobs) as ex:
        pend = {ex.submit(one, b) for b in batches}
        while pend:
            fin, pend = cf.wait(pend, return_when=cf.FIRST_COMPLETED)
            for f in fin:
                b, ok, log, dt, out, hole = f.result()
                if ok:
                    take(out); done.update((m, mods[m][0]) for m in b); n += 1
                    print(f'  read {len(done)}/{len(todo)} modules ({b[0]} … {len(b)}, {dt:.0f} s)', flush=True)
                    continue
                msg = next((l for l in log.split('\n') if 'error' in l or 'stopped' in l), log[-300:])[:300]
                mm = re.search(r'import (\S+) failed, environment already contains', log)
                if len(b) > 1:
                    if mm and mm.group(1) in b:        # the clashing module (and what came after it) goes on its own
                        i = b.index(mm.group(1))
                        parts = [b[:i], b[i:]] if i else [b[:1], b[1:]]
                    else:
                        parts = [b[:len(b)//2], b[len(b)//2:]]
                    print(f'  split {b[0]} … {len(b)}: {msg}', flush=True)
                    pend |= {ex.submit(one, p, hole) for p in parts if p}
                elif hole:
                    pend.add(ex.submit(one, b, False))
                else:
                    bad[b[0]] = msg
                    print(f'  FAILED {b[0]}: {msg}', flush=True)
    return rows, ports, done, bad


def close(G):
    """used_by_doors, live and reaches_open of every row, from the edges."""
    idx = {r['name']: i for i, r in enumerate(G)}
    D = [[idx[x] for x in r['deps'] if x in idx] for r in G]

    def reach(i):
        seen, st = {i}, [i]
        while st:
            for y in D[st.pop()]:
                if y not in seen:
                    seen.add(y); st.append(y)
        return seen
    ub = [[] for _ in G]
    for i, r in enumerate(G):
        if r.get('door') or r.get('equiv'):
            for j in reach(i) - {i}:
                ub[j].append(r['name'])
    root = idx.get('RH.riemann_hypothesis')
    live = reach(root) if root is not None else set()
    U = [[] for _ in G]
    for i, ds in enumerate(D):
        for j in ds:
            U[j].append(i)
    ro = [[] for _ in G]
    for i, r in enumerate(G):
        if r.get('open'):
            seen, st = {i}, [i]
            while st:
                for y in U[st.pop()]:
                    if y not in seen:
                        seen.add(y); st.append(y)
            for j in seen:
                ro[j].append(r['name'])
    return ub, live, ro


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true'); ap.add_argument('--all', action='store_true')
    ap.add_argument('--only', default=''); ap.add_argument('--jobs', type=int, default=2); ap.add_argument('--committed', action='store_true')
    a = ap.parse_args()
    mods, led = modules(), ledger()
    want = [m for m in mods if (a.all or led.get(m) != mods[m][0]) and (m + '.').startswith(a.only)]
    if a.committed:
        known_to_git = {f[:-5].replace('/', '.') for f in subprocess.run(['git', 'ls-files', '*.lean'], capture_output=True, text=True).stdout.split('\n')}
        want = [m for m in want if m in known_to_git]
    un = [m for m in want if not mods[m][2]]
    todo = [m for m in want if mods[m][2]]
    if a.check:
        by = collections.Counter('.'.join(m.split('.')[:4]) for m in want)
        for k, v in sorted(by.items()):
            print(f'{v:5}  {k}')
        state = open('dag/STATE.md', encoding='utf-8').read()
        norow = sorted({'/'.join(m.split('.')[2:4]) for m in mods if re.match(r'Vendor\.Whole\.Dec(2[3-9]|3\d)\.\w+\.', m)
                        and not re.search(r'\b' + re.escape(m.split('.')[3]) + r'\b', state)})
        for d in norow:
            print(f'   no row in dag/STATE.md: Vendor/Whole/{d}/')
        print(f'graph_update --check: {len(want)} modules with theorems are new or changed since the map was made'
              f' ({len(un)} of them not compiled); {len(norow)} folders since 23 December have no row in dag/STATE.md')
        return 1 if want or norow else 0
    os.makedirs(WORK, exist_ok=True)
    G = {r['name']: r for r in rows_of(GRAPH)}
    for r in rows_of(ROUTES):
        if r['name'] in G:
            G[r['name']].update({k: r[k] for k in ('open', 'door', 'equiv', 'hyps', 'concl')})
    known = os.path.join(WORK, 'known.txt')
    names = {n for n in G}
    for f in glob.glob('Theorems/*.lean'):          # every frozen statement's name, whether or not it has a row yet
        s = open(f, encoding='utf-8').read()
        mm = re.search(r':: (\S+)', s.split('\n', 1)[0])
        if mm:
            names.add(mm.group(1))
    if not os.path.exists(known) or set(open(known).read().split('\n')) != names:
        open(known, 'w').write('\n'.join(sorted(names)))
    lp = subprocess.run(['lake', 'env', 'sh', '-c', 'echo "$LEAN_PATH"; echo "$PATH"'], capture_output=True, text=True).stdout.split('\n')
    env0 = dict(os.environ, LEAN_PATH=lp[0], PATH=lp[1])
    rows, ports, done, bad = read_batches(todo, mods, known, env0, a.jobs) if todo else ([], {}, {}, {})
    here = set(mods)
    G = {n: r for n, r in G.items() if r['module'] not in done and (r['module'] in here or not r['module'].startswith(('Vendor', 'Theorems')))}
    for r in rows:
        G[r['name']] = r
    # the port theorems used directly, by every row: read their edges again when the list has grown
    old = {n: r for n, r in G.items() if not r['module'].startswith(('Vendor', 'Theorems'))}
    pm = {n: r['module'] for n, r in old.items()}
    pm.update(ports)
    used = {d for r in G.values() if r['module'].startswith(('Vendor', 'Theorems')) for d in r['deps']}
    pm = {n: m for n, m in pm.items() if n in used}
    if set(pm) != set(old):
        lib, was = collections.defaultdict(list), collections.defaultdict(set)
        lib_of = lambda m: {'New': 'Lib', 'Statements': 'Lib', 'Formalism': 'Development', 'GroundTheory': 'Development',
                 'Lemmata': 'Development', 'ReciprocityTheory': 'Development', 'StacksFrontier': 'Weil', 'StacksCore': 'Weil',
                 'YmGapWick': 'OpenaiYm'}.get(m.split('.')[0], m.split('.')[0])
        for n, m in pm.items():
            lib[lib_of(m)].append(n)
        for n, r in old.items():
            was[lib_of(r['module'])].add(n)
        for k in [k for k in lib if set(lib[k]) == was[k]]:      # the same list as before: its rows stand
            del lib[k]
        for n, r in old.items():
            if lib_of(r['module']) in lib or n not in pm:
                G.pop(n)

        def pj(item):
            k, ns = item
            return (k, len(ns)) + run_lean('ports_' + k, 'scripts/graph_ports.lean', sorted({pm[n] for n in ns}), sorted(ns), known, env0)
        with cf.ThreadPoolExecutor(a.jobs) as ex:
            for k, n, ok, log, dt, out in ex.map(pj, sorted(lib.items())):
                print(f'  ports {k}: {n} theorems used directly, {"read" if ok else "FAILED " + log[-300:]} ({dt:.0f} s)', flush=True)
                got = {r['name']: r for r in rows_of(out)} if ok else {}
                for x in lib[k]:
                    r = got.get(x) or {'name': x, 'namespace': x.rsplit('.', 1)[0], 'module': pm[x], 'deps': [], 'concl': ''}
                    r.update(twins=[], defs=[], open=False, door=False, equiv=False, hyps=[])
                    G[x] = r
    L = sorted(G.values(), key=lambda r: (r['module'], r['name']))
    ub, live, ro = close(L)
    with open(GRAPH + '.tmp', 'w', encoding='utf-8') as f, open(ROUTES + '.tmp', 'w', encoding='utf-8') as g:
        for i, r in enumerate(L):
            f.write(json.dumps({k: r[k] for k in ('name', 'namespace', 'module', 'deps', 'twins', 'defs')}, ensure_ascii=False, separators=(',', ':')) + '\n')
            g.write(json.dumps({'name': r['name'], 'module': r['module'], 'open': r['open'], 'door': r['door'], 'equiv': r['equiv'],
                                'live': i in live, 'hyps': r['hyps'], 'concl': r['concl'], 'reaches_open': sorted(ro[i]),
                                'used_by_doors': sorted(ub[i])}, ensure_ascii=False, separators=(',', ':')) + '\n')
    os.replace(GRAPH + '.tmp', GRAPH); os.replace(ROUTES + '.tmp', ROUTES)
    led = {m: b for m, b in led.items() if m in here}
    led.update(done)
    cnt = collections.Counter(r['module'] for r in L)
    with open(LEDGER, 'w') as f:
        f.write('# written by scripts/graph_update.py: module, git blob id of the source that was read, statements on the map\n')
        for m in sorted(led):
            f.write(f'{m}\t{led[m]}\t{cnt[m]}\n')
    print(f'graph_update: {len(L)} statements ({sum(1 for r in L if not r["module"].startswith(("Vendor", "Theorems")))} of them port theorems), '
          f'{sum(len(r["deps"]) for r in L)} direct edges, {sum(r["door"] for r in L)} doors, {sum(r["open"] for r in L)} open; '
          f'{len(done)} modules read, {len(un)} not compiled, {len(bad)} failed')
    for m in un:
        print('  not compiled:', m)
    for m, e in bad.items():
        print('  failed:', m, e)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
