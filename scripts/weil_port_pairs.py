"""Build the Weil port's unbuilt modules bottom-up, at most two Lean compiles at a time, 2026-12-28.

Tom 2026-12-28: "careful of OOM its 48gb machine". One `lake build` of many targets compiles as many modules at once as lake
likes (Lake has no job limit on our pin), and the port's étale files take 4 to 8 GB each. So this walks the import cone of
`Weil.LeanEval.WeilConjectures` inside Ports/AxiomWeil, takes the modules with no current olean, leaves out those named on the
command line (files still being repaired) and everything above them, and builds the rest in topological order, two modules per
`lake build`, each call inside scripts/memguard.sh. A module whose compile fails is recorded and its dependents are skipped,
not retried. Every call is appended to the log.

Usage (repository root): /opt/homebrew/bin/python3 -I scripts/weil_port_pairs.py <log> [held substring,held substring,...]
"""
import collections, os, re, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Ports', 'AxiomWeil')
OUT = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean')
IMP = re.compile(r'^(?:public )?(?:meta )?import (?:all )?([\w.«»]+)', re.M)


def path(m, base, ext):
    return os.path.join(base, *m.split('.')) + ext


def cone(top):
    mods, st = {}, [top]
    while st:
        m = st.pop()
        if m in mods or not os.path.exists(path(m, SRC, '.lean')):
            continue
        mods[m] = IMP.findall(open(path(m, SRC, '.lean'), encoding="utf-8").read())
        st += mods[m]
    return {m: [d for d in ds if d in mods] for m, ds in mods.items()}


def built(m):
    o = path(m, OUT, '.olean')
    return os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(path(m, SRC, '.lean'))



def main():
    log, held = sys.argv[1], [h for h in (sys.argv[2].split(',') if len(sys.argv) > 2 and sys.argv[2] != '--above' else []) if h]
    deps = cone('Weil.LeanEval.WeilConjectures')
    up = collections.defaultdict(set)
    for m, ds in deps.items():
        for d in ds:
            up[d].add(m)
    todo = {m for m in deps if not built(m)}
    # 2026-12-29: `--above M` adds M and every module above it in the cone (after M changed, lake rebuilds them, but
    # their own oleans are newer than their sources, so `built` does not see it).
    if len(sys.argv) > 3 and sys.argv[2] == '--above':
        root = sys.argv[3]
        q, seen = [root], {root}
        while q:
            for y in up[q.pop()]:
                if y not in seen:
                    seen.add(y)
                    q.append(y)
        todo |= seen
        held = []
    above = len(sys.argv) > 3 and sys.argv[2] == '--above'
    out = {m for m in todo if any(h in m for h in held)}
    q = list(out)
    while q:
        for y in up[q.pop()]:
            if y not in out:
                out.add(y)
                q.append(y)
    todo -= out
    order, seen = [], set()
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            if d in todo:
                visit(d)
        order.append(m)
    for m in sorted(todo):
        visit(m)
    failed, done = set(), 0
    with open(log, 'a', encoding='utf-8') as h:
        h.write(f'=== weil_port_pairs: {len(todo)} to build, {len(out)} held above {held}\n')
    ready = lambda m: all(d not in todo or built(d) for d in deps[m]) and not any(d in failed for d in deps[m])
    pending = list(order)
    while pending:
        batch = [m for m in pending if ready(m)][:2]
        if not batch:
            break
        for m in batch:
            pending.remove(m)
        cmd = ['sh', 'scripts/memguard.sh', '1500', '0', '7200', 'lake', 'build', *batch]
        for attempt in range(4):
            r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
            out = r.stdout + r.stderr
            # 2026-12-28: the system file table overflowed twice during a lake call (ENFILE); lake then reports
            # `bad import` for modules whose oleans are fine. Retry such a call after a pause.
            if r.returncode == 0 or not ('file table overflow' in out or 'Too many open files' in out):
                break
            with open(log, 'a', encoding='utf-8') as h:
                h.write(f'=== file table overflow during {" ".join(batch)}; retry {attempt + 1} in 60 s\n')
            time.sleep(60)
        with open(log, 'a', encoding='utf-8') as h:
            head = r.stdout[:8000] + '\n[...]\n' if len(r.stdout) > 28000 else ''
            h.write(f'--- {" ".join(batch)}\n' + head + r.stdout[-20000:] + r.stderr[-4000:])
            for m in batch:
                ok = built(m) and (r.returncode == 0 or not above)  # in --above mode the olean may predate a failed rebuild
                done += ok
                if not ok:
                    failed.add(m)
                h.write(('built  ' if ok else 'FAILED ') + m + '\n')
        if r.returncode == 124:
            with open(log, 'a', encoding='utf-8') as h:
                h.write('=== memguard stopped the build\n')
            break
    blocked = [m for m in pending]
    with open(log, 'a', encoding='utf-8') as h:
        h.write(f'=== {done} built, {len(failed)} failed, {len(blocked)} not reached\n')
        for m in sorted(failed):
            h.write('failed ' + m + '\n')
    print(f'{done} built, {len(failed)} failed, {len(blocked)} not reached')


if __name__ == '__main__':
    main()
