#!/usr/bin/env python3
"""Search everything on disk in this repository, by every name a thing goes by.

  sh scripts/search_tree.sh find 'sigma model'          which entries of docs/SEARCH_VOCABULARY.md mention a word
  sh scripts/search_tree.sh @points                     show the entry, then search the whole tree for all its names
  sh scripts/search_tree.sh @points @ricci 'my words'   several entries, and your own words, formulas, types or numbers
  sh scripts/search_tree.sh @                           every entry, one line each
  options: --all (every file and folder in full), --names (entry names only, no search)

What you type is searched as it stands, and as a regular expression where it is one; nothing needs escaping. Case is ignored. It prints the statements that match
best, with what their docstrings say, then the files, then every other folder with a match, then the notes. A name counts for more the rarer it is, and more in a
statement than in passing. Left out: .git, build output, Mathlib's packages, and the copies in work_unit*, .lake/graph_part and .lake/intake_*."""
import collections, math, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIST = 'docs/SEARCH_VOCABULARY.md'
SKIP = ['.git', '.lake/build', '.lake/packages', '.lake/intake_*', '.lake/graph_part', '.lake/ym_gap/.lake', '.lake/viewer_look', '.lake/lean_queue', 'work_unit*', LIST,
        'Vendor.lean', 'Solutions.lean', 'Theorems.lean', 'Definitions.lean', '*.html', '*.jsonl', '*.out']
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec|scoped)\s+)*(theorem|lemma|def|structure|abbrev|class|inductive)\s+(\S+)')
OURS = ('Vendor/Whole/', 'Definitions/', 'Theorems/')


def entries():
    """The list: key -> (heading line, text), in order."""
    out, key = collections.OrderedDict(), None
    for l in open(LIST, encoding='utf-8'):
        m = re.match(r'### (@\w+): ', l)
        if l.startswith('#'):
            key = m.group(1) if m else None
            if key:
                out[key] = [l.rstrip()]
        elif key and l.strip():
            out[key].append(l.rstrip())
    return out


def find(words, E):
    words = [w.lower() for w in words]
    n = 0
    for l in open(LIST, encoding='utf-8'):
        if l.startswith('| ') and any(w in l.lower() for w in words):
            c = [x.strip() for x in l.strip().strip('|').split(' | ')]
            print('same thing: ' + ' = '.join(c[:2]) + f'  ({c[2]})  {c[3]}' if len(c) == 4 else l.strip()); n += 1
    for k, t in E.items():
        if any(w in '\n'.join(t).lower() for w in words):
            print('\n' + t[0][4:]); n += 1
            for l in t[1:]:
                if l.startswith(('- plain', '- where')):
                    print('  ' + l[2:])
    if not n:
        print('no entry mentions it. Search the tree with it: sh scripts/search_tree.sh ' + ' '.join(repr(w) for w in words))


def rg(globs, pats):
    a = ['rg', '--no-ignore', '--hidden', '-i', '-n', '--no-heading', '--null', '--max-columns', '600', '--max-columns-preview']
    for g in globs:
        a += ['-g', g]
    for g in SKIP:
        a += ['-g', '!' + g]
    r = subprocess.run(a + [x for p in pats for x in ('-e', p.replace(r'\b', r'(?-u:\b)'))] + ['./'], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode > 1 and r.stderr.strip():
        print('ripgrep reported this, so what follows may be incomplete:\n  ' + r.stderr.decode('utf-8', 'replace').strip()[:600], file=sys.stderr)
    rows = []
    for l in r.stdout.decode('utf-8', 'replace').split('\n'):
        if '\0' in l:
            f, x = l.split('\0', 1)
            n, _, t = x.partition(':')
            rows.append((f[2:] if f.startswith('./') else f, int(n) if n.isdigit() else 0, t))
    return rows


def is_regex(p):
    """A pattern of its own, and not one that a single character meets, as '[A, B]' is."""
    r = subprocess.run(['rg', '-q', '-i', '-e', p], input='a\nb\ne\nx\n1\n \n,\n(\n', text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return r.returncode == 1


def statement(path, n):
    """The statement that starts at line n, on one line, and the first sentence of its docstring."""
    try:
        L = open(path, encoding='utf-8', errors='replace').read().split('\n')
    except OSError:
        return '', ''
    s = ''
    for l in L[n - 1:n + 11]:
        s += ' ' + l.strip()
        if ':=' in l or len(s) > 420:
            break
    s = re.sub(r'\s*:=.*$', '', re.sub(r'\s+', ' ', s)).strip()
    i, doc = n - 2, []
    while i >= 0 and (L[i].strip().startswith('@[') or not L[i].strip()):
        i -= 1
    if i >= 0 and L[i].rstrip().endswith('-/'):
        while i >= 0 and len(doc) < 14:
            doc.insert(0, L[i].strip())
            if L[i].lstrip().startswith('/--'):
                break
            i -= 1
        else:
            doc = []
    d = re.sub(r'\s+', ' ', ' '.join(doc)).replace('/--', '').replace('-/', '').replace('**', '').strip()
    return s, d


def cut(s, n):
    return s if len(s) <= n else s[:n - 1].rstrip() + '…'


def folder(f):
    p = f.split('/')
    k = 4 if f.startswith(('Vendor/Whole/', 'intake/', 'Ports/')) else 3 if f.startswith(('.lake/', 'Vendor/', 'docs/', 'dag/')) else 2
    return '/'.join(p[:-1][:k]) or p[-1]


def main():
    os.chdir(ROOT)
    a = [x for x in sys.argv[1:] if x not in ('--all', '--names')]
    full = '--all' in sys.argv
    if not a:
        print(__doc__); sys.exit(64)
    E = entries()
    if a == ['@']:
        for t in E.values():
            print(t[0][4:])
        return
    if a[0] == 'find':
        if len(a) < 2:
            sys.exit('search_tree: find what?')
        return find(a[1:], E)
    pats, own, typed = [], [], {}
    for x in a:
        if re.fullmatch(r'@\w+', x):
            if x not in E:
                sys.exit(f'search_tree: no entry {x}. sh scripts/search_tree.sh find WORD looks one up; sh scripts/search_tree.sh @ lists them all.')
            print('\n'.join([E[x][0][4:]] + ['  ' + l[2:] for l in E[x][1:]]) + '\n')
            pats += [p for l in E[x][1:] for p in re.findall(r'`([^`]+)`', l)]
        else:
            q = re.escape(x).replace('\\ ', ' ')
            typed[x] = {q} | ({x} if x != q and is_regex(x) else set())
            pats += sorted(typed[x]); own += sorted(typed[x])
    pats = list(dict.fromkeys(pats))
    if '--names' in sys.argv:
        return
    with ThreadPoolExecutor(2) as P:
        lean, notes = P.map(lambda g: rg(g, pats), [['*.lean'], ['*.{md,tex,txt,py,sage,ipynb,tsv,yaml}']])
    C = [(p, re.compile(p, re.I)) for p in pats]
    any_ = re.compile('|'.join(f'(?:{p})' for p in sorted(pats, key=len, reverse=True)), re.I)   # the longer name first, or a shorter one hides it
    memo = {}

    def forms(t):
        """Which of the names meet in a piece of text."""
        s = set()
        for m in any_.finditer(t):
            w = m.group(0).lower()
            if w not in memo:
                memo[w] = frozenset(p for p, c in C if c.search(m.group(0)))
            s |= memo[w]
        return s
    seen = collections.defaultdict(set)
    stm = {}
    for kind, rows in (('L', lean), ('N', notes)):
        for f, n, t in rows:
            s = forms(t)
            seen[kind, f] |= s
            if kind == 'L' and s and DECL.match(t):
                stm[f, n] = s
    df = collections.Counter(p for (k, _), s in seen.items() if k == 'L' for p in s)
    tot = max(1, sum(k == 'L' for k, _ in seen))
    val = {p: math.log(1 + tot / (df[p] or 1)) * (2.5 if p in own else 1) for p in pats}
    score = {k: sum(val[p] for p in s) for k, s in seen.items()}
    LF = sorted((f for k, f in seen if k == 'L'), key=lambda f: -score['L', f])
    NF = sorted((f for k, f in seen if k == 'N'), key=lambda f: -score['N', f])
    hit = set().union(*seen.values()) if seen else set()
    missing = [p for p in pats if p not in hit and p not in own] + [x for x in typed if not typed[x] & hit]

    # the statements that match best: names met in the statement itself, then in its file; ours before ports; three to a file, one to a name
    rank = sorted(stm, key=lambda k: -(sum(val[p] for p in stm[k]) * 2 + score['L', k[0]] * 0.35) * (1.0 if k[0].startswith(OURS) or '/YMGap/' in k[0] else 0.6))
    per, names, show = collections.Counter(), set(), []
    for f, n in rank:
        s, d = (None, None)
        if per[f] >= 2:
            continue
        s, d = statement(f, n)
        m = DECL.match(s)
        nm = m.group(2) if m else s[:40]
        if nm.split('.')[-1] in names:
            continue
        names.add(nm.split('.')[-1]); per[f] += 1; show.append((f, n, s, d))
        if len(show) >= (400 if full else 24):
            break
    print(f'STATEMENTS, best first ({len(stm)} match; {len(show)} shown)')
    for f, n, s, d in show:
        print(f'\n{f}:{n}\n  {cut(s, 330)}' + (f'\n  says: {cut(d, 260)}' if d else ''))
    top = LF if full else LF[:14]
    print(f'\nFILES where the most names meet ({len(LF)} Lean files match)')
    for f in top:
        t = ''
        try:
            m = re.search(r'^# (.+)$', open(f, encoding='utf-8', errors='replace').read(6000), re.M); t = m.group(1) if m else ''
        except OSError:
            pass
        print(f'  {len(seen["L", f]):>2} names  {f}' + (f'\n            {cut(t, 170)}' if t else ''))
    rest = collections.Counter(folder(f) for f in LF)
    best = {}
    for f in LF:
        best.setdefault(folder(f), score['L', f])
    fl = sorted(rest, key=lambda k: -best[k])
    mine, other = [k for k in fl if k.startswith(('Vendor/Whole/', 'Definitions', 'Theorems', 'Vendor/Nov', 'Vendor/Dec', 'Vendor/Oct'))], []
    other = [k for k in fl if k not in mine]
    print('\nEVERY FOLDER with a match, best first (files)')
    print('  ours: ' + ', '.join(f'{k.replace("Vendor/Whole/", "")} ({rest[k]})' for k in mine))
    print('  ports, ym_gap, intake: ' + ', '.join(f'{k} ({rest[k]})' for k in (other if full else other[:40])) + (f', and {len(other) - 40} more (--all)' if len(other) > 40 and not full else ''))
    print(f'\nNOTES ({len(NF)} files match)')
    first = {}
    for f, n, t in notes:
        s = sum(val[p] for p in forms(t))
        if s > first.get(f, (0,))[0]:
            first[f] = (s, n, t)
    for f in (NF if full else NF[:10]):
        _, n, t = first.get(f, (0, 0, ''))
        print(f'  {len(seen["N", f]):>2} names  {f}:{n}  {cut(re.sub(chr(9), " ", t).strip(), 200)}')
    if missing:
        print('\nNo match anywhere: ' + ', '.join(missing))
    if not LF and not NF:
        print('\nNothing under these names. Try its formula, its types, its numbers, or its name in another subject: sh scripts/search_tree.sh find WORD')


if __name__ == '__main__':
    try:
        main()
    except BrokenPipeError:
        sys.exit(0)
