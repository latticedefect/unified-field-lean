"""Import-closure repair for Ports/AxiomWeil (AxiomMath/Weil @ 27cdb20, AxiomMath/Stacks @ 012108f), 2026-12-27.

Between Mathlib 0df444a (ours) and 16edf57 (the port's) Mathlib's own import graph changed, so a port file that compiled at
16edf57 can see, through its imports, Mathlib modules that the same imports do not reach here; their declarations, instances
and simp lemmas are then missing ("Unknown identifier" for a name our Mathlib has, failed instances, simp making no
progress). For every port file this computes the Mathlib modules visible to it at each pin (module system: a `public
import` re-exports, a plain `import` does not) and adds `public import` lines for a minimal set of the modules visible at
16edf57 and not here, each marked `-- PORT: visible at 16edf57`. A 16edf57 module our pin lacks counts as visible here when
its shim `WeilPortMathlib.<name>` is, and is added as that shim. Files processed in import order, so an addition high in
the graph serves everything above it. Files in SKIP (built at our pin) are not touched.

Usage (repository root): /opt/homebrew/bin/python3 -I scripts/weil_port_imports.py Ports/AxiomWeil [skip-list] [--dry]
"""
import os, re, subprocess, sys, collections

ML = '.lake/packages/mathlib'
IMP = re.compile(r'^\s*(public\s+)?(meta\s+)?import\s+(all\s+)?([A-Za-z0-9_.«»\']+)')
WAS = re.compile(r'--\s*PORT: was (\S+)')


def parse_imports(text):
    """Return (is_module, [(name, public)]) from the header of a Lean file."""
    is_mod, out = False, []
    depth = 0
    for line in text.split('\n'):
        s = line.strip()
        if depth:
            if '-/' in s: depth = 0
            continue
        if s.startswith('/-'):
            if '-/' not in s[2:]: depth = 1
            continue
        if not s or s.startswith('--'):
            continue
        if s == 'module':
            is_mod = True; continue
        m = IMP.match(line)
        if m:
            out.append((m.group(4), bool(m.group(1)), line))
            continue
        break
    return is_mod, out


def header_last_import(lines):
    """Index of the last import line of the file header (imports, blank lines, comments, `module`)."""
    depth, last = 0, None
    for i, line in enumerate(lines):
        s = line.strip()
        if depth:
            if '-/' in s: depth = 0
            continue
        if s.startswith('/-'):
            if '-/' not in s[2:]: depth = 1
            continue
        if not s or s.startswith('--') or s == 'module':
            continue
        if IMP.match(line):
            last = i; continue
        break
    return last


def mathlib_graph(rev):
    files = subprocess.run(['git', '-C', ML, 'ls-tree', '-r', '--name-only', rev, 'Mathlib'],
                           capture_output=True, text=True).stdout.split()
    files = [f for f in files if f.endswith('.lean')]
    p = subprocess.Popen(['git', '-C', ML, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    out, _ = p.communicate(''.join(f'{rev}:{f}\n' for f in files).encode())
    g, i = {}, 0
    for f in files:
        nl = out.index(b'\n', i)
        size = int(out[i:nl].split()[2])
        t = out[nl + 1:nl + 1 + size].decode('utf-8', 'replace')
        i = nl + 1 + size + 1
        is_mod, ims = parse_imports(t)
        g[f[:-5].replace('/', '.')] = [(n, pub or not is_mod) for n, pub, _ in ims]
    return g


def main():
    port = sys.argv[1]
    args = [a for a in sys.argv[2:] if not a.startswith('--')]
    dry = '--dry' in sys.argv
    skip = set()
    if args:
        skip = {l.strip() for l in open(args[0]) if l.strip()}
    g_old, g_new = mathlib_graph('0df444a'), mathlib_graph('16edf57')
    mods = sorted(set(g_old) | set(g_new))
    idx = {m: k for k, m in enumerate(mods)}
    # port graph: ours (current text) and 16edf57 (imports before the PORT redirect)
    ptext, pours, pnew, pismod = {}, {}, {}, {}
    for root, _, fs in os.walk(port):
        for fn in fs:
            if fn.endswith('.lean'):
                path = os.path.join(root, fn)
                m = os.path.relpath(path, port)[:-5].replace(os.sep, '.')
                t = open(path, encoding='utf-8').read()
                ptext[m] = (path, t)
                is_mod, ims = parse_imports(t)
                pismod[m] = is_mod
                pours[m] = [(n, pub or not is_mod) for n, pub, _ in ims]
                nn = []
                for n, pub, line in ims:
                    w = WAS.search(line)
                    if 'PORT: visible at 16edf57' in line:
                        continue
                    nn.append((w.group(1) if w else n, pub or not is_mod))
                    # a redirect merged duplicates; the dropped originals are not recoverable here and are subsumed
                pnew[m] = nn
    def mk_export(graph):
        memo = {}
        def export(m):
            if m in memo: return memo[m]
            memo[m] = 0
            b = (1 << idx[m]) if m in idx else 0
            for n, pub in graph.get(m, ()):
                if pub:
                    b |= export(n)
            memo[m] = b
            return b
        return export, memo
    sys.setrecursionlimit(100000)
    exp_old, _ = mk_export(g_old)
    exp_new, _ = mk_export(g_new)
    have_old = 0
    for m in g_old: have_old |= 1 << idx[m]
    # shims: `WeilPortMathlib.X` stands in for `Mathlib.X`, a module of 16edf57 that our pin lacks
    shim_of = {'Mathlib.' + m[len('WeilPortMathlib.'):]: m for m in ptext
               if m.startswith('WeilPortMathlib.') and not m.startswith(('WeilPortMathlib.Backport.', 'WeilPortMathlib.Reducible.',
                                                                         'WeilPortMathlib.Instances.'))
               and ('Mathlib.' + m[len('WeilPortMathlib.'):]) in g_new and ('Mathlib.' + m[len('WeilPortMathlib.'):]) not in g_old}
    shim_bit = {s: 1 << idx[n] for n, s in shim_of.items()}
    have = have_old
    for n in shim_of: have |= 1 << idx[n]
    # port export closures (Mathlib part), ours and new, with additions applied as we go
    memo_o, memo_n, added = {}, {}, {}
    def pexp(m, which):
        memo = memo_o if which == 'o' else memo_n
        if m in memo: return memo[m]
        memo[m] = 0
        if m not in ptext:
            b = (exp_old if which == 'o' else exp_new)(m) if (m in g_old or m in g_new) else 0
            memo[m] = b; return b
        graph = pours if which == 'o' else pnew
        b = shim_bit.get(m, 0) if which == 'o' else 0
        for n, pub in graph[m]:
            if pub:
                b |= pexp(n, which)
        if which == 'o':
            for a in added.get(m, ()):
                b |= exp_o(a)
        memo[m] = b
        return b
    def exp_o(c):
        """our export closure of the module standing for `c` (the shim, for a 16edf57-only module)."""
        return pexp(shim_of[c], 'o') if c in shim_of else exp_old(c)
    def visible(m, which):
        graph = pours if which == 'o' else pnew
        b = 0
        for n, pub in graph[m]:
            b |= pexp(n, which)
        if which == 'o':
            for a in added.get(m, ()):
                b |= exp_o(a)
        return b
    # topological order over port modules
    order, seen = [], set()
    def visit(m):
        if m in seen: return
        seen.add(m)
        for n, _ in pours[m]:
            if n in ptext: visit(n)
        order.append(m)
    for m in ptext: visit(m)
    nfiles = nadd = 0
    stats = collections.Counter()
    for m in order:
        if m in skip or m.startswith(('WeilPortMathlib.Backport.', 'WeilPortMathlib.Reducible.',
                                       'WeilPortMathlib.Instances.')):
            continue
        vo, vn = visible(m, 'o'), visible(m, 'n')
        missing = vn & have & ~vo
        if not missing:
            continue
        # minimal set: modules whose ours export closure covers the rest, largest first
        cand, rest = [], missing
        while rest:
            low = rest & -rest
            cand.append(mods[low.bit_length() - 1])
            rest ^= low
        cand.sort(key=lambda x: -bin(exp_o(x)).count('1'))
        cover, chosen = vo, []
        for c in cand:
            if not (cover >> idx[c] & 1):
                chosen.append(c)
                cover |= exp_o(c)
        added[m] = chosen
        memo_o.pop(m, None)
        nfiles += 1; nadd += len(chosen)
        for c in chosen: stats[c] += 1
        if not dry:
            path, t = ptext[m]
            is_mod, ims = parse_imports(t)
            lines = t.split('\n')
            last = header_last_import(lines)
            kw = 'public import' if pismod[m] else 'import'
            new = [f'{kw} {shim_of.get(c, c)}  -- PORT: visible at 16edf57' for c in chosen]
            lines[last + 1:last + 1] = new
            open(path, 'w', encoding='utf-8').write('\n'.join(lines))
    print(f'{nadd} imports added to {nfiles} files')
    for c, k in stats.most_common(25):
        print(f'  {k:5d} {c}')


if __name__ == '__main__':
    main()
