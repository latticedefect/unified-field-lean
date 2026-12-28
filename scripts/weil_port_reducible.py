"""Reducibility repair for Ports/AxiomWeil (AxiomMath/Weil @ 27cdb20, AxiomMath/Stacks @ 012108f), 2026-12-27.

Between Mathlib 0df444a (ours) and 16edf57 (the port's) Mathlib marked existing definitions `@[implicit_reducible]` (95)
or `@[instance_reducible]` (1), and turned 16 `def`s into `abbrev`s (`CosimplicialObject`, its whiskerings, …), e.g. `HomologicalComplex.eval`, `CategoryTheory.Cat.of`, `Limits.pair`,
`ShortComplex.map`, `Over.forget`. The port's `rw`/`simp`/instance steps were written against those settings. For each
Mathlib module `M` defining such names this writes `Ports/AxiomWeil/WeilPortMathlib/Reducible/<M>.lean`, which imports `M`
and sets the attributes (`set_option allowUnsafeReducibility true`, as the attributes are set outside the defining
module), and adds `public import WeilPortMathlib.Reducible.<M>  -- PORT: 16edf57 reducibility` to the lowest port files
that see `M` (processed in import order; built files in SKIP untouched). Files under `WeilPortMathlib/Instances/<M>.lean`
(instances 16edf57 adds to `Mathlib.<M>`, unnamed, so no name scan finds their users) and `WeilPortMathlib/Attributes/<M>.lean`
(`@[simp]` tags 16edf57 puts on lemmas of `Mathlib.<M>`, which `simp` uses without naming them) are wired the same way.
Idempotent.

Input: a TSV `fullname<TAB>file-at-16edf57<TAB>old-tag<TAB>new-tag` (from the declaration scan of both pins).
Usage (repository root): /opt/homebrew/bin/python3 -I scripts/weil_port_reducible.py Ports/AxiomWeil <reduc.tsv> [skip] [--dry] [--files-only]
"""
import os, re, subprocess, sys, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('wpi', os.path.join(HERE, 'weil_port_imports.py'))
wpi = importlib.util.module_from_spec(spec); spec.loader.exec_module(wpi)
ML = '.lake/packages/mathlib'
MARK = '  -- PORT: 16edf57 reducibility'


# names whose last component is defined in several Mathlib files at our pin
OVERRIDE = {'CategoryTheory.Limits.pair': 'Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts.lean'}


def ours_file(full, new_file):
    """The 0df444a module defining `full` (same path, or the moved file found by its last component)."""
    if full in OVERRIDE:
        return OVERRIDE[full]
    last = full.split('.')[-1]
    for path in [new_file]:
        t = subprocess.run(['git', '-C', ML, 'show', '0df444a:' + path], capture_output=True, text=True).stdout
        if re.search(r'\b(def|abbrev|instance)\s+(\S+\.)?' + re.escape(last) + r"(?![A-Za-z0-9_'])", t):
            return path
    r = subprocess.run(['git', '-C', ML, 'grep', '-lP', r'\b(def|abbrev|instance)\s+(\S+\.)?' + re.escape(last) + r"(?![A-Za-z0-9_'])",
                        '0df444a', '--', 'Mathlib'], capture_output=True, text=True).stdout.split()
    r = [x.split(':', 1)[1] for x in r]
    return r[0] if len(r) == 1 else None


def main():
    port, tsv = sys.argv[1], sys.argv[2]
    args = [a for a in sys.argv[3:] if not a.startswith('--')]
    dry = '--dry' in sys.argv
    files_only = '--files-only' in sys.argv
    skip = {l.strip() for l in open(args[0]) if l.strip()} if args else set()
    groups = {}
    for line in open(tsv):
        full, nf, old, new = line.rstrip('\n').split('\t')
        tag = ('instance_reducible' if 'instance_reducible' in new else
               'implicit_reducible' if 'implicit_reducible' in new else 'reducible')
        of = ours_file(full, nf)
        if not of:
            print('  no unique home at our pin:', full); continue
        groups.setdefault(of[:-5].replace('/', '.'), []).append((full, tag))
    rdir = os.path.join(port, 'WeilPortMathlib', 'Reducible')
    for m, names in sorted(groups.items()):
        path = os.path.join(rdir, *m.split('.')[1:]) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        body = ['-- PORT: Mathlib 16edf57 makes these definitions of `' + m + '` reducible (at implicit or instance',
                '-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.',
                'module', '', 'public import ' + m, '', 'set_option allowUnsafeReducibility true', '']
        for tag in ('implicit_reducible', 'instance_reducible', 'reducible'):
            ns = sorted(n for n, t in names if t == tag)
            if ns:
                body.append(f'attribute [{tag}] ' + ' '.join(ns))
        text = '\n'.join(body) + '\n'
        if not dry and (not os.path.exists(path) or open(path, encoding='utf-8').read() != text):
            open(path, 'w', encoding='utf-8').write(text)
    print(len(groups), 'reducibility files;', sum(len(v) for v in groups.values()), 'names')
    if files_only:
        return
    # wiring: a port file that sees Mathlib module M (ours, with additions) gets WeilPortMathlib.Reducible.M
    g_old = wpi.mathlib_graph('0df444a')
    mods = sorted(g_old)
    idx = {m: k for k, m in enumerate(mods)}
    memo = {}
    def exp_old(m):
        if m in memo: return memo[m]
        memo[m] = 0
        b = (1 << idx[m]) if m in idx else 0
        for n, pub in g_old.get(m, ()):
            if pub: b |= exp_old(n)
        memo[m] = b
        return b
    texts, graph = {}, {}
    for root, _, fs in os.walk(port):
        for fn in fs:
            if fn.endswith('.lean'):
                p = os.path.join(root, fn)
                mod = os.path.relpath(p, port)[:-5].replace(os.sep, '.')
                t = open(p, encoding='utf-8').read()
                texts[mod] = (p, t)
                is_mod, ims = wpi.parse_imports(t)
                graph[mod] = [(n, pub or not is_mod) for n, pub, _ in ims]
    rmods = {'WeilPortMathlib.Reducible.' + m[len('Mathlib.'):]: m for m in groups}
    # instance backports: `WeilPortMathlib/Instances/<M>.lean` holds instances 16edf57 has in `Mathlib.<M>`; wired the same way
    # and `WeilPortMathlib/Attributes/<M>.lean` the `@[simp]` tags 16edf57 puts on lemmas of `Mathlib.<M>`
    for sub in ('Instances', 'Attributes'):
        idir = os.path.join(port, 'WeilPortMathlib', sub)
        for root, _, fs in os.walk(idir):
            for fn in fs:
                if fn.endswith('.lean'):
                    rel = os.path.relpath(os.path.join(root, fn), idir)[:-5].replace(os.sep, '.')
                    rmods[f'WeilPortMathlib.{sub}.' + rel] = 'Mathlib.' + rel
    pm, added = {}, {}
    # port export closure over Mathlib bits plus a set of reducibility modules seen
    def pexp(m):
        if m in pm: return pm[m]
        pm[m] = (0, frozenset())
        if m not in texts:
            r = (exp_old(m), frozenset([m]) if m in rmods else frozenset())
            pm[m] = r; return r
        b, s = 0, ({m} if m in rmods else set())
        for n, pub in graph[m] + [(a, True) for a in added.get(m, ())]:
            if pub:
                bb, ss = pexp(n); b |= bb; s |= ss
        pm[m] = (b, frozenset(s)); return pm[m]
    def visible(m):
        b, s = 0, set()
        for n, pub in graph[m] + [(a, True) for a in added.get(m, ())]:
            bb, ss = pexp(n); b |= bb; s |= ss
        return b, s
    order, seen = [], set()
    def visit(m):
        if m in seen: return
        seen.add(m)
        for n, _ in graph[m]:
            if n in texts: visit(n)
        order.append(m)
    for m in texts: visit(m)
    nfiles = nadd = 0
    for m in order:
        if m in skip or m.startswith(('WeilPortMathlib.Reducible.', 'WeilPortMathlib.Instances.',
                                      'WeilPortMathlib.Attributes.')):
            continue
        b, s = visible(m)
        need = [r for r, mm in rmods.items() if mm in idx and (b >> idx[mm] & 1) and r not in s]
        if not need:
            continue
        added[m] = need; pm.pop(m, None)
        nfiles += 1; nadd += len(need)
        if not dry:
            p, t = texts[m]
            lines = t.split('\n')
            last = wpi.header_last_import(lines)
            kw = 'public import' if any(l.strip() == 'module' for l in lines[:last + 1]) else 'import'
            lines[last + 1:last + 1] = [f'{kw} {r}' + ('  -- PORT: 16edf57 instances' if '.Instances.' in r else
                                                       '  -- PORT: 16edf57 simp tags' if '.Attributes.' in r else MARK)
                                        for r in sorted(need)]
            open(p, 'w', encoding='utf-8').write('\n'.join(lines))
    print(f'{nadd} imports added to {nfiles} files')


if __name__ == '__main__':
    main()
