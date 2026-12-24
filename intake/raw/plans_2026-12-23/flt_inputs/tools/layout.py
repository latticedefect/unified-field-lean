#!/usr/bin/env python3
"""layout.py: lay the fetched FLT proof closure into Vendor/FLT, adding files only.

Usage: /usr/bin/python3 -I layout.py [--dry]   (run from the repository root)

The source is .lake/flt_fetch/src (anthropics/fermats-last-theorem @ 6e837e753555, read as data; nothing in it is run).
A fetched file goes to Vendor/FLT/<same relative path>, with the rules of scripts/pipeline/vendor_flt.py for its header
import lines and for anonymous instance names (rule INST), and with the recorded fixes of ../flt_ports.json (each old
text occurring once, each new text marked `-- PORT:`). An import of an upstream module resolves, in this order, to
  1. the file already in Vendor/FLT;
  2. one of the five unit-17 bundles in Definitions/ (vendor_flt.py's DUP): `import Definitions.<X>` is kept;
  3. the unit-64 module of a Definitions file that unit files (U64: Def_ModularCurve_PlaceWidthChar);
  4. the copy of the same upstream file in Vendor/P2M (Definitions/, Theorems/, Sol/), ported earlier from Prove2me;
  5. P2M.Util (byte-identical to the tree's);
  6. otherwise the fetched file, written here.
Only files reached from the roots through this resolution are written. Nothing existing is overwritten.
Writes ../build/written.txt (relative paths), ../build/order.txt (modules in build order: the inputs by the size of
their closure, smallest first, each closure in import order) and ../build/roots.tsv."""
import os, re, sys, json

DRY = '--dry' in sys.argv
CACHE = '.lake/flt_fetch/src'
HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
PORTS = os.path.join(HERE, 'flt_ports.json')
OUT = os.path.join(HERE, 'build')
os.makedirs(OUT, exist_ok=True)

DUP = {'Def_QuaternionAlgebra_ReducedNorm', 'Def_QuaternionAlgebra_Order', 'Def_QuaternionAlgebra_ClassSetHecke',
       'Def_Submodule_FiniteAdeleBox', 'Def_FLTPrelim_GaloisRep'}
U64 = {'Def_ModularCurve_PlaceWidthChar': 'Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar'}
LIBS = ('Mathlib', 'Lean', 'Std', 'Batteries', 'Aesop', 'Qq', 'Plausible')

stems = [l.split('\t')[0] for l in open(os.path.join(HERE, 'scratch/fetch/per_input.tsv')).read().splitlines()[1:]]
sizes = {l.split('\t')[0]: int(l.split('\t')[3]) for l in open(os.path.join(HERE, 'scratch/fetch/per_input.tsv')).read().splitlines()[1:]}


def resolve(mod):
    """The module of the tree an upstream import resolves to, and whether it is a fetched file written here."""
    if mod.startswith(LIBS) or mod == 'P2M.Util':
        return mod, False
    kind, _, name = mod.rpartition('.')
    rel = mod.replace('.', '/') + '.lean'
    if os.path.exists(os.path.join('Vendor/FLT', rel)):
        return 'Vendor.FLT.' + mod, False
    if kind == 'Definitions' and name in DUP:
        return mod, False
    if kind == 'Definitions' and name in U64:
        return U64[name], False
    p2m = {'Definitions': 'Vendor/P2M/Definitions/', 'Theorems': 'Vendor/P2M/Theorems/', 'P2M.Sol': 'Vendor/P2M/Sol/'}[kind]
    # 4a (p2m_dup.py): an upstream statement declared as P2M.Dup.<name> is Vendor/P2M's Thm_P2M_Dup_<X>
    if kind == 'Theorems' and os.path.exists(p2m + 'Thm_P2M_Dup_' + name[4:] + '.lean') and \
            re.search(rb'^theorem P2M\.Dup\.', open(os.path.join(CACHE, rel), 'rb').read(), flags=re.M):
        return 'Vendor.P2M.Theorems.Thm_P2M_Dup_' + name[4:], False
    if os.path.exists(p2m + name + '.lean'):
        return p2m.replace('/', '.') + name, False
    assert os.path.exists(os.path.join(CACHE, rel)), ('not fetched and not in the tree', mod)
    return 'Vendor.FLT.' + mod, True


IMP = re.compile(rb'^import (\S+)(.*)$')


def rewrite(t):
    """vendor_flt.py's header rule, with the resolution above."""
    out, header, depth = [], True, 0
    for ln in t.splitlines(keepends=True):
        s = ln.strip()
        if header:
            if depth or s.startswith(b'/-'):
                depth = max(depth + s.count(b'/-') - s.count(b'-/'), 0)
            elif s == b'' or s.startswith(b'--'):
                pass
            elif s.startswith(b'import '):
                m = IMP.match(ln.rstrip(b'\r\n'))
                new, _ = resolve(m.group(1).decode())
                ln = b'import ' + new.encode() + m.group(2) + ln[len(ln.rstrip(b'\r\n')):]
            else:
                header = False
        out.append(ln)
    return b''.join(out)


INST = re.compile(rb"((?<![\w'])inst[\w']*)_definitions\b")
INST_NOTE = b' -- PORT: anonymous instance names follow the module root (Definitions -> Vendor)'


def inst_rule(t):
    out = []
    for ln in t.splitlines(keepends=True):
        if INST.search(ln):
            assert ln.startswith(b'attribute [-instance] '), ln[:80]
            body = ln.rstrip(b'\r\n')
            ln = INST.sub(rb'\1_vendor', body) + INST_NOTE + ln[len(body):]
        out.append(ln)
    return b''.join(out)


def imports(rel):
    return [m.decode() for m in re.findall(rb'^import (\S+)', open(os.path.join(CACHE, rel), 'rb').read(), flags=re.M)]


# the files reached from the roots, and each root's own set
closure_of = {}
for s in stems:
    seen, todo = [], ['Theorems.Thm_' + s]
    while todo:
        m = todo.pop()
        new, ours = resolve(m)
        if not ours or m in seen:
            continue
        seen.append(m)
        todo += imports(m.replace('.', '/') + '.lean')
    closure_of[s] = set(seen)
written = sorted(set().union(*closure_of.values()))

# build order: inputs by the size of their closure, each closure in import order (depth-first postorder)
order, placed = [], set()


def visit(m, stack):
    if m in placed:
        return
    assert m not in stack, ('import cycle', m)
    for d in imports(m.replace('.', '/') + '.lean'):
        if resolve(d)[1]:
            visit(d, stack | {m})
    placed.add(m)
    order.append('Vendor.FLT.' + m)


sys.setrecursionlimit(100000)
for s in sorted(stems, key=lambda s: sizes[s]):
    for m in sorted(closure_of[s]):
        visit(m, frozenset())

ports = json.load(open(PORTS, encoding='utf-8')) if os.path.exists(PORTS) else {}
n_fix = 0
for m in written:
    rel = m.replace('.', '/') + '.lean'
    dst = os.path.join('Vendor/FLT', rel)
    assert not os.path.exists(dst), ('would overwrite', dst)
    t = inst_rule(rewrite(open(os.path.join(CACHE, rel), 'rb').read()))
    for old, new in ports.get(rel, []):
        assert t.count(old.encode()) == 1, ('recorded fix does not apply once', rel, old[:100])
        t = t.replace(old.encode(), new.encode())
        n_fix += 1
    if not DRY:
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        open(dst, 'wb').write(t)

open(os.path.join(OUT, 'written.txt'), 'w').write('\n'.join(m.replace('.', '/') + '.lean' for m in written) + '\n')
open(os.path.join(OUT, 'order.txt'), 'w').write('\n'.join(order) + '\n')
open(os.path.join(OUT, 'roots.tsv'), 'w').write('stem\tnew modules\n' + '\n'.join(
    f'{s}\t{len(closure_of[s])}' for s in sorted(stems, key=lambda s: sizes[s])) + '\n')
print(('would write ' if DRY else 'wrote ') + f'{len(written)} files to Vendor/FLT ({n_fix} recorded fixes); order of {len(order)} modules')
