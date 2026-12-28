"""Import edits for Ports/AxiomWeil (AxiomMath/Weil @ 27cdb20 with AxiomMath/Stacks @ 012108f), 2026-12-27.

Tom: "AxiomMath/Weil first", "Port the 980-file Weil copy to discharge the tree's WeilConjecturesStatement".

The port's Mathlib is 16edf57 (2026-09-01); ours is 0df444a (2026-08-21). Of the Mathlib modules the cone imports, 33 are newer
than our pin. Sixteen are moves of code we have under the old path (git: the creating commit deletes it there, or a
`deprecated_module` stub at the old path imports the new one): those imports are redirected (REDIRECT). Seventeen are new
code: they are copied from Mathlib 16edf57 as shims under `WeilPortMathlib.*` (the `Mathlib.*` names belong to the Mathlib
package) and imports are pointed there (SHIM). Each edited import line ends with `-- PORT:`.

Usage (repository root): /opt/homebrew/bin/python3 -I scripts/weil_port_edits.py Ports/AxiomWeil <mathlib-16edf57 shim source dir>
The shim source dir holds the 17 files as fetched (`<dir>/Mathlib/...`). Prints counts; idempotent.
"""
import os, re, sys

REDIRECT = {
    'Mathlib.Basic.Countable.Defs': 'Mathlib.Data.Countable.Defs',
    'Mathlib.Basic.Countable.Small': 'Mathlib.Data.Countable.Small',
    'Mathlib.Basic.Finite.Defs': 'Mathlib.Data.Finite.Defs',
    'Mathlib.Basic.Finite.Sigma': 'Mathlib.Data.Finite.Sigma',
    'Mathlib.Basic.Finite.Sum': 'Mathlib.Data.Finite.Sum',
    'Mathlib.Basic.NNReal.Defs': 'Mathlib.Data.NNReal.Defs',
    'Mathlib.CategoryTheory.Sites.Sieves.Basic': 'Mathlib.CategoryTheory.Sites.Sieves',
    'Mathlib.CategoryTheory.Sites.Sieves.Functoriality': 'Mathlib.CategoryTheory.Sites.Sieves',
    'Mathlib.CategoryTheory.Sites.Sieves.Presieve': 'Mathlib.CategoryTheory.Sites.Sieves',
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan': 'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts',
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts': 'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts',
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair': 'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts',
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison': 'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts',
    'Mathlib.Data.ENat.Monoid': 'Mathlib.Data.ENat.Basic',
    'Mathlib.Data.ENat.SuccOrder': 'Mathlib.Data.ENat.Basic',
    'Mathlib.Topology.Algebra.Group.Subgroup': 'Mathlib.Topology.Algebra.Group.Basic',
}
SHIM = [
    'Mathlib.Algebra.Category.ModuleCat.Ext.Baer',
    'Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing',
    'Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule',
    'Mathlib.Algebra.Homology.HomologicalComplexKernels',
    'Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules',
    'Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules',
    'Mathlib.CategoryTheory.Filtration.Basic',
    'Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated',
    'Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift',
    'Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated',
    'Mathlib.CategoryTheory.Galois.FullSubcategory',
    'Mathlib.CategoryTheory.ObjectProperty.FiniteLimits',
    'Mathlib.LinearAlgebra.ExteriorAlgebra.Product',
    'Mathlib.Logic.Equiv.Sigma',
    'Mathlib.RingTheory.MvPowerSeries.Ideal',
    'Mathlib.Tactic.Echelon.Core',
    'Mathlib.Tactic.Echelon.Zsqrtd',
]
SHIM_PREFIX = 'WeilPortMathlib'
IMP = re.compile(r'^(\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?)(Mathlib(?:\.[A-Za-z0-9_]+)+)(\s*)$')


def target(m):
    if m in REDIRECT:
        return REDIRECT[m]
    if m in SHIM:
        return SHIM_PREFIX + m[len('Mathlib'):]
    return None


def edit(text):
    out, seen, changed = [], set(), 0
    for line in text.split('\n'):
        core = line.split('--')[0].rstrip()
        mm = IMP.match(core)
        if mm and target(mm.group(2)):
            new = mm.group(1) + target(mm.group(2))
            changed += 1
            if new in seen:
                continue
            seen.add(new)
            out.append(new + '  -- PORT: was ' + mm.group(2))
            continue
        if mm:
            seen.add(core)
        out.append(line)
    return '\n'.join(out), changed


def main():
    port, shimsrc = sys.argv[1], sys.argv[2]
    nfiles = nlines = 0
    for m in SHIM:
        src = os.path.join(shimsrc, *m.split('.')) + '.lean'
        dst = os.path.join(port, SHIM_PREFIX, *m.split('.')[1:]) + '.lean'
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if not os.path.exists(dst):
            with open(src, encoding='utf-8') as f:
                t = f.read()
            with open(dst, 'w', encoding='utf-8') as f:
                f.write('-- PORT: Mathlib 16edf57 `' + m + '`, a module newer than our pin (0df444a), as a shim.\n' + t)
    for root, _, files in os.walk(port):
        for fn in files:
            if not fn.endswith('.lean'):
                continue
            p = os.path.join(root, fn)
            with open(p, encoding='utf-8') as f:
                t = f.read()
            new, c = edit(t)
            if c:
                with open(p, 'w', encoding='utf-8') as f:
                    f.write(new)
                nfiles += 1
                nlines += c
    print(f'{len(SHIM)} shims; {nlines} import lines redirected in {nfiles} files')


if __name__ == '__main__':
    main()
