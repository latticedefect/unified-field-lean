"""Writes Vendor/Whole/Dec19/MordellWeil/*.lean from upstream/ (run from the repository root).

Two sources, both byte-identical under upstream/:
* upstream/mathlib_d13f23b/  Mathlib at d13f23b723b8 (the pin of the Sutherland edition), only the files that differ from
  our pin 0df444a. Four tree modules `Mathlib*.lean` carry, verbatim, the declarations of those files that our pin lacks
  and that the canonical height needs. Each block is cut by anchor lines, never retyped.
* upstream/sutherland/        AndrewVSutherland/alpoge-anon-claude @91ea0fd9, project 10: the closure of
  `Corollaries.powIdentityAddIdentity` (7 files). Each copy is the upstream text with these changes, each marked `-- PORT:`:
  1. `public import P.<...>.<File>` becomes the tree module of that file;
  2. the declarations are wrapped in `namespace Alpoge` after the `public section` line, as in
     intake/raw/plans_2026-12-13/alpoge_statements/prepare.py, so every name is `Alpoge.<...>`;
  3. the root file imports `MathlibNaiveHeight` (at their pin `import Mathlib` has it);
  4. EDITS: (file, upstream text, ours) repairs for the difference between their Mathlib and ours.
Usage: /usr/bin/python3 -I intake/raw/plans_2026-12-19/mordell_weil/prepare.py
"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
OUT = os.path.join(ROOT, 'Vendor', 'Whole', 'Dec19', 'MordellWeil')
MOD = 'Vendor.Whole.Dec19.MordellWeil'
ML = os.path.join(HERE, 'upstream', 'mathlib_d13f23b', 'Mathlib')
SU = os.path.join(HERE, 'upstream', 'sutherland', 'projects', '10-szpiro-over-rationals', 'src')
os.makedirs(OUT, exist_ok=True)

def lines_of(path):
    return open(path, encoding='utf-8').read().split('\n')

def idx(ls, text, start=0):
    hits = [i for i in range(start, len(ls)) if ls[i] == text]
    assert hits, text
    return hits[0]

def cut(ls, first, stop, start=0):
    """Lines from the one equal to `first` up to, not including, the next one equal to `stop`."""
    a = idx(ls, first, start)
    b = idx(ls, stop, a + 1)
    return ls[a:b]

def write(name, text):
    open(os.path.join(OUT, name + '.lean'), 'w', encoding='utf-8').write(text.rstrip('\n') + '\n')

COPY = '''/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/'''
def head(src, what):
    return (f'-- PORT: from Mathlib `{src}` at d13f23b723b8a846827a245b89c10fc7d3f11612, the declarations our pin 0df444a lacks\n'
            f'-- ({what}); each block verbatim. Written by intake/raw/plans_2026-12-19/mordell_weil/prepare.py.')

# ---- Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula ----
f = lines_of(os.path.join(ML, 'AlgebraicGeometry', 'EllipticCurve', 'Affine', 'Formula.lean'))
ctx = cut(f, 'universe r s u v w', '/-! ## Negation formulae in affine coordinates -/')
blk = cut(f, '/-- The explicit formula for the `x`-coordinate of `P + Q` when `P ≠ ±Q`. -/', 'end slope')
write('MathlibFormula', '\n'.join([
    'module', '', 'public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula', '',
    COPY.replace('Michael Stoll. All rights reserved.', 'Michael Stoll. All rights reserved.').replace(
        'Authors: Michael Stoll', 'Authors: David Kurniadi Angdinata, Michael Stoll'),
    head('AlgebraicGeometry/EllipticCurve/Affine/Formula.lean', 'the duplication formulae on the x-coordinate'), '',
    '@[expose] public section', ''] + ctx + ['section slope', '', 'variable [DecidableEq F]', ''] + blk +
    ['end slope', '', 'end Affine', '', 'end WeierstrassCurve']))

# ---- Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point ----
p = lines_of(os.path.join(ML, 'AlgebraicGeometry', 'EllipticCurve', 'Affine', 'Point.lean'))
ctx = cut(p, 'universe r s u v w', '/-! ## The affine coordinate ring -/')
a = idx(p, 'lemma xRep_eq_xRep_iff {P Q : W.Point} : P.xRep = Q.xRep ↔ P = Q ∨ P = -Q := by')
blk = cut(p, 'variable [DecidableEq F]', 'end Affine', a)
write('MathlibPoint', '\n'.join([
    'module', '', 'public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point',
    f'public import {MOD}.MathlibFormula', '',
    COPY.replace('Authors: Michael Stoll', 'Authors: David Kurniadi Angdinata, Michael Stoll'),
    head('AlgebraicGeometry/EllipticCurve/Affine/Point.lean', '`xRep` of sums and differences, finite fibres of `xRep`'), '',
    '@[expose] public section', '', 'open Module Polynomial', ''] + ctx + ['namespace Point', ''] + blk +
    ['end Affine', '', 'end WeierstrassCurve']))

# ---- Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap ----
s = lines_of(os.path.join(ML, 'AlgebraicGeometry', 'EllipticCurve', 'Affine', 'AddSubMap.lean'))
eq = cut(s, 'lemma sym2x_eq {P Q : W\'.Point} :', '@[simp]')
blk = cut(s, 'open Nat in', 'end WeierstrassCurve.Affine.Point')
write('MathlibAddSubMap', '\n'.join([
    'module', '', 'public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap',
    '-- PORT: `sym2x` is not `@[expose]`; in their file these lemmas sit beside it, here they need its private scope',
    'import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap',
    'public import Mathlib.Algebra.MvPolynomial.CommRing', f'public import {MOD}.MathlibPoint', '', COPY,
    head('AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean',
         '`sym2x_eq`, the two `simp` attributes, `sym2x (P + Q) (P - Q)` through `addSubMap`'), '',
    'public section', '', 'namespace WeierstrassCurve.Affine.Point', '',
    "variable {R : Type*} [CommRing R] {W' : Affine R}", ''] + eq +
    ['attribute [simp] sym2x_neg_left sym2x_neg_right  -- PORT: `@[simp]` on the two lemmas at their pin', ''] + blk +
    ['end WeierstrassCurve.Affine.Point']))

# ---- Mathlib.NumberTheory.Height.EllipticCurve ----
h = lines_of(os.path.join(ML, 'NumberTheory', 'Height', 'EllipticCurve.lean'))
body = cut(h, 'public section', '@[deprecated (since := "2026-09-05")] alias')
doc = cut(h, '/-!', 'public section')
write('MathlibNaiveHeight', '\n'.join([
    'module', '', f'public import {MOD}.MathlibAddSubMap', 'public import Mathlib.GroupTheory.Descent',
    'public import Mathlib.NumberTheory.Height.MvPolynomial', 'public import Mathlib.Order.Northcott', '', COPY,
    head('NumberTheory/Height/EllipticCurve.lean', 'the naive height, the approximate parallelogram law, Northcott'),
    '-- PORT: their closing `@[deprecated] alias WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le` is left',
    '-- out: at our pin that name is the theorem of `Mathlib.NumberTheory.Height.EllipticCurve` itself.', ''] + doc + body))

# ---- the Sutherland edition, project 10 ----
FILES = ['P/AbcPolynomialMethod/NumberFieldAbcTriples/CoprimeRadicalCondition.lean',
         'P/AbcPolynomialMethod/AbcStatements/NaturalAndRelativeAbc.lean',
         'P/AbcPolynomialMethod/AbcStatements/SharpInequalityAt.lean',
         'P/DiophantineApplications/SuperellipticHeights/Superelliptic.lean',
         'P/SzpiroConjecture/MinimalDiscriminants/WeierstrassCurveHeightOneSpectrum.lean',
         'P/SzpiroConjecture/CanonicalHeightBounds/NegCubicDiscr.lean',
         'P/SzpiroConjecture/CanonicalHeightBounds/PowIdentityAddIdentity.lean']
EDITS = []
bases = [os.path.basename(x)[:-5] for x in FILES]
assert len(set(bases)) == len(bases)
for rel in FILES:
    name = os.path.basename(rel)[:-5]
    ls = lines_of(os.path.join(SU, rel))
    assert ls[0].strip() == 'module', rel
    for i, l in enumerate(ls):
        m = re.match(r'^(public )?import P\.([\w.]+)$', l)
        if m:
            b = m.group(2).split('.')[-1]
            assert b in bases, (rel, l)
            ls[i] = f'{m.group(1) or ""}import {MOD}.{b}  -- PORT: their `P.{m.group(2)}`'
    if name == 'CoprimeRadicalCondition':
        k = idx(ls, 'public import Mathlib')
        ls.insert(k + 1, f'public import {MOD}.MathlibNaiveHeight  -- PORT: at their pin `Mathlib` has the naive height')
    k = next(i for i, l in enumerate(ls) if l in ('@[expose] public section', 'public section'))
    ls.insert(k + 1, '\nnamespace Alpoge  -- PORT: every name of this file is under `Alpoge`')
    t = (f'-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/{rel}\n'
         '-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by\n'
         '-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.\n')
    # the comment block must come after `module`
    t = ls[0] + '\n' + t + '\n'.join(ls[1:]).rstrip('\n') + '\n\nend Alpoge  -- PORT: see the namespace line\n'
    for (ef, x, y) in EDITS:
        if ef == name:
            assert t.count(x) == 1, (name, x)
            t = t.replace(x, y)
    write(name, t)
print('written', sorted(os.listdir(OUT)))
