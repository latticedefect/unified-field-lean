"""Writes Vendor/Whole/Dec19/MordellWeil/*.lean from upstream/ (run from the repository root).

Two sources, both byte-identical under upstream/:
* upstream/mathlib_d13f23b/  Mathlib at d13f23b723b8 (the pin of the Sutherland edition), only the files that differ from
  our pin 0df444a. Four tree modules `Mathlib*.lean` carry, verbatim, the declarations of those files that our pin lacks
  and that the canonical height needs. Each block is cut by anchor lines, never retyped.
* upstream/sutherland/        AndrewVSutherland/alpoge-anon-claude @91ea0fd9, project 10: the closure of
  `Corollaries.powIdentityAddIdentity` (7 files, Third pass) and of Alpöge's four implications (`oneBound_152`,
  `oneBoundAddPos`, `hpropHdetHsubDepth`, `rangeFilter_36`; 55 files with those 7, Fifth pass). Each copy is the upstream text with these changes, each marked `-- PORT:`:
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
    path = os.path.join(OUT, name + '.lean')
    text = text.rstrip('\n') + '\n'
    if os.path.exists(path) and open(path, encoding='utf-8').read() == text:
        return  # unchanged: keep the file's time, so its build stays fresh
    open(path, 'w', encoding='utf-8').write(text)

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
FILES = [  # import order; the closure of `oneBound_152`, `oneBoundAddPos` and `hpropHdetHsubDepth`, `rangeFilter_36` (Fifth pass)
    'P/AbcPolynomialMethod/NumberFieldAbcTriples/CoprimeRadicalCondition.lean',
    'P/AbcPolynomialMethod/AbcStatements/NaturalAndRelativeAbc.lean',
    'P/AbcPolynomialMethod/AbcStatements/SharpInequalityAt.lean',
    'P/DiophantineApplications/SuperellipticHeights/Superelliptic.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/WeierstrassCurveHeightOneSpectrum.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/NegCubicDiscr.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/CorollariesCondition.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/AddEquivOfBijective.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/CastRingHomMvPolynomial.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/Corollaries.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/Corollaries3.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/Corollaries4.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/CorollariesCondition2.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/GcdDvdLeftGcdDvdRight.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/GcdGcdDvdLeft.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/HDPowIdentity.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/XRepConditionCondition.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/PrimeConditionCondition.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/HEHaffine.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/HaffineLog.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/HzeroWeierstrassCurve.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/LogMaxHstep.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/PowIdentityAddIdentity.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/NormPosIffEqOrNe.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/OneNeZeroXRep.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/NotIsCoprimeZeroZero.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/PowDivisibilityPowLePowRight.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/PrimePadicValInt.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/HpropHdet.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/MaxLogMax.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/LogLogMax.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/SubmoduleExtSublatticeSub.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/LogMaxSubset.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/OnePosLog.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/PrimePadicValuation.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/TotalWeightLog.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/HsubDepth.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/SubEqAddNeg.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/PushNot.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/LogHdisc.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/RangeFilter.lean',
    'P/SzpiroConjecture/CanonicalHeightBounds/HaffineLogLogHdisc.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/QualitativeNaturalAbc.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/GcdGcdPosOfNeZeroLeft.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/SubNeZeroMax.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/AddPos.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/SubNeZeroOneLeIffNeZero.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/DivLtIffMax.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/CRelationKey.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/OnePosFindGreatest.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/DivPosDivLtIff.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/LeTransMax.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/OnePosFiniteIcc.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/OnePosFinrank.lean',
    'P/SzpiroConjecture/MinimalDiscriminants/AbcStatementQualitativeNaturalAbc.lean',
]
SEC = re.compile(r'^\s*(?:@\[expose\]\s+)?(?:public\s+)?(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$')
END = re.compile(r'^\s*end(?:\s+(\S+))?\s*(?:--.*)?$')
NS = re.compile(r'^\s*namespace\s+(\S+)')
def close_open_sections(t):
    """Sections their file leaves open (Lean closes them at the end of a file) would stand inside `namespace Alpoge`
    at our `end Alpoge`; close them first."""
    ls = t.split('\n')
    stack = []
    for i, l in enumerate(ls):
        if l.startswith('end Alpoge  -- PORT'):
            closes = []
            while stack and stack[-1] != 'Alpoge':
                stack.pop()
                closes.append('end  -- PORT: closes a section their file leaves open, before `end Alpoge`')
            return '\n'.join(ls[:i] + closes + ([''] if closes else []) + ls[i:])
        m = NS.match(l)
        if m:
            stack.extend(m.group(1).split('.')) if m.group(1) == 'Alpoge' else stack.append(m.group(1)); continue
        m = SEC.match(l)
        if m:
            stack.append(m.group(1)); continue
        m = END.match(l)
        if m and stack:
            stack.pop()
    return t

RENAMES = [  # (their name, ours, why): a Mathlib lemma renamed between d13f23b and our pin, same statement
    ('Finset.prod_le_prod₀', 'Finset.prod_le_prod', 'GroupWithZero/Finset; same hypotheses `0 ≤ f i`, `f i ≤ g i`'),
    ('Finset.prod_le_prod', "Finset.prod_le_prod'", 'their ordered-monoid lemma, one hypothesis `f i ≤ g i`'),
    ('Finset.prod_le_prod_of_subset_of_one_le', "Finset.prod_le_prod_of_subset_of_one_le'",
     'their ordered-monoid lemma; ours unprimed asks `0 ≤ f i` as well'),
    ('ite_eq_left', 'if_pos', 'their core `ite_eq_left (h : c) : ite c t e = t`; ours has only `if_pos`'),
    ('ite_eq_right', 'if_neg', 'their core `ite_eq_right (h : ¬c) : ite c t e = e`; ours has only `if_neg`'),
]

EDITS = [  # (file, upstream text, ours): repairs for the difference between their Mathlib (d13f23b) and ours (0df444a)
    ('Corollaries4', 'rw [smul_zero] at h',
     'rw [zsmul_zero] at h  -- PORT: their `smul_zero`; at our pin `ℤ • 0` on points is `ZSMul`, not `SMulZeroClass`'),
    ('OneNeZeroXRep', '    rw [smul_zero, Affine.Point.xRep_zero]',
     '    rw [nsmul_zero, Affine.Point.xRep_zero]  -- PORT: their `smul_zero`; at our pin `ℕ • 0` on points needs `nsmul_zero`'),
]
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
    sec = [i for i, l in enumerate(ls) if l in ('@[expose] public section', 'public section')]
    if sec:
        ls.insert(sec[0] + 1, '\nnamespace Alpoge  -- PORT: every name of this file is under `Alpoge`')
    else:  # six files have no section line and mark each declaration `public`
        k = next(i for i, l in enumerate(ls) if l.startswith('namespace '))
        ls.insert(k, 'namespace Alpoge  -- PORT: every name of this file is under `Alpoge`\n')
    t = (f'-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/{rel}\n'
         '-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by\n'
         '-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.\n')
    # the comment block must come after `module`
    body = '\n'.join(ls[1:]).rstrip('\n')
    if body.split('\n')[-1] == 'end':  # a bare `end` closes their `public section`: `Alpoge` closes inside it
        body = body[:-len('end')].rstrip('\n') + '\n\nend Alpoge  -- PORT: see the namespace line\n\nend'
        t = ls[0] + '\n' + t + body + '\n'
    else:
        t = ls[0] + '\n' + t + body + '\n\nend Alpoge  -- PORT: see the namespace line\n'
    t = close_open_sections(t)
    # one pass over all names at once, so that a name renamed into another is not renamed again
    names = sorted(RENAMES, key=lambda r: -len(r[0]))
    pat = r"(?<![\w.'])(" + '|'.join(re.escape(x) for x, _, _ in names) + r")(?![\w'₀₁₂₃₄₅₆₇₈₉])"
    ren = {x: (y, why) for x, y, why in RENAMES}
    found = []
    def sub(m):
        found.append(m.group(1))
        return ren[m.group(1)][0]
    body, _, notes = t.partition('\n-- PORT: `')  # never rename inside the notes this loop writes
    body = re.sub(pat, sub, body)
    t = body + ('\n-- PORT: `' + notes if notes else '')
    for x in dict.fromkeys(found):
        t = t.rstrip('\n') + f'\n-- PORT: `{x}` is `{ren[x][0]}` at our pin ({ren[x][1]}); replaced throughout this file\n'
    for (ef, x, y) in EDITS:
        if ef == name:
            assert t.count(x) == 1, (name, x)
            t = t.replace(x, y)
    write(name, t)
print('written', sorted(os.listdir(OUT)))
