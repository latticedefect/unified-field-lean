"""Writes Vendor/Whole/Dec19/MordellWeil/Stoll/**.lean and MathlibUnitsModPow.lean from upstream/ (run from the repository root).

Sources, byte-identical under upstream/:
* upstream/stoll/            MichaelStollBayreuth/EllipticCurves @3e6f71825694 (Apache-2.0, Lean v4.37.0-rc2, Mathlib b9f57494):
  the import closure of `WeierstrassCurve.Affine.fg_point_of_numberField` (10 files).
* upstream/mathlib_b9f5749/  Mathlib at b9f574942daf: the modules of that closure that our pin 0df444a does not have.

Each tree file is the upstream text with these changes, each marked `-- PORT:`:
1. `import EllipticCurves.<X>` becomes `Vendor.Whole.Dec19.MordellWeil.Stoll.<X>`;
2. a Mathlib module our pin lacks becomes the module that holds its declarations here (IMPORT_MAP);
3. EDITS: (file, upstream text, ours) for the differences between Mathlib b9f57494 / Lean v4.37 and Mathlib 0df444a / Lean
   v4.33.1. A name that is absent at our pin is mapped to the name our pin has for the same statement; no line is dropped.
Usage: /usr/bin/python3 -I intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py
"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
OUT = os.path.join(ROOT, 'Vendor', 'Whole', 'Dec19', 'MordellWeil')
MOD = 'Vendor.Whole.Dec19.MordellWeil'
ST = os.path.join(HERE, 'upstream', 'stoll')
MB = os.path.join(HERE, 'upstream', 'mathlib_b9f5749')
OURS = os.path.join(ROOT, '.lake', 'packages', 'mathlib')
sys.path.insert(0, HERE)
from stoll_edits import EDITS, EXTRA_IMPORTS, REPLACE_ALL  # (file, upstream text, ours); {file: [import lines]}

ADIC = 'Mathlib.RingTheory.DedekindDomain.AdicValuation'
IMPORT_MAP = {
    'Mathlib.GroupTheory.QuotientGroup.UnitsModPow': [f'{MOD}.MathlibUnitsModPow'],
    ADIC + '.Valuation': [ADIC],
    ADIC + '.Completion': [ADIC],
    # their `Ramification` file is our `NumberTheory/RamificationInertia/Valuation.lean` (`valuation_liesOver` there, with
    # `v.asIdeal.ramificationIdx' w.asIdeal` for their `w.asIdeal.ramificationIdx A`)
    ADIC + '.Ramification': [ADIC, 'Mathlib.NumberTheory.RamificationInertia.Valuation'],
    'Mathlib.NumberTheory.Height.EllipticCurve': ['Mathlib.NumberTheory.Height.EllipticCurve', f'{MOD}.MathlibNaiveHeight'],
}
FILES = ['Mathlib/Basic', 'Mathlib/Polynomial', 'Mathlib/FractionalIdeal', 'Mathlib/SIntegers', 'Mathlib/SelmerGroup',
         'Mathlib/NumberField', 'VariableChange', 'DescentMap', 'WeakMordellWeil', 'MordellWeil']

def exists_ours(mod):
    return os.path.exists(os.path.join(OURS, mod.replace('.', '/') + '.lean'))

def port(text, name, src_note, own_prefix=None):
    ls = text.split('\n')
    seen = set()
    out = []
    for l in ls:
        m = re.match(r'^((?:public )?(?:meta )?import (?:all )?)([\w.]+)\s*$', l)
        if not m:
            out.append(l); continue
        kw, mod = m.group(1), m.group(2)
        if own_prefix and mod.startswith(own_prefix + '.'):
            new = [f'{MOD}.Stoll.' + mod[len(own_prefix) + 1:]]
        elif mod in IMPORT_MAP:
            new = IMPORT_MAP[mod]
        else:
            assert exists_ours(mod), (name, mod)
            out.append(l); continue
        for n in new:
            if (kw, n) in seen: continue
            seen.add((kw, n))
            out.append(f'{kw}{n}  -- PORT: their `{mod}`')
    k = max(i for i, l in enumerate(out) if re.match(r'^((public )?(meta )?import )', l))
    for extra in EXTRA_IMPORTS.get(name, []):
        k += 1
        out.insert(k, extra + '  -- PORT: added')
    t = '\n'.join(out)
    assert out[0].strip().startswith('/-') or out[0].strip() == 'module', name
    # the note goes after the copyright block and `module`
    i = next(i for i, l in enumerate(out) if l.strip() == 'module')
    out = t.split('\n')
    out.insert(i + 1, src_note)
    t = '\n'.join(out).rstrip('\n') + '\n'
    for (ef, a, b) in EDITS:
        if ef == name:
            assert t.count(a) == 1, (name, a, t.count(a))
            t = t.replace(a, b)
    notes = []
    for (ef, a, b, k, note) in REPLACE_ALL:
        if ef == name:
            assert t.count(a) == k, (name, a, t.count(a), k)
            t = t.replace(a, b)
            notes.append(f'-- PORT: every `{a}` (x{k}) is `{b}`: {note}')
    if notes:
        t = t.replace(src_note, src_note + '\n' + '\n'.join(notes), 1)
    return t

def write(rel, t):
    p = os.path.join(OUT, rel + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w', encoding='utf-8').write(t.rstrip('\n') + '\n')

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

# ---- MathlibUnits: declarations of Mathlib b9f57494 on units that our pin lacks, cut by anchor lines ----
cu = lines_of(os.path.join(MB, 'Mathlib', 'Algebra', 'Group', 'Commute', 'Units.lean'))
eu = lines_of(os.path.join(MB, 'Mathlib', 'Algebra', 'Group', 'Units', 'Equiv.lean'))
blk = cut(cu, '/-- The unit `a` is an `n`-th power in `Mˣ` if and only if `a` is an `n`-th power in `M`. -/',
          'lemma isUnit_pow_iff_of_not_isUnit (hx : ¬ IsUnit a) {n : ℕ} :')
md = cut(eu, '/-- A multiplicative equivalence of monoids defines a multiplicative equivalence', 'def mapEquiv (h : M ≃* N) : Mˣ ≃* Nˣ :=')
assert md[2].startswith('@[to_additive') and md[-1].endswith('-/]'), md
write('MathlibUnits', '\n'.join(cu[:5] + [
    'module', '', 'public import Mathlib.Algebra.Group.Commute.Units', 'public import Mathlib.Algebra.Group.Units.Equiv', '',
    '-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6, the declarations on units our pin 0df444a lacks:',
    '-- `exists_unit_eq_pow_iff` (and its additive twin), verbatim from `Algebra/Group/Commute/Units.lean`; and the',
    '-- `@[to_additive]` attributes their `Algebra/Group/Units/Equiv.lean` puts on `Units.mapEquiv`, `Units.mapEquiv_symm`,',
    '-- `Units.coe_mapEquiv` (our pin has the three declarations without them, so `AddUnits.mapEquiv` is missing here).',
    '-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.', '',
    '@[expose] public section', '', 'variable {M : Type*}', '', 'section Monoid',
    'variable [Monoid M] {n : ℕ} {a b : M} {u u₁ u₂ : Mˣ}', ''] + blk + ['end Monoid', '',
    'variable {N : Type*}', '', 'namespace Units', '', 'variable [Monoid M] [Monoid N]', '',
    '-- PORT: their `@[to_additive /-- ... -/] def mapEquiv` and `@[to_additive (attr := simp)]` on `mapEquiv_symm`,',
    '-- `coe_mapEquiv`. Our pin has the three without `to_additive`, and `attribute [to_additive]` cannot translate',
    '-- them after the fact (the auxiliary `mapEquiv._proof_1` and the imported theorem bodies are not visible), so the',
    '-- additive twins are written as the image of their bodies under `to_additive` (Units → AddUnits, `*` → `+`), and',
    '-- `to_additive existing` links each pair, which is what their attribute does.',
    'end Units', '', 'namespace AddUnits', '', 'variable [AddMonoid M] [AddMonoid N]', ''] +
    ['/-- ' + md[2].split('/-- ', 1)[1], md[3][:-1]] + ['def mapEquiv (h : M ≃+ N) : AddUnits M ≃+ AddUnits N :=',
    '  { map h.toAddMonoidHom with',
    '    invFun := map h.symm.toAddMonoidHom,',
    '    left_inv := fun u => ext <| h.left_inv u,',
    '    right_inv := fun u => ext <| h.right_inv u }', '',
    '@[simp]', 'theorem mapEquiv_symm (h : M ≃+ N) : (mapEquiv h).symm = mapEquiv h.symm :=', '  rfl', '',
    '@[simp]', 'theorem coe_mapEquiv (h : M ≃+ N) (x : AddUnits M) : (mapEquiv h x : N) = h x :=', '  rfl', '',
    'end AddUnits', '', 'attribute [to_additive existing] Units.mapEquiv Units.mapEquiv_symm Units.coe_mapEquiv']))

# ---- MathlibQuotientGroup: `QuotientGroup.map_injective_iff` (and its additive twin), Mathlib b9f57494 ----
qd = lines_of(os.path.join(MB, 'Mathlib', 'GroupTheory', 'QuotientGroup', 'Defs.lean'))
a = idx(qd, 'theorem map_injective_iff (M : Subgroup H) [M.Normal] (f : G →* H) (h : N ≤ M.comap f) :') - 1
assert qd[a] == '@[to_additive]'
blk = qd[a:idx(qd, '', a)]
write('MathlibQuotientGroup', '\n'.join(qd[:5] + [
    'module', '', 'public import Mathlib.GroupTheory.QuotientGroup.Defs', '',
    '-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `GroupTheory/QuotientGroup/Defs.lean`, the declaration',
    '-- our pin 0df444a lacks: `QuotientGroup.map_injective_iff`, verbatim with its context lines.',
    '-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.', '',
    '@[expose] public section', '', 'namespace QuotientGroup', '',
    qd[idx(qd, 'variable {G H I M : Type*} [Group G] [Group H] [Monoid M] {N : Subgroup G}')], '',
    qd[idx(qd, 'variable (N) [nN : N.Normal]')], ''] + blk + ['', 'end QuotientGroup']))

def mathlib_module(name, src, imports, what, body):
    """A tree module `Mathlib<name>` holding declarations of Mathlib b9f57494 `src` that our pin lacks; `body` is lines
    cut from that file (context lines and declaration blocks), never retyped."""
    ls = lines_of(os.path.join(MB, src))
    t = '\n'.join(ls[:5] + ['module', ''] + imports + ['',
        f'-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `{src[len("Mathlib/"):]}`, the declarations our pin',
        f'-- 0df444a lacks ({what}), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.',
        '-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.', '', '@[expose] public section', ''] +
        body)
    for (ef, a, b) in EDITS:
        if ef == 'Mathlib' + name:
            assert t.count(a) == 1, (name, a, t.count(a))
            t = t.replace(a, b)
    write('Mathlib' + name, t)

# ---- MathlibPolynomialDiv: `Polynomial.add_divByMonic` ----
dv = lines_of(os.path.join(MB, 'Mathlib', 'Algebra', 'Polynomial', 'Div.lean'))
mathlib_module('PolynomialDiv', 'Mathlib/Algebra/Polynomial/Div.lean', ['public import Mathlib.Algebra.Polynomial.Div'],
    '`Polynomial.add_divByMonic` and the private lemma it is the first half of',
    [dv[idx(dv, 'open AddMonoidAlgebra Polynomial')], '', dv[idx(dv, 'namespace Polynomial')], '',
     dv[idx(dv, 'universe u v w z')], '', dv[idx(dv, 'variable {R : Type u} {S : Type v} {a b : R} {n : ℕ}')], '',
     dv[idx(dv, 'variable [CommRing R] {p p₁ p₂ q : R[X]}')], ''] +
    cut(dv, 'private lemma add_divByMonic_modByMonic (p₁ p₂ : R[X]) :', 'lemma add_modByMonic (p₁ p₂ : R[X]) : (p₁ + p₂) %ₘ q = p₁ %ₘ q + p₂ %ₘ q :=') +
    ['end Polynomial'])

# ---- MathlibToLin: `LinearMap.toMatrix_prod_eq_fromBlocks` ----
tl = lines_of(os.path.join(MB, 'Mathlib', 'LinearAlgebra', 'Matrix', 'ToLin.lean'))
a = idx(tl, 'section ToMatrix')
mathlib_module('ToLin', 'Mathlib/LinearAlgebra/Matrix/ToLin.lean', ['public import Mathlib.LinearAlgebra.Matrix.ToLin'],
    '`LinearMap.toMatrix_prod_eq_fromBlocks`',
    [tl[idx(tl, 'open LinearMap Matrix Module Set Submodule')], '', 'section ToMatrix', ''] +
    tl[idx(tl, 'variable {R : Type*} [CommSemiring R]', idx(tl, 'end Finite')):][:4] + [''] +
    [tl[idx(tl, 'variable [Fintype m]', idx(tl, 'end Finite'))], ''] +
    cut(tl, 'variable {m\' n\' M₁\' M₂\' : Type*} [Finite n\'] [Finite m\'] [AddCommMonoid M₁\'] [AddCommMonoid M₂\']', '', a) + [''] +
    [tl[idx(tl, 'variable [DecidableEq m]', idx(tl, 'lemma Matrix.toLin_fromRows (A : Matrix n\' n R) (B : Matrix m\' n R) :'))], ''] +
    cut(tl, '/-- Disambiguation: This statement is about maps between product modules. For the statement about',
        'lemma Matrix.toLin_fromBlocks (A : Matrix n\' n R) (B : Matrix n\' m R) (C : Matrix m\' n R)') +
    ['end ToMatrix'])

# ---- MathlibClassGroup: `ClassGroup.isPrincipal_pow_card` ----
cg = lines_of(os.path.join(MB, 'Mathlib', 'RingTheory', 'ClassGroup', 'Basic.lean'))
mathlib_module('ClassGroup', 'Mathlib/RingTheory/ClassGroup/Basic.lean', ['public import Mathlib.RingTheory.ClassGroup.Basic'],
    '`ClassGroup.mk0_pow_eq_one_iff`, `ClassGroup.isPrincipal_pow_card`',
    [cg[idx(cg, 'variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]')], '',
     cg[idx(cg, 'open scoped nonZeroDivisors')], '', cg[idx(cg, 'open IsLocalization IsFractionRing FractionalIdeal Units')], '',
     cg[idx(cg, 'variable [IsDomain R]')], ''] +
    cut(cg, '/-- A power of the class of an ideal is trivial if and only if that power of the ideal is',
        '/-- An ideal is principal if a power coprime to the class number is principal. -/') +
    cut(cg, '/-- Every ideal raised to the power of the class number is principal.', 'section MulEquiv'))

# ---- MathlibSelmerGroup: the Selmer-group API of Mathlib b9f57494 that our pin lacks ----
sg = lines_of(os.path.join(MB, 'Mathlib', 'RingTheory', 'DedekindDomain', 'SelmerGroup.lean'))
a = cut(sg, 'theorem valuationOfNeZero_eq_iff {x : Kˣ} {m : Multiplicative ℤ} :', 'theorem valuation_of_unit_eq (x : Rˣ) :')
assert a[-1] == '@[simp]'
b = cut(sg, 'theorem valuationOfNeZeroMod_mk (n : ℕ) (x : Kˣ) :', 'theorem valuation_of_unit_mod_eq (n : ℕ) (x : Rˣ) :')
assert sg[idx(sg, 'theorem valuationOfNeZeroMod_mk (n : ℕ) (x : Kˣ) :') - 1] == '@[simp]'
mathlib_module('SelmerGroup', 'Mathlib/RingTheory/DedekindDomain/SelmerGroup.lean',
    ['public import Mathlib.RingTheory.DedekindDomain.SelmerGroup', f'public import {MOD}.MathlibUnitsModPow'],
    '`valuationOfNeZero_eq_iff`, `toAdd_valuationOfNeZero_eq_log`, `valuationOfNeZero_surjective`, '
    '`valuationOfNeZeroMod_mk`, `valuationOfNeZeroMod_mk_eq_one_iff`, the notation `K⟮S, n⟯` (theirs is `scoped`, ours '
    '`local` to that file), `mem_selmerGroup_iff`, `mk_mem_selmerGroup_iff`; at our pin `valuationOfNeZero` and '
    '`valuationOfNeZeroMod` have other definitions, equal as maps',
    [sg[idx(sg, 'local notation K "/" n => Units.ModPow K n')], '', 'namespace IsDedekindDomain', '', 'noncomputable section', '',
     'open WithZero', '', 'universe u v', '',
     sg[idx(sg, 'variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type v} [Field K]')],
     sg[idx(sg, 'variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type v} [Field K]') + 1], '',
     'namespace HeightOneSpectrum', ''] + a[:-1] + ['@[simp]'] + b + ['end HeightOneSpectrum', '',
     sg[idx(sg, 'variable {S S\' : Set <| HeightOneSpectrum R} {n : ℕ}')], ''] +
    cut(sg, '-- TODO: add a delaborator.', 'namespace selmerGroup') + ['end', '', 'end IsDedekindDomain'])

# ---- MathlibIndex: `Subgroup.relIndex_mul_card` ----
ix = lines_of(os.path.join(MB, 'Mathlib', 'GroupTheory', 'Index.lean'))
mathlib_module('Index', 'Mathlib/GroupTheory/Index.lean', ['public import Mathlib.GroupTheory.Index'],
    '`Subgroup.relIndex_mul_card` and its additive twin',
    ['namespace Subgroup', '', 'open Function', '', ix[idx(ix, 'variable {G G\' : Type*} [Group G] [Group G\'] (H K L : Subgroup G)')], ''] +
    cut(ix, '@[to_additive relIndex_mul_card]', '/-- The index of a finite subgroup is the quotient of the cardinalities. -/') +
    ['end Subgroup'])

# ---- MathlibFiniteness: `IsMulFG.of_ker_le`, with `IsMulFG` mapped to our `Group.FG` ----
fn = lines_of(os.path.join(MB, 'Mathlib', 'GroupTheory', 'Finiteness.lean'))
a = idx(fn, 'open Subgroup MonoidHom in', idx(fn, 'section Extension'))
b = idx(fn, 'theorem IsMulFG.of_ker_le {H : Subgroup G} (f : G →* G\') (h : f.ker ≤ H) [IsMulFG H]')
mathlib_module('Finiteness', 'Mathlib/GroupTheory/Finiteness.lean', ['public import Mathlib.GroupTheory.Finiteness'],
    '`IsMulFG.of_ker_le`; their class `IsMulFG` (finite generation as a semigroup, for groups the same as finite '
    'generation as a group, their `Group.isMulFG_iff`) does not exist at our pin, so the statement is written with our '
    '`Group.FG` and the proof is redone with our API',
    cut(fn, 'section Extension', 'open Subgroup MonoidHom in') + fn[a:b] + [
    '-- PORT: their `theorem IsMulFG.of_ker_le {H : Subgroup G} (f : G →* G\') (h : f.ker ≤ H) [IsMulFG H]',
    '-- [IsMulFG f.range] : IsMulFG G`, with `IsMulFG` ↦ `Group.FG`; their proof uses their `IsMulFG` API',
    'theorem Group.FG.of_ker_le {H : Subgroup G} (f : G →* G\') (h : f.ker ≤ H) [Group.FG H]',
    '    [Group.FG f.range] :', '    Group.FG G := by', '  classical',
    '  obtain ⟨t, ht⟩ := (Group.fg_iff_subgroup_fg f.range).mp ‹_›',
    '  have hts : (t : Set G\') ⊆ f \'\' Set.univ := fun x hx ↦ by',
    '    obtain ⟨y, hy⟩ : x ∈ f.range := ht ▸ subset_closure hx',
    '    exact ⟨y, trivial, hy⟩',
    '  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hts',
    '  rw [Finset.coe_image, ← MonoidHom.map_closure, Subgroup.map_eq_range_iff, codisjoint_iff] at ht',
    '  have hsup : closure (s : Set G) ⊔ H = ⊤ := top_le_iff.mp (ht.ge.trans (sup_le_sup_left h _))',
    '  exact Group.fg_def.mpr (hsup ▸ (Subgroup.FG.sup ⟨s, rfl⟩ ((Group.fg_iff_subgroup_fg H).mp ‹_›)))',
    '', 'end Extension'])

# ---- MathlibFiniteAbelian: `AddCommGroup.isAddFG_addSubgroup`, `CommGroup.isMulFG_subgroup` (classes mapped) ----
fa = lines_of(os.path.join(MB, 'Mathlib', 'GroupTheory', 'FiniteAbelian', 'Basic.lean'))
a1 = idx(fa, 'instance isAddFG_addSubgroup [IsAddFG G] {H : AddSubgroup G} : IsAddFG H :=')
a2 = idx(fa, 'instance isMulFG_subgroup [CommGroup G] [IsMulFG G] {H : Subgroup G} : IsMulFG H :=')
mathlib_module('FiniteAbelian', 'Mathlib/GroupTheory/FiniteAbelian/Basic.lean',
    ['public import Mathlib.GroupTheory.FiniteAbelian.Basic'],
    '`AddCommGroup.isAddFG_addSubgroup`, `CommGroup.isMulFG_subgroup`: subgroups of finitely generated commutative '
    'groups are finitely generated; their classes `IsAddFG`/`IsMulFG` are our `AddGroup.FG`/`Group.FG`, and the proofs '
    'are redone with our API',
    ['universe u', '', fa[idx(fa, 'variable (G : Type u)')], '', 'namespace AddCommGroup', '', fa[idx(fa, 'variable [AddCommGroup G]')], ''] +
    fa[a1 - 3:a1] + [
    '-- PORT: their `instance isAddFG_addSubgroup [IsAddFG G] {H : AddSubgroup G} : IsAddFG H :=',
    '--   H.fg_toIntSubmodule_iff.mp .of_finite`, with `IsAddFG` ↦ `AddGroup.FG`',
    'instance isAddFG_addSubgroup [AddGroup.FG G] {H : AddSubgroup G} : AddGroup.FG H :=',
    '  Module.Finite.iff_addGroup_fg.mp',
    '    (Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (AddSubgroup.toIntSubmodule H)))',
    '', 'end AddCommGroup', '', 'namespace CommGroup', ''] + fa[a2 - 4:a2] + [
    '-- PORT: their `instance isMulFG_subgroup [CommGroup G] [IsMulFG G] {H : Subgroup G} : IsMulFG H :=',
    '--   H.fg_iff_add_fg.mpr inferInstance`, with `IsMulFG` ↦ `Group.FG`',
    'instance isMulFG_subgroup [CommGroup G] [Group.FG G] {H : Subgroup G} : Group.FG H :=',
    '  (Group.fg_iff_subgroup_fg H).mpr ((Subgroup.fg_iff_add_fg H).mpr',
    '    ((AddGroup.fg_iff_addSubgroup_fg _).mp inferInstance))', '', 'end CommGroup'])

# ---- MathlibDirichletUnits: their `instance : IsMulFG (𝓞 K)ˣ`, as our `Group.FG` ----
du = lines_of(os.path.join(MB, 'Mathlib', 'NumberTheory', 'NumberField', 'Units', 'DirichletTheorem.lean'))
d = idx(du, 'instance : IsMulFG (𝓞 K)ˣ :=')
mathlib_module('DirichletUnits', 'Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.lean',
    ['public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem'],
    '`instance : IsMulFG (𝓞 K)ˣ`; our pin has the instance `Monoid.FG (𝓞 K)ˣ` and no `IsMulFG`, so the instance is '
    'stated with our `Group.FG` and obtained from that one',
    [du[idx(du, 'open Module NumberField NumberField.InfinitePlace NumberField.Units')], '',
     du[idx(du, 'variable (K : Type*) [Field K]')], '', 'namespace NumberField.Units', '', 'variable [NumberField K]', '',
     '-- PORT: their', ] + ['-- ' + l for l in du[d:d + 4]] + [
     '-- with `IsMulFG` ↦ `Group.FG`', 'instance : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance', '',
     'end NumberField.Units'])

# ---- MathlibFiniteDimensional: their `LinearMap.finrank_range_add_finrank_ker` over a ring with rank-nullity ----
fd = lines_of(os.path.join(MB, 'Mathlib', 'LinearAlgebra', 'FiniteDimensional', 'Lemmas.lean'))
r = cut(fd, 'section Ring', 'end Ring', idx(fd, 'namespace LinearMap'))
th = 'theorem finrank_range_add_finrank_ker [Module.Finite K V] (f : V →ₗ[K] V₂) :'
assert r.count(th) == 1
r[r.index(th)] = ('-- PORT: their name is `finrank_range_add_finrank_ker`, which our pin uses for the division-ring case\n'
                  'theorem finrank_range_add_finrank_ker_of_hasRankNullity [Module.Finite K V] (f : V →ₗ[K] V₂) :')
mathlib_module('FiniteDimensional', 'Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean',
    ['public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas'],
    'rank-nullity `LinearMap.finrank_range_add_finrank_ker` over a ring with `HasRankNullity`; our pin has the name only '
    'for a division ring, so the general one is renamed `finrank_range_add_finrank_ker_of_hasRankNullity`',
    [fd[idx(fd, 'universe u v v\'')], '', fd[idx(fd, 'open Cardinal Submodule Module Function')], '',
     fd[idx(fd, 'variable {K : Type u} {V : Type v}')], '', 'namespace LinearMap', '', 'open Module', ''] + r +
    ['end Ring', '', 'end LinearMap'])

# ---- MathlibSubgroupComap: `MonoidHom.submonoidComap_injective`, `MonoidHom.subgroupComap_injective` ----
so = lines_of(os.path.join(MB, 'Mathlib', 'Algebra', 'Group', 'Submonoid', 'Operations.lean'))
sm = lines_of(os.path.join(MB, 'Mathlib', 'Algebra', 'Group', 'Subgroup', 'Map.lean'))
b1 = cut(so, 'lemma submonoidComap_injective (f : M →* N) (N\' : Submonoid N) (hf : Injective f) :', '')
b2 = cut(sm, 'lemma subgroupComap_injective (f : G →* G\') (H\' : Subgroup G\') (hf : Injective f) :', '')
mathlib_module('SubgroupComap', 'Mathlib/Algebra/Group/Subgroup/Map.lean',
    ['public import Mathlib.Algebra.Group.Subgroup.Map'],
    '`MonoidHom.subgroupComap_injective`, and `MonoidHom.submonoidComap_injective` from '
    '`Algebra/Group/Submonoid/Operations.lean` that its proof uses; with their additive twins',
    ['open Function', '', '-- from `Algebra/Group/Submonoid/Operations.lean`',
     so[idx(so, 'variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P] (S : Submonoid M)')], '',
     'namespace MonoidHom', '', '@[to_additive]'] + b1 + ['', 'end MonoidHom', '', '-- from `Algebra/Group/Subgroup/Map.lean`',
     sm[idx(sm, 'variable {G G\' : Type*} [Group G] [Group G\']')], '', 'namespace MonoidHom', '', '@[to_additive]'] + b2 +
    ['', 'end MonoidHom'])

u = open(os.path.join(MB, 'Mathlib', 'GroupTheory', 'QuotientGroup', 'UnitsModPow.lean'), encoding='utf-8').read()
write('MathlibUnitsModPow', port(u, 'MathlibUnitsModPow',
      '-- PORT: Mathlib `GroupTheory/QuotientGroup/UnitsModPow.lean` at b9f574942dafd657c030219c419bcc08f20663b6, whole; our pin\n'
      '-- 0df444a does not have this file. Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.'))
for f in FILES:
    t = open(os.path.join(ST, 'EllipticCurves', f + '.lean'), encoding='utf-8').read()
    write('Stoll/' + f, port(t, f,
          f'-- PORT: MichaelStollBayreuth/EllipticCurves @3e6f7182, EllipticCurves/{f}.lean (Apache-2.0). Written by\n'
          '-- intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py; the lines marked `-- PORT:` are the only changes.',
          own_prefix='EllipticCurves'))
print('written', 1 + len(FILES))
