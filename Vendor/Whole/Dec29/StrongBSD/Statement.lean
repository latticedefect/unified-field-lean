import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# The strong Birch and Swinnerton-Dyer statement over ℚ, as OpenAI states it

Tom, 2026-12-29: "wire the strong BSD statement to the density product".

OpenAI proves strong BSD over ℚ in Lean as `OAI.NumberTheory.EllipticCurve.BSD.strong_bsd` (openai/math `0364b3e0`, December 25
release, family 387, solution module `OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation`, comparator statement
`lean/ComparatorChallenges/StrongBSD.lean` lines 153–174, standard axioms permitted). Its proof cone is 15,523 modules, of which the
3,442 of the SAC and pole ports (`intake/raw/plans_2026-12-27/`) are built here; the rest is not. This file states the comparator
statement word for word, in the namespace `RH.StrongBSD`. Here it is the named hypothesis `StrongBSD E`, the way `RH.BsdRank.WeakBSD`
was before `RH.DensityFunctional.weakBSD_rat`.

The definitions are OpenAI's, unchanged except for two things:
* dot notation is written as application;
* `naiveHeight` is their Mathlib's `WeierstrassCurve.Affine.Point.naiveHeight` (Mathlib `d13f23b7`,
  `NumberTheory/Height/EllipticCurve.lean`, Stoll), `logHeight P.xRep`. Our Mathlib (`0df444a`) has `logHeight` and `xRep` but not
  the name.

* `omegaIntegral`: the real period, `∫ Σ_{y} |2y + a₁x + a₃|⁻¹ dx` over the whole real locus.
* `IsNeronTatePairing`: symmetric, with `b(P, P) = lim h(2ʲP)/4ʲ` for the naive `x`-height.
* `LocallyTrivialClasses`: Galois cocycles trivial at every place modulo coboundaries, the Tate–Shafarevich group.
* `HasTamagawaNumbers`: `c_p` is the index of the points of nonsingular reduction on a minimal model at `p`.
* `StrongBSD E`: finiteness of `E(ℚ)`, its torsion and Ш; a basis, a unique Néron–Tate pairing, a global minimal model, unique
  Tamagawa numbers almost all `1`; a unique entire continuation `L` of `L(E, s)`, with order `r = rank` at `1` and
  `L^{(r)}(1)/r! = Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²` for every minimal model, Tamagawa numbers, pairing and basis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open MeasureTheory

/-! ## The real period -/

section Period

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) in
/-- Denominator of the invariant differential in affine coordinates. -/
def omegaDenom : R := 2 * y + W.a₁ * x + W.a₃

variable (W : WeierstrassCurve ℝ)

/-- The y coordinates of the real points above `x`. -/
abbrev RealFiber (x : ℝ) := {y : ℝ // W.toAffine.Equation x y}

/-- Sum the absolute Weierstrass differential over one fiber. At a vertical tangent the summand is zero by convention. -/
def omegaDensity (x : ℝ) : ℝ :=
  ∑' y : RealFiber W x, |omegaDenom W x y.val|⁻¹

/-- The integral of the absolute Weierstrass differential. -/
def omegaIntegral : ℝ := ∫ x, omegaDensity W x ∂volume

end Period

/-! ## The Mordell–Weil lattice and the Néron–Tate pairing -/

section Height

open Filter Height
open scoped Topology

variable {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k)

abbrev mordellWeilTorsion : Submodule ℤ E.toAffine.Point :=
  Submodule.torsion ℤ E.toAffine.Point

abbrev MordellWeilLattice := E.toAffine.Point ⧸ mordellWeilTorsion E

abbrev LatticeBilinearForm := MordellWeilLattice E →ₗ[ℤ] MordellWeilLattice E →ₗ[ℤ] ℝ

variable [AdmissibleAbsValues k]

/-- The naive logarithmic height of a point, `logHeight P.xRep`: their Mathlib's `WeierstrassCurve.Affine.Point.naiveHeight`
(Mathlib `d13f23b7`, Stoll), absent from ours by name. -/
def naiveHeight (P : E.toAffine.Point) : ℝ :=
  logHeight P.xRep

/-- Symmetry and the x-height normalization on rational points. -/
def IsNeronTatePairing (b : LatticeBilinearForm E) : Prop :=
  (∀ x y, b x y = b y x) ∧ ∀ P : E.toAffine.Point,
    Tendsto (fun j : ℕ => naiveHeight E ((2 ^ j : ℕ) • P) / 4 ^ j) atTop
      (𝓝 (b (Submodule.Quotient.mk P) (Submodule.Quotient.mk P)))

end Height

/-! ## The Tate–Shafarevich group -/

section TateShafarevich

open IsDedekindDomain NumberField WeierstrassCurve.Affine
open scoped Classical NumberField

universe u

variable {k : Type u} [Field k] (E : WeierstrassCurve k)

/-- The restricted cocycle is a coboundary over `L`, for every choice of embedding of algebraic closures. -/
def IsCoboundaryOver
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point)
    (L : Type u) [Field L] [Algebra k L] : Prop :=
  ∀ j : AlgebraicClosure k →ₐ[k] AlgebraicClosure L,
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure L)).Point,
      ∀ (σ : Gal(AlgebraicClosure L/L)) (τ : Gal(AlgebraicClosure k/k)),
        (∀ x, j (τ x) = σ (j x)) →
        Point.map j (z τ) = Point.map (σ.toAlgHom.restrictScalars k) P - P

/-- Continuous cocycles locally trivial at every place. -/
def IsLocallyTrivialCocycle [NumberField k]
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point) : Prop :=
  IsLocallyConstant z ∧
  (∀ σ τ, z (σ * τ) = z σ + Point.map σ.toAlgHom (z τ)) ∧
  (∀ v : InfinitePlace k, IsCoboundaryOver E z v.Completion) ∧
  ∀ v : HeightOneSpectrum (𝓞 k), IsCoboundaryOver E z (v.adicCompletion k)

/-- Locally trivial Galois cocycles modulo global coboundaries. -/
def LocallyTrivialClasses [NumberField k] : Type u :=
  Quot fun z w : {z // IsLocallyTrivialCocycle E z} =>
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure k)).Point,
      ∀ σ, z.val σ - w.val σ = Point.map σ.toAlgHom P - P

end TateShafarevich

/-! ## Minimal models and Tamagawa numbers -/

section IntegralEquation

open IsLocalRing
open scoped Classical

section Reduction

variable {R : Type*} [CommRing R] [IsLocalRing R] (M : WeierstrassCurve R)
  (K : Type*) [Field K] [Algebra R K]

/-- Pointwise criterion for membership in the subgroup of nonsingular reduction. -/
def HasNonsingularReduction : (M.baseChange K).toAffine.Point → Prop
  | .zero => True
  | .some x y _ =>
    ∀ X Y : R, algebraMap R K X = x → algebraMap R K Y = y →
      (M.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y)

/-- The points of nonsingular reduction form a subgroup of index `n`. -/
def HasNonsingularReductionIndex (n : ℕ) : Prop :=
  ∃ H : AddSubgroup (M.baseChange K).toAffine.Point,
    (∀ P, P ∈ H ↔ HasNonsingularReduction M K P) ∧ H.index = n

end Reduction

variable {R : Type*} {K : Type*} [CommRing R] [Field K] [Algebra R K]
  [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- An equation for `E` which is integral and minimal over `R`. -/
def IsMinimalFor (M : WeierstrassCurve R) (E : WeierstrassCurve K) : Prop :=
  (M.baseChange K).IsMinimal R ∧ ∃ C : WeierstrassCurve.VariableChange K, C • E = M.baseChange K

end IntegralEquation

section Rational

variable (E : WeierstrassCurve ℚ) in
/-- The equation is integral over ℤ and minimal over every ℤₚ. -/
def IsGloballyMinimal : Prop :=
  E.IsIntegral ℤ ∧ ∀ (p : ℕ) [Fact p.Prime], (E.baseChange (Padic p)).IsMinimal (PadicInt p)

/-- Each entry is the index of the nonsingular-reduction subgroup on some minimal equation at that prime. -/
def HasTamagawaNumbers (E : WeierstrassCurve ℚ) (c : Nat.Primes → ℕ) : Prop :=
  ∀ p : Nat.Primes,
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    ∃ M : WeierstrassCurve (PadicInt p), IsMinimalFor M (E.baseChange (Padic p)) ∧
      HasNonsingularReductionIndex M (Padic p) (c p)

end Rational

/-! ## The statement -/

section Statement

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- An entire continuation of `L(E, s)` from `Re s > 3/2`. -/
def Continues (L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- **The regulator** of a basis: the Gram determinant of the pairing. Named here so that its `DecidableEq (Fin r)` instance is fixed
once; the tree's larger import cones carry a classical instance of their own. -/
def regulator (b : LatticeBilinearForm E)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) : ℝ :=
  (Matrix.of fun i j => b (e i) (e j)).det

/-- **The Birch and Swinnerton-Dyer quotient** `Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`, for a change of variables `C` (to a minimal model),
Tamagawa numbers `c`, a pairing `b` and a basis `e` of the Mordell–Weil lattice. -/
def bsdQuotient (C : WeierstrassCurve.VariableChange ℚ) (c : Nat.Primes → ℕ) (b : LatticeBilinearForm E)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) : ℝ :=
  omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * Nat.card (LocallyTrivialClasses E) *
    (∏ᶠ p, c p : ℕ) / (Nat.card (mordellWeilTorsion E) : ℝ) ^ 2

/-- **Strong Birch–Swinnerton-Dyer over ℚ**, OpenAI's comparator statement (`ComparatorChallenges/StrongBSD.lean:153–174`) word for
word: the arithmetic data exist, and the leading coefficient formula holds for every choice of minimal equation and lattice basis.
The period includes the entire real locus. The pairing uses the height for `2[0]`. A theorem in OpenAI's Lean
(`OAI.NumberTheory.EllipticCurve.BSD.strong_bsd`); here a named hypothesis. -/
def StrongBSD : Prop :=
  let r := Module.finrank ℤ E.toAffine.Point
  Module.Finite ℤ E.toAffine.Point ∧
  Finite (mordellWeilTorsion E) ∧
  Finite (LocallyTrivialClasses E) ∧
  Nonempty (Module.Basis (Fin r) ℤ (MordellWeilLattice E)) ∧
  (∃! b, IsNeronTatePairing E b) ∧
  (∃ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E)) ∧
  (∃! c, HasTamagawaNumbers E c) ∧
  (∀ c, HasTamagawaNumbers E c → {p | c p ≠ 1}.Finite ∧ ∀ p, 0 < c p) ∧
  (∃! L, Continues E L) ∧
  ∀ L, Continues E L → analyticOrderAt L 1 = r ∧
    ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
    ∀ c, HasTamagawaNumbers E c →
    ∀ b, IsNeronTatePairing E b →
    ∀ e : Module.Basis (Fin r) ℤ (MordellWeilLattice E),
      let Ω := omegaIntegral ((C • E).baseChange ℝ)
      let R := (Matrix.of fun i j => b (e i) (e j)).det
      iteratedDeriv r L 1 / r.factorial =
        ((Ω * R * Nat.card (LocallyTrivialClasses E) * (∏ᶠ p, c p : ℕ) /
          (Nat.card (mordellWeilTorsion E) : ℝ) ^ 2 : ℝ) : ℂ)

end Statement

end RH.StrongBSD
