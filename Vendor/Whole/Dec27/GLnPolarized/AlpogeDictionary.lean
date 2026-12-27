import Formalism.ConjugateSelfDual.Statement
import ReciprocityTheory.GaloisValuations.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame

/-!
# Alpöge's places and OpenAI's places: one dictionary

Tom, 2026-12-27: "Restate Row0b", "Port Row0b's statement only; prove its output plus three named inputs gives IsPure".

Levent Alpöge's tree (`Ports/AlpogeRow0b`) and OpenAI's (`Ports/OpenaiErh`) read a place of a number field `K` in the algebraic
closure in two ways. Alpöge: a valuation subring `A` of `Ω` over a height-one prime `w` (`IsPlaceOver A w`), its inertia
`Ine A` and its Frobenius `IsFrob A (normV w) σ` (`Formalism/ConjugateSelfDual/Statement.lean`). OpenAI: a nonarchimedean
absolute value `P.abs` on `AlgebraicClosure K` over `v` (`Prolong v`), with `Prolong.Inertia` and `Prolong.Arithmetic`
(`BSDSpec/Abelian/StatementsAbelianEuler.lean`). The two definitions of inertia and of arithmetic Frobenius are the same
inequalities, one with a valuation, one with an absolute value. This file makes that a theorem.

* `vsub P`: the valuation subring `{x | P.abs x ≤ 1}` of a prolongation.
* `valuation_le_one_iff`, `valuation_lt_one_iff`: its valuation is at most (below) one exactly where `P.abs` is.
* `isPlaceOver_vsub`: it lies over `v` in Alpöge's sense; `normV_eq_q`: Alpöge's `normV` is OpenAI's `q`.
* `mem_dec_of_decomposition`, `mem_ine_of_inertia`, `isFrob_of_arithmetic`: OpenAI's decomposition, inertia and arithmetic
  Frobenius at `P` are Alpöge's at `vsub P`.
* `standard_isFrob`, `standard_mem_ine`: so for OpenAI's standard frame, its Frobenius `v.arithFrob` is an Alpöge Frobenius
  at `vsub (Prolong.canon v)`, and its inertia group lies in Alpöge's.

Searched first: no file of either port, of grh-compact or of the tree compares the two (`rg 'IsPlaceOver|IsFrob'` against
`Prolong`).
-/

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Pointwise
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open Formalism.ConjugateSelfDual (IsPlaceOver IsFrob normV)
open ReciprocityTheory.Gal (Dec Ine)

namespace RH.GLnPolarized.Dict

variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K}

/-- The valuation subring of a prolongation: `{x | P.abs x ≤ 1}`. -/
def vsub (P : Prolong v) : ValuationSubring (AlgebraicClosure K) where
  carrier := {x | P.abs x ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one₀ hx (P.abs.nonneg y) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := (P.nonarch x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx
  mem_or_inv_mem' x := by
    by_cases h : P.abs x ≤ 1
    · exact Or.inl h
    · right
      show P.abs x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

variable (P : Prolong v)

theorem mem_vsub {x : AlgebraicClosure K} : x ∈ vsub P ↔ P.abs x ≤ 1 := Iff.rfl

theorem valuation_le_one_iff (x : AlgebraicClosure K) : (vsub P).valuation x ≤ 1 ↔ P.abs x ≤ 1 :=
  ValuationSubring.valuation_le_one_iff _ x

theorem valuation_lt_one_iff (x : AlgebraicClosure K) : (vsub P).valuation x < 1 ↔ P.abs x < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hinv := valuation_le_one_iff P x⁻¹
  rw [map_inv₀, map_inv₀] at hinv
  have ha : 0 < P.abs x := P.abs.pos hx
  have hv : (vsub P).valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    by_contra h'
    have h1 : (P.abs x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_lt.mp h')
    have h2 := hinv.mpr h1
    exact absurd ((inv_le_one₀ (zero_lt_iff.mpr hv)).mp h2) (not_le.mpr h)
  · intro h
    by_contra h'
    have h1 : ((vsub P).valuation x)⁻¹ ≤ 1 := inv_le_one₀ (zero_lt_iff.mpr hv) |>.mpr (not_lt.mp h')
    have h2 := hinv.mp h1
    exact absurd ((inv_le_one₀ ha).mp h2) (not_le.mpr h)

/-- On `K`, the absolute value is below one exactly at the `v`-adic integers of positive valuation. -/
theorem abs_lt_one_iff (x : K) :
    P.abs (algebraMap K (AlgebraicClosure K) x) < 1 ↔ v.valuation K x < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hinv := P.above x⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀] at hinv
  have ha : 0 < P.abs (algebraMap K (AlgebraicClosure K) x) :=
    P.abs.pos ((map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr hx)
  have hv : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    by_contra h'
    have h1 := hinv.mpr (inv_le_one₀ (zero_lt_iff.mpr hv) |>.mpr (not_lt.mp h'))
    exact absurd ((inv_le_one₀ ha).mp h1) (not_le.mpr h)
  · intro h
    by_contra h'
    have h1 := hinv.mp (inv_le_one_of_one_le₀ (not_lt.mp h'))
    exact absurd ((inv_le_one₀ (zero_lt_iff.mpr hv)).mp h1) (not_le.mpr h)

/-- **`vsub P` lies over `v` in Alpöge's sense.** -/
theorem isPlaceOver_vsub : IsPlaceOver (F := K) (vsub P) v := by
  intro x
  rw [valuation_lt_one_iff, abs_lt_one_iff, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]

/-- **Alpöge's `normV` is OpenAI's `q`.** -/
theorem normV_eq_q (v : FinitePrime K) : normV v = q v := by
  rw [normV, q, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- OpenAI's decomposition group at `P` lies in Alpöge's at `vsub P`. -/
theorem mem_dec_of_decomposition {σ : Galois K} (h : P.Decomposition σ) :
    σ ∈ Dec (F := K) (vsub P) := by
  show σ • vsub P = vsub P
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, mem_vsub, mem_vsub]
  have e := h (σ⁻¹ • x)
  rw [show σ (σ⁻¹ • x) = x from by simp [AlgEquiv.smul_def]] at e
  rw [AlgEquiv.smul_def] at e ⊢
  rw [← e]

/-- **OpenAI's inertia at `P` is Alpöge's at `vsub P`.** -/
theorem mem_ine_of_inertia {σ : Galois K} (h : P.Inertia σ) : σ ∈ Ine (F := K) (vsub P) :=
  ⟨mem_dec_of_decomposition P h.1, fun x hx =>
    (valuation_lt_one_iff P _).mpr (h.2 x ((valuation_le_one_iff P x).mp hx))⟩

/-- **OpenAI's arithmetic Frobenius at `P` is an Alpöge Frobenius at `vsub P`.** -/
theorem isFrob_of_arithmetic {σ : Galois K} (h : P.Arithmetic σ) :
    IsFrob (F := K) (vsub P) (normV v) σ := by
  rw [normV_eq_q]
  exact ⟨mem_dec_of_decomposition P h.1, fun x hx =>
    (valuation_lt_one_iff P _).mpr (h.2 x ((valuation_le_one_iff P x).mp hx))⟩

/-! ## OpenAI's standard frame -/

open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable [Places K]

/-- **OpenAI's Frobenius `v.arithFrob` is an Alpöge Frobenius** at the valuation subring of its canonical prolongation. -/
theorem standard_isFrob (v : FPlace K) :
    IsFrob (F := K) (vsub (Prolong.canon v)) (normV v.toPrime) v.arithFrob :=
  isFrob_of_arithmetic _ (Prolong.canon_arithmetic v)

theorem standard_isPlaceOver (v : FPlace K) : IsPlaceOver (F := K) (vsub (Prolong.canon v)) v.toPrime :=
  isPlaceOver_vsub _

/-- **OpenAI's inertia group at `v` lies in Alpöge's** at the valuation subring of its canonical prolongation. -/
theorem standard_mem_ine (v : FPlace K) {σ : Galois K} (h : σ ∈ v.inertia) :
    σ ∈ Ine (F := K) (vsub (Prolong.canon v)) :=
  mem_ine_of_inertia _ ((Prolong.canon_inertia v σ).mpr h)

end RH.GLnPolarized.Dict
