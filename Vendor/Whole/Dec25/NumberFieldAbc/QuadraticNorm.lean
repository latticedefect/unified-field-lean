import Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Integers outside `ℤ` in an imaginary quadratic field are large

For `F` imaginary quadratic and `β ∈ 𝓞 F \ ℤ`:

`|disc F| + Tr(β)² ≤ 4 N(β)` (`abs_discr_add_trace_sq_le`), and so `|disc F| ≤ 4 |β|²` at the infinite place
(`abs_discr_le_four_mul_sq`).

Proof: `1, β` is a `ℚ`-basis of `F`; with `β² + c₁β + c₀ = 0` (the minimal polynomial), `Tr β = −c₁`, `N β = c₀`, and
the discriminant of `1, β` is `c₁² − 4c₀`. It equals `det(P)² · disc F` for the integer matrix `P` of `1, β` in an
integral basis (`Algebra.discr_of_matrix_vecMul`, used here through Stoll's `NumberField.exists_eq_discr_mul_sq`), with
`det P ≠ 0`. The discriminant of `F` is negative
(`NumberField.sign_discr`, one complex place), so `4c₀ − c₁² = det(P)² |disc F| ≥ |disc F|`.

This is the size fact behind the two constraints on the cheap replacements (`ImagQuadratic.lean`): a non-rational
factor has `|g(y)| ≥ √|D|/2` at every replacement.
-/

set_option autoImplicit false

noncomputable section

open NumberField Module Polynomial

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-- An integer of `F` that is not a rational integer is not rational. -/
theorem coe_ne_algebraMap_of_ne_int {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) (q : ℚ) :
    (β : F) ≠ algebraMap ℚ F q := by
  intro h
  have hint : IsIntegral ℤ q := by
    have h1 : IsIntegral ℤ (algebraMap ℚ F q) := h ▸ RingOfIntegers.isIntegral_coe β
    exact (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp h1
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply hβ n
  apply RingOfIntegers.coe_injective
  change (β : F) = ((n : 𝓞 F) : F)
  rw [h]
  simp

/-- `1, β` are linearly independent over `ℚ`. -/
theorem linearIndependent_one_coe {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    LinearIndependent ℚ ![(1 : F), (β : F)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right one_ne_zero, rfl⟩
  · exfalso
    apply coe_ne_algebraMap_of_ne_int hβ (-s / t)
    have ht' : algebraMap ℚ F t ≠ 0 := (_root_.map_ne_zero _).mpr ht
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    rw [map_div₀, map_neg]
    field_simp
    linear_combination hst

/-- The minimal polynomial of `β ∉ ℤ` in a quadratic field has degree `2`. -/
theorem natDegree_minpoly_eq_two (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    (minpoly ℚ (β : F)).natDegree = 2 := by
  have hint : IsIntegral ℚ (β : F) := Algebra.IsIntegral.isIntegral _
  have hle : (minpoly ℚ (β : F)).natDegree ≤ 2 := h2 ▸ minpoly.natDegree_le (β : F)
  have hpos : 0 < (minpoly ℚ (β : F)).natDegree := minpoly.natDegree_pos hint
  have hne : (minpoly ℚ (β : F)).natDegree ≠ 1 := by
    intro h
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact coe_ne_algebraMap_of_ne_int hβ q hq.symm
  omega

/-- `β² = −c₁ β − c₀` with `c_i` the coefficients of the minimal polynomial. -/
theorem sq_eq_of_minpoly (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    (β : F) ^ 2 = algebraMap ℚ F (-(minpoly ℚ (β : F)).coeff 1) * β +
      algebraMap ℚ F (-(minpoly ℚ (β : F)).coeff 0) := by
  have hint : IsIntegral ℚ (β : F) := Algebra.IsIntegral.isIntegral _
  have hd := natDegree_minpoly_eq_two h2 hβ
  have h0 := minpoly.aeval ℚ (β : F)
  rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h0
  have hc2 : (minpoly ℚ (β : F)).coeff 2 = 1 := by
    rw [← hd]; exact (minpoly.monic hint).coeff_natDegree
  rw [hc2, one_smul, pow_zero, pow_one, Algebra.smul_def, Algebra.smul_def, mul_one] at h0
  rw [map_neg, map_neg]
  linear_combination h0

/-- The `ℚ`-basis `1, β` of a quadratic field, `β ∈ 𝓞 F \ ℤ`. -/
def basisOneCoe (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) : Basis (Fin 2) ℚ F :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_one_coe hβ) (by rw [Fintype.card_fin, h2])

theorem coe_basisOneCoe (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    ⇑(basisOneCoe h2 hβ) = ![(1 : F), (β : F)] :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

theorem basisOneCoe_zero (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    basisOneCoe h2 hβ 0 = 1 := by
  rw [coe_basisOneCoe]; rfl

theorem basisOneCoe_one (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    basisOneCoe h2 hβ 1 = β := by
  rw [coe_basisOneCoe]; rfl

/-- The coordinates of `β · β` in the basis `1, β`: `β² = −c₀ · 1 − c₁ · β`. -/
theorem repr_mul_self (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    (basisOneCoe h2 hβ).repr ((β : F) * β) =
      Finsupp.single 0 (-(minpoly ℚ (β : F)).coeff 0) + Finsupp.single 1 (-(minpoly ℚ (β : F)).coeff 1) := by
  have e : (β : F) * β = (-(minpoly ℚ (β : F)).coeff 0) • basisOneCoe h2 hβ 0 +
      (-(minpoly ℚ (β : F)).coeff 1) • basisOneCoe h2 hβ 1 := by
    rw [basisOneCoe_zero, basisOneCoe_one, ← sq, sq_eq_of_minpoly h2 hβ, Algebra.smul_def, Algebra.smul_def,
      mul_one]
    ring
  rw [e, map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- **`Tr β = −c₁`.** -/
theorem trace_coe_eq (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    Algebra.trace ℚ F β = -(minpoly ℚ (β : F)).coeff 1 := by
  rw [Algebra.trace_eq_matrix_trace (basisOneCoe h2 hβ), Matrix.trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, basisOneCoe_zero, basisOneCoe_one, mul_one, repr_mul_self]
  have : (β : F) = basisOneCoe h2 hβ 1 := (basisOneCoe_one h2 hβ).symm
  rw [this, Basis.repr_self]
  simp

/-- **`N β = c₀`.** -/
theorem norm_coe_eq (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    Algebra.norm ℚ (β : F) = (minpoly ℚ (β : F)).coeff 0 := by
  rw [Algebra.norm_eq_matrix_det (basisOneCoe h2 hβ), Matrix.det_fin_two, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    basisOneCoe_zero, basisOneCoe_one, mul_one, repr_mul_self]
  have : (β : F) = basisOneCoe h2 hβ 1 := (basisOneCoe_one h2 hβ).symm
  rw [this, Basis.repr_self]
  simp

/-- `Tr 1 = 2`. -/
theorem trace_one_eq (h2 : finrank ℚ F = 2) : Algebra.trace ℚ F 1 = 2 := by
  rw [← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, h2]
  norm_num

/-- `Tr β² = c₁² − 2c₀`. -/
theorem trace_mul_self_eq (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    Algebra.trace ℚ F ((β : F) * β) = (minpoly ℚ (β : F)).coeff 1 ^ 2 - 2 * (minpoly ℚ (β : F)).coeff 0 := by
  rw [← sq, sq_eq_of_minpoly h2 hβ, map_add, ← Algebra.smul_def, map_smul, Algebra.trace_algebraMap, h2,
    trace_coe_eq h2 hβ, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **The discriminant of `1, β` is `Tr(β)² − 4 N(β)`** (that is `c₁² − 4c₀`). -/
theorem discr_basisOneCoe (h2 : finrank ℚ F = 2) {β : 𝓞 F} (hβ : ∀ n : ℤ, β ≠ n) :
    Algebra.discr ℚ (basisOneCoe h2 hβ) = Algebra.trace ℚ F β ^ 2 - 4 * Algebra.norm ℚ (β : F) := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basisOneCoe_zero, basisOneCoe_one, mul_one,
    one_mul]
  rw [trace_one_eq h2, trace_mul_self_eq h2 hβ, trace_coe_eq h2 hβ, norm_coe_eq h2 hβ]
  ring

/-- An imaginary quadratic field has one complex place. -/
theorem nrComplexPlaces_eq_one (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F) :
    InfinitePlace.nrComplexPlaces F = 1 := by
  have h0 : InfinitePlace.nrRealPlaces F = 0 := NumberField.nrRealPlaces_eq_zero_iff.mpr hc
  have h3 := InfinitePlace.card_add_two_mul_card_eq_rank (K := F)
  omega

/-- **`|disc F| + Tr(β)² ≤ 4 N(β)`** for `β ∈ 𝓞 F \ ℤ`, `F` imaginary quadratic. The discriminant of `1, β` is
`disc F · q²` with `q ≠ 0` an integer (Stoll's `NumberField.exists_eq_discr_mul_sq`), and `disc F < 0`. -/
theorem abs_discr_add_trace_sq_le (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F) {β : 𝓞 F}
    (hβ : ∀ n : ℤ, β ≠ n) :
    |((discr F : ℤ) : ℚ)| + Algebra.trace ℚ F β ^ 2 ≤ 4 * Algebra.norm ℚ (β : F) := by
  set b := basisOneCoe h2 hβ
  have hint : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    simp only [b, coe_basisOneCoe]
    fin_cases i
    · simpa using (isIntegral_one : IsIntegral ℤ (1 : F))
    · simpa using RingOfIntegers.isIntegral_coe β
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral ℚ hint)
  obtain ⟨q, hq⟩ := NumberField.exists_eq_discr_mul_sq b hint (d := d) (by rw [← hd]; rfl)
  have hne : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hne
    rw [← hd, hq]
    simp
  have hneg : discr F < 0 := NumberField.discr_neg_iff_odd_nrComplexPlaces.mpr (by
    rw [nrComplexPlaces_eq_one h2 hc]; exact odd_one)
  have hq1 : (1 : ℤ) ≤ q ^ 2 := by
    have := pow_pos (abs_pos.mpr hq0) 2
    rw [sq_abs] at this
    omega
  have key : Algebra.trace ℚ F β ^ 2 - 4 * Algebra.norm ℚ (β : F) = ((discr F * q ^ 2 : ℤ) : ℚ) := by
    rw [← discr_basisOneCoe h2 hβ, ← hq, ← hd]; rfl
  have hle : discr F * q ^ 2 ≤ discr F := by nlinarith
  have hle' : ((discr F * q ^ 2 : ℤ) : ℚ) ≤ ((discr F : ℤ) : ℚ) := by exact_mod_cast hle
  rw [abs_of_neg (by exact_mod_cast hneg)]
  linarith

/-- **`|disc F| ≤ 4 |β|²`** at the one infinite place of an imaginary quadratic field, for `β ∈ 𝓞 F \ ℤ`. -/
theorem abs_discr_le_four_mul_sq (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F) {β : 𝓞 F}
    (hβ : ∀ n : ℤ, β ≠ n) (w : InfinitePlace F) :
    |((discr F : ℤ) : ℝ)| ≤ 4 * w (β : F) ^ 2 := by
  have hsub : Subsingleton (InfinitePlace F) := by
    have : Fintype.card (InfinitePlace F) = 1 := by
      have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
      have h0 : InfinitePlace.nrRealPlaces F = 0 := NumberField.nrRealPlaces_eq_zero_iff.mpr hc
      rw [h1, h0, nrComplexPlaces_eq_one h2 hc]
    exact Fintype.card_le_one_iff_subsingleton.mp this.le
  have hprod := InfinitePlace.prod_eq_abs_norm (β : F)
  rw [Fintype.prod_subsingleton _ w, InfinitePlace.mult, if_neg (by
    rw [InfinitePlace.not_isReal_iff_isComplex]; exact hc.isComplex w)] at hprod
  have hq := abs_discr_add_trace_sq_le h2 hc hβ
  have hq' : (|((discr F : ℤ) : ℝ)|) ≤ 4 * ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) := by
    have h0 : (|((discr F : ℤ) : ℚ)|) ≤ 4 * Algebra.norm ℚ (β : F) := by
      nlinarith [sq_nonneg (Algebra.trace ℚ F β)]
    have := (Rat.cast_le (K := ℝ)).mpr h0
    push_cast at this
    exact this
  have hn : ((Algebra.norm ℚ (β : F) : ℚ) : ℝ) ≤ w (β : F) ^ 2 := by
    rw [hprod]
    exact_mod_cast le_abs_self _
  linarith

/-- **An integer outside `ℤ` has `|β| ≥ √|disc F| / 2`** at the infinite place of an imaginary quadratic field. -/
theorem sqrt_abs_discr_le_two_mul (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F) {β : 𝓞 F}
    (hβ : ∀ n : ℤ, β ≠ n) (w : InfinitePlace F) :
    Real.sqrt |((discr F : ℤ) : ℝ)| ≤ 2 * w (β : F) := by
  rw [Real.sqrt_le_left (by positivity)]
  have := abs_discr_le_four_mul_sq h2 hc hβ w
  nlinarith

end RH.NumberFieldAbc
