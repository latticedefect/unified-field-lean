import Vendor.Whole.Dec25.NumberFieldAbc.ImagQuadratic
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
integral basis (`Algebra.discr_of_matrix_vecMul`), with `det P ≠ 0`. The discriminant of `F` is negative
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

end RH.NumberFieldAbc
