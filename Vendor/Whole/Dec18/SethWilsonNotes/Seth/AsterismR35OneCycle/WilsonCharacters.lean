import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharExpansion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OneCycle

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

namespace R35

private theorem cheb_step (x u v : ℝ) (hx : |x| ≤ 1)
    (h : u^2 - 2*x*u*v + v^2 = 1) : |u - x*v| ≤ 1 := by
  have h0 : 0 ≤ 1 - x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  linarith only [h, mul_nonneg h0 (sq_nonneg v)]

private theorem chiK_invariant (U : SUN 2) (k : ℕ) :
    chiK (k+1) U ^ 2 - 2 * halfReTr U * chiK (k+1) U * chiK k U +
      chiK k U ^ 2 = 1 := by
  induction k with
  | zero =>
    rw [← two_halfReTr_mul_chiK_zero, chiK_zero]
    ring
  | succ k ih =>
    rw [show chiK (k+1+1) U = 2 * halfReTr U * chiK (k+1) U - chiK k U from
      eq_sub_of_add_eq (two_halfReTr_mul_chiK k U).symm]
    linear_combination ih

/-- The dimension bound is linear even at the endpoints of the trace interval. -/
theorem abs_chiK_dimension (k : ℕ) (U : SUN 2) : |chiK k U| ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp [chiK_zero]
  | succ k ih =>
    have hd := cheb_step _ _ _ (abs_halfReTr_le U) (chiK_invariant U k)
    have hm : |halfReTr U * chiK k U| ≤ (k : ℝ) + 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_halfReTr_le U)).trans ih
    rw [Nat.cast_succ]
    calc
      _ = |chiK (k+1) U - halfReTr U * chiK k U + halfReTr U * chiK k U| := by
        rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hd, hm])

private theorem fourth_of_square (k : ℕ) (t : Finset ℕ)
    (h : ∀ U, chiK k U ^ 2 = ∑ i ∈ t, chiK i U) :
    (∫ U, chiK k U ^ 4 ∂(sunHaar 2)) = (t.card : ℝ) := by
  have he (U : SUN 2) :
      chiK k U ^ 4 = ∑ i ∈ t, ∑ j ∈ t, chiK i U * chiK j U := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq (chiK k U ^ 2), h U]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hi (i j : ℕ) : Integrable (fun U => chiK i U * chiK j U) (sunHaar 2) :=
    integrable_sunHaar ((continuous_chiK i).mul (continuous_chiK j))
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), char_orthonormal openSU2CharacterStatements]
  simp

/-- The exact low fourth moments follow from orthogonality on normalized SU(2) Haar. -/
theorem chiK_fourth_low :
    (∫ U, chiK 1 U ^ 4 ∂(sunHaar 2)) = 2 ∧
      (∫ U, chiK 2 U ^ 4 ∂(sunHaar 2)) = 3 := by
  constructor
  · have he (U : SUN 2) : chiK 1 U ^ 2 = ∑ i ∈ ({0, 2} : Finset ℕ), chiK i U := by
      norm_num [← two_halfReTr_mul_chiK_zero, chiK_zero, chiK_two]
      ring
    simpa using fourth_of_square 1 {0, 2} he
  · have he (U : SUN 2) : chiK 2 U ^ 2 = ∑ i ∈ ({0, 2, 4} : Finset ℕ), chiK i U := by
      have h₄ : chiK 4 U = 2 * halfReTr U * chiK 3 U - chiK 2 U :=
        eq_sub_of_add_eq (two_halfReTr_mul_chiK 2 U).symm
      have h₃ : chiK 3 U = 2 * halfReTr U * chiK 2 U - chiK 1 U :=
        eq_sub_of_add_eq (two_halfReTr_mul_chiK 1 U).symm
      norm_num [h₄, h₃, ← two_halfReTr_mul_chiK_zero, chiK_zero, chiK_two]
      ring
    simpa using fourth_of_square 2 {0, 2, 4} he

/-- A real scalar multiplies both the second and fourth moments homogeneously. -/
theorem chiK_even_moments (k : ℕ) (a c : ℝ)
    (h : (∫ U, chiK k U ^ 4 ∂(sunHaar 2)) = c) :
    EvenMoments (sunHaar 2) (fun U => |a * chiK k U|) (a^2) (c * (a^2)^2) := by
  refine ⟨ae_of_all _ (fun U => abs_nonneg _), ?_, ?_, ?_⟩
  · exact ((continuous_const.mul (continuous_chiK k)).abs).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simp_rw [sq_abs, mul_pow, sq (chiK k _)]
    rw [integral_const_mul, char_orthonormal openSU2CharacterStatements]
    simp
  · have he (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, pow_mul]
    simp_rw [he, mul_pow]
    rw [integral_const_mul, h]
    exact le_of_eq (by ring)

end R35
