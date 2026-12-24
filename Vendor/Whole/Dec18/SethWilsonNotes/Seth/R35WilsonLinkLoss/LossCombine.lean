import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35.Loss
def momentComparison : Prop := ∀ (κ Z q v a t u : ℝ), 0 ≤ κ → 0 < Z → |t| ≤ 1 →
    3 * Z ≤ (4 + κ) * q → q ≤ (3 + 2 * κ) * v →
    let B := (a * t) ^ 2
    let C := a ^ 2 * (1 - t ^ 2) / 3
    let error := (B * v + u ^ 2 * Z) + C * q
    3 * a ^ 2 * Z ≤ (4 + κ) * (3 + 2 * κ) * error ∧
    3 * (B * (Z - q) + C * q) ≤ (1 + κ) * (3 + 2 * κ) * error
theorem combine_moment_bounds : momentComparison := by
  intro κ Z q v a t u hk hZ ht hq hv B C error
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ 3 * Z).trans hq) (by positivity)
  have hC : 0 ≤ C := by
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    unfold C
    positivity
  have hB : 0 ≤ B := sq_nonneg _
  have hsum : B + 3 * C = a ^ 2 := by unfold B C; ring
  have h1 : 3 * Z ≤ (4 + κ) * (3 + 2 * κ) * v := by
    linear_combination hq + (4 + κ) * hv
  have h2 : 9 * Z ≤ (4 + κ) * (3 + 2 * κ) * q := by
    have hx : 0 ≤ (4 + κ) * (2 * κ) * q := by positivity
    linear_combination 3 * hq + hx
  have h3 : 3 * (Z - q) ≤ (1 + κ) * (3 + 2 * κ) * v := by
    linear_combination hq + (1 + κ) * hv
  have h4 : 3 * q ≤ (1 + κ) * (3 + 2 * κ) * q := by
    have hx : 0 ≤ (5 * κ + 2 * κ ^ 2) * q := by positivity
    linear_combination hx
  unfold error
  constructor
  · have hx : 0 ≤ (4 + κ) * (3 + 2 * κ) * (u ^ 2 * Z) := by positivity
    rw [← hsum]
    linear_combination B * h1 + C * h2 + hx
  · have hx : 0 ≤ (1 + κ) * (3 + 2 * κ) * (u ^ 2 * Z) := by positivity
    linear_combination B * h3 + C * h4 + hx
end R35.Loss
