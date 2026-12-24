import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35
def signCondition : Prop := ∀ (p a b : ℝ) (_hp : 2 ≤ p), 0 ≤ (p * a ^ 2 + 4 * (p - 1) * b ^ 2) ^ 2 - (2 * p * a * Real.sqrt (a ^ 2 / 4 + b ^ 2)) ^ 2
theorem discriminant_nonneg : signCondition := by
  unfold signCondition
  intro p a b hp
  have hp0 : 0 ≤ p := le_trans (by norm_num : (0 : ℝ) ≤ 2) hp
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hrad : 0 ≤ a ^ 2 / 4 + b ^ 2 := by positivity
  calc
    0 ≤ 4 * p * (p - 2) * a ^ 2 * b ^ 2 + 16 * (p - 1) ^ 2 * b ^ 4 := by positivity
    _ = (p * a ^ 2 + 4 * (p - 1) * b ^ 2) ^ 2 -
        (2 * p * a * Real.sqrt (a ^ 2 / 4 + b ^ 2)) ^ 2 := by
      rw [mul_pow (2 * p * a), Real.sq_sqrt hrad]
      ring
end R35
