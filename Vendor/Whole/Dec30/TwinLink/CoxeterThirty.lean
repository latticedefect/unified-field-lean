import Vendor.Nov01.E8Fold

/-!
# E8's Coxeter element has order exactly 30, and its sixth power is the fifth turn

The facts about `E₈`'s Coxeter element that `LadderPhase.lean` reads beside the twin phase at rung 7, kept in a file of their own so that
the matrices are elaborated with `E8Fold.lean`'s instances.

**What was there**, used by name: `RH.Connect.E8Fold.coxE8_pow_thirty_vendored` (`C³⁰ = 1`), `c15_neg_vendored` (`C¹⁵ = −1`),
`c10_sum_vendored` (`C¹⁰ + C²⁰ = −1`), `c6_cyclotomic_vendored` (`1 + C⁶ + C¹² + C¹⁸ + C²⁴ = 0`), `goldE8_eq_vendored`
(`G = C⁶ + C²⁴`), `goldE8_golden_vendored` (`G² + G − 1 = 0`).

* `CoxeterThirty`, **`coxeter_thirty`**: `C³⁰ = 1` while `C¹⁵`, `C¹⁰`, `C⁶` are not `1`, so the order is exactly 30; and the golden element
  `G = C⁶ + C⁻⁶` satisfies `G² + G − 1 = 0`, the quadratic of the pentagon and pentagram traces `φ − 1`, `−φ`.
-/

set_option autoImplicit false

namespace RH.TwinLink

open RH.Connect.E8Fold

/-- `E₈`'s Coxeter element has order exactly 30, and its sixth power gives the golden element. -/
def CoxeterThirty : Prop :=
  coxE8 ^ 30 = 1 ∧ coxE8 ^ 15 ≠ 1 ∧ coxE8 ^ 10 ≠ 1 ∧ coxE8 ^ 6 ≠ 1 ∧
    goldE8 = coxE8 ^ 6 + coxE8 ^ 24 ∧ goldE8 * goldE8 + goldE8 - 1 = 0

/-- **`E₈`'s Coxeter element has order exactly 30**, and `G = C⁶ + C²⁴` satisfies `G² + G − 1 = 0`. -/
theorem coxeter_thirty : CoxeterThirty := by
  refine ⟨coxE8_pow_thirty_vendored, ?_, ?_, ?_, goldE8_eq_vendored, goldE8_golden_vendored⟩
  · intro h
    have e := c15_neg_vendored
    rw [h] at e
    have := congrFun (congrFun e 0) 0
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at this
    omega
  · intro h
    have e := c10_sum_vendored
    rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, h, one_pow] at e
    have := congrFun (congrFun e 0) 0
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq] at this
    omega
  · intro h
    have e := c6_cyclotomic_vendored
    rw [show (12 : ℕ) = 6 * 2 by norm_num, show (18 : ℕ) = 6 * 3 by norm_num, show (24 : ℕ) = 6 * 4 by norm_num,
      pow_mul, pow_mul, pow_mul, h, one_pow, one_pow, one_pow] at e
    have := congrFun (congrFun e 0) 0
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at this
    omega

end RH.TwinLink
