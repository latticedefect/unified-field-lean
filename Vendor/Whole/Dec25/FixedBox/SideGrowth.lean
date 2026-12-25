import Vendor.Whole.Dec25.FixedBox.DefectLimit
import Vendor.Whole.Dec25.WeakCoupling.WeakCoupling

/-!
# The side of a small box, and of a torus with a small finite-size correction, grows with `β`

`RH.OneBox.SmallBox 2 β` asks for a box with defect below `1/80`; `RH.WeakCoupling.WeakExcess` asks, at every large `β`, for a
torus with finite-size correction `torusExcess 2 β L < 1/1280`. Neither is refuted here. What is proved is how large the side
has to be.

* `side_gt_of_smallBox`: at `β > exp(1000 B⁵)` every box with defect below `1/80` has `L₀ > B`.
* **`log_le_of_torusExcess`**, `side_gt_of_torusExcess`: the same for a torus with correction below `1/1280`.
* **`weakExcess_side_unbounded`**: no bound `B` on the side serves all large `β` in `WeakExcess`.

Used by name: `log_le_of_small` (`DefectLimit`), `boxDefect_le_torusExcess` (`Vendor/Whole/Dec25/WeakCoupling/WeakCoupling.lean`).
`YmChainJoins/FixedBox.lean` has `smallBox_side_unbounded`, the first statement with no explicit `β`.
-/

set_option autoImplicit false

namespace RH.FixedBox

open RH.OneBox RH.WeakCoupling

theorem side_gt_of_log {β : ℝ} (hβ0 : 0 < β) {B L : ℕ} (hB : Real.exp (1000 * (B : ℝ) ^ 5) < β)
    (h : Real.log β ≤ 1000 * (L : ℝ) ^ 5) : B < L := by
  have h1 : 1000 * (B : ℝ) ^ 5 < Real.log β := (Real.lt_log_iff_exp_lt hβ0).2 hB
  have h2 : (B : ℝ) ^ 5 < (L : ℝ) ^ 5 := by linarith
  exact_mod_cast lt_of_pow_lt_pow_left₀ 5 (Nat.cast_nonneg L) h2

theorem one_le_of_exp_lt {β : ℝ} {B : ℕ} (hB : Real.exp (1000 * (B : ℝ) ^ 5) < β) : 1 ≤ β :=
  (Real.one_le_exp (by positivity)).trans hB.le

/-- **A small box at `β > exp(1000 B⁵)` has side more than `B`.** -/
theorem side_gt_of_smallBox {β : ℝ} {B : ℕ} (hB : Real.exp (1000 * (B : ℝ) ^ 5) < β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    (h : boxDefect 2 β L₀ < 1 / 80) : B < L₀ :=
  have h1 := one_le_of_exp_lt hB
  side_gt_of_log (by linarith) hB (log_le_of_small h1 hL₀ h)

/-- **A torus with a small finite-size correction has `log β ≤ 1000 L⁵`.** -/
theorem log_le_of_torusExcess {β : ℝ} (hβ : 1 ≤ β) {L : ℕ} (hL : 2 ≤ L) (h : torusExcess 2 β L < 1 / 1280) :
    Real.log β ≤ 1000 * (L : ℝ) ^ 5 :=
  log_le_of_small hβ hL (by linarith [boxDefect_le_torusExcess 2 (by linarith : (0 : ℝ) ≤ β) hL])

theorem side_gt_of_torusExcess {β : ℝ} {B : ℕ} (hB : Real.exp (1000 * (B : ℝ) ^ 5) < β) {L : ℕ} (hL : 2 ≤ L)
    (h : torusExcess 2 β L < 1 / 1280) : B < L :=
  have h1 := one_le_of_exp_lt hB
  side_gt_of_log (by linarith) hB (log_le_of_torusExcess h1 hL h)

/-- **The side in `WeakExcess` cannot be bounded in `β`.** -/
theorem weakExcess_side_unbounded (B : ℕ) :
    ¬ ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ L ≤ B ∧ torusExcess 2 β L < 1 / 1280 := by
  rintro ⟨β₀, h⟩
  obtain ⟨L, hL, hLB, he⟩ := h (max β₀ (Real.exp (1000 * (B : ℝ) ^ 5) + 1)) (le_max_left _ _)
  have := side_gt_of_torusExcess (B := B) ((lt_add_one _).trans_le (le_max_right _ _)) hL he
  omega

end RH.FixedBox

#print axioms RH.FixedBox.side_gt_of_smallBox
#print axioms RH.FixedBox.log_le_of_torusExcess
#print axioms RH.FixedBox.weakExcess_side_unbounded
