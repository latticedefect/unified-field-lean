import Vendor.Whole.Dec29.SpinSlip.MassTip
import Vendor.Whole.Dec25.AeonCurve.Epochs

/-!
# Rest mass tips the two sheets and the two aeons alike

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29). The theorem is proved mathematics.

Tom, 2026-12-29: "should also use the sheet swap". The tree had `RH.AeonCurve.dust_iff`, "Rest mass breaks the crossover". Here it stands beside the sheet swap of `MassTip.lean`: the three exchanges `a ↦ −a`, `a ↦ 1/a` and `a ↦ −1/a` of a universe with radiation, a cosmological constant and curvature each hold exactly when there is no rest mass.

It is a file by itself because `Epochs.lean` brings the whole proof of the rank statement of Birch and Swinnerton-Dyer with it.

**Triviality check.** Two lines of `MassTip.lean` and one theorem of the tree, for one polynomial.
-/

set_option autoImplicit false

namespace RH.SpinSlip

/-- **Mass tips all three swaps, and nothing else in the equation does.** -/
theorem mass_breaks_swaps (K μ : ℝ) :
    ((∀ x, dusty K μ (-x) = dusty K μ x) ↔ μ = 0) ∧ ((∀ x : ℝ, x ≠ 0 → x ^ 4 * dusty K μ (1 / x) = dusty K μ x) ↔ μ = 0) ∧ ((∀ x : ℝ, x ≠ 0 → x ^ 4 * dusty K μ (-1 / x) = dusty K μ x) ↔ μ = 0) :=
  ⟨(sheet_turns_mass K μ).2, (crossover_moves_mass K μ).2, RH.AeonCurve.dust_iff K μ⟩

end RH.SpinSlip

#print axioms RH.SpinSlip.mass_breaks_swaps
