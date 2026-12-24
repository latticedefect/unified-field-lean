import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGramCS
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDualBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleVariance

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- Fourth moment of every continuous real field reproduced by the half-spin
or spin-one projection. The constants are respectively 2 and 11/3. -/
theorem scalar_fourth {k : ℕ} (hk : k = 1 ∨ k = 2) {f : G → ℝ} (hf : Continuous f)
    (hr : ∀ W, (∫ t, f t * chiK k (W⁻¹ * t) ∂H) = f W / ((k : ℝ) + 1)) :
    (∫ W, f W ^ 4 ∂H) ≤ ((((k:ℝ)+1)^2 + 2)/3) * (∫ W, f W ^ 2 ∂H)^2 := by
  let v := ∫ x, f x ^ 2 ∂H
  let r := fun x => f x ^ 2 - v
  have hc : Continuous r := (hf.pow 2).sub continuous_const
  have hz : (∫ x, r x ∂H) = 0 := by
    unfold r
    erw [integral_sub (integrable_sunHaar (hf.pow 2)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self v
  refine fourth_variance (d := (k:ℝ)+1) (v := v) (a := gram k f v) (b := B k r)
    (by simp) (continuous_gram k f v hf) (continuous_B k r hc) hf rfl
    (gram_sq k f v hf rfl hr) (B_bound k hk r hc hz) ?_
  rw [gram_B k f v hf hr r hc]
  simp only [r, sq]

end R35.Triangle
