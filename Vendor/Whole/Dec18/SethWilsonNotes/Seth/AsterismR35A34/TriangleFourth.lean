import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleLift
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleScalarCS

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem off_fourth {k : ℕ} (β : ℝ) (hk : k = 1 ∨ k = 2) :
    (∫ W, (∫ I, ∫ O, (F β k W I O - projected β k false false W I O)^2 ∂H ∂H)^2 ∂H) ≤
      (((k : ℝ) + 1)^2 + 2) / 3 * (mass β k).off^2 := by
  apply fourth_lift β k _ (by positivity)
  intro z
  exact scalar_fourth hk (continuous_off_at β k z.1 z.2) (fun W => off_repro β k W z.1 z.2)

theorem off_fourth_half (β : ℝ) :
    (∫ W, (∫ I, ∫ O, (F β 1 W I O - projected β 1 false false W I O)^2 ∂H ∂H)^2 ∂H) ≤
      2 * (mass β 1).off^2 := by
  simpa only [show (((1 : ℕ) : ℝ) + 1)^2 + 2 = 6 by norm_num, show (6:ℝ)/3 = 2 by norm_num]
    using off_fourth (k := 1) β (Or.inl rfl)

theorem off_fourth_one (β : ℝ) :
    (∫ W, (∫ I, ∫ O, (F β 2 W I O - projected β 2 false false W I O)^2 ∂H ∂H)^2 ∂H) ≤
      11 / 3 * (mass β 2).off^2 := by
  simpa only [show (((2 : ℕ) : ℝ) + 1)^2 + 2 = 11 by norm_num]
    using off_fourth (k := 2) β (Or.inr rfl)

end

end R35.Triangle
