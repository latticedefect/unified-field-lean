import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCharacter

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

def B (k : ℕ) (r : G → ℝ) (x y : G) : ℝ :=
  ((k : ℝ) + 1) ^ 2 * ∫ z, r z * chiK k (z⁻¹ * x) * chiK k (z⁻¹ * y) ∂H

def gram (k : ℕ) (f : G → ℝ) (v : ℝ) (x y : G) : ℝ :=
  f x * f y - (v / ((k : ℝ) + 1)) * chiK k (x⁻¹ * y)

end

end R35.Triangle
