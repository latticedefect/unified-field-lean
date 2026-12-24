import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossAxial
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossFrame
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossCombine

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

namespace R35.Loss

/-- Combine the axial and transverse estimates before normalizing.
The second comparison keeps the raw second moment of the same linear observable. -/
theorem direction (r a c κ : ℝ) (hr : |r| ≤ κ) (V : SUN 2) :
    3 * a ^ 2 * Zβ r ≤ (4 + κ) * (3 + 2 * κ) *
      (∫ U, (a * halfReTr (U * V) - c)^2 * plaqWeight r U ∂sunHaar 2) ∧
    3 * (∫ U, (a * halfReTr (U * V))^2 * plaqWeight r U ∂sunHaar 2) ≤
      (1 + κ) * (3 + 2 * κ) *
      (∫ U, (a * halfReTr (U * V) - c)^2 * plaqWeight r U ∂sunHaar 2) := by
  have he := framed_square r a c V
  rw [radial_square] at he
  have hs := framed_square r a 0 V
  rw [uncentered_square] at hs
  simp only [sub_zero] at hs
  rw [he, hs]
  exact combine_moment_bounds κ (Zβ r) (radial r (fun z => 1 - z ^ 2))
    (radial r (fun z => (z - mean r) ^ 2)) a (halfReTr V)
    (a * halfReTr V * mean r - c) ((abs_nonneg _).trans hr) (Zβ_pos r)
    (abs_halfReTr_le V) (transverse_floor r κ hr) (axial_floor r κ hr)

end R35.Loss
