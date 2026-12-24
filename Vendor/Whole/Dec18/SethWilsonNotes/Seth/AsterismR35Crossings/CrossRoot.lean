import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossHaar

set_option autoImplicit false

open StatementsV3 MeasureTheory R35.Triangle

noncomputable section

namespace R35.Cross

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- The empty mask is exactly the seven-edge triangle kernel with its vacuum removed. -/
theorem five_kernel (β α : ℝ) (W I O : G) :
    kernel β α neutralFive ∅ (fiveTwists W I O) = full β W I O - 1 := by
  have h := vertex_integral_five _ (product_continuous β α neutralFive ∅ (fiveTwists W I O))
    (product_invariant β α neutralFive ∅ (fiveTwists W I O)) (seven β W I O)
    (five_product β α W I O)
  unfold seven at h
  rw [kernel, h, rooted_coeff, if_pos rfl]
  rfl

/-- The singleton mask retains the entire centered crossing factor and has no
additional vacuum subtraction. -/
theorem five_selected_kernel (β α : ℝ) (W I O : G) :
    kernel β α neutralFive {(v0,v2)} (fiveTwists W I O) =
      ∫ x, ∫ y, ∫ u, ∫ v, seven β W I O x y u v * (D β (u * v⁻¹) - 1) ∂H ∂H ∂H ∂H := by
  have h := vertex_integral_five _
    (product_continuous β α neutralFive {(v0,v2)} (fiveTwists W I O))
    (product_invariant β α neutralFive {(v0,v2)} (fiveTwists W I O))
    (fun x y u v => seven β W I O x y u v * (D β (u * v⁻¹) - 1))
    (five_selected_product β α W I O)
  rw [kernel, h, if_neg (Finset.singleton_ne_empty _), sub_zero]

end R35.Cross
