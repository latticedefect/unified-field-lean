import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJoint
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeafBound

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

namespace R35.Cross

/-- Restoring all crossing choices with coefficient one recovers the full
edge product with exactly one vacuum subtraction. -/
theorem recombine (β α : ℝ) (P : Pattern) (z : E → SUN 2) :
    (∑ S ∈ P.masks, kernel β α P S z) =
      (∫ g, ∏ e ∈ P.edges, (1 + edge β α P z g e) ∂vertexHaar) - 1 := by
  let f := fun (s : Finset E) (g : V → SUN 2) => ∏ e ∈ s, edge β α P z g e
  have hi (s : Finset E) (_ : s ∈ P.edges.powerset) : Integrable (f s) vertexHaar :=
    (continuous_term β α P z s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : (∫ g, f ∅ g ∂vertexHaar) = 1 := by simp [f]
  calc
    _ = ∑ S ∈ P.masks, ∑ s ∈ terms P S, ∫ g, f s g ∂vertexHaar := by
      exact Finset.sum_congr rfl fun S hS => kernel_expansion hS z
    _ = ∑ s ∈ P.edges.powerset.erase ∅, ∫ g, f s g ∂vertexHaar :=
      mask_partition P (fun s => ∫ g, f s g ∂vertexHaar)
    _ = _ := by
      rw [Finset.sum_erase_eq_sub (by simp : (∅ : Finset E) ∈ P.edges.powerset), hv,
        ← integral_finsetSum _ hi]
      simp only [Finset.prod_one_add, f]

end R35.Cross
