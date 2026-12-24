import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTrace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeWalk
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharExpansion

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3 R35.Cross YMCentre.Toy2D YMIRBasin.ConcreteHaar
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Spokes

variable {L : ℕ}
local notation "G" => SUN 2

/-- The three links completing a mixed square, from the end of v back to x. -/
def mixedTail (x : LatticeSite L) (U : LatticeConfig 2 L) (v : V) (t : Bool) : G :=
  opposite U x v.1.castSucc 3 v.2 t * (walk U x 3 t)⁻¹

theorem mixed_face (hL : 2 ≤ L) (x : LatticeSite L) (U : LatticeConfig 2 L)
    (g : V → G) (v : V) (t : Bool) :
    halfReTr (hol (refill U x g) (mixedId x (v,t))) =
      halfReTr (g v * mixedTail x U v t) := by
  have hi : v.1.castSucc ≠ (3 : Fin 4) := ne_of_lt v.1.isLt
  have ht : walk (refill U x g) x 3 t = walk U x 3 t := by
    simp [walk, refill_time]
  change halfReTr (hol (refill U x g) (base x v.1.castSucc 3 v.2 t, v.1.castSucc, 3)) = _
  rw [walk_trace, walk_spoke hL U x g v, opposite_refill hL U x g hi, ht, mixedTail, mul_assoc]

theorem mixedTrace_sum (hL : 2 ≤ L) (x : LatticeSite L) (U : LatticeConfig 2 L)
    (g : V → G) :
    mixedTrace x U g = ∑ v : V, ∑ t : Bool, halfReTr (g v * mixedTail x U v t) := by
  rw [mixedTrace, mixed, Finset.sum_image (mixed_injective hL x).injOn, Fintype.sum_prod_type]
  simp only [mixed_face hL x U g]

theorem mixedTrace_neg (hL : 2 ≤ L) (x : LatticeSite L) (U : LatticeConfig 2 L)
    (g : V → G) :
    mixedTrace x U ((fun _ => negOne) * g) = -mixedTrace x U g := by
  simp only [mixedTrace_sum hL, Pi.mul_apply, mul_assoc, halfReTr_negOne_mul,
    Finset.sum_neg_distrib]

end R35.Spokes
