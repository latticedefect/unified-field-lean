import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeIncident
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSquare

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3 R35.Cross YMCentre.StrongCoupling YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Spokes

variable {L : ℕ}
local notation "G" => SUN 2

def tip (x : LatticeSite L) (i : Fin 4) (b : Bool) : LatticeSite L :=
  if b then shiftBack x i else latticeShift x i

/-- Oriented link from x to its indicated neighbor. -/
def walk (U : LatticeConfig 2 L) (x : LatticeSite L) (i : Fin 4) (b : Bool) : G :=
  if b then (U (shiftBack x i) i)⁻¹ else U x i

/-- The two links opposite x, from the first neighbor to the second. -/
def opposite (U : LatticeConfig 2 L) (x : LatticeSite L) (i j : Fin 4) (b c : Bool) : G :=
  walk U (tip x i b) j c * (walk U (tip x j c) i b)⁻¹

theorem walk_trace (U : LatticeConfig 2 L) (x : LatticeSite L) (i j : Fin 4) (b c : Bool) :
    halfReTr (hol U (base x i j b c, i, j)) =
      halfReTr (walk U x i b * opposite U x i j b c * (walk U x j c)⁻¹) := by
  have sh (i j : Fin 4) :
      latticeShift (shiftBack x i) j = shiftBack (latticeShift x j) i := by
    unfold latticeShift shiftBack
    abel
  have sb : shiftBack (shiftBack x i) j = shiftBack (shiftBack x j) i := by
    unfold shiftBack
    abel
  have sq := square_orientations halfReTr halfReTr_conj halfReTr_inv
  cases b <;> cases c
  · simp [hol, base, plaquetteHolonomy, walk, tip, opposite, mul_assoc]
  · simp [hol, base, plaquetteHolonomy, walk, tip, opposite, sh, shiftBack_latticeShift]
    exact (sq _ _ _ _).1
  · simp [hol, base, plaquetteHolonomy, walk, tip, opposite, sh, shiftBack_latticeShift]
    exact (sq _ _ _ _).2.1
  · have hi : latticeShift (shiftBack (shiftBack x i) j) i = shiftBack x j := by
      rw [sb, latticeShift_shiftBack]
    simp [hol, base, plaquetteHolonomy, walk, tip, opposite, hi, latticeShift_shiftBack, ← sb]
    exact (sq _ _ _ _).2.2

private theorem tip_ne (hL : 2 ≤ L) (x : LatticeSite L) (i : Fin 4) (b : Bool) :
    tip x i b i ≠ x i := by
  cases b
  · simp [tip, latticeShift]
    intro h
    exact back_coord_ne hL x i (by rw [h, sub_zero])
  · simpa [tip, shiftBack] using back_coord_ne hL x i

theorem walk_across (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) {i j : Fin 4} (hij : i ≠ j) (b c : Bool) :
    walk (refill U x g) (tip x i b) j c = walk U (tip x i b) j c := by
  have aux (y : LatticeSite L) (hy : y i = tip x i b i) : refill U x g y j = U y j := by
    apply refill_out
    · intro h
      exact tip_ne hL x i b (hy.symm.trans (congrFun h i))
    · intro h
      apply tip_ne hL x i b
      rw [← hy, h]
      simp [shiftBack, Pi.single_eq_of_ne hij]
  cases c
  · exact aux _ rfl
  · exact congrArg Inv.inv
      (aux (shiftBack (tip x i b) j) (by simp [shiftBack, Pi.single_eq_of_ne hij]))

theorem opposite_refill (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) {i j : Fin 4} (hij : i ≠ j) (b c : Bool) :
    opposite (refill U x g) x i j b c = opposite U x i j b c := by
  rw [opposite, walk_across hL U x g hij, walk_across hL U x g hij.symm, opposite]

theorem walk_spoke (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) (v : V) : walk (refill U x g) x v.1.castSucc v.2 = g v := by
  exact congrFun (spoke_refill hL U x g) v

end R35.Spokes
