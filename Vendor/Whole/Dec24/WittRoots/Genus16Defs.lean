import Vendor.Whole.Dec24.WittRoots.RealInterface
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka

/-!
# The rank-16 genus of the actual lattices: the class map and the neighbour clause

For `RH.GlobalShtuka.IsGenusOfLattices (rank16 genusNbr) cls16` (Tom: "Finish rank 16 first", "Only wire autE8E8 and
IsGenusOfLattices pieces"). `cls16` sends a lattice of `ℝ¹⁶` to class `0` when it is isometric to `E8 ⊕ E8` and to class
`1` otherwise. `NbrClause16 cls` is the last clause of `IsGenusOfLattices (rank16 genusNbr) cls`, word for word; the
session on the rank-16 rung proves it (`RH.PlaneJoins.nbrClause16`). The assembly is `Genus16.lean`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix

/-- **The class map**: `0` for the lattices isometric to `E8 ⊕ E8`, `1` for the rest. -/
noncomputable def cls16 (L : AddSubgroup (Fin 16 → ℝ)) : Fin 2 :=
  haveI := Classical.propDecidable (IsometricR L e8e8R)
  if IsometricR L e8e8R then 0 else 1

/-- **The neighbour clause** of `IsGenusOfLattices (rank16 genusNbr) cls`, word for word. -/
def NbrClause16 (cls : AddSubgroup (Fin 16 → ℝ) → Fin 2) : Prop :=
  ∀ p, p.Prime → ∀ L, RH.GlobalShtuka.IsEvenUnimodular L → ∀ j,
    (RH.GluedGenus.rank16 RH.D16Rung.genusNbr).nbr p (cls L) j =
      Set.ncard {L' | RH.GlobalShtuka.IsEvenUnimodular L' ∧ RH.GlobalShtuka.IsNeighbour p L L' ∧ cls L' = j}

theorem cls16_of_isometric {L : AddSubgroup (Fin 16 → ℝ)} (h : IsometricR L e8e8R) : cls16 L = 0 := by
  simp [cls16, h]

theorem cls16_of_not_isometric {L : AddSubgroup (Fin 16 → ℝ)} (h : ¬ IsometricR L e8e8R) : cls16 L = 1 := by
  simp [cls16, h]

end RH.WittRoots
