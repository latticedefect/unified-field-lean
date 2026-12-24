import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Vendor.Whole.Dec22.HartnollAdelic.DirichletHecke

/-!
# The node `heckeOfDirichlet`

`HeckeOfDirichlet` (defined in `ERHNodes`) is the Dirichlet–Hecke correspondence over `ℚ` in the form the door to
`DirichletCriticalLine` needs. It is proved in the tree as `RH.BilliardBound.heckeOfDirichlet`
(`Vendor/Whole/Dec22/HartnollAdelic/DirichletHecke.lean`); this file applies it to the doors.
-/

namespace RH.OpenAIERH

/-- `HeckeOfDirichlet`, the Dirichlet–Hecke correspondence over `ℚ` in the form the door to `DirichletCriticalLine`
needs: `RH.BilliardBound.heckeOfDirichlet`. -/
theorem heckeOfDirichlet : HeckeOfDirichlet := RH.BilliardBound.heckeOfDirichlet

/-- The GRH root's statement from the port's critical line and the node. -/
theorem generalizedRH_of_node :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  generalizedRH_of_nodes heckeOfDirichlet

end RH.OpenAIERH

#print axioms RH.OpenAIERH.generalizedRH_of_node
