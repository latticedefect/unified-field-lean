import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceCechTwist
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceCechGradedModule
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ProjSpaceCech_GradedModule_Presentation_ker_isFG
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.Presentation.ker_isFG {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) : ProjSpaceCech.GradedModule.IsFG σ.ker := by p2m_exact_reverting @_root_.P2MW.S_ProjSpaceCech_GradedModule_Presentation_ker_isFG.solution
