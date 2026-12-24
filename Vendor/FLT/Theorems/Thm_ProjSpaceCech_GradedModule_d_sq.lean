import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceCechTwist
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceCechGradedModule
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ProjSpaceCech_GradedModule_d_sq
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.d_sq {R : Type u} [CommRing R] {n : ℕ} (D : ProjSpaceCech.GradedModule R n) (i : ℕ) :
    ProjSpaceCech.GradedModule.d D (i + 1) ∘ₗ ProjSpaceCech.GradedModule.d D i = 0 := by p2m_exact_reverting @_root_.P2MW.S_ProjSpaceCech_GradedModule_d_sq.solution
