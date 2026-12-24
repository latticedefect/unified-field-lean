import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceCechTwist
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceCechGradedModule
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ProjSpaceCech_GradedModule_HMap_bijective_of_cochainMap_bijective
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.HMap_bijective_of_cochainMap_bijective {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n}
    (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂) (h : ∀ i, Function.Bijective (ProjSpaceCech.GradedModule.Hom.cochainMap φ i)) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.HMap φ i) := by p2m_exact_reverting @_root_.P2MW.S_ProjSpaceCech_GradedModule_HMap_bijective_of_cochainMap_bijective.solution
