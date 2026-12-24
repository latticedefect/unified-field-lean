import Mathlib
import Vendor.FLT.Definitions.Def_Patching_SystemTypes
import P2M.Util
import Vendor.FLT.P2M.Sol.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing RingTheory
theorem Module.free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : (Module.depth R M : WithBot ℕ∞) = ringKrullDim R) : Module.Free R M := by p2m_exact_reverting @_root_.P2MW.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.solution
