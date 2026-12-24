import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceCechTwist
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_neg_le
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

theorem ProjSpaceCech.Twist.subsingleton_cohomology_of_neg_le (R : Type u) [CommRing R] (n : ℕ) {d : ℤ} (hd : -(n : ℤ) ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (ProjSpaceCech.Twist.H R n d i) := by p2m_exact_reverting @_root_.P2MW.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_neg_le.solution
