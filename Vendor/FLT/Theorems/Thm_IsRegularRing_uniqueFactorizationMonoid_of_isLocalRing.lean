import Mathlib
import P2M.Util
import Vendor.FLT.P2M.Sol.S_IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] instTopologicallyFGOfFiniteType

set_option autoImplicit false

theorem IsRegularRing.uniqueFactorizationMonoid_of_isLocalRing
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [IsRegularRing R] :
    UniqueFactorizationMonoid R := by p2m_exact_reverting @_root_.P2MW.S_IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing.solution
