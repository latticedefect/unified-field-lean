import Mathlib
import Vendor.FLT.Theorems.Thm_IsLocalRing_uniqueFactorizationMonoid_of_isPrincipalIdealRing_quotient
import P2M.Util
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_IsLocalRing_isIntegrallyClosed_of_isPrincipalIdealRing_quotient

theorem solution
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (t : A)
    [IsDomain (A ⧸ Ideal.span {t})] [IsPrincipalIdealRing (A ⧸ Ideal.span {t})] :
    IsIntegrallyClosed A := by
  haveI := IsLocalRing.uniqueFactorizationMonoid_of_isPrincipalIdealRing_quotient t
  haveI : Nonempty (GCDMonoid A) := ⟨UniqueFactorizationMonoid.toGCDMonoid A⟩
  infer_instance
