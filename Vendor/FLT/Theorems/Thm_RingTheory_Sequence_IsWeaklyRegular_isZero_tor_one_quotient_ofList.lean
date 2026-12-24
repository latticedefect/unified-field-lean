import Mathlib
import P2M.Util
import Vendor.FLT.P2M.Sol.S_RingTheory_Sequence_IsWeaklyRegular_isZero_tor_one_quotient_ofList
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits

theorem RingTheory.Sequence.IsWeaklyRegular.isZero_tor_one_quotient_ofList
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    {rs : List R} (hM : RingTheory.Sequence.IsWeaklyRegular M rs) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ Ideal.ofList rs))).obj
      (ModuleCat.of R M)) := by p2m_exact_reverting @_root_.P2MW.S_RingTheory_Sequence_IsWeaklyRegular_isZero_tor_one_quotient_ofList.solution
