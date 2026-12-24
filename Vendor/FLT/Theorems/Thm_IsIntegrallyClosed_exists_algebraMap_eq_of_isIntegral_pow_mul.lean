import Mathlib
import P2M.Util
import Vendor.FLT.P2M.Sol.S_IsIntegrallyClosed_exists_algebraMap_eq_of_isIntegral_pow_mul
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow_mul
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (t : R) (ht0 : t ≠ 0) (ht : (Ideal.span {t}).IsPrime)
    (f : K) (hv : ∃ r s : R, s ∉ Ideal.span {t} ∧ f * algebraMap R K s = algebraMap R K r)
    (hint : ∃ n : ℕ, IsIntegral R (algebraMap R K t ^ n * f)) :
    ∃ r : R, algebraMap R K r = f := by p2m_exact_reverting @_root_.P2MW.S_IsIntegrallyClosed_exists_algebraMap_eq_of_isIntegral_pow_mul.solution
