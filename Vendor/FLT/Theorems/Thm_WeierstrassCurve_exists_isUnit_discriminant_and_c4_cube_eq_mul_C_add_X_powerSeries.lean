import Mathlib
import P2M.Util
import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_exists_isUnit_discriminant_and_c4_cube_eq_mul_C_add_X_powerSeries
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem WeierstrassCurve.exists_isUnit_discriminant_and_c4_cube_eq_mul_C_add_X_powerSeries
    (K : Type*) [Field K] (a : K) (ha0 : a ≠ 0) (ha1728 : a ≠ 1728) :
    ∃ E : WeierstrassCurve (PowerSeries K), IsUnit E.Δ ∧ E.c₄ ^ 3 = E.Δ * (PowerSeries.C a + PowerSeries.X) := by p2m_exact_reverting @_root_.P2MW.S_WeierstrassCurve_exists_isUnit_discriminant_and_c4_cube_eq_mul_C_add_X_powerSeries.solution
