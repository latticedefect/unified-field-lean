import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.Noetherian
import P2M.Util
import Vendor.FLT.P2M.Sol.S_MvPowerSeries_isNoetherianRing_of_finite
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

universe u v w
theorem MvPowerSeries.isNoetherianRing_of_finite {σ : Type u} {R : Type v} [Finite σ] [CommRing R] [IsNoetherianRing R] : IsNoetherianRing (MvPowerSeries σ R) := by p2m_exact_reverting @_root_.P2MW.S_MvPowerSeries_isNoetherianRing_of_finite.solution
