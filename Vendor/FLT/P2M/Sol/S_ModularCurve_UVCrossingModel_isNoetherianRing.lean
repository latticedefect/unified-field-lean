import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingModel
import Vendor.FLT.Theorems.Thm_MvPowerSeries_isNoetherianRing_of_finite
import P2M.Util
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_ModularCurve_UVCrossingModel_isNoetherianRing

open ModularCurve ModularCurve.UVCrossingModel in
theorem solution {W : Type*} [CommRing W] [IsNoetherianRing W] (π : W) :
    IsNoetherianRing (UVCrossingModel W π) :=
  by
  haveI : IsNoetherianRing (MvPowerSeries (Fin 2) W) := MvPowerSeries.isNoetherianRing_of_finite
  exact isNoetherianRing_of_surjective (MvPowerSeries (Fin 2) W) (UVCrossingModel W π)
    (UVCrossingModel.mk π) (UVCrossingModel.mk_surjective π)
