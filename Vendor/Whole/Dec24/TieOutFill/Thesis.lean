import Vendor.Whole.Dec24.TieOutFill.Fill
import Theorems.Thm_RH_Thesis_CasimirMoments_det_hankel_mem_cone_of_rh
import Vendor.Nov01.CasimirMoments
import Vendor.Whole.Dec18.TurokCmHartnollMp.SelbergHalf
import Vendor.Whole.Nov05.EFBridge

/-!
# The statements that take RH in the thesis's form, read off the root

`RH.Thesis.RiemannHypothesis` (every nontrivial zero of `ζ` has real part `½`) is `thesisRH`, from `RH.riemann_hypothesis`.
Each statement below takes it as a hypothesis; `tie_fill` supplies it.

* The Casimir moments: the Hankel determinants of the moments lie in the cone, and each zero's atom is real and positive
  (`RH.Thesis.CasimirMoments`).
* The Selberg Laplacian at level 2: at every nontrivial zero its eigenvalue is real, equal to `¼ + γ²`, and the sheet swap
  `ρ ↦ 1 − ρ` is complex conjugation (`RH.SelbergHalf.zeros_time_reversal`).
* Weil's stability through the explicit formula on windows (`RH.EFBridge.stability_of_rh_copy`), a proof of the
  statement of `stability` that does not go through the hub.
-/

namespace RH.TieOutFill

/-! ## Casimir moments (`RH.Thesis.CasimirMoments`) -/

tie_fill RH.Thesis.CasimirMoments.det_hankel_mem_cone_of_rh
tie_fill RH.Thesis.CasimirMoments.atom_mem_cone_of_rh

/-! ## The Selberg Laplacian at level 2 (`RH.SelbergHalf`) -/

tie_fill RH.SelbergHalf.zeros_time_reversal

/-! ## Stability by the explicit formula (`RH.EFBridge`) -/

/-- Weil's stability hypothesis: the Weil form is nonnegative on every window of every level `x > 1`. On the proof path:
the thesis's RH read through the explicit formula on windows (`RH.EFBridge.stability_of_rh_copy`), a route to the
statement of `stability` other than the hub's. -/
theorem EFBridge.stability_explicit_formula : RH.Thesis.StabilityHypothesis :=
  RH.EFBridge.stability_of_rh_copy thesisRH

end RH.TieOutFill
