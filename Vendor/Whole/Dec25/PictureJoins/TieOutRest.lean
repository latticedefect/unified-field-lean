import Vendor.Whole.Dec24.TieOutFill.Fill
import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform
import Vendor.Whole.Nov13.LevinsonStep.LevinsonEquiv
import Vendor.Whole.Dec24.IcosianStitch.Satake
import Vendor.Whole.Nov17.HodgeCount.FarGhost
import Vendor.Whole.Dec24.PrimeLayer.DecayCone

/-!
# The equivalences with RH that the tie-out fill does not carry, read off the proved root

`RH.TieOutFill` (2026-12-24) reads the other side of each equivalence `RiemannHypothesis ↔ X` of the record off
`RH.riemann_hypothesis`, and `RH.RootFill` (2026-12-23) does the same for the statements that take the root as a hypothesis.
A check of 2026-12-25 took the 86 theorems `RiemannHypothesis ↔ X` of the tree that have no hypothesis and looked for each
`X` among the tree's theorems.

* 73 are theorems already. For 55 a theorem with the same statement, as an expression, is in the tree; 16 more are lines of
  `RH.TieOutFill` on the same source; `RH.CoinDoor.coin_pays` and `RH.GolayTheta.golayLock` stand beside their sources.
* 4 have the root itself as `X` (`RH.Counting.D.rh_iff_strip`, `RH.FoldOrbits.rh_iff_strip`,
  `RH.Helicity.rh_iff_stripZero_re`, and `RH.Paths.Krein.rh_iff_physical_positive`, whose `X` is photon-free positivity).
* 3 are instances of one of the 73 (`jensen_hyperbolic_zero`, `weilKernel_gt_seven_halves`, and the golden boost at `x = φ`).
* The 6 below were not stated. Each line is `tie_fill`, the command of `RH.TieOutFill`, on one of them.

What the six say:

* `YangMillsTheta.ymTorus`: the area transform of the renormalised continuum `SU(2)` Yang–Mills torus vanishes in
  `0 < Re s < ½` only on `Re s = ¼`.
* `LevinsonEquiv.statPos`, `LevinsonEquiv.base_and_cross`: the stationary Weil form is nonnegative at every length, and
  Levinson's condition holds at every step `log n → log (n + 1)`.
* `IcosianStitch.tower3_pairsWithin`: every zero of `ξ` is within the Ramanujan bound at every layer of the icosian
  tower at 3.
* `Door1.noNegPlane`: at every level the pole-free form has no negative plane.
* `PrimeLayer.boosts`: the boost `(Re ρ − ½) log x` of every nontrivial zero vanishes at every scale `x > 1`.

Triviality: nothing here is new mathematics. Each statement is one application of the root to an equivalence the tree
already proves, and `PrimeLayer.boosts` says `Re ρ = ½` in the words of the boost. The file completes the fill: every
equivalent of the root in the tree now has its other side stated as a theorem.
-/

namespace RH.TieOutFill

tie_fill RH.YangMillsTheta.riemannHypothesis_iff_ymTorus as YangMillsTheta.ymTorus
tie_fill RH.LevinsonEquiv.rh_iff_statPos as LevinsonEquiv.statPos
tie_fill RH.LevinsonEquiv.rh_iff_base_and_cross as LevinsonEquiv.base_and_cross
tie_fill RH.IcosianStitch.rh_iff_tower3_pairsWithin as IcosianStitch.tower3_pairsWithin
tie_fill RH.Door1.riemannHypothesis_iff_noNegPlane as Door1.noNegPlane
tie_fill RH.PrimeLayer.rh_iff_boosts as PrimeLayer.boosts

end RH.TieOutFill

#print axioms RH.TieOutFill.YangMillsTheta.ymTorus
#print axioms RH.TieOutFill.LevinsonEquiv.statPos
#print axioms RH.TieOutFill.LevinsonEquiv.base_and_cross
#print axioms RH.TieOutFill.IcosianStitch.tower3_pairsWithin
#print axioms RH.TieOutFill.Door1.noNegPlane
#print axioms RH.TieOutFill.PrimeLayer.boosts
