import Vendor.Whole.Dec24.TieOutFill.Fill
import Vendor.Whole.Dec23.QueensKerr.QueensKerr
import Vendor.Whole.Dec23.QueensKerr.HorizonMetric
import Vendor.Whole.Nov11.YmPositivity.WeilKernel
import Vendor.Nov01.Scattering
import Vendor.Whole.Nov01.ConnectLeeyang.XiHub
import Vendor.Whole.Dec18.TurokCmHartnollMp.SelbergHalf
import Vendor.Nov05.Wire
import Vendor.Whole.Nov21.CrossThread.CrossThread
import Vendor.Whole.Nov21.ModeClock.ModeClock
import Vendor.Whole.Nov21.SpiralTime.SpiralTime
import Vendor.Whole.Nov21.ThetaLifts.ThetaLifts
import Vendor.Whole.Nov21.IcosianTower.TowerDilation
import Vendor.Whole.Nov16.TouchStep
import Vendor.Whole.Nov19.HeatRamanujan
import Vendor.Whole.Nov20.GoldenRungs.GoldenRungs
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Nov21.Hconv.HconvLevels
import Vendor.P2M.Theorems.Thm_ConnesGreen_mathlib_RH_iff_cofinal_quartet_half_windows

/-!
# The equivalences with RH stated after the tie-out, read off the proved roots

Each line is an equivalence of the record, `RH ↔ S` or `S ↔ RH` (RH as Mathlib's `RiemannHypothesis`, as the thesis's
`RH.Thesis.RiemannHypothesis`, or as the leaf), that the tie-out of 2026-12-13 does not state. `tie_fill` supplies the root
and gives `S` as a theorem, with every other hypothesis of the equivalence as it is stated.

The constructions joined to RH this way: the Kerr horizon (its curvature at the pole, and the limit of its Gauss curvature),
the Yang–Mills Weil kernel and Gram matrix, the Lax–Phillips semigroup, `Ξ` on the critical line, the Selberg Laplacian at
level 2, the Poisson count of the zeros, the two light-cone threads, the mode clocks, the spiral transports, the theta
lifts, the icosian tower's dilations, the touch step, the Ramanujan pairs, the golden boost, the Hawking page's
confined rungs, the Iwasawa tower door, and ConnesGreen's quartets.

The Lax–Phillips lines are door statements: each holds for every `L` with `L.ModularSpectrum`.

Left out: `RH.KerrComplexTime.rh_iff_corner` and `RH.BoundGivesHeat.rh_iff_pairsWithin`, whose other sides are already the
theorems `RH.RootFill.FoldOrbits.rungDefinite` and `RH.RootFill.KerrOfRH.pairs_within`, and `RH.Helicity.rh_iff_stripZero_re`,
whose other side is the thesis's RH.
-/

namespace RH.TieOutFill

/-! ## The Kerr horizon (`RH.QueensKerr`, `RH.HawkingPage`) -/

tie_fill RH.QueensKerr.rh_iff_horizonPoleCurvature as QueensKerr.horizonPoleCurvature
tie_fill RH.QueensKerr.rh_iff_horizon_curvature as QueensKerr.horizon_curvature
tie_fill RH.HawkingPage.rh_iff_strictly_confined_rungs as HawkingPage.strictly_confined_rungs

/-! ## Yang–Mills positivity (`RH.YMPositivity`) -/

tie_fill RH.YMPositivity.rh_iff_weilKernel as YMPositivity.weilKernel_nnKernel
tie_fill RH.YMPositivity.rh_iff_gram_gt_seven_halves as YMPositivity.gram_gt_seven_halves

/-! ## Scattering (`RH.Paths.Scattering.LaxPhillips`): door statements, for every `L` with a modular spectrum -/

tie_fill RH.Paths.Scattering.LaxPhillips.rh_iff_LP_decay_vendored as LaxPhillips.LP_decay
tie_fill RH.Paths.Scattering.LaxPhillips.rh_iff_LP_vertical_vendored as LaxPhillips.LP_vertical

/-! ## `Ξ` on the line, the Selberg Laplacian, the zero count (`RH.ConnectLeeYang.XiHub`, `RH.SelbergHalf`,
`RH.LineCount`) -/

tie_fill RH.ConnectLeeYang.XiHub.riemannHypothesis_iff_xiLine_real_zeros as XiHub.xiLine_real_zeros
tie_fill RH.ConnectLeeYang.XiHub.leaf_iff_xi_zeroFree as XiHub.xi_zeroFree
tie_fill RH.ConnectLeeYang.XiHub.zeroFree_xi_limit_iff as XiHub.zeroFree_xi_limit
tie_fill RH.SelbergHalf.rh_iff_selberg_zeros as SelbergHalf.selberg_zeros
tie_fill RH.LineCount.riemannHypothesis_iff_poisson_vendored as LineCount.poisson

/-! ## Threads, clocks, transports, lifts (`RH.CrossThread`, `RH.ModeClock`, `RH.SpiralTime`, `RH.ThetaLifts`) -/

tie_fill RH.CrossThread.rh_iff_two_threads as CrossThread.two_threads
tie_fill RH.ModeClock.rh_iff_zeros_clocks as ModeClock.zeros_clocks
tie_fill RH.SpiralTime.spiralTransport_iff_rh as SpiralTime.spiralTransport
tie_fill RH.SpiralTime.halfStepTransport_iff_rh as SpiralTime.halfStepTransport
tie_fill RH.ThetaLifts.rh_iff_exponent_in_half_lattice as ThetaLifts.exponent_in_half_lattice

/-! ## Dilations, heat and Ramanujan pairs, the golden boost, the tower door (`RH.TowerDilation`, `RH.TouchStep`,
`RH.HeatRamanujan`, `RH.GoldenRungs`, `RH.HconvLevels`) -/

tie_fill RH.TowerDilation.rh_iff_tower_pairsWithin as TowerDilation.tower_pairsWithin
tie_fill RH.TowerDilation.rh_iff_secondDiff_layer as TowerDilation.secondDiff_layer
tie_fill RH.TouchStep.rh_iff_touch_step as TouchStep.touch_step
tie_fill RH.HeatRamanujan.rh_iff_ramanujan_pairs as HeatRamanujan.ramanujan_pairs
tie_fill RH.GoldenRungs.riemannHypothesis_iff_quantised_boost_at as GoldenRungs.quantised_boost_at
tie_fill RH.HconvLevels.tower_door_says_nothing as HconvLevels.tower_door_input

/-! ## ConnesGreen's quartets (Prove2me) -/

tie_fill ConnesGreen.mathlib_RH_iff_cofinal_quartet_half_windows as ConnesGreen.cofinal_quartet_half_windows

end RH.TieOutFill
