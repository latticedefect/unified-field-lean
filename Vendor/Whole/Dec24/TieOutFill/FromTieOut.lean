import Vendor.Whole.Dec24.TieOutFill.Fill
import Vendor.Dec13.TieOut

/-!
# The tie-out of 2026-12-13 read off the proved roots

`Vendor.Dec13.TieOut` states, for every equivalence of the record with RH (or GRH) on one side, the other side as a theorem
with hypothesis `RiemannHypothesis` (or `RH.AlpoClose.EveryCharacter`); for every door whose input follows from RH, that
input; for every open statement that follows, that statement. Each line below is one of its statements with the root
supplied: `RH.TieOutFill.<name>` for `RH.TieOut.<name>`. Where several entries of the tie-out state the same thing, one line
stands for all, and the others are named in the comment above it.

Left out: the entries that conclude `RiemannHypothesis`, `RH.Thesis.RiemannHypothesis` or `RH.AlpoClose.EveryCharacter`
again (under hypotheses or not); the entries whose statement is, literally or by definitional equality, a root used here
(`thesisRH`, `leaf`, `stability`, RootFill's photon-free positivity, fold step, Ramanujan bound and dilation bound) or
`RH.CoinPays.ramanujanAt`; and the entries whose statement is already a theorem in this file's imports
(`RH.Golden.goldenRH`, `RH.CoinPays.coin_pays`, `RH.Stitch.TransferStep.widen_core` and `widen_core_ge_three`, and four of
`RH.RootFill`); and two entries whose statement, printed differently, is that of another line here. The folder's notes
name each.
-/

namespace RH.TieOutFill


/-! ## `Bootstrap` -/

-- same statement: Door.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_gap.in0
tie_fill RH.TieOut.Bootstrap.Kerr.rh_iff_zeros_in_gap
-- same statement: Door.Bootstrap.Winding.riemannHypothesis_of_winding_bound.in0_vendored
tie_fill RH.TieOut.Bootstrap.Winding.rh_iff_winding_bound_vendored

/-! ## `BrandtSeries` -/

tie_fill RH.TieOut.BrandtSeries.rh_iff_eisEigen_zeros

/-! ## `Bridge` -/

tie_fill RH.TieOut.Bridge.DeBruijn.realRooted_zero_iff_rh_vendored

/-! ## `ConnectLeeYang` -/

tie_fill RH.TieOut.ConnectLeeYang.rh_iff_realRooted_approximants_vendored

/-! ## `Connections` -/

tie_fill RH.TieOut.Connections.NullWindow.riemannHypothesis_iff_lowerAt_tendsto
tie_fill RH.TieOut.Connections.WidenShell.posAt_succ_iff_crossBound_vendored
tie_fill RH.TieOut.Connections.WidenShell.posAt_succ_iff_crossBound_of_shell_vendored
-- same statement: Door.Paths.FirstFailure.rh_of_allLevels.in0_vendored
tie_fill RH.TieOut.Connections.Wire.widen_core_iff_allLevels_vendored
tie_fill RH.TieOut.Connections.Wire.widen_core_iff_lambdaT_le_zero_vendored
tie_fill RH.TieOut.Connections.Wire.widen_core_iff_li_nonneg_vendored
-- same statement: Door.RungRoute.riemannHypothesis_of_rungMaps.in0_vendored
tie_fill RH.TieOut.Connections.Wire.widen_core_iff_rungMap_all_vendored
tie_fill RH.TieOut.Connections.Wire.widen_core_iff_weilHodgeIndex_vendored

/-! ## `ConnesVSQuad` -/

tie_fill RH.TieOut.ConnesVSQuad.Wire.rh_iff_no_badRung_lt_four_vendored
tie_fill RH.TieOut.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg_vendored

/-! ## `Counting` -/

tie_fill RH.TieOut.Counting.B.rh_iff_floor_ge_flips_vendored
tie_fill RH.TieOut.Counting.D.rh_iff_count_vendored

/-! ## `DimensionCollapse` -/

-- same statement: Door.WiringAuto.door_294.in0_vendored,
-- Door.WiringPass.riemannHypothesis_of_d4Lines_explicit.in0_vendored
tie_fill RH.TieOut.DimensionCollapse.rh_iff_d4Lines_vendored
-- same statement: Door.WiringAuto.door_293.in0_vendored,
-- Door.WiringPass.riemannHypothesis_of_e8Lines_explicit.in0_vendored
tie_fill RH.TieOut.DimensionCollapse.rh_iff_e8Lines_vendored

/-! ## `DoorDeBruijn` -/

-- same statement: Door.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower.in0_vendored,
-- Door.DoorDeBruijn.LiXi.thesisRH_of_li_poly_lower.in0_vendored
tie_fill RH.TieOut.DoorDeBruijn.LiXi.thesisRH_iff_li_poly_lower_vendored
-- same statement: Door.DoorDeBruijn.LiXi.riemannHypothesis_of_li_subexp_lower.in0_vendored,
-- Door.DoorDeBruijn.LiXi.thesisRH_of_li_subexp_lower.in0_vendored
tie_fill RH.TieOut.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower_vendored

/-! ## `EFBridge` -/

-- same statement: Door.EFBridge.riemannHypothesis_of_offLine_zero.in0
tie_fill RH.TieOut.EFBridge.riemannHypothesis_iff_offLine_zero

/-! ## `EisensteinPoint` -/

tie_fill RH.TieOut.EisensteinPoint.rh_iff_eisenstein_points_vendored

/-! ## `FoldOrbits` -/

tie_fill RH.TieOut.FoldOrbits.noSplit_iff_rh_vendored
-- same statement: Door.WiringAuto.door_11.in0_vendored,
-- Door.WiringPass.riemannHypothesis_of_orbitFoldStep.in0_vendored
tie_fill RH.TieOut.FoldOrbits.orbitFoldStep_iff_foldStep_vendored
tie_fill RH.TieOut.FoldOrbits.rh_iff_no_badRung_vendored

/-! ## `FoldStepChase` -/

-- same statement: Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa.in0_vendored,
-- Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt.in0_vendored
tie_fill RH.TieOut.FoldStepChase.foldStepAt_four_iff_quasiRH_vendored
tie_fill RH.TieOut.FoldStepChase.foldStepAt_four_iff_uniform_vendored
tie_fill RH.TieOut.FoldStepChase.foldStepAt_iff_abscissa_vendored
-- same statement: Door.WiringAuto.door_7.in0_vendored
tie_fill RH.TieOut.FoldStepChase.foldStep_iff_abscissa_vendored
tie_fill RH.TieOut.FoldStepChase.rungs_definite_iff_zeroFree_vendored

/-! ## `GhostParity` -/

tie_fill RH.TieOut.GhostParity.rh_iff_ghost_free_vendored

/-! ## `GrossKeatingHeight` -/

tie_fill RH.TieOut.GrossKeatingHeight.gkSplit_noBorn_iff
tie_fill RH.TieOut.GrossKeatingHeight.heightHalf_zero_iff
tie_fill RH.TieOut.GrossKeatingHeight.nonempty_gkHeight_iff

/-! ## `HawkingPage` -/

-- same statement: Door.HawkingPage.riemannHypothesis_of_confined_rungs.in0
tie_fill RH.TieOut.HawkingPage.rh_iff_confined_rungs
tie_fill RH.TieOut.HawkingPage.rh_iff_flips_le_oneLoopFloor
tie_fill RH.TieOut.HawkingPage.rh_iff_primeTrace_le_oneLoop
tie_fill RH.TieOut.HawkingPage.rh_iff_pullback_and_exceptional

/-! ## `HeatStep` -/

-- same statement: Door.HeatStep.riemannHypothesis_of_paysHeat.in0
tie_fill RH.TieOut.HeatStep.rh_iff_paysHeat

/-! ## `Helicity` -/

tie_fill RH.TieOut.Helicity.rh_iff_no_antiAligned_vendored

/-! ## `HodgeRealisation` -/

tie_fill RH.TieOut.HodgeRealisation.rh_iff_nonempty_hodgeRealisation_vendored

/-! ## `HorizonWindow` -/

tie_fill RH.TieOut.HorizonWindow.rh_iff_window_rungs
tie_fill RH.TieOut.HorizonWindow.rh_iff_zero_horizons_coincide_vendored

/-! ## `Hub` -/

tie_fill RH.TieOut.Hub.leaf_iff_selfAdjoint_vendored

/-! ## `KerrComplexTime` -/

-- same statement: Door.KerrComplexTime.Wire.riemannHypothesis_of_cool_corners.in0
tie_fill RH.TieOut.KerrComplexTime.rh_iff_corner_temperature
tie_fill RH.TieOut.KerrComplexTime.rh_iff_resonances_inner_horizon

/-! ## `LeechLock` -/

tie_fill RH.TieOut.LeechLock.riemannHypothesis_iff_bwLock
tie_fill RH.TieOut.LeechLock.riemannHypothesis_iff_bwLockSum
-- same statement: Door.LeechLock.riemannHypothesis_of_leechLock.in1
tie_fill RH.TieOut.LeechLock.riemannHypothesis_iff_leechLock
tie_fill RH.TieOut.LeechLock.riemannHypothesis_iff_leechLockSum
-- same statement: Door.LeechLock.riemannHypothesis_of_lock.in7
tie_fill RH.TieOut.LeechLock.riemannHypothesis_iff_lock
tie_fill RH.TieOut.LeechLock.riemannHypothesis_iff_lockSum

/-! ## `Letter` -/

tie_fill RH.TieOut.Letter.rh_iff_pointwise

/-! ## `LightCone` -/

tie_fill RH.TieOut.LightCone.rh_iff_zeros_confined

/-! ## `LineCount` -/

tie_fill RH.TieOut.LineCount.riemannHypothesis_iff_count_vendored

/-! ## `OneSided` -/

-- same statement: Door.OneSided.riemannHypothesis_of_softLower.in0
tie_fill RH.TieOut.OneSided.riemannHypothesis_iff_softLower

/-! ## `P2M` -/

tie_fill RH.TieOut.P2M.ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds
tie_fill RH.TieOut.P2M.ConnesGreen.weilPositive_iff_all_full_covariance_bounds

/-! ## `Paths` -/

tie_fill RH.TieOut.Paths.Casimir.rh_iff_casimir_floor_vendored
tie_fill RH.TieOut.Paths.Scattering.rh_iff_casimir_parabola_vendored
tie_fill RH.TieOut.Paths.Scattering.rh_iff_resonances_quarter_vendored
tie_fill RH.TieOut.Paths.Scattering.rh_iff_resonances_re_le_quarter_vendored
tie_fill RH.TieOut.Paths.Scattering.rh_iff_zeta_two_mul_vendored
tie_fill RH.TieOut.Paths.Shedding.leaf_iff_shed_vendored

/-! ## `PinnedLatch` -/

tie_fill RH.TieOut.PinnedLatch.free_pencil_limit_iff_rh

/-! ## `Plans` -/

tie_fill RH.TieOut.Plans.DoorWiden.pfLevel_iff_all_cuts_vendored
tie_fill RH.TieOut.Plans.FillM3M7.companionUnitary_iff_mathlibRH
tie_fill RH.TieOut.Plans.Stitches.leaf_iff_definite_double_vendored
tie_fill RH.TieOut.Plans.WidenPrime.rh_iff_steps

/-! ## `RiemannRochAttack` -/

tie_fill RH.TieOut.RiemannRochAttack.exists_weilRR_iff_rh_vendored
tie_fill RH.TieOut.RiemannRochAttack.rr_any_eff_iff_rh_vendored
tie_fill RH.TieOut.RiemannRochAttack.weilRRQ_iff_rh_vendored

/-! ## `SecondDiffDoor` -/

-- same statement: Door.SecondDiffDoor.riemannHypothesis_of_secondDiff.in2,
-- Door.SecondDiffDoor.zeta_ne_zero_of_secondDiff.in2
tie_fill RH.TieOut.SecondDiffDoor.rh_iff_secondDiff

/-! ## `Stitch` -/

tie_fill RH.TieOut.Stitch.TransferStep.widen_core_iff_vendored

/-! ## `Thesis` -/

tie_fill RH.TieOut.Thesis.BornHeight.nonempty_construction_iff_vendored
tie_fill RH.TieOut.Thesis.GraphCasimir.casimir_im_eq_zero_iff_vendored
tie_fill RH.TieOut.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter_vendored

/-! ## `TouchStep` -/

tie_fill RH.TieOut.TouchStep.rh_iff_stretch_residual

/-! ## `TwoSheets` -/

tie_fill RH.TieOut.TwoSheets.riemannHypothesis_iff_golayLock

/-! ## `WalkAngle` -/

-- same statement: Door.WalkAngle.TwoPrimes.riemannHypothesis_of_real_hecke_two_three.in0_vendored
tie_fill RH.TieOut.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three_vendored

/-! ## `WardSpectral` -/

-- same statement: Door.WardSpectral.rh_of_spectral.in0_vendored
tie_fill RH.TieOut.WardSpectral.spectral_iff_rh_vendored

/-! ## `WidenCoreAttempt` -/

tie_fill RH.TieOut.WidenCoreAttempt.cofinal_iff_riemannHypothesis

/-! ## `ZQSwitch` -/

tie_fill RH.TieOut.ZQSwitch.MagicMap.widen_core_iff_poincare_vendored
tie_fill RH.TieOut.ZQSwitch.OneWindow.mathlibRH_iff_energy_vendored
tie_fill RH.TieOut.ZQSwitch.OneWindow.rh_iff_bddBelow_vendored
tie_fill RH.TieOut.ZQSwitch.OneWindow.stability_iff_posSpan_vendored

/-! ## `Bet` -/

-- same statement: Door.WiringPass.riemannHypothesis_of_S3.in0_vendored
tie_fill RH.TieOut.Bet.photonFree_iff_S3_vendored

/-! ## `Bootstrap` -/

tie_fill RH.TieOut.Bootstrap.CriticalDuality.step_iff_critical_approxFar
tie_fill RH.TieOut.Bootstrap.CriticalDuality.step_iff_critical_tailDom
tie_fill RH.TieOut.Bootstrap.CriticalDuality.step_iff_no_critical_below_vendored

/-! ## `FoldStepChase` -/

tie_fill RH.TieOut.FoldStepChase.above_iff_zeroFree_vendored

/-! ## `Hammer` -/

-- same statement: Door.WiringPass.riemannHypothesis_of_dilationStep.in0_vendored
tie_fill RH.TieOut.Hammer.WidenHammer.widen_iff_dilation_vendored
tie_fill RH.TieOut.Hammer.WidenTwo.widenCore_two_iff_vendored

/-! ## `LeechLock` -/

tie_fill RH.TieOut.LeechLock.bwLockSumOnLine_iff
tie_fill RH.TieOut.LeechLock.leechLockSumOnLine_iff

/-! ## `Door.Connections` -/

-- same statement: Door.WiringAuto.door_395.in0_vendored, Door.WiringAuto.door_396.in0_vendored,
-- Door.WiringAuto.door_397.in0_vendored, Door.WiringAuto.door_398.in0_vendored, Door.WiringAuto.door_399.in0_vendored
tie_fill RH.TieOut.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in0_vendored
tie_fill RH.TieOut.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in1_vendored

/-! ## `Door.ConnesVSQuad` -/

tie_fill RH.TieOut.Door.ConnesVSQuad.Wire.riemannHypothesis_of_weilPairing_nonneg_ge_four.in0_vendored

/-! ## `Door.DimensionCollapse` -/

tie_fill RH.TieOut.Door.DimensionCollapse.rh_of_strip.in0_vendored

/-! ## `Door.FoldStepChase` -/

tie_fill RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa.in1_vendored
tie_fill RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt.in1_vendored

/-! ## `Door.Hammer` -/

tie_fill RH.TieOut.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in0_vendored
tie_fill RH.TieOut.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in1_vendored

/-! ## `Door.Horn` -/

tie_fill RH.TieOut.Door.Horn.rh_of_hornLimit.in5_vendored

/-! ## `Door.LevelThree` -/

tie_fill RH.TieOut.Door.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four.in0_vendored

/-! ## `Door.PencilGaps` -/

-- same statement: Door.PencilGaps.riemannHypothesis_of_eichlerGram_sectors.in4_vendored,
-- Door.WiringAuto.door_505.in4_vendored, Door.WiringAuto.door_506.in4_vendored
tie_fill RH.TieOut.Door.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch.in4_vendored

/-! ## `Door.Shot` -/

-- same statement: Door.Shot.zeta_ne_zero_of_selfAdjoint.in0_vendored,
-- Door.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero.in0_vendored
tie_fill RH.TieOut.Door.Shot.rh_of_selfAdjoint.in0_vendored
tie_fill RH.TieOut.Door.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero.in1_vendored

/-! ## `Door.Thesis` -/

-- same statement: Door.WiringAuto.door_262.in0_vendored, Door.WiringAuto.door_263.in0_vendored,
-- Door.WiringAuto.door_264.in0_vendored, Door.WiringAuto.door_265.in0_vendored, Door.WiringAuto.door_266.in0_vendored,
-- Door.WiringAuto.door_267.in0_vendored, Door.WiringAuto.door_268.in0_vendored, Door.WiringAuto.door_271.in0_vendored,
-- Door.WiringAuto.door_272.in0_vendored, Door.WiringAuto.door_273.in0_vendored, Door.WiringAuto.door_274.in0_vendored,
-- Door.WiringAuto.door_275.in0_vendored, Door.WiringAuto.door_276.in0_vendored, Door.WiringAuto.door_277.in0_vendored,
-- Door.WiringAuto.door_279.in0_vendored, Door.WiringAuto.door_283.in0_vendored, Door.WiringAuto.door_285.in0_vendored,
-- Door.WiringAuto.door_286.in0_vendored, Door.WiringAuto.door_287.in0_vendored, Door.WiringAuto.door_288.in0_vendored,
-- Door.WiringAuto.door_289.in0_vendored, Door.WiringAuto.door_292.in0_vendored
tie_fill RH.TieOut.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in0_vendored
tie_fill RH.TieOut.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in1_vendored

/-! ## `Door.WeilParity` -/

-- same statement: Door.WiringAuto.door_297.in0_vendored, Door.WiringAuto.door_298.in0_vendored,
-- Door.WiringAuto.door_306.in0_vendored, Door.WiringAuto.door_437.in0_vendored,
-- Door.WiringPass.riemannHypothesis_of_oddLinearRealisation.in0_vendored, Door.sectors_no_harch.in0_vendored
tie_fill RH.TieOut.Door.WeilParity.riemannHypothesis_of_sectors.in0_vendored

/-! ## `Door.WiringAuto` -/

-- same statement: Door.WiringAuto.door_338.in0_vendored,
-- Door.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_110.in0_vendored
-- same statement: Door.WiringAuto.door_232.in0_vendored, Door.WiringAuto.door_233.in0_vendored,
-- Door.WiringAuto.door_234.in0_vendored, Door.WiringAuto.door_235.in0_vendored, Door.WiringAuto.door_236.in0_vendored,
-- Door.WiringAuto.door_237.in0_vendored, Door.WiringAuto.door_238.in0_vendored, Door.WiringAuto.door_240.in0_vendored,
-- Door.WiringAuto.door_241.in0_vendored, Door.WiringAuto.door_242.in0_vendored, Door.WiringAuto.door_243.in0_vendored,
-- Door.WiringAuto.door_244.in0_vendored, Door.WiringAuto.door_245.in0_vendored, Door.WiringAuto.door_246.in0_vendored,
-- Door.WiringAuto.door_248.in0_vendored, Door.WiringAuto.door_252.in0_vendored, Door.WiringAuto.door_254.in0_vendored,
-- Door.WiringAuto.door_255.in0_vendored, Door.WiringAuto.door_256.in0_vendored, Door.WiringAuto.door_257.in0_vendored,
-- Door.WiringAuto.door_258.in0_vendored, Door.WiringAuto.door_261.in0_vendored, Door.WiringAuto.door_473.in0_vendored,
-- Door.WiringAuto.door_515.in0_vendored, Door.WiringPass.riemannHypothesis_of_real_step.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_158.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_174.in5
tie_fill RH.TieOut.Door.WiringAuto.door_185.in5_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_190.in7_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_192.in5_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_192.in6_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_203.in5
tie_fill RH.TieOut.Door.WiringAuto.door_223.in5_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_223.in6_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_233.in3_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_236.in3
tie_fill RH.TieOut.Door.WiringAuto.door_246.in3_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_266.in3
tie_fill RH.TieOut.Door.WiringAuto.door_275.in3_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_326.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_326.in1_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_337.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_340.in7_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_343.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_382.in1_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_387.in1_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_403.in2
tie_fill RH.TieOut.Door.WiringAuto.door_413.in2_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_421.in2_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_421.in3_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_426.in2_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_427.in2
tie_fill RH.TieOut.Door.WiringAuto.door_497.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_497.in1_vendored
-- same statement: Door.WiringAuto.door_65.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_501.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_52.in1
tie_fill RH.TieOut.Door.WiringAuto.door_57.in1
tie_fill RH.TieOut.Door.WiringAuto.door_78.in5
tie_fill RH.TieOut.Door.WiringAuto.door_9.in0_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_96.in5_vendored
tie_fill RH.TieOut.Door.WiringAuto.door_96.in6_vendored

/-! ## `Door.WiringPass` -/

tie_fill RH.TieOut.Door.WiringPass.riemannHypothesis_of_certified_gram_sectors.in16_vendored
tie_fill RH.TieOut.Door.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs.in1_vendored

/-! ## `Door.ZQSwitch` -/

tie_fill RH.TieOut.Door.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three.in0_vendored

end RH.TieOutFill
