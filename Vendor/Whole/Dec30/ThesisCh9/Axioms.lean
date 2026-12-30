import Vendor.Whole.Dec30.ThesisCh9.GapFloor
import Vendor.Whole.Dec30.ThesisCh9.SurfaceGap
import Vendor.Whole.Dec30.ThesisCh9.Tiling
import Vendor.Whole.Dec30.ThesisCh9.RootFrame
import Vendor.Whole.Dec30.ThesisCh9.Checks
import Vendor.Whole.Dec30.ThesisCh9.Joint
import Vendor.Whole.Dec30.ThesisCh9.Blocked
import Vendor.Whole.Dec30.ThesisCh9.AdsThermal
import Vendor.Whole.Dec30.ThesisCh9.BlockedRunning

#print axioms RH.ThesisCh9.moments_supersingular
#print axioms RH.ThesisCh9.gap_ge
#print axioms RH.ThesisCh9.gap_floor_sharp
#print axioms RH.ThesisCh9.gap_floor_isGLB
#print axioms RH.ThesisCh9.floor_is_window
#print axioms RH.ThesisCh9.tower_gap
#print axioms RH.ThesisCh9.floor_ratio_gt_three
#print axioms RH.ThesisCh9.pair_le
#print axioms RH.ThesisCh9.surface_gap
#print axioms RH.ThesisCh9.surface_gap_every_level
#print axioms RH.ThesisCh9.two_cos_int_iff
#print axioms RH.ThesisCh9.crystallographic_restriction
#print axioms RH.ThesisCh9.chord_sq_int_iff
#print axioms RH.ThesisCh9.tiling_iff_ads
#print axioms RH.ThesisCh9.strictRoot_iff_ratio
#print axioms RH.ThesisCh9.tower_ratio_isLUB
#print axioms RH.ThesisCh9.netRatio_lt_of_lt
#print axioms RH.ThesisCh9.netRatio_prime_le
#print axioms RH.ThesisCh9.prime_root_mass
#print axioms RH.ThesisCh9.root_q_tendsto_one
#print axioms RH.ThesisCh9.adsDim_tendsto
#print axioms RH.ThesisCh9.not_sum_three_sq
#print axioms RH.ThesisCh9.fcc_parity
#print axioms RH.ThesisCh9.fcc_empty
#print axioms RH.ThesisCh9.fcc_shells
#print axioms RH.ThesisCh9.fcc_cumulative
#print axioms RH.ThesisCh9.sigma_degrees
#print axioms RH.ThesisCh9.c2_four
#print axioms RH.ThesisCh9.c2_six
#print axioms RH.ThesisCh9.primeFactors_window
#print axioms RH.ThesisCh9.primes_seven
#print axioms RH.ThesisCh9.fractions_within
#print axioms RH.ThesisCh9.pair_decouple
#print axioms RH.ThesisCh9.eig_mem
#print axioms RH.ThesisCh9.joint_ge
#print axioms RH.ThesisCh9.jointPlanch_prod
#print axioms RH.ThesisCh9.joint_floor_sharp
#print axioms RH.ThesisCh9.hasRatio_pow
#print axioms RH.ThesisCh9.strictRootAt_of_hasRatio
#print axioms RH.ThesisCh9.blocked_root_two
#print axioms RH.ThesisCh9.exists_block_two
#print axioms RH.ThesisCh9.anomaly_eq
#print axioms RH.ThesisCh9.at_hawkingPage
#print axioms RH.ThesisCh9.supercooled_negative
#print axioms RH.ThesisCh9.heat_pos
#print axioms RH.ThesisCh9.anomaly_tail
#print axioms RH.ThesisCh9.tail_over_latent
#print axioms RH.ThesisCh9.tail_over_latent_ads5
#print axioms RH.ThesisCh9.anomaly_ads5
#print axioms RH.ThesisCh9.heat_ads5
#print axioms RH.ThesisCh9.peak_ads5
#print axioms RH.ThesisCh9.peak_temperature_ads5
#print axioms RH.ThesisCh9.peak_over_latent_ads5
#print axioms RH.ThesisCh9.ads5_thermal
#print axioms RH.ThesisCh9.threshold_pos
#print axioms RH.ThesisCh9.threshold_eq_logCosh
#print axioms RH.ThesisCh9.rootTwo_of_time
#print axioms RH.ThesisCh9.rootTime_bounded_iff
#print axioms RH.ThesisCh9.flow_block
#print axioms RH.ThesisCh9.running_block_fixed
#print axioms RH.ThesisCh9.ricci_root_two
#print axioms RH.ThesisCh9.mk_block_unbounded
#print axioms RH.ThesisCh9.running_fewer_doublings
