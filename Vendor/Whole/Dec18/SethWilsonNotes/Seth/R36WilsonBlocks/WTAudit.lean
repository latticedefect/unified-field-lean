import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTLimit

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open R35.Spokes R35.Block R35.Block.Reflected Filter R35.Cut StatementsV3 YMIRBasin.ConcreteLink

#print axioms R35.Block.ramp
#print axioms R35.Block.ramp_adj
#print axioms R35.Block.ramp_first
#print axioms R35.Block.ramp_zero
#print axioms R35.Block.ramp_target
#print axioms R35.Block.ramp_source
#print axioms R35.Block.gen_preimage
#print axioms R35.Block.weighted_cycle
#print axioms R35.Block.depth
#print axioms R35.Block.tilt
#print axioms R35.Block.tilt_pos
#print axioms R35.Block.tilt_ratio
#print axioms R35.Block.tilt_budget
#print axioms R35.Block.weighted_comparison
#print axioms R35.Block.tilt_wilson
#print axioms R35.Block.tilt_row
#print axioms R35.Block.micro
#print axioms R35.Block.micro_pos
#print axioms R35.Block.micro_sq
#print axioms R35.Block.micro_gain
#print axioms R35.Block.exp_rate
#print axioms R35.Block.fluct
#print axioms R35.Block.fluct_zero
#print axioms R35.Block.fluct_cov
#print axioms R35.Block.InTimes
#print axioms R35.Block.inTimes_prod
#print axioms R35.Block.inTimes_fluct
#print axioms R35.Block.sigmaW
#print axioms R35.Block.select_depth
#print axioms R35.Block.window_cov
#print axioms R35.Block.product_cov
#print axioms R35.Block.Reflected.configShift_zero
#print axioms R35.Block.Reflected.configShift_configShift
#print axioms R35.Block.Reflected.configShift_neg_left
#print axioms R35.Block.Reflected.configShift_neg_right
#print axioms R35.Block.Reflected.latticeShift_add
#print axioms R35.Block.Reflected.measurePreserving_configShift
#print axioms R35.Block.Reflected.wilsonAction_configShift
#print axioms R35.Block.Reflected.configShiftEquiv
#print axioms R35.Block.Reflected.configShiftEquiv_apply
#print axioms R35.Block.Reflected.wilsonExpectation_configShift
#print axioms R35.Block.Reflected.timeShiftSite
#print axioms R35.Block.Reflected.timeShiftSite_zero
#print axioms R35.Block.Reflected.timeShiftSite_add
#print axioms R35.Block.Reflected.wilsonExpectation_rp_cauchy_schwarz
#print axioms R35.Block.Reflected.continuous_configShift
#print axioms R35.Block.Reflected.timeShiftObs
#print axioms R35.Block.Reflected.subMeanObs
#print axioms R35.Block.Reflected.multiPointConnGram
#print axioms R35.Block.Reflected.timeShiftObs_zero
#print axioms R35.Block.Reflected.timeShiftObs_configShift_timeShift
#print axioms R35.Block.Reflected.continuous_timeShiftObs
#print axioms R35.Block.Reflected.continuous_subMeanObs
#print axioms R35.Block.Reflected.wilsonExpectation_timeShiftObs
#print axioms R35.Block.Reflected.wilsonExpectation_timeShiftObs_siteReflect
#print axioms R35.Block.Reflected.multiPointConnGram_eq_subMean
#print axioms R35.Block.Reflected.supportedOnPosHalf_subMeanObs
#print axioms R35.Block.Reflected.supportedOnPosHalf_timeShift_subMeanObs
#print axioms R35.Block.Reflected.multiPointConnGram_diag_nonneg
#print axioms R35.Block.Reflected.multiPointConnGram_cauchy_schwarz
#print axioms R35.Block.Reflected.siteReflectSite_add_timeShiftSite
#print axioms R35.Block.Reflected.siteReflectConfig_configShift_timeShift
#print axioms R35.Block.Reflected.multiPointConnGram_shift
#print axioms R35.Block.Reflected.multiPointConnGram_eq_zero_add
#print axioms R35.Block.Reflected.multiPointConnGram_even_nonneg
#print axioms R35.Block.Reflected.multiPointConnGram_logConvex
#print axioms R35.Block.Reflected.multiPointConnGram_threePoint_logConvex
#print axioms R35.Block.Reflected.move
#print axioms R35.Block.Reflected.mirror
#print axioms R35.Block.Reflected.mirror_times
#print axioms R35.Block.Reflected.move_times
#print axioms R35.Block.Reflected.move_positive
#print axioms R35.Block.Reflected.move_sigma
#print axioms R35.Block.Reflected.mirror_sigma
#print axioms R35.Block.Reflected.translated_cov
#print axioms R35.Block.scaled_row
#print axioms R35.Block.decay_volume_first
#print axioms R35.Block.decay_physical
#print axioms R35.Block.profile_lc
#print axioms R35.Block.profile_estimate
#print axioms R35.Block.Reflected.connected
#print axioms R35.Block.Reflected.gram_upper
#print axioms R35.Block.Reflected.reflected_volume
#print axioms R35.Block.Reflected.reflected_refinement
#print axioms limsup_mul_le
#print axioms YMCentre.LogConvexGap.seq_ratio_le

example (β : ℝ) (ht : PinnedTest 0 β 16 2 (stepC (1^2/4^0))) :
    ‖rowTransfer 0 β (0 : ZMod (16*2)) (12 : ZMod (16*2))‖ ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+1) * (4 : ℕ))) :=
  scaled_row (n:=16) (h:=2) 0 β (by decide) (by decide) (by norm_num : (0:ℝ)<1)
    0 4 12 ht (by decide) (by decide)

example (M : ℕ → ℕ) [∀ v, NeZero (M v)] (β : ℝ) (s : ℕ)
    (F : ∀ v, C(LatticeConfig 2 (2*M v), ℝ))
    (hvol : Tendsto M atTop atTop)
    (htest : ∀ᶠ v in atTop, PinnedTest 0 β (M v) 2 (stepC (1^2/4^0)))
    (hF : ∀ᶠ v in atTop, InTimes 0 (fun p => p < s*2) (F v))
    {C : ℝ} (hC : ∀ᶠ v in atTop, sigmaW β (F v) ≤ C) :
    limsup (fun v => connected β (F v) 2 1) atTop ≤
      (1/4:ℝ) * limsup (fun v => connected β (F v) 2 0) atTop := by
  have he := (reflected_volume M M 2 β (by decide) (by norm_num : (0:ℝ)<1) 0 s F
    hvol (fun v => Nat.mul_comm _ _) htest hF hC 1).2
  norm_num at he
  exact he

example (g : ℕ → ℕ → ℝ) {q C : ℝ} (hq : 0 < q)
    (hpos : ∀ m, ∀ᶠ v in atTop, 0 ≤ g m v)
    (hb : ∀ m, ∀ᶠ v in atTop, g m v ≤ C*q^m)
    (hl : ∀ m, ∀ᶠ v in atTop, g (m+1) v ^ 2 ≤ g m v * g (m+2) v) :
    limsup (g 1) atTop ≤ q * limsup (g 0) atTop := by
  simpa only [pow_one] using (profile_estimate g hq hpos hb hl 1).2
