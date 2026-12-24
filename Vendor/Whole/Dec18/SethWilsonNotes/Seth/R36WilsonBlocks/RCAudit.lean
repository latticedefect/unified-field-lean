import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCBinary

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open R35.Spokes R35.Block R35.Block.Reflected R35.Cut Filter StatementsV3 YMIRBasin.ConcreteLink
#print axioms R35.Block.charged_cycle
#print axioms R35.Block.rescue
#print axioms R35.Block.rescue_apart
#print axioms R35.Block.rescue_inj
#print axioms R35.Block.rescue_sum
#print axioms R35.Block.schur_energy
#print axioms R35.Block.coeff
#print axioms R35.Block.coeff_floor
#print axioms R35.Block.coeff_pos
#print axioms R35.Block.edge_budget
#print axioms R35.Block.Compensated
#print axioms R35.Block.FarSquare
#print axioms R35.Block.cycle_compensated
#print axioms R35.Block.signed_compensated
#print axioms R35.Block.weighted_compensated
#print axioms R35.Block.physical_dense
#print axioms R35.Block.VanishAt
#print axioms R35.Block.vanish_mean
#print axioms R35.Block.GoodQuiet
#print axioms R35.Block.localized_gain
#print axioms R35.Block.GoodSpatial
#print axioms R35.Block.good_quiet
#print axioms R35.Block.fluctBlock
#print axioms R35.Block.loss_physical
#print axioms R35.Block.LocalCost
#print axioms R35.Block.RefreshCost
#print axioms R35.Block.AveragedTest
#print axioms R35.Block.refresh_pay
#print axioms R35.Block.averaged_compensated
#print axioms R35.Block.wilson_far
#print axioms R35.Block.specific_angle
#print axioms R35.Block.mean_factors
#print axioms R35.Block.localized_loss
#print axioms R35.Block.compensated_comparison
#print axioms R35.Block.avg_wilson
#print axioms R35.Block.avg_row
#print axioms R35.Block.avg_scaled_row
#print axioms R35.Block.avg_volume_first
#print axioms R35.Block.avg_physical
#print axioms R35.Block.avg_window_cov
#print axioms R35.Block.Reflected.avg_gram_upper
#print axioms R35.Block.Reflected.avg_reflected_volume
#print axioms R35.Block.Reflected.avg_reflected_refinement
#print axioms R35.Block.binary_schur
#print axioms R35.Block.split_cost
#print axioms R35.Block.quota
#print axioms R35.Block.RareSpatial
#print axioms R35.Block.rare_averaged
#print axioms R35.Block.averaged_of_pinned
#print axioms R35.Block.quota_value
#print axioms R35.Block.some_good
#print axioms R35.Block.Reflected.rare_decay
#print axioms ContinuousMap.toLp_denseRange
#print axioms norm_sub_sq_real

example : rescue (7 : Fin 8) 0 = 1 ∧ rescue (0 : Fin 8) 7 = 6 := by decide

example : quota (8/17) (1/34) = 1/76 ∧ (8/17:ℝ)-1/34=15/34 :=
  ⟨quota_value, by norm_num⟩

example (β : ℝ) (hr : RareSpatial 0 β 16 2 (8/17) (1/34)) :
    ‖rowTransfer 0 β (0 : ZMod (16*2)) (10 : ZMod (16*2))‖ ≤ 3/5 := by
  have hx := rare_averaged 0 β (by decide : 2 ≤ 2)
    (by norm_num : (2:ℝ)/5<8/17) (by norm_num) (by norm_num : (0:ℝ)<1/34) (by norm_num) hr
  rw [show (8/17:ℝ) = stepC ((1/4)^2) by norm_num [stepC]] at hx
  have he := avg_row (n:=16) (h:=2) 0 β (by decide) (by decide) (by norm_num : (0:ℝ)<1/4)
    hx 4 10 (by decide) (by decide)
  apply he.trans
  rw [div_le_iff₀ (by positivity)]
  apply Real.sqrt_le_iff.mpr
  norm_num

example (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      RareSpatial 0 (β k) (n k v) (H k) (8/17) (1/34))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) 0) atTop ≤ B) :
    limsup (fun k => limsup (fun v => connected (β k) (F k v) (H k) 1) atTop) atTop ≤
      (16/25:ℝ) * limsup (fun k =>
        limsup (fun v => connected (β k) (F k v) (H k) 0) atTop) atTop := by
  simpa only [pow_one] using (rare_decay M n H s β F hh hvol hL ht hF hC hB 1).2
