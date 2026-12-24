import Vendor.Whole.Dec22.YangMillsTheta.ContinuumLimit

/-!
# Seth's toy mass bound is sharp

Seth's coefficient `ĉ_k(β)` is the spin-`k/2` Wilson weight `W_k(β) = decayRatio k (β/2)` of
`RH.YangMillsTheta.ContinuumLimit` (`RH.MigdalJoin.cHat_eq_decayRatio`).

* **`tendsto_mass`**: `β · (−log ĉ_k(β)) → k(k + 2)/2`, the quadratic Casimir, for every `k`.
* `tendsto_toy_mass`: `β · (−log ĉ₂(β)) → 4`, the rate of Seth's toy gap; `tendsto_fund_mass`: `β · (−log ĉ₁(β)) → 3/2`.
* **`toy_mass_lower_sharp`**: Seth's lower bound `(4/β)(1 − 2/β) ≤ −log ĉ₂(β)` (`YMCentre.Toy2D.cHat_one_scaling`) has ratio
  to `−log ĉ₂(β)` tending to `1`.
* `tendsto_tension`: the string tension `σ_k(β/2) = −log W_k(β/2)` of `RH.WilsonLoops` has `β σ_k(β/2) → k(k + 2)/2`.

Why it is here: it joins Seth's 2D toy gap (`YMCentre.Toy2D.toy2D_mass_lower`) with the weak-coupling Casimir rates of the
continuum limit (`RH.YangMillsTheta.tendsto_weight`) and the tree's string tension (`RH.WilsonLoops.tension`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeCoupling

open Real Filter Topology RH.ClassGaugeBridge RH.YangMillsTheta

theorem cHat_eq_weight {β : ℝ} (hβ : 0 < β) (k : ℕ) : YMCentre.Toy2D.cHat β k = weight k β :=
  RH.MigdalJoin.cHat_eq_decayRatio hβ k

/-- `x(1 − w) ≤ x(−log w) ≤ x(1 − w)/w` for `x ≥ 0`, `w > 0`. -/
theorem mul_neg_log_bounds {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    x * (1 - w) ≤ x * -Real.log w ∧ x * -Real.log w ≤ x * (1 - w) / w := by
  refine ⟨mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hw]) hx, ?_⟩
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hx
  have h := Real.one_sub_inv_le_log_of_pos hw
  rw [sub_div, div_self hw.ne', one_div]
  linarith

/-- **The mass of every spin tends to its Casimir**: `β · (−log ĉ_k(β)) → k(k + 2)/2`. -/
theorem tendsto_mass (k : ℕ) :
    Tendsto (fun β => β * -Real.log (YMCentre.Toy2D.cHat β k)) atTop (𝓝 ((k : ℝ) * (k + 2) / 2)) := by
  have hr := tendsto_weight k
  have h1 := tendsto_one_of_rate hr
  have hu : Tendsto (fun x => x * (1 - weight k x) / weight k x) atTop (𝓝 ((k : ℝ) * (k + 2) / 2)) := by
    have h := hr.div h1 one_ne_zero
    rwa [div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [cHat_eq_weight hx]
    exact (mul_neg_log_bounds hx.le (weight_pos k hx)).1
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [cHat_eq_weight hx]
    exact (mul_neg_log_bounds hx.le (weight_pos k hx)).2

/-- **The toy's mass rate**: `β · (−log ĉ₂(β)) → 4`. -/
theorem tendsto_toy_mass : Tendsto (fun β => β * -Real.log (YMCentre.Toy2D.cHat β 2)) atTop (𝓝 4) := by
  have h := tendsto_mass 2
  have e : ((2 : ℕ) : ℝ) * ((2 : ℕ) + 2) / 2 = 4 := by norm_num
  rw [e] at h
  exact h

/-- **The fundamental mass rate**: `β · (−log ĉ₁(β)) → 3/2`. -/
theorem tendsto_fund_mass : Tendsto (fun β => β * -Real.log (YMCentre.Toy2D.cHat β 1)) atTop (𝓝 (3 / 2)) := by
  have h := tendsto_mass 1
  have e : ((1 : ℕ) : ℝ) * ((1 : ℕ) + 2) / 2 = 3 / 2 := by norm_num
  rw [e] at h
  exact h

/-- **Seth's toy mass bound is sharp**: `(4/β)(1 − 2/β) / (−log ĉ₂(β)) → 1`. -/
theorem toy_mass_lower_sharp :
    Tendsto (fun β => (4 / β) * (1 - 2 / β) / -Real.log (YMCentre.Toy2D.cHat β 2)) atTop (𝓝 1) := by
  have hn : Tendsto (fun β : ℝ => 4 - 8 / β) atTop (𝓝 4) := by
    have h' : Tendsto (fun β : ℝ => 8 / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub h'
  have h := hn.div tendsto_toy_mass (by norm_num)
  rw [div_self (by norm_num : (4 : ℝ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have e : 4 - 8 / β = β * ((4 / β) * (1 - 2 / β)) := by field_simp; ring
  show (4 - 8 / β) / (β * -Real.log (YMCentre.Toy2D.cHat β 2)) = _
  rw [e, mul_div_mul_left _ _ hβ.ne']

/-- **The string tension in lattice units tends to the Casimir**: `β σ_k(β/2) → k(k + 2)/2`. -/
theorem tendsto_tension (k : ℕ) :
    Tendsto (fun β => β * RH.WilsonLoops.tension k (β / 2)) atTop (𝓝 ((k : ℝ) * (k + 2) / 2)) := by
  refine (tendsto_mass k).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [cHat_eq_weight hβ]
  rfl

end RH.HeckeCoupling
