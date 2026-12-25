import Vendor.Whole.Dec25.RapidityPause.RapidityPause

/-!
# The pause on two clocks: forever on one, a quarter turn on the other

Tom, 2026-12-25: "isn' there something with time dilation and howwe view this".

The rates of `Motion` carry the factor `1 − β²`, and `1 − β² = 1/cosh² x` is the time dilation squared between two neighbouring cells of
relative rapidity `x = √Δ k` (`RH.RapidityFreeze.one_sub_tanh_sq`; at the rung `q` it is `RH.BoostRotation.kappa_eq_sech_sq`, "the
contraction is the squared time dilation"). A pause is that factor going to zero. This file adds up the dilated time `dτ = dt/cosh x`.

* **A steady push.** At a frozen end the rapidity grows as `x = κt`, `κ = √Δ |push|`. `ownTime κ t = gd(κt)/κ`, with `gd` the record's
  Wick angle (`WickAngle.gd`). `ownTime_deriv`: its slope is the dilation `1/cosh(κt)`. **`boost_is_rotation`**: `tanh(κt) = sin(κτ)`: the
  boost on the clock `t` is a rotation on the clock `τ`. **`ownTime_tendsto`**, `ownTime_lt`: as `t → ∞`, `τ` rises to `π/(2κ)`, a quarter
  turn, and never reaches it.
* **Every pause that lasts forever.** `Motion.own_time_finite`: on every solution whose lengths settle, along each axis with a push that is
  not zero in the limit, the dilated time from any `T > 0` to the end is finite. `Motion.quarter_turn`: the Wick angle tends to `+π/2`
  on the two shorter axes and to `−π/2` on the longest.
* **The end with `a₁² = a₂² = Δ/2`, `a₃² = Δ`.** `even_end`: its pushes are `1/Δ, 1/Δ, −1/Δ`, so `κ = 1/√Δ` on all three axes, and
  `even_end_time`: the dilated time is `(π/2) √Δ`, a quarter of a circle whose radius is one cell.

What is a reading and not a theorem: that `τ` is the time one cell sees pass on its neighbour. In `Motion` every cell at rest has the
clock `t`; `1/cosh x` is the rate at which one cell sees its neighbour's clock run, by special relativity between their normals.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RapidityPause

open Real Filter Set MeasureTheory
open WickAngle (gd sin_gd cos_gd gd_mem)
open RH.GravityLaw.BianchiTwo (tendsto_tanh_atTop')
open RH.RapidityFreeze (gd_hasDerivAt)
open scoped BigOperators Topology

/-! ## 1. A steady push -/

/-- The time `∫ dt/cosh(κt)` from `t = 0`. -/
def ownTime (κ t : ℝ) : ℝ := gd (κ * t) / κ

/-- **Its slope is the time dilation** `1/cosh(κt)`. -/
theorem ownTime_deriv {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : HasDerivAt (ownTime κ) (1 / cosh (κ * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => κ * t) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have h2 := ((gd_hasDerivAt (κ * t)).comp t h1).div_const κ
  rw [cos_gd] at h2
  exact h2.congr_deriv (by field_simp)

/-- **The boost on the clock `t` is a rotation on the clock `τ`**: `tanh(κt) = sin(κτ)`, and the dilation is `cos(κτ)`. -/
theorem boost_is_rotation {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    tanh (κ * t) = sin (κ * ownTime κ t) ∧ 1 / cosh (κ * t) = cos (κ * ownTime κ t) := by
  rw [ownTime, mul_div_cancel₀ _ hκ.ne', sin_gd, cos_gd]
  exact ⟨rfl, rfl⟩

theorem gd_eq_arcsin (x : ℝ) : gd x = arcsin (tanh x) := by
  rw [← sin_gd, arcsin_sin (gd_mem x).1.le (gd_mem x).2.le]

theorem gd_tendsto {x : ℝ → ℝ} (h : Tendsto x atTop atTop) : Tendsto (fun t => gd (x t)) atTop (𝓝 (π / 2)) := by
  simp only [gd_eq_arcsin]
  have := (continuous_arcsin.tendsto 1).comp (tendsto_tanh_atTop'.comp h)
  rwa [arcsin_one] at this

/-- **Forever on the clock `t` is a quarter turn on the clock `τ`.** -/
theorem ownTime_tendsto {κ : ℝ} (hκ : 0 < κ) : Tendsto (ownTime κ) atTop (𝓝 (π / (2 * κ))) := by
  have h := (gd_tendsto (tendsto_id.const_mul_atTop hκ)).div_const κ
  rw [div_div] at h
  exact h

/-- The quarter turn is not reached at any time `t`. -/
theorem ownTime_lt {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : ownTime κ t < π / (2 * κ) := by
  rw [← div_div]
  exact div_lt_div_of_pos_right (gd_mem _).2 hκ

/-! ## 2. Every pause that lasts forever -/

section Forever

variable {Δ : ℝ} {b k : Fin 3 → ℝ → ℝ}

/-- An axis pushed one way in the limit: its rapidity grows at least at a steady pace. -/
theorem Motion.linear (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i))) {i : Fin 3}
    {σ : ℝ} (hp : 0 < σ * push B i) : ∀ᶠ t in atTop, σ * push B i / 4 * t ≤ σ * k i t := by
  have hcV : Continuous vol := by unfold vol; fun_prop
  have hV := (hcV.tendsto B).comp (tendsto_pi_nhds.2 hb)
  have hB := vol_pos B
  set c := vol B * (σ * push B i) with hc
  have hc0 : 0 < c := mul_pos hB hp
  have h1 : Tendsto (fun t => σ * (vol (fun m => b m t) * k i t) - c / 2 * t) atTop atTop := by
    refine atTop_of_slope (T := 0) (half_pos hc0)
      (fun t ht => ((h.mom t ht i).const_mul σ).sub ((hasDerivAt_id t).const_mul (c / 2))) ?_
    have h2 := ((h.mom_slope hΔ hb i).const_mul σ).sub_const (c / 2 * 1)
    rwa [show σ * (vol B * push B i) - c / 2 * 1 = c / 2 by rw [hc]; ring] at h2
  filter_upwards [h1.eventually_ge_atTop 0, eventually_gt_atTop 0,
    hV.eventually (gt_mem_nhds (by linarith : vol B < 2 * vol B))] with t h3 h4 h5
  have hv := vol_pos fun m => b m t
  have h6 : vol B * (σ * push B i) / 2 * t ≤ vol (fun m => b m t) * (σ * k i t) := by linarith
  have h7 : 0 < σ * k i t := by
    have : 0 < vol B * (σ * push B i) / 2 * t := by positivity
    exact (mul_pos_iff_of_pos_left hv).1 (this.trans_le h6)
  have h8 : vol (fun m => b m t) * (σ * k i t) ≤ 2 * vol B * (σ * k i t) := mul_le_mul_of_nonneg_right (le_of_lt h5) h7.le
  have h9 : vol B * (σ * push B i / 4 * t) ≤ vol B * (σ * k i t) := by linarith
  exact le_of_mul_le_mul_left h9 hB

/-- **The dilated time of a pause that lasts forever is finite**, along each axis whose push in the limit is not zero. -/
theorem Motion.own_time_finite (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i)))
    {i : Fin 3} (hp : push B i ≠ 0) {T : ℝ} (hT : 0 < T) : IntegrableOn (fun t => 1 / cosh (√Δ * k i t)) (Ioi T) := by
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * push B i := by
    rcases lt_or_gt_of_ne hp with h1 | h1
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h.linear hΔ hb hσp)
  have hcont : ContinuousOn (fun t => 1 / cosh (√Δ * k i t)) (Ioi 0) := fun t ht =>
    (continuousAt_const.div (continuous_cosh.continuousAt.comp
      ((h.k_deriv ht i).continuousAt.const_mul √Δ)) (cosh_pos _).ne').continuousWithinAt
  set C := max A T with hC
  have hTC : T ≤ C := le_max_right _ _
  have h1 : IntegrableOn (fun t => 1 / cosh (√Δ * k i t)) (Ioc T C) :=
    ((hcont.mono fun t ht => hT.trans_le ht.1).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t => 1 / cosh (√Δ * k i t)) (Ioi C) := by
    have hr : 0 < √Δ * (σ * push B i / 4) := by positivity
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi C hr).const_mul 2)
      ((hcont.mono fun t ht => (hT.trans_le hTC).trans ht).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h3 := mul_le_mul_of_nonneg_left (hA t ((le_max_left A T).trans (le_of_lt ht))) hsq.le
    have h4 : σ * k i t ≤ |k i t| := by
      calc σ * k i t ≤ |σ * k i t| := le_abs_self _
        _ = |k i t| := by rw [abs_mul, hσ, one_mul]
    have h5 : √Δ * (σ * k i t) ≤ |√Δ * k i t| := by
      rw [abs_mul, abs_of_pos hsq]; exact mul_le_mul_of_nonneg_left h4 hsq.le
    have h6 : exp (√Δ * (σ * push B i / 4) * t) / 2 ≤ cosh (√Δ * k i t) := by
      rw [← cosh_abs, cosh_eq]
      have h7 := exp_le_exp.2 (h3.trans h5)
      have h8 := exp_pos (-|√Δ * k i t|)
      rw [show √Δ * (σ * push B i / 4) * t = √Δ * (σ * push B i / 4 * t) by ring]
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (by have := cosh_pos (√Δ * k i t); positivity)]
    calc 1 / cosh (√Δ * k i t) ≤ 1 / (exp (√Δ * (σ * push B i / 4) * t) / 2) :=
          one_div_le_one_div_of_le (by positivity) h6
      _ = 2 * exp (-(√Δ * (σ * push B i / 4)) * t) := by rw [neg_mul, exp_neg]; field_simp
  rw [← Ioc_union_Ioi_eq_Ioi hTC]
  exact h1.union h2

/-- **The Wick angle ends at a quarter turn**: `+π/2` on the two shorter axes, `−π/2` on the longest. -/
theorem Motion.quarter_turn (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i))) :
    ∃ l, Tendsto (fun t => gd (√Δ * k l t)) atTop (𝓝 (-(π / 2))) ∧
      ∀ j, j ≠ l → B j < B l ∧ Tendsto (fun t => gd (√Δ * k j t)) atTop (𝓝 (π / 2)) := by
  obtain ⟨-, l, hl, -, hj⟩ := pause_forever hΔ h hb
  refine ⟨l, ?_, fun j hjl => ⟨(hj j hjl).1, ?_⟩⟩
  · simp only [gd_eq_arcsin]
    have := (continuous_arcsin.tendsto (-1)).comp hl
    rwa [arcsin_neg_one] at this
  · simp only [gd_eq_arcsin]
    have := (continuous_arcsin.tendsto 1).comp (hj j hjl).2
    rwa [arcsin_one] at this

end Forever

/-! ## 3. The end with three equal rates -/

/-- **At `a₁² = a₂² = Δ/2`, `a₃² = Δ` the pushes are `1/Δ, 1/Δ, −1/Δ`**, and `³R = 2/Δ`. -/
theorem even_end {Δ : ℝ} (hΔ : 0 < Δ) : ∃ b : Fin 3 → ℝ,
    (exp (2 * b 0) = Δ / 2 ∧ exp (2 * b 1) = Δ / 2 ∧ exp (2 * b 2) = Δ) ∧
      sliceR b = 2 / Δ ∧ push b 0 = 1 / Δ ∧ push b 1 = 1 / Δ ∧ push b 2 = -(1 / Δ) := by
  refine ⟨![log (Δ / 2) / 2, log (Δ / 2) / 2, log Δ / 2], ?_⟩
  set b : Fin 3 → ℝ := ![log (Δ / 2) / 2, log (Δ / 2) / 2, log Δ / 2] with hb
  have e0 : exp (2 * b 0) = Δ / 2 := by
    show exp (2 * (log (Δ / 2) / 2)) = _
    rw [mul_div_cancel₀ _ (two_ne_zero), exp_log (by positivity)]
  have e1 : exp (2 * b 1) = Δ / 2 := e0
  have e2 : exp (2 * b 2) = Δ := by
    show exp (2 * (log Δ / 2)) = _
    rw [mul_div_cancel₀ _ (two_ne_zero), exp_log hΔ]
  have eV : exp (-(2 * (b 0 + b 1 + b 2))) = 4 / Δ ^ 3 := by
    rw [exp_neg, show 2 * (b 0 + b 1 + b 2) = 2 * b 0 + 2 * b 1 + 2 * b 2 by ring, exp_add, exp_add, e0, e1, e2]
    field_simp; norm_num
  have p0 : push b 0 = 1 / Δ := by
    rw [push_eq, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, e0, e1, e2, eV]; field_simp; ring
  have p1 : push b 1 = 1 / Δ := by
    rw [push_eq, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, e0, e1, e2, eV]; field_simp; ring
  have p2 : push b 2 = -(1 / Δ) := by
    rw [push_eq, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, e0, e1, e2, eV]; field_simp; ring
  have hs := push_sum b 0
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, p0, p1, p2] at hs
  exact ⟨⟨e0, e1, e2⟩, by rw [show (2 : ℝ) / Δ = 2 * (1 / Δ) by ring]; linarith, p0, p1, p2⟩

/-- **There the dilated time is a quarter of a circle whose radius is one cell**: `κ = √Δ · 1/Δ = 1/√Δ` and `τ → (π/2) √Δ`. -/
theorem even_end_time {Δ : ℝ} (hΔ : 0 < Δ) : Tendsto (ownTime (√Δ * (1 / Δ))) atTop (𝓝 (π / 2 * √Δ)) := by
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  have h := ownTime_tendsto (κ := √Δ * (1 / Δ)) (by positivity)
  have e : π / (2 * (√Δ * (1 / Δ))) = π / 2 * √Δ := by
    have h2 : √Δ ^ 2 = Δ := sq_sqrt hΔ.le
    field_simp
    linarith
  rwa [e] at h

end RH.RapidityPause
