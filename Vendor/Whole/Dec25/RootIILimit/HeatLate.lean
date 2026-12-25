import Vendor.Whole.Dec25.RootIILimit.HeatMode
import Vendor.Whole.Dec25.RootIILimit.HeatBessel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Toward the singularity every mode has a temperature, and for fast modes it is `1/2π`

The mode of `SpeedFree.lean` in its lowest state at the time `0`, as `t → ∞` in the Gowdy time (the frequency `ω e^{−t}` falls to `0`).

* `lateT ω = (ω/4)(J₀(ω)² + J₁(ω)²)`. **`late_heat`**: the heat of the mode tends to `lateT ω`. **`late_temp`**: its temperature by detailed balance tends to the same number: heat per mode equals
  temperature, the law of equipartition. (The number of quanta tends to infinity.)
* **`lateT_tendsto`**: `lateT ω → 1/2π` as `ω → ∞`. So the temperature that detailed balance gives to a fast mode late in the Gowdy time is `1/2π`, whatever the mode. This is an exact constant: it comes
  from `z (J₀² + J₁²) → 2/π`.
* **`late_mode_temp`**: the two limits as one statement. `late_modes`: a finite set of modes.

`HeatHole.lean` compares it with the temperature of the hole: `1/2π` is the flip temperature for the surface gravity `1`, which is the surface gravity of a horizon in the Gowdy time.

**Triviality.** The first law of `HeatMode.lean` holds for any function `B`; this does not: the limit is a number of the equation `u'' = −ω² e^{−2t} u` and of the state at the time `0`. For
slow modes it is not `1/2π` (`lateT 1 = 0.1948`, `lateT 3 = 0.1369`, floating point; `1/2π = 0.1592`).

Used by name: `HeatMode.lean`, `HeatBessel.lean`, `mode_velocity` (`SpeedFree.lean`). New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set Filter Topology RH.GravityLaw.RootIILimit.Free

/-- The heat, and the temperature, of the mode of frequency `ω` late in the Gowdy time. -/
def lateT (ω : ℝ) : ℝ := ω / 4 * (J0 ω ^ 2 + J1 ω ^ 2)

theorem lateT_pos {ω : ℝ} (hω : 0 < ω) : 0 < lateT ω := by have := J_pos hω; unfold lateT; positivity

/-- **For fast modes it is `1/2π`.** -/
theorem lateT_tendsto : Tendsto lateT atTop (𝓝 (1 / (2 * Real.pi))) := by
  have h := bessel_energy.const_mul (1 / 4)
  rw [show 1 / 4 * (2 / Real.pi) = 1 / (2 * Real.pi) by have := Real.pi_pos.ne'; field_simp; norm_num] at h
  exact h.congr fun ω => by unfold lateT; ring

theorem freq_tendsto (ω : ℝ) : Tendsto (freq ω) atTop (𝓝 0) := by
  have := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ω
  rwa [mul_zero] at this

/-- `f'' = −W² f` with `|f'| ≤ C`: the velocity of `f` has a limit, given by the solution `J₀(W(t))`. -/
theorem late_velocity {ω C : ℝ} {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (-(freq ω t) ^ 2 * f t) t) (hC : ∀ t, 0 ≤ t → |g t| ≤ C) :
    Tendsto (fun t => freq ω t * f t) atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 (g 0 * J0 ω - f 0 * (ω * J1 ω))) := by
  have hz := freq_tendsto ω
  have hf1 : ∀ t, 0 ≤ t → |f t| ≤ |f 0| + C * t := fun t ht => by
    have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (hf s).hasDerivWithinAt) (fun s hs => hC s hs.1) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht] at h
    have := abs_sub_abs_le_abs_sub (f t) (f 0)
    linarith
  have t0 : Tendsto (fun t => freq ω t * f t) atTop (𝓝 0) := by
    have hl : Tendsto (fun t : ℝ => |ω| * (|f 0| * Real.exp (-t) + C * (t * Real.exp (-t)))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |f 0|
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
      simp only [pow_one] at h2
      simpa using (h1.add h2).const_mul |ω|
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs, freq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |ω| * Real.exp (-t) * |f t| ≤ |ω| * Real.exp (-t) * (|f 0| + C * t) := by gcongr; exact hf1 t ht
      _ = _ := by ring
  refine ⟨t0, ?_⟩
  -- the Wronskian with `J₀(W(t))`
  have dj : ∀ t, HasDerivAt (fun t => J0 (freq ω t)) (freq ω t * J1 (freq ω t)) t := fun t =>
    ((hasDerivAt_J0 (freq ω t)).comp t (hasDerivAt_freq ω t)).congr_deriv (by ring)
  have dj' : ∀ t, HasDerivAt (fun t => freq ω t * J1 (freq ω t)) (-(freq ω t) ^ 2 * J0 (freq ω t)) t := fun t => by
    refine ((hasDerivAt_freq ω t).mul ((hasDerivAt_J1 (freq ω t)).comp t (hasDerivAt_freq ω t))).congr_deriv ?_
    simp only [Function.comp]
    linear_combination (freq ω t) * J_rec (freq ω t)
  have h1 : ∀ s, HasDerivAt (fun s => g s * J0 (freq ω s) - f s * (freq ω s * J1 (freq ω s))) 0 s := fun s =>
    (((hg s).mul (dj s)).sub ((hf s).mul (dj' s))).congr_deriv (by ring)
  have h2 : ∀ t, g t * J0 (freq ω t) - f t * (freq ω t * J1 (freq ω t)) = g 0 * J0 ω - f 0 * (ω * J1 ω) := fun t => by
    have := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
    simpa [freq] using this
  have j0 : Tendsto (fun t => J0 (freq ω t)) atTop (𝓝 1) := by
    have := (hasDerivAt_J0 0).continuousAt.tendsto.comp hz
    rwa [J0_zero] at this
  have j1 : Tendsto (fun t => J1 (freq ω t)) atTop (𝓝 0) := by
    have := (hasDerivAt_J1 0).continuousAt.tendsto.comp hz
    rwa [J1_zero] at this
  have t1 := (((t0.mul j1).const_add (g 0 * J0 ω - f 0 * (ω * J1 ω))).div j0 one_ne_zero)
  rw [mul_zero, add_zero, div_one] at t1
  refine t1.congr' ?_
  filter_upwards [j0.eventually_ne one_ne_zero] with t ht
  rw [Pi.div_apply, div_eq_iff ht]
  linear_combination -(h2 t)

section late

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

/-- **The heat of a mode late in the Gowdy time.** -/
theorem late_heat : Tendsto (heat ω a b p q) atTop (𝓝 (lateT ω)) := by
  have hv : ∀ t, 0 ≤ t → |p t| ≤ √ω ∧ |q t| ≤ √ω := fun t ht => by
    have := mode_velocity hω H ht
    exact ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (q t)]), Real.abs_le_sqrt (by nlinarith [sq_nonneg (p t)])⟩
  obtain ⟨a1, a2⟩ := late_velocity H.da H.dp fun t ht => (hv t ht).1
  obtain ⟨b1, b2⟩ := late_velocity H.db H.dq fun t ht => (hv t ht).2
  have h : a 0 ^ 2 = 1 / (2 * ω) := by rw [H.a0, div_pow, Real.sq_sqrt (by positivity), one_pow]
  have t := ((((a2.pow 2).add (b2.pow 2)).add ((a1.pow 2).add (b1.pow 2))).div_const 2).sub ((freq_tendsto ω).div_const 2)
  have e : ((p 0 * J0 ω - a 0 * (ω * J1 ω)) ^ 2 + (q 0 * J0 ω - b 0 * (ω * J1 ω)) ^ 2 + (0 ^ 2 + 0 ^ 2)) / 2 - 0 / 2 = lateT ω := by
    rw [H.p0, H.q0, H.b0, lateT]
    have : (a 0 * (ω * J1 ω)) ^ 2 + (ω * a 0 * J0 ω) ^ 2 = ω / 2 * (J0 ω ^ 2 + J1 ω ^ 2) := by
      have : a 0 ^ 2 * ω ^ 2 = ω / 2 := by rw [h]; field_simp
      linear_combination (J0 ω ^ 2 + J1 ω ^ 2) * this
    linear_combination this / 2
  rw [e] at t
  refine t.congr fun s => ?_
  rw [heat, en]; ring

/-- The number of quanta tends to infinity. -/
theorem late_occ : Tendsto (occ ω a b p q) atTop atTop := by
  have h0 : Tendsto (fun t => (freq ω t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨freq_tendsto ω, Eventually.of_forall fun t => freq_pos hω t⟩)
  refine ((late_heat hω H).pos_mul_atTop (lateT_pos hω) h0).congr fun t => ?_
  have := (freq_pos hω t).ne'
  rw [heat_eq_occ hω H]; field_simp

/-- **The temperature of a mode late in the Gowdy time is its heat.** -/
theorem late_temp : Tendsto (fun t => temp (freq ω t) (occ ω a b p q t)) atTop (𝓝 (lateT ω)) := by
  have hB := late_occ hω H
  have h1 := (late_heat hω H).div ((Real.tendsto_mul_log_one_add_div_atTop 1).comp hB) one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hB.eventually_gt_atTop 0] with t ht
  have hl := (log_ratio_pos ht).ne'
  have e : 1 + 1 / occ ω a b p q t = (1 + occ ω a b p q t) / occ ω a b p q t := by field_simp; ring
  simp only [Pi.div_apply, Function.comp]
  rw [heat_eq_occ hω H, e, temp]
  field_simp

end late

/-- **The temperature of the fast modes late in the Gowdy time is `1/2π`**: for every `η > 0` there is a frequency above which every mode, in its lowest state at the time `0`, has from some time on a
temperature within `η` of `1/2π`, and a heat within `η` of `1/2π`. -/
theorem late_mode_temp {η : ℝ} (hη : 0 < η) : ∃ Ω : ℝ, 0 < Ω ∧ ∀ ω, Ω ≤ ω → ∀ a b p q : ℝ → ℝ, Mode ω a b p q →
    ∀ᶠ t in atTop, |temp (freq ω t) (occ ω a b p q t) - 1 / (2 * Real.pi)| < η ∧ |heat ω a b p q t - 1 / (2 * Real.pi)| < η := by
  obtain ⟨Ω, hΩ⟩ := eventually_atTop.1 (lateT_tendsto.eventually (Metric.ball_mem_nhds _ hη))
  refine ⟨max Ω 1, by positivity, fun ω h a b p q H => ?_⟩
  have hω : 0 < ω := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h)
  have hm : lateT ω ∈ Metric.ball (1 / (2 * Real.pi)) η := hΩ ω ((le_max_left _ _).trans h)
  exact ((late_temp hω H).eventually (Metric.isOpen_ball.mem_nhds hm)).and ((late_heat hω H).eventually (Metric.isOpen_ball.mem_nhds hm))

/-- A finite set of modes: the heat tends to the sum of the late temperatures, one for each mode. -/
theorem late_modes {ι : Type*} (s : Finset ι) {ω : ι → ℝ} {a b p q : ι → ℝ → ℝ} (hω : ∀ k ∈ s, 0 < ω k) (H : ∀ k ∈ s, Mode (ω k) (a k) (b k) (p k) (q k)) :
    Tendsto (fun t => ∑ k ∈ s, heat (ω k) (a k) (b k) (p k) (q k) t) atTop (𝓝 (∑ k ∈ s, lateT (ω k))) :=
  tendsto_finsetSum _ fun k hk => late_heat (hω k hk) (H k hk)

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.lateT_tendsto
#print axioms RH.GravityLaw.RootIILimit.Heat.late_heat
#print axioms RH.GravityLaw.RootIILimit.Heat.late_temp
#print axioms RH.GravityLaw.RootIILimit.Heat.late_mode_temp
#print axioms RH.GravityLaw.RootIILimit.Heat.late_modes
