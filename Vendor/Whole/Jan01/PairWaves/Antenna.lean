import Vendor.Whole.Jan01.PairWaves.Quadrupole
import Vendor.Whole.Jan01.PairWaves.Sky
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# What a source gives to its wave is what crosses the sky

For `EnergyLoss.lean`. `f` is a smooth source that is zero outside a bounded region and repeats after the time `P`, and `Ret f` the field it sends out along the light cone (`Retarded.lean`).

* `pulse f n t`: the change of `f` as a far listener in the direction `n` gets it, each place with its own delay.
* **`radiates`**: over one period the work of the source on its own field, `∫∫ f ∂_t(Ret f)`, is `(4π)⁻¹` times the square of `pulse f n t`, added up over the period and over all directions. Nothing is approximated.

**How.** The wave equation gives a current that is kept away from the source (`kept_current`). It is weighed with a function that is 1 near the source and 0 far out (`reach`), so the work is an integral over a shell of the size `R` (`shell`); and as `R` grows the field there is what arrives (`far_field`), and the shell parts into distance and direction (`polar`).

**Triviality check.** The identity is known for waves of one tone. The work is the limit, uniform over the shell.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set WithLp RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. A source that repeats -/

/-- It repeats after the time `P`. -/
def Turns {V : Type*} (P : ℝ) (f : Coord 4 → V) : Prop := ∀ q, f (q + P • Pi.single 0 1) = f q

theorem ev_shift (P t : ℝ) (y : Coord 3) : ev (t + P) y = ev t y + P • Pi.single 0 1 := by rw [ev, ev, add_smul]; abel

section turns
variable {P : ℝ} {f : Coord 4 → ℝ}

theorem Turns.d (h : Turns P f) (a : Fin 4) : Turns P (coordPartial a f) := fun q => by
  have e : (fun q => f (q + P • Pi.single 0 1)) = f := funext h
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := q) (P • (Pi.single 0 1 : Coord 4))
  rw [e] at this
  show fderiv ℝ f _ _ = fderiv ℝ f q _
  rw [this]

theorem Turns.ret (h : Turns P f) : Turns P (Ret f) := fun q => by
  refine integral_congr_ae (.of_forall fun z => ?_)
  show (radius z)⁻¹ * f (q + P • Pi.single 0 1 - tip 0 z) = (radius z)⁻¹ * f (q - tip 0 z)
  rw [show q + P • (Pi.single 0 1 : Coord 4) - tip 0 z = q - tip 0 z + P • Pi.single 0 1 by abel, h]

theorem Turns.line (h : Turns P f) (y : Coord 3) : Function.Periodic (fun t => f (ev t y)) P := fun t => by
  show f (ev (t + P) y) = f (ev t y); rw [ev_shift, h]

/-- A source that repeats is bounded for all time. -/
theorem Turns.bound (h : Turns P f) (hf : Src f) (hP : 0 < P) : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ (∀ t y, f (ev t y) ≠ 0 → ‖y‖ ≤ A) ∧ ∀ t y, |f (ev t y)| ≤ C := by
  obtain ⟨a, ha⟩ := hf.supp
  have far : ∀ t y, f (ev t y) ≠ 0 → ‖y‖ ≤ a := fun t y hq => by have := ha _ hq; rwa [space_ev] at this
  have hK : IsCompact (Icc 0 P ×ˢ Metric.closedBall (0 : Coord 3) a) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.smooth.continuous.comp ev_continuous).continuousOn
  refine ⟨max a 0, max C 0, le_max_right _ _, le_max_right _ _, fun t y hq => (far t y hq).trans (le_max_left _ _), fun t y => ?_⟩
  by_cases h0 : f (ev t y) = 0
  · rw [h0, abs_zero]; exact le_max_right _ _
  obtain ⟨s, hs, e⟩ := (h.line y).exists_mem_Ico₀ hP t
  have e : f (ev t y) = f (ev s y) := e
  rw [e]
  exact (hC (s, y) ⟨⟨hs.1, hs.2.le⟩, mem_closedBall_zero_iff.2 (far t y h0)⟩).trans (le_max_left _ _)

/-- **Far away the field times the distance has one bound**, for all directions and all times. -/
theorem Turns.far_bound (h : Turns P f) (hf : Src f) (hP : 0 < P) : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ R, A ≤ R → 0 < R → ∀ n, Unit3 n → ∀ t, |R * Ret f (ev (t + R) (R • n))| ≤ C := by
  obtain ⟨A, C, A0, C0, far, hC⟩ := h.bound hf hP
  refine ⟨6 * A, (2 * A) ^ 3 * (2 * C), by positivity, by positivity, fun R h6 hR n hn t => ?_⟩
  have v : ∫ y, (Metric.closedBall (0 : Coord 3) A).indicator (fun _ => 2 * C) y = (2 * A) ^ 3 * (2 * C) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real, Real.volume_pi_closedBall _ A0, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [ret_far, ← integral_const_mul, ← v, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (int_ball A (2 * C)) (.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ A
  · have near := abs_le.1 (radius_near hn hR.le y)
    have rl : R / 2 ≤ radius (R • n - y) := by linarith [near.1]
    have w : R * (radius (R • n - y))⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
    have w0 : 0 ≤ R * (radius (R • n - y))⁻¹ := mul_nonneg hR.le (inv_nonneg.2 (radius_nonneg _))
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy), ← mul_assoc, norm_mul, Real.norm_of_nonneg w0]
    exact mul_le_mul w (hC _ _) (norm_nonneg _) two_pos.le
  · have : f (ev (t + (R - radius (R • n - y))) y) = 0 := by by_contra h; exact hy (far _ _ h)
    rw [this, mul_zero, mul_zero, norm_zero, indicator_of_notMem fun h => hy (mem_closedBall_zero_iff.1 h)]
end turns

/-! ## 2. What arrives -/

/-- **What a far listener in the direction `n` gets of the change of the source.** -/
def pulse (f : Coord 4 → ℝ) (n : Coord 3) (t : ℝ) : ℝ := ∫ y, coordPartial 0 f (ev (t + part n y) y)

section arrive
variable {f : Coord 4 → ℝ}

theorem lag_smooth (n : Coord 3) (t : ℝ) : ContDiff ℝ ∞ fun y : Coord 3 => ev (t + part n y) y := by
  have : ContDiff ℝ ∞ fun y : Coord 3 => t + part n y := by unfold part; fun_prop
  exact (this.smul contDiff_const).add inc.contDiff

theorem lag_compact (hf : Src f) (n : Coord 3) (t : ℝ) : HasCompactSupport fun y => f (ev (t + part n y) y) := by
  obtain ⟨a, ha⟩ := hf.supp
  exact HasCompactSupport.intro (isCompact_closedBall (0 : Coord 3) a) fun y hy => by
    by_contra h; have := ha _ h; rw [space_ev] at this; exact hy (mem_closedBall_zero_iff.2 this)

theorem lag_int (hf : Src f) (n : Coord 3) (t : ℝ) : Integrable fun y => f (ev (t + part n y) y) :=
  (hf.smooth.continuous.comp (lag_smooth n t).continuous).integrable_of_hasCompactSupport (lag_compact hf n t)

/-- **A change along space arrives as the change in time**, by the delay. -/
theorem lag_space (hf : Src f) (n : Coord 3) (t : ℝ) (i : Fin 3) : ∫ y, coordPartial i.succ f (ev (t + part n y) y) = -(n i * pulse f n t) := by
  have h := (integral_d (g := fun y => f (ev (t + part n y) y)) (by exact_mod_cast contDiff_infty.1 (hf.smooth.comp (lag_smooth n t)) 1) (lag_compact hf n t) i).2
  have e : ∀ y, coordPartial i (fun y => f (ev (t + part n y) y)) y = coordPartial i.succ f (ev (t + part n y) y) + n i * coordPartial 0 f (ev (t + part n y) y) := fun y => by
    have p : HasFDerivAt (fun y : Coord 3 => t + part n y) (n 0 • ContinuousLinearMap.proj 0 + n 1 • ContinuousLinearMap.proj 1 + n 2 • ContinuousLinearMap.proj 2 : Coord 3 →L[ℝ] ℝ) y := by
      have g : ∀ k : Fin 3, HasFDerivAt (fun y : Coord 3 => n k * y k) (n k • (ContinuousLinearMap.proj k : Coord 3 →L[ℝ] ℝ)) y := fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.const_mul (n k)
      exact (((g 0).add (g 1)).add (g 2)).const_add t
    have k : HasFDerivAt (fun y => ev (t + part n y) y) ((n 0 • ContinuousLinearMap.proj 0 + n 1 • ContinuousLinearMap.proj 1 + n 2 • ContinuousLinearMap.proj 2 : Coord 3 →L[ℝ] ℝ).smulRight (Pi.single 0 1 : Coord 4) + inc) y := (p.smul_const (Pi.single 0 1 : Coord 4)).add inc.hasFDerivAt
    have h1 := HasFDerivAt.comp (g := f) (f := fun y => ev (t + part n y) y) y (hf.diff _).hasFDerivAt k
    have h2 : fderiv ℝ (fun y => f (ev (t + part n y) y)) y = _ := h1.fderiv
    show fderiv ℝ (fun y => f (ev (t + part n y) y)) y (Pi.single i 1) = fderiv ℝ f _ (Pi.single i.succ 1) + n i * fderiv ℝ f _ (Pi.single 0 1)
    rw [h2, ← smul_eq_mul, ← map_smul, ← map_add]
    have l : (n 0 • ContinuousLinearMap.proj 0 + n 1 • ContinuousLinearMap.proj 1 + n 2 • ContinuousLinearMap.proj 2 : Coord 3 →L[ℝ] ℝ) (Pi.single i 1) = n i := by fin_cases i <;> simp
    show fderiv ℝ f _ ((n 0 • ContinuousLinearMap.proj 0 + n 1 • ContinuousLinearMap.proj 1 + n 2 • ContinuousLinearMap.proj 2 : Coord 3 →L[ℝ] ℝ) (Pi.single i 1) • (Pi.single 0 1 : Coord 4) + inc (Pi.single i 1)) = _
    rw [l, inc_single]; exact congrArg _ (add_comm _ _)
  simp only [e] at h
  rw [integral_add (lag_int (hf.d _) n t) ((lag_int (hf.d 0) n t).const_mul _), integral_const_mul] at h
  rw [pulse]; linarith

theorem pulse_continuous (hf : Src f) : Continuous fun x : Coord 3 × ℝ => pulse f x.1 x.2 := by
  obtain ⟨a, ha⟩ := (hf.d 0).supp
  have e : ∀ x : Coord 3 × ℝ, pulse f x.1 x.2 = ∫ y in Metric.closedBall (0 : Coord 3) a, coordPartial 0 f (ev (x.2 + part x.1 y) y) := fun x => by
    rw [pulse]; refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    by_contra h; have := ha _ h; rw [space_ev] at this; exact hy (mem_closedBall_zero_iff.2 this)
  simp only [e]
  refine continuous_parametric_integral_of_continuous (f := fun (x : Coord 3 × ℝ) y => coordPartial 0 f (ev (x.2 + part x.1 y) y)) ?_ (isCompact_closedBall _ _)
  have c : Continuous fun z : (Coord 3 × ℝ) × Coord 3 => (z.1.2 + part z.1.1 z.2, z.2) := by unfold part; fun_prop
  exact (hf.d 0).smooth.continuous.comp (ev_continuous.comp c)
end arrive

/-! ## 3. The current -/

/-- The energy of the field at an event. -/
def store (u : Coord 4 → ℝ) (q : Coord 4) : ℝ := (coordPartial 0 u q ^ 2 + ∑ i : Fin 3, coordPartial i.succ u q ^ 2) / 2

/-- Its flow along the axis `i`. -/
def stream3 (u : Coord 4 → ℝ) (i : Fin 3) (q : Coord 4) : ℝ := -(coordPartial 0 u q * coordPartial i.succ u q)

theorem d_smooth {u : Coord 4 → ℝ} (hu : ContDiff ℝ ∞ u) (a : Fin 4) : ContDiff ℝ ∞ (coordPartial a u) := (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem store_smooth {u : Coord 4 → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (store u) :=
  (((d_smooth hu 0).pow 2).add (ContDiff.sum fun i _ => (d_smooth hu i.succ).pow 2)).div_const _

theorem stream3_smooth {u : Coord 4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 3) : ContDiff ℝ ∞ (stream3 u i) := ((d_smooth hu 0).mul (d_smooth hu i.succ)).neg

/-- **What the field gains in one place and loses to others is the work done on it.** -/
theorem kept_current {u : Coord 4 → ℝ} (hu : ContDiff ℝ ∞ u) (q : Coord 4) : coordPartial 0 (store u) q + ∑ i : Fin 3, coordPartial i.succ (stream3 u i) q = -(coordPartial 0 u q * box u q) := by
  have D : ∀ a, DifferentiableAt ℝ (coordPartial a u) q := fun a => ((d_smooth hu a).differentiable (by simp)).differentiableAt
  have c : ∀ a b, coordPartial a (coordPartial b u) q = coordPartial b (coordPartial a u) q := fun a b => coordPartial_comm (by exact_mod_cast (contDiff_infty.1 hu 2).contDiffAt) a b
  have dsq : ∀ a b, coordPartial a (fun q => coordPartial b u q * coordPartial b u q) q = 2 * coordPartial b u q * coordPartial a (coordPartial b u) q := fun a b => by rw [coordPartial_mul (D b) (D b)]; ring
  have e1 : coordPartial 0 (store u) q = coordPartial 0 u q * coordPartial 0 (coordPartial 0 u) q + ∑ i : Fin 3, coordPartial i.succ u q * coordPartial 0 (coordPartial i.succ u) q := by
    have s : store u = fun q => (1 / 2 : ℝ) * (coordPartial 0 u q * coordPartial 0 u q + ∑ i : Fin 3, coordPartial i.succ u q * coordPartial i.succ u q) := funext fun q => by rw [store]; simp only [sq]; ring
    have d2 : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => coordPartial i.succ u q * coordPartial i.succ u q) q := fun i => (D _).fun_mul (D _)
    rw [s, coordPartial_mul (differentiableAt_const _) (((D 0).fun_mul (D 0)).fun_add (DifferentiableAt.fun_sum fun i _ => d2 i)), coordPartial_add ((D 0).fun_mul (D 0)) (DifferentiableAt.fun_sum fun i _ => d2 i), coordPartial_sum Finset.univ fun i _ => d2 i]
    simp only [dsq]
    have z : coordPartial 0 (fun _ : Coord 4 => (1 / 2 : ℝ)) q = 0 := by simp [coordPartial]
    rw [z, zero_mul, zero_add, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ i : Fin 3, coordPartial i.succ (stream3 u i) q = -(coordPartial i.succ u q * coordPartial 0 (coordPartial i.succ u) q) - coordPartial 0 u q * coordPartial i.succ (coordPartial i.succ u) q := fun i => by
    have s : stream3 u i = fun q => (-1 : ℝ) * (coordPartial 0 u q * coordPartial i.succ u q) := funext fun q => by rw [stream3]; ring
    have z : coordPartial i.succ (fun _ : Coord 4 => (-1 : ℝ)) q = 0 := by simp [coordPartial]
    rw [s, coordPartial_mul (differentiableAt_const _) ((D 0).fun_mul (D _)), coordPartial_mul (D 0) (D _), z, c i.succ 0]; ring
  rw [e1, box_eq]; simp only [e2, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

/-! ## 4. The reach -/

/-- 1 up to 1 and 0 from 2 on. -/
def fade (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

theorem fade_smooth : ContDiff ℝ ∞ fade := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem fade_one {s : ℝ} (h : s ≤ 1) : fade s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem fade_zero {s : ℝ} (h : 2 ≤ s) : fade s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem fade_slope {s : ℝ} (h : deriv fade s ≠ 0) : 1 ≤ s ∧ s ≤ 2 := by
  constructor
  · by_contra c; push Not at c
    exact h ((eventuallyEq_of_mem (Iio_mem_nhds c) fun x hx => fade_one (le_of_lt hx)).deriv_eq.trans (deriv_const _ _))
  · by_contra c; push Not at c
    exact h ((eventuallyEq_of_mem (Ioi_mem_nhds c) fun x hx => fade_zero (le_of_lt hx)).deriv_eq.trans (deriv_const _ _))

theorem fade_slope_cont : Continuous (deriv fade) := fade_smooth.continuous_deriv (by simp)

theorem fade_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv fade s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn fade_slope_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases h : deriv fade s = 0
  · rw [h, abs_zero]; exact le_max_right _ _
  · exact (hC s ⟨(fade_slope h).1, (fade_slope h).2⟩).trans (le_max_left _ _)

/-- **All of the reach is used up**: the shell counts once. -/
theorem fade_total : ∫ ρ in Ioi (0 : ℝ), ρ ^ 2 * (-(2 * deriv fade (ρ ^ 2)) * ρ⁻¹) = 1 := by
  have hd : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => -fade (ρ ^ 2)) (-(2 * ρ * deriv fade (ρ ^ 2))) ρ := fun ρ => by
    have h := ((fade_smooth.differentiable (by simp)) (ρ ^ 2)).hasDerivAt.comp ρ (hasDerivAt_pow 2 ρ)
    refine h.neg.congr_deriv ?_; push_cast; ring
  have cs : HasCompactSupport fun ρ : ℝ => -(2 * ρ * deriv fade (ρ ^ 2)) := HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun ρ hρ => by
    by_contra h
    have h2 := (fade_slope (right_ne_zero_of_mul (neg_ne_zero.1 h))).2
    exact hρ ⟨by nlinarith, by nlinarith⟩
  have i : Integrable fun ρ : ℝ => -(2 * ρ * deriv fade (ρ ^ 2)) := (((continuous_const.mul continuous_id).mul (fade_slope_cont.comp (continuous_pow 2))).neg).integrable_of_hasCompactSupport cs
  have l : Tendsto (fun ρ : ℝ => -fade (ρ ^ 2)) atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 2] with ρ hρ
    rw [fade_zero (by nlinarith), neg_zero])
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun ρ _ => hd ρ) i.integrableOn l
  have f0 : fade 0 = 1 := fade_one zero_le_one
  rw [show (0 : ℝ) - -fade (0 ^ 2) = 1 by simp [f0]] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have : ρ ≠ 0 := (mem_Ioi.1 hρ).ne'
  field_simp

/-- The square of the distance. -/
def dist2 (y : Coord 3) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

theorem dist2_radius (y : Coord 3) : radius y ^ 2 = dist2 y := Real.sq_sqrt (by positivity)

/-- 1 near the source, 0 beyond `√2 R`. -/
def reach (R : ℝ) (q : Coord 4) : ℝ := fade (dist2 (space q) * (R ^ 2)⁻¹)

theorem dist2_smooth : ContDiff ℝ ∞ fun q : Coord 4 => dist2 (space q) := by unfold dist2; simp only [space_apply]; fun_prop

theorem reach_smooth (R : ℝ) : ContDiff ℝ ∞ (reach R) := fade_smooth.comp (dist2_smooth.mul contDiff_const)

theorem reach_d (R : ℝ) (q : Coord 4) : coordPartial 0 (reach R) q = 0 ∧ ∀ i : Fin 3, coordPartial i.succ (reach R) q = deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (2 * q i.succ * (R ^ 2)⁻¹) := by
  have dx : ∀ k : Fin 3, DifferentiableAt ℝ (fun q : Coord 4 => q k.succ * q k.succ) q := fun k => by fun_prop
  have c : ∀ (k : Fin 3) (a : Fin 4), coordPartial a (fun q : Coord 4 => q k.succ * q k.succ) q = (if a = k.succ then 2 * q k.succ else 0) := fun k a => by
    rw [coordPartial_mul (by fun_prop) (by fun_prop), coordPartial_coord]; split_ifs <;> ring
  have d2 : ∀ a : Fin 4, coordPartial a (fun q : Coord 4 => dist2 (space q)) q = ∑ k : Fin 3, if a = k.succ then 2 * q k.succ else 0 := fun a => by
    have e : (fun q : Coord 4 => dist2 (space q)) = fun q => ∑ k : Fin 3, q k.succ * q k.succ := funext fun q => by rw [dist2, Fin.sum_univ_three]; simp only [space_apply]; ring
    rw [e, coordPartial_sum Finset.univ fun k _ => dx k]; exact Finset.sum_congr rfl fun k _ => c k a
  have ch : ∀ a : Fin 4, coordPartial a (reach R) q = deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (coordPartial a (fun q : Coord 4 => dist2 (space q)) q * (R ^ 2)⁻¹) := fun a => by
    have h1 := ((dist2_smooth.differentiable (by simp)) q).hasFDerivAt.mul_const (R ^ 2)⁻¹
    have h2 := ((fade_smooth.differentiable (by simp)) (dist2 (space q) * (R ^ 2)⁻¹)).hasDerivAt.comp_hasFDerivAt q h1
    have h3 : fderiv ℝ (reach R) q = _ := h2.fderiv
    rw [coordPartial, h3, coordPartial]
    simp only [smul_apply, smul_eq_mul]; ring
  constructor
  · rw [ch, d2]; simp [(Fin.succ_ne_zero _).symm]
  · intro i; rw [ch, d2]; simp [Fin.succ_inj]

/-- A field within the reach is a source. -/
theorem reach_src {R : ℝ} (hR : 0 < R) {g : Coord 4 → ℝ} (hg : ContDiff ℝ ∞ g) : Src fun q => reach R q * g q := by
  refine ⟨(reach_smooth R).mul hg, 2 * R, fun q hq => ?_⟩
  have h : ¬ 2 ≤ dist2 (space q) * (R ^ 2)⁻¹ := fun h => (left_ne_zero_of_mul hq) (fade_zero h)
  push Not at h
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), ← dist2_radius] at h
  refine (norm_le_radius _).trans ?_
  nlinarith [radius_nonneg (space q)]

/-! ## 5. The shell -/

theorem slice_cont {g : Coord 4 → ℝ} (hg : Src g) : Continuous (slice g) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_slice hg t).continuousAt

theorem space_shift (P : ℝ) (q : Coord 4) : space (q + P • Pi.single 0 1) = space q := by
  funext i; simp [space_apply, (Fin.succ_ne_zero i)]

/-- The two changes that meet on a ray: in time, and along the ray. -/
def ray (u : Coord 4 → ℝ) (q : Coord 4) : ℝ := coordPartial 0 u q * ∑ i : Fin 3, q i.succ * coordPartial i.succ u q

section shell
variable {f : Coord 4 → ℝ} {P : ℝ}

/-- **The work over a period is what goes through a shell**, of any size, once it is round the source. -/
theorem shell (hf : Src f) (hp : Turns P f) : ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → 0 < R →
    4 * Real.pi * ∫ t in (0 : ℝ)..P, slice (fun q => f q * coordPartial 0 (Ret f) q) t = ∫ t in (0 : ℝ)..P, slice (fun q => deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (2 * (R ^ 2)⁻¹) * ray (Ret f) q) t := by
  obtain ⟨a, ha⟩ := hf.supp
  refine ⟨3 * a, fun R hR R0 => ?_⟩
  have su := ret_smooth hf
  have near : ∀ q, f q ≠ 0 → reach R q = 1 := fun q hq => fade_one (by
    have h1 := (radius_le (space q)).trans (mul_le_mul_of_nonneg_left (ha q hq) three_pos.le)
    rw [← div_eq_mul_inv, div_le_one (by positivity), ← dist2_radius]
    exact pow_le_pow_left₀ (radius_nonneg _) (h1.trans hR) 2)
  have sR : Src (reach R) := by have := reach_src R0 (contDiff_const (c := (1 : ℝ))); simpa using this
  have sX : Src fun q => reach R q * store (Ret f) q := reach_src R0 (store_smooth su)
  have sY : ∀ i : Fin 3, Src fun q => reach R q * stream3 (Ret f) i q := fun i => reach_src R0 (stream3_smooth su i)
  have sZ : ∀ i : Fin 3, Src fun q => -stream3 (Ret f) i q * coordPartial i.succ (reach R) q := fun i => (sR.d _).mul (stream3_smooth su i).neg
  have dR : ∀ q, DifferentiableAt ℝ (reach R) q := fun q => (reach_smooth R).differentiable (by simp) q
  have local1 : ∀ q, 4 * Real.pi * (f q * coordPartial 0 (Ret f) q) = coordPartial 0 (fun q => reach R q * store (Ret f) q) q + (∑ i : Fin 3, coordPartial i.succ (fun q => reach R q * stream3 (Ret f) i q) q) + ∑ i : Fin 3, -stream3 (Ret f) i q * coordPartial i.succ (reach R) q := fun q => by
    have k := kept_current su q
    rw [ret_wave hf] at k
    have e0 : coordPartial 0 (fun q => reach R q * store (Ret f) q) q = reach R q * coordPartial 0 (store (Ret f)) q := by
      rw [coordPartial_mul (dR q) ((store_smooth su).differentiable (by simp) q), (reach_d R q).1, zero_mul, zero_add]
    have ei : ∀ i : Fin 3, coordPartial i.succ (fun q => reach R q * stream3 (Ret f) i q) q = coordPartial i.succ (reach R) q * stream3 (Ret f) i q + reach R q * coordPartial i.succ (stream3 (Ret f) i) q := fun i =>
      coordPartial_mul (dR q) ((stream3_smooth su i).differentiable (by simp) q) _
    rw [e0]; simp only [ei, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have c : ∑ i : Fin 3, coordPartial i.succ (reach R) q * stream3 (Ret f) i q = ∑ i : Fin 3, stream3 (Ret f) i q * coordPartial i.succ (reach R) q := Finset.sum_congr rfl fun i _ => mul_comm _ _
    have w : f q = reach R q * f q := by
      by_cases h : f q = 0
      · rw [h, mul_zero]
      · rw [near q h, one_mul]
    have w2 : 4 * Real.pi * (f q * coordPartial 0 (Ret f) q) = reach R q * (4 * Real.pi * (f q * coordPartial 0 (Ret f) q)) := by nth_rewrite 1 [w]; ring
    rw [c, w2]; linear_combination -(reach R q) * k
  have z : ∀ q, ∑ i : Fin 3, -stream3 (Ret f) i q * coordPartial i.succ (reach R) q = deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (2 * (R ^ 2)⁻¹) * ray (Ret f) q := fun q => by
    simp only [(reach_d R q).2, stream3, ray, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have sl : ∀ t, 4 * Real.pi * slice (fun q => f q * coordPartial 0 (Ret f) q) t = slice (coordPartial 0 fun q => reach R q * store (Ret f) q) t + slice (fun q => deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (2 * (R ^ 2)⁻¹) * ray (Ret f) q) t := fun t => by
    have s1 : Src fun q => ∑ i : Fin 3, coordPartial i.succ (fun q => reach R q * stream3 (Ret f) i q) q := Src.sum Finset.univ fun i _ => (sY i).d _
    have s2 : Src fun q => ∑ i : Fin 3, -stream3 (Ret f) i q * coordPartial i.succ (reach R) q := Src.sum Finset.univ fun i _ => sZ i
    rw [slice, ← integral_const_mul]
    show slice (fun q => 4 * Real.pi * (f q * coordPartial 0 (Ret f) q)) t = _
    rw [show (fun q => 4 * Real.pi * (f q * coordPartial 0 (Ret f) q)) = _ from funext local1, slice_add ((sX.d 0).add s1) s2, slice_add (sX.d 0) s1, slice_sum _ fun i _ => (sY i).d _]
    simp only [slice_div (sY _), Finset.sum_const_zero, add_zero, z]
  have tX : Turns P fun q => reach R q * store (Ret f) q := fun q => by
    have r1 : reach R (q + P • Pi.single 0 1) = reach R q := by rw [reach, reach, space_shift]
    have r2 : store (Ret f) (q + P • Pi.single 0 1) = store (Ret f) q := by simp only [store, hp.ret.d _ q]
    simp only [r1, r2]
  have c0 : ∫ t in (0 : ℝ)..P, slice (coordPartial 0 fun q => reach R q * store (Ret f) q) t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_slice sX t) ((slice_cont (sX.d 0)).intervalIntegrable _ _)]
    have : slice (fun q => reach R q * store (Ret f) q) P = slice (fun q => reach R q * store (Ret f) q) 0 := integral_congr_ae (.of_forall fun y => by
      have := tX.line y 0; rwa [zero_add] at this)
    rw [this, sub_self]
  have sW : Src fun q => deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (2 * (R ^ 2)⁻¹) * ray (Ret f) q := by
    have : Src fun q => ∑ i : Fin 3, -stream3 (Ret f) i q * coordPartial i.succ (reach R) q := Src.sum Finset.univ fun i _ => sZ i
    simpa only [z] using this
  rw [← intervalIntegral.integral_const_mul]
  simp only [sl]
  rw [intervalIntegral.integral_add ((slice_cont (sX.d 0)).intervalIntegrable _ _) ((slice_cont sW).intervalIntegrable _ _), c0, zero_add]

/-- Time and space change places. -/
theorem swap {K : ℝ → Coord 3 → ℝ} (hK : Continuous (Function.uncurry K)) {B : ℝ} (hB : ∀ t y, K t y ≠ 0 → ‖y‖ ≤ B) (hP : 0 ≤ P) : ∫ t in (0 : ℝ)..P, ∫ y, K t y = ∫ y, ∫ t in (0 : ℝ)..P, K t y := by
  refine intervalIntegral_integral_swap ?_
  rw [uIoc_of_le hP, ← Measure.restrict_univ (μ := (volume : Measure (Coord 3))), Measure.prod_restrict]
  have h1 : IntegrableOn (Function.uncurry K) (Icc 0 P ×ˢ Metric.closedBall (0 : Coord 3) B) (volume.prod volume) := hK.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
  have h2 : IntegrableOn (Function.uncurry K) (Icc 0 P ×ˢ (univ : Set (Coord 3))) (volume.prod volume) := h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) fun x hx => by
    by_contra h; exact hx.2 ⟨hx.1.1, mem_closedBall_zero_iff.2 (hB _ _ h)⟩
  exact h2.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)

/-- What goes out at the place `R z`, over a period, seen with the delay. -/
def goes (f : Coord 4 → ℝ) (P R : ℝ) (z : Coord 3) : ℝ :=
  ∫ t in (0 : ℝ)..P, R * coordPartial 0 (Ret f) (ev (t + R * radius z) (R • z)) * ∑ i : Fin 3, z i * (R * coordPartial i.succ (Ret f) (ev (t + R * radius z) (R • z)))

theorem dist2_smul (R : ℝ) (z : Coord 3) : dist2 (R • z) = R ^ 2 * dist2 z := by simp only [dist2, Pi.smul_apply, smul_eq_mul]; ring

theorem dist2_cont : Continuous dist2 := by unfold dist2; fun_prop
theorem radius_cont : Continuous radius := by unfold radius; fun_prop

theorem shell_scaled (hf : Src f) (hP : 0 ≤ P) (hp : Turns P f) {R : ℝ} (hR : 0 < R) :
    ∫ t in (0 : ℝ)..P, slice (fun q => deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (2 * (R ^ 2)⁻¹) * ray (Ret f) q) t = ∫ z, 2 * deriv fade (dist2 z) * goes f P R z := by
  have su := ret_smooth hf
  set K : ℝ → Coord 3 → ℝ := fun t z => 2 * deriv fade (dist2 z) * (R * coordPartial 0 (Ret f) (ev t (R • z)) * ∑ i : Fin 3, z i * (R * coordPartial i.succ (Ret f) (ev t (R • z)))) with hKd
  have e1 : ∀ t, slice (fun q => deriv fade (dist2 (space q) * (R ^ 2)⁻¹) * (2 * (R ^ 2)⁻¹) * ray (Ret f) q) t = ∫ z, K t z := fun t => by
    have h := Measure.integral_comp_smul (volume : Measure (Coord 3)) (fun y => deriv fade (dist2 (space (ev t y)) * (R ^ 2)⁻¹) * (2 * (R ^ 2)⁻¹) * ray (Ret f) (ev t y)) R
    rw [Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h
    rw [slice, ← h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have d : dist2 (R • z) * (R ^ 2)⁻¹ = dist2 z := by rw [dist2_smul]; field_simp
    simp only [space_ev, d, ray, ev_succ, Pi.smul_apply, smul_eq_mul, hKd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have cE : Continuous fun x : ℝ × Coord 3 => ev x.1 (R • x.2) := ev_continuous.comp (continuous_fst.prodMk (continuous_snd.const_smul R))
  have cu : ∀ a, Continuous fun x : ℝ × Coord 3 => coordPartial a (Ret f) (ev x.1 (R • x.2)) := fun a => (d_smooth su a).continuous.comp cE
  have cK : Continuous (Function.uncurry K) := by
    have c1 : Continuous fun x : ℝ × Coord 3 => deriv fade (dist2 x.2) := fade_slope_cont.comp (dist2_cont.comp continuous_snd)
    have c2 : ∀ i : Fin 3, Continuous fun x : ℝ × Coord 3 => x.2 i := fun i => (continuous_apply i).comp continuous_snd
    exact (continuous_const.mul c1).mul ((continuous_const.mul (cu 0)).mul (continuous_finsetSum _ fun i _ => (c2 i).mul (continuous_const.mul (cu i.succ))))
  have bK : ∀ t z, K t z ≠ 0 → ‖z‖ ≤ 2 := fun t z h => by
    have h1 := (fade_slope (right_ne_zero_of_mul (left_ne_zero_of_mul h))).2
    rw [← dist2_radius] at h1
    exact (norm_le_radius z).trans (by nlinarith [radius_nonneg z])
  simp only [e1]
  rw [swap cK bK hP]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [hKd]
  rw [intervalIntegral.integral_const_mul, goes]
  congr 1
  set h : ℝ → ℝ := fun t => R * coordPartial 0 (Ret f) (ev t (R • z)) * ∑ i : Fin 3, z i * (R * coordPartial i.succ (Ret f) (ev t (R • z))) with hh
  have ph : Function.Periodic h P := fun t => by
    simp only [hh]
    have l : ∀ a, coordPartial a (Ret f) (ev (t + P) (R • z)) = coordPartial a (Ret f) (ev t (R • z)) := fun a => (hp.ret.d a).line (R • z) t
    simp only [l]
  show ∫ t in (0 : ℝ)..P, h t = ∫ t in (0 : ℝ)..P, h (t + R * radius z)
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  have := Function.Periodic.intervalIntegral_add_eq ph 0 (R * radius z)
  rw [zero_add] at this
  rw [this, add_comm P]

/-! ## 6. The limit -/

theorem unit_dir {z : Coord 3} (h : 0 < radius z) : Unit3 ((radius z)⁻¹ • z) := by
  have e := dist2_radius z
  show ((radius z)⁻¹ • z) 0 ^ 2 + ((radius z)⁻¹ • z) 1 ^ 2 + ((radius z)⁻¹ • z) 2 ^ 2 = 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
  rw [show z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = radius z ^ 2 from e.symm, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow]

theorem coord_le_radius (z : Coord 3) (i : Fin 3) : |z i| ≤ radius z := (norm_le_pi_norm z i).trans (norm_le_radius z)

/-- What the direction `n` gets in a period. -/
def dose (f : Coord 4 → ℝ) (P : ℝ) (n : Coord 3) : ℝ := ∫ t in (0 : ℝ)..P, pulse f n t ^ 2

theorem dose_cont (hf : Src f) : Continuous (dose f P) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun n t => pulse f n t ^ 2) (by show Continuous fun x : Coord 3 × ℝ => pulse f x.1 x.2 ^ 2; exact (pulse_continuous hf).pow 2) 0 P

/-- One bound for both changes far away. -/
theorem goes_terms (hf : Src f) (hP : 0 < P) (hp : Turns P f) : ∃ A C : ℝ, 0 ≤ C ∧ ∀ R, A ≤ R → 0 < R → ∀ z, 1 ≤ radius z → ∀ a t, |R * coordPartial a (Ret f) (ev (t + R * radius z) (R • z))| ≤ C := by
  choose A C A0 C0 h using fun a => (hp.d a).far_bound (hf.d a) hP
  refine ⟨∑ a, A a, ∑ a, C a, Finset.sum_nonneg fun a _ => C0 a, fun R hA hR z hz a t => ?_⟩
  have rz : 0 < radius z := by linarith
  have S : R * radius z * (radius z)⁻¹ = R := by field_simp
  have e : R • z = (R * radius z) • ((radius z)⁻¹ • z) := by rw [smul_smul, S]
  have b := h a (R * radius z) (by nlinarith [(Finset.single_le_sum (f := A) (fun a _ => A0 a) (Finset.mem_univ a)).trans hA]) (by positivity) _ (unit_dir rz) t
  rw [← e] at b
  rw [ret_d hf]
  have b2 : |R * Ret (coordPartial a f) (ev (t + R * radius z) (R • z))| ≤ |R * radius z * Ret (coordPartial a f) (ev (t + R * radius z) (R • z))| := by
    rw [abs_mul, abs_mul, abs_of_pos hR, abs_of_pos (by positivity : 0 < R * radius z)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  exact b2.trans (b.trans (Finset.single_le_sum (f := C) (fun a _ => C0 a) (Finset.mem_univ a)))

theorem goes_limit (hf : Src f) (hP : 0 < P) (hp : Turns P f) {z : Coord 3} (hz : 1 ≤ radius z) : Tendsto (fun R : ℝ => goes f P R z) atTop (𝓝 (-((radius z)⁻¹ * dose f P ((radius z)⁻¹ • z)))) := by
  obtain ⟨A, C, C0, hC⟩ := goes_terms hf hP hp
  have rz : 0 < radius z := by linarith
  have su := ret_smooth hf
  set n := (radius z)⁻¹ • z with hn
  have hnu : Unit3 n := unit_dir rz
  have zn : ∀ i, z i = radius z * n i := fun i => by rw [hn, Pi.smul_apply, smul_eq_mul]; field_simp
  have up : Tendsto (fun R : ℝ => R * radius z) atTop atTop := tendsto_id.atTop_mul_const rz
  have lim : ∀ a t, Tendsto (fun R : ℝ => R * coordPartial a (Ret f) (ev (t + R * radius z) (R • z))) atTop (𝓝 ((radius z)⁻¹ * ∫ y, coordPartial a f (ev (t + part n y) y))) := fun a t => by
    refine (((far_field (hf.d a) hnu t).comp up).const_mul (radius z)⁻¹).congr fun R => ?_
    have e : R • z = (R * radius z) • n := by rw [hn, smul_smul]; congr 1; field_simp
    show (radius z)⁻¹ * (R * radius z * Ret (coordPartial a f) (ev (t + R * radius z) ((R * radius z) • n))) = _
    rw [← e, ret_d hf]; field_simp
  have tot : ∫ t in (0 : ℝ)..P, (radius z)⁻¹ * pulse f n t * ∑ i : Fin 3, z i * ((radius z)⁻¹ * -(n i * pulse f n t)) = -((radius z)⁻¹ * dose f P n) := by
    rw [dose, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := hnu
    simp only [Fin.sum_univ_three, zn 0, zn 1, zn 2]
    field_simp
    linear_combination -(pulse f n t ^ 2) * h1
  rw [← tot]
  have ce : ∀ R : ℝ, ∀ a, Continuous fun t => coordPartial a (Ret f) (ev (t + R * radius z) (R • z)) := fun R a => (d_smooth su a).continuous.comp (ev_continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * ∑ i : Fin 3, |z i| * C) (.of_forall fun R => ?_) ?_ intervalIntegrable_const (.of_forall fun t _ => ?_)
  · exact ((continuous_const.mul (ce R 0)).mul (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul (ce R i.succ)))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with R hA hR
    refine .of_forall fun t _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hC R hA hR z hz 0 t) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg _) C0
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC R hA hR z hz i.succ t) (abs_nonneg _)
  · have l0 := lim 0 t
    have li : ∀ i : Fin 3, Tendsto (fun R : ℝ => R * coordPartial i.succ (Ret f) (ev (t + R * radius z) (R • z))) atTop (𝓝 ((radius z)⁻¹ * -(n i * pulse f n t))) := fun i => by
      have := lim i.succ t; rwa [lag_space hf] at this
    exact l0.mul (tendsto_finsetSum _ fun i _ => (li i).const_mul (z i))

/-- **What a source gives to its wave is what crosses the sky.** -/
theorem radiates (hf : Src f) (hP : 0 < P) (hp : Turns P f) :
    ∫ t in (0 : ℝ)..P, slice (fun q => f q * coordPartial 0 (Ret f) q) t = (4 * Real.pi)⁻¹ * sky (dose f P) := by
  obtain ⟨R₀, hs⟩ := shell hf hp
  obtain ⟨A, C, C0, hC⟩ := goes_terms hf hP hp
  obtain ⟨D, D0, hD⟩ := fade_bound
  have su := ret_smooth hf
  have size : ∀ z, deriv fade (dist2 z) ≠ 0 → 1 ≤ radius z ∧ radius z ≤ 2 := fun z h => by
    have h1 := fade_slope h
    rw [← dist2_radius] at h1
    have := radius_nonneg z
    exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
  have lim : Tendsto (fun R : ℝ => ∫ z, 2 * deriv fade (dist2 z) * goes f P R z) atTop (𝓝 (∫ z, 2 * deriv fade (dist2 z) * -((radius z)⁻¹ * dose f P ((radius z)⁻¹ • z)))) := by
    refine tendsto_integral_filter_of_dominated_convergence ((Metric.closedBall (0 : Coord 3) 2).indicator fun _ => 2 * D * (C * (3 * (2 * C)) * P)) (.of_forall fun R => ?_) ?_ (int_ball 2 _) (.of_forall fun z => ?_)
    · have cE : Continuous fun x : Coord 3 × ℝ => ev (x.2 + R * radius x.1) (R • x.1) := ev_continuous.comp ((continuous_snd.add (continuous_const.mul (radius_cont.comp continuous_fst))).prodMk (continuous_fst.const_smul R))
      have cu : ∀ a, Continuous fun x : Coord 3 × ℝ => coordPartial a (Ret f) (ev (x.2 + R * radius x.1) (R • x.1)) := fun a => (d_smooth su a).continuous.comp cE
      have cg : Continuous (goes f P R) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun z t => R * coordPartial 0 (Ret f) (ev (t + R * radius z) (R • z)) * ∑ i : Fin 3, z i * (R * coordPartial i.succ (Ret f) (ev (t + R * radius z) (R • z))))
        ((continuous_const.mul (cu 0)).mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul (continuous_const.mul (cu i.succ)))) 0 P
      exact ((continuous_const.mul (fade_slope_cont.comp dist2_cont)).mul cg).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with R hA hR
      refine .of_forall fun z => ?_
      by_cases h : deriv fade (dist2 z) = 0
      · rw [h, mul_zero, zero_mul, norm_zero]; exact indicator_nonneg (fun _ _ => by positivity) _
      obtain ⟨z1, z2⟩ := size z h
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 ((norm_le_radius z).trans z2)), norm_mul, norm_mul, Real.norm_of_nonneg two_pos.le]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hD _) two_pos.le) ?_ (norm_nonneg _) (by positivity)
      have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := P) (C := C * (3 * (2 * C))) (f := fun t => R * coordPartial 0 (Ret f) (ev (t + R * radius z) (R • z)) * ∑ i : Fin 3, z i * (R * coordPartial i.succ (Ret f) (ev (t + R * radius z) (R • z)))) fun t _ => by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hC R hA hR z z1 0 t) ?_ (abs_nonneg _) C0
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 * C) fun i _ => ?_).trans (by simp))
        rw [abs_mul]; exact mul_le_mul ((coord_le_radius z i).trans z2) (hC R hA hR z z1 i.succ t) (abs_nonneg _) two_pos.le
      rwa [sub_zero, abs_of_pos hP] at b
    · by_cases h : deriv fade (dist2 z) = 0
      · simp only [h, mul_zero, zero_mul]; exact tendsto_const_nhds
      · exact (goes_limit hf hP hp (size z h).1).const_mul _
  have con : Tendsto (fun R : ℝ => ∫ z, 2 * deriv fade (dist2 z) * goes f P R z) atTop (𝓝 (4 * Real.pi * ∫ t in (0 : ℝ)..P, slice (fun q => f q * coordPartial 0 (Ret f) q) t)) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop 0] with R h1 h2; rw [hs R h1 h2, shell_scaled hf hP.le hp h2])
  have pol := polar (fun ρ => -(2 * deriv fade (ρ ^ 2)) * ρ⁻¹) (dose f P)
  rw [fade_total, one_mul] at pol
  have e : ∫ z, 2 * deriv fade (dist2 z) * -((radius z)⁻¹ * dose f P ((radius z)⁻¹ • z)) = sky (dose f P) := by
    rw [← pol]; refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [← radius_eq_norm, dist2_radius]; ring
  rw [e] at lim
  have := tendsto_nhds_unique con lim
  rw [← this]; field_simp
end shell

end RH.PairWaves

end

#print axioms RH.PairWaves.Turns.far_bound
#print axioms RH.PairWaves.lag_space
#print axioms RH.PairWaves.kept_current
#print axioms RH.PairWaves.fade_total
#print axioms RH.PairWaves.shell
#print axioms RH.PairWaves.goes_limit
#print axioms RH.PairWaves.radiates
