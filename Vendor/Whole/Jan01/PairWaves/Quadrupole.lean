import Vendor.Whole.Jan01.PairWaves.Retarded
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The quadrupole formula from Einstein's equations

Tom, 2027-01-01: "Derive it". `Source.lean` put the formula in: `H_ij = 2 Q_ij''(t − R)/R`. Here it is derived, from Einstein's equations to first order with the stress of the bodies on the right.

* `Stress T`: a smooth symmetric `T_ab`, zero outside a bounded region of space, with `∂^a T_ab = 0`.
* **`einstein_with_source`**: the field `H_ab = 4 ∫ T_ab(t − |x − y|, y)/|x − y| dy` gives a metric `η + ε h` whose Einstein tensor is `8π ε T_ab` to first order in `ε`, at every event, inside the bodies and outside.
* **`far_field`**: far away in the direction `n`, `R` times the field tends to `4 ∫ T_ab(t + n·y, y) dy`.
* **`stress_is_moment`**: `∫ T_ij = ½ d²/dt² ∫ T_00 y_i y_j`, from `∂^a T_ab = 0` alone.
* **`quadrupole_formula`**: so far away `R H_ij` is `2 d²/dt² ∫ T_00 y_i y_j`, up to `96 A⁴ C`, where `A` is the size of the source and `C` bounds the rate at which its stress changes. The factor `2` is `4 · ½`.

**What it teaches.** What holds the bodies together does not matter. The wave is the second change of where the mass is, because the stress that does the holding is fixed by the motion.

**Triviality check.** Einstein 1918. The work is `ret_wave`.

**Not here.** That the field is the only one: the retarded one is chosen, so nothing comes in from far away. The stress of the gravitational field itself, which is of second order in `ε`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. Einstein's equations with a source -/

/-- The stress of bodies: smooth, symmetric, bounded in space, and kept. -/
structure Stress (T : MetricField 4) : Prop where
  symm : ∀ q, (T q).IsSymm
  src : ∀ a b, Src fun q => T q a b
  kept : ∀ b q, ∑ a, sg a * coordPartial a (fun q => T q a b) q = 0

/-- The trace-reversed field that the stress sends out. -/
def sent (T : MetricField 4) : MetricField 4 := fun q => Matrix.of fun a b => 4 * Ret (fun q => T q a b) q

section einstein
variable {T : MetricField 4}

theorem sent_isSymm (hT : Stress T) (q : Coord 4) : (sent T q).IsSymm := by
  ext a b
  have e : (fun q => T q b a) = fun q => T q a b := funext fun q => (hT.symm q).apply a b
  simp only [sent, Matrix.transpose_apply, Matrix.of_apply, e]

theorem sent_smooth (hT : Stress T) (a b : Fin 4) : ContDiff ℝ ∞ fun q => sent T q a b := contDiff_const.mul (ret_smooth (hT.src a b))

theorem sent_two (hT : Stress T) (a b : Fin 4) (p : Coord 4) : ContDiffAt ℝ 2 (fun q => sent T q a b) p := by
  exact_mod_cast (contDiff_infty.1 (sent_smooth hT a b) 2).contDiffAt

theorem sent_d (hT : Stress T) (a b k : Fin 4) : coordPartial k (fun q => sent T q a b) = fun q => 4 * Ret (coordPartial k fun q => T q a b) q := funext fun q => by
  show coordPartial k (fun q => 4 * Ret (fun q => T q a b) q) q = _
  rw [coordPartial_const_mul, ret_d (hT.src a b)]

theorem sent_dd (hT : Stress T) (a b k l : Fin 4) (p : Coord 4) : coordPartial l (coordPartial k fun q => sent T q a b) p = 4 * Ret (coordPartial l (coordPartial k fun q => T q a b)) p := by
  rw [sent_d hT, coordPartial_const_mul, ret_d ((hT.src a b).d k)]

theorem sent_wave (hT : Stress T) (a b : Fin 4) (p : Coord 4) : ∑ c, sg c * coordPartial c (coordPartial c fun q => sent T q a b) p = -(16 * Real.pi * T p a b) := by
  have h := ret_wave (hT.src a b) p
  have e : ∑ c, sg c * coordPartial c (coordPartial c fun q => sent T q a b) p = 4 * box (Ret fun q => T q a b) p := by
    rw [box, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sent_dd hT, show coordPartial c (Ret fun q => T q a b) = Ret (coordPartial c fun q => T q a b) from funext fun q => ret_d (hT.src a b) c q, ret_d ((hT.src a b).d c)]; ring
  rw [e, h]; ring

theorem sent_lorenz (hT : Stress T) (k b : Fin 4) (p : Coord 4) : ∑ a, sg a * coordPartial k (coordPartial a fun q => sent T q a b) p = 0 := by
  have h := ret_sum Finset.univ sg (F := fun a => coordPartial k (coordPartial a fun q => T q a b)) (fun a _ => ((hT.src a b).d a).d k) p
  have z : (fun q => ∑ a, sg a * coordPartial k (coordPartial a fun q => T q a b) q) = fun _ => 0 := funext fun q => by
    have t := two_sum (p := q) (ι := Fin 4) Finset.univ sg (F := fun a q => T q a b) (fun a _ => by exact_mod_cast (contDiff_infty.1 (hT.src a b).smooth 2).contDiffAt) k k
    have d1 : ∀ a, DifferentiableAt ℝ (coordPartial a fun q => T q a b) q := fun a => ((hT.src a b).d a).diff q
    have e : coordPartial k (fun q => ∑ a, sg a * coordPartial a (fun q => T q a b) q) q = ∑ a, sg a * coordPartial k (coordPartial a fun q => T q a b) q := by
      rw [coordPartial_sum Finset.univ fun a _ => (d1 a).const_mul (sg a)]
      exact Finset.sum_congr rfl fun a _ => coordPartial_const_mul _ _ _ _
    rw [← e, show (fun q => ∑ a, sg a * coordPartial a (fun q => T q a b) q) = fun _ => 0 from funext fun q => hT.kept b q, coordPartial_const]
  rw [z] at h
  have r0 : Ret (fun _ => 0) p = 0 := by simp [Ret]
  rw [r0] at h
  simp only [sent_dd hT]
  rw [← mul_zero (4 : ℝ), h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The first-order Ricci tensor of the field that the stress sends out. -/
theorem sent_ricci (hT : Stress T) (k j : Fin 4) (p : Coord 4) : linRicci (eta 4) (unbar (sent T)) k j p = 8 * Real.pi * (T p k j - (if k = j then sg k / 2 else 0) * ∑ c, sg c * T p c c) := by
  rw [lorenz_ricci (fun a b => sent_two hT a b p) (fun k b => sent_lorenz hT k b p)]
  simp only [sent_wave hT]
  have e : ∑ c, sg c * -(16 * Real.pi * T p c c) = -(16 * Real.pi) * ∑ c, sg c * T p c c := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [e]; ring

/-- **Einstein's equations with the bodies as the source**: the field that the stress sends out has, to first order in `ε`, the Einstein tensor `8π ε T_ab`, at every event. -/
theorem einstein_with_source (hT : Stress T) (k j : Fin 4) (p : Coord 4) : HasDerivAt (fun ε => einsteinTensor (perturb (eta 4) (unbar (sent T)) ε) k j p) (8 * Real.pi * T p k j) 0 := by
  have h := hasDerivAt_einsteinTensor (p := p) eta_det_ne eta_isSymm (unbar_isSymm (sent_isSymm hT)) (contDiffAt_unbar fun a b => sent_two hT a b p) k j
  refine h.congr_deriv ?_
  have sq : ∀ a, sg a * sg a = 1 := fun a => by unfold sg; split_ifs <;> norm_num
  have et : ∀ a b, eta 4 a b = if a = b then sg a else 0 := fun a b => by simp [eta, Matrix.diagonal_apply, sg]
  have tr : ∑ a, ∑ b, (eta 4)⁻¹ a b * linRicci (eta 4) (unbar (sent T)) a b p = -(8 * Real.pi) * ∑ c, sg c * T p c c := by
    rw [eta_inv]
    simp only [et, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sent_ricci hT]
    have e : ∀ a, sg a * (8 * Real.pi * (T p a a - sg a / 2 * ∑ c, sg c * T p c c)) = 8 * Real.pi * (sg a * T p a a) - 4 * Real.pi * ∑ c, sg c * T p c c := fun a => by linear_combination (-(4 * Real.pi) * ∑ c, sg c * T p c c) * sq a
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [tr, sent_ricci hT, et]
  split_ifs <;> ring

end einstein

/-! ## 2. Far away -/

theorem int_ball (A c : ℝ) : Integrable ((Metric.closedBall (0 : Coord 3) A).indicator fun _ => c) :=
  (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (measure_closedBall_lt_top.ne))

/-- The event at the time `t` and the place `y`. -/
def ev (t : ℝ) (y : Coord 3) : Coord 4 := t • Pi.single 0 1 + inc y

theorem ev_zero (t : ℝ) (y : Coord 3) : ev t y 0 = t := by simp [ev, inc_zero]
theorem ev_succ (t : ℝ) (y : Coord 3) (i : Fin 3) : ev t y i.succ = y i := by simp [ev, inc_succ]
theorem space_ev (t : ℝ) (y : Coord 3) : space (ev t y) = y := funext fun i => ev_succ t y i

theorem ev_continuous : Continuous fun x : ℝ × Coord 3 => ev x.1 x.2 := (continuous_fst.smul continuous_const).add (inc.continuous.comp continuous_snd)

theorem radius_eq_norm (x : Coord 3) : radius x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, radius]; simp [sq_abs]

theorem radius_le (x : Coord 3) : radius x ≤ 3 * ‖x‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖x‖]

theorem radius_nonneg (x : Coord 3) : 0 ≤ radius x := Real.sqrt_nonneg _

/-- A direction. -/
def Unit3 (n : Coord 3) : Prop := n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1

/-- The part of `y` along `n`. -/
def part (n y : Coord 3) : ℝ := n 0 * y 0 + n 1 * y 1 + n 2 * y 2

theorem part_le {n : Coord 3} (hn : Unit3 n) (y : Coord 3) : |part n y| ≤ 3 * ‖y‖ := by
  refine le_trans (Real.abs_le_sqrt ?_) (radius_le y)
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := hn
  have e : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by rw [hn, one_mul]
  rw [e, part]; nlinarith [sq_nonneg (n 0 * y 1 - n 1 * y 0), sq_nonneg (n 0 * y 2 - n 2 * y 0), sq_nonneg (n 1 * y 2 - n 2 * y 1)]

theorem radius_near {n : Coord 3} (hn : Unit3 n) {R : ℝ} (hR : 0 ≤ R) (y : Coord 3) : |radius (R • n - y) - R| ≤ 3 * ‖y‖ := by
  have hr : radius (R • n) = R := by
    have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := hn
    have e : (R • n) 0 ^ 2 + (R • n) 1 ^ 2 + (R • n) 2 ^ 2 = R ^ 2 := by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination R ^ 2 * hn
    rw [radius, e, Real.sqrt_sq hR]
  refine le_trans ?_ (radius_le y)
  nth_rw 2 [← hr]
  rw [radius_eq_norm, radius_eq_norm, radius_eq_norm, WithLp.toLp_sub]
  have := abs_norm_sub_norm_le (WithLp.toLp 2 (R • n) - WithLp.toLp 2 y) (WithLp.toLp 2 (R • n))
  rwa [sub_sub_cancel_left, norm_neg] at this

theorem ret_far (f : Coord 4 → ℝ) (t R : ℝ) (n : Coord 3) : Ret f (ev (t + R) (R • n)) = ∫ y : Coord 3, (radius (R • n - y))⁻¹ * f (ev (t + (R - radius (R • n - y))) y) := by
  rw [Ret, ← integral_sub_left_eq_self (fun z : Coord 3 => (radius z)⁻¹ * f (ev (t + R) (R • n) - tip 0 z)) volume (R • n)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : ev (t + R) (R • n) - tip 0 (R • n - y) = ev (t + (R - radius (R • n - y))) y := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [Pi.sub_apply, ev_zero, tip_zero, ev_zero, rho_zero]; ring
    · rw [Pi.sub_apply, ev_succ, tip_succ, ev_succ, Pi.sub_apply, sub_sub_cancel]
  simp only [e]

theorem near_limits {n : Coord 3} (hn : Unit3 n) (y : Coord 3) : Tendsto (fun R : ℝ => R * (radius (R • n - y))⁻¹) atTop (𝓝 1) ∧ Tendsto (fun R : ℝ => R - radius (R • n - y)) atTop (𝓝 (part n y)) := by
  have inv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun R : ℝ => radius (R • n - y) * R⁻¹) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have b : Tendsto (fun R : ℝ => 3 * ‖y‖ * R⁻¹) atTop (𝓝 0) := by simpa using inv.const_mul (3 * ‖y‖)
    refine squeeze_zero' (.of_forall fun R => norm_nonneg _) ?_ b
    filter_upwards [eventually_gt_atTop 0] with R hR
    have e : radius (R • n - y) * R⁻¹ - 1 = (radius (R • n - y) - R) * R⁻¹ := by field_simp
    rw [e, norm_mul, Real.norm_of_nonneg (inv_pos.2 hR).le]
    exact mul_le_mul_of_nonneg_right (radius_near hn hR.le y) (inv_pos.2 hR).le
  constructor
  · have h := h1.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun R => by rw [mul_inv, inv_inv, mul_comm]
  · have num : Tendsto (fun R : ℝ => 2 * part n y - radius y ^ 2 * R⁻¹) atTop (𝓝 (2 * part n y)) := by simpa using (inv.const_mul (radius y ^ 2)).const_sub (2 * part n y)
    have den := h1.const_add 1
    have h := num.div den (by norm_num)
    rw [show 2 * part n y / (1 + 1) = part n y by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    have sq1 : radius (R • n - y) ^ 2 = R ^ 2 - 2 * R * part n y + radius y ^ 2 := by
      have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := hn
      rw [radius, Real.sq_sqrt (by positivity), radius, Real.sq_sqrt (by positivity), part]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination R ^ 2 * hn
    have r0 := radius_nonneg (R • n - y)
    have d0 : 1 + radius (R • n - y) * R⁻¹ ≠ 0 := by positivity
    rw [Pi.div_apply, div_eq_iff d0]
    field_simp
    linear_combination sq1

/-- **Far away.** In the direction `n`, at the time `t` counted from when light from the centre arrives, the distance times the field tends to `∫ f(t + n·y, y) dy`. -/
theorem far_field {f : Coord 4 → ℝ} (hf : Src f) {n : Coord 3} (hn : Unit3 n) (t : ℝ) : Tendsto (fun R : ℝ => R * Ret f (ev (t + R) (R • n))) atTop (𝓝 (∫ y, f (ev (t + part n y) y))) := by
  obtain ⟨a, ha⟩ := hf.supp
  set A := max a 0 with hA
  have A0 : 0 ≤ A := le_max_right _ _
  have far : ∀ s y, f (ev s y) ≠ 0 → ‖y‖ ≤ A := fun s y h => by have := ha _ h; rw [space_ev] at this; exact this.trans (le_max_left _ _)
  have hK : IsCompact (Icc (t - 3 * A) (t + 3 * A) ×ˢ Metric.closedBall (0 : Coord 3) A) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.smooth.continuous.comp ev_continuous).continuousOn
  have e : ∀ R : ℝ, R * Ret f (ev (t + R) (R • n)) = ∫ y : Coord 3, R * (radius (R • n - y))⁻¹ * f (ev (t + (R - radius (R • n - y))) y) := fun R => by
    rw [ret_far, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun y => (mul_assoc _ _ _).symm)
  simp only [e]
  have rm : ∀ R : ℝ, Measurable fun y : Coord 3 => radius (R • n - y) := fun R => radius_measurable.comp (measurable_const.sub measurable_id)
  refine tendsto_integral_filter_of_dominated_convergence ((Metric.closedBall (0 : Coord 3) A).indicator fun _ => 2 * C) (.of_forall fun R => ?_) ?_ ?_ (.of_forall fun y => ?_)
  · have m2 : Measurable fun y : Coord 3 => f (ev (t + (R - radius (R • n - y))) y) := (hf.smooth.continuous.comp ev_continuous).measurable.comp ((measurable_const.add (measurable_const.sub (rm R))).prodMk measurable_id)
    exact ((measurable_const.mul (rm R).inv).mul m2).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (6 * A), eventually_gt_atTop 0] with R h6 hR
    refine .of_forall fun y => ?_
    by_cases hy : ‖y‖ ≤ A
    · have near := abs_le.1 (radius_near hn hR.le y)
      have rl : R / 2 ≤ radius (R • n - y) := by linarith [near.1]
      have w : R * (radius (R • n - y))⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
      have w0 : 0 ≤ R * (radius (R • n - y))⁻¹ := mul_nonneg hR.le (inv_nonneg.2 (radius_nonneg _))
      have b := hC (t + (R - radius (R • n - y)), y) ⟨⟨by linarith [near.2], by linarith [near.1]⟩, mem_closedBall_zero_iff.2 hy⟩
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy), norm_mul, Real.norm_of_nonneg w0]
      exact mul_le_mul w b (norm_nonneg _) two_pos.le
    · have : f (ev (t + (R - radius (R • n - y))) y) = 0 := by by_contra h; exact hy (far _ _ h)
      rw [this, mul_zero, norm_zero, indicator_of_notMem fun h => hy (mem_closedBall_zero_iff.1 h)]
  · exact (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (measure_closedBall_lt_top.ne))
  · obtain ⟨l1, l2⟩ := near_limits hn y
    have c : Continuous fun s : ℝ => f (ev s y) := hf.smooth.continuous.comp (ev_continuous.comp (continuous_id.prodMk continuous_const))
    have := l1.mul ((c.tendsto _).comp (l2.const_add t))
    rwa [one_mul] at this

/-! ## 3. At one time -/

/-- The sum over all places at one time. -/
def slice (f : Coord 4 → ℝ) (t : ℝ) : ℝ := ∫ y : Coord 3, f (ev t y)

section slice
variable {f g : Coord 4 → ℝ}

theorem ev_smooth (t : ℝ) : ContDiff ℝ ∞ (ev t) := contDiff_const.add inc.contDiff

theorem slice_compact (hf : Src f) (t : ℝ) : HasCompactSupport fun y => f (ev t y) := by
  obtain ⟨a, ha⟩ := hf.supp
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Coord 3) a) fun y hy => ?_
  by_contra h
  have := ha _ h
  rw [space_ev] at this
  exact hy (mem_closedBall_zero_iff.2 this)

theorem slice_int (hf : Src f) (t : ℝ) : Integrable fun y => f (ev t y) := (hf.smooth.comp (ev_smooth t)).continuous.integrable_of_hasCompactSupport (slice_compact hf t)

theorem slice_add (hf : Src f) (hg : Src g) (t : ℝ) : slice (fun q => f q + g q) t = slice f t + slice g t := integral_add (slice_int hf t) (slice_int hg t)

theorem slice_neg (f : Coord 4 → ℝ) (t : ℝ) : slice (fun q => -f q) t = -slice f t := integral_neg _

theorem slice_sum {ι : Type*} (s : Finset ι) {F : ι → Coord 4 → ℝ} (h : ∀ i ∈ s, Src (F i)) (t : ℝ) : slice (fun q => ∑ i ∈ s, F i q) t = ∑ i ∈ s, slice (F i) t := integral_finsetSum s fun i hi => slice_int (h i hi) t

/-- What changes along space adds to nothing. -/
theorem slice_div (hf : Src f) (i : Fin 3) (t : ℝ) : slice (coordPartial i.succ f) t = 0 := by
  have h := (integral_d (g := fun y => f (ev t y)) (by exact_mod_cast contDiff_infty.1 (hf.smooth.comp (ev_smooth t)) 1) (slice_compact hf t) i).2
  rw [← h]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 := (hf.diff (ev t y)).hasFDerivAt.comp y (inc.hasFDerivAt.const_add (t • (Pi.single 0 1 : Coord 4)))
  have h2 : fderiv ℝ (fun y => f (ev t y)) y = (fderiv ℝ f (ev t y)).comp inc := h1.fderiv
  show fderiv ℝ f (ev t y) (Pi.single i.succ 1) = fderiv ℝ (fun y => f (ev t y)) y (Pi.single i 1)
  rw [h2, ContinuousLinearMap.comp_apply, inc_single]

theorem hasDerivAt_time (hf : Src f) (t : ℝ) (y : Coord 3) : HasDerivAt (fun t => f (ev t y)) (coordPartial 0 f (ev t y)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ev t y) (Pi.single 0 1 : Coord 4) t := by simpa [ev] using ((hasDerivAt_id t).smul_const (Pi.single 0 1 : Coord 4)).add_const (inc y)
  exact (hf.diff (ev t y)).hasFDerivAt.comp_hasDerivAt t h1

/-- The sum over all places changes by the sum of the changes. -/
theorem hasDerivAt_slice (hf : Src f) (t : ℝ) : HasDerivAt (slice f) (slice (coordPartial 0 f) t) t := by
  obtain ⟨a, ha⟩ := (hf.d 0).supp
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ Metric.closedBall (0 : Coord 3) a) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hf.d 0).smooth.continuous.comp ev_continuous).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t y => f (ev t y)) (F' := fun t y => coordPartial 0 f (ev t y)) (bound := (Metric.closedBall (0 : Coord 3) a).indicator fun _ => C) (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (.of_forall fun s => (slice_int hf s).1) (slice_int hf t) (slice_int (hf.d 0) t).1 (.of_forall fun y s hs => ?_) ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (measure_closedBall_lt_top.ne))) (.of_forall fun y s _ => hasDerivAt_time hf s y)).2
  by_cases hy : ‖y‖ ≤ a
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy)]; exact hC (s, y) ⟨hs, mem_closedBall_zero_iff.2 hy⟩
  · have : coordPartial 0 f (ev s y) = 0 := by by_contra h; have := ha _ h; rw [space_ev] at this; exact hy this
    rw [this, norm_zero, indicator_of_notMem fun h => hy (mem_closedBall_zero_iff.1 h)]

end slice

/-! ## 4. The stress is the second change of where the mass is -/

/-- The second moment of the mass: `∫ T_00 y_i y_j`. -/
def secondMoment (T : MetricField 4) (i j : Fin 3) (t : ℝ) : ℝ := slice (fun q => q i.succ * q j.succ * T q 0 0) t

section moment
variable {T : MetricField 4}

/-- **The stress of a source that is kept is half the second change of its second moment**: `2 ∫ T_ij = d²/dt² ∫ T_00 y_i y_j`. -/
theorem stress_is_moment (hT : Stress T) (i j : Fin 3) (t : ℝ) : deriv (deriv (secondMoment T i j)) t = 2 * slice (fun q => T q i.succ j.succ) t := by
  have cx : ∀ k : Fin 4, ContDiff ℝ ∞ fun q : Coord 4 => q k := fun k => by fun_prop
  have dx : ∀ (k : Fin 4) (q : Coord 4), DifferentiableAt ℝ (fun q : Coord 4 => q k) q := fun k q => by fun_prop
  have hw : Src fun q => q i.succ * q j.succ * T q 0 0 := (hT.src 0 0).mul ((cx _).mul (cx _))
  have d1 : deriv (secondMoment T i j) = slice (coordPartial 0 fun q => q i.succ * q j.succ * T q 0 0) := funext fun t => (hasDerivAt_slice hw t).deriv
  rw [d1, (hasDerivAt_slice (hw.d 0) t).deriv]
  -- the symmetric entries
  have sy : ∀ a b, (fun q => T q a b) = fun q => T q b a := fun a b => funext fun q => (hT.symm q).apply b a
  set U : Fin 3 → Coord 4 → ℝ := fun k => coordPartial 0 fun q => T q k.succ 0 with hU
  have sU : ∀ k, Src (U k) := fun k => (hT.src _ _).d 0
  -- conservation
  have k0 : ∀ q, coordPartial 0 (fun q => T q 0 0) q = ∑ k : Fin 3, coordPartial k.succ (fun q => T q k.succ 0) q := fun q => by
    have h := hT.kept 0 q
    rw [Fin.sum_univ_succ] at h
    simp only [sg, if_true, Fin.succ_ne_zero, if_false, one_mul] at h; linarith
  have ks : ∀ m q, U m q = ∑ l : Fin 3, coordPartial l.succ (fun q => T q l.succ m.succ) q := fun m q => by
    have h := hT.kept m.succ q
    rw [Fin.sum_univ_succ] at h
    simp only [sg, if_true, Fin.succ_ne_zero, if_false, one_mul] at h
    rw [hU]; simp only; rw [sy m.succ 0]; linarith
  have k00 : ∀ q, coordPartial 0 (coordPartial 0 fun q => T q 0 0) q = ∑ k : Fin 3, coordPartial k.succ (U k) q := fun q => by
    rw [show coordPartial 0 (fun q => T q 0 0) = fun q => ∑ k : Fin 3, coordPartial k.succ (fun q => T q k.succ 0) q from funext k0, coordPartial_sum Finset.univ fun k _ => ((hT.src _ _).d _).diff q]
    exact Finset.sum_congr rfl fun k _ => coordPartial_comm (by exact_mod_cast (contDiff_infty.1 (hT.src k.succ 0).smooth 2).contDiffAt) _ _
  -- the derivatives of the coordinates
  have x0 : ∀ (m : Fin 3) q, coordPartial 0 (fun q : Coord 4 => q m.succ) q = 0 := fun m q => by rw [coordPartial_coord]; simp [(Fin.succ_ne_zero m).symm]
  have xs : ∀ (k m : Fin 3) q, coordPartial k.succ (fun q : Coord 4 => q m.succ) q = if k = m then 1 else 0 := fun k m q => by rw [coordPartial_coord]; simp [Fin.succ_inj]
  have w0 : ∀ {F : Coord 4 → ℝ}, Src F → coordPartial 0 (fun q => q i.succ * q j.succ * F q) = fun q => q i.succ * q j.succ * coordPartial 0 F q := fun {F} hF => funext fun q => by
    rw [coordPartial_mul ((dx _ q).fun_mul (dx _ q)) (hF.diff q), coordPartial_mul (dx _ q) (dx _ q), x0, x0]; ring
  have one : ∀ (m l : Fin 3) q, q m.succ * U l q = (∑ k : Fin 3, coordPartial k.succ (fun q => q m.succ * T q k.succ l.succ) q) - T q m.succ l.succ := fun m l q => by
    have e : ∀ k : Fin 3, coordPartial k.succ (fun q => q m.succ * T q k.succ l.succ) q = (if k = m then T q k.succ l.succ else 0) + q m.succ * coordPartial k.succ (fun q => T q k.succ l.succ) q := fun k => by
      rw [coordPartial_mul (dx _ q) ((hT.src _ _).diff q), xs]; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, ← ks]; ring
  have all : ∀ q, coordPartial 0 (coordPartial 0 fun q => q i.succ * q j.succ * T q 0 0) q = (∑ k : Fin 3, coordPartial k.succ (fun q => q i.succ * q j.succ * U k q) q)
      + -(∑ k : Fin 3, coordPartial k.succ (fun q => q j.succ * T q k.succ i.succ) q) + -(∑ k : Fin 3, coordPartial k.succ (fun q => q i.succ * T q k.succ j.succ) q) + T q j.succ i.succ + T q i.succ j.succ := fun q => by
    rw [w0 (hT.src 0 0), w0 ((hT.src 0 0).d 0)]
    beta_reduce
    rw [k00]
    have e : ∀ k : Fin 3, coordPartial k.succ (fun q => q i.succ * q j.succ * U k q) q = (if k = i then q j.succ * U k q else 0) + (if k = j then q i.succ * U k q else 0) + q i.succ * q j.succ * coordPartial k.succ (U k) q := fun k => by
      rw [coordPartial_mul ((dx _ q).fun_mul (dx _ q)) ((sU k).diff q), coordPartial_mul (dx _ q) (dx _ q), xs, xs]; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
    rw [one j i q, one i j q]; ring
  have s1 : ∀ k : Fin 3, Src fun q => q i.succ * q j.succ * U k q := fun k => (sU k).mul ((cx _).mul (cx _))
  have s2 : ∀ m l k : Fin 3, Src fun q => q m.succ * T q k.succ l.succ := fun m l k => (hT.src _ _).mul (cx _)
  have neg : ∀ {F : Coord 4 → ℝ}, Src F → Src fun q => -F q := fun hF => by simpa using hF.smul (-1)
  have S1 : Src fun q => ∑ k : Fin 3, coordPartial k.succ (fun q => q i.succ * q j.succ * U k q) q := Src.sum Finset.univ fun k _ => (s1 k).d _
  have S2 : ∀ m l : Fin 3, Src fun q => ∑ k : Fin 3, coordPartial k.succ (fun q => q m.succ * T q k.succ l.succ) q := fun m l => Src.sum Finset.univ fun k _ => (s2 m l k).d _
  rw [show coordPartial 0 (coordPartial 0 fun q => q i.succ * q j.succ * T q 0 0) = _ from funext all,
    slice_add (((S1.add (neg (S2 j i))).add (neg (S2 i j))).add (hT.src _ _)) (hT.src _ _), slice_add ((S1.add (neg (S2 j i))).add (neg (S2 i j))) (hT.src _ _), slice_add (S1.add (neg (S2 j i))) (neg (S2 i j)), slice_add S1 (neg (S2 j i)),
    slice_neg, slice_neg, slice_sum _ fun k _ => (s1 k).d _, slice_sum _ fun k _ => (s2 j i k).d _, slice_sum _ fun k _ => (s2 i j k).d _]
  simp only [slice_div (s1 _), slice_div (s2 _ _ _), Finset.sum_const_zero, sy j.succ i.succ]
  ring

/-! ## 5. The formula -/

/-- What arrives far away: the limit of the distance times the field. -/
def arrives (T : MetricField 4) (n : Coord 3) (i j : Fin 3) (t : ℝ) : ℝ := 4 * ∫ y, T (ev (t + part n y) y) i.succ j.succ

/-- **The field far away has a limit.** -/
theorem sent_arrives (hT : Stress T) {n : Coord 3} (hn : Unit3 n) (i j : Fin 3) (t : ℝ) : Tendsto (fun R : ℝ => R * sent T (ev (t + R) (R • n)) i.succ j.succ) atTop (𝓝 (arrives T n i j t)) := by
  have h := (far_field (hT.src i.succ j.succ) hn t).const_mul 4
  refine h.congr fun R => ?_
  simp only [sent, Matrix.of_apply]; ring

/-- **The quadrupole formula.** Far away the distance times the field is twice the second change of the second moment of the mass, up to `96 A⁴ C`: `A` is the size of the source, and its stress changes at a rate of at most `C`. -/
theorem quadrupole_formula (hT : Stress T) {n : Coord 3} (hn : Unit3 n) (i j : Fin 3) {A C : ℝ} (hA0 : 0 ≤ A) (hA : ∀ q, T q i.succ j.succ ≠ 0 → ‖space q‖ ≤ A) (hC : ∀ q, |coordPartial 0 (fun q => T q i.succ j.succ) q| ≤ C) (t : ℝ) :
    |arrives T n i j t - 2 * deriv (deriv (secondMoment T i j)) t| ≤ 96 * A ^ 4 * C := by
  have hf := hT.src i.succ j.succ
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have far : ∀ s y, T (ev s y) i.succ j.succ ≠ 0 → ‖y‖ ≤ A := fun s y h => by have := hA _ h; rwa [space_ev] at this
  have cont : Continuous fun y => T (ev (t + part n y) y) i.succ j.succ := by
    have c1 : Continuous fun y : Coord 3 => (t + part n y, y) := by unfold part; fun_prop
    exact hf.smooth.continuous.comp (ev_continuous.comp c1)
  have i1 : Integrable fun y => T (ev (t + part n y) y) i.succ j.succ := cont.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : Coord 3) A) fun y hy => by
    by_contra h; exact hy (mem_closedBall_zero_iff.2 (far _ _ h)))
  have e : arrives T n i j t - 2 * deriv (deriv (secondMoment T i j)) t = 4 * ∫ y, (T (ev (t + part n y) y) i.succ j.succ - T (ev t y) i.succ j.succ) := by
    rw [stress_is_moment hT, integral_sub i1 (slice_int hf t), arrives, slice]; ring
  have step : ∀ s s' y, |T (ev s' y) i.succ j.succ - T (ev s y) i.succ j.succ| ≤ C * |s' - s| := fun s s' y =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (fun x _ => (hasDerivAt_time hf x y).hasDerivWithinAt) (fun x _ => hC _) convex_univ (mem_univ _) (mem_univ _)
  have b : ∀ y, ‖T (ev (t + part n y) y) i.succ j.succ - T (ev t y) i.succ j.succ‖ ≤ (Metric.closedBall (0 : Coord 3) A).indicator (fun _ => 3 * A * C) y := fun y => by
    by_cases hy : ‖y‖ ≤ A
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy)]
      refine (step t (t + part n y) y).trans ?_
      rw [add_sub_cancel_left, mul_comm C]
      exact mul_le_mul_of_nonneg_right ((part_le hn y).trans (by linarith)) C0
    · have z : ∀ s, T (ev s y) i.succ j.succ = 0 := fun s => by by_contra h; exact hy (far _ _ h)
      rw [z, z, sub_zero, norm_zero, indicator_of_notMem fun h => hy (mem_closedBall_zero_iff.1 h)]
  have v : ∫ y, (Metric.closedBall (0 : Coord 3) A).indicator (fun _ => 3 * A * C) y = (2 * A) ^ 3 * (3 * A * C) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real, Real.volume_pi_closedBall _ hA0, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have n1 := norm_integral_le_of_norm_le (int_ball A (3 * A * C)) (.of_forall b)
  rw [v] at n1
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [Real.norm_eq_abs] at n1
  calc _ ≤ 4 * ((2 * A) ^ 3 * (3 * A * C)) := by linarith
    _ = _ := by ring

end moment

end RH.PairWaves

end

#print axioms RH.PairWaves.einstein_with_source
#print axioms RH.PairWaves.far_field
#print axioms RH.PairWaves.stress_is_moment
#print axioms RH.PairWaves.sent_arrives
#print axioms RH.PairWaves.quadrupole_formula
