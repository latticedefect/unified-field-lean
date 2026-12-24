import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.GeoSide
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.Calculus.DSlope

/-!
# A kernel for every test function

For an even `g`, four times continuously differentiable and of compact support, `kinv g` is a continuous profile of compact support
with

* `abel_kinv`: `abel (kinv g) = g`;
* `kinv_zero`: `kinv g 0 = −(1/2π) ∫₀^∞ g′(t)/sinh(t/2) dt`;
* `cuspT_kinv`: `cuspT (kinv g) = −½ ∫₀^∞ g′(t) log(2 tanh(t/4)) dt + ½ (γ − ½ log 2) g(0)`.

On the proof path: it lets the trace formula for kernels be read as one for test functions, and writes the area and cusp terms in the
test function.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real
open MeasureTheory Set Filter

/-- The test functions on the side of the lengths. -/
structure GT (g : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  even : ∀ t, g (-t) = g t
  smooth : ContDiff ℝ 4 g
  zero : ∀ t, T ≤ |t| → g t = 0

variable {g : ℝ → ℝ} {T : ℝ}

/-- The length of the horocyclic displacement `w = 4 sinh²(t/2)`. -/
def tw (w : ℝ) : ℝ := 2 * Real.arsinh (√w / 2)

theorem continuous_tw : Continuous tw := continuous_const.mul (Real.continuous_arsinh.comp (Real.continuous_sqrt.div_const 2))

theorem tw_sinh {t : ℝ} (ht : 0 ≤ t) : tw (4 * Real.sinh (t / 2) ^ 2) = t := by
  have h : 0 ≤ Real.sinh (t / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  rw [tw, show 4 * Real.sinh (t / 2) ^ 2 = (2 * Real.sinh (t / 2)) ^ 2 by ring, Real.sqrt_sq (by positivity),
    mul_div_cancel_left₀ _ two_ne_zero, Real.arsinh_sinh]; ring

theorem GT.deriv_zero (h : GT g T) : deriv g 0 = 0 := by
  have h1 : deriv (fun t => g (-t)) 0 = -deriv g (-0) := deriv_comp_neg g 0
  rw [show (fun t => g (-t)) = g from funext h.even, neg_zero] at h1
  linarith

theorem GT.contDiff_deriv (h : GT g T) : ContDiff ℝ 3 (deriv g) :=
  ((contDiff_succ_iff_deriv (n := 3)).1 (by exact_mod_cast h.smooth)).2.2

theorem GT.hasDerivAt (h : GT g T) (t : ℝ) : HasDerivAt g (deriv g t) t :=
  (h.smooth.differentiable (by norm_num) t).hasDerivAt

theorem GT.deriv_out (h : GT g T) {t : ℝ} (ht : T ≤ |t|) : deriv g t = 0 := by
  have h1 : ∀ s : ℝ, T < |s| → deriv g s = 0 := fun s hs => by
    have h2 : g =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with u hu using h.zero u (le_of_lt hu)
    rw [h2.deriv_eq]; simp
  -- by continuity on the boundary
  have hc : Continuous (deriv g) := h.contDiff_deriv.continuous
  have hcl : t ∈ closure {s : ℝ | T < |s|} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    rcases le_total 0 t with h0 | h0
    · refine ⟨t + ε / 2, ?_, by rw [Real.dist_eq]; simp; rw [abs_of_pos (by linarith)]; linarith⟩
      rw [abs_of_nonneg h0] at ht
      show T < |t + ε / 2|
      rw [abs_of_nonneg (by linarith)]; linarith
    · refine ⟨t - ε / 2, ?_, by rw [Real.dist_eq]; simp; rw [abs_of_pos (by linarith)]; linarith⟩
      rw [abs_of_nonpos h0] at ht
      show T < |t - ε / 2|
      rw [abs_of_nonpos (by linarith)]; linarith
  have : IsClosed {s : ℝ | deriv g s = 0} := isClosed_eq hc continuous_const
  exact this.closure_subset_iff.2 (fun s hs => h1 s hs) hcl

/-- `g′(t)/(2 sinh t)` as a continuous function of `w = 4 sinh²(t/2)`, on the whole line. -/
def qg (g : ℝ → ℝ) (w : ℝ) : ℝ := dslope (deriv g) 0 (tw w) / (2 * dslope Real.sinh 0 (tw w))

theorem dslope_sinh_pos (t : ℝ) : 0 < dslope Real.sinh 0 t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [dslope_same]; simp
  · rw [dslope_of_ne _ ht, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
    rcases lt_or_gt_of_ne ht with h | h
    · exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.2 h) h
    · exact div_pos (Real.sinh_pos_iff.2 h) h

theorem GT.continuous_qg (h : GT g T) : Continuous (qg g) := by
  have h1 : Continuous (dslope (deriv g) 0) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨h.contDiff_deriv.continuous.continuousOn, h.contDiff_deriv.differentiable (by norm_num) 0⟩
  have h2 : Continuous (dslope Real.sinh 0) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨Real.continuous_sinh.continuousOn, Real.differentiable_sinh 0⟩
  exact (h1.comp continuous_tw).div (continuous_const.mul (h2.comp continuous_tw)) fun w => (mul_pos two_pos (dslope_sinh_pos _)).ne'

theorem GT.qg_sinh (h : GT g T) {t : ℝ} (ht : 0 < t) : qg g (4 * Real.sinh (t / 2) ^ 2) = deriv g t / (2 * Real.sinh t) := by
  have hs := Real.sinh_pos_iff.2 ht
  rw [qg, tw_sinh ht.le, dslope_of_ne _ ht.ne', dslope_of_ne _ ht.ne', slope_def_field, slope_def_field, h.deriv_zero, Real.sinh_zero,
    sub_zero, sub_zero, sub_zero]
  field_simp

/-- The bound of the support in `w`. -/
def Rg (T : ℝ) : ℝ := 4 * Real.sinh (T / 2) ^ 2

theorem le_tw {T w : ℝ} (hT : 0 < T) (hw : Rg T ≤ w) : T ≤ tw w := by
  have h1 : 0 < Real.sinh (T / 2) := Real.sinh_pos_iff.2 (by linarith)
  have h2 : 2 * Real.sinh (T / 2) ≤ √w := by
    rw [show 2 * Real.sinh (T / 2) = √((2 * Real.sinh (T / 2)) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    unfold Rg at hw; linarith
  have h3 : Real.arsinh (Real.sinh (T / 2)) ≤ Real.arsinh (√w / 2) := Real.arsinh_le_arsinh.2 (by linarith)
  rw [Real.arsinh_sinh] at h3
  unfold tw; linarith

theorem GT.qg_out (h : GT g T) {w : ℝ} (hw : Rg T ≤ w) : qg g w = 0 := by
  have h1 := le_tw h.pos hw
  have h2 : tw w ≠ 0 := by linarith [h.pos] |> ne_of_gt
  rw [qg, dslope_of_ne _ h2, slope_def_field, h.deriv_zero, h.deriv_out (h1.trans (le_abs_self _))]; simp

theorem Rg_pos {T : ℝ} (hT : 0 < T) : 0 < Rg T := by
  have h1 : 0 < Real.sinh (T / 2) := Real.sinh_pos_iff.2 (by linarith)
  unfold Rg; positivity

theorem GT.qg_prf (h : GT g T) : Prf (qg g) (Rg T) := ⟨h.continuous_qg, fun _ hu => h.qg_out hu⟩

/-- **The profile of `g`.** -/
def kinv (g : ℝ → ℝ) (w : ℝ) : ℝ := -(1 / π) * ∫ η : ℝ, qg g (η ^ 2 + max w 0)

theorem GT.kinv_prf (h : GT g T) : Prf (kinv g) (Rg T) := by
  have hk := h.qg_prf
  constructor
  · obtain ⟨M, hM0, hM⟩ := hk.bounded
    refine continuous_const.mul (continuous_of_dominated (bound := fun ξ => (Icc (-(|Rg T| + 1)) (|Rg T| + 1)).indicator (fun _ => M) ξ)
      (fun t => ?_) (fun t => ?_) ?_ ?_)
    · exact (hk.cont.comp (by fun_prop)).aestronglyMeasurable
    · refine ae_of_all _ fun ξ => ?_
      have h0 : 0 ≤ max t 0 := le_max_right _ _
      by_cases h : ξ ∈ Icc (-(|Rg T| + 1)) (|Rg T| + 1)
      · rw [indicator_of_mem h]; exact hM _ (by positivity)
      · rw [indicator_of_notMem h, hk.zero _ ?_, norm_zero]
        have h1 : |Rg T| + 1 < |ξ| := by by_contra hcon; push Not at hcon; exact h (abs_le.1 hcon)
        have h2 : |Rg T| < ξ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (Rg T)]
        linarith [le_abs_self (Rg T)]
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · exact ae_of_all _ fun ξ => hk.cont.comp (by fun_prop)
  · intro u hu
    have h1 : ∀ η : ℝ, qg g (η ^ 2 + max u 0) = 0 := fun η => h.qg_out (by
      have := le_max_left u 0; nlinarith [sq_nonneg η])
    rw [kinv, integral_congr_ae (ae_of_all _ h1), integral_zero, mul_zero]

/-- **The integral over the plane of a function of the distance.** -/
theorem integral_radial (F : ℝ → ℝ) (hF : Integrable (fun p : ℝ × ℝ => F (p.1 ^ 2 + p.2 ^ 2)) (volume.prod volume)) :
    ∫ ξ : ℝ, ∫ η : ℝ, F (ξ ^ 2 + η ^ 2) = π * ∫ ρ in Ioi (0 : ℝ), F ρ := by
  rw [← integral_prod (fun p : ℝ × ℝ => F (p.1 ^ 2 + p.2 ^ 2)) hF, ← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm]
  have h1 : ∀ p : ℝ × ℝ, p.1 • F ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 * F (p.1 ^ 2) * (1 : ℝ) := fun p => by
    rw [polarCoord_symm_apply, smul_eq_mul, mul_one]
    congr 2
    show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  simp_rw [h1]
  rw [polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => r * F (r ^ 2)) (fun _ : ℝ => (1 : ℝ)) (Ioi 0) (Ioo (-π) π)]
  have h2 := integral_comp_rpow_Ioi_of_pos (g := F) (p := 2) two_pos
  have h3 : ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • F (x ^ (2 : ℝ)) = 2 * ∫ r in Ioi (0 : ℝ), r * F (r ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    norm_num; ring
  rw [h3] at h2
  rw [← h2]
  simp [Real.pi_pos.le]
  ring

/-- The antiderivative. -/
theorem GT.hasDerivAt_Q (h : GT g T) {w : ℝ} (hw : 0 < w) : HasDerivAt (fun w => g (tw w)) (qg g w) w := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  set t := tw w with ht
  have hsh : Real.sinh (t / 2) = √w / 2 := by
    rw [ht, tw, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
  have ht0 : 0 < t := by
    have : 0 < Real.sinh (t / 2) := by rw [hsh]; positivity
    linarith [Real.sinh_pos_iff.1 this]
  have hw' : 4 * Real.sinh (t / 2) ^ 2 = w := by rw [hsh, div_pow, Real.sq_sqrt hw.le]; ring
  have hch : √(1 + (√w / 2) ^ 2) = Real.cosh (t / 2) := by
    rw [← hsh, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
  have h1 : HasDerivAt tw (2 * ((√(1 + (√w / 2) ^ 2))⁻¹ * (1 / (2 * √w) / 2))) w :=
    ((Real.hasDerivAt_arsinh _).comp w ((Real.hasDerivAt_sqrt hw.ne').div_const 2)).const_mul 2
  have h2 := (h.hasDerivAt t).comp w h1
  refine h2.congr_deriv ?_
  have h3 := h.qg_sinh ht0
  rw [hw'] at h3
  have hc := Real.cosh_pos (t / 2)
  have h4 : Real.sinh t = 2 * (√w / 2) * Real.cosh (t / 2) := by
    rw [← hsh, ← Real.sinh_two_mul]; congr 1; ring
  rw [h3, hch, h4]
  field_simp

theorem GT.integral_qg (h : GT g T) {w : ℝ} (hw : 0 ≤ w) : ∫ ρ in Ioi w, qg g ρ = -g (tw w) := by
  have hi : IntegrableOn (qg g) (Ioi w) := by
    have hz : ∀ ρ ∈ Ioi w \ Icc w (max w (Rg T)), qg g ρ = 0 := fun ρ hρ => h.qg_out (by
      have h1 : ¬ρ ≤ max w (Rg T) := fun h' => hρ.2 ⟨le_of_lt hρ.1, h'⟩
      push Not at h1
      exact (le_max_right _ _).trans h1.le)
    exact (h.continuous_qg.continuousOn.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi hz
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun w => g (tw w)) (f' := qg g) (a := w) (m := 0)
    ((h.smooth.continuous.comp continuous_tw).continuousWithinAt) (fun x hx => h.hasDerivAt_Q (lt_of_le_of_lt hw hx)) hi ?_
  · rw [h1, zero_sub]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Rg T)] with x hx
    exact (h.zero _ ((le_tw h.pos hx).trans (le_abs_self _))).symm

theorem GT.compact_plane (h : GT g T) (W : ℝ) (hW : 0 ≤ W) :
    Integrable (fun p : ℝ × ℝ => qg g (p.1 ^ 2 + p.2 ^ 2 + W)) (volume.prod volume) := by
  refine Continuous.integrable_of_hasCompactSupport (h.continuous_qg.comp (by fun_prop)) ?_
  refine HasCompactSupport.intro ((isCompact_Icc (a := -(Rg T + 1)) (b := Rg T + 1)).prod (isCompact_Icc (a := -(Rg T + 1)) (b := Rg T + 1)))
    fun p hp => h.qg_out ?_
  have hR := Rg_pos h.pos
  by_contra hcon
  push Not at hcon
  refine hp ⟨abs_le.1 ?_, abs_le.1 ?_⟩ <;> by_contra h1 <;> push Not at h1
  · have : (Rg T + 1) ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; exact pow_lt_pow_left₀ h1 (by linarith) two_ne_zero
    nlinarith [sq_nonneg p.2]
  · have : (Rg T + 1) ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; exact pow_lt_pow_left₀ h1 (by linarith) two_ne_zero
    nlinarith [sq_nonneg p.1]

/-- **Abel's inversion**: `abel (kinv g) = g`. -/
theorem GT.abel_kinv (h : GT g T) (t : ℝ) : abel (kinv g) t = g t := by
  set W := 4 * Real.sinh (t / 2) ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  have h1 : ∀ ξ : ℝ, kinv g (ξ ^ 2 + W) = -(1 / π) * ∫ η : ℝ, qg g (ξ ^ 2 + η ^ 2 + W) := fun ξ => by
    rw [kinv, max_eq_left (by positivity)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun η => by simp only; congr 1; ring)
  rw [abel, integral_congr_ae (ae_of_all _ h1), integral_const_mul, integral_radial (fun x => qg g (x + W)) (h.compact_plane W hW0)]
  have h2 : ∫ ρ in Ioi (0 : ℝ), qg g (ρ + W) = ∫ ρ in Ioi W, qg g ρ := by
    have h3 := (measurePreserving_add_right volume W).setIntegral_preimage_emb (measurableEmbedding_addRight W) (qg g) (Ioi W)
    rw [← h3]
    congr 2
    ext ρ; simp
  have h4 : W = 4 * Real.sinh (|t| / 2) ^ 2 := by
    rw [hW]; rcases abs_choice t with h | h <;> rw [h]
    rw [neg_div, Real.sinh_neg, neg_sq]
  have h5 : g |t| = g t := by rcases abs_choice t with h' | h' <;> rw [h']; exact h.even t
  rw [h2, h.integral_qg hW0, h4, tw_sinh (abs_nonneg t), h5]
  have := Real.pi_pos.ne'
  field_simp

/-! ## The value at `0` -/

/-- The substitution `r = 2 sinh(t/2)`. -/
theorem integral_sub_sinh (F : ℝ → ℝ) : ∫ r in Ioi (0 : ℝ), F r = ∫ t in Ioi (0 : ℝ), Real.cosh (t / 2) * F (2 * Real.sinh (t / 2)) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => 2 * Real.sinh (t / 2)) (Real.cosh (t / 2)) (Ioi 0) t := fun t _ => by
    have h := ((Real.hasDerivAt_sinh _).comp t ((hasDerivAt_id t).div_const 2)).const_mul 2
    exact (h.congr_deriv (by simp; ring)).hasDerivWithinAt
  have hinj : InjOn (fun t => 2 * Real.sinh (t / 2)) (Ioi (0 : ℝ)) := fun a _ b _ hab => by
    have : Real.sinh (a / 2) = Real.sinh (b / 2) := by simpa using hab
    have := Real.sinh_injective this
    linarith
  have himg : (fun t => 2 * Real.sinh (t / 2)) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      have : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.2 (half_pos ht)
      show 0 < 2 * Real.sinh (t / 2); positivity
    · intro hy
      refine ⟨2 * Real.arsinh (y / 2), ?_, ?_⟩
      · show 0 < 2 * Real.arsinh (y / 2)
        have : 0 < Real.arsinh (y / 2) := Real.arsinh_pos_iff.2 (half_pos hy)
        positivity
      · show 2 * Real.sinh (2 * Real.arsinh (y / 2) / 2) = y
        rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]; ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj F
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, abs_of_pos (Real.cosh_pos _)]

theorem half_real {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) : ∫ x, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have h := integral_comp_abs (f := f)
  have e : ∀ x : ℝ, f |x| = f x := fun x => by
    rcases abs_choice x with h | h <;> rw [h]; exact hf x
  simp_rw [e] at h
  exact h

theorem GT.kinv_zero (h : GT g T) : kinv g 0 = -(1 / (2 * π)) * ∫ t in Ioi (0 : ℝ), deriv g t / Real.sinh (t / 2) := by
  have h1 : ∫ η : ℝ, qg g (η ^ 2 + max 0 0) = 2 * ∫ η in Ioi (0 : ℝ), qg g (η ^ 2) := by
    rw [max_self]; simp only [add_zero]
    exact half_real (f := fun η => qg g (η ^ 2)) fun x => by simp only [neg_sq]
  have h2 : ∫ t in Ioi (0 : ℝ), Real.cosh (t / 2) * qg g ((2 * Real.sinh (t / 2)) ^ 2) = 1 / 4 * ∫ t in Ioi (0 : ℝ), deriv g t / Real.sinh (t / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have hs : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.2 (half_pos ht')
    have hc := Real.cosh_pos (t / 2)
    have h4 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by rw [← Real.sinh_two_mul]; congr 1; ring
    rw [show (2 * Real.sinh (t / 2)) ^ 2 = 4 * Real.sinh (t / 2) ^ 2 by ring, h.qg_sinh ht', h4]
    field_simp; ring
  rw [kinv, h1, integral_sub_sinh (fun r => qg g (r ^ 2)), h2]
  have := Real.pi_pos.ne'
  field_simp; ring

/-! ## The averages of the logarithms over a circle -/

theorem circ_int (a : ℂ) : IntervalIntegrable (fun θ => Real.log ‖circleMap 0 1 θ - a‖) volume 0 (2 * π) :=
  circleIntegrable_log_norm_sub_const 1

theorem circ_val (a : ℂ) : ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖circleMap 0 1 θ - a‖ = 2 * π * Real.posLog ‖a‖ := by
  have h := circleAverage_log_norm_sub_const_eq_posLog (a := a)
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
  exact h

theorem circ_norm (θ c : ℝ) : ‖circleMap 0 1 θ - (c : ℂ) * Complex.I‖ ^ 2 = 1 + c ^ 2 - 2 * c * Real.sin θ := by
  have e : circleMap 0 1 θ - (c : ℂ) * Complex.I = ⟨Real.cos θ, Real.sin θ - c⟩ := by
    apply Complex.ext <;> simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [e, Complex.sq_norm, Complex.normSq_mk]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- `log|cos θ|` on the circle. -/
theorem log_cos_circ (θ : ℝ) : Real.log (Real.cos θ) = Real.log ‖circleMap 0 1 θ - (1 : ℝ) * Complex.I‖ +
    Real.log ‖circleMap 0 1 θ - ((-1 : ℝ) : ℂ) * Complex.I‖ - Real.log 2 := by
  have h1 := circ_norm θ 1
  have h2 := circ_norm θ (-1)
  set x := ‖circleMap 0 1 θ - (1 : ℝ) * Complex.I‖
  set y := ‖circleMap 0 1 θ - ((-1 : ℝ) : ℂ) * Complex.I‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hsc := Real.sin_sq_add_cos_sq θ
  have hs1 := Real.sin_le_one θ
  have hs2 := Real.neg_one_le_sin θ
  by_cases hx0 : x = 0
  · rw [hx0] at h1 ⊢
    have h3 : Real.sin θ = 1 := by nlinarith
    have h4 : Real.cos θ = 0 := by rw [h3] at hsc; nlinarith
    have h5 : y = 2 := by
      rw [h3] at h2
      nlinarith
    rw [h4, h5, Real.log_zero]; ring
  by_cases hy0 : y = 0
  · rw [hy0] at h2 ⊢
    have h3 : Real.sin θ = -1 := by nlinarith
    have h4 : Real.cos θ = 0 := by rw [h3] at hsc; nlinarith
    have h5 : x = 2 := by
      rw [h3] at h1
      nlinarith
    rw [h4, h5, Real.log_zero]; ring
  rw [← Real.log_mul hx0 hy0, ← Real.log_div (mul_ne_zero hx0 hy0) two_ne_zero, ← Real.log_abs]
  congr 1
  have h6 : (x * y / 2) ^ 2 = Real.cos θ ^ 2 := by
    rw [div_pow, mul_pow, h1, h2]; nlinarith
  rw [← abs_of_nonneg (by positivity : 0 ≤ x * y / 2)]
  exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 h6).symm

theorem int_log_cos : IntervalIntegrable (fun θ => Real.log (Real.cos θ)) volume 0 (2 * π) ∧
    ∫ θ in (0 : ℝ)..(2 * π), Real.log (Real.cos θ) = -(2 * π * Real.log 2) := by
  refine ⟨intervalIntegrable_log_cos, ?_⟩
  simp_rw [log_cos_circ]
  have i1 := circ_int ((1 : ℝ) * Complex.I)
  have i2 := circ_int (((-1 : ℝ) : ℂ) * Complex.I)
  rw [intervalIntegral.integral_sub (i1.add i2) intervalIntegrable_const, intervalIntegral.integral_add i1 i2, circ_val, circ_val]
  simp [Real.posLog]

/-- `log(1 + a² cos² θ)` on the circle. -/
theorem int_log_quad {a : ℝ} (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..(2 * π), hl (a * Real.cos θ) = 2 * π * Real.log ((1 + √(1 + a ^ 2)) / 2) := by
  set A := √(1 + a ^ 2) with hA
  have hA2 : A ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hA1 : 1 < A := by
    have h0 : 0 ≤ A := Real.sqrt_nonneg _
    nlinarith [pow_pos ha 2]
  have hAm : 0 < A - 1 := by linarith
  set c := √((A + 1) / (A - 1)) with hc
  have hc2 : c ^ 2 = (A + 1) / (A - 1) := Real.sq_sqrt (by positivity)
  have hc1 : 1 < c := by
    have h1 : 1 < c ^ 2 := by rw [hc2, one_lt_div hAm]; linarith
    have h0 : 0 ≤ c := Real.sqrt_nonneg _
    nlinarith
  have hc0 : 0 < c := by linarith
  have hnorm : ∀ θ, hl (a * Real.cos θ) = Real.log ((1 + A) / 2) - 2 * Real.log c + (Real.log ‖circleMap 0 1 θ - (c : ℂ) * Complex.I‖ +
      Real.log ‖circleMap 0 1 θ - ((-c : ℝ) : ℂ) * Complex.I‖) := fun θ => by
    have h1 := circ_norm θ c
    have h2 := circ_norm θ (-c)
    set x := ‖circleMap 0 1 θ - (c : ℂ) * Complex.I‖
    set y := ‖circleMap 0 1 θ - ((-c : ℝ) : ℂ) * Complex.I‖
    have hs1 := Real.sin_le_one θ
    have hs2 := Real.neg_one_le_sin θ
    have hx : 0 < x := lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at h1; nlinarith
    have hy : 0 < y := lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at h2; nlinarith
    have h3 : 1 + (a * Real.cos θ) ^ 2 = ((1 + A) / 2 / c ^ 2 * (x * y)) ^ 2 := by
      have h4 : (x * y) ^ 2 = (1 + c ^ 2) ^ 2 - 4 * c ^ 2 * Real.sin θ ^ 2 := by rw [mul_pow, h1, h2]; ring
      have h5 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [mul_pow ((1 + A) / 2 / c ^ 2), h4, h5, hc2, mul_pow, show a ^ 2 = A ^ 2 - 1 by rw [hA2]; ring]
      field_simp; ring
    rw [hl, h3, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_mul hx.ne' hy.ne']
    push_cast; ring
  simp_rw [hnorm]
  have i1 := circ_int ((c : ℂ) * Complex.I)
  have i2 := circ_int (((-c : ℝ) : ℂ) * Complex.I)
  rw [intervalIntegral.integral_add intervalIntegrable_const (i1.add i2), intervalIntegral.integral_add i1 i2, circ_val, circ_val]
  have e1 : ‖(c : ℂ) * Complex.I‖ = c := by rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hc0]
  have e2 : ‖((-c : ℝ) : ℂ) * Complex.I‖ = c := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hc0]
  rw [e1, e2, Real.posLog_eq_log (by rw [abs_of_pos hc0]; exact hc1.le)]
  simp
  ring

/-! ## The cusp term -/

/-- `log ξ − ½ log(1 + ξ²/4)`. -/
def Lam0 (ξ : ℝ) : ℝ := Real.log ξ - hl (ξ / 2)

theorem hl_neg (t : ℝ) : hl (-t) = hl t := by unfold hl; rw [neg_sq]

theorem hl_mono {a b : ℝ} (h : |a| ≤ |b|) : hl a ≤ hl b := by
  unfold hl
  have : a ^ 2 ≤ b ^ 2 := sq_le_sq.2 h
  have := Real.log_le_log (by positivity : (0 : ℝ) < 1 + a ^ 2) (by linarith : 1 + a ^ 2 ≤ 1 + b ^ 2)
  linarith

theorem measurable_Lam0 : Measurable Lam0 := Real.measurable_log.sub (measurable_hl.comp (measurable_id.div_const 2))

/-- The average of `Lam0` over a circle. -/
theorem int_Lam0 {r : ℝ} (hr : 0 < r) : ∫ θ in Ioo (-π) π, Lam0 (r * Real.cos θ) = 2 * π * Real.log (r / (1 + √(1 + (r / 2) ^ 2))) := by
  have hp := Real.pi_pos
  have hper : Function.Periodic (fun θ => Lam0 (r * Real.cos θ)) (2 * π) := fun θ => by simp only [Real.cos_add_two_pi]
  have h1 : ∫ θ in Ioo (-π) π, Lam0 (r * Real.cos θ) = ∫ θ in (0 : ℝ)..(2 * π), Lam0 (r * Real.cos θ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have := hper.intervalIntegral_add_eq (-π) 0
    rw [zero_add, show -π + 2 * π = π by ring] at this
    exact this
  have hcz : ∀ᵐ θ : ℝ, Real.cos θ ≠ 0 := by
    have hc : {θ : ℝ | Real.cos θ = 0}.Countable := by
      refine (countable_range fun k : ℤ => (2 * (k : ℝ) + 1) * π / 2).mono fun θ hθ => ?_
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hθ
      exact ⟨k, hk.symm⟩
    rw [ae_iff]; simpa using hc.measure_zero volume
  have h2 : ∫ θ in (0 : ℝ)..(2 * π), Lam0 (r * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(2 * π), (Real.log r + Real.log (Real.cos θ) - hl (r / 2 * Real.cos θ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hcz] with θ hθ _
    rw [Lam0, Real.log_mul hr.ne' hθ]; congr 2; ring
  have i1 : IntervalIntegrable (fun θ => hl (r / 2 * Real.cos θ)) volume 0 (2 * π) :=
    (continuous_hl.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have hA : 0 < 1 + √(1 + (r / 2) ^ 2) := by positivity
  rw [h1, h2, intervalIntegral.integral_sub (intervalIntegrable_const.add int_log_cos.1) i1,
    intervalIntegral.integral_add intervalIntegrable_const int_log_cos.1, int_log_cos.2, int_log_quad (half_pos hr),
    Real.log_div hr.ne' hA.ne', Real.log_div hA.ne' two_ne_zero]
  simp
  ring

theorem GT.cusp_plane (h : GT g T) : ∫ ξ : ℝ, kinv g (ξ ^ 2) * Lam0 ξ =
    -2 * ∫ r in Ioi (0 : ℝ), r * qg g (r ^ 2) * Real.log (r / (1 + √(1 + (r / 2) ^ 2))) := by
  have hR := Rg_pos h.pos
  obtain ⟨M, hM0, hM⟩ := h.qg_prf.bounded
  set L := Rg T + 1 with hL
  have hL0 : 0 < L := by linarith
  have hout : ∀ x y : ℝ, L < |x| → qg g (x ^ 2 + y ^ 2) = 0 := fun x y hx => h.qg_out (by
    have : L ^ 2 < x ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hx hL0.le two_ne_zero
    nlinarith [sq_nonneg y])
  -- the logarithm on an interval
  have hlogI : ∀ a : ℝ, 0 ≤ a → IntegrableOn Lam0 (Icc (-a) a) := fun a ha => by
    have h1 : IntervalIntegrable Real.log volume (-a) a := intervalIntegral.intervalIntegrable_log'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h1
    exact h1.sub ((continuous_hl.comp (continuous_id.div_const 2)).continuousOn.integrableOn_compact isCompact_Icc)
  -- the double integral
  set Ψ : ℝ × ℝ → ℝ := fun p => qg g (p.1 ^ 2 + p.2 ^ 2) * Lam0 p.1 with hΨ
  have hΨm : Measurable Ψ := (h.continuous_qg.comp (by fun_prop)).measurable.mul (measurable_Lam0.comp measurable_fst)
  have hΨi : Integrable Ψ (volume.prod volume) := by
    have hb1 : Integrable ((Icc (-L) L).indicator Lam0) := (integrable_indicator_iff measurableSet_Icc).2 (hlogI L hL0.le)
    have hb2 : Integrable ((Icc (-L) L).indicator fun _ : ℝ => (1 : ℝ)) := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    refine Integrable.mono' ((hb1.norm.mul_prod hb2).const_mul M) hΨm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases h1 : p.1 ∈ Icc (-L) L
    · by_cases h2 : p.2 ∈ Icc (-L) L
      · rw [indicator_of_mem h1, indicator_of_mem h2, hΨ, mul_one, norm_mul]
        exact mul_le_mul_of_nonneg_right (hM _ (by positivity)) (norm_nonneg _)
      · have h3 : L < |p.2| := by by_contra hcon; push Not at hcon; exact h2 (abs_le.1 hcon)
        have h4 : Ψ p = 0 := by simp only [hΨ]; rw [add_comm, hout _ _ h3, zero_mul]
        rw [h4, norm_zero]
        exact mul_nonneg hM0 (mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
    · have h3 : L < |p.1| := by by_contra hcon; push Not at hcon; exact h1 (abs_le.1 hcon)
      have h4 : Ψ p = 0 := by simp only [hΨ]; rw [hout _ _ h3, zero_mul]
      rw [h4, norm_zero]
      exact mul_nonneg hM0 (mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
  have h1 : ∫ ξ : ℝ, kinv g (ξ ^ 2) * Lam0 ξ = -(1 / π) * ∫ ξ : ℝ, ∫ η : ℝ, Ψ (ξ, η) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hΨ]
    rw [integral_mul_const, kinv, max_eq_left (sq_nonneg ξ), mul_assoc]
    congr 2
    exact integral_congr_ae (ae_of_all _ fun η => by simp only; rw [add_comm])
  rw [h1, ← integral_prod _ hΨi, ← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm]
  -- polar coordinates
  set Θ : ℝ × ℝ → ℝ := fun p => p.1 * qg g (p.1 ^ 2) * Lam0 (p.1 * Real.cos p.2) with hΘ
  have h2 : ∀ p : ℝ × ℝ, p.1 • Ψ (polarCoord.symm p) = Θ p := fun p => by
    rw [polarCoord_symm_apply, smul_eq_mul]
    simp only [hΨ, hΘ]
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 by nlinarith [Real.sin_sq_add_cos_sq p.2], mul_assoc]
  simp_rw [h2]
  have hΘm : Measurable Θ := by
    refine Measurable.mul (measurable_fst.mul (h.continuous_qg.comp (by fun_prop)).measurable) (measurable_Lam0.comp ?_)
    exact measurable_fst.mul (Real.measurable_cos.comp measurable_snd)
  have hΘi : IntegrableOn Θ (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hp := Real.pi_pos
    set c := hl (L / 2)
    have hc0 : 0 ≤ c := hl_nonneg _
    have k1 : IntegrableOn (fun r => |Real.log r| + c) (Ioc 0 L) := by
      have h : IntervalIntegrable Real.log volume 0 L := intervalIntegral.intervalIntegrable_log'
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hL0.le).1 h).abs).add (integrableOn_const (by simp))
    have k2 : IntegrableOn (fun θ => |Real.log (Real.cos θ)|) (Ioo (-π) π) := by
      have h : IntervalIntegrable (Real.log ∘ Real.cos) volume (-π) π := intervalIntegrable_log_cos
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 h).abs
    have k3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 L) := integrableOn_const (by simp)
    have k4 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) := integrableOn_const (by simp)
    have k5 : IntegrableOn (fun p : ℝ × ℝ => L * M * ((|Real.log p.1| + c) * 1 + 1 * |Real.log (Real.cos p.2)|)) (Ioc 0 L ×ˢ Ioo (-π) π) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact ((k1.mul_prod k4).add (k3.mul_prod k2)).const_mul _
    have k6 : IntegrableOn Θ (Ioc 0 L ×ˢ Ioo (-π) π) (volume.prod volume) := by
      refine Integrable.mono' k5 hΘm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
      obtain ⟨⟨h3, h4⟩, -⟩ := hp
      have h5 : |Lam0 (p.1 * Real.cos p.2)| ≤ |Real.log p.1| + c + |Real.log (Real.cos p.2)| := by
        have h6 : hl (p.1 * Real.cos p.2 / 2) ≤ c := hl_mono (by
          rw [abs_div, abs_mul, abs_of_pos h3, abs_two, abs_of_pos (by positivity : 0 < L / 2)]
          have := Real.abs_cos_le_one p.2
          have := mul_le_mul h4 this (abs_nonneg _) hL0.le
          linarith)
        have h7 := hl_nonneg (p.1 * Real.cos p.2 / 2)
        have h8 : |Real.log (p.1 * Real.cos p.2)| ≤ |Real.log p.1| + |Real.log (Real.cos p.2)| := by
          by_cases hcos : Real.cos p.2 = 0
          · rw [hcos]; simp
          · rw [Real.log_mul h3.ne' hcos]; exact abs_add_le _ _
        rw [Lam0]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h7]; linarith
      simp only [hΘ]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3, mul_one, one_mul]
      have := hM (p.1 ^ 2) (sq_nonneg _)
      gcongr
    refine k6.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have h3 : L < p.1 := by
      by_contra hcon; push Not at hcon
      exact hp.2 ⟨⟨hp.1.1, hcon⟩, hp.1.2⟩
    have h4 := hout p.1 0 (by rw [abs_of_pos (by linarith)]; exact h3)
    simp only [hΘ]
    rw [show p.1 ^ 2 = p.1 ^ 2 + 0 ^ 2 by ring, h4]; ring
  rw [polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hΘi]
  have h3 : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, Θ (r, θ) = 2 * π * (r * qg g (r ^ 2) * Real.log (r / (1 + √(1 + (r / 2) ^ 2)))) := fun r hr => by
    simp only [hΘ]
    rw [integral_const_mul, int_Lam0 hr]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_const_mul]
  have := Real.pi_pos.ne'
  field_simp

/-- **The cusp term in the test function.** -/
theorem GT.cuspT_kinv (h : GT g T) : cuspT (kinv g) = -(1 / 2) * (∫ t in Ioi (0 : ℝ), deriv g t * Real.log (2 * Real.tanh (t / 4))) +
    (Real.eulerMascheroniConstant - Real.log 2 / 2) * g 0 / 2 := by
  have hk := h.kinv_prf
  have hik : Integrable fun ξ : ℝ => kinv g (ξ ^ 2) := by simpa using hk.integrable_sq 0 one_pos
  have hiL : IntegrableOn (fun ξ => kinv g (ξ ^ 2) * Lam0 ξ) (Ioi 0) := by
    have h1 := hk.integrable_log 1
    have h2 : Integrable fun ξ : ℝ => kinv g (ξ ^ 2) * hl (ξ / 2) := by
      refine Continuous.integrable_of_hasCompactSupport ((hk.cont.comp (continuous_pow 2)).mul (continuous_hl.comp (continuous_id.div_const 2))) ?_
      refine HasCompactSupport.intro (isCompact_Icc (a := -(|Rg T| + 1)) (b := |Rg T| + 1)) fun t ht => ?_
      have h2 : |Rg T| + 1 < |t| := by by_contra hcon; push Not at hcon; exact ht (abs_le.1 hcon)
      have h3 : |Rg T| < t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (Rg T)]
      show kinv g (t ^ 2) * hl (t / 2) = 0
      rw [hk.zero _ (by linarith [le_abs_self (Rg T)]), zero_mul]
    have h3 : IntegrableOn (fun ξ => kinv g (ξ ^ 2) * Real.log ξ) (Ioi 0) := by
      refine Integrable.mono' h1 ((hk.cont.comp (continuous_pow 2)).measurable.mul Real.measurable_log).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (h3.sub h2.integrableOn).congr (ae_of_all _ fun ξ => ?_)
    simp only [Lam0, Pi.sub_apply]; ring
  have hg0 : ∫ ξ in Ioi (0 : ℝ), kinv g (ξ ^ 2) = g 0 / 2 := by
    have h1 := h.abel_kinv 0
    rw [abel] at h1
    simp only [zero_div, Real.sinh_zero] at h1
    norm_num at h1
    rw [half_real (f := fun ξ => kinv g (ξ ^ 2)) fun x => by simp only [neg_sq]] at h1
    linarith
  have h1 : cuspT (kinv g) = (∫ ξ in Ioi (0 : ℝ), kinv g (ξ ^ 2) * Lam0 ξ) + (Real.eulerMascheroniConstant - Real.log 2 / 2) * (g 0 / 2) := by
    rw [cuspT, ← hg0, ← integral_const_mul, ← integral_add hiL (hik.integrableOn.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun ξ => by simp only [Lam, Lam0]; ring)
  have h2 : ∫ ξ : ℝ, kinv g (ξ ^ 2) * Lam0 ξ = 2 * ∫ ξ in Ioi (0 : ℝ), kinv g (ξ ^ 2) * Lam0 ξ :=
    half_real (f := fun ξ => kinv g (ξ ^ 2) * Lam0 ξ) fun x => by simp only [neg_sq, Lam0, Real.log_neg_eq_log, neg_div, hl_neg]
  have h3 := h.cusp_plane
  rw [h2, integral_sub_sinh (fun r => r * qg g (r ^ 2) * Real.log (r / (1 + √(1 + (r / 2) ^ 2))))] at h3
  have h4 : ∫ t in Ioi (0 : ℝ), Real.cosh (t / 2) * (2 * Real.sinh (t / 2) * qg g ((2 * Real.sinh (t / 2)) ^ 2) *
      Real.log (2 * Real.sinh (t / 2) / (1 + √(1 + (2 * Real.sinh (t / 2) / 2) ^ 2)))) =
      1 / 2 * ∫ t in Ioi (0 : ℝ), deriv g t * Real.log (2 * Real.tanh (t / 4)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have hs : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.2 (half_pos ht')
    have hc := Real.cosh_pos (t / 2)
    have h4 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by rw [← Real.sinh_two_mul]; congr 1; ring
    have h5 : 2 * Real.sinh (t / 2) / (1 + √(1 + (2 * Real.sinh (t / 2) / 2) ^ 2)) = 2 * Real.tanh (t / 4) := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, ← Real.cosh_sq', Real.sqrt_sq hc.le, show t / 2 = 2 * (t / 4) by ring, Real.sinh_two_mul,
        Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
      have hc4 := Real.cosh_pos (t / 4)
      have e : 1 + (Real.cosh (t / 4) ^ 2 + Real.sinh (t / 4) ^ 2) = 2 * Real.cosh (t / 4) ^ 2 := by
        have := Real.cosh_sq (t / 4); linarith
      rw [e]; field_simp
    rw [h5, show (2 * Real.sinh (t / 2)) ^ 2 = 4 * Real.sinh (t / 2) ^ 2 by ring, h.qg_sinh ht', h4]
    field_simp
  rw [h4] at h3
  rw [h1]; linarith

end RH.GravityLaw.ClassicalLimit
