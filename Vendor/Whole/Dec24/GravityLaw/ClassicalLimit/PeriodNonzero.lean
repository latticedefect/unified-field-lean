import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PeriodFn
import Mathlib.NumberTheory.ZetaValues

/-!
# The period function of an odd wave is not zero

If the period integral `perR ψ s` vanished on `(0, ∞)`, all the moments `∫₀^∞ t^{s+2k} ∂ₓψ(it) dt` would vanish
(`moments_zero`); they are the values of the wave's completed `L`-function at `s + 2k + 1`, which is nonzero to the right
because its Dirichlet series begins with `1` (`moment_ne_zero`).

* `exists_perW_ne_zero`: `perW ψ s` is nonzero at a point of the disc.

On the proof path: it makes the eigenvalue equation of Mayer's operator a statement about an eigenfunction, so that the wave's
`s` is a zero of the determinant.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology ContDiff
open Complex Set Filter MeasureTheory RH.BilliardBound

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The integrand `t^{s+2k} (1 + x t²)^{−s−k} ∂ₓψ(it)`. -/
def momK (ψ : ℂ → ℂ) (s : ℂ) (k : ℕ) (x t : ℝ) : ℂ :=
  (t : ℂ) ^ (s + 2 * k) * ((1 + x * t ^ 2 : ℝ) : ℂ) ^ (-s - k) * gx ψ t

/-- Its integral. -/
def mom (ψ : ℂ → ℂ) (s : ℂ) (k : ℕ) (x : ℝ) : ℂ := ∫ t in Ioi (0 : ℝ), momK ψ s k x t

theorem norm_momK_le (h : HeckeWave ψ s lam) (k : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    ‖momK ψ s k x t‖ ≤ t ^ (1 / 2 + 2 * k : ℝ) * ‖gx ψ t‖ := by
  have h1 : 1 ≤ 1 + x * t ^ 2 := by nlinarith [mul_nonneg hx (sq_nonneg t)]
  rw [momK, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  have e1 : (s + 2 * k).re = 1 / 2 + 2 * k := by simp [h.half]
  have e2 : (-s - k).re = -(1 / 2) - k := by simp [h.half]
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ?_) (norm_nonneg _)
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])

theorem aesm_momK (h : HeckeWave ψ s lam) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    AEStronglyMeasurable (momK ψ s k x) (volume.restrict (Ioi 0)) := by
  refine (ContinuousOn.mul (ContinuousOn.mul (fun t ht => ?_) (fun t _ => ?_)) (continuousOn_gx h)).aestronglyMeasurable
    measurableSet_Ioi
  · exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 ht)).continuousWithinAt
  · have h1 : 0 < 1 + x * t ^ 2 := by nlinarith [mul_nonneg hx (sq_nonneg t)]
    have h2 : ContinuousAt (fun t : ℝ => ((1 + x * t ^ 2 : ℝ) : ℂ)) t := by fun_prop
    exact (h2.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.2 h1)).continuousWithinAt

/-- The derivative in `x` raises the moment. -/
theorem hasDerivAt_mom (h : HeckeWave ψ s lam) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mom ψ s k) (-(s + k) * mom ψ s (k + 1) x) x := by
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := momK ψ s k) (F' := fun x t => -(s + k) * momK ψ s (k + 1) x t) (x₀ := x) (s := Ioi (0 : ℝ))
    (bound := fun t => ‖s + k‖ * (t ^ (1 / 2 + 2 * (k + 1 : ℕ) : ℝ) * ‖gx ψ t‖)) (Ioi_mem_nhds hx)
    ?_ ?_ ?_ ?_ ((integrable_rpow_gx h _).const_mul _) ?_
  · have h1 := hmain.2
    rw [integral_const_mul] at h1
    exact h1
  · filter_upwards [Ioi_mem_nhds hx] with y hy using aesm_momK h k (le_of_lt hy)
  · exact Integrable.mono' (integrable_rpow_gx h (1 / 2 + 2 * k)) (aesm_momK h k hx.le)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => norm_momK_le h k hx.le ht))
  · exact (aesm_momK h (k + 1) hx.le).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht y hy => ?_)
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_momK_le h (k + 1) (le_of_lt hy) ht) (norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht y hy => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have hy0 : (0 : ℝ) < y := hy
    have h1 : 0 < 1 + y * t ^ 2 := by positivity
    have h2 : HasDerivAt (fun x : ℝ => ((1 + x * t ^ 2 : ℝ) : ℂ)) ((t ^ 2 : ℝ) : ℂ) y := by
      have := (((hasDerivAt_id y).mul_const (t ^ 2)).const_add 1).ofReal_comp
      simpa using! this
    have h3' : HasDerivAt (fun z : ℂ => z ^ (-s - (k : ℂ)))
        ((-s - k) * ((1 + y * t ^ 2 : ℝ) : ℂ) ^ (-s - (k : ℂ) - 1) * 1) ((1 + y * t ^ 2 : ℝ) : ℂ) :=
      (hasDerivAt_id _).cpow_const (Complex.ofReal_mem_slitPlane.2 h1)
    have h3 := (h3'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y h2
    have h4 := (h3.const_mul ((t : ℂ) ^ (s + 2 * k))).mul_const (gx ψ t)
    convert! h4 using 1
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have e1 : (t : ℂ) ^ (s + 2 * ((k + 1 : ℕ) : ℂ)) = (t : ℂ) ^ (s + 2 * k) * (t : ℂ) ^ 2 := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (by exact_mod_cast ht0.ne')]
      congr 1; push_cast; ring
    have e2 : -s - ((k + 1 : ℕ) : ℂ) = -s - k - 1 := by push_cast; ring
    simp only [momK]
    rw [e1, e2]
    push_cast
    ring

/-- `perR a = a^{−2s} mom 0 (1/a²)`. -/
theorem perR_eq_mom (ψ : ℂ → ℂ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    perR ψ s a = ((a ^ 2 : ℝ) : ℂ) ^ (-s) * mom ψ s 0 (a ^ 2)⁻¹ := by
  rw [mom, ← integral_const_mul, perR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have h1 : 0 < a ^ 2 + t ^ 2 := by positivity
  have h2 : a ^ 2 + t ^ 2 = a ^ 2 * (1 + (a ^ 2)⁻¹ * t ^ 2) := by field_simp
  have h3 : 0 < 1 + (a ^ 2)⁻¹ * t ^ 2 := by positivity
  simp only [perK, momK]
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg ht0.le h1.le, h2, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) h3.le, Complex.cpow_neg]
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]
  rw [Complex.cpow_neg]
  field_simp

/-- **If the period integral vanishes on `(0, ∞)`, so do all the moments** `∫ t^{s+2k} ∂ₓψ(it) dt`. -/
theorem moments_zero (h : HeckeWave ψ s lam) (h0 : ∀ a : ℝ, 0 < a → perR ψ s a = 0) (k : ℕ) : mom ψ s k 0 = 0 := by
  have hpos : ∀ k : ℕ, ∀ x : ℝ, 0 < x → mom ψ s k x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have h1 := h0 (√x)⁻¹ (by positivity)
      rw [perR_eq_mom ψ s (by positivity)] at h1
      have h2 : ((((√x)⁻¹ ^ 2 : ℝ) : ℂ)) ^ (-s) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        have : (√x)⁻¹ ^ 2 ≠ 0 := by positivity
        exact fun h3 => this (by exact_mod_cast h3.1)
      have h3 := (mul_eq_zero.1 h1).resolve_left h2
      rwa [inv_pow, Real.sq_sqrt hx.le, inv_inv] at h3
    | succ k ih =>
      intro x hx
      have h1 : mom ψ s k =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hx] with y hy using ih y hy
      have h2 := (hasDerivAt_mom h k hx).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h1)
      have h3 : -(s + k) ≠ 0 := by
        intro h4
        have := congrArg Complex.re h4
        simp [h.half] at this
        linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      exact (mul_eq_zero.1 h2).resolve_left h3
  -- the limit at `x = 0`
  have hlim : Tendsto (mom ψ s k) (𝓝[>] 0) (𝓝 (mom ψ s k 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => t ^ (1 / 2 + 2 * k : ℝ) * ‖gx ψ t‖) ?_ ?_
      (integrable_rpow_gx h _) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using aesm_momK h k (le_of_lt hx)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => norm_momK_le h k (le_of_lt hx) ht)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_)
      have h2 : ContinuousAt (fun x : ℝ => ((1 + x * t ^ 2 : ℝ) : ℂ)) 0 := by fun_prop
      have h3 : ContinuousAt (fun x : ℝ => momK ψ s k x t) 0 := by
        refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const (h2.cpow continuousAt_const ?_)) continuousAt_const
        simp
      exact h3.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (mom ψ s k) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hpos k x hx).symm
  exact tendsto_nhds_unique hlim hz

theorem mom_eq_mellin (ψ : ℂ → ℂ) (s : ℂ) (k : ℕ) : mom ψ s k 0 = mellin (gx ψ) (s + 2 * k + 1) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp [momK]

/-- **The moment at `k = 3` is not zero**: it is the completed `L`-function at `s + 7`, where the Dirichlet series is within
`½` of its first term `1`. -/
theorem moment_ne_zero (h : HeckeWave ψ s lam) : mom ψ s 3 0 ≠ 0 := by
  obtain ⟨C₁, b, hC1, hHR, hb0, -, -, hbn, -, -, hL⟩ := h.lambda
  have hre := h.half
  rw [mom_eq_mellin]
  set w : ℂ := s + 2 * (3 : ℕ) + 1 with hw
  have hwre : w.re = 15 / 2 := by rw [hw]; simp [hre]; norm_num
  rw [hL w (by rw [hwre]; norm_num)]
  have hG : ∀ z : ℂ, 0 < z.re → Complex.Gamma z ≠ 0 := fun z hz => Complex.Gamma_ne_zero_of_re_pos hz
  have hν : (s - 1 / 2).re = 0 := by simp [hre]
  have hB : besselMellin (s - 1 / 2) (w + 1 / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (hG _ ?_)) (hG _ ?_)
    · rw [Ne, Complex.cpow_eq_zero_iff]; simp
    · rw [Complex.div_ofNat_re, Complex.add_re, Complex.add_re, hν, hwre]; norm_num
    · rw [Complex.div_ofNat_re, Complex.sub_re, Complex.add_re, hν, hwre]; norm_num
  have hP : (((2 * Real.pi : ℝ) : ℂ)) ^ (-(w + 1 / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact fun h3 => this (by exact_mod_cast h3.1)
  have hπ : (4 * (Real.pi : ℂ) * I * C₁) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) this) I_ne_zero) hC1
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hπ hP) hB) ?_
  -- the Dirichlet series
  set u : ℂ := w - 1 / 2 with hu
  have hure : u.re = 7 := by rw [hu]; simp [hwre]; norm_num
  have hsum := summable_lseries hb0 hbn (u := u) (by rw [hure]; norm_num)
  have h1 : ∑' n : ℕ, b n * (n : ℂ) ^ (-u) = 1 + ∑' n : ℕ, b (n + 2) * ((n + 2 : ℕ) : ℂ) ^ (-u) := by
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hsum).tsum_eq_zero_add]
    simp only [hb0, hHR.one, zero_mul, zero_add, Nat.cast_one, Complex.one_cpow, mul_one]
  have hbd : ∀ n : ℕ, ‖b (n + 2) * ((n + 2 : ℕ) : ℂ) ^ (-u)‖ ≤ 1 / 4 * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    intro n
    have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hn0 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re, hure,
      Real.rpow_neg hn0.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc ‖b (n + 2)‖ * (((n + 2 : ℕ) : ℝ) ^ 7)⁻¹ ≤ ((n + 2 : ℕ) : ℝ) ^ 3 * (((n + 2 : ℕ) : ℝ) ^ 7)⁻¹ :=
          mul_le_mul_of_nonneg_right (hbn _ (by omega)) (by positivity)
      _ = (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp
      _ ≤ (2 ^ 2)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by gcongr
      _ = _ := by norm_num
  have hz2 := hasSum_zeta_two
  have hz3 : Summable fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := (summable_nat_add_iff 2).2 hz2.summable
  have h2 : ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    have h3 := hz2.summable.sum_add_tsum_nat_add 2
    rw [hz2.tsum_eq] at h3
    simp [Finset.sum_range_succ] at h3 ⊢
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h3 : ‖∑' n : ℕ, b (n + 2) * ((n + 2 : ℕ) : ℂ) ^ (-u)‖ ≤ 1 / 4 := by
    refine (tsum_of_norm_bounded (hz3.mul_left (1 / 4)).hasSum hbd).trans ?_
    rw [tsum_mul_left]
    linarith
  rw [h1]
  intro h4
  have h5 : (1 : ℂ) = -∑' n : ℕ, b (n + 2) * ((n + 2 : ℕ) : ℂ) ^ (-u) := by linear_combination h4
  have h6 := congrArg norm h5
  rw [norm_one, norm_neg] at h6
  linarith

/-- **The period function of an odd wave is not zero**: on the disc `|z − 1| < 3/2` it takes a nonzero value. -/
theorem exists_perW_ne_zero (h : HeckeWave ψ s lam) : ∃ z ∈ Metric.ball (1 : ℂ) (3 / 2), perW ψ s z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : AnalyticOnNhd ℂ (perW ψ s) halfPl := (differentiableOn_perW h).analyticOnNhd isOpen_halfPl
  have hc : IsPreconnected halfPl := (convex_halfSpace_re_gt (-1)).isPreconnected
  have h1m : (1 : ℂ) ∈ halfPl := show (-1 : ℝ) < (1 : ℂ).re by simp
  have h2 : EqOn (perW ψ s) 0 halfPl := by
    refine h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h1m ?_
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 3 / 2)] with z hz using hcon z hz
  refine moment_ne_zero h (moments_zero h (fun a ha => ?_) 3)
  have h3 := perW_ofReal ψ s (x := a - 1) (by linarith)
  rw [sub_add_cancel] at h3
  rw [← h3]
  exact h2 (show (-1 : ℝ) < ((a - 1 : ℝ) : ℂ).re by simpa using ha)

end RH.GravityLaw.ClassicalLimit
