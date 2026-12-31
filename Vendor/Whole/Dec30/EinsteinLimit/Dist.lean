import Vendor.Whole.Dec30.EinsteinLimit.Defs
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The squared distance is smooth, also on the diagonal, and its gradient is the logarithm map

* `coshSq s = ∑ s^k/(2k)!`, a smooth function with `coshSq (x²) = cosh x` and a positive derivative at every `s ≥ 0`; `d(z, w)²` is its inverse at `cosh d(z, w)`.
* **`contDiffOn_sqd_all`**: the squared distance is of every class `Cⁿ` on pairs of points of the half plane (`contDiffOn_sqd` has `C¹`).
* **`rho_lip`**: the factor `x/sinh x` as a function of `cosh x` has the Lipschitz constant `1` on `[1, ∞)`.
* **`grad_log`**: `−½ y (y ∂_x + i y ∂_y) d(z, w)² = (x/sinh x) (δ + i δ²/(2 Im w))` with `δ = w − z`: the vector at `z` that points to `w`.
* `taylor_three`: the third-order remainder of a `C³` function, uniformly on a compact set. `contDiffOn_cpl`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open scoped Topology ContDiff

/-! ## 1. `cosh` as a function of the square -/

/-- `∑ s^k/(2k)!`. -/
def coshSq : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) fun k => (((2 * k).factorial : ℝ))⁻¹

theorem coshSq_sq (x : ℝ) : coshSq (x ^ 2) = Real.cosh x := by
  rw [coshSq, FormalMultilinearSeries.ofScalars_sum_eq, Real.cosh_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [smul_eq_mul, ← pow_mul, div_eq_inv_mul]

theorem analyticAt_coshSq (s : ℝ) : AnalyticAt ℝ coshSq s := by
  have hr : (FormalMultilinearSeries.ofScalars ℝ fun k => (((2 * k).factorial : ℝ))⁻¹).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _ (Eventually.of_forall fun n => by positivity) ?_
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), show 2 * n.succ = (2 * n + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have h2 : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h := FormalMultilinearSeries.hasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℝ fun k => (((2 * k).factorial : ℝ))⁻¹) (by rw [hr]; exact ENNReal.zero_lt_top)
  exact h.analyticAt_of_mem (by rw [hr]; simp)

theorem contDiff_coshSq {n : WithTop ℕ∞} : ContDiff ℝ n coshSq := contDiff_iff_contDiffAt.2 fun s => (analyticAt_coshSq s).contDiffAt

theorem differentiable_coshSq : Differentiable ℝ coshSq := (contDiff_coshSq (n := 1)).differentiable one_ne_zero

theorem deriv_coshSq_mul (x : ℝ) : deriv coshSq (x ^ 2) * (2 * x) = Real.sinh x := by
  have h1 : HasDerivAt (fun x => coshSq (x ^ 2)) (deriv coshSq (x ^ 2) * (2 * x)) x := by
    exact ((differentiable_coshSq (x ^ 2)).hasDerivAt.comp x (hasDerivAt_pow 2 x)).congr_deriv (by push_cast; ring)
  rw [funext coshSq_sq] at h1
  exact h1.unique (Real.hasDerivAt_cosh x)

theorem deriv_coshSq_zero : deriv coshSq 0 = 1 / 2 := by
  have h1 : Tendsto (fun x : ℝ => deriv coshSq (x ^ 2)) (𝓝[≠] 0) (𝓝 (deriv coshSq 0)) := by
    have h2 : Continuous fun x : ℝ => deriv coshSq (x ^ 2) := ((contDiff_coshSq (n := 1)).continuous_deriv le_rfl).comp (continuous_pow 2)
    have := h2.tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun x : ℝ => (1 / 2) * dslope Real.sinh 0 x) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have := (continuous_dslope_sinh.tendsto 0).const_mul (1 / 2 : ℝ)
    rw [dslope_same, Real.deriv_sinh, Real.cosh_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h3
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : x ≠ 0 := hx
  rw [dslope_of_ne _ hx, slope_def_field, Real.sinh_zero, ← deriv_coshSq_mul x]
  field_simp
  ring

theorem deriv_coshSq_pos {s : ℝ} (hs : 0 ≤ s) : 0 < deriv coshSq s := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, deriv_coshSq_zero]; norm_num
  · have h1 := deriv_coshSq_mul (√s)
    rw [Real.sq_sqrt hs] at h1
    have h2 := Real.sqrt_pos.2 h
    have h3 : 0 < Real.sinh (√s) := Real.sinh_pos_iff.2 h2
    rw [← h1] at h3
    exact pos_of_mul_pos_left h3 (by positivity)

/-- **`arcosh²` is the restriction to `[1, ∞)` of a smooth function**, near every point of `[1, ∞)`. -/
theorem exists_smooth_sq_arcosh {n : WithTop ℕ∞} (hn : n ≠ 0) {c : ℝ} (hc : 1 ≤ c) :
    ∃ G : ℝ → ℝ, ContDiffAt ℝ n G c ∧ ∀ᶠ x in 𝓝 c, 1 ≤ x → Real.arcosh x ^ 2 = G x := by
  set s := Real.arcosh c ^ 2 with hs
  have hv : coshSq s = c := by rw [hs, coshSq_sq, Real.cosh_arcosh hc]
  have hd : deriv coshSq s ≠ 0 := (deriv_coshSq_pos (sq_nonneg _)).ne'
  have hf : ContDiffAt ℝ n coshSq s := contDiff_coshSq.contDiffAt
  have hf' : HasFDerivAt coshSq ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) s := by
    refine (differentiable_coshSq s).hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext; simp
  refine ⟨hf.localInverse hf' hn, hv ▸ hf.to_localInverse hf' hn, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 s, hf.localInverse hf' hn (coshSq y) = y := (hf.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  have h2 : Tendsto (fun x => Real.arcosh x ^ 2) (𝓝[≥] c) (𝓝 s) :=
    ((Real.continuousOn_arcosh c hc).pow 2).mono_left (nhdsWithin_mono _ (Ici_subset_Ici.2 hc))
  have h3 : Tendsto (fun x => Real.arcosh x ^ 2) (𝓝[Ici 1] c) (𝓝 s) := (Real.continuousOn_arcosh c hc).pow 2
  have h4 := eventually_nhdsWithin_iff.1 (h3.eventually h1)
  filter_upwards [h4] with x hx hx1
  have := hx hx1
  rw [coshSq_sq, Real.cosh_arcosh hx1] at this
  exact this.symm

theorem contDiffOn_cc_all {n : WithTop ℕ∞} : ContDiffOn ℝ n cc upp := by
  have r1 : ContDiff ℝ n fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have r2 : ContDiff ℝ n fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have i1 : ContDiff ℝ n fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have i2 : ContDiff ℝ n fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine contDiffOn_const.add (ContDiffOn.div (((r1.sub r2).pow 2).add ((i1.sub i2).pow 2)).contDiffOn ((contDiff_const.mul i1).mul i2).contDiffOn fun p hp => ?_)
  have := hp.1
  have := hp.2
  positivity

/-- **The squared distance is smooth on pairs of points of the half plane**, the diagonal included. -/
theorem contDiffOn_sqd_all {n : WithTop ℕ∞} (hn : n ≠ 0) : ContDiffOn ℝ n sqd upp := fun p hp => by
  obtain ⟨G, h1, h2⟩ := exists_smooth_sq_arcosh hn (one_le_cc hp)
  have hcc : ContDiffAt ℝ n cc p := contDiffOn_cc_all.contDiffAt (isOpen_upp.mem_nhds hp)
  have h3 : sqd =ᶠ[𝓝 p] G ∘ cc := by
    filter_upwards [hcc.continuousAt.eventually h2, isOpen_upp.mem_nhds hp] with q a b
    exact a (one_le_cc b)
  exact ((h1.comp p hcc).congr_of_eventuallyEq h3).contDiffWithinAt

/-! ## 2. The factor `x/sinh x` -/

/-- `0 ≤ x cosh x − sinh x ≤ sinh³ x` for `x ≥ 0`. -/
theorem cosh_sinh_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * Real.cosh x - Real.sinh x ∧ x * Real.cosh x - Real.sinh x ≤ Real.sinh x ^ 3 := by
  have d1 : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x =>
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp)
  have d2 : ∀ x : ℝ, HasDerivAt (fun x => Real.sinh x ^ 3 - (x * Real.cosh x - Real.sinh x)) (3 * Real.sinh x ^ 2 * Real.cosh x - x * Real.sinh x) x := fun x =>
    (((Real.hasDerivAt_sinh x).pow 3).sub (d1 x)).congr_deriv (by push_cast; ring)
  have m1 : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (d1 x).continuousAt.continuousWithinAt) (fun x _ => (d1 x).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [(d1 x).deriv]
        rw [interior_Ici] at hx
        exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have m2 : MonotoneOn (fun x => Real.sinh x ^ 3 - (x * Real.cosh x - Real.sinh x)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (d2 x).continuousAt.continuousWithinAt) (fun x _ => (d2 x).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [(d2 x).deriv]
        rw [interior_Ici] at hx
        have h0 : 0 ≤ x := le_of_lt hx
        have h1 : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 h0
        have h2 := Real.one_le_cosh x
        have h3 : 0 ≤ Real.sinh x := h0.trans h1
        nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.sinh x))]
  have a := m1 self_mem_Ici (mem_Ici.2 hx) hx
  have b := m2 self_mem_Ici (mem_Ici.2 hx) hx
  simp only [Real.sinh_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at a b
  exact ⟨a, by linarith⟩

theorem hasDerivAt_rho {c : ℝ} (hc : 1 < c) : ∃ d : ℝ, HasDerivAt rho d c ∧ |d| ≤ 1 := by
  set x := Real.arcosh c with hx
  have hx0 : 0 < x := Real.arcosh_pos hc
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx0
  have hch : Real.cosh x = c := Real.cosh_arcosh hc.le
  have hsq : √(c ^ 2 - 1) = Real.sinh x := (Real.sinh_arcosh hc.le).symm
  have h1 : HasDerivAt (fun y => y / Real.sinh y) ((Real.sinh x - x * Real.cosh x) / Real.sinh x ^ 2) x :=
    ((hasDerivAt_id x).div (Real.hasDerivAt_sinh x) hs.ne').congr_deriv (by simp)
  have h2 : HasDerivAt Real.arcosh (Real.sinh x)⁻¹ c := by
    have := Real.hasDerivAt_arcosh hc
    rwa [hsq] at this
  have h3 := h1.comp c h2
  refine ⟨_, h3.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_Ioi.mem_nhds hc] with y hy
    have hy : 1 < y := hy
    have hy0 : Real.sinh (Real.arcosh y) ≠ 0 := (Real.sinh_pos_iff.2 (Real.arcosh_pos hy)).ne'
    have := rho_mul hy.le
    rw [← Real.sinh_arcosh hy.le] at this
    exact eq_div_of_mul_eq hy0 this
  · obtain ⟨a, b⟩ := cosh_sinh_bounds hx0.le
    rw [show (Real.sinh x - x * Real.cosh x) / Real.sinh x ^ 2 * (Real.sinh x)⁻¹ = -((x * Real.cosh x - Real.sinh x) / Real.sinh x ^ 3) by
      field_simp; ring, abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact b

/-- **The factor `x/sinh x`, as a function of `cosh x`, has the Lipschitz constant `1`.** -/
theorem rho_lip {c c' : ℝ} (hc : 1 ≤ c) (hc' : 1 ≤ c') : |rho c - rho c'| ≤ |c - c'| := by
  have hd : DifferentiableOn ℝ rho (interior (Ici 1)) := fun x hx => by
    rw [interior_Ici] at hx
    obtain ⟨d, h, -⟩ := hasDerivAt_rho hx
    exact h.differentiableAt.differentiableWithinAt
  have hb : ∀ x ∈ interior (Ici (1 : ℝ)), |deriv rho x| ≤ 1 := fun x hx => by
    rw [interior_Ici] at hx
    obtain ⟨d, h, h'⟩ := hasDerivAt_rho hx
    rwa [h.deriv]
  have key : ∀ x y : ℝ, 1 ≤ x → x ≤ y → |rho y - rho x| ≤ y - x := fun x y hx hxy => by
    have a := (convex_Ici (1 : ℝ)).image_sub_le_mul_sub_of_deriv_le continuousOn_rho hd (C := 1) (fun x hx => (abs_le.1 (hb x hx)).2) x hx y (hx.trans hxy) hxy
    have b := (convex_Ici (1 : ℝ)).mul_sub_le_image_sub_of_le_deriv continuousOn_rho hd (C := -1) (fun x hx => (abs_le.1 (hb x hx)).1) x hx y (hx.trans hxy) hxy
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total c c' with h | h
  · rw [abs_sub_comm, abs_sub_comm c c', abs_of_nonneg (sub_nonneg.2 h)]; exact key c c' hc h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key c' c hc' h

/-! ## 3. The gradient is the logarithm map -/

/-- **The hyperbolic gradient of `d(z, w)²` in `z` points away from `w`**: with `δ = w − z` it is `−2 (x/sinh x)(δ + i δ²/(2 Im w))`, `x = d(z, w)`. -/
theorem grad_log (z w : ℍ) : ((gx z w : ℂ) + Complex.I * (gy z w : ℂ)) * (z.im : ℂ) =
    -2 * (rho (cc ((z : ℂ), (w : ℂ))) : ℂ) * (((w : ℂ) - z) + Complex.I * ((w : ℂ) - z) ^ 2 / (2 * (w.im : ℂ))) := by
  have h1 := grad_fst_x (coe_mem_upp z w)
  have h2 := grad_fst_y (coe_mem_upp z w)
  have hz := z.im_pos
  have hw := w.im_pos
  have e1 : gx z w = 2 * rho (cc ((z : ℂ), (w : ℂ))) * ((z.re - w.re) / w.im) := h1
  have e2 : gy z w = 2 * rho (cc ((z : ℂ), (w : ℂ))) * (z.im / w.im - cc ((z : ℂ), (w : ℂ))) := h2
  have e3 : cc ((z : ℂ), (w : ℂ)) = 1 + ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * z.im * w.im) := rfl
  rw [e1, e2]
  generalize rho (cc ((z : ℂ), (w : ℂ))) = r
  rw [e3]
  have hz' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hw' : (w.im : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have ez : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im (z : ℂ)).symm
  have ew : (w : ℂ) = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im (w : ℂ)).symm
  rw [ez, ew]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

/-! ## 4. The coupling, and the remainder of third order -/

variable {N : ℕ}

theorem contDiffOn_cpl {n : WithTop ℕ∞} (hn : n ≠ 0) : ContDiffOn ℝ n (cpl (N := N)) (upN N) := by
  refine ContDiffOn.sum fun i _ => ?_
  refine (contDiffOn_sqd_all hn).comp (t := upp) (f := fun ζ : Fin N → ℂ => (ζ i, ζ (finRotate N i))) ?_ fun ζ hζ => ⟨hζ i, hζ _⟩
  exact ((contDiff_apply ℝ ℂ i).prodMk (contDiff_apply ℝ ℂ (finRotate N i))).contDiffOn

theorem hasFDerivAt_translate {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {U : Set E}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) {q η : E} (h : q + η ∈ U) : HasFDerivAt (fun η => f (q + η)) (fderiv ℝ f (q + η)) η := by
  have a := (hf.differentiableAt (hU.mem_nhds h)).hasFDerivAt
  exact (a.comp η ((hasFDerivAt_id η).const_add q)).congr_fderiv (by ext; simp)

/-- A `C¹` function moves by at most `C ‖η‖` near a compact set. -/
theorem lip_near {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ η : E, ‖η‖ ≤ r →
      q + η ∈ U ∧ ‖f (q + η) - f q‖ ≤ C * ‖η‖ := by
  have := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, hC⟩ := (hK.cthickening (r := r)).exists_bound_of_continuousOn ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hrU)
  refine ⟨r, hr, max C 0, le_max_right _ _, fun q hq ξ hξ => ?_⟩
  have hball : ∀ η ∈ Metric.closedBall (0 : E) ‖ξ‖, q + η ∈ Metric.cthickening r K := fun η hη =>
    Metric.mem_cthickening_of_dist_le _ q _ _ hq (by
      have h : ‖η‖ ≤ ‖ξ‖ := by simpa using hη
      simpa using h.trans hξ)
  have hξm : ξ ∈ Metric.closedBall (0 : E) ‖ξ‖ := by simp
  refine ⟨hrU (hball ξ hξm), ?_⟩
  have d : ∀ x ∈ Metric.closedBall (0 : E) ‖ξ‖, HasFDerivWithinAt (fun η => f (q + η)) (fderiv ℝ f (q + x)) (Metric.closedBall (0 : E) ‖ξ‖) x := fun x hx =>
    (hasFDerivAt_translate hU (hf.differentiableOn one_ne_zero) (hrU (hball x hx))).hasFDerivWithinAt
  have a := (convex_closedBall (0 : E) ‖ξ‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := max C 0) d
    (fun x hx => (hC _ (hball x hx)).trans (le_max_left _ _)) (show (0 : E) ∈ Metric.closedBall (0 : E) ‖ξ‖ by simp) hξm
  simpa using a

/-- **The remainder of third order of a `C³` function, uniformly on a compact set.** -/
theorem taylor_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ ξ : E, ‖ξ‖ ≤ r → q + ξ ∈ U ∧
      |F (q + ξ) - F q - fderiv ℝ F q ξ - 1 / 2 * fderiv ℝ (fderiv ℝ F) q ξ ξ| ≤ C * ‖ξ‖ ^ 3 := by
  have f1 : ContDiffOn ℝ 2 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have f2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ F)) U := f1.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨r, hr, C, hC0, hC⟩ := lip_near hU f2 hK hKU
  refine ⟨r, hr, C, hC0, fun q hq ξ hξ => ?_⟩
  have hBU : ∀ η ∈ Metric.closedBall (0 : E) ‖ξ‖, q + η ∈ U := fun η hη => (hC q hq η ((show ‖η‖ ≤ ‖ξ‖ by simpa using hη).trans hξ)).1
  have hconv := convex_closedBall (0 : E) ‖ξ‖
  have h0 : (0 : E) ∈ Metric.closedBall (0 : E) ‖ξ‖ := by simp
  have hξm : ξ ∈ Metric.closedBall (0 : E) ‖ξ‖ := by simp
  have s1 : ∀ η ∈ Metric.closedBall (0 : E) ‖ξ‖, ‖fderiv ℝ (fderiv ℝ F) (q + η) - fderiv ℝ (fderiv ℝ F) q‖ ≤ C * ‖ξ‖ := fun η hη => by
    have h : ‖η‖ ≤ ‖ξ‖ := by simpa using hη
    exact (hC q hq η (h.trans hξ)).2.trans (mul_le_mul_of_nonneg_left h hC0)
  have s2 : ∀ η ∈ Metric.closedBall (0 : E) ‖ξ‖, ‖fderiv ℝ F (q + η) - fderiv ℝ F q - fderiv ℝ (fderiv ℝ F) q η‖ ≤ C * ‖ξ‖ * ‖ξ‖ := fun η hη => by
    have d : ∀ x ∈ Metric.closedBall (0 : E) ‖ξ‖, HasFDerivWithinAt (fun η => fderiv ℝ F (q + η) - fderiv ℝ (fderiv ℝ F) q η)
        (fderiv ℝ (fderiv ℝ F) (q + x) - fderiv ℝ (fderiv ℝ F) q) (Metric.closedBall (0 : E) ‖ξ‖) x := fun x hx =>
      ((hasFDerivAt_translate hU (f1.differentiableOn two_ne_zero) (hBU x hx)).sub (fderiv ℝ (fderiv ℝ F) q).hasFDerivAt).hasFDerivWithinAt
    have a := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le d s1 h0 hη
    simp only [add_zero, sub_zero, map_zero] at a
    rw [sub_right_comm] at a
    exact a.trans (mul_le_mul_of_nonneg_left (by simpa using hη) (mul_nonneg hC0 (norm_nonneg _)))
  have hsym : IsSymmSndFDerivAt ℝ F q := (hF.contDiffAt (hU.mem_nhds (hKU hq))).isSymmSndFDerivAt (by simp; norm_num)
  have d3 : ∀ x ∈ Metric.closedBall (0 : E) ‖ξ‖, HasFDerivWithinAt (fun η => F (q + η) - fderiv ℝ F q η - 1 / 2 * fderiv ℝ (fderiv ℝ F) q η η)
      (fderiv ℝ F (q + x) - fderiv ℝ F q - fderiv ℝ (fderiv ℝ F) q x) (Metric.closedBall (0 : E) ‖ξ‖) x := fun x hx => by
    have b : HasFDerivAt (fun η => fderiv ℝ (fderiv ℝ F) q η η) (fderiv ℝ (fderiv ℝ F) q x + (fderiv ℝ (fderiv ℝ F) q).flip x) x := by
      have := (fderiv ℝ (fderiv ℝ F) q).hasFDerivAt (x := x) |>.clm_apply (hasFDerivAt_id x)
      refine this.congr_fderiv ?_
      ext v; simp
    have t := hasFDerivAt_translate hU (hF.differentiableOn three_ne_zero) (hBU x hx)
    refine ((t.sub (fderiv ℝ F q).hasFDerivAt).sub (b.const_mul (1 / 2 : ℝ))).hasFDerivWithinAt.congr_fderiv ?_
    ext v
    have := hsym v x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [this]; ring
  have a := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le d3 s2 h0 hξm
  simp only [add_zero, sub_zero, map_zero, mul_zero] at a
  refine ⟨hBU ξ hξm, ?_⟩
  rw [Real.norm_eq_abs] at a
  calc _ = |F (q + ξ) - fderiv ℝ F q ξ - 1 / 2 * fderiv ℝ (fderiv ℝ F) q ξ ξ - F q| := by congr 1; ring
    _ ≤ _ := a
    _ = _ := by ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.contDiffOn_sqd_all
#print axioms RH.GravityLaw.EinsteinLimit.rho_lip
#print axioms RH.GravityLaw.EinsteinLimit.grad_log
#print axioms RH.GravityLaw.EinsteinLimit.taylor_three
