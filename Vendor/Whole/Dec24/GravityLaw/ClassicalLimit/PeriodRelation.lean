import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.GreenForm

/-!
# The three-term relation of a wave's period integral

For an odd Hecke wave `ψ` with parameter `s` and `a` real, `perR ψ s a = ∫₀^∞ (t/(a² + t²))^s ∂ₓψ(it) dt`, the integral of
the wave's normal derivative along the wall `x = 0` of the table against the kernel.

* `perR_three_term`: `perR ζ − perR (ζ + 1) = −ζ^{−2s} perR (1 + 1/ζ)` for `ζ > 0`, by integrating Green's form of `ψ` and the
  kernel over the ideal triangle with corners `−1, 0, ∞`, on whose three sides `ψ` vanishes. The comparison at each corner uses
  only the finite energy of the wave.

On the proof path: summed over the translates of `ζ` this is the eigenvalue equation `L_s f = −f` of Mayer's operator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology ContDiff MatrixGroups
open Complex Set Filter MeasureTheory RH.BilliardBound

/-- The integrand on the wall `x = 0`. -/
def perK (ψ : ℂ → ℂ) (s : ℂ) (a t : ℝ) : ℂ := ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) ^ s * gx ψ t

/-- **The period integral** `∫₀^∞ (t/(a² + t²))^s ∂ₓψ(it) dt`. -/
def perR (ψ : ℂ → ℂ) (s : ℂ) (a : ℝ) : ℂ := ∫ t in Ioi (0 : ℝ), perK ψ s a t

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The normal derivative on the wall decays like `e^{−πt}`. -/
theorem gx_decay (h : HeckeWave ψ s lam) : ∃ D : ℝ, ∀ y : ℝ, 1 ≤ y → ‖gx ψ y‖ ≤ D * Real.exp (-Real.pi * y) := by
  obtain ⟨C₁, b, -, -, -, hcoef, -, hbn, -⟩ := h.euler
  obtain ⟨D, hD⟩ := series_bound (s - 1 / 2) C₁ hbn
  refine ⟨D, fun y hy => hD y hy ?_⟩
  have hy0 : 0 < y := by linarith
  refine (gx_hasSum h.smooth h.inv h.odd hy0).congr_fun fun n => ?_
  rw [hcoef (n + 1) (Nat.succ_pos n) y hy0]
  push_cast
  rfl

theorem continuousOn_gx (h : HeckeWave ψ s lam) : ContinuousOn (gx ψ) (Ioi 0) := by
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1
  have hmap : Continuous fun y : ℝ => ((0 : ℝ), y) := continuous_const.prodMk continuous_id
  exact (continuousOn_px h1).comp hmap.continuousOn (fun y (hy : y ∈ Ioi (0 : ℝ)) => show (0 : ℝ) < ((0 : ℝ), y).2 from hy)

/-- Every power of `t` against the normal derivative is integrable. -/
theorem integrable_rpow_gx (h : HeckeWave ψ s lam) (p : ℝ) : IntegrableOn (fun t : ℝ => t ^ p * ‖gx ψ t‖) (Ioi 0) := by
  obtain ⟨D, hD⟩ := gx_decay h
  have hD0 : 0 ≤ D := by
    have := (norm_nonneg _).trans (hD 1 le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hc : ContinuousOn (fun t : ℝ => t ^ p * ‖gx ψ t‖) (Ioi 0) :=
    (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul (continuousOn_gx h).norm
  -- `x^q e^{−πx}` is bounded on `x ≥ 1`
  have hbd : ∀ q : ℝ, ∃ M : ℝ, ∀ x : ℝ, 1 ≤ x → x ^ q * Real.exp (-Real.pi * x) ≤ M := by
    intro q
    have h1 : Tendsto (fun x : ℝ => x ^ q * Real.exp (-Real.pi * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q Real.pi Real.pi_pos
    have hc1 : ContinuousOn (fun x : ℝ => x ^ q * Real.exp (-Real.pi * x)) (Ici 1) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (by have : (1 : ℝ) ≤ t := ht; simp; linarith)).mul (by fun_prop)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_le_const zero_lt_one)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := N)).exists_bound_of_continuousOn (hc1.mono Icc_subset_Ici_self)
    refine ⟨max M 1, fun x hx => ?_⟩
    rcases le_total x N with hxN | hxN
    · exact (le_abs_self _).trans ((hM x ⟨hx, hxN⟩).trans (le_max_left _ _))
    · exact (hN x hxN).trans (le_max_right _ _)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨M, hM⟩ := hbd (2 - p)
    refine Integrable.mono' (g := fun _ => D * M) (integrableOn_const (by simp))
      ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    have h1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht.2
    rw [Real.norm_of_nonneg (by positivity), gx_S h.smooth h.inv ht0, norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    have h2 := hD _ h1
    have h3 := hM _ h1
    have e : t ^ p * (t ^ 2)⁻¹ = (t⁻¹) ^ (2 - p) := by
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_natCast, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    calc t ^ p * ((t ^ 2)⁻¹ * ‖gx ψ t⁻¹‖) = (t⁻¹) ^ (2 - p) * ‖gx ψ t⁻¹‖ := by rw [← mul_assoc, e]
      _ ≤ (t⁻¹) ^ (2 - p) * (D * Real.exp (-Real.pi * t⁻¹)) := by gcongr
      _ = D * ((t⁻¹) ^ (2 - p) * Real.exp (-Real.pi * t⁻¹)) := by ring
      _ ≤ D * M := by gcongr
  · obtain ⟨M, hM⟩ := hbd (p + 2)
    have h2 : IntegrableOn (fun t : ℝ => D * M * t ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine Integrable.mono' h2 ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have h3 := hM t ht1.le
    have e : t ^ p = t ^ (p + 2) * t ^ (-2 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; ring
    calc t ^ p * ‖gx ψ t‖ ≤ t ^ p * (D * Real.exp (-Real.pi * t)) := by gcongr; exact hD t ht1.le
      _ = D * (t ^ (p + 2) * Real.exp (-Real.pi * t)) * t ^ (-2 : ℝ) := by rw [e]; ring
      _ ≤ D * M * t ^ (-2 : ℝ) := by gcongr

theorem norm_cpow_real {b : ℝ} (hb : 0 < b) : ‖(b : ℂ) ^ s‖ = b ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hb s

theorem continuousOn_perK (h : HeckeWave ψ s lam) (a : ℝ) : ContinuousOn (perK ψ s a) (Ioi 0) := by
  refine ContinuousOn.mul (fun t ht => ?_) (continuousOn_gx h)
  have ht0 : 0 < t := ht
  have h1 : 0 < t / (a ^ 2 + t ^ 2) := by positivity
  have h2 : ContinuousAt (fun t : ℝ => ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) t := by
    have : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    exact Complex.continuous_ofReal.continuousAt.comp (by fun_prop (disch := assumption))
  exact (h2.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.2 h1)).continuousWithinAt

theorem integrable_perK (h : HeckeWave ψ s lam) (a : ℝ) : IntegrableOn (perK ψ s a) (Ioi 0) := by
  refine Integrable.mono' (integrable_rpow_gx h (-(1 / 2))) ((continuousOn_perK h a).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  have h1 : 0 < t / (a ^ 2 + t ^ 2) := by positivity
  rw [perK, norm_mul, norm_cpow_real h1, h.half]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
  refine Real.rpow_le_rpow h1.le ?_ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have : t⁻¹ * (a ^ 2 + t ^ 2) = t⁻¹ * a ^ 2 + t := by field_simp
  rw [this]
  have : 0 ≤ t⁻¹ * a ^ 2 := by positivity
  linarith

/-! ## A primitive along a vertical wall -/

/-- `G` is a primitive of `c` times Green's form of the wave and the kernel at `a`. -/
def IsPrim (ψ : ℂ → ℂ) (s c : ℂ) (a : ℝ) (G : ℂ → ℂ) : Prop :=
  ∀ z ∈ upper, HasFDerivAt G (wform ψ (fun w => c * Rk a s w) z) z

theorem c2_wave (h : HeckeWave ψ s lam) : ContDiffOn ℝ 2 ψ upper := by exact_mod_cast h.smooth 2
theorem c1_wave (h : HeckeWave ψ s lam) : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1

theorem c2_Rk (a : ℝ) (s c : ℂ) : ContDiffOn ℝ 2 (fun w => c * Rk a s w) upper :=
  contDiffOn_const.mul ((contDiffOn_Rk a s).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))

theorem per_int (h : HeckeWave ψ s lam) {z : ℂ} (hz : 0 < z.im) : ψ (z - 1) = ψ z := by
  have := per_of_inv h.inv (z - 1) (by simpa using hz)
  rw [sub_add_cancel] at this
  exact this.symm

theorem wave_axis (h : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) : ψ ((y : ℂ) * I) = 0 := by
  have h1 := h.odd ⟨(y : ℂ) * I, by simpa using hy⟩
  change ψ (-(starRingEnd ℂ) ((y : ℂ) * I)) = -ψ ((y : ℂ) * I) at h1
  have e : -(starRingEnd ℂ) ((y : ℂ) * I) = (y : ℂ) * I := by apply Complex.ext <;> simp
  rw [e] at h1
  linear_combination h1 / 2

theorem gx_eq (h : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) : fderiv ℝ ψ ((y : ℂ) * I) 1 = gx ψ y := by
  have := (fderiv_x (c1_wave h) hy 0).deriv
  rw [gx, this]; simp

theorem isPrim_wall (h : HeckeWave ψ s lam) {c : ℂ} {a : ℝ} {G : ℂ → ℂ} (hG : IsPrim ψ s c a G) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => G ((t : ℂ) * I)) (c * perK ψ s a t) t := by
  have hz : (t : ℂ) * I ∈ upper := by simpa [upper] using ht
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
  have h2 := (hG _ hz).comp_hasDerivAt t h1
  convert! h2 using 1
  rw [wform_apply, wave_axis h ht, zero_mul, sub_zero, show -I * I = (1 : ℂ) by simp, gx_eq h ht, perK, Rk, hk]
  simp [mul_assoc]

/-- **The integral over a wall is the difference of the limits of the primitive at its two ends.** -/
theorem wall_limits (h : HeckeWave ψ s lam) {c : ℂ} {a : ℝ} {G : ℂ → ℂ} (hG : IsPrim ψ s c a G) :
    ∃ L₀ L₁ : ℂ, Tendsto (fun t : ℝ => G ((t : ℂ) * I)) (𝓝[>] 0) (𝓝 L₀) ∧
      Tendsto (fun t : ℝ => G ((t : ℂ) * I)) atTop (𝓝 L₁) ∧ L₁ - L₀ = c * perR ψ s a := by
  set k : ℝ → ℂ := fun t => c * perK ψ s a t with hk
  have hint : IntegrableOn k (Ioi 0) := (integrable_perK h a).const_mul c
  have h01 : IntervalIntegrable k volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hFTC : ∀ t : ℝ, 0 < t → G ((t : ℂ) * I) = G (((1 : ℝ) : ℂ) * I) + ∫ u in (1 : ℝ)..t, k u := by
    intro t ht
    have hsub : uIcc 1 t ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le (lt_min one_pos ht) hu.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => isPrim_wall h hG (hsub hu))
      (intervalIntegrable_iff.2 (hint.mono_set (uIoc_subset_uIcc.trans hsub)))]
    ring
  refine ⟨G (((1 : ℝ) : ℂ) * I) + ∫ u in (1 : ℝ)..0, k u, G (((1 : ℝ) : ℂ) * I) + ∫ u in Ioi (1 : ℝ), k u, ?_, ?_, ?_⟩
  · have h1 := intervalIntegral.continuousOn_primitive_interval' h01 (a := 1) right_mem_uIcc
    have h2 := (h1 0 left_mem_uIcc).tendsto
    rw [uIcc_of_le zero_le_one] at h2
    have h3 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    refine ((h2.mono_left h3).const_add _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hFTC t ht).symm
  · have h1 := intervalIntegral_tendsto_integral_Ioi 1 (hint.mono_set (Ioi_subset_Ioi zero_le_one)) tendsto_id
    refine (h1.const_add _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using (hFTC t ht).symm
  · have h1 : ∫ t in Ioi (0 : ℝ), k t = (∫ t in Ioc (0 : ℝ) 1, k t) + ∫ t in Ioi (1 : ℝ), k t := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
        (hint.mono_set (Ioi_subset_Ioi zero_le_one)), Ioc_union_Ioi_eq_Ioi zero_le_one]
    rw [perR, ← integral_const_mul]
    show _ = ∫ t in Ioi (0 : ℝ), k t
    rw [h1, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_symm 0 1]
    ring

/-! ## The comparison at a cusp -/

theorem energy_sym (h : HeckeWave ψ s lam) (x : ℝ) {y : ℝ} (hy : 0 < y) : energy ψ (1 - x, y) = energy ψ (x, y) := by
  have h1 := c1_wave h
  have hinf : ContDiffOn ℝ ∞ ψ upper := contDiffOn_infty.2 h.smooth
  have e1 : px ψ (1 - x, y) = px ψ (x, y) := by
    have h2 := (hasDerivAt_px h1 hy (1 - x)).scomp x ((hasDerivAt_id x).const_sub 1)
    have h3 := (hasDerivAt_px h1 hy x).neg
    have h4 : ((fun x : ℝ => ψ (x + y * I)) ∘ HSub.hSub (1 : ℝ)) = -fun x : ℝ => ψ (x + y * I) := by
      funext u
      have := wave_sym h.inv h.odd u hy
      simpa using this
    rw [h4] at h2
    have h5 := h2.unique h3
    simpa using h5
  have e2 : py ψ (1 - x, y) = -py ψ (x, y) := by
    rw [← dI_eq_py h1 _ hy, ← dI_eq_py h1 _ hy, dI_sym hinf h.inv h.odd x hy]
  simp only [energy]
  rw [e1, e2, norm_neg]

theorem continuous_energy_line (h : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) : Continuous fun x : ℝ => energy ψ (x, y) := by
  have h1 := c1_wave h
  have hm : Continuous fun x : ℝ => (x, y) := by fun_prop
  have hx : Continuous fun x : ℝ => px ψ (x, y) := (continuousOn_px h1).comp_continuous hm fun _ => hy
  have hyc : Continuous fun x : ℝ => py ψ (x, y) := (continuousOn_py h1).comp_continuous hm fun _ => hy
  unfold energy
  exact (hx.norm.pow 2).add (hyc.norm.pow 2)

/-- The energy of the horizontal circles is small at arbitrarily great heights. -/
theorem frequently_energy (h : HeckeWave ψ s lam) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ T : ℝ in atTop, ∫ x in (0 : ℝ)..1, energy ψ (x, T) < η := by
  intro hcon
  obtain ⟨M, hM⟩ := eventually_atTop.1 hcon
  have h1 : Integrable (energy ψ) ((volume.restrict (Ioo (0 : ℝ) (1 / 2))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact h.finite_energy.mono_set strip_subset_table
  have h2 : IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) (1 / 2), energy ψ (x, y)) (Ioi 1) := h1.integral_prod_right
  have h3 := h2.mono_set (Ioi_subset_Ioi (le_max_right M 1))
  have h4 : IntegrableOn (fun _ : ℝ => η / 2) (Ioi (max M 1)) := by
    refine Integrable.mono' h3 aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy1 : max M 1 < y := hy
    have hy0 : 0 < y := by linarith [le_max_right M 1]
    have h5 : ¬ (∫ x in (0 : ℝ)..1, energy ψ (x, y) < η) := hM y ((le_max_left M 1).trans hy1.le)
    rw [integral_sym (continuous_energy_line h hy0) fun x => energy_sym h x hy0] at h5
    rw [Real.norm_of_nonneg (by positivity), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    linarith [not_lt.1 h5]
  rw [integrableOn_const_iff] at h4
  simp at h4
  linarith

theorem norm_Rk_le {a : ℝ} (hs : s.re = 1 / 2) {z : ℂ} (hz : 1 ≤ z.im) : ‖Rk a s z‖ ≤ 1 := by
  have hz0 : z ∈ upper := show 0 < z.im by linarith
  rw [Rk, norm_cpow_real (hk_pos a hz0), hs]
  refine Real.rpow_le_one (hk_pos a hz0).le ?_ (by norm_num)
  rw [hk, div_le_one (den_pos a hz0)]
  nlinarith [sq_nonneg (z.re - a)]

theorem norm_dRk_le {a : ℝ} (hs : s.re = 1 / 2) {z : ℂ} (hz : 1 ≤ z.im) : ‖fderiv ℝ (Rk a s) z I‖ ≤ 3 * ‖s‖ := by
  have hz0 : z ∈ upper := show 0 < z.im by linarith
  rw [fderiv_Rk a s hz0, norm_mul, norm_mul, Complex.norm_real]
  have h1 : ‖dLk a z I‖ ≤ 3 := by
    have hN := den_pos a hz0
    simp only [dLk, Complex.I_im, Complex.I_re, mul_zero, zero_add, mul_one, Real.norm_eq_abs]
    have h2 : 0 ≤ 1 / z.im := by positivity
    have h3 : 1 / z.im ≤ 1 := (div_le_one (by linarith)).2 hz
    have h4 : 0 ≤ 2 * z.im / ((z.re - a) ^ 2 + z.im ^ 2) := by positivity
    have h5 : 2 * z.im / ((z.re - a) ^ 2 + z.im ^ 2) ≤ 2 := by
      rw [div_le_iff₀ hN]; nlinarith [sq_nonneg (z.re - a)]
    rw [abs_le]; constructor <;> linarith
  calc ‖s‖ * ‖dLk a z I‖ * ‖Rk a s z‖ ≤ ‖s‖ * 3 * 1 := by gcongr; exact norm_Rk_le hs hz
    _ = 3 * ‖s‖ := by ring

/-- **At a cusp the primitive has the same limit along neighbouring walls**: the horizontal difference is small at
arbitrarily great heights. -/
theorem cusp_frequently (h : HeckeWave ψ s lam) {c : ℂ} {a : ℝ} {G : ℂ → ℂ} (hG : IsPrim ψ s c a G) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ T : ℝ in atTop, ‖G (1 + (T : ℂ) * I) - G ((T : ℂ) * I)‖ < ε := by
  have h1 := c1_wave h
  set K : ℝ := ‖c‖ * (1 + 3 * ‖s‖) + 1 with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := ε / (2 * K) with hδ
  have hδ0 : 0 < δ := by positivity
  have hfr := (frequently_energy h (η := δ ^ 2) (by positivity)).and_eventually (eventually_ge_atTop (1 : ℝ))
  refine hfr.mono fun T hT => ?_
  obtain ⟨hT1, hT2⟩ := hT
  have hT0 : 0 < T := by linarith
  have hz : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ∈ upper := fun x => mem_upper hT0
  have him : ∀ x : ℝ, 1 ≤ ((x : ℂ) + (T : ℂ) * I).im := fun x => by simpa using hT2
  have hm : Continuous fun x : ℝ => (x, T) := by fun_prop
  have hcx : Continuous fun x : ℝ => ‖px ψ (x, T)‖ := ((continuousOn_px h1).comp_continuous hm fun _ => hT0).norm
  have hcy : Continuous fun x : ℝ => ‖py ψ (x, T)‖ := ((continuousOn_py h1).comp_continuous hm fun _ => hT0).norm
  -- the mean of the gradient
  set A : ℝ := ∫ x in (0 : ℝ)..1, (‖px ψ (x, T)‖ + ‖py ψ (x, T)‖) with hA
  have hAle : A ≤ 3 / 2 * δ := by
    have h2 : A ≤ ∫ x in (0 : ℝ)..1, (δ + energy ψ (x, T) / (2 * δ)) := by
      refine intervalIntegral.integral_mono_on zero_le_one ((hcx.add hcy).intervalIntegrable _ _)
        ((continuous_const.add ((continuous_energy_line h hT0).div_const _)).intervalIntegrable _ _) fun x _ => ?_
      have e : δ + energy ψ (x, T) / (2 * δ) - (‖px ψ (x, T)‖ + ‖py ψ (x, T)‖) =
          ((‖px ψ (x, T)‖ - δ) ^ 2 + (‖py ψ (x, T)‖ - δ) ^ 2) / (2 * δ) := by
        simp only [energy]; field_simp; ring
      have : 0 ≤ ((‖px ψ (x, T)‖ - δ) ^ 2 + (‖py ψ (x, T)‖ - δ) ^ 2) / (2 * δ) := by positivity
      linarith
    rw [intervalIntegral.integral_add (intervalIntegrable_const) (((continuous_energy_line h hT0).div_const _).intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_const] at h2
    have h3 : (∫ x in (0 : ℝ)..1, energy ψ (x, T)) / (2 * δ) ≤ δ / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    simp at h2
    linarith
  -- the wave on the line is bounded by the mean of its derivative
  have hψ : ∀ x ∈ Icc (0 : ℝ) 1, ‖ψ ((x : ℂ) + (T : ℂ) * I)‖ ≤ ∫ u in (0 : ℝ)..1, ‖px ψ (u, T)‖ := by
    intro x hx
    have hcx' : Continuous fun x : ℝ => px ψ (x, T) := (continuousOn_px h1).comp_continuous hm fun _ => hT0
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun u _ => hasDerivAt_px h1 hT0 u)
      (hcx'.intervalIntegrable _ _)
    have h3 : ψ (((0 : ℝ) : ℂ) + (T : ℂ) * I) = 0 := by simpa using wave_axis h hT0
    rw [h3, sub_zero] at h2
    rw [← h2]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (Eventually.of_forall fun _ => norm_nonneg _)
      (hcx.intervalIntegrable _ _)
  have hpxA : ∫ u in (0 : ℝ)..1, ‖px ψ (u, T)‖ ≤ A :=
    intervalIntegral.integral_mono_on zero_le_one (hcx.intervalIntegrable _ _) ((hcx.add hcy).intervalIntegrable _ _)
      fun x _ => le_add_of_nonneg_right (norm_nonneg _)
  have hpyA : ∫ u in (0 : ℝ)..1, ‖py ψ (u, T)‖ ≤ A :=
    intervalIntegral.integral_mono_on zero_le_one (hcy.intervalIntegrable _ _) ((hcx.add hcy).intervalIntegrable _ _)
      fun x _ => le_add_of_nonneg_left (norm_nonneg _)
  -- the horizontal derivative of the primitive
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + (T : ℂ) * I))
      (wform ψ (fun w => c * Rk a s w) ((x : ℂ) + (T : ℂ) * I) 1) x := fun x => by
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((T : ℂ) * I)
    exact (hG _ (hz x)).comp_hasDerivAt x h2
  have hval : ∀ x : ℝ, wform ψ (fun w => c * Rk a s w) ((x : ℂ) + (T : ℂ) * I) 1 =
      -(c * Rk a s ((x : ℂ) + (T : ℂ) * I) * py ψ (x, T)) +
        ψ ((x : ℂ) + (T : ℂ) * I) * (c * fderiv ℝ (Rk a s) ((x : ℂ) + (T : ℂ) * I) I) := fun x => by
    have h2 : DifferentiableAt ℝ (Rk a s) ((x : ℂ) + (T : ℂ) * I) :=
      ((contDiffOn_Rk a s).differentiableOn (by simp)).differentiableAt (isOpen_upper.mem_nhds (hz x))
    rw [wform_apply, py_eq h1 (p := (x, T)) hT0, mul_one, map_neg, map_neg, fderiv_const_mul h2]
    simp
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, ‖wform ψ (fun w => c * Rk a s w) ((x : ℂ) + (T : ℂ) * I) 1‖ ≤
      ‖c‖ * ‖py ψ (x, T)‖ + A * (‖c‖ * (3 * ‖s‖)) := by
    intro x hx
    rw [hval]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, norm_mul, norm_mul]
      have := norm_Rk_le (a := a) h.half (him x)
      calc ‖c‖ * ‖Rk a s ((x : ℂ) + (T : ℂ) * I)‖ * ‖py ψ (x, T)‖ ≤ ‖c‖ * 1 * ‖py ψ (x, T)‖ := by gcongr
        _ = _ := by ring
    · rw [norm_mul, norm_mul]
      have hA0 : 0 ≤ A := (norm_nonneg _).trans ((hψ x hx).trans hpxA)
      exact mul_le_mul ((hψ x hx).trans hpxA) (mul_le_mul_of_nonneg_left (norm_dRk_le h.half (him x)) (norm_nonneg _))
        (by positivity) hA0
  have hcw : ContinuousOn (fun x : ℝ => wform ψ (fun w => c * Rk a s w) ((x : ℂ) + (T : ℂ) * I) 1) (uIcc 0 1) := by
    have h2 : ContinuousOn (wform ψ fun w => c * Rk a s w) upper := (wform_differentiableOn (c2_wave h) (c2_Rk a s c)).continuousOn
    have h3 : Continuous fun x : ℝ => wform ψ (fun w => c * Rk a s w) ((x : ℂ) + (T : ℂ) * I) :=
      h2.comp_continuous (by fun_prop) hz
    exact (h3.clm_apply continuous_const).continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => hd x) hcw.intervalIntegrable
  have e : G (1 + (T : ℂ) * I) - G ((T : ℂ) * I) =
      ∫ x in (0 : ℝ)..1, wform ψ (fun w => c * Rk a s w) ((x : ℂ) + (T : ℂ) * I) 1 := by
    rw [hFTC]; simp
  rw [e]
  have h4 : ‖∫ x in (0 : ℝ)..1, wform ψ (fun w => c * Rk a s w) ((x : ℂ) + (T : ℂ) * I) 1‖ ≤
      ∫ x in (0 : ℝ)..1, (‖c‖ * ‖py ψ (x, T)‖ + A * (‖c‖ * (3 * ‖s‖))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    exact intervalIntegral.integral_mono_on zero_le_one hcw.norm.intervalIntegrable
      (((hcy.const_mul _).add continuous_const).intervalIntegrable _ _) hbound
  rw [intervalIntegral.integral_add ((hcy.const_mul _).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h4
  simp only [sub_zero, one_smul] at h4
  have h5 : ‖c‖ * (∫ x in (0 : ℝ)..1, ‖py ψ (x, T)‖) ≤ ‖c‖ * A := mul_le_mul_of_nonneg_left hpyA (norm_nonneg _)
  have h6 : ‖c‖ * A + A * (‖c‖ * (3 * ‖s‖)) = (K - 1) * A := by rw [hK]; ring
  have h7 : (K - 1) * A ≤ (K - 1) * (3 / 2 * δ) := mul_le_mul_of_nonneg_left hAle (by rw [hK, add_sub_cancel_right]; positivity)
  have h8 : K * δ = ε / 2 := by rw [hδ]; field_simp
  nlinarith

/-- Two limits of the primitive at a cusp agree. -/
theorem cusp_limits (h : HeckeWave ψ s lam) {c : ℂ} {a : ℝ} {G : ℂ → ℂ} (hG : IsPrim ψ s c a G) {L L' : ℂ}
    (h1 : Tendsto (fun T : ℝ => G (1 + (T : ℂ) * I)) atTop (𝓝 L)) (h2 : Tendsto (fun T : ℝ => G ((T : ℂ) * I)) atTop (𝓝 L')) :
    L = L' := by
  by_contra hne
  have h3 : 0 < ‖L - L'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h4 := (h1.sub h2).norm
  have h5 := h4.eventually_const_lt (half_lt_self h3)
  obtain ⟨T, hT1, hT2⟩ := ((cusp_frequently h hG (half_pos h3)).and_eventually h5).exists
  linarith

/-! ## Möbius maps -/

/-- The value of the wave is unchanged by a matrix of `SL₂(ℤ)`, written out. -/
theorem wave_mob (h : HeckeWave ψ s lam) {a b c d : ℤ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : z ∈ upper) :
    ((a : ℂ) * z + b) / ((c : ℂ) * z + d) ∈ upper ∧ ψ (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) = ψ z := by
  let g : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have h1 := h.inv g ⟨z, hz⟩
  have h2 : ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [g]
  rw [h2] at h1
  exact ⟨by rw [← h2]; exact (g • (⟨z, hz⟩ : UpperHalfPlane)).im_pos, h1⟩

theorem mob_den_ne {c d : ℝ} (hcd : c ≠ 0 ∨ d ≠ 0) {z : ℂ} (hz : z ∈ upper) : (c : ℂ) * z + d ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.im h0
  have h2 := congrArg Complex.re h0
  simp at h1 h2
  have hy : z.im ≠ 0 := ne_of_gt hz
  rcases h1 with h1 | h1
  · rw [h1] at h2; simp at h2
    rcases hcd with h3 | h3
    · exact h3 h1
    · exact h3 h2
  · exact hy h1

theorem mob_real {a b c d ζ x y : ℝ} (hdet : a * d - b * c = 1) (he : a - ζ * c ≠ 0) (hy : 0 < y)
    (hN : 0 < (c * x + d) ^ 2 + (c * y) ^ 2) :
    y / ((c * x + d) ^ 2 + (c * y) ^ 2) /
        ((((a * x + b) * (c * x + d) + a * y * (c * y)) / ((c * x + d) ^ 2 + (c * y) ^ 2) - ζ) ^ 2 +
          (y / ((c * x + d) ^ 2 + (c * y) ^ 2)) ^ 2) =
      ((a - ζ * c) ^ 2)⁻¹ * (y / ((x - -(b - ζ * d) / (a - ζ * c)) ^ 2 + y ^ 2)) := by
  have key : ((a * x + b) * (c * x + d) + a * y * (c * y) - ζ * ((c * x + d) ^ 2 + (c * y) ^ 2)) ^ 2 + y ^ 2 =
      ((c * x + d) ^ 2 + (c * y) ^ 2) * (((a - ζ * c) * x + (b - ζ * d)) ^ 2 + (a - ζ * c) ^ 2 * y ^ 2) := by
    have h1 : ((a * x + b) * (c * x + d) + a * y * (c * y) - ζ * ((c * x + d) ^ 2 + (c * y) ^ 2)) ^ 2 +
        ((a * d - b * c) * y) ^ 2 =
        ((c * x + d) ^ 2 + (c * y) ^ 2) * (((a - ζ * c) * x + (b - ζ * d)) ^ 2 + (a - ζ * c) ^ 2 * y ^ 2) := by ring
    rwa [hdet, one_mul] at h1
  have h5 : (a - ζ * c) ^ 2 * ((x - -(b - ζ * d) / (a - ζ * c)) ^ 2 + y ^ 2) =
      ((a - ζ * c) * x + (b - ζ * d)) ^ 2 + (a - ζ * c) ^ 2 * y ^ 2 := by field_simp; ring
  generalize (c * x + d) ^ 2 + (c * y) ^ 2 = N at *
  generalize (a * x + b) * (c * x + d) + a * y * (c * y) = P at *
  have h6 : (P / N - ζ) ^ 2 + (y / N) ^ 2 = ((P - ζ * N) ^ 2 + y ^ 2) / N ^ 2 := by field_simp
  have hZ : 0 < (x - -(b - ζ * d) / (a - ζ * c)) ^ 2 + y ^ 2 := by positivity
  rw [h6, key, ← h5]
  generalize (x - -(b - ζ * d) / (a - ζ * c)) ^ 2 + y ^ 2 = Z at *
  have hZ' := hZ.ne'
  have hN' := hN.ne'
  field_simp

/-- **The kernel under a Möbius map**: `R_ζ(γz) = (e²)^{−s} R_{ζ'}(z)`, `e = a − ζc`, `ζ' = −(b − ζd)/e`. -/
theorem Rk_mob {a b c d ζ : ℝ} (hdet : a * d - b * c = 1) (he : a - ζ * c ≠ 0) {z : ℂ} (hz : z ∈ upper) :
    Rk ζ s (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) =
      ((((a - ζ * c) ^ 2)⁻¹ : ℝ) : ℂ) ^ s * Rk (-(b - ζ * d) / (a - ζ * c)) s z := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hdet
    simp at hdet
  have hw := mob_den_ne hcd hz
  have hN : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.2 hw
  have hNe : Complex.normSq ((c : ℂ) * z + d) = (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [Rk, Rk, ← Complex.mul_cpow_ofReal_nonneg (by positivity) (hk_pos _ hz).le, ← Complex.ofReal_mul]
  congr 2
  have hy : 0 < z.im := hz
  have e1 : (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).re =
      ((a * z.re + b) * (c * z.re + d) + a * z.im * (c * z.im)) / ((c * z.re + d) ^ 2 + (c * z.im) ^ 2) := by
    rw [Complex.div_re, hNe]; simp; ring
  have e2 : (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im = z.im / ((c * z.re + d) ^ 2 + (c * z.im) ^ 2) := by
    rw [Complex.div_im, hNe]; simp
    rw [← sub_div]
    congr 1
    linear_combination z.im * hdet
  rw [hNe] at hN
  rw [hk, hk, e1, e2]
  exact mob_real hdet he hy hN

/-- The composite of the primitive with a matrix of `SL₂(ℤ)` is again a primitive, at the moved point `ζ'`. -/
theorem isPrim_mob (h : HeckeWave ψ s lam) {F : ℂ → ℂ} {ζ : ℝ} (hF : IsPrim ψ s 1 ζ F) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (he : (a : ℝ) - ζ * c ≠ 0) :
    IsPrim ψ s ((((((a : ℝ) - ζ * c) ^ 2)⁻¹ : ℝ) : ℂ) ^ s) (-((b : ℝ) - ζ * d) / (a - ζ * c))
      (fun z => F (((a : ℂ) * z + b) / ((c : ℂ) * z + d))) := by
  intro z hz
  have hdetR : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have hcd : (c : ℝ) ≠ 0 ∨ (d : ℝ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hdetR
    simp at hdetR
  have hw : (c : ℂ) * z + d ≠ 0 := by simpa using mob_den_ne hcd hz
  have hγ : HasDerivAt (fun z : ℂ => ((a : ℂ) * z + b) / ((c : ℂ) * z + d))
      ((a * ((c : ℂ) * z + d) - ((a : ℂ) * z + b) * c) / ((c : ℂ) * z + d) ^ 2) z := by
    have h1 := (((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)).div
      (((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)) hw
    convert! h1 using 1
    simp
  refine pull (c2_wave h) (c2_Rk ζ s 1) hF hγ (wave_mob h hdet hz).1 ?_ ?_
  · filter_upwards [isOpen_upper.mem_nhds hz] with w hw' using (wave_mob h hdet hw').2.symm
  · filter_upwards [isOpen_upper.mem_nhds hz] with w hw'
    have := Rk_mob (s := s) hdetR he hw'
    simp only [Function.comp, one_mul]
    push_cast at this ⊢
    exact this.symm

/-! ## The relation -/

theorem perR_even (ψ : ℂ → ℂ) (s : ℂ) (a : ℝ) : perR ψ s (-a) = perR ψ s a := by
  simp only [perR, perK, neg_sq]

theorem tendsto_inv_atTop_right : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero

/-- **The three-term relation** `perR ζ − perR (ζ + 1) = −ζ^{−2s} perR (1 + 1/ζ)` for `ζ > 0`. -/
theorem perR_three_term (h : HeckeWave ψ s lam) {ζ : ℝ} (hζ : 0 < ζ) :
    perR ψ s ζ - perR ψ s (ζ + 1) = -(((ζ ^ 2)⁻¹ : ℝ) : ℂ) ^ s * perR ψ s (1 + 1 / ζ) := by
  have hI : ∀ T : ℝ, T ≠ 0 → (T : ℂ) * I ≠ 0 := fun T hT => mul_ne_zero (by exact_mod_cast hT) I_ne_zero
  have hTI : ∀ T : ℝ, T ≠ 0 → ((T⁻¹ : ℝ) : ℂ) * I * ((T : ℂ) * I) = -1 := fun T hT => by
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
    rw [Complex.ofReal_inv, mul_mul_mul_comm, inv_mul_cancel₀ hT', one_mul, I_mul_I]
  obtain ⟨F, hF0⟩ := exists_primitive (c2_wave h) (c2_Rk ζ s 1) fun z hz => by
    have e : lapl (fun w => 1 * Rk ζ s w) z = lapl (Rk ζ s) z := by simp only [one_mul]
    rw [e, lapl_wave h.smooth h.lap hz, lapl_Rk ζ s hz]; ring
  have hF : IsPrim ψ s 1 ζ F := hF0
  -- the three walls and the comparisons at the cusps
  have G1 := isPrim_mob h hF (a := 1) (b := -1) (c := 0) (d := 1) (by norm_num) (by simp)
  have G2 := isPrim_mob h hF (a := 0) (b := -1) (c := 1) (d := 1) (by norm_num) (by simpa using hζ.ne')
  have G3 := isPrim_mob h hF (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) (by simpa using hζ.ne')
  have G4 := isPrim_mob h hF (a := -1) (b := 0) (c := 1) (d := -1) (by norm_num) (by
    push_cast; intro h0; linarith)
  obtain ⟨A0, A1, hA0, hA1, hA⟩ := wall_limits h hF
  obtain ⟨B0, B1, hB0, hB1, hB⟩ := wall_limits h G1
  obtain ⟨C0, C1, hC0, hC1, hC⟩ := wall_limits h G2
  -- the cusp at `∞`
  have e1 : A1 = B1 := by
    refine cusp_limits h G1 (hA1.congr fun T => ?_) hB1
    congr 1; push_cast; ring
  -- the cusp at `0`
  have e2 : C1 = A0 := by
    refine cusp_limits h G3 (hC1.congr' ?_) ((hA0.comp tendsto_inv_atTop_right).congr' ?_)
    · filter_upwards with T
      congr 1; push_cast; ring_nf
    · filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [Function.comp]
      congr 1
      have h1 := hTI T hT.ne'
      have h2 : ((1 : ℤ) : ℂ) * ((T : ℂ) * I) + ((0 : ℤ) : ℂ) ≠ 0 := by simpa using hI T hT.ne'
      rw [eq_div_iff h2]
      push_cast at h1 ⊢
      linear_combination h1
  -- the cusp at `−1`
  have e3 : B0 = C0 := by
    refine cusp_limits h G4 ((hB0.comp tendsto_inv_atTop_right).congr' ?_) ((hC0.comp tendsto_inv_atTop_right).congr' ?_)
    · filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [Function.comp]
      congr 1
      have h1 := hTI T hT.ne'
      have h2 : ((1 : ℤ) : ℂ) * (1 + (T : ℂ) * I) + ((-1 : ℤ) : ℂ) ≠ 0 := by simpa using hI T hT.ne'
      have h3 : ((0 : ℤ) : ℂ) * (((T⁻¹ : ℝ) : ℂ) * I) + ((1 : ℤ) : ℂ) ≠ 0 := by simp
      rw [div_eq_div_iff h3 h2]
      push_cast at h1 ⊢
      linear_combination h1
    · filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [Function.comp]
      congr 1
      have h1 := hTI T hT.ne'
      have h2 : ((1 : ℤ) : ℂ) * ((T : ℂ) * I) + ((-1 : ℤ) : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this
      have h3 : ((1 : ℤ) : ℂ) * (((T⁻¹ : ℝ) : ℂ) * I) + ((1 : ℤ) : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this
      rw [div_eq_div_iff h3 h2]
      push_cast at h1 ⊢
      linear_combination h1
  have j1 : A1 - A0 = perR ψ s ζ := by rw [hA, one_mul]
  have j2 : B1 - B0 = perR ψ s (ζ + 1) := by
    rw [hB]
    norm_num
  have j3 : C1 - C0 = (((ζ ^ 2)⁻¹ : ℝ) : ℂ) ^ s * perR ψ s (1 + 1 / ζ) := by
    rw [hC, ← perR_even ψ s (1 + 1 / ζ)]
    congr 2
    · push_cast; ring_nf
    · have h9 : 1 / ζ * ζ = 1 := by field_simp
      push_cast
      rw [div_eq_iff (by simpa using hζ.ne')]
      linear_combination -h9
  rw [← j1, ← j2, neg_mul, ← j3, e1, e2, e3]
  ring

end RH.GravityLaw.ClassicalLimit
