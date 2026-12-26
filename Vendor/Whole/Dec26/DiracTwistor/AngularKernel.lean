import Vendor.Whole.Dec26.DiracTwistor.AngularGreen

/-!
# The angular equation, solved from one pole

For `k = m + ½` the function `sin(θ/2)^(m+1)/cos(θ/2)^m` (`fac`) turns `v' + (k/sin θ + cos θ/(2 sin θ)) v = −i g` into `(fac · v)' = −i fac · g`. So the solution that is bounded at the pole `θ = 0` is an integral from
that pole (`Pair.from_pole`).

* `poleVec`: that integral as an inner product with a fixed vector of the space of square-integrable functions, so it follows limits there (`pole_tendsto`).
* `pole_bound`: up to the equator the solution is no larger than the size of `g` in that space.
* `Pair.mirror`: the reflection `θ ↦ π − θ` exchanges the two components, so the other component is the same integral from the other pole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-- The factor that solves the first-order part, `sin(θ/2)^(m+1)/cos(θ/2)^m`. -/
def fac (m : ℕ) (θ : ℝ) : ℝ := Real.sin (θ / 2) ^ (m + 1) / Real.cos (θ / 2) ^ m

theorem fac_pos (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < fac m θ := by
  obtain ⟨h1, h2⟩ := half_pos hθ
  unfold fac; positivity

theorem fac_deriv (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : HasDerivAt (fac m) (((m + 1 / 2) / Real.sin θ + Real.cos θ / (2 * Real.sin θ)) * fac m θ) θ := by
  obtain ⟨h1, h2⟩ := half_pos hθ
  refine (((sin_half_deriv θ).fun_pow (m + 1)).fun_div ((cos_half_deriv θ).fun_pow m) (pow_pos h2 m).ne').congr_deriv ?_
  rw [fac, sin_half θ, cos_half θ]
  have h3 := half_sq θ
  set s := Real.sin (θ / 2)
  set c := Real.cos (θ / 2)
  have hx : (((m : ℝ) + 1 / 2) / (2 * s * c) + (c ^ 2 - s ^ 2) / (2 * (2 * s * c))) * (s ^ (m + 1) / c ^ m) = (2 * m + 1 + c ^ 2 - s ^ 2) / 4 * (s ^ m / (c ^ m * c)) := by field_simp; ring
  rw [hx]
  rcases m with _ | m
  · simp only [Nat.cast_zero, pow_zero, Nat.zero_add, zero_mul]
    push_cast
    field_simp
    linear_combination (2 : ℝ) * h3
  · simp only [Nat.add_sub_cancel]
    rw [show (2 * ((m + 1 : ℕ) : ℝ) + 1 + c ^ 2 - s ^ 2) = 2 * ((m + 2) * c ^ 2 + (m + 1) * s ^ 2) by push_cast; linear_combination (-(2 * m + 3)) * h3]
    push_cast
    field_simp
    ring

theorem fac_cont (m : ℕ) : ContinuousOn (fac m) (Ioo 0 Real.pi) := fun θ hθ => (fac_deriv m hθ).continuousAt.continuousWithinAt

theorem fac_mono (m : ℕ) {x y : ℝ} (hx : x ∈ Ioo 0 Real.pi) (hy : y ∈ Ioo 0 Real.pi) (h : x ≤ y) : fac m x ≤ fac m y := by
  obtain ⟨x1, x2⟩ := half_pos hx
  obtain ⟨y1, y2⟩ := half_pos hy
  have s : Real.sin (x / 2) ≤ Real.sin (y / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) (by linarith [hy.2]) (by linarith)
  have c : Real.cos (y / 2) ≤ Real.cos (x / 2) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2, Real.pi_pos]) (by linarith)
  unfold fac
  gcongr

theorem fac_zero (m : ℕ) : Tendsto (fac m) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fac m) 0 := by
    unfold fac
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h0 : fac m 0 = 0 := by simp [fac]
  have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [h0] at this

/-- On `(0, θ)` the factor squared over `sin` is bounded. -/
theorem fac_sq_le (m : ℕ) {t θ : ℝ} (ht : t ∈ Ioo 0 θ) (hθ : θ < Real.pi) : fac m t ^ 2 / Real.sin t ≤ 1 / (2 * Real.cos (θ / 2) ^ (2 * m + 1)) := by
  have htπ : t ∈ Ioo 0 Real.pi := ⟨ht.1, ht.2.trans hθ⟩
  obtain ⟨x1, x2⟩ := half_pos htπ
  obtain ⟨y1, y2⟩ := half_pos (θ := θ) ⟨ht.1.trans ht.2, hθ⟩
  have c : Real.cos (θ / 2) ≤ Real.cos (t / 2) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [Real.pi_pos]) (by linarith [ht.2])
  have e : fac m t ^ 2 / Real.sin t = Real.sin (t / 2) ^ (2 * m + 1) / (2 * Real.cos (t / 2) ^ (2 * m + 1)) := by
    rw [fac, sin_half t]; field_simp; ring
  rw [e]
  have h1 : Real.sin (t / 2) ^ (2 * m + 1) ≤ 1 := pow_le_one₀ x1.le (Real.sin_le_one _)
  gcongr

variable {k : ℝ} {u v g₁ g₂ : ℝ → ℂ}

theorem intervalIntegrable_of_bdd {f : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Ioo a b)) (hC : ∀ t ∈ Ioo a b, ‖f t‖ ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) C ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hC))

/-- **The second component is an integral from the pole `θ = 0`.** -/
theorem Pair.from_pole {m : ℕ} (h : Pair (m + 1 / 2) u v g₁ g₂) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    v θ * (fac m θ : ℂ) = ∫ t in (0 : ℝ)..θ, -Complex.I * g₁ t * (fac m t : ℂ) := by
  obtain ⟨B, hB⟩ := h.bdd
  have sub : ∀ t ∈ Ioo 0 θ, t ∈ Ioo 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans hθ.2⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB θ hθ).1
  have hf : ∀ t ∈ Ioo 0 θ, ‖(fac m t : ℂ)‖ ≤ fac m θ := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fac_pos m (sub t ht))]
    exact fac_mono m (sub t ht) hθ ht.2.le
  have hd : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt (fun x => v x * (fac m x : ℂ)) (-Complex.I * g₁ t * (fac m t : ℂ)) t := fun t ht => by
    refine ((h.dv t ht).fun_mul (fac_deriv m ht).ofReal_comp).congr_deriv ?_
    push_cast; ring
  have hint : IntervalIntegrable (fun t => -Complex.I * g₁ t * (fac m t : ℂ)) volume 0 θ := by
    refine intervalIntegrable_of_bdd (C := B * fac m θ) hθ.1.le ?_ fun t ht => ?_
    · exact ((continuousOn_const.mul (h.c₁.mono sub)).mul (Complex.continuous_ofReal.comp_continuousOn ((fac_cont m).mono sub)))
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact mul_le_mul (hB t (sub t ht)).2.2.1 (hf t ht) (norm_nonneg _) hB0
  have l0 : Tendsto (fun x => v x * (fac m x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => B * |fac m x|) ?_ (by simpa using (fac_zero m).abs.const_mul B)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x hx).2.1 (abs_nonneg _)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hθ.1 (fun t ht => hd t (sub t ht)) hint l0 ((hd θ hθ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [this, sub_zero]

/-- **The reflection of the sphere** exchanges the components. -/
theorem Pair.mirror (h : Pair k u v g₁ g₂) : Pair k (fun θ => v (Real.pi - θ)) (fun θ => u (Real.pi - θ)) (fun θ => -g₂ (Real.pi - θ)) (fun θ => -g₁ (Real.pi - θ)) := by
  have hr : ∀ θ ∈ Ioo 0 Real.pi, Real.pi - θ ∈ Ioo 0 Real.pi := fun θ hθ => ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hrc : ContinuousOn (fun θ : ℝ => Real.pi - θ) (Ioo 0 Real.pi) := by fun_prop
  have hd : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => Real.pi - x) (-1) θ := fun θ => by simpa using (hasDerivAt_id' θ).const_sub Real.pi
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, (h.c₂.comp hrc hr).neg, (h.c₁.comp hrc hr).neg, ?_⟩
  · refine ((h.dv _ (hr θ hθ)).scomp θ (hd θ)).congr_deriv ?_
    rw [Real.sin_pi_sub, Real.cos_pi_sub, Complex.real_smul]
    push_cast; ring
  · refine ((h.du _ (hr θ hθ)).scomp θ (hd θ)).congr_deriv ?_
    rw [Real.sin_pi_sub, Real.cos_pi_sub, Complex.real_smul]
    push_cast; ring
  · obtain ⟨B, hB⟩ := h.bdd
    exact ⟨B, fun θ hθ => by obtain ⟨b1, b2, b3, b4⟩ := hB _ (hr θ hθ); exact ⟨b2, b1, by rwa [norm_neg], by rwa [norm_neg]⟩⟩

/-! ## The integral as an inner product -/

/-- Square-integrable functions of the angle. -/
abbrev One := Lp ℂ 2 angν

/-- The function that carries the integral from the pole up to `θ`. -/
def poleFun (m : ℕ) (θ t : ℝ) : ℂ := (Ioo 0 θ).indicator (fun t => Complex.I * ((fac m t / √(Real.sin t) : ℝ) : ℂ)) t

theorem fac_div_sq (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : (fac m t / √(Real.sin t)) ^ 2 = fac m t ^ 2 / Real.sin t := by
  rw [div_pow, Real.sq_sqrt (Real.sin_pos_of_mem_Ioo ht).le]

theorem fac_div_cont (m : ℕ) : ContinuousOn (fun t => fac m t / √(Real.sin t)) (Ioo 0 Real.pi) :=
  (fac_cont m).div (Real.continuous_sqrt.comp Real.continuous_sin).continuousOn fun _ ht => (Real.sqrt_pos.2 (Real.sin_pos_of_mem_Ioo ht)).ne'

theorem poleFun_mem (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : MemLp (poleFun m θ) 2 angν := by
  have sub : Ioo 0 θ ⊆ Ioo 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans hθ.2⟩
  obtain ⟨y1, y2⟩ := half_pos hθ
  set D := 1 / (2 * Real.cos (θ / 2) ^ (2 * m + 1)) with hD
  have hD0 : 0 < D := by positivity
  have hm : AEStronglyMeasurable (poleFun m θ) angν := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (fac_div_cont m))).aestronglyMeasurable measurableSet_Ioo)
  refine MemLp.of_bound hm (√D) (ae_of_all _ fun t => ?_)
  unfold poleFun
  by_cases ht : t ∈ Ioo 0 θ
  · rw [indicator_of_mem ht, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [fac_div_sq m (sub ht)]
    exact fac_sq_le m ht hθ.2
  · rw [indicator_of_notMem ht, norm_zero]; positivity

/-- The vector of the integral. -/
def poleVec (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : One := (poleFun_mem m hθ).toLp

theorem poleVec_inner (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (h : One) : ⟪poleVec m hθ, h⟫_ℂ = ∫ t in (0 : ℝ)..θ, -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ) := by
  have sub : Ioo 0 θ ⊆ Ioo 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans hθ.2⟩
  rw [L2.inner_def, intervalIntegral.integral_of_le hθ.1.le, integral_Ioc_eq_integral_Ioo]
  have e : ∫ t, ⟪poleVec m hθ t, h t⟫_ℂ ∂angν = ∫ t, (Ioo 0 θ).indicator (fun t => -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ)) t ∂angν := by
    refine integral_congr_ae ?_
    filter_upwards [(poleFun_mem m hθ).coeFn_toLp] with t ht
    rw [poleVec, ht, poleFun]
    by_cases h1 : t ∈ Ioo 0 θ
    · rw [indicator_of_mem h1, indicator_of_mem h1, RCLike.inner_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    · rw [indicator_of_notMem h1, indicator_of_notMem h1, inner_zero_left]
  rw [e, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left sub]

/-- **Up to the equator the integral is no larger than the vector**: `‖poleVec‖ ≤ fac`. -/
theorem poleVec_norm (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (h2 : θ ≤ Real.pi / 2) : ‖poleVec m hθ‖ ≤ fac m θ := by
  have sub : ∀ t ∈ Ioo 0 θ, t ∈ Ioo 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans hθ.2⟩
  refine le_of_sq_le_sq ?_ (fac_pos m hθ).le
  -- the square of the factor grows faster than the integrand
  have hd : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt (fun x => fac m x ^ 2) ((2 * m + 1 + Real.cos t) * (fac m t ^ 2 / Real.sin t)) t := fun t ht => by
    have hs := (Real.sin_pos_of_mem_Ioo ht).ne'
    refine ((fac_deriv m ht).fun_pow 2).congr_deriv ?_
    push_cast; field_simp
  have cont : ContinuousOn (fun t => fac m t ^ 2 / Real.sin t) (Ioo 0 θ) :=
    (((fac_cont m).mono sub).pow 2).div Real.continuous_sin.continuousOn fun t ht => (Real.sin_pos_of_mem_Ioo (sub t ht)).ne'
  obtain ⟨y1, y2⟩ := half_pos hθ
  set D := 1 / (2 * Real.cos (θ / 2) ^ (2 * m + 1)) with hD
  have pos : ∀ t ∈ Ioo 0 θ, 0 ≤ fac m t ^ 2 / Real.sin t := fun t ht => div_nonneg (sq_nonneg _) (Real.sin_pos_of_mem_Ioo (sub t ht)).le
  have i1 : IntegrableOn (fun t => fac m t ^ 2 / Real.sin t) (Ioo 0 θ) :=
    Integrable.of_bound (cont.aestronglyMeasurable measurableSet_Ioo) D ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pos t ht)]; exact fac_sq_le m ht hθ.2))
  have i2 : IntegrableOn (fun t => (2 * m + 1 + Real.cos t) * (fac m t ^ 2 / Real.sin t)) (Ioo 0 θ) :=
    Integrable.of_bound (((by fun_prop : Continuous fun t : ℝ => 2 * (m : ℝ) + 1 + Real.cos t).continuousOn.mul cont).aestronglyMeasurable measurableSet_Ioo) ((2 * m + 2) * D)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pos t ht)]
        refine mul_le_mul ?_ (fac_sq_le m ht hθ.2) (pos t ht) (by positivity)
        rw [abs_le]
        constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  have total : ∫ t in Ioo 0 θ, (2 * m + 1 + Real.cos t) * (fac m t ^ 2 / Real.sin t) = fac m θ ^ 2 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hθ.1 (fun t ht => hd t (sub t ht)) (by rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hθ.1.le])
      (by simpa using (fac_zero m).pow 2) ((hd θ hθ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rwa [intervalIntegral.integral_of_le hθ.1.le, integral_Ioc_eq_integral_Ioo, sub_zero] at this
  have norm_eq : ‖poleVec m hθ‖ ^ 2 = ∫ t in Ioo 0 θ, fac m t ^ 2 / Real.sin t := by
    have h3 : ((‖poleVec m hθ‖ ^ 2 : ℝ) : ℂ) = ((∫ t in Ioo 0 θ, fac m t ^ 2 / Real.sin t : ℝ) : ℂ) := by
      have h4 : ((‖poleVec m hθ‖ ^ 2 : ℝ) : ℂ) = ⟪poleVec m hθ, poleVec m hθ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h4, L2.inner_def, show ((∫ t in Ioo 0 θ, fac m t ^ 2 / Real.sin t : ℝ) : ℂ) = ∫ t in Ioo 0 θ, ((fac m t ^ 2 / Real.sin t : ℝ) : ℂ) from integral_ofReal.symm]
      have e : ∫ t, ⟪poleVec m hθ t, poleVec m hθ t⟫_ℂ ∂angν = ∫ t, (Ioo 0 θ).indicator (fun t => ((fac m t ^ 2 / Real.sin t : ℝ) : ℂ)) t ∂angν := by
        refine integral_congr_ae ?_
        filter_upwards [(poleFun_mem m hθ).coeFn_toLp] with t ht
        rw [poleVec, ht, poleFun]
        by_cases h1 : t ∈ Ioo 0 θ
        · rw [indicator_of_mem h1, indicator_of_mem h1, RCLike.inner_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, ← fac_div_sq m (sub t h1)]
          push_cast
          linear_combination (-((fac m t : ℂ) / (√(Real.sin t) : ℝ)) ^ 2) * Complex.I_mul_I
        · rw [indicator_of_notMem h1, indicator_of_notMem h1, inner_zero_left]
      rw [e, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left (fun t ht => sub t ht)]
    exact_mod_cast h3
  rw [norm_eq, ← total]
  refine setIntegral_mono_on i1 i2 measurableSet_Ioo fun t ht => ?_
  have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have := pos t ht
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) this, mul_nonneg hc this]

end RH.DiracTwistor
