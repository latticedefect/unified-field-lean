import Vendor.Whole.Dec30.EinsteinLimit.VacDefs
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tools for the velocity at one time

* **`exists_test_near`**: every continuous function of period `L` is a uniform limit of smooth ones of period `L`: its mean against a narrow bump is smooth, near it, and has the same period.
* **`XF_norm_sqrt`**: the size of the operator `𝒳` of a field with weights: `C H (√N √energy + N ‖F‖)`. The gradients of different points add up in the square, so the energy comes with `√N` and not with `N`. With `ħ N ≤ 1` and `ħ² N · energy` bounded, `ħ ‖𝒳 F‖` is bounded
  (`XF_scaled`): what makes the current of two nearby states of bounded energy nearly the same (`current_diff`).
* `drift_le`, `mean_real`: if `m` moves slowly and `m − J` is the derivative of a small function, up to small terms, then `m` is near `J` at the first time.

Used by name: `ContDiffBump.dist_normed_convolution_le`, `HasCompactSupport.contDiff_convolution_left` (Mathlib), `Current.XF_ae`, `XF_anti`, `Current.integral_grad2` (`OnlyCurrent.lean`), `Fld.bounds`, `xj_eq` (`OnlyCurrentOne.lean`), `norm_sq_int` (`RootIILimit/ConeBond.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

open Current

variable {N : ℕ}

/-! ## 1. Smooth periodic functions are dense -/

theorem uniformContinuous_periodic {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g L) : UniformContinuous g := by
  haveI : Fact (0 < L) := ⟨hL⟩
  have h1 : Continuous (hp.lift : AddCircle L → ℝ) := continuous_coinduced_dom.2 hg
  exact (CompactSpace.uniformContinuous_of_continuous h1).comp (uniformContinuous_addMonoidHom_of_continuous (f := QuotientAddGroup.mk' (AddSubgroup.zmultiples L)) (AddCircle.continuous_mk' L))

/-- **Smooth periodic functions are dense** in the continuous ones of the same period. -/
theorem exists_test_near {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g L) {ε : ℝ} (hε : 0 < ε) : ∃ h : Test L, ∀ x, |h.1 x - g x| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 (uniformContinuous_periodic hL hg hp) ε hε
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : ℝ), φ.rOut = δ := ⟨⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩, rfl⟩
  refine ⟨⟨convolution (φ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume, φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hg.locallyIntegrable, fun x => ?_⟩, fun x => ?_⟩
  · simp only [convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [show x + L - t = x - t + L by ring, hp]
  · rw [← Real.dist_eq]
    exact φ.dist_normed_convolution_le hg.aestronglyMeasurable fun y hy => (hd (by rw [← hφ]; exact hy)).le

/-! ## 2. The size of the operator of a field -/

theorem xj_le {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (F : Core N) (j : Fin N) (z : Fin N → ℍ), ‖xj (vf χ α β) j F.1 z‖ ≤ C * (‖comp F.1 (some (j, true)) z‖ + ‖comp F.1 (some (j, false)) z‖ + ‖F.1 (cz z)‖) := by
  obtain ⟨C, h0, h1, h2, h3⟩ := (fld_vf hχ α β).bounds
  refine ⟨C, h0, fun N F j z => ?_⟩
  rw [xj_eq _ (IsCore.c1 F.2)]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _)) (mul_le_mul_of_nonneg_right (h2 _) (norm_nonneg _))) (mul_le_mul_of_nonneg_right (h3 _) (norm_nonneg _))

/-- `(∑_j (a_j + b_j + f))² ≤ 4 N ∑_j (a_j² + b_j²) + 2 N² f²`. -/
theorem sq_sum_add_le (a b : Fin N → ℝ) (f : ℝ) : (∑ j, (a j + b j + f)) ^ 2 ≤ 4 * N * ∑ j, (a j ^ 2 + b j ^ 2) + 2 * (N : ℝ) ^ 2 * f ^ 2 := by
  have h1 : ∑ j, (a j + b j + f) = ∑ j, (a j + b j) + N * f := by rw [Finset.sum_add_distrib]; simp
  have h2 : (∑ j, (a j + b j)) ^ 2 ≤ N * ∑ j, (a j + b j) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun j => a j + b j)
    simpa using this
  have h3 : ∑ j, (a j + b j) ^ 2 ≤ 2 * ∑ j, (a j ^ 2 + b j ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (a j - b j)]
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) N)
  rw [h1]
  nlinarith [sq_nonneg (∑ j, (a j + b j) - N * f)]

/-- **The size of the operator of a field**, with the root of the number of points at the energy. -/
theorem XF_norm_sqrt {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (h : Fin N → ℝ) (H : ℝ), (∀ j, |h j| ≤ H) →
    ∀ F : Core N, ‖XF hχ α β h F‖ ≤ C * H * (√N * √(∑ j, ∫ z, grad2 F j z ∂muN N) + N * ‖cv none F‖) := by
  obtain ⟨C, h0, hC⟩ := xj_le hχ α β
  refine ⟨2 * C, by positivity, fun N h H hH F => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : XF hχ α β h F = 0 := by
      refine Lp.ext ?_
      filter_upwards [XF_ae hχ α β h F, Lp.coeFn_zero ℂ 2 (muN 0)] with z a b
      rw [a, b]; simp
    rw [this, norm_zero]; simp
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH ⟨0, hN⟩)
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ j, ∫ z, grad2 F j z ∂muN N := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ sum_grad2_nonneg F
  rw [← hG]
  obtain ⟨e1, i1⟩ := norm_sq_int (XF_ae hχ α β h F)
  have hp : ∀ z, ‖∑ j, (h j : ℂ) * xj (vf χ α β) j F.1 z‖ ^ 2 ≤ (C * H) ^ 2 * (4 * N * ∑ j, grad2 F j z + 2 * (N : ℝ) ^ 2 * ‖F.1 (cz z)‖ ^ 2) := fun z => by
    have a1 : ‖∑ j, (h j : ℂ) * xj (vf χ α β) j F.1 z‖ ≤ C * H * ∑ j : Fin N, (‖comp F.1 (some (j, true)) z‖ + ‖comp F.1 (some (j, false)) z‖ + ‖F.1 (cz z)‖) := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm C H, mul_assoc]
      exact mul_le_mul (hH j) (hC N F j z) (norm_nonneg _) hH0
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_sum_add_le _ _ _) (by positivity)
  have i2 : Integrable (fun z => ∑ j, grad2 F j z) (muN N) := integrable_finsetSum _ fun j _ => int_grad2 F j
  have i3 := ((i2.const_mul (4 * (N : ℝ))).add ((int_F F).const_mul (2 * (N : ℝ) ^ 2))).const_mul ((C * H) ^ 2)
  have h1 : ‖XF hχ α β h F‖ ^ 2 ≤ (C * H) ^ 2 * (4 * N * G + 2 * (N : ℝ) ^ 2 * ‖cv none F‖ ^ 2) := by
    rw [e1]
    refine (integral_mono i1 i3 hp).trans (le_of_eq ?_)
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (i2.const_mul _) ((int_F F).const_mul _), integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => int_grad2 F j, ← hG, ← norm_F_sq]
  have h2 : 0 ≤ √(N : ℝ) * √G := by positivity
  have h3 : (√(N : ℝ) * √G) ^ 2 = N * G := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hG0]
  have h4 : 0 ≤ (N : ℝ) * ‖cv none F‖ := by positivity
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  have h5 : (2 * C * H * (√(N : ℝ) * √G + N * ‖cv none F‖)) ^ 2 = (C * H) ^ 2 * (4 * (√(N : ℝ) * √G + N * ‖cv none F‖) ^ 2) := by ring
  rw [h5]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_sq, h3]
  nlinarith [mul_nonneg h2 h4, mul_pow (N : ℝ) ‖cv none F‖ 2, sq_nonneg ((N : ℝ) * ‖cv none F‖)]

/-- The operator is linear in the weights. -/
theorem XF_sub_wts {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (g h : Fin N → ℝ) (F : Core N) : XF hχ α β g F - XF hχ α β h F = XF hχ α β (fun j => g j - h j) F := by
  refine Lp.ext ?_
  filter_upwards [XF_ae hχ α β g F, XF_ae hχ α β h F, XF_ae hχ α β (fun j => g j - h j) F, Lp.coeFn_sub (XF hχ α β g F) (XF hχ α β h F)] with z a b c d
  rw [d, Pi.sub_apply, a, b, c, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- **In the units of the classical lattice the operator is bounded on states of bounded kinetic energy.** -/
theorem XF_scaled {L : ℝ} (hL : 0 < L) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ħ H E : ℝ) (h : Fin (n + 1) → ℝ) (F : Core (n + 1)), 0 < ħ → ħ * ((n : ℝ) + 1) ≤ 1 → (∀ j, |h j| ≤ H) →
    ħ ^ 2 * dens₀ L n * ∑ j, ∫ z, grad2 F j z ∂muN (n + 1) ≤ E → ħ * ‖XF hχ α β h F‖ ≤ C * H * (√(2 * L * E) + ‖cv none F‖) := by
  obtain ⟨C, hC0, hC⟩ := XF_norm_sqrt hχ α β
  refine ⟨C, hC0, fun n ħ H E h F hħ hn hH hE => ?_⟩
  have h1 := hC (n + 1) h H hH F
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ j, ∫ z, grad2 F j z ∂muN (n + 1) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ sum_grad2_nonneg F
  rw [← hG] at h1 hE
  have h2 : ħ * (√((n + 1 : ℕ) : ℝ) * √G) ≤ √(2 * L * E) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hG0]
    have : ħ ^ 2 * (((n + 1 : ℕ) : ℝ) * G) = 2 * L * (ħ ^ 2 * dens₀ L n * G) := by rw [dens₀]; push_cast; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have h3 : ħ * (((n + 1 : ℕ) : ℝ) * ‖cv none F‖) ≤ ‖cv none F‖ := by
    rw [← mul_assoc]; push_cast
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  calc ħ * ‖XF hχ α β h F‖ ≤ ħ * (C * H * (√((n + 1 : ℕ) : ℝ) * √G + ((n + 1 : ℕ) : ℝ) * ‖cv none F‖)) := mul_le_mul_of_nonneg_left h1 hħ.le
    _ = C * H * (ħ * (√((n + 1 : ℕ) : ℝ) * √G) + ħ * (((n + 1 : ℕ) : ℝ) * ‖cv none F‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)

/-- The currents of two functions differ by their distance times the two sizes of the operator. -/
theorem current_diff {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F G : Core N) :
    ‖⟪cv none F, XF hχ α β h F⟫_ℂ - ⟪cv none G, XF hχ α β h G⟫_ℂ‖ ≤ ‖cv none F - cv none G‖ * (‖XF hχ α β h F‖ + ‖XF hχ α β h G‖) := by
  have e : ⟪cv none F, XF hχ α β h F⟫_ℂ - ⟪cv none G, XF hχ α β h G⟫_ℂ = ⟪cv none F - cv none G, XF hχ α β h F⟫_ℂ - ⟪XF hχ α β h G, cv none F - cv none G⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, XF_anti hχ α β h F G, XF_anti hχ α β h G G]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (cv none F - cv none G) (XF hχ α β h F)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (XF hχ α β h G) (cv none F - cv none G)
  nlinarith

/-! ## 3. Two lemmas on functions of the time -/

/-- A function moves at most by the integral of a bound of its derivative. -/
theorem drift_le {a b A : ℝ} {f f' q : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (cq : ContinuousOn q (Icc a b)) (h : ∀ t ∈ Icc a b, |f' t| ≤ A + q t) :
    ∀ t ∈ Icc a b, |f t - f a| ≤ A * (t - a) + ∫ s in a..t, q s := by
  intro t ht
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ → ℝ, q₁ = IccExtend hab ((Icc a b).restrict q) := ⟨_, rfl⟩
  have cq₁ : Continuous q₁ := hq₁ ▸ (continuousOn_iff_continuous_restrict.1 cq).Icc_extend'
  have eq : ∀ t ∈ Icc a b, q₁ t = q t := fun t ht => by rw [hq₁, IccExtend_of_mem hab _ ht]; rfl
  have dB : ∀ t, HasDerivAt (fun t => A * (t - a) + ∫ s in a..t, q₁ s) (A * 1 + q₁ t) t := fun t => (((hasDerivAt_id t).sub_const a).const_mul A).add (cq₁.integral_hasStrictDerivAt a t).hasDerivAt
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => f t - f a) (f' := f') (a := a) (b := b) (fun t ht => (hf t ht).continuousWithinAt.sub continuousWithinAt_const)
    (fun t ht => ((hf t ⟨ht.1, ht.2.le⟩).sub_const (f a)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) (B := fun t => A * (t - a) + ∫ s in a..t, q₁ s) (B' := fun t => A * 1 + q₁ t)
    (by simp) (fun t _ => (dB t).continuousAt.continuousWithinAt) (fun t _ => (dB t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs, mul_one, eq t ⟨ht.1, ht.2.le⟩]; exact h t ⟨ht.1, ht.2.le⟩) ht
  have e3 : ∫ s in a..t, q₁ s = ∫ s in a..t, q s := intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le ht.1] at hs; exact eq s ⟨hs.1, hs.2.trans ht.2⟩
  rw [e3] at hfin
  exact hfin

/-- **The value at the first time from the mean over an interval.** `m` moves slowly, `J` stays near its first value, and `m − J` is up to `q` the derivative of `G`. -/
theorem mean_real {a b A Ω : ℝ} {m m' G G' J q : ℝ → ℝ} (hab : a ≤ b) (hA : 0 ≤ A) (hm : ∀ t ∈ Icc a b, HasDerivWithinAt m (m' t) (Icc a b) t) (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G (G' t) (Icc a b) t)
    (cq : ContinuousOn q (Icc a b)) (q0 : ∀ t ∈ Icc a b, 0 ≤ q t) (h1 : ∀ t ∈ Icc a b, |m' t| ≤ A + q t) (h2 : ∀ t ∈ Icc a b, |G' t - m t + J t| ≤ q t) (h3 : ∀ t ∈ Icc a b, |J t - J a| ≤ Ω) :
    (b - a) * |m a - J a| ≤ |G a| + |G b| + (b - a) * (A * (b - a) + Ω) + (1 + (b - a)) * ∫ t in a..b, q t := by
  have iq : ∀ t ∈ Icc a b, IntervalIntegrable q volume a t ∧ IntervalIntegrable q volume t b := fun t ht =>
    ⟨ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact cq.mono (Icc_subset_Icc_right ht.2)), ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.2]; exact cq.mono (Icc_subset_Icc_left ht.1))⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ t in a..b, q t := ⟨_, rfl⟩
  have d1 := drift_le hab hm cq h1
  have d2 : ∀ t ∈ Icc a b, |m t - m a| ≤ A * (b - a) + I := fun t ht => by
    refine (d1 t ht).trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hA) ?_)
    rw [hI, ← intervalIntegral.integral_add_adjacent_intervals (iq t ht).1 (iq t ht).2]
    have := intervalIntegral.integral_nonneg (μ := volume) ht.2 fun s hs => q0 s ⟨ht.1.trans hs.1, hs.2⟩
    linarith
  have key := drift_le (A := A * (b - a) + I + Ω) hab (f := fun t => G t - (m a - J a) * (t - a)) (f' := fun t => G' t - (m a - J a) * 1)
    (fun t ht => (hG t ht).sub ((((hasDerivAt_id t).sub_const a).const_mul (m a - J a)).hasDerivWithinAt)) cq (fun t ht => by
      have e : G' t - (m a - J a) * 1 = (G' t - m t + J t) + (m t - m a) - (J t - J a) := by ring
      rw [e]
      have k1 := abs_sub ((G' t - m t + J t) + (m t - m a)) (J t - J a)
      have k2 := abs_add_le (G' t - m t + J t) (m t - m a)
      linarith [h2 t ht, d2 t ht, h3 t ht]) b (right_mem_Icc.2 hab)
  rw [← hI] at key ⊢
  have e2 : (b - a) * |m a - J a| = |(m a - J a) * (b - a)| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hab), mul_comm]
  have e3 : (m a - J a) * (b - a) = G b - G a - (G b - (m a - J a) * (b - a) - (G a - (m a - J a) * (a - a))) := by ring
  rw [e2, e3]
  have k1 := abs_sub (G b - G a) (G b - (m a - J a) * (b - a) - (G a - (m a - J a) * (a - a)))
  have k2 := abs_sub (G b) (G a)
  linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_test_near
#print axioms RH.GravityLaw.EinsteinLimit.XF_norm_sqrt
#print axioms RH.GravityLaw.EinsteinLimit.XF_scaled
#print axioms RH.GravityLaw.EinsteinLimit.current_diff
#print axioms RH.GravityLaw.EinsteinLimit.mean_real
