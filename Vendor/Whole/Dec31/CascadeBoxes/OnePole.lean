import Vendor.Whole.Dec31.CascadeBoxes.SphereField

/-!
# The sphere allows only one pole

Tom, 2026-12-31: "Go after them". The box is from Emad Mostaque's CASCADE (`Physics/Scalar/Selection.lean`, `smooth_closed_selection`). On a line a second pole makes a ghost (`second_pole_breaks`, `RH.TurokRecent.two_pole`); here it is so on the sphere, in every dimension from one, and the argument uses only the mirror.

**In plain words.** A field with two masses `s < t` in one propagator has the correlation `1/(E + s) − 1/(E + t)`, up to a positive factor. Take a wave `n` on one side of the mirror and test with what makes it, at the mass `s`. The first part of the correlation with the image is the product of `n` with its image, zero: they are on two sides. The second part is `(t − s)²` times the correlation of `n` with its image at the mass `t`, which is not negative, and for some `n` positive. So the difference is negative: the field is a ghost.

* `approx`: every test is near one that has a potential. `cov_add`, `cov_smul`: so the correlation is a form.
* **`ghost`**: the identity, for any space with a mirror and two energies that differ by a multiple of a form `q`.
* `tilt`: on the sphere the correlation of a test with its image is not always zero.
* **`sphere_one_pole`**: on the sphere of any dimension `d ≥ 1`, for `0 < s < t`, there is a test on one side for which the two-pole correlation with its image is negative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CascadeBoxes

open Set Filter MeasureTheory

open scoped Topology InnerProductSpace ContDiff Pointwise

/-! ## 1. The correlation is a form -/

section form
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The test that has the potential `u`. -/
def pot (u : V) : V →L[ℝ] ℝ := innerSL ℝ u

theorem pot_apply (u v : V) : pot u v = ⟪u, v⟫_ℝ := rfl

/-- **Every test is near one that has a potential.** -/
theorem approx (f : V →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ u : V, ‖f - pot u‖ < ε := by
  obtain ⟨F, hF⟩ : ∃ F : UniformSpace.Completion V →L[ℝ] ℝ, ∀ v : V, F v = f v :=
    ⟨f.extend (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := V)), fun v =>
      ContinuousLinearMap.extend_eq f (e := UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := V)) (UniformSpace.Completion.denseRange_coe) (UniformSpace.Completion.isUniformInducing_coe V) v⟩
  obtain ⟨y, hy⟩ : ∃ y : UniformSpace.Completion V, ∀ x, ⟪y, x⟫_ℝ = F x := ⟨(InnerProductSpace.toDual ℝ _).symm F, fun x => InnerProductSpace.toDual_symm_apply⟩
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := V)) y (ε / 2) (by positivity)
  refine ⟨u, lt_of_le_of_lt ((f - pot u).opNorm_le_bound (by positivity : 0 ≤ ε / 2) fun v => ?_) (by linarith)⟩
  have e : (f - pot u) v = ⟪y - u, (v : UniformSpace.Completion V)⟫_ℝ := by
    rw [inner_sub_left, hy, hF, UniformSpace.Completion.inner_coe]; rfl
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [UniformSpace.Completion.norm_coe]
  exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact hu.le) (norm_nonneg _)

theorem cov_comm (f g : V →L[ℝ] ℝ) : cov f g = cov g f := by rw [cov, cov, add_comm f g, norm_sub_rev]

theorem continuous_cov (f : V →L[ℝ] ℝ) : Continuous fun g : V →L[ℝ] ℝ => cov f g := by unfold cov; fun_prop

theorem dense_pot : DenseRange (pot (V := V)) := Metric.denseRange_iff.2 fun f ε hε => by
  obtain ⟨u, hu⟩ := approx f hε
  exact ⟨u, by rwa [dist_eq_norm]⟩

/-- The correlation with a test that has a potential is the value on the potential. -/
theorem cov_pot (f : V →L[ℝ] ℝ) (u : V) : cov f (pot u) = f u := by
  refine (dense_pot (V := V)).induction_on (p := fun f => cov f (pot u) = f u) f ?_ fun w => ?_
  · refine isClosed_eq ?_ (ContinuousLinearMap.apply ℝ ℝ u).continuous
    exact (continuous_cov (pot u)).congr fun f => cov_comm _ _
  · rw [cov_eq (u := w) (w := u) (fun _ => rfl) fun _ => rfl, pot_apply, pot_apply, real_inner_comm]

theorem cov_add (f g h : V →L[ℝ] ℝ) : cov (f + g) h = cov f h + cov g h := by
  refine (dense_pot (V := V)).induction_on (p := fun h => cov (f + g) h = cov f h + cov g h) h ?_ fun w => ?_
  · exact isClosed_eq (continuous_cov _) ((continuous_cov _).add (continuous_cov _))
  · rw [cov_pot, cov_pot, cov_pot]; rfl

theorem cov_smul (c : ℝ) (f h : V →L[ℝ] ℝ) : cov (c • f) h = c * cov f h := by
  refine (dense_pot (V := V)).induction_on (p := fun h => cov (c • f) h = c * cov f h) h ?_ fun w => ?_
  · exact isClosed_eq (continuous_cov _) (continuous_const.mul (continuous_cov _))
  · rw [cov_pot, cov_pot]; rfl

/-- **The ghost identity**: for `f = ⟪n, ·⟫ − δ q`, with `n` apart from its image and `q` blind to the image of `n`, the correlation with the image is `δ²` times that of `q`. -/
theorem ghost {θ : V →ₗᵢ[ℝ] V} (ht : ∀ v, θ (θ v) = v) {n : V} (h1 : ⟪n, θ n⟫_ℝ = 0) {q : V →L[ℝ] ℝ} (h2 : q (θ n) = 0) (δ : ℝ) :
    cov ((pot n - δ • q).comp θ.toContinuousLinearMap) (pot n - δ • q) = δ ^ 2 * cov (q.comp θ.toContinuousLinearMap) q := by
  have e1 : (pot n).comp θ.toContinuousLinearMap = pot (θ n) := by
    ext v
    show ⟪n, θ v⟫_ℝ = ⟪θ n, v⟫_ℝ
    rw [← θ.inner_map_map (θ n) v, ht]
  obtain ⟨p, hp⟩ : ∃ p, p = q.comp θ.toContinuousLinearMap := ⟨_, rfl⟩
  have e2 : (pot n - δ • q).comp θ.toContinuousLinearMap = pot (θ n) + (-δ) • p := by
    rw [hp, ← e1]; ext v; simp [sub_eq_add_neg]
  have pr : ∀ (g : V →L[ℝ] ℝ) (u : V), cov (pot u) g = g u := fun g u => by rw [cov_comm, cov_pot]
  have hpn : p n = 0 := by rw [hp]; exact h2
  have e3 : pot n - δ • q = pot n + (-δ) • q := by ext v; simp [sub_eq_add_neg]
  rw [e2, ← hp, e3, cov_add, cov_smul, pr, cov_comm p, cov_add, cov_smul, pr, cov_comm q p, hpn]
  simp only [add_apply, smul_apply, smul_eq_mul, h2, pot_apply, h1]; ring

end form

/-! ## 2. The sphere -/

section sphere
variable {d : ℕ} {μ : Measure (Amb d)} {s : ℝ} [hμ : Fact (Round μ)] [hs : Fact (0 < s)]

/-- **A test with a square-integrable function of class `C¹`** is small when its function is. -/
theorem test_le {ρ : Amb d → ℝ} (hm : Measurable ρ) {B : ℝ} (hB : ∀ x, |ρ x| ≤ B) {A : Set (Amb d)} (hA : MeasurableSet A) (h0 : ∀ x, x ∉ A → ρ x = 0) :
    ‖(test ρ hm hB : Wave d μ s →L[ℝ] ℝ)‖ ≤ B * √(μ.real A / s) := by
  have := hμ.out.fin
  have hs0 := hs.out
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have iu : Integrable (fun x => |u.fn x|) μ := hμ.out.integrable u.c1.continuous.abs
  have iu2 : Integrable (fun x => u.fn x ^ 2) μ := hμ.out.integrable (u.c1.continuous.pow 2)
  have h2 : s * ∫ x, u.fn x ^ 2 ∂μ ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq, engy, ← integral_const_mul]
    refine integral_mono (iu2.const_mul s) (hμ.out.integrable (continuous_dens s u.c1 u.c1)) fun x => ?_
    have : 0 ≤ ∑ a, rate a u.fn x * rate a u.fn x := Finset.sum_nonneg fun a _ => mul_self_nonneg _
    show s * u.fn x ^ 2 ≤ 1 / 2 * _ + s * (u.fn x * u.fn x)
    rw [sq]; linarith
  obtain ⟨m, hm'⟩ : ∃ m, m = ∫ x in A, |u.fn x| ∂μ := ⟨_, rfl⟩
  have h1 : ‖(test ρ hm hB : Wave d μ s →L[ℝ] ℝ) u‖ ≤ B * m := by
    show ‖∫ x, ρ x * u.fn x ∂μ‖ ≤ _
    rw [hm', ← integral_const_mul, ← integral_indicator hA]
    refine norm_integral_le_of_norm_le ((iu.const_mul B).indicator hA) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
    · rw [indicator_of_notMem hx, h0 x hx, zero_mul, norm_zero]
  have h3 : m ^ 2 ≤ μ.real A * ∫ x, u.fn x ^ 2 ∂μ := by
    obtain ⟨a, ha⟩ : ∃ a, a = μ.real A := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := ha ▸ measureReal_nonneg
    have i1 : Integrable (fun x => |u.fn x|) (μ.restrict A) := iu.integrableOn
    have i2 : Integrable (fun x => u.fn x ^ 2) (μ.restrict A) := iu2.integrableOn
    have q : 0 ≤ ∫ x in A, (a * |u.fn x| - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∫ x in A, (a * |u.fn x| - m) ^ 2 ∂μ = a * (a * (∫ x in A, u.fn x ^ 2 ∂μ) - m ^ 2) := by
      have e1 : ∀ x, (a * |u.fn x| - m) ^ 2 = a ^ 2 * u.fn x ^ 2 - 2 * a * m * |u.fn x| + m ^ 2 := fun x => by rw [← sq_abs (u.fn x)]; ring
      simp only [e1]
      have i3 : Integrable (fun x => a ^ 2 * u.fn x ^ 2 - 2 * a * m * |u.fn x|) (μ.restrict A) := (i2.const_mul _).sub (i1.const_mul _)
      rw [integral_add i3 (integrable_const _), integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, ← hm', setIntegral_const, ← ha, smul_eq_mul]; ring
    have h4 : ∫ x in A, u.fn x ^ 2 ∂μ ≤ ∫ x, u.fn x ^ 2 ∂μ := setIntegral_le_integral iu2 (ae_of_all _ fun x => sq_nonneg _)
    rw [← ha]
    rcases ha0.eq_or_lt with h5 | h5
    · have : μ.restrict A = 0 := by
        rw [ha] at h5
        exact Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h5.symm)
      rw [hm', this]; simp [← h5]
    · rw [e] at q
      have h6 := nonneg_of_mul_nonneg_right q h5
      have h7 := mul_le_mul_of_nonneg_left h4 ha0
      linarith
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine h3.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  have := mul_le_mul_of_nonneg_left h2 (measureReal_nonneg (μ := μ) (s := A))
  linarith

end sphere

/-! ## 3. The turns of the sphere -/

section turns
variable {d : ℕ}

/-- **Every linear isometry keeps the area of the sphere.** -/
theorem sph_iso (e : Amb d ≃ₗᵢ[ℝ] Amb d) : MeasurePreserving e (sph d) (sph d) := by
  refine ⟨e.continuous.measurable, Measure.ext fun A hA => ?_⟩
  have hA' := e.continuous.measurable hA
  rw [Measure.map_apply e.continuous.measurable hA, sph_apply hA', sph_apply hA]
  congr 1
  have h1 : Ioo (0 : ℝ) 1 • (e ⁻¹' A ∩ Metric.sphere 0 1) = e ⁻¹' (Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere 0 1)) := by
    ext x
    simp only [Set.mem_smul, mem_preimage, mem_inter_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨r, hr, y, ⟨hy, hy1⟩, rfl⟩
      exact ⟨r, hr, e y, ⟨hy, by rw [LinearIsometryEquiv.norm_map, hy1]⟩, by rw [map_smul]⟩
    · rintro ⟨r, hr, y, ⟨hy, hy1⟩, h⟩
      refine ⟨r, hr, e.symm y, ⟨by rwa [e.apply_symm_apply], by rw [LinearIsometryEquiv.norm_map, hy1]⟩, ?_⟩
      rw [← map_smul, h, e.symm_apply_apply]
  rw [h1]
  exact e.measurePreserving.measure_preimage_equiv (f := e.toHomeomorph.toMeasurableEquiv) _

/-- The second axis. -/
def ione (hd : 1 ≤ d) : Fin (d + 1) := ⟨1, by omega⟩

theorem ione_ne (hd : 1 ≤ d) : ione hd ≠ 0 := by rw [ione, Ne, Fin.ext_iff]; simp

/-- The turn by the angle `t` in the plane of the first two axes, on the coordinates. -/
def rotL (hd : 1 ≤ d) (t : ℝ) : Amb d →ₗ[ℝ] Amb d where
  toFun x := x + (Real.cos t - 1) • (x 0 • axis 0 + x (ione hd) • axis (ione hd)) + Real.sin t • (x 0 • axis (ione hd) - x (ione hd) • axis 0)
  map_add' x y := by ext i; simp; ring
  map_smul' c x := by ext i; simp; ring

theorem rot_zero (hd : 1 ≤ d) (t : ℝ) (x : Amb d) : rotL hd t x 0 = Real.cos t * x 0 - Real.sin t * x (ione hd) := by
  simp [rotL, axis, (ione_ne hd).symm]; ring

theorem rot_one (hd : 1 ≤ d) (t : ℝ) (x : Amb d) : rotL hd t x (ione hd) = Real.sin t * x 0 + Real.cos t * x (ione hd) := by
  simp [rotL, axis, ione_ne hd]; ring

theorem rot_other (hd : 1 ≤ d) (t : ℝ) (x : Amb d) {i : Fin (d + 1)} (h0 : i ≠ 0) (h1 : i ≠ ione hd) : rotL hd t x i = x i := by
  simp [rotL, axis, h0, h1]

theorem rot_neg (hd : 1 ≤ d) (t : ℝ) (x : Amb d) : rotL hd (-t) (rotL hd t x) = x := by
  have h := Real.sin_sq_add_cos_sq t
  ext i
  by_cases h0 : i = 0
  · subst h0; rw [rot_zero, rot_zero, rot_one, Real.cos_neg, Real.sin_neg]; linear_combination x 0 * h
  by_cases h1 : i = ione hd
  · subst h1; rw [rot_one, rot_zero, rot_one, Real.cos_neg, Real.sin_neg]; linear_combination x (ione hd) * h
  · rw [rot_other hd _ _ h0 h1, rot_other hd _ _ h0 h1]

theorem rot_norm (hd : 1 ≤ d) (t : ℝ) (x : Amb d) : ‖rotL hd t x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h := Real.sin_sq_add_cos_sq t
  have sp : ∀ y : Amb d, ‖y‖ ^ 2 = y 0 ^ 2 + (y (ione hd) ^ 2 + ∑ i ∈ (Finset.univ.erase (0 : Fin (d + 1))).erase (ione hd), y i ^ 2) := fun y => by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1))), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ione_ne hd, Finset.mem_univ _⟩)]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [sp, sp, rot_zero, rot_one]
  have e : ∑ i ∈ (Finset.univ.erase (0 : Fin (d + 1))).erase (ione hd), rotL hd t x i ^ 2 = ∑ i ∈ (Finset.univ.erase (0 : Fin (d + 1))).erase (ione hd), x i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [rot_other hd _ _ hi.2.1 hi.1]
  rw [e]
  linear_combination (x 0 ^ 2 + x (ione hd) ^ 2) * h

/-- **The turn by an angle.** -/
def rot (hd : 1 ≤ d) (t : ℝ) : Amb d ≃ₗᵢ[ℝ] Amb d where
  toLinearEquiv := LinearEquiv.ofLinear (rotL hd t) (rotL hd (-t)) (LinearMap.ext fun x => by have := rot_neg hd (-t) x; rwa [neg_neg] at this) (LinearMap.ext fun x => rot_neg hd t x)
  norm_map' := rot_norm hd t

theorem rot_apply (hd : 1 ≤ d) (t : ℝ) (x : Amb d) : rot hd t x = rotL hd t x := rfl

/-- It moves each point along the turn. -/
theorem rot_deriv (hd : 1 ≤ d) (t : ℝ) (x : Amb d) : HasDerivAt (fun t => rot hd t x) (turn (0, ione hd) (rot hd t x)) t := by
  have h1 := (((Real.hasDerivAt_cos t).sub_const 1).smul_const (x 0 • axis 0 + x (ione hd) • axis (ione hd) : Amb d)).const_add x
  have h2 := h1.add ((Real.hasDerivAt_sin t).smul_const (x 0 • axis (ione hd) - x (ione hd) • axis 0 : Amb d))
  refine h2.congr_deriv ?_
  rw [turn, rot_apply, rot_zero, rot_one]
  ext i; simp; ring

end turns

/-! ## 4. Some test has a positive correlation with its image -/

section tilt
variable {d : ℕ} {s : ℝ} [hs : Fact (0 < s)]

/-- The upper half. -/
def up : Amb d → ℝ := {x : Amb d | 0 < x 0}.indicator fun _ => 1

theorem up_meas : Measurable (up : Amb d → ℝ) := measurable_const.indicator open_up.measurableSet
theorem up_le (x : Amb d) : |up x| ≤ 1 := by rw [up]; by_cases h : x ∈ {x : Amb d | 0 < x 0} <;> simp [h]
theorem up_low (x : Amb d) (h : x 0 ≤ 0) : up x = 0 := indicator_of_notMem (show x ∉ {x : Amb d | 0 < x 0} from not_lt.2 h) _

/-- The mean of a wave over the upper half less that over the lower. -/
theorem diff_le (hd : 1 ≤ d) (v : Wave d (sph d) s) : 2 * |∫ x, (up x - up (flip d x)) * v.fn x ∂(sph d)| ≤ Real.pi * ∫ x, |rate (0, ione hd) v.fn x| ∂(sph d) := by
  have hμ : Round (sph d) := sph_round
  have := hμ.fin
  obtain ⟨φ, hφ⟩ : ∃ φ : Amb d → ℝ, φ = fun x => up x - up (flip d x) := ⟨_, rfl⟩
  have mφ : Measurable φ := by rw [hφ]; exact up_meas.sub (up_meas.comp (flip d).continuous.measurable)
  have bφ : ∀ x, |φ x| ≤ 1 := fun x => by
    rw [hφ]; simp only [up, indicator, mem_setOf_eq, flip_zero]
    by_cases h1 : 0 < x 0 <;> by_cases h2 : 0 < -x 0
    · linarith
    all_goals simp [h1, h2]
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, |rate (0, ione hd) v.fn x| ∂(sph d) := ⟨_, rfl⟩
  have cr := continuous_rate (0, ione hd) v.c1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Amb d) 1).exists_bound_of_continuousOn cr.continuousOn
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => ∫ x, φ x * v.fn (rot hd t x) ∂(sph d) := ⟨_, rfl⟩
  have int1 : ∀ {f : Amb d → ℝ}, Continuous f → Integrable (fun x => φ x * f x) (sph d) := fun {f} hf => (hμ.integrable hf).bdd_mul mφ.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bφ x)
  have dF : ∀ t, HasDerivAt F (∫ x, φ x * rate (0, ione hd) v.fn (rot hd t x) ∂(sph d)) t := fun t => by
    rw [hF]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => φ x * v.fn (rot hd t x)) (F' := fun t x => φ x * rate (0, ione hd) v.fn (rot hd t x)) (s := univ) (bound := fun _ => C) Filter.univ_mem (Eventually.of_forall fun t => (int1 (v.c1.continuous.comp (rot hd t).continuous)).aestronglyMeasurable) (int1 (v.c1.continuous.comp (rot hd t).continuous)) (int1 (cr.comp (rot hd t).continuous)).aestronglyMeasurable ?_ (integrable_const C) ?_).2
    · filter_upwards [hμ.unit] with x hx t _
      rw [norm_mul, Real.norm_eq_abs]
      have h1 := hC (rot hd t x) (by rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, hx])
      exact (mul_le_mul (bφ x) h1 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    · refine ae_of_all _ fun x t _ => ?_
      exact ((v.c1.differentiable one_ne_zero (rot hd t x)).hasFDerivAt.comp_hasDerivAt t (rot_deriv hd t x)).const_mul (φ x)
  have bF : ∀ t, ‖∫ x, φ x * rate (0, ione hd) v.fn (rot hd t x) ∂(sph d)‖ ≤ m := fun t => by
    have h1 := (sph_iso (rot hd t)).integral_comp (rot hd t).toHomeomorph.measurableEmbedding fun x => |rate (0, ione hd) v.fn x|
    rw [hm, ← h1]
    refine norm_integral_le_of_norm_le (hμ.integrable (cr.comp (rot hd t).continuous).abs) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (bφ x)
  have h2 := (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (dF t).hasDerivWithinAt) (fun t _ => bF t) (left_mem_Icc.2 Real.pi_pos.le) (right_mem_Icc.2 Real.pi_pos.le)
  have r0 : ∀ x : Amb d, rot hd 0 x = x := fun x => by
    ext i; rw [rot_apply]; simp [rotL]
  have f0 : F 0 = ∫ x, φ x * v.fn x ∂(sph d) := by rw [hF]; simp only [r0]
  have fp : F Real.pi = -∫ x, φ x * v.fn x ∂(sph d) := by
    have h3 := (sph_iso (rot hd Real.pi)).integral_comp (rot hd Real.pi).toHomeomorph.measurableEmbedding fun x => φ x * v.fn x
    rw [← h3, hF, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h4 : φ (rot hd Real.pi x) = -φ x := by
      have h5 : rot hd Real.pi x 0 = -x 0 := by rw [rot_apply, rot_zero, Real.cos_pi, Real.sin_pi]; ring
      rw [hφ]; simp only [up, indicator, mem_setOf_eq, flip_zero, h5, neg_neg]; ring
    show φ x * v.fn (rot hd Real.pi x) = -(φ (rot hd Real.pi x) * v.fn (rot hd Real.pi x))
    rw [h4]; ring
  rw [f0, fp, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at h2
  have e : (-∫ x, φ x * v.fn x ∂(sph d)) - ∫ x, φ x * v.fn x ∂(sph d) = -(2 * ∫ x, φ x * v.fn x ∂(sph d)) := by ring
  rw [e, abs_neg, abs_mul, abs_two] at h2
  rw [← hm]
  have h6 : (fun x => (up x - up (flip d x)) * v.fn x) = fun x => φ x * v.fn x := by rw [hφ]
  rw [h6]; linarith

/-- Cauchy and Schwarz with the constant. -/
theorem mean_sq {μ : Measure (Amb d)} [IsFiniteMeasure μ] {f : Amb d → ℝ} (h1 : Integrable (fun x => |f x|) μ) (h2 : Integrable (fun x => f x ^ 2) μ) : (∫ x, |f x| ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, |f x| ∂μ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = μ.real univ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ measureReal_nonneg
  have q : 0 ≤ ∫ x, (A * |f x| - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x, (A * |f x| - m) ^ 2 ∂μ = A * (A * (∫ x, f x ^ 2 ∂μ) - m ^ 2) := by
    have e1 : ∀ x, (A * |f x| - m) ^ 2 = A ^ 2 * f x ^ 2 - 2 * A * m * |f x| + m ^ 2 := fun x => by rw [← sq_abs (f x)]; ring
    simp only [e1]
    have i1 : Integrable (fun x => A ^ 2 * f x ^ 2 - 2 * A * m * |f x|) μ := (h2.const_mul _).sub (h1.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, ← hm, integral_const, ← hA, smul_eq_mul]; ring
  rw [← hm, ← hA]
  rcases hA0.eq_or_lt with h0 | h0
  · have : μ = 0 := by
      rw [hA] at h0
      exact Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm)
    rw [hm, this]; simp
  · rw [e] at q
    have := nonneg_of_mul_nonneg_right q h0
    linarith

/-- The test of the upper half. -/
def upT : Wave d (sph d) s →L[ℝ] ℝ := test up up_meas up_le

theorem upT_image (v : Wave d (sph d) s) : upT (image v) = ∫ x, up (flip d x) * v.fn x ∂(sph d) := by
  have h := (sph_iso (flip d)).integral_comp (flip d).toHomeomorph.measurableEmbedding fun x => up (flip d x) * v.fn x
  rw [← h]
  show ∫ x, up x * v.fn (flip d x) ∂(sph d) = _
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [flip_flip])

theorem int_up (v : Wave d (sph d) s) : Integrable (fun x => up x * v.fn x) (sph d) ∧ Integrable (fun x => up (flip d x) * v.fn x) (sph d) := by
  have hμ : Round (sph d) := sph_round
  exact ⟨(hμ.integrable v.c1.continuous).bdd_mul up_meas.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact up_le x),
    (hμ.integrable v.c1.continuous).bdd_mul (up_meas.comp (flip d).continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact up_le _)⟩

/-- **The upper half is positively correlated with the lower.** -/
theorem tilt (hd : 1 ≤ d) : 0 < cov ((upT : Wave d (sph d) s →L[ℝ] ℝ).comp image.toContinuousLinearMap) upT := by
  have hμ : Round (sph d) := sph_round
  have := hμ.fin
  have hs0 := hs.out
  obtain ⟨A, hA⟩ : ∃ A, A = (sph d).real univ := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA, measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.2 ?_, measure_lt_top _ _⟩
    rw [sph, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  obtain ⟨g, hg⟩ : ∃ g : Wave d (sph d) s →L[ℝ] ℝ, g = upT.comp image.toContinuousLinearMap := ⟨_, rfl⟩
  have ga : ∀ v, g v = ∫ x, up (flip d x) * v.fn x ∂(sph d) := fun v => by rw [hg]; exact upT_image v
  have ua : ∀ v : Wave d (sph d) s, upT v = ∫ x, up x * v.fn x ∂(sph d) := fun v => rfl
  -- the sum is the constant
  have h1 : ‖g + upT‖ ^ 2 = A / s := by
    obtain ⟨c, hc⟩ : ∃ c : Wave d (sph d) s, c = Wave.mk (fun _ => 1 / s) contDiff_const := ⟨_, rfl⟩
    have rc : ∀ a x, rate a c.fn x = 0 := fun a x => by rw [hc]; show fderiv ℝ (fun _ : Amb d => 1 / s) x _ = 0; rw [fderiv_const_apply]; rfl
    have h2 : ‖g + upT‖ = ‖c‖ := norm_of_potential fun v => by
      rw [add_apply, ga, ua, ← integral_add (int_up v).2 (int_up v).1, inner_eq, engy]
      have h0 : ∀ᵐ x ∂(sph d), x 0 ≠ 0 := by rw [ae_iff]; simpa using hμ.equator
      refine integral_congr_ae ?_
      filter_upwards [h0] with x hx
      have h3 : up (flip d x) + up x = 1 := by
        simp only [up, indicator, mem_setOf_eq, flip_zero]
        rcases lt_or_gt_of_ne hx with h | h
        · rw [if_pos (by linarith), if_neg (by linarith)]; ring
        · rw [if_neg (by linarith), if_pos h]; ring
      have h4 : c.fn x = 1 / s := by rw [hc]; rfl
      simp only [dens, rc, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, h4]
      rw [← add_mul, h3]; field_simp
    have h5 : ‖c‖ ^ 2 = A / s := by
      have h4 : ∀ x, c.fn x = 1 / s := fun x => by rw [hc]; rfl
      rw [norm_sq_eq, engy]
      simp only [dens, rc, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, h4]
      rw [integral_const, ← hA, smul_eq_mul]; field_simp
    rw [h2, h5]
  -- the difference is smaller
  have h2 : ‖g - upT‖ ^ 2 ≤ A / (s + 4 / Real.pi ^ 2) := by
    obtain ⟨k, hk⟩ : ∃ k, k = s + 4 / Real.pi ^ 2 := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hk]; positivity
    have h3 : ‖g - upT‖ ≤ √(A / k) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
      have e : (g - (upT : Wave d (sph d) s →L[ℝ] ℝ)) v = -∫ x, (up x - up (flip d x)) * v.fn x ∂(sph d) := by
        rw [sub_apply, ga, ua, ← integral_sub (int_up v).2 (int_up v).1, ← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
      obtain ⟨G, hG⟩ : ∃ G, G = |∫ x, (up x - up (flip d x)) * v.fn x ∂(sph d)| := ⟨_, rfl⟩
      rw [e, norm_neg, Real.norm_eq_abs, ← hG]
      have iv : Integrable (fun x => |v.fn x|) (sph d) := hμ.integrable v.c1.continuous.abs
      have iv2 : Integrable (fun x => v.fn x ^ 2) (sph d) := hμ.integrable (v.c1.continuous.pow 2)
      have cr := continuous_rate (0, ione hd) v.c1
      have ir : Integrable (fun x => |rate (0, ione hd) v.fn x|) (sph d) := hμ.integrable cr.abs
      have ir2 : Integrable (fun x => rate (0, ione hd) v.fn x ^ 2) (sph d) := hμ.integrable (cr.pow 2)
      have b1 : 2 * G ≤ Real.pi * ∫ x, |rate (0, ione hd) v.fn x| ∂(sph d) := by rw [hG]; exact diff_le hd v
      have b2 : G ≤ ∫ x, |v.fn x| ∂(sph d) := by
        rw [hG, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le iv (ae_of_all _ fun x => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        simp only [up, indicator, mem_setOf_eq, flip_zero]
        by_cases h1 : 0 < x 0 <;> by_cases h2 : 0 < -x 0
        · linarith
        all_goals simp [h1, h2]
      have hG0 : 0 ≤ G := hG ▸ abs_nonneg _
      have c1 := mean_sq ir ir2
      have c2 := mean_sq iv iv2
      rw [← hA] at c1 c2
      have b1' : (2 * G / Real.pi) ^ 2 ≤ (∫ x, |rate (0, ione hd) v.fn x| ∂(sph d)) ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ Real.pi_pos]; linarith) 2
      have b2' : G ^ 2 ≤ (∫ x, |v.fn x| ∂(sph d)) ^ 2 := pow_le_pow_left₀ hG0 b2 2
      have en : (∫ x, rate (0, ione hd) v.fn x ^ 2 ∂(sph d)) + s * ∫ x, v.fn x ^ 2 ∂(sph d) ≤ ‖v‖ ^ 2 := by
        rw [norm_sq_eq, engy, ← integral_const_mul, ← integral_add ir2 (iv2.const_mul s)]
        refine integral_mono (ir2.add (iv2.const_mul s)) (hμ.integrable (continuous_dens s v.c1 v.c1)) fun x => ?_
        have hne : ((0 : Fin (d + 1)), ione hd) ≠ (ione hd, 0) := fun h => ione_ne hd (congrArg Prod.fst h).symm
        have h4 : rate (0, ione hd) v.fn x ^ 2 + rate (ione hd, 0) v.fn x ^ 2 ≤ ∑ a, rate a v.fn x * rate a v.fn x := by
          refine (le_of_eq (Finset.sum_pair (f := fun a => rate a v.fn x ^ 2) hne).symm).trans ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => sq_nonneg _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => sq _))
        have h5 : rate (ione hd, 0) v.fn x = -rate (0, ione hd) v.fn x := by
          rw [rate, rate, ← map_neg]; congr 1; simp only [turn]; abel
        rw [h5, neg_sq] at h4
        show rate (0, ione hd) v.fn x ^ 2 + s * v.fn x ^ 2 ≤ 1 / 2 * _ + s * (v.fn x * v.fn x)
        rw [← sq (v.fn x)]; linarith
      have fin : G ^ 2 * k ≤ A * ‖v‖ ^ 2 := by
        have e1 : (2 * G / Real.pi) ^ 2 = G ^ 2 * (4 / Real.pi ^ 2) := by ring
        rw [e1] at b1'
        have l1 := b1'.trans c1
        have l2 := mul_le_mul_of_nonneg_left (b2'.trans c2) hs0.le
        have l3 := mul_le_mul_of_nonneg_left en hA0.le
        rw [hk]; linarith
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hk0]
      exact fin
    rw [← hk]
    calc ‖g - upT‖ ^ 2 ≤ √(A / k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := Real.sq_sqrt (by positivity)
  rw [← hg, cov, h1]
  have h7 : 0 < 4 / Real.pi ^ 2 := by positivity
  have h6 : A / (s + 4 / Real.pi ^ 2) < A / s := div_lt_div_of_pos_left hA0 hs0 (by linarith)
  linarith

/-- The cut of the constant at the equator. -/
def cutW (δ : ℝ) : Wave d (sph d) s := Wave.mk (cutη δ) (cut_c1 δ)

theorem cutη_le (δ : ℝ) (x : Amb d) : |cutη δ x| ≤ 1 := by rw [cutη, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem cutη_meas (δ : ℝ) : Measurable (cutη δ : Amb d → ℝ) := (cut_c1 δ).continuous.measurable

/-- **So is the cut**, for some cut: a wave of class `C¹`, zero on the lower half. -/
theorem exists_cut (hd : 1 ≤ d) : ∃ δ : ℝ, 0 < δ ∧ 0 < cov ((test (cutη δ) (cutη_meas δ) (cutη_le δ) : Wave d (sph d) s →L[ℝ] ℝ).comp image.toContinuousLinearMap) (test (cutη δ) (cutη_meas δ) (cutη_le δ)) := by
  have hs0 := hs.out
  have hc : Continuous fun f : Wave d (sph d) s →L[ℝ] ℝ => cov (f.comp image.toContinuousLinearMap) f := by
    have h1 : Continuous fun f : Wave d (sph d) s →L[ℝ] ℝ => f.comp image.toContinuousLinearMap := (ContinuousLinearMap.precomp ℝ image.toContinuousLinearMap).continuous
    unfold cov; fun_prop
  obtain ⟨ε, hε, hb⟩ := (Metric.eventually_nhds_iff (α := Wave d (sph d) s →L[ℝ] ℝ)).1 (hc.continuousAt.eventually (lt_mem_nhds (tilt (s := s) hd)))
  obtain ⟨δ, hδ, hbelt⟩ := belt_small (μ := sph d) (show 0 < s * ε ^ 2 by positivity)
  refine ⟨δ, hδ, hb ((dist_eq_norm (test (cutη δ) (cutη_meas δ) (cutη_le δ) : Wave d (sph d) s →L[ℝ] ℝ) upT).trans_lt ?_)⟩
  have mr : Measurable fun x : Amb d => cutη δ x - up x := (cutη_meas δ).sub up_meas
  have br : ∀ x : Amb d, |cutη δ x - up x| ≤ 1 := fun x => by
    have a := Real.smoothTransition.nonneg (x 0 / δ - 1); have b := Real.smoothTransition.le_one (x 0 / δ - 1)
    rw [cutη, up]
    by_cases h : x ∈ {x : Amb d | 0 < x 0}
    · rw [indicator_of_mem h]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem h]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have z : ∀ x : Amb d, x ∉ {x : Amb d | |x 0| ≤ 2 * δ} → cutη δ x - up x = 0 := fun x hx => by
    have hx : 2 * δ < |x 0| := not_le.1 hx
    rcases le_total 0 (x 0) with h | h
    · rw [abs_of_nonneg h] at hx
      have h1 : 1 ≤ x 0 / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
      rw [cutη, Real.smoothTransition.one_of_one_le h1, up, indicator_of_mem (show x ∈ {x : Amb d | 0 < x 0} by show 0 < x 0; linarith)]; ring
    · have h1 : x 0 / δ - 1 ≤ 0 := by have : x 0 / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hδ.le
                                      linarith
      rw [cutη, Real.smoothTransition.zero_of_nonpos h1, up_low x h]; ring
  have e : (test (cutη δ) (cutη_meas δ) (cutη_le δ) : Wave d (sph d) s →L[ℝ] ℝ) - upT = test (fun x => cutη δ x - up x) mr br := by
    ext v
    have hμ : Round (sph d) := sph_round
    show (∫ x, cutη δ x * v.fn x ∂(sph d)) - ∫ x, up x * v.fn x ∂(sph d) = ∫ x, (cutη δ x - up x) * v.fn x ∂(sph d)
    have i1 : Integrable (fun x => cutη δ x * v.fn x) (sph d) := hμ.integrable ((cut_c1 δ).continuous.mul v.c1.continuous)
    rw [← integral_sub i1 (int_up v).1]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e]
  have ms : MeasurableSet {x : Amb d | |x 0| ≤ 2 * δ} := (isClosed_le (by fun_prop) continuous_const).measurableSet
  refine (test_le mr br ms z).trans_lt ?_
  rw [one_mul, Real.sqrt_lt' hε, div_lt_iff₀ hs0]
  linarith

end tilt

/-! ## 5. The theorem -/

/-- **The sphere allows only one pole.** On the sphere of dimension `d ≥ 1`, for `0 < s < t`, there is a test `F` of the waves that does not see those of the lower half, such that the correlation of its image with it in the field with the two poles, `1/(E + s) − 1/(E + t)`, is negative. `F` is given at each of the two energies, with the same values. -/
theorem sphere_one_pole {d : ℕ} (hd : 1 ≤ d) {s t : ℝ} [hs : Fact (0 < s)] [ht : Fact (0 < t)] (hst : s < t) :
    ∃ (F : Wave d (sph d) s →L[ℝ] ℝ) (G : Wave d (sph d) t →L[ℝ] ℝ), (∀ (u : Amb d → ℝ) (hu : ContDiff ℝ 1 u), F (Wave.mk u hu) = G (Wave.mk u hu)) ∧
      (∀ (u : Amb d → ℝ) (hu : ContDiff ℝ 1 u), (∀ x, 0 ≤ x 0 → u x = 0) → F (Wave.mk u hu) = 0) ∧
      cov (F.comp image.toContinuousLinearMap) F - cov (G.comp image.toContinuousLinearMap) G < 0 := by
  have hμ : Round (sph d) := sph_round
  obtain ⟨δ, hδ, hpos⟩ := exists_cut (s := t) hd
  have low : ∀ x : Amb d, x 0 ≤ 0 → cutη δ x = 0 := fun x hx => by
    have : x 0 / δ - 1 ≤ 0 := by have : x 0 / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hδ.le
                                 linarith
    rw [cutη, Real.smoothTransition.zero_of_nonpos this]
  have us : (cutW δ : Wave d (sph d) s) ∈ upper := low
  have ut : (cutW δ : Wave d (sph d) t) ∈ upper := low
  obtain ⟨q, hq⟩ : ∃ q : Wave d (sph d) t →L[ℝ] ℝ, q = test (cutη δ) (cutη_meas δ) (cutη_le δ) := ⟨_, rfl⟩
  have qi : q (image (cutW δ)) = 0 := by
    rw [hq]
    show ∫ x, cutη δ x * cutη δ (flip d x) ∂(sph d) = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    rcases le_total (x 0) 0 with h | h
    · show cutη δ x * _ = 0; rw [low x h, zero_mul]
    · show cutη δ x * cutη δ (flip d x) = 0; rw [low (flip d x) (by rw [flip_zero]; linarith), mul_zero]
  have same : ∀ (u : Amb d → ℝ) (hu : ContDiff ℝ 1 u), (pot (cutW δ) : Wave d (sph d) s →L[ℝ] ℝ) (Wave.mk u hu) = (pot (cutW δ) - (t - s) • q : Wave d (sph d) t →L[ℝ] ℝ) (Wave.mk u hu) := fun u hu => by
    rw [sub_apply, smul_apply, hq]
    show (∫ x, dens s (cutη δ) u x ∂(sph d)) = (∫ x, dens t (cutη δ) u x ∂(sph d)) - (t - s) * ∫ x, cutη δ x * u x ∂(sph d)
    have i1 : Integrable (fun x => (t - s) * (cutη δ x * u x)) (sph d) := (hμ.integrable ((cut_c1 δ).continuous.mul hu.continuous)).const_mul _
    rw [← integral_const_mul, ← integral_sub (hμ.integrable (continuous_dens t (cut_c1 δ) hu)) i1]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [dens]; ring)
  refine ⟨pot (cutW δ), pot (cutW δ) - (t - s) • q, same, fun u hu h0 => ?_, ?_⟩
  · show ∫ x, dens s (cutη δ) u x ∂(sph d) = 0
    refine integral_eq_zero_of_ae ?_
    have h1 : ∀ᵐ x ∂(sph d), x 0 ≠ 0 := by rw [ae_iff]; simpa using hμ.equator
    filter_upwards [h1] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · refine (dens_zero ?_).1
      filter_upwards [open_low.mem_nhds h] with y hy using low y (le_of_lt hy)
    · refine (dens_zero ?_).2
      filter_upwards [open_up.mem_nhds h] with y hy using h0 y (le_of_lt hy)
  · have a : cov ((pot (cutW δ) : Wave d (sph d) s →L[ℝ] ℝ).comp image.toContinuousLinearMap) (pot (cutW δ)) = 0 := by
      rw [cov_pot]
      show ⟪(cutW δ : Wave d (sph d) s), image (cutW δ)⟫_ℝ = 0
      exact upper_apart us
    have b := ghost (sphere_mirror (μ := sph d) (s := t)).twice (upper_apart ut) qi (t - s)
    rw [a, b, hq]
    have : 0 < (t - s) ^ 2 := by have := sub_pos.2 hst; positivity
    have := mul_pos this hpos
    linarith

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.ghost
#print axioms RH.CascadeBoxes.tilt
#print axioms RH.CascadeBoxes.sphere_one_pole
