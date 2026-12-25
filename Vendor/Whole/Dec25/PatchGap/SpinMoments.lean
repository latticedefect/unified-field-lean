import Vendor.Whole.Dec25.PatchGap.BesselRatio

/-!
# A unit vector in a field: its mean, variance and fourth moment

`IsSpin μ v`: `v` is a continuous unit vector with `∫ e^{⟪h, v⟫} dμ = J 1 (‖h‖²/4)` for every field `h`; the unit quaternion of an element of
`SU(2)` under the Haar measure is one.

* `moments`: the first four moments of `⟪e, v⟫` in a field, by differentiating along `e`.
* `mn h`: the mean. **`var_le`**, **`fourth_le`**: about the mean, in a field `‖h‖ ≤ 11/5`, a component has variance at most `1/4` and
  fourth moment at most `1/8`, the values with no field. `norm_mn_le`, `norm_four_le`.
* `mn_lip`: the mean is Lipschitz in the field with constant `2/5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector uniform on the sphere of four dimensions, by its exponential moments. -/
structure IsSpin (v : G → E) : Prop where
  cont : Continuous v
  one : ∀ g, ‖v g‖ = 1
  mgf : ∀ h : E, ∫ g, Real.exp ⟪h, v g⟫_ℝ ∂μ = J 1 (‖h‖ ^ 2 / 4)

variable {μ} {v : G → E} (H : IsSpin μ v)

/-- The moment `n` along `e` in the field `h`. -/
def Mo (μ : Measure G) (v : G → E) (n : ℕ) (e h : E) : ℝ := ∫ g, ⟪e, v g⟫_ℝ ^ n * Real.exp ⟪h, v g⟫_ℝ ∂μ

include H

theorem intg {f : G → ℝ} (hf : Continuous f) : Integrable f μ := RH.SpectralWeight.integrable_cont μ hf

theorem hasDerivAt_Mo (n : ℕ) (e h : E) : HasDerivAt (fun t : ℝ => Mo μ v n e (h + t • e)) (Mo μ v (n + 1) e h) 0 := by
  have hv := H.cont
  have hc : ∀ (m : ℕ) (t : ℝ), Continuous fun g => ⟪e, v g⟫_ℝ ^ m * Real.exp ⟪h + t • e, v g⟫_ℝ := fun m t => by fun_prop
  have hb : ∀ (x : E) (g : G), |⟪x, v g⟫_ℝ| ≤ ‖x‖ := fun x g => by
    have := abs_real_inner_le_norm x (v g); rwa [H.one, mul_one] at this
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun (t : ℝ) g => ⟪e, v g⟫_ℝ ^ n * Real.exp ⟪h + t • e, v g⟫_ℝ)
    (F' := fun (t : ℝ) g => ⟪e, v g⟫_ℝ ^ (n + 1) * Real.exp ⟪h + t • e, v g⟫_ℝ) (x₀ := 0)
    (bound := fun _ => ‖e‖ ^ (n + 1) * Real.exp (‖h‖ + ‖e‖)) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hc n t).aestronglyMeasurable) (intg H (hc n 0)) (hc (n + 1) 0).aestronglyMeasurable
    (Eventually.of_forall fun g t ht => ?_) (integrable_const _) (Eventually.of_forall fun g t _ => ?_)
  · have h2 := h1.2
    simp only [zero_smul, add_zero] at h2
    exact h2
  · have ht' : |t| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (mem_ball_zero_iff.1 ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hb e g) _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    refine (le_abs_self _).trans ((hb _ g).trans ((norm_add_le _ _).trans ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right ht' (norm_nonneg e)
    linarith
  · have e1 : ∀ t : ℝ, ⟪h + t • e, v g⟫_ℝ = ⟪h, v g⟫_ℝ + t * ⟪e, v g⟫_ℝ := fun t => by rw [inner_add_left, real_inner_smul_left]
    simp only [e1]
    have h3 : HasDerivAt (fun t : ℝ => ⟪h, v g⟫_ℝ + t * ⟪e, v g⟫_ℝ) ⟪e, v g⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪e, v g⟫_ℝ).const_add ⟪h, v g⟫_ℝ
    exact (h3.exp.const_mul (⟪e, v g⟫_ℝ ^ n)).congr_deriv (by rw [pow_succ]; ring)

omit H in
theorem fieldSq {e : E} (he : ‖e‖ = 1) (h : E) (t : ℝ) : ‖h + t • e‖ ^ 2 = ‖h‖ ^ 2 + 2 * t * ⟪h, e⟫_ℝ + t ^ 2 := by
  rw [norm_add_sq_real, norm_smul, he, real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]; ring

omit H in
theorem fieldX {e : E} (he : ‖e‖ = 1) (h : E) (t : ℝ) : ⟪h + t • e, e⟫_ℝ = ⟪h, e⟫_ℝ + t := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring

omit H in
theorem hasDerivAt_field {e : E} (he : ‖e‖ = 1) (h : E) (j : ℕ) :
    HasDerivAt (fun t : ℝ => J j (‖h + t • e‖ ^ 2 / 4)) (⟪h, e⟫_ℝ / 2 * J (j + 1) (‖h‖ ^ 2 / 4)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ‖h + t • e‖ ^ 2 / 4) (⟪h, e⟫_ℝ / 2) 0 := by
    simp only [fieldSq he]
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪h, e⟫_ℝ).const_add (‖h‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).pow 2)
    refine (this.div_const 4).congr_deriv ?_
    simp; ring
  have e0 : ‖h + (0 : ℝ) • e‖ ^ 2 / 4 = ‖h‖ ^ 2 / 4 := by rw [zero_smul, add_zero]
  have h2 := hasDerivAt_J j (‖h + (0 : ℝ) • e‖ ^ 2 / 4)
  refine (h2.comp (0 : ℝ) h1).congr_deriv ?_
  rw [e0]; ring

omit H in
theorem hasDerivAt_x {e : E} (he : ‖e‖ = 1) (h : E) : HasDerivAt (fun t : ℝ => ⟪h + t • e, e⟫_ℝ) 1 0 := by
  simp only [fieldX he]
  exact (hasDerivAt_id (0 : ℝ)).const_add _

/-- **The first four moments in a field.** -/
theorem moments {e : E} (he : ‖e‖ = 1) (h : E) :
    Mo μ v 0 e h = J 1 (‖h‖ ^ 2 / 4) ∧ Mo μ v 1 e h = ⟪h, e⟫_ℝ / 2 * J 2 (‖h‖ ^ 2 / 4) ∧
    Mo μ v 2 e h = J 2 (‖h‖ ^ 2 / 4) / 2 + ⟪h, e⟫_ℝ ^ 2 / 4 * J 3 (‖h‖ ^ 2 / 4) ∧
    Mo μ v 3 e h = 3 / 4 * ⟪h, e⟫_ℝ * J 3 (‖h‖ ^ 2 / 4) + ⟪h, e⟫_ℝ ^ 3 / 8 * J 4 (‖h‖ ^ 2 / 4) ∧
    Mo μ v 4 e h = 3 / 4 * J 3 (‖h‖ ^ 2 / 4) + 3 / 4 * ⟪h, e⟫_ℝ ^ 2 * J 4 (‖h‖ ^ 2 / 4) + ⟪h, e⟫_ℝ ^ 4 / 16 * J 5 (‖h‖ ^ 2 / 4) := by
  have m0 : ∀ h, Mo μ v 0 e h = J 1 (‖h‖ ^ 2 / 4) := fun h => by
    unfold Mo; simp only [pow_zero, one_mul]; exact H.mgf h
  have z : ∀ h : E, h + (0 : ℝ) • e = h := fun h => by rw [zero_smul, add_zero]
  have m1 : ∀ h, Mo μ v 1 e h = ⟪h, e⟫_ℝ / 2 * J 2 (‖h‖ ^ 2 / 4) := fun h => by
    have a := hasDerivAt_Mo H 0 e h
    simp only [m0] at a
    exact a.unique (hasDerivAt_field he h 1)
  have m2 : ∀ h, Mo μ v 2 e h = J 2 (‖h‖ ^ 2 / 4) / 2 + ⟪h, e⟫_ℝ ^ 2 / 4 * J 3 (‖h‖ ^ 2 / 4) := fun h => by
    have a := hasDerivAt_Mo H 1 e h
    simp only [m1] at a
    refine (a.unique (((hasDerivAt_x he h).div_const 2).mul (hasDerivAt_field he h 2))).trans ?_
    rw [z]; ring
  have m3 : ∀ h, Mo μ v 3 e h = 3 / 4 * ⟪h, e⟫_ℝ * J 3 (‖h‖ ^ 2 / 4) + ⟪h, e⟫_ℝ ^ 3 / 8 * J 4 (‖h‖ ^ 2 / 4) := fun h => by
    have a := hasDerivAt_Mo H 2 e h
    simp only [m2] at a
    refine (a.unique (((hasDerivAt_field he h 2).div_const 2).add
      ((((hasDerivAt_x he h).pow 2).div_const 4).mul (hasDerivAt_field he h 3)))).trans ?_
    simp only [z]; norm_num; ring
  refine ⟨m0 h, m1 h, m2 h, m3 h, ?_⟩
  have a := hasDerivAt_Mo H 3 e h
  simp only [m3] at a
  refine (a.unique ((((hasDerivAt_x he h).const_mul (3 / 4)).mul (hasDerivAt_field he h 3)).add
    ((((hasDerivAt_x he h).pow 3).div_const 8).mul (hasDerivAt_field he h 4)))).trans ?_
  simp only [z]; norm_num; ring

omit H

/-- The mean in the field `h`. -/
def mn (h : E) : E := (rA (‖h‖ ^ 2 / 4) / 2) • h

theorem sq4 (h : E) : 0 ≤ ‖h‖ ^ 2 / 4 := by positivity

theorem norm_mn_le {h : E} (hh : ‖h‖ ≤ 11 / 5) : ‖mn h‖ ≤ 1 / 2 := by
  have hr := ratios (sq4 h)
  have := hr.mean_le (r := ‖h‖ / 2) (by positivity) (by linarith) (by ring)
  rw [mn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.a0 zero_le_two)]
  linarith

include H

/-- The integral of a polynomial in one component. -/
theorem poly4 (e h : E) (c0 c1 c2 c3 c4 : ℝ) :
    ∫ g, (c0 + c1 * ⟪e, v g⟫_ℝ + c2 * ⟪e, v g⟫_ℝ ^ 2 + c3 * ⟪e, v g⟫_ℝ ^ 3 + c4 * ⟪e, v g⟫_ℝ ^ 4) * Real.exp ⟪h, v g⟫_ℝ ∂μ =
      c0 * Mo μ v 0 e h + c1 * Mo μ v 1 e h + c2 * Mo μ v 2 e h + c3 * Mo μ v 3 e h + c4 * Mo μ v 4 e h := by
  have hv := H.cont
  have e1 : ∀ g, (c0 + c1 * ⟪e, v g⟫_ℝ + c2 * ⟪e, v g⟫_ℝ ^ 2 + c3 * ⟪e, v g⟫_ℝ ^ 3 + c4 * ⟪e, v g⟫_ℝ ^ 4) * Real.exp ⟪h, v g⟫_ℝ =
      c0 * (⟪e, v g⟫_ℝ ^ 0 * Real.exp ⟪h, v g⟫_ℝ) + c1 * (⟪e, v g⟫_ℝ ^ 1 * Real.exp ⟪h, v g⟫_ℝ) +
        c2 * (⟪e, v g⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ) + c3 * (⟪e, v g⟫_ℝ ^ 3 * Real.exp ⟪h, v g⟫_ℝ) +
          c4 * (⟪e, v g⟫_ℝ ^ 4 * Real.exp ⟪h, v g⟫_ℝ) := fun g => by ring
  simp only [e1]
  rw [integral_add (intg H (by fun_prop)) (intg H (by fun_prop)), integral_add (intg H (by fun_prop)) (intg H (by fun_prop)),
    integral_add (intg H (by fun_prop)) (intg H (by fun_prop)), integral_add (intg H (by fun_prop)) (intg H (by fun_prop))]
  simp only [integral_const_mul]
  rfl

theorem mean_unit {e : E} (he : ‖e‖ = 1) (h : E) : ∫ g, ⟪e, v g - mn h⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ ∂μ = 0 := by
  obtain ⟨m0, m1, -, -, -⟩ := moments H he h
  have hp := (J_pos 1 (sq4 h)).ne'
  have := poly4 H e h (-⟪e, mn h⟫_ℝ) 1 0 0 0
  rw [m0, m1] at this
  have e1 : ⟪e, mn h⟫_ℝ = rA (‖h‖ ^ 2 / 4) / 2 * ⟪h, e⟫_ℝ := by rw [mn, real_inner_smul_right, real_inner_comm]
  calc _ = ∫ g, (-⟪e, mn h⟫_ℝ + 1 * ⟪e, v g⟫_ℝ + 0 * ⟪e, v g⟫_ℝ ^ 2 + 0 * ⟪e, v g⟫_ℝ ^ 3 + 0 * ⟪e, v g⟫_ℝ ^ 4) * Real.exp ⟪h, v g⟫_ℝ ∂μ := by
        congr 1; funext g; rw [inner_sub_right]; ring
    _ = _ := by rw [this, e1]; unfold rA; field_simp; ring

theorem var_unit {e : E} (he : ‖e‖ = 1) {h : E} (hh : ‖h‖ ≤ 11 / 5) :
    ∫ g, ⟪e, v g - mn h⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ 1 / 4 * J 1 (‖h‖ ^ 2 / 4) := by
  obtain ⟨m0, m1, m2, -, -⟩ := moments H he h
  have hr := ratios (sq4 h)
  have hp := J_pos 1 (sq4 h)
  have hs : ‖h‖ ^ 2 / 4 ≤ 3 := by nlinarith [norm_nonneg h]
  have key := hr.var_le hs (sq_nonneg ⟪h, e⟫_ℝ)
  have := poly4 H e h (⟪e, mn h⟫_ℝ ^ 2) (-2 * ⟪e, mn h⟫_ℝ) 1 0 0
  rw [m0, m1, m2] at this
  have e1 : ⟪e, mn h⟫_ℝ = rA (‖h‖ ^ 2 / 4) / 2 * ⟪h, e⟫_ℝ := by rw [mn, real_inner_smul_right, real_inner_comm]
  have e2 : J 2 (‖h‖ ^ 2 / 4) = rA (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  have e3 : J 3 (‖h‖ ^ 2 / 4) = rB (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  calc _ = ∫ g, (⟪e, mn h⟫_ℝ ^ 2 + -2 * ⟪e, mn h⟫_ℝ * ⟪e, v g⟫_ℝ + 1 * ⟪e, v g⟫_ℝ ^ 2 + 0 * ⟪e, v g⟫_ℝ ^ 3 + 0 * ⟪e, v g⟫_ℝ ^ 4) *
        Real.exp ⟪h, v g⟫_ℝ ∂μ := by congr 1; funext g; rw [inner_sub_right]; ring
    _ = (rA (‖h‖ ^ 2 / 4) / 2 + ⟪h, e⟫_ℝ ^ 2 / 4 * (rB (‖h‖ ^ 2 / 4) - rA (‖h‖ ^ 2 / 4) ^ 2)) * J 1 (‖h‖ ^ 2 / 4) := by
        rw [this, e1, e2, e3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key hp.le

theorem fourth_unit {e : E} (he : ‖e‖ = 1) {h : E} (hh : ‖h‖ ≤ 11 / 5) :
    ∫ g, ⟪e, v g - mn h⟫_ℝ ^ 4 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ 1 / 8 * J 1 (‖h‖ ^ 2 / 4) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := moments H he h
  have hr := ratios (sq4 h)
  have hp := J_pos 1 (sq4 h)
  have hs : ‖h‖ ^ 2 / 4 ≤ 5 / 4 := by nlinarith [norm_nonneg h]
  have hX : ⟪h, e⟫_ℝ ^ 2 ≤ 4 * (‖h‖ ^ 2 / 4) := by
    have := abs_real_inner_le_norm h e
    rw [he, mul_one] at this
    rw [← sq_abs]
    linarith [pow_le_pow_left₀ (abs_nonneg _) this 2]
  have key := hr.fourth hs (sq_nonneg ⟪h, e⟫_ℝ) hX
  have := poly4 H e h (⟪e, mn h⟫_ℝ ^ 4) (-4 * ⟪e, mn h⟫_ℝ ^ 3) (6 * ⟪e, mn h⟫_ℝ ^ 2) (-4 * ⟪e, mn h⟫_ℝ) 1
  rw [m0, m1, m2, m3, m4] at this
  have e1 : ⟪e, mn h⟫_ℝ = rA (‖h‖ ^ 2 / 4) / 2 * ⟪h, e⟫_ℝ := by rw [mn, real_inner_smul_right, real_inner_comm]
  have e2 : J 2 (‖h‖ ^ 2 / 4) = rA (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  have e3 : J 3 (‖h‖ ^ 2 / 4) = rB (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  have e4 : J 4 (‖h‖ ^ 2 / 4) = rC (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  have e5 : J 5 (‖h‖ ^ 2 / 4) = rD (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  calc _ = ∫ g, (⟪e, mn h⟫_ℝ ^ 4 + -4 * ⟪e, mn h⟫_ℝ ^ 3 * ⟪e, v g⟫_ℝ + 6 * ⟪e, mn h⟫_ℝ ^ 2 * ⟪e, v g⟫_ℝ ^ 2 +
        -4 * ⟪e, mn h⟫_ℝ * ⟪e, v g⟫_ℝ ^ 3 + 1 * ⟪e, v g⟫_ℝ ^ 4) * Real.exp ⟪h, v g⟫_ℝ ∂μ := by
        congr 1; funext g; rw [inner_sub_right]; ring
    _ = (3 / 4 * rB (‖h‖ ^ 2 / 4) + 3 / 4 * ⟪h, e⟫_ℝ ^ 2 * (rC (‖h‖ ^ 2 / 4) - 2 * rA (‖h‖ ^ 2 / 4) * rB (‖h‖ ^ 2 / 4) +
          rA (‖h‖ ^ 2 / 4) ^ 3) + (⟪h, e⟫_ℝ ^ 2) ^ 2 / 16 * (rD (‖h‖ ^ 2 / 4) - 4 * rA (‖h‖ ^ 2 / 4) * rC (‖h‖ ^ 2 / 4) +
          6 * rA (‖h‖ ^ 2 / 4) ^ 2 * rB (‖h‖ ^ 2 / 4) - 3 * rA (‖h‖ ^ 2 / 4) ^ 4)) * J 1 (‖h‖ ^ 2 / 4) := by
        rw [this, e1, e2, e3, e4, e5]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key hp.le

/-! ## Any direction -/

omit H in
theorem dir (x : E) : x = 0 ∨ ∃ e : E, ‖e‖ = 1 ∧ x = ‖x‖ • e := by
  by_cases h : x = 0
  · exact Or.inl h
  · have hn := norm_ne_zero_iff.2 h
    exact Or.inr ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

theorem mean_zero (x h : E) : ∫ g, ⟪x, v g - mn h⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ ∂μ = 0 := by
  rcases dir x with rfl | ⟨e, he, hx⟩
  · simp
  · rw [hx]
    simp only [real_inner_smul_left, mul_assoc]
    rw [integral_const_mul, mean_unit H he, mul_zero]

/-- **The variance of a component is at most `1/4`.** -/
theorem var_le (x : E) {h : E} (hh : ‖h‖ ≤ 11 / 5) :
    ∫ g, ⟪x, v g - mn h⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ ‖x‖ ^ 2 / 4 * J 1 (‖h‖ ^ 2 / 4) := by
  rcases dir x with rfl | ⟨e, he, hx⟩
  · simp
  · have := mul_le_mul_of_nonneg_left (var_unit H he hh) (sq_nonneg ‖x‖)
    rw [← integral_const_mul] at this
    calc _ = ∫ g, ‖x‖ ^ 2 * (⟪e, v g - mn h⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ) ∂μ := by
          congr 1; funext g; conv_lhs => rw [hx, real_inner_smul_left]
          ring
      _ ≤ _ := this.trans (le_of_eq (by ring))

/-- **The fourth moment of a component is at most `1/8`.** -/
theorem fourth_le (x : E) {h : E} (hh : ‖h‖ ≤ 11 / 5) :
    ∫ g, ⟪x, v g - mn h⟫_ℝ ^ 4 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ ‖x‖ ^ 4 / 8 * J 1 (‖h‖ ^ 2 / 4) := by
  rcases dir x with rfl | ⟨e, he, hx⟩
  · simp
  · have := mul_le_mul_of_nonneg_left (fourth_unit H he hh) (by positivity : 0 ≤ ‖x‖ ^ 4)
    rw [← integral_const_mul] at this
    calc _ = ∫ g, ‖x‖ ^ 4 * (⟪e, v g - mn h⟫_ℝ ^ 4 * Real.exp ⟪h, v g⟫_ℝ) ∂μ := by
          congr 1; funext g; conv_lhs => rw [hx, real_inner_smul_left]
          ring
      _ ≤ _ := this.trans (le_of_eq (by ring))

theorem norm_dev_le {h : E} (hh : ‖h‖ ≤ 11 / 5) (g : G) : ‖v g - mn h‖ ≤ 3 / 2 := by
  have := norm_sub_le (v g) (mn h)
  rw [H.one] at this
  linarith [norm_mn_le hh]

/-- The fourth moment of the length about the mean is at most `1`. -/
theorem norm_four_le {h : E} (hh : ‖h‖ ≤ 11 / 5) :
    ∫ g, ‖v g - mn h‖ ^ 4 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ J 1 (‖h‖ ^ 2 / 4) := by
  have hv := H.cont
  set m := mn h with hm
  set q := ‖m‖ ^ 2 with hq
  have hq1 : q ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_mn_le hh) 2
    rw [hq]; linarith
  have hq0 : 0 ≤ q := sq_nonneg _
  have hp := J_pos 1 (sq4 h)
  have e : ∀ g, ‖v g - m‖ ^ 4 * Real.exp ⟪h, v g⟫_ℝ = (1 - q) ^ 2 * Real.exp ⟪h, v g⟫_ℝ +
      -(4 * (1 - q)) * (⟪m, v g - m⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ) + 4 * (⟪m, v g - m⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ) := fun g => by
    have e1 : ‖v g - m‖ ^ 2 = 1 - q - 2 * ⟪m, v g - m⟫_ℝ := by
      rw [norm_sub_sq_real, H.one, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm m (v g), hq]; ring
    rw [show ‖v g - m‖ ^ 4 = (‖v g - m‖ ^ 2) ^ 2 by ring, e1]; ring
  simp only [e]
  rw [integral_add (intg H (by fun_prop)) (intg H (by fun_prop)), integral_add (intg H (by fun_prop)) (intg H (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul, H.mgf, mean_zero H m h, mul_zero, add_zero]
  have h2 := var_le H m hh
  rw [← hq, ← hm] at h2
  have h3 : ((1 - q) ^ 2 + q) * J 1 (‖h‖ ^ 2 / 4) ≤ 1 * J 1 (‖h‖ ^ 2 / 4) := mul_le_mul_of_nonneg_right (by nlinarith) hp.le
  linarith

omit H

/-- **The mean is Lipschitz in the field.** -/
theorem mn_lip {h k : E} (hh : ‖h‖ ≤ 11 / 5) (hk : ‖k‖ ≤ 11 / 5) : ‖mn h - mn k‖ ≤ 2 / 5 * ‖h - k‖ := by
  set s := ‖h‖ ^ 2 / 4 with hs
  set t := ‖k‖ ^ 2 / 4 with ht
  have hs3 : s ∈ Set.Icc (0 : ℝ) 3 := ⟨sq4 h, by rw [hs]; nlinarith [norm_nonneg h]⟩
  have ht3 : t ∈ Set.Icc (0 : ℝ) 3 := ⟨sq4 k, by rw [ht]; nlinarith [norm_nonneg k]⟩
  have hd : |s - t| ≤ 11 / 10 * ‖h - k‖ := by
    have h1 := abs_norm_sub_norm_le h k
    have e : s - t = (‖h‖ - ‖k‖) * ((‖h‖ + ‖k‖) / 4) := by rw [hs, ht]; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖h‖ + ‖k‖) / 4)]
    calc _ ≤ ‖h - k‖ * (11 / 10) := mul_le_mul h1 (by linarith) (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have hr : |rA s - rA t| ≤ |s - t| / 12 := by
    have m1 : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 3 → b ∈ Set.Icc (0 : ℝ) 3 → a ≤ b → |rA a - rA b| ≤ |a - b| / 12 := fun {a b} ha hb hab => by
      have h1 := rA_antitone ha hb hab
      have h2 := rA_mono' (Set.mem_Ici.2 ha.1) (Set.mem_Ici.2 hb.1) hab
      simp only at h2
      rw [abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
      linarith
    rcases le_total s t with h | h
    · exact m1 hs3 ht3 h
    · rw [abs_sub_comm, abs_sub_comm s t]; exact m1 ht3 hs3 h
  have ra := ratios (sq4 h)
  have e : mn h - mn k = (rA s / 2) • (h - k) + ((rA s - rA t) / 2) • k := by
    rw [mn, mn, ← hs, ← ht, smul_sub]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_two, abs_of_nonneg ra.a0]
  have h1 := mul_le_mul_of_nonneg_right ra.a_le (norm_nonneg (h - k))
  have h2 : |rA s - rA t| / 2 * ‖k‖ ≤ (11 / 10 * ‖h - k‖ / 12) / 2 * (11 / 5) :=
    mul_le_mul (by linarith) hk (norm_nonneg _) (by positivity)
  have := norm_nonneg (h - k)
  linarith

end RH.PatchGap

#print axioms RH.PatchGap.moments
#print axioms RH.PatchGap.fourth_le
#print axioms RH.PatchGap.norm_four_le
#print axioms RH.PatchGap.mn_lip
