import Vendor.Whole.Dec28.TwistedTime.EntropyIntegral

/-!
# The action of a universe around the loop of imaginary time

Tom, 2026-12-28: "Prove the entropy".

Turok and Boyle's gravitational instanton is the scale factor along a loop of imaginary conformal time. Its action needs `∫ a'²` around the loop.

* `re_of_glued`, `re_of_pole`: the shifts and the poles of the scale factor have real part a multiple of `life K`. So the vertical lines in between have no poles.
* `pend`: `A(φ) = (√lapse(φ) − c sin φ)/2`, `c² = K − 2`, is the scale factor along the line half way to the end of time, in the angle `φ` with `dφ/dy = √lapse(φ)`: a pendulum
  (`line_eq`, by uniqueness for ordinary differential equations). For `K < 2` it runs on the unit circle, for `K > 2` between the two turning points.
* `loop_half`: so the integral of `a'²` around that loop is `loopE K`.
* **`loop_action`**: it is `loopE K` on every vertical line whose real part is not a multiple of `life K`: the action does not depend on where the loop is drawn, as Turok and Boyle say.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology Set MeasureTheory

namespace IsAeon

variable {K : ℝ} {b : ℂ → ℂ}

/-! ## 1. Where the poles are -/

/-- A shift has real part a multiple of the life. -/
theorem re_of_glued (hb : IsAeon K b) (hK : K ^ 2 ≠ 4) {ω : ℂ} (h : ω ∈ glued b) : ∃ m : ℤ, ω.re = m * life K := by
  obtain ⟨ε, hε, hs⟩ := mem_glued_iff.1 h
  have h1 := hs.add (hb.shift_conj hε hs)
  rw [show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, show ω + (starRingEnd ℂ) ω = ((2 * ω.re : ℝ) : ℂ) by
    apply Complex.ext <;> simp [two_mul]] at h1
  obtain ⟨m, hm⟩ := (hb.real_period_iff hK _).1 h1
  exact ⟨m, by linarith⟩

/-- So has a pole. -/
theorem re_of_pole (hb : IsAeon K b) (hK : K ^ 2 ≠ 4) {x : ℂ} (hx : Tendsto (fun z => (b z)⁻¹) (𝓝[≠] x) (𝓝 0)) : ∃ m : ℤ, x.re = m * life K := by
  obtain ⟨ε, hε, hs⟩ := hb.inv_of_pole hx
  have hc : (starRingEnd ℂ) ε = ε := by rcases hε with rfl | rfl <;> simp
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  -- the conjugate pole, with the same sign
  have h1 : Same (fun z => (b (z + (starRingEnd ℂ) x))⁻¹) fun z => ε * b z := by
    have h2 := (hs.comp continuous_conj (starRingEnd ℂ).injective).map (starRingEnd ℂ)
    have h3 := hb.conj_same.add ((starRingEnd ℂ) x)
    intro y
    filter_upwards [h2 y, h3 y, hb.conj_same y] with z k2 k3 k4
    rw [← k3, map_add, conj_conj, ← map_inv₀, k2, map_mul, hc, k4]
  have h4 : Shift b 1 ((2 * x.re : ℝ) : ℂ) := by
    have h5 := h1.add x
    intro y
    filter_upwards [hs y, h5 y] with z k1 k2
    have k3 : b (z + x) = (ε * b z)⁻¹ := by rw [← k1, inv_inv]
    have k4 : b (z + x + (starRingEnd ℂ) x) = (ε * b (z + x))⁻¹ := by rw [← k2, inv_inv]
    rw [show z + ((2 * x.re : ℝ) : ℂ) = z + x + (starRingEnd ℂ) x by
      rw [add_assoc, Complex.add_conj, ofReal_mul, ofReal_ofNat], k4, k3, mul_inv, inv_inv, ← mul_assoc,
      inv_mul_cancel₀ hε0]
  obtain ⟨m, hm⟩ := (hb.real_period_iff hK _).1 h4
  exact ⟨m, by linarith⟩

/-- Off those columns the scale factor is analytic. -/
theorem analytic_column (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) (hK : K ^ 2 ≠ 4) {z : ℂ}
    (hz : ∀ m : ℤ, z.re ≠ m * life K) : AnalyticAt ℂ b z := by
  rcases limit_or_pole (hb.mero z) with ⟨v, hv⟩ | hp
  · exact hn _ v hv
  · obtain ⟨m, hm⟩ := hb.re_of_pole hK hp
    exact absurd hm (hz m)

/-- Two analytic values that agree off isolated points agree. -/
theorem _root_.RH.TwistedTime.Same.eq_of_analytic {f g : ℂ → ℂ} (h : Same f g) {z : ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) ((h.symm.tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds)))

/-- Friedmann's equations at an analytic point. -/
theorem at_analytic {K : ℂ} (hb : IsAeon K b) {z : ℂ} (hz : AnalyticAt ℂ b z) :
    deriv b z ^ 2 = b z ^ 4 - K * b z ^ 2 + 1 ∧ deriv (deriv b) z = 2 * b z ^ 3 - K * b z := by
  refine ⟨?_, (hb.second_order hz).self_of_nhds⟩
  obtain ⟨d, hd, hdv⟩ := hb.friedmann.at_limit (hb.mero z) (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [tendsto_nhds_unique hd (hz.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)] at hdv

/-! ## 2. The pendulum -/

/-- The scale factor along the line half way to the end of time, in the angle of the pendulum. -/
def pend (K : ℝ) (c : ℂ) (φ : ℝ) : ℂ := ((√(lapse K φ) : ℝ) - c * (Real.sin φ : ℝ)) / 2

/-- Its speed in ordinary time. -/
def pendV (K : ℝ) (c : ℂ) (φ : ℝ) : ℂ := I * c * (Real.cos φ : ℝ) * pend K c φ

/-- The imaginary time at the angle `φ`. -/
def pendY (K φ₀ φ : ℝ) : ℝ := ∫ θ in φ₀..φ, 1 / √(lapse K θ)

section Pendulum

variable {c : ℂ}

theorem lapse_c (hc : c ^ 2 = K - 2) (φ : ℝ) : (lapse K φ : ℂ) = 4 + c ^ 2 * (Real.sin φ : ℝ) ^ 2 := by
  rw [hc, lapse_eq]; push_cast; ring

theorem sqrt_c (hK : -2 < K) (φ : ℝ) : ((√(lapse K φ) : ℝ) : ℂ) ^ 2 = lapse K φ := by
  exact_mod_cast Real.sq_sqrt (lapse_pos hK φ).le

theorem two_pend_sq (hK : -2 < K) (hc : c ^ 2 = K - 2) (φ : ℝ) :
    2 * pend K c φ ^ 2 = lapse K φ - 2 - c * (Real.sin φ : ℝ) * (√(lapse K φ) : ℝ) := by
  have h1 := sqrt_c hK φ
  have h2 := lapse_c hc φ
  unfold pend
  linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2

theorem hasDerivAt_pend (hK : -2 < K) (hc : c ^ 2 = K - 2) (φ : ℝ) :
    HasDerivAt (pend K c) (I / (√(lapse K φ) : ℝ) * pendV K c φ) φ := by
  have hs : ((√(lapse K φ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (lapse_pos hK φ)).ne'
  have h1 := ((hasDerivAt_sqrt_lapse hK φ).ofReal_comp.sub (((Real.hasDerivAt_sin φ).ofReal_comp).const_mul c)).div_const 2
  refine h1.congr_deriv ?_
  unfold pendV pend
  push_cast
  have h2 : (K : ℂ) = c ^ 2 + 2 := by rw [hc]; ring
  rw [h2]
  field_simp
  linear_combination (-(c * (cos φ) * ((√(lapse K φ) : ℝ) - c * sin φ))) * I_sq

theorem hasDerivAt_pendV (hK : -2 < K) (hc : c ^ 2 = K - 2) (φ : ℝ) :
    HasDerivAt (pendV K c) (I / (√(lapse K φ) : ℝ) * (2 * pend K c φ ^ 3 - K * pend K c φ)) φ := by
  have hs : ((√(lapse K φ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (lapse_pos hK φ)).ne'
  have h1 := (((Real.hasDerivAt_cos φ).ofReal_comp).const_mul (I * c)).fun_mul (hasDerivAt_pend hK hc φ)
  refine h1.congr_deriv ?_
  have h2 := two_pend_sq hK hc φ
  have h3 := lapse_c hc φ
  have h4 := sqrt_c hK φ
  have h5 : ((Real.sin φ : ℝ) : ℂ) ^ 2 + ((Real.cos φ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq φ
  have hKc : (K : ℂ) = c ^ 2 + 2 := by rw [hc]; ring
  rw [show 2 * pend K c φ ^ 3 = 2 * pend K c φ ^ 2 * pend K c φ by ring, h2, h3, hKc]
  unfold pendV
  generalize pend K c φ = A
  generalize ((√(lapse K φ) : ℝ) : ℂ) = R at *
  push_cast
  push_cast at h5
  generalize Complex.sin φ = s at *
  generalize Complex.cos φ = q at *
  field_simp
  linear_combination (c ^ 2 * q ^ 2 * A) * I_sq - c ^ 2 * A * h5

theorem hasDerivAt_pendY (hK : -2 < K) (φ₀ φ : ℝ) : HasDerivAt (pendY K φ₀) (1 / √(lapse K φ)) φ :=
  intervalIntegral.integral_hasDerivAt_right ((cont_div hK continuous_const).intervalIntegrable _ _)
    (cont_div hK continuous_const).stronglyMeasurable.stronglyMeasurableAtFilter (cont_div hK continuous_const).continuousAt

theorem lapse_periodic (K : ℝ) : Function.Periodic (lapse K) Real.pi := fun θ => by
  unfold lapse; rw [Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Once round the pendulum is once round the loop of imaginary time. -/
theorem pendY_loop (hK : -2 < K) (φ₀ : ℝ) : pendY K φ₀ (φ₀ + 2 * Real.pi) = 2 * life (-K) := by
  have hp : Function.Periodic (fun θ => 1 / √(lapse K θ)) Real.pi := fun θ => by simp only [lapse_periodic K θ]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => 1 / √(lapse K θ)) volume a b := fun a b => (cont_div hK continuous_const).intervalIntegrable _ _
  rw [pendY, ← intervalIntegral.integral_add_adjacent_intervals (hi φ₀ (φ₀ + Real.pi)) (hi _ _), show φ₀ + 2 * Real.pi = φ₀ + Real.pi + Real.pi by ring,
    hp.intervalIntegral_add_eq φ₀ 0, hp.intervalIntegral_add_eq (φ₀ + Real.pi) 0, zero_add, ← J₀_eq_life hK]
  unfold J₀
  ring

/-- **The scale factor along the line is the pendulum**, by uniqueness for ordinary differential equations: if they agree at one angle with their speeds they agree over the whole loop. -/
theorem line_eq (hb : IsAeon K b) (hK : -2 < K) (hc : c ^ 2 = K - 2) {x φ₀ : ℝ} (han : ∀ y : ℝ, AnalyticAt ℂ b (x + y * I)) (h0 : b x = pend K c φ₀)
    (h1 : deriv b x = pendV K c φ₀) :
    ∀ φ ∈ Icc φ₀ (φ₀ + 2 * Real.pi), b (x + pendY K φ₀ φ * I) = pend K c φ ∧ deriv b (x + pendY K φ₀ φ * I) = pendV K c φ := by
  set γ : ℝ → ℂ := fun φ => x + pendY K φ₀ φ * I with hγ
  have hγd : ∀ φ, HasDerivAt γ (I / (√(lapse K φ) : ℝ)) φ := fun φ => by
    refine (((hasDerivAt_pendY hK φ₀ φ).ofReal_comp.mul_const I).const_add (x : ℂ)).congr_deriv ?_
    push_cast; ring
  set f : ℝ → ℂ × ℂ := fun φ => (b (γ φ), deriv b (γ φ)) with hf
  set g : ℝ → ℂ × ℂ := fun φ => (pend K c φ, pendV K c φ) with hg
  set w : ℂ × ℂ → ℂ × ℂ := fun p => (p.2, 2 * p.1 ^ 3 - K * p.1) with hw
  set v : ℝ → ℂ × ℂ → ℂ × ℂ := fun φ p => (I / (√(lapse K φ) : ℝ)) • w p with hv
  have hfd : ∀ φ, HasDerivAt f (v φ (f φ)) φ := fun φ => by
    have k1 : HasDerivAt (fun φ => b (γ φ)) (deriv b (γ φ) * (I / (√(lapse K φ) : ℝ))) φ := HasDerivAt.comp φ (han _).differentiableAt.hasDerivAt (hγd φ)
    have k2 : HasDerivAt (fun φ => deriv b (γ φ)) (deriv (deriv b) (γ φ) * (I / (√(lapse K φ) : ℝ))) φ :=
      HasDerivAt.comp (h₂ := deriv b) φ (han _).deriv.differentiableAt.hasDerivAt (hγd φ)
    rw [(hb.at_analytic (han _)).2] at k2
    refine (k1.prodMk k2).congr_deriv ?_
    simp only [hv, hw, hf, Prod.smul_mk, smul_eq_mul]
    rw [mul_comm, mul_comm (2 * b (γ φ) ^ 3 - (K : ℂ) * b (γ φ))]
  have hgd : ∀ φ, HasDerivAt g (v φ (g φ)) φ := fun φ => (hasDerivAt_pend hK hc φ).prodMk (hasDerivAt_pendV hK hc φ)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun φ => (hfd φ).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun φ => (hgd φ).continuousAt
  -- both stay in a ball, where the vector field is Lipschitz
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc (a := φ₀) (b := φ₀ + 2 * Real.pi)).exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc (a := φ₀) (b := φ₀ + 2 * Real.pi)).exists_bound_of_continuousOn hgc.continuousOn
  set R := max R₁ R₂ with hR
  have hwc : ContDiff ℝ 1 w := by
    refine contDiff_snd.prodMk ?_
    exact (contDiff_const.mul (contDiff_fst.pow 3)).sub (contDiff_const.mul contDiff_fst)
  obtain ⟨L, hL⟩ := hwc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall (0 : ℂ × ℂ) R) (isCompact_closedBall _ _)
  set δ := min 4 (2 + K) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hcoef : ∀ φ, ‖I / ((√(lapse K φ) : ℝ) : ℂ)‖₊ ≤ (Real.toNNReal (1 / √δ)) := fun φ => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity), norm_div, norm_I, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hδ0) (Real.sqrt_le_sqrt (lapse_ge (min_le_left _ _) (min_le_right _ _) φ))
  have hvL : ∀ φ ∈ Ico φ₀ (φ₀ + 2 * Real.pi), LipschitzOnWith (Real.toNNReal (1 / √δ) * L) (v φ) (Metric.closedBall 0 R) := fun φ _ => by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    have h3 := hL.dist_le_mul p hp q hq
    simp only [hv, dist_smul₀]
    push_cast
    rw [mul_assoc]
    have h4 : ‖I / ((√(lapse K φ) : ℝ) : ℂ)‖ ≤ (Real.toNNReal (1 / √δ) : ℝ) := by exact_mod_cast hcoef φ
    exact mul_le_mul h4 h3 dist_nonneg (NNReal.coe_nonneg _)
  have hEq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => Metric.closedBall 0 R) hvL hfc.continuousOn (fun φ _ => (hfd φ).hasDerivWithinAt)
    (fun φ hφ => mem_closedBall_zero_iff.2 ((hR₁ φ ⟨hφ.1, hφ.2.le⟩).trans (le_max_left _ _))) hgc.continuousOn (fun φ _ => (hgd φ).hasDerivWithinAt)
    (fun φ hφ => mem_closedBall_zero_iff.2 ((hR₂ φ ⟨hφ.1, hφ.2.le⟩).trans (le_max_right _ _)))
    (by simp only [hf, hg, hγ, pendY, intervalIntegral.integral_same, ofReal_zero, zero_mul, add_zero]; rw [h0, h1])
  intro φ hφ
  have h2 := hEq hφ
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- **The loop integral of the pendulum.** -/
theorem loop_of_line (hb : IsAeon K b) (hK : -2 < K) (hc : c ^ 2 = K - 2) {x φ₀ : ℝ} (han : ∀ y : ℝ, AnalyticAt ℂ b (x + y * I)) (h0 : b x = pend K c φ₀)
    (h1 : deriv b x = pendV K c φ₀) : ∫ y in (0 : ℝ)..2 * life (-K), deriv b (x + y * I) ^ 2 = loopE K := by
  have hl := hb.line_eq hK hc han h0 h1
  have hcont : Continuous fun y : ℝ => deriv b (x + y * I) ^ 2 := continuous_iff_continuousAt.2 fun y =>
    ((han y).deriv.continuousAt.comp (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop)).pow 2
  -- in the angle
  have hsub := intervalIntegral.integral_deriv_smul_comp' (a := φ₀) (b := φ₀ + 2 * Real.pi) (f := pendY K φ₀) (f' := fun φ => 1 / √(lapse K φ))
    (g := fun y : ℝ => deriv b (x + y * I) ^ 2) (fun φ _ => hasDerivAt_pendY hK φ₀ φ) (cont_div hK continuous_const).continuousOn hcont.continuousOn
  rw [pendY_loop hK, show pendY K φ₀ φ₀ = 0 from intervalIntegral.integral_same] at hsub
  rw [← hsub]
  -- split into the real part and an odd part
  set F : ℝ → ℝ := fun φ => (2 - K) / 2 * (Real.cos φ ^ 2 * (lapse K φ - 2) / √(lapse K φ)) with hF
  have key : ∀ φ ∈ uIcc φ₀ (φ₀ + 2 * Real.pi), (1 / √(lapse K φ)) • ((fun y : ℝ => deriv b (x + y * I) ^ 2) ∘ pendY K φ₀) φ =
      (F φ : ℂ) + c ^ 3 / 2 * ((Real.cos φ ^ 2 * Real.sin φ : ℝ) : ℂ) := fun φ hφ => by
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    have hs : ((√(lapse K φ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (lapse_pos hK φ)).ne'
    have h2 := two_pend_sq hK hc φ
    have hKc : (K : ℂ) = c ^ 2 + 2 := by rw [hc]; ring
    simp only [Function.comp_apply, (hl φ hφ).2, hF, pendV, real_smul]
    push_cast
    rw [hKc]
    field_simp
    have h3 : (I * c * Complex.cos φ * pend K c φ) ^ 2 * 2 = -(c ^ 2 * Complex.cos φ ^ 2) * (2 * pend K c φ ^ 2) := by
      linear_combination (2 * c ^ 2 * Complex.cos φ ^ 2 * pend K c φ ^ 2) * I_sq
    rw [h2] at h3
    push_cast at h3
    linear_combination h3
  rw [intervalIntegral.integral_congr key]
  have hFc : Continuous F := continuous_const.mul (cont_div hK ((Real.continuous_cos.pow 2).mul ((continuous_lapse K).sub continuous_const)))
  have hFp : Function.Periodic F Real.pi := fun φ => by
    simp only [hF, lapse_periodic K φ, Real.cos_add_pi]; ring
  have hodd : ∫ φ in φ₀..φ₀ + 2 * Real.pi, Real.cos φ ^ 2 * Real.sin φ = 0 := by
    have h2 : ∀ φ ∈ uIcc φ₀ (φ₀ + 2 * Real.pi), HasDerivAt (fun φ => -(Real.cos φ ^ 3) / 3) (Real.cos φ ^ 2 * Real.sin φ) φ := fun φ _ =>
      (((Real.hasDerivAt_cos φ).fun_pow 3).fun_neg.div_const 3).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 ((by fun_prop : Continuous fun φ : ℝ => Real.cos φ ^ 2 * Real.sin φ).intervalIntegrable _ _), Real.cos_add_two_pi, sub_self]
  have g1 : IntervalIntegrable (fun φ => (F φ : ℂ)) volume φ₀ (φ₀ + 2 * Real.pi) := (Complex.continuous_ofReal.comp hFc).intervalIntegrable _ _
  have g2 : IntervalIntegrable (fun φ : ℝ => c ^ 3 / 2 * ((Real.cos φ ^ 2 * Real.sin φ : ℝ) : ℂ)) volume φ₀ (φ₀ + 2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun φ : ℝ => Real.cos φ ^ 2 * Real.sin φ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add g1 g2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd, ofReal_zero, mul_zero, add_zero]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable φ₀ (φ₀ + Real.pi)) (hFc.intervalIntegrable _ _),
    show φ₀ + 2 * Real.pi = φ₀ + Real.pi + Real.pi by ring, hFp.intervalIntegral_add_eq φ₀ 0, hFp.intervalIntegral_add_eq (φ₀ + Real.pi) 0, zero_add, loopE,
    intervalIntegral.integral_const_mul]
  ring

end Pendulum

/-! ## 3. The line half way to the end of time -/

/-- `b` is analytic at `−z` where it is at `z`, and odd there. -/
theorem neg_analytic {K : ℂ} (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) {z : ℂ} (hz : AnalyticAt ℂ b z) :
    AnalyticAt ℂ b (-z) ∧ b (-z) = -b z := by
  have h1 : Tendsto b (𝓝[≠] (-z)) (𝓝 (-b z)) := by
    refine (lim_neg (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).neg.congr' ?_
    filter_upwards [hb.odd (-z)] with w hw
    rw [hw, neg_neg]
  have h2 := hn _ _ h1
  exact ⟨h2, tendsto_nhds_unique (h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1⟩

/-- **Half way to the end of time the size is `1`** and the speed `√(2 − K)`, for a universe that never turns. -/
theorem half_time (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) (hK : K < 2) :
    b ((life K / 2 : ℝ) : ℂ) = 1 ∧ deriv b ((life K / 2 : ℝ) : ℂ) = (√(2 - K) : ℝ) := by
  have hl : life K = toInfinity K := if_pos hK
  obtain ⟨h0, hin, hp⟩ := hb.end_of_time hn hK
  rw [← hl] at h0 hin hp
  set h := life K / 2 with hh
  have hmem : h ∈ Ioo 0 (life K) := ⟨by linarith, by linarith⟩
  obtain ⟨ha, hpos⟩ := hin h hmem
  have hspeed : 0 < (deriv b h).re := (hb.clock_run (T := h) (fun s hs => by
    have h1 : AnalyticAt ℂ b (s : ℝ) := by
      rcases hs.1.eq_or_lt with h2 | h2
      · rw [← h2]; simpa using hb.analytic
      · exact (hin s ⟨h2, by linarith [hs.2]⟩).1
    exact ⟨h1, hb.speed_ne hK h1⟩) ⟨hmem.1.le, le_rfl⟩).1
  obtain ⟨e1, e2, e3, -⟩ := hb.real_at ha
  -- the crossover at the end of time, half way
  obtain ⟨ε, hε, hs⟩ := hb.inv_of_pole hp
  obtain ⟨ham, hodd⟩ := hb.neg_analytic hn ha
  have hsum : (-(h : ℂ)) + (life K : ℂ) = h := by simp only [hh]; push_cast; ring
  have h3 : (b (-(h : ℂ) + (life K : ℂ)))⁻¹ = ε * b (-(h : ℂ)) := by
    refine hs.eq_of_analytic (z := -(h : ℂ)) ?_ (continuousAt_const.mul ham.continuousAt)
    refine ContinuousAt.inv₀ (ContinuousAt.comp (g := b) (f := fun z => z + (life K : ℂ)) (by rw [hsum]; exact ha.continuousAt) (by fun_prop)) ?_
    rw [hsum, ← e1]
    exact ofReal_ne_zero.2 hpos.ne'
  rw [hsum, hodd] at h3
  have hbne : b h ≠ 0 := by rw [← e1]; exact ofReal_ne_zero.2 hpos.ne'
  have h4 : ε * b h ^ 2 = -1 := by
    have h5 : b h * (b h)⁻¹ = b h * (ε * -b h) := by rw [h3]
    rw [mul_inv_cancel₀ hbne] at h5
    linear_combination h5
  have h5 : (b h).re = 1 := by
    rw [← e1] at h4
    rcases hε with rfl | rfl
    · exfalso
      have h6 : (((b h).re ^ 2 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by push_cast; linear_combination h4
      have h7 : (b h).re ^ 2 = -1 := by exact_mod_cast h6
      nlinarith [sq_nonneg (b h).re]
    · have h6 : (((b h).re ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; linear_combination -h4
      have h7 : (b h).re ^ 2 = 1 := by exact_mod_cast h6
      nlinarith
  rw [h5] at e3
  refine ⟨by rw [← e1, h5, ofReal_one], ?_⟩
  rw [← e2]
  congr 1
  rw [← Real.sqrt_sq hspeed.le, e3]
  congr 1; ring

theorem maxSize_eq (hK : 2 < K) : maxSize K = (√(2 + K) - √(K - 2)) / 2 := by
  have hp2 : √(2 + K) ^ 2 = 2 + K := Real.sq_sqrt (by linarith)
  have hq2 : √(K - 2) ^ 2 = K - 2 := Real.sq_sqrt (by linarith)
  have hle : √(K - 2) ≤ √(2 + K) := Real.sqrt_le_sqrt (by linarith)
  have h1 : √(K ^ 2 - 4) = √(2 + K) * √(K - 2) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  rw [maxSize, h1, show (K - √(2 + K) * √(K - 2)) / 2 = ((√(2 + K) - √(K - 2)) / 2) ^ 2 by
    rw [div_pow, sub_sq, hp2, hq2]; ring]
  exact Real.sqrt_sq (by linarith)

/-- **The loop half way to the end of time.** -/
theorem loop_half (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) (h1 : -2 < K) (h2 : K ≠ 2) :
    ∫ y in (0 : ℝ)..2 * life (-K), deriv b ((life K / 2 : ℝ) + y * I) ^ 2 = loopE K := by
  have hK4 : K ^ 2 ≠ 4 := fun h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h]; norm_num : K ^ 2 = 2 ^ 2) with h3 | h3
    · exact h2 h3
    · linarith
  have hl := (hb.real_shifts hK4).1
  have han : ∀ y : ℝ, AnalyticAt ℂ b ((life K / 2 : ℝ) + y * I) := fun y => hb.analytic_column hn hK4 fun m hm => by
    have h3 : life K / 2 = m * life K := by simpa using hm
    have h4 : (1 : ℝ) = 2 * m := mul_left_cancel₀ hl.ne' (by linarith : life K * 1 = life K * (2 * m))
    have h5 : (1 : ℤ) = 2 * m := by exact_mod_cast h4
    omega
  rcases lt_or_gt_of_ne h2 with h | h
  · obtain ⟨k1, k2⟩ := hb.half_time hn h
    have hs : ((√(2 - K) : ℝ) : ℂ) ^ 2 = 2 - K := by exact_mod_cast Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 - K)
    have h4 : √(lapse K 0) = 2 := by
      rw [show lapse K 0 = 2 ^ 2 by unfold lapse; norm_num]; exact Real.sqrt_sq (by norm_num)
    refine hb.loop_of_line (c := -I * (√(2 - K) : ℝ)) (φ₀ := 0) h1 ?_ han ?_ ?_
    · rw [mul_pow, neg_pow, I_sq, hs]; ring
    · rw [k1, pend, h4]; norm_num
    · rw [k2, pendV, pend, h4, Real.cos_zero, Real.sin_zero]
      push_cast
      linear_combination ((√(2 - K) : ℝ) : ℂ) * I_sq
  · obtain ⟨ρ, α, hρ, hα, hin, h0, hq, hsw, hint, hv, hd⟩ := hb.turn hn h
    have hm := eq_maxSize h hα h0 hq
    have hlρ : life K = 2 * ρ := by rw [life, if_neg (not_lt.2 h.le), ← hm, hint]
    have hs : ((√(K - 2) : ℝ) : ℂ) ^ 2 = K - 2 := by exact_mod_cast Real.sq_sqrt (by linarith : (0 : ℝ) ≤ K - 2)
    have h4 : lapse K (Real.pi / 2) = 2 + K := by unfold lapse; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have h5 : life K / 2 = ρ := by rw [hlρ]; ring
    refine hb.loop_of_line (c := (√(K - 2) : ℝ)) (φ₀ := Real.pi / 2) h1 hs han ?_ ?_
    · rw [h5, hv, hm, maxSize_eq h, pend, h4, Real.sin_pi_div_two]; push_cast; ring
    · rw [h5, hd, pendV, Real.cos_pi_div_two]; simp

/-! ## 4. Every loop -/

/-- The speed has the periods of the scale factor. -/
theorem deriv_period {ω z : ℂ} (h : Shift b 1 ω) (hz : AnalyticAt ℂ b z) (hz' : AnalyticAt ℂ b (z + ω)) : deriv b (z + ω) = deriv b z := by
  have h1 := h.deriv.eq_of_analytic (z := z) (by
    rw [show deriv (fun z => b (z + ω)) = fun z => deriv b (z + ω) from funext fun z => deriv_comp_add_const _ _ _]
    exact ContinuousAt.comp (g := deriv b) (f := fun z => z + ω) hz'.deriv.continuousAt (by fun_prop)) (by
    rw [show deriv (fun z => 1 * b z) = deriv b by simp]
    exact hz.deriv.continuousAt)
  rw [deriv_comp_add_const] at h1
  simpa using h1

theorem deriv_neg_eq {K : ℂ} (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) {z : ℂ} (hz : AnalyticAt ℂ b z) :
    deriv b (-z) = deriv b z := by
  have h0 := (hb.neg_analytic hn hz).1
  have h1 := hb.odd.deriv.eq_of_analytic (z := z) (by
    rw [show deriv (fun z => b (-z)) = fun z => -deriv b (-z) from funext fun z => deriv_comp_neg _ _]
    exact (ContinuousAt.comp (g := deriv b) (f := fun z => -z) h0.deriv.continuousAt (by fun_prop)).neg) (by
    rw [show deriv (fun z => -b z) = fun z => -deriv b z from funext fun z => deriv.fun_neg]
    exact hz.deriv.continuousAt.neg)
  rw [deriv_comp_neg, deriv.fun_neg] at h1
  exact neg_injective h1

/-- **The action does not depend on where the loop is drawn**: on every vertical line whose real part is not a multiple of the life the integral of `b'²` over one loop of imaginary time
is `loopE K`. -/
theorem loop_normal (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) (h1 : -2 < K) (h2 : K ≠ 2) {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ m * life K) : ∫ y in (0 : ℝ)..2 * life (-K), deriv b (x + y * I) ^ 2 = loopE K := by
  have hK4 : K ^ 2 ≠ 4 := fun h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h]; norm_num : K ^ 2 = 2 ^ 2) with h3 | h3
    · exact h2 h3
    · linarith
  have hl := (hb.real_shifts hK4).1
  have hβ : Shift b 1 (((2 * life (-K) : ℝ) : ℂ) * I) := ((hb.imag_shifts hK4).2.1 _).2 ⟨1, by push_cast; ring⟩
  have han : ∀ {x : ℝ}, (∀ m : ℤ, x ≠ m * life K) → ∀ y : ℝ, AnalyticAt ℂ b (x + y * I) := fun hx y =>
    hb.analytic_column hn hK4 (by simpa using hx)
  have hin : ∀ {x : ℝ}, 0 < x → x < life K → ∀ m : ℤ, x ≠ m * life K := fun h0 h3 m hm => by
    rw [hm] at h0 h3
    have h4 : (0 : ℝ) < m := (pos_iff_pos_of_mul_pos h0).2 hl
    have h5 : (m : ℝ) < 1 := by nlinarith
    have h6 : (0 : ℤ) < m := by exact_mod_cast h4
    have h7 : m < 1 := by exact_mod_cast h5
    omega
  -- between two columns of poles: the rectangle has no poles, and its horizontal sides cancel
  have hbetween : ∀ x : ℝ, 0 < x → x < life K → ∫ y in (0 : ℝ)..2 * life (-K), deriv b (x + y * I) ^ 2 = loopE K := fun x h0 h3 => by
    rw [← hb.loop_half hn h1 h2]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun z => deriv b z ^ 2) ((life K / 2 : ℝ) : ℂ) (x + ((2 * life (-K) : ℝ) : ℂ) * I) (by
      intro z hz
      have hz1 : z.re ∈ uIcc (life K / 2) x := by simpa using hz.1
      have hz2 : 0 < z.re ∧ z.re < life K := by
        rcases le_total (life K / 2) x with h4 | h4
        · rw [uIcc_of_le h4] at hz1; exact ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
        · rw [uIcc_of_ge h4] at hz1; exact ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
      exact ((hb.analytic_column hn hK4 (hin hz2.1 hz2.2)).deriv.pow 2).differentiableAt.differentiableWithinAt)
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, ofReal_zero, zero_mul] at hrect
    have hhor : ∫ t in (life K / 2)..x, deriv b (t : ℂ) ^ 2 = ∫ t in (life K / 2)..x, deriv b ((t : ℂ) + ((2 * life (-K) : ℝ) : ℂ) * I) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht2 : 0 < t ∧ t < life K := by
        rcases le_total (life K / 2) x with h4 | h4
        · rw [uIcc_of_le h4] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · rw [uIcc_of_ge h4] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      show deriv b (t : ℂ) ^ 2 = _
      rw [deriv_period hβ (by simpa using han (hin ht2.1 ht2.2) 0) (han (hin ht2.1 ht2.2) _)]
    rw [hhor, sub_self, zero_add, ← smul_sub, smul_eq_zero] at hrect
    exact sub_eq_zero.1 (hrect.resolve_left I_ne_zero)
  -- the mirror line
  have hneg : ∀ x : ℝ, (∀ m : ℤ, x ≠ m * life K) →
      ∫ y in (0 : ℝ)..2 * life (-K), deriv b ((-x : ℝ) + y * I) ^ 2 = ∫ y in (0 : ℝ)..2 * life (-K), deriv b (x + y * I) ^ 2 := fun x hx => by
    have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * life (-K)) (fun y : ℝ => deriv b (x + y * I) ^ 2) (2 * life (-K))
    rw [sub_self, sub_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e1 : ((-x : ℝ) : ℂ) + y * I = -(x + ((-y : ℝ) : ℂ) * I) := by push_cast; ring
    have e2 : (x : ℂ) + ((2 * life (-K) - y : ℝ) : ℂ) * I = x + ((-y : ℝ) : ℂ) * I + ((2 * life (-K) : ℝ) : ℂ) * I := by push_cast; ring
    show deriv b _ ^ 2 = deriv b _ ^ 2
    rw [e1, hb.deriv_neg_eq hn (han hx _), e2, deriv_period hβ (han hx _) (by rw [← e2]; exact han hx _)]
  -- back to one period
  set n := ⌊(x + life K) / (2 * life K)⌋ with hnn
  have h2l : 0 < 2 * life K := by linarith
  have hlo : 0 ≤ x + life K - n * (2 * life K) := by
    have := (le_div_iff₀ h2l).1 (Int.floor_le ((x + life K) / (2 * life K))); linarith
  have hhi : x + life K - n * (2 * life K) < 2 * life K := by
    have := (div_lt_iff₀ h2l).1 (Int.lt_floor_add_one ((x + life K) / (2 * life K))); rw [← hnn] at this; linarith
  set r := x - n * (2 * life K) with hr
  have hrx : ∀ m : ℤ, r ≠ m * life K := fun m hm => hx (m + 2 * n) (by push_cast; rw [hr] at hm; linarith)
  have hper : Shift b 1 ((n * (2 * life K) : ℝ) : ℂ) := (hb.real_period_iff hK4 _).2 ⟨n, rfl⟩
  have hxr : ∫ y in (0 : ℝ)..2 * life (-K), deriv b (x + y * I) ^ 2 = ∫ y in (0 : ℝ)..2 * life (-K), deriv b (r + y * I) ^ 2 := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e1 : (x : ℂ) + y * I = r + y * I + ((n * (2 * life K) : ℝ) : ℂ) := by rw [hr]; push_cast; ring
    show deriv b _ ^ 2 = deriv b _ ^ 2
    rw [e1, deriv_period hper (han hrx y) (by rw [← e1]; exact han hx y)]
  rw [hxr]
  rcases lt_trichotomy r 0 with h | h | h
  · have h3 := hneg (-r) (fun m hm => hrx (-m) (by push_cast; linarith))
    rw [neg_neg] at h3
    rw [h3]
    refine hbetween _ (by linarith) ?_
    refine lt_of_le_of_ne (by linarith) fun h4 => hrx (-1) (by push_cast; linarith)
  · exact absurd (by rw [h]; simp) (hrx 0)
  · exact hbetween _ h (by linarith)

/-- **The action around the loop of imaginary time**, for every scale factor and every vertical line on which it is analytic and whose real part is not a multiple of the life. -/
theorem loop_action (ha : IsAeon K b) (h1 : -2 < K) (h2 : K ≠ 2) {x : ℝ} (hx : ∀ m : ℤ, x ≠ m * life K) (han : ∀ y : ℝ, AnalyticAt ℂ b (x + y * I)) :
    ∫ y in (0 : ℝ)..2 * life (-K), deriv b (x + y * I) ^ 2 = loopE K := by
  obtain ⟨c, hc, hbc, hn⟩ := ha.exists_normal
  have hK4 : K ^ 2 ≠ 4 := fun h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h]; norm_num : K ^ 2 = 2 ^ 2) with h3 | h3
    · exact h2 h3
    · linarith
  rw [← hc.loop_normal hn h1 h2 hx]
  refine intervalIntegral.integral_congr fun y _ => ?_
  show deriv b _ ^ 2 = deriv c _ ^ 2
  rw [hbc.deriv.eq_of_analytic (han y).deriv.continuousAt (hc.analytic_column hn hK4 (by simpa using hx)).deriv.continuousAt]

end IsAeon

end RH.TwistedTime
