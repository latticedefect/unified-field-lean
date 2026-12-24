import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace R35

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} {a b : Ω → ℝ}

/-- The rooted integral used for nonnegative magnitudes in Experiment 46B. -/
def moment (μ : Measure Ω) (p : ℝ) (a : Ω → ℝ) : ℝ :=
  (∫ ω, a ω ^ p ∂μ) ^ (1 / p)

/-- Domination gives both the integrability needed to interpret the integral and its bound. -/
theorem moment_mono (hp : 0 < p) (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω)
    (ma : AEStronglyMeasurable a μ) (hab : ∀ᵐ ω ∂μ, a ω ≤ b ω)
    (ib : Integrable (fun ω => b ω ^ p) μ) :
    Integrable (fun ω => a ω ^ p) μ ∧ moment μ p a ≤ moment μ p b := by
  have hpow : ∀ᵐ ω ∂μ, a ω ^ p ≤ b ω ^ p := by
    filter_upwards [ha, hab] with ω hω h
    exact Real.rpow_le_rpow hω h hp.le
  have hn : ∀ᵐ ω ∂μ, 0 ≤ a ω ^ p := ha.mono fun _ h => Real.rpow_nonneg h _
  have ia : Integrable (fun ω => a ω ^ p) μ := by
    have hc : Continuous (fun x : ℝ => x ^ p) :=
      continuous_id.rpow_const (fun _ => Or.inr hp.le)
    refine ib.mono' (hc.comp_aestronglyMeasurable ma) ?_
    filter_upwards [hn, hpow] with ω hω h
    rw [Real.norm_of_nonneg hω]
    exact h
  exact ⟨ia, Real.rpow_le_rpow (integral_nonneg_of_ae hn)
    (integral_mono_ae ia ib hpow) (one_div_pos.mpr hp).le⟩

private theorem abs_rpow_ae (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω) (p : ℝ) :
    (fun ω => ‖a ω‖ ^ p) =ᵐ[μ] (fun ω => a ω ^ p) := by
  filter_upwards [ha] with ω hω
  rw [Real.norm_of_nonneg hω]

private theorem memLp_of_moment (hp : 0 < p) (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω)
    (ia : Integrable (fun ω => a ω ^ p) μ) : MemLp a (ENNReal.ofReal p) μ := by
  have ma : AEStronglyMeasurable a μ := by
    have hr : Continuous (fun x : ℝ => x ^ (1 / p)) :=
      continuous_id.rpow_const (fun _ => Or.inr (one_div_pos.mpr hp).le)
    refine (hr.comp_aestronglyMeasurable ia.aestronglyMeasurable).congr ?_
    filter_upwards [ha] with ω hω
    rw [one_div, Real.rpow_rpow_inv hω hp.ne']
  rw [← integrable_norm_rpow_iff ma (by simp [hp]) (by simp), ENNReal.toReal_ofReal hp.le]
  exact ia.congr (abs_rpow_ae ha p).symm

private theorem integrable_of_memLp (hp : 0 < p) (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω)
    (h : MemLp a (ENNReal.ofReal p) μ) : Integrable (fun ω => a ω ^ p) μ := by
  have hi := h.integrable_norm_rpow (by simp [hp]) (by simp)
  rw [ENNReal.toReal_ofReal hp.le] at hi
  exact hi.congr (abs_rpow_ae ha p)

private theorem moment_eq_lpNorm (hp : 0 < p) (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω)
    (h : MemLp a (ENNReal.ofReal p) μ) : moment μ p a = lpNorm a (ENNReal.ofReal p) μ := by
  rw [moment, lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) h.1,
    ENNReal.toReal_ofReal hp.le, integral_congr_ae (abs_rpow_ae ha p), one_div]

/-- Minkowski on the same nonnegative real magnitudes as the block integral estimate. -/
theorem moment_add_le (hp : 1 ≤ p) (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω) (hb : ∀ᵐ ω ∂μ, 0 ≤ b ω)
    (ia : Integrable (fun ω => a ω ^ p) μ) (ib : Integrable (fun ω => b ω ^ p) μ) :
    Integrable (fun ω => (a ω + b ω) ^ p) μ ∧
      moment μ p (fun ω => a ω + b ω) ≤ moment μ p a + moment μ p b := by
  have hp0 := zero_lt_one.trans_le hp
  have hab : ∀ᵐ ω ∂μ, 0 ≤ (a + b) ω := by
    filter_upwards [ha, hb] with ω h₁ h₂
    exact add_nonneg h₁ h₂
  have ma := memLp_of_moment hp0 ha ia
  have mb := memLp_of_moment hp0 hb ib
  refine ⟨integrable_of_memLp hp0 hab (ma.add mb), ?_⟩
  change moment μ p (a + b) ≤ _
  rw [moment_eq_lpNorm hp0 hab (ma.add mb), moment_eq_lpNorm hp0 ha ma, moment_eq_lpNorm hp0 hb mb]
  exact lpNorm_add_le ma (by simpa using ENNReal.ofReal_le_ofReal hp)

/-- The two raw even moment bounds used independently for the low and spin-one pieces. -/
structure EvenMoments (μ : Measure Ω) (a : Ω → ℝ) (u v : ℝ) : Prop where
  nonneg : ∀ᵐ ω ∂μ, 0 ≤ a ω
  inFour : MemLp a 4 μ
  second : (∫ ω, a ω ^ 2 ∂μ) ≤ u
  fourth : (∫ ω, a ω ^ 4 ∂μ) ≤ v

private theorem root_product (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ ((1 : ℝ) / 2) * v ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) =
      (Real.sqrt u) ^ ((1 : ℝ) / 3) * (v ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hv, ← Real.rpow_mul hv]
  norm_num

variable [IsFiniteMeasure μ] {u v : ℝ}

/-- Cauchy–Schwarz for a and its square. This supplies the cubic moment before
the cube root is taken, including the cases of zero second or fourth moment. -/
theorem EvenMoments.cubic (h : EvenMoments μ a u v) :
    (∫ ω, a ω ^ 3 ∂μ) ≤ u ^ ((1 : ℝ) / 2) * v ^ ((1 : ℝ) / 2) := by
  have ma : MemLp a 2 μ := h.inFour.mono_exponent (by norm_num)
  have mb : MemLp (fun ω => a ω ^ 2) 2 μ := by
    rw [memLp_two_iff_integrable_sq ma.integrable_sq.aestronglyMeasurable]
    have hi : Integrable (fun ω => ‖a ω‖ ^ 4) μ := by
      simpa only [Nat.cast_ofNat] using h.inFour.integrable_norm_pow' (p := 4)
    refine hi.congr ?_
    filter_upwards [h.nonneg] with ω hω
    rw [Real.norm_of_nonneg hω, ← pow_mul]
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := a) (g := fun ω => a ω ^ 2)
    (show Real.HolderConjugate 2 2 by rw [Real.holderConjugate_iff]; norm_num)
    h.nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (by simpa using ma) (by simpa using mb)
  have hsq : ∀ x : ℝ, x * x ^ 2 = x ^ 3 := fun x => by ring
  have hfour : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  simp only [Real.rpow_ofNat, hsq, hfour] at hc
  have h₂ : 0 ≤ ∫ ω, a ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h₄ : 0 ≤ ∫ ω, a ω ^ 4 ∂μ := integral_nonneg fun _ => by positivity
  exact hc.trans (mul_le_mul (Real.rpow_le_rpow h₂ h.second (by norm_num))
    (Real.rpow_le_rpow h₄ h.fourth (by norm_num)) (Real.rpow_nonneg h₄ _)
    (Real.rpow_nonneg (h₂.trans h.second) _))

/-- The interpolation formula at the two exponents actually used by the one-cycle code. -/
theorem EvenMoments.bound (h : EvenMoments μ a u v) (hp : p = 3 ∨ p = 4) :
    Integrable (fun ω => a ω ^ p) μ ∧
      moment μ p a ≤ if p = 4 then v ^ ((1 : ℝ) / 4)
        else (Real.sqrt u) ^ ((1 : ℝ) / 3) * (v ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) := by
  have h₂ : 0 ≤ ∫ ω, a ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h₄ : 0 ≤ ∫ ω, a ω ^ 4 ∂μ := integral_nonneg fun _ => by positivity
  constructor
  · apply integrable_of_memLp (by rcases hp with rfl | rfl <;> norm_num) h.nonneg
    exact h.inFour.mono_exponent (by rcases hp with rfl | rfl <;> norm_num)
  rcases hp with rfl | rfl
  · have h₃ : 0 ≤ ∫ ω, a ω ^ 3 ∂μ :=
      integral_nonneg_of_ae (h.nonneg.mono fun _ hω => pow_nonneg hω _)
    simp only [moment, Real.rpow_ofNat, if_neg (show (3 : ℝ) ≠ 4 by norm_num)]
    rw [← root_product u v (h₂.trans h.second) (h₄.trans h.fourth)]
    exact Real.rpow_le_rpow h₃ h.cubic (by norm_num)
  · simp only [moment, Real.rpow_ofNat, if_true]
    exact Real.rpow_le_rpow h₄ h.fourth (by norm_num)

end

end R35
