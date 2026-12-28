import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A motion that costs little to second order has a current with Gaussian tails

`μ` a finite measure, `S` an energy, `T t` maps that keep `μ`, and `S (T t ω) = S ω + t J ω` up to `B t²/2`. In the state with the weight `e^{−βS}`:

* **`subgaussian_of_motion`**: the current `J` has `E e^{sJ} ≤ e^{(B/β) s²/2}` for every `s`, so Gaussian tails of width `√(B/β)`.
* **`second_moment_le`**: so `E J² ≤ B/β`. This is the bound of the Ward identity (ym_gap's `current_moment`, `β E J² ≤ B`) with no derivative taken under the integral.

The proof: the partition function does not change under `T t`, so `1 = E e^{−β(S∘T_t − S)} ≥ e^{−βBt²/2} E e^{−βtJ}`; put `t = −s/β`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CarriedColour

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The current is a limit of difference quotients, so it is measurable. -/
theorem measurable_current {S J : Ω → ℝ} (hS : Measurable S) {T : ℝ → Ω → Ω} (hT : ∀ t, Measurable (T t)) {b : ℝ}
    (h : ∀ t ω, |S (T t ω) - S ω - t * J ω| ≤ b * t ^ 2 / 2) : Measurable J := by
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ω => ((n : ℝ) + 1) * (S (T (1 / ((n : ℝ) + 1)) ω) - S ω))
    (fun n => ((hS.comp (hT _)).sub hS).const_mul _) (tendsto_pi_nhds.2 fun ω => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => b / 2 * (1 / ((n : ℝ) + 1))) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · have p : 0 < (n : ℝ) + 1 := by positivity
    have e : ((n : ℝ) + 1) * (S (T (1 / ((n : ℝ) + 1)) ω) - S ω) - J ω = ((n : ℝ) + 1) * (S (T (1 / ((n : ℝ) + 1)) ω) - S ω - 1 / ((n : ℝ) + 1) * J ω) := by field_simp
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos p]
    calc _ ≤ ((n : ℝ) + 1) * (b * (1 / ((n : ℝ) + 1)) ^ 2 / 2) := mul_le_mul_of_nonneg_left (h _ ω) p.le
      _ = _ := by field_simp
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b / 2)

/-- **The current of a motion has Gaussian tails.** -/
theorem subgaussian_of_motion {μ : Measure Ω} [IsFiniteMeasure μ] {S J : Ω → ℝ} (hS : Measurable S) {T : ℝ → Ω → Ω}
    (hT : ∀ t, MeasurePreserving (T t) μ μ) {b β : ℝ≥0} (hβ : 0 < β) (hi : Integrable (fun ω => exp (-(β * S ω))) μ)
    (h : ∀ t ω, |S (T t ω) - S ω - t * J ω| ≤ b * t ^ 2 / 2) : HasSubgaussianMGF J (b / β) (μ.tilted fun ω => -(β * S ω)) := by
  have hβ' : (0 : ℝ) < β := hβ
  have hJ : Measurable J := measurable_current hS (fun t => (hT t).measurable) h
  have key : ∀ s : ℝ, ∀ ω, exp (s * J ω) * exp (-(β * S ω)) ≤ exp (b / β * s ^ 2 / 2) * exp (-(β * S (T (-(s / β)) ω))) := fun s ω => by
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have h1 := (abs_le.1 (h (-(s / β)) ω)).2
    have h2 := mul_le_mul_of_nonneg_left h1 hβ'.le
    have e1 : (β : ℝ) * (S (T (-(s / β)) ω) - S ω - -(s / β) * J ω) = β * S (T (-(s / β)) ω) - β * S ω + s * J ω := by field_simp; ring
    have e2 : (β : ℝ) * (b * (-(s / β)) ^ 2 / 2) = b / β * s ^ 2 / 2 := by field_simp
    rw [e1, e2] at h2
    linarith
  have hiT : ∀ t, Integrable (fun ω => exp (-(β * S (T t ω)))) μ := fun t => (hT t).integrable_comp_of_integrable hi
  have hiJ : ∀ s : ℝ, Integrable (fun ω => exp (s * J ω) * exp (-(β * S ω))) μ := fun s =>
    ((hiT (-(s / β))).const_mul _).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact key s ω)
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [integrable_tilted_iff hi]
    refine (hiJ s).congr (Filter.Eventually.of_forall fun ω => ?_)
    show _ = exp (-(β * S ω)) • exp (s * J ω)
    rw [smul_eq_mul, mul_comm]
  · show ∫ ω, exp (s * J ω) ∂(μ.tilted fun ω => -(β * S ω)) ≤ _
    rw [integral_tilted]
    rcases eq_zero_or_neZero μ with h0 | h0
    · subst h0; simp; positivity
    have hZ : 0 < ∫ ω, exp (-(β * S ω)) ∂μ := integral_exp_pos hi
    have e : ∫ ω, (exp (-(β * S ω)) / ∫ x, exp (-(β * S x)) ∂μ) • exp (s * J ω) ∂μ = (∫ ω, exp (s * J ω) * exp (-(β * S ω)) ∂μ) / ∫ x, exp (-(β * S x)) ∂μ := by
      rw [← integral_div]; congr 1; funext ω; rw [smul_eq_mul]; ring
    rw [e, div_le_iff₀ hZ]
    calc ∫ ω, exp (s * J ω) * exp (-(β * S ω)) ∂μ ≤ ∫ ω, exp (b / β * s ^ 2 / 2) * exp (-(β * S (T (-(s / β)) ω))) ∂μ :=
          integral_mono (hiJ s) ((hiT _).const_mul _) (key s)
      _ = exp (b / β * s ^ 2 / 2) * ∫ ω, exp (-(β * S ω)) ∂μ := by
          rw [integral_const_mul]; congr 1
          have h2 := integral_map (hT (-(s / β))).measurable.aemeasurable (f := fun ω => exp (-(β * S ω))) (μ := μ) (by fun_prop)
          rw [(hT (-(s / β))).map_eq] at h2
          exact h2.symm
      _ = _ := by push_cast; ring_nf

/-- **The second moment of a variable with Gaussian tails.** -/
theorem second_moment_le {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) : ∫ ω, X ω ^ 2 ∂μ ≤ c := by
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := (h.memLp 2).integrable_sq
  have hcosh : ∀ x : ℝ, 1 + x ^ 2 / 2 ≤ (exp x + exp (-x)) / 2 := fun x => by
    have e : (exp x + exp (-x)) / 2 = 1 + 2 * sinh (x / 2) ^ 2 := by
      rw [← cosh_eq, show x = 2 * (x / 2) by ring, cosh_two_mul, cosh_sq]; ring_nf
    have h1 : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
      rcases le_total 0 (x / 2) with h0 | h0
      · exact pow_le_pow_left₀ h0 (self_le_sinh_iff.2 h0) 2
      · have := sinh_le_self_iff.2 h0
        nlinarith
    rw [e]; nlinarith
  -- for every small `s`
  have key : ∀ s : ℝ, 0 < s → (c : ℝ) * s ^ 2 / 2 ≤ 1 → ∫ ω, X ω ^ 2 ∂μ ≤ c + (c : ℝ) ^ 2 * s ^ 2 / 2 := fun s hs hc => by
    have i1 := h.integrable_exp_mul s
    have i2 := h.integrable_exp_mul (-s)
    have m1 := h.mgf_le s
    have m2 := h.mgf_le (-s)
    have e1 : ∫ ω, (1 + s ^ 2 / 2 * X ω ^ 2) ∂μ = 1 + s ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
      rw [integral_add (integrable_const _) (hX2.const_mul _), integral_const_mul]; simp
    have e2 : ∫ ω, (exp (s * X ω) + exp (-s * X ω)) / 2 ∂μ = (mgf X μ s + mgf X μ (-s)) / 2 := by
      rw [integral_div, integral_add i1 i2]; rfl
    have h1 : ∫ ω, (1 + s ^ 2 / 2 * X ω ^ 2) ∂μ ≤ ∫ ω, (exp (s * X ω) + exp (-s * X ω)) / 2 ∂μ :=
      integral_mono ((integrable_const _).add (hX2.const_mul _)) ((i1.add i2).div_const _) fun ω => by
        have := hcosh (s * X ω)
        rw [← neg_mul] at this
        show 1 + s ^ 2 / 2 * X ω ^ 2 ≤ _
        calc _ = 1 + (s * X ω) ^ 2 / 2 := by ring
          _ ≤ _ := this
    rw [e1, e2] at h1
    rw [neg_sq] at m2
    have h2 := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (c : ℝ) * s ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; exact hc))).2
    have h3 : s ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ ≤ s ^ 2 / 2 * (c + (c : ℝ) ^ 2 * s ^ 2 / 2) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set s := min 1 (min (ε / ((c : ℝ) ^ 2 + 1)) (1 / ((c : ℝ) + 1))) with hs
  have s0 : 0 < s := by have := c.2; positivity
  have s1 : s ≤ 1 := min_le_left _ _
  have s2 : s ≤ ε / ((c : ℝ) ^ 2 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have s3 : s ≤ 1 / ((c : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hsq : s ^ 2 ≤ s := by nlinarith
  rw [le_div_iff₀ (by positivity)] at s2 s3
  have := key s s0 (by nlinarith)
  nlinarith [mul_nonneg (sq_nonneg (c : ℝ)) s0.le]

end RH.CarriedColour

end

#print axioms RH.CarriedColour.subgaussian_of_motion
#print axioms RH.CarriedColour.second_moment_le
