import Mathlib

/-!
# The polynomials in `cos θ` see every integrable function between the poles

`zero_of_moments`: an integrable function on `(0, π)` whose integrals against all polynomials in `cos θ` are zero is zero almost everywhere. From Weierstrass's theorem in the variable `cos θ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Polynomial MeasureTheory Filter Topology

/-- An integrable function on `(0, π)` whose moments against all polynomials in `cos θ` vanish pairs to zero with every continuous function. -/
theorem zero_of_moments_cont {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 Real.pi)) (h : ∀ p : ℝ[X], ∫ θ in Ioo 0 Real.pi, (p.eval (Real.cos θ)) • f θ = 0)
    {g : ℝ → ℝ} (hg : Continuous g) : ∫ θ in Ioo 0 Real.pi, g θ • f θ = 0 := by
  have hcc : Continuous fun x => g (Real.arccos x) := hg.comp Real.continuous_arccos
  set N := ∫ θ in Ioo 0 Real.pi, ‖f θ‖ with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have key : ∀ ε > 0, ‖∫ θ in Ioo 0 Real.pi, g θ • f θ‖ ≤ ε * N := fun ε hε => by
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => g (Real.arccos x)) hcc.continuousOn ε hε
    have hb : ∀ θ ∈ Ioo 0 Real.pi, |p.eval (Real.cos θ) - g θ| ≤ ε := fun θ hθ => by
      have := hp (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      rw [Real.arccos_cos hθ.1.le hθ.2.le] at this
      exact this.le
    have i1 : IntegrableOn (fun θ => (p.eval (Real.cos θ)) • f θ) (Ioo 0 Real.pi) := by
      have hc : Continuous fun θ => p.eval (Real.cos θ) := p.continuous.comp Real.continuous_cos
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) hc.continuousOn
      exact hf.bdd_smul C hc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ => hC θ (Ioo_subset_Icc_self hθ)))
    have i2 : IntegrableOn (fun θ => g θ • f θ) (Ioo 0 Real.pi) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) hg.continuousOn
      exact hf.bdd_smul C hg.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ => hC θ (Ioo_subset_Icc_self hθ)))
    have e : ∫ θ in Ioo 0 Real.pi, g θ • f θ = -∫ θ in Ioo 0 Real.pi, ((p.eval (Real.cos θ)) • f θ - g θ • f θ) := by
      rw [integral_sub i1 i2, h p, zero_sub, neg_neg]
    rw [e, norm_neg, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul ε) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ => ?_))
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb θ hθ) (norm_nonneg _)
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  refine (key (ε / (N + 1)) (by positivity)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The polynomials in `cos θ` see everything**: an integrable function on `(0, π)` with all these moments zero is zero almost everywhere. -/
theorem zero_of_moments {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 Real.pi)) (h : ∀ p : ℝ[X], ∫ θ in Ioo 0 Real.pi, (p.eval (Real.cos θ)) • f θ = 0) :
    ∀ᵐ θ ∂(volume.restrict (Ioo 0 Real.pi)), f θ = 0 :=
  ae_eq_zero_of_integral_contDiff_smul_eq_zero (Integrable.locallyIntegrable hf) fun _ hg _ => zero_of_moments_cont hf h hg.continuous

end RH.DiracTwistor
