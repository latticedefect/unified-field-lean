import Vendor.Whole.Dec25.SymSqEntire.Shimura.UnfoldBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral

/-!
# The folded integral is holomorphic in the parameter

`foldedHolomorphy : FoldedHolomorphy` (piece 2b of `Vendor/Whole/Dec25/SymSqEntire/Shimura/Interface.lean`): on `F4`,
`|ψ(4z)| ≤ D e^{−(y + 1/y)/8}`, so against `θ̄(z)`, `y^{1/2}/y²` and any family bounded by `C(y^A + y^{−A})` the integrand is
at most `K e^{−y/32}` (`norm_integrand_le`), integrable on `|x| ≤ ½`, uniformly for the parameter in a compact set.

**Used by name.** `OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral`
(`Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/HolomorphicIntegral.lean`), `norm_psi_four_le`,
`norm_theta_le`, `rpow_le_exp` (`UnfoldBounds.lean`). **New**: the domination and the join.

The only property of the wave used is its decay at the cusps (`HeckeWave.cusp_decay`), its invariance and its continuity:
the Hecke relations and the arithmetic play no part.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

open MeasureTheory Set RH.BilliardBound

theorem measurableSet_F4 : MeasurableSet F4 := by
  have e : F4 = {z : ℂ | 0 < z.im} ∩ ({z : ℂ | |z.re| ≤ 1 / 2} ∩ ({z : ℂ | 1 ≤ Complex.normSq (4 * z - 1)} ∩
      {z : ℂ | 1 ≤ Complex.normSq (4 * z + 1)})) := rfl
  rw [e]
  refine (isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_))).measurableSet
  · exact Complex.continuous_normSq.comp (by fun_prop)
  · exact Complex.continuous_normSq.comp (by fun_prop)

theorem measurableSet_toC_F4 : MeasurableSet (toC ⁻¹' F4) := continuous_toC.measurable measurableSet_F4

theorem toC_F4_subset : toC ⁻¹' F4 ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioi 0 := by
  rintro p ⟨h1, h2, -⟩
  rw [toC_im] at h1
  rw [toC_re] at h2
  exact ⟨abs_le.1 h2, h1⟩

/-- The domination on `F4`. -/
theorem norm_integrand_le {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (C A : ℝ) :
    ∃ K : ℝ, ∀ G : ℂ → ℂ, ∀ p ∈ toC ⁻¹' F4, ‖G (toC p)‖ ≤ C * ((toC p).im ^ A + (toC p).im ^ (-A)) →
      ‖shimuraIntegrand ψ G p‖ ≤ K * Real.exp (-(1 / 32) * p.2) := by
  obtain ⟨D, hD0, hD⟩ := norm_psi_four_le h
  obtain ⟨T, hT0, hT⟩ := norm_theta_le
  obtain ⟨K₀, hK₀, h₀⟩ := rpow_le_exp 0
  obtain ⟨K₁, hK₁, h₁⟩ := rpow_le_exp (-(1 / 2))
  obtain ⟨K₂, hK₂, h₂⟩ := rpow_le_exp A
  obtain ⟨K₃, hK₃, h₃⟩ := rpow_le_exp (-A)
  obtain ⟨K₄, hK₄, h₄⟩ := rpow_le_exp (-(3 / 2))
  refine ⟨D * (T * (K₀ + K₁)) * (|C| * (K₂ + K₃)) * K₄, fun G p hp hG => ?_⟩
  have hy : 0 < p.2 := by have := hp.1; rwa [toC_im] at this
  have a := hD _ hp
  have b := hT (toC p) (by rwa [toC_im])
  rw [toC_im] at a b hG
  set E := Real.exp (1 / 32 * (p.2 + 1 / p.2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have b' : ‖theta (toC p)‖ ≤ T * (K₀ + K₁) * E := by
    have e0 := h₀ p.2 hy
    rw [Real.rpow_zero] at e0
    calc _ ≤ T * (1 + p.2 ^ (-(1 / 2) : ℝ)) := b
      _ ≤ T * (K₀ * E + K₁ * E) := by gcongr; exact h₁ p.2 hy
      _ = _ := by ring
  have c' : ‖G (toC p)‖ ≤ |C| * (K₂ + K₃) * E := by
    have p1 : 0 ≤ p.2 ^ A + p.2 ^ (-A) := by positivity
    calc _ ≤ C * (p.2 ^ A + p.2 ^ (-A)) := hG
      _ ≤ |C| * (p.2 ^ A + p.2 ^ (-A)) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (K₂ * E + K₃ * E) := by gcongr <;> [exact h₂ p.2 hy; exact h₃ p.2 hy]
      _ = _ := by ring
  have d : √p.2 / p.2 ^ 2 = p.2 ^ (-(3 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p.2 2, ← Real.rpow_sub hy]; congr 1; norm_num
  have d' : ‖((√p.2 / p.2 ^ 2 : ℝ) : ℂ)‖ ≤ K₄ * E := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), d]; exact h₄ p.2 hy
  have hexp : Real.exp (-(1 / 8) * (p.2 + 1 / p.2)) * E * E * E ≤ Real.exp (-(1 / 32) * p.2) := by
    rw [hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 < 1 / p.2 := by positivity
    linarith
  rw [shimuraIntegrand, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
  calc ‖ψ (4 * toC p)‖ * ‖theta (toC p)‖ * ‖G (toC p)‖ * ‖((√p.2 / p.2 ^ 2 : ℝ) : ℂ)‖
      ≤ (D * Real.exp (-(1 / 8) * (p.2 + 1 / p.2))) * (T * (K₀ + K₁) * E) * (|C| * (K₂ + K₃) * E) * (K₄ * E) := by
        gcongr
    _ = D * (T * (K₀ + K₁)) * (|C| * (K₂ + K₃)) * K₄ * (Real.exp (-(1 / 8) * (p.2 + 1 / p.2)) * E * E * E) := by ring
    _ ≤ _ := by gcongr

theorem integrable_dom (K : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => K * Real.exp (-(1 / 32) * p.2)) (toC ⁻¹' F4) :=
  (integrableOn_snd (g := fun y => K * Real.exp (-(1 / 32) * y))
    ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul K) (by simp)).mono_set toC_F4_subset

theorem aesm_integrand {ψ G : ℂ → ℂ} (hψ : ContinuousOn ψ upper) (hG : ContinuousOn G upper) :
    AEStronglyMeasurable (shimuraIntegrand ψ G) (volume.restrict (toC ⁻¹' F4)) := by
  have hsub : toC ⁻¹' F4 ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => (toC_F4_subset hp).2
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_toC_F4
  have h2 : ContinuousOn (fun p : ℝ × ℝ => G (toC p)) (toC ⁻¹' F4) :=
    hG.comp continuous_toC.continuousOn fun p hp => hp.1
  have h3 : ContinuousOn (fun p : ℝ × ℝ => ((√p.2 / p.2 ^ 2 : ℝ) : ℂ)) (toC ⁻¹' F4) := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)
    · exact (Real.continuous_sqrt.comp continuous_snd).continuousOn
    · exact (continuous_snd.pow 2).continuousOn
    · exact fun p hp => pow_ne_zero 2 (ne_of_gt (hsub hp))
  exact (((continuousOn_psiTheta hψ).mono hsub).mul h2).mul h3

/-- **Piece 2b**: the folded integral of a family of moderate growth, holomorphic in the parameter, is holomorphic. -/
theorem _root_.RH.GravityLaw.SymSqEntireProof.Shimura.foldedHolomorphy : FoldedHolomorphy := by
  intro ψ s lam h U hU F hF1 hF2 hF3 u₀ hu₀
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hu₀)
  obtain ⟨C, A, hCA⟩ := hF3 _ hrU (isCompact_closedBall u₀ r)
  obtain ⟨K, hK⟩ := norm_integrand_le h C A
  have hψ : ContinuousOn ψ upper := (h.smooth 0).continuousOn
  refine (OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral
    (f := fun u p => shimuraIntegrand ψ (fun z => F z u) p) (s := Metric.ball u₀ r) (Metric.ball_mem_nhds u₀ hr)
    (fun u hu => aesm_integrand hψ (hF2 u (hrU (Metric.ball_subset_closedBall hu)))) (integrable_dom K)
    ?_).differentiableWithinAt
  refine (ae_restrict_iff' measurableSet_toC_F4).2 (ae_of_all _ fun p hp u hu => ⟨?_, ?_⟩)
  · have := (hF1 (toC p) hp.1).differentiableAt (hU.mem_nhds (hrU (Metric.ball_subset_closedBall hu)))
    exact (this.const_mul _).mul_const _
  · exact hK (fun z => F z u) p hp (hCA _ hp.1 u (Metric.ball_subset_closedBall hu))

end RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.foldedHolomorphy
