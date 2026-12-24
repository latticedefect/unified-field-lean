import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Moment

set_option autoImplicit false

open MeasureTheory

namespace R35

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fourth-order version of the parallelogram identity with the mixed term
bounded by Cauchy–Schwarz. Holds for vectors of unequal lengths, including zero. -/
theorem paired_fourth_le (x y : E) :
    ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 2 * (‖x‖ ^ 4 + 6 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4) := by
  have h := real_inner_mul_inner_self_le x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have hf (t : ℝ) : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [hf, hf ‖x - y‖, norm_add_sq_real, norm_sub_sq_real]
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b : Ω → E} {τ : Ω → Ω}

omit [InnerProductSpace ℝ E] in
private theorem paired_integral (z : E) (hτ : MeasurePreserving τ μ μ)
    (ho : ∀ᵐ ω ∂μ, b (τ ω) = -b ω) (n : ℕ)
    (hp : Integrable (fun ω => ‖z + b ω‖ ^ n) μ)
    (hm : Integrable (fun ω => ‖z - b ω‖ ^ n) μ) :
    (∫ ω, ‖z + b ω‖ ^ n + ‖z - b ω‖ ^ n ∂μ) = 2 * ∫ ω, ‖z + b ω‖ ^ n ∂μ := by
  have he := integral_map hτ.measurable.aemeasurable (f := fun ω => ‖z + b ω‖ ^ n)
    (by rw [hτ.map_eq]; exact hp.aestronglyMeasurable)
  rw [hτ.map_eq] at he
  rw [integral_add hp hm, two_mul, add_right_inj, he]
  refine integral_congr_ae ?_
  filter_upwards [ho] with ω hω
  rw [hω, sub_eq_add_neg]

omit [InnerProductSpace ℝ E] in
private theorem powers [IsFiniteMeasure μ] (h : MemLp b 4 μ) :
    Integrable (fun ω => ‖b ω‖ ^ 2) μ ∧ Integrable (fun ω => ‖b ω‖ ^ 4) μ := by
  exact ⟨(memLp_two_iff_integrable_sq_norm h.1).mp (h.mono_exponent (by norm_num)),
    by simpa only [Nat.cast_ofNat] using h.integrable_norm_pow' (p := 4)⟩

/-- Add a constant vector to an odd spin-half contribution. Measure preservation
and sign reversal are needed only for that contribution. The odd terms then cancel
and only the two pure even moments are required. -/
theorem EvenMoments.lowBand [IsProbabilityMeasure μ] {v0 v12 : ℝ}
    (h : EvenMoments μ (fun ω => ‖b ω‖) v12 (2 * v12 ^ 2))
    (hb : AEStronglyMeasurable b μ) (z : E) (hz : ‖z‖ ^ 2 ≤ v0)
    (hτ : MeasurePreserving τ μ μ) (ho : ∀ᵐ ω ∂μ, b (τ ω) = -b ω) :
    EvenMoments μ (fun ω => ‖z + b ω‖) (v0 + v12)
      (v0 ^ 2 + 6 * v0 * v12 + 2 * v12 ^ 2) := by
  have mb := (memLp_norm_iff hb).mp h.inFour
  have mp : MemLp (fun ω => z + b ω) 4 μ := (memLp_const z).add mb
  have mm : MemLp (fun ω => z - b ω) 4 μ := (memLp_const z).sub mb
  obtain ⟨ip₂, ip₄⟩ := powers mp
  obtain ⟨im₂, im₄⟩ := powers mm
  obtain ⟨ib₂, ib₄⟩ := powers mb
  refine ⟨Filter.Eventually.of_forall fun ω => norm_nonneg _, mp.norm, ?_, ?_⟩
  · have he := paired_integral z hτ ho 2 ip₂ im₂
    have heq (ω : Ω) :
        ‖z + b ω‖ ^ 2 + ‖z - b ω‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖b ω‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    simp_rw [heq] at he
    rw [integral_const_mul, integral_add (integrable_const _) ib₂, integral_const] at he
    simp only [probReal_univ, one_smul] at he
    linarith only [he, hz, h.second]
  · have he := paired_integral z hτ ho 4 ip₄ im₄
    have hi : Integrable (fun ω => ‖z‖ ^ 4 + 6 * ‖z‖ ^ 2 * ‖b ω‖ ^ 2) μ :=
      (integrable_const _).add (ib₂.const_mul _)
    have hle := integral_mono (ip₄.add im₄) ((hi.add ib₄).const_mul 2)
      (fun ω => paired_fourth_le z (b ω))
    simp only [Pi.add_apply] at hle
    rw [he, integral_const_mul, integral_add hi ib₄,
      integral_add (integrable_const _) (ib₂.const_mul _), integral_const_mul, integral_const] at hle
    simp only [probReal_univ, one_smul] at hle
    have hmul := mul_le_mul hz h.second
      (integral_nonneg (fun _ => sq_nonneg _)) ((sq_nonneg _).trans hz)
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hz 2
    linarith only [hle, hmul, hsq, h.fourth]

end R35
