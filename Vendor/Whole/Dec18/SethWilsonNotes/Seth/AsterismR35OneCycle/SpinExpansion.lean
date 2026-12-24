import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Moment

set_option autoImplicit false

open MeasureTheory

namespace R35

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : κ → Ω → ℝ}

/-- Orthogonality data for nonconstant real matrix coefficients. The norm
bound includes all dimensions ≥ 3 with Schur normalization 1 / dimension. -/
structure OrthogonalModes (μ : Measure Ω) (φ : κ → Ω → ℝ) : Prop where
  inTwo : ∀ i, MemLp (φ i) 2 μ
  mean : ∀ i, (∫ ω, φ i ω ∂μ) = 0
  cross : ∀ i j, i ≠ j → (∫ ω, φ i ω * φ j ω ∂μ) = 0
  size : ∀ i, (∫ ω, φ i ω ^ 2 ∂μ) ≤ 1 / 3

variable [Fintype κ]

private theorem OrthogonalModes.correlation (h : OrthogonalModes μ φ) (c : κ → ℝ) (i : κ) :
    (∫ ω, (∑ j, c j * φ j ω) * φ i ω ∂μ) = c i * (∫ ω, φ i ω ^ 2 ∂μ) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single i]
    · simp only [sq]
    · intro j _ hji
      rw [h.cross j i hji, mul_zero]
    · simp
  · intro j _
    exact ((h.inTwo j).integrable_mul (h.inTwo i)).const_mul _

private theorem OrthogonalModes.square (h : OrthogonalModes μ φ) (c : κ → ℝ) :
    (∫ ω, (∑ j, c j * φ j ω) ^ 2 ∂μ) ≤ (∑ j, c j ^ 2) / 3 := by
  have hm : MemLp (fun ω => ∑ j, c j * φ j ω) 2 μ :=
    memLp_finsetSum _ fun j _ => (h.inTwo j).const_mul _
  have he (ω : Ω) : (∑ j, c j * φ j ω) ^ 2 =
      ∑ i, c i * ((∑ j, c j * φ j ω) * φ i ω) := by
    rw [sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, h.correlation c]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc, ← sq, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (h.size i) (sq_nonneg _)
  · intro i _
    exact (hm.integrable_mul (h.inTwo i)).const_mul _

private theorem fourth_memLp {a : Ω → ℝ} (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω)
    (hm : MemLp (fun ω => a ω ^ 2) 2 μ) : MemLp a 4 μ := by
  have ma : AEStronglyMeasurable a μ := by
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hm.1).congr ?_
    filter_upwards [ha] with ω hω
    exact Real.sqrt_sq hω
  rw [← integrable_norm_rpow_iff ma (by norm_num) (by simp)]
  norm_num
  refine hm.integrable_sq.congr ?_
  filter_upwards [ha] with ω hω
  rw [abs_of_nonneg hω]
  ring

/-- The second and fourth moments follow from a product expansion of the squared
magnitude and an independent finite-dimensional coefficient bound. -/
theorem OrthogonalModes.evenMoments [IsProbabilityMeasure μ] (h : OrthogonalModes μ φ)
    {a : Ω → ℝ} (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω) {d v : ℝ} (c : κ → ℝ)
    (hex : ∀ᵐ ω ∂μ, a ω ^ 2 = v + ∑ i, c i * φ i ω)
    (hc : (∑ i, c i ^ 2) ≤ (d ^ 2 - 1) * v ^ 2) :
    EvenMoments μ a v ((1 + (d ^ 2 - 1) / 3) * v ^ 2) := by
  let g := fun ω => ∑ i, c i * φ i ω
  have mg : MemLp g 2 μ := memLp_finsetSum _ fun i _ => (h.inTwo i).const_mul _
  have ig := mg.integrable (by norm_num)
  have zg : (∫ ω, g ω ∂μ) = 0 := by
    unfold g
    rw [integral_finsetSum]
    · simp [integral_const_mul, h.mean]
    · exact fun i _ => ((h.inTwo i).integrable (by norm_num)).const_mul _
  have ma : MemLp (fun ω => a ω ^ 2) 2 μ := ((memLp_const v).add mg).ae_eq (Filter.EventuallyEq.symm hex)
  refine ⟨ha, fourth_memLp ha ma, ?_, ?_⟩
  · rw [integral_congr_ae hex, integral_add (integrable_const _) ig, integral_const, zg]
    simp
  · have he : (fun ω => a ω ^ 4) =ᵐ[μ] fun ω => v ^ 2 + 2 * v * g ω + g ω ^ 2 := by
      filter_upwards [hex] with ω hω
      change a ω ^ 2 = v + g ω at hω
      rw [show a ω ^ 4 = (a ω ^ 2) ^ 2 by ring, hω]
      ring
    have hi : Integrable (fun ω => v ^ 2 + 2 * v * g ω) μ :=
      (integrable_const _).add (ig.const_mul _)
    rw [integral_congr_ae he, integral_add hi mg.integrable_sq,
      integral_add (integrable_const _) (ig.const_mul _), integral_const_mul, integral_const, zg]
    simp only [probReal_univ, one_smul, mul_zero, add_zero]
    have hsq : (∫ ω, g ω ^ 2 ∂μ) ≤ (∑ i, c i ^ 2) / 3 := h.square c
    linarith only [hsq, hc]

end R35
