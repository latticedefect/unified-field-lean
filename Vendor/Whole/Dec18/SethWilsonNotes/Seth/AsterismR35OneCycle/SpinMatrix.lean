import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinExpansion

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace R35

noncomputable section

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]

/-- Group-wide data, independent of the Hilbert coefficients C. For a matrix
of size d, ι indexes its d² entries. In the product with its complex conjugate
the constant vector has diagonal entries 1/d. All other modes are real and
orthogonal with squared integral at most 1/3. Completeness is unnecessary. -/
structure SpinProducts (μ : Measure Ω) (d : ℝ) (M : Ω → ι → ℂ) (φ : κ → Ω → ℝ) where
  basis : Option κ → EuclideanSpace ℂ (ι × ι)
  orthonormal : Orthonormal ℂ basis
  diag : ∀ i, basis none (i, i) = 1 / (d : ℂ)
  off : ∀ i j, i ≠ j → basis none (i, j) = 0
  products : ∀ᵐ ω ∂μ,
    WithLp.toLp 2 (fun ij : ι × ι => M ω ij.1 * conj (M ω ij.2)) =
      basis none + ∑ i, (φ i ω : ℂ) • basis (some i)
  modes : OrthogonalModes μ φ

namespace SpinProducts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure Ω} {d v : ℝ} {M : Ω → ι → ℂ} {φ : κ → Ω → ℝ}

private def gram (C : ι → E) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun ij => ⟪C ij.1, C ij.2⟫_ℂ)

private theorem gram_bound (C : ι → E) :
    ‖gram C‖ ^ 2 ≤ (∑ i, ‖C i‖ ^ 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq (∑ i, ‖C i‖ ^ 2), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (C i) (C j)) _

private theorem gram_eval (C : ι → E) (m : ι → ℂ) :
    ‖∑ i, m i • C i‖ ^ 2 =
      (⟪WithLp.toLp 2 (fun ij : ι × ι => m ij.1 * conj (m ij.2)), gram C⟫_ℂ).re := by
  rw [@norm_sq_eq_re_inner ℂ]
  change (⟪∑ i, m i • C i, ∑ i, m i • C i⟫_ℂ).re = _
  apply congrArg Complex.re
  rw [sum_inner, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪m i • C i, m j • C j⟫_ℂ = ⟪m i * conj (m j), ⟪C i, C j⟫_ℂ⟫_ℂ
  rw [inner_smul_left, inner_smul_right, RCLike.inner_apply', map_mul, starRingEnd_self_apply]
  ring

private theorem coeff_zero (h : SpinProducts μ d M φ) (C : ι → E)
    (hd : 0 < d) (hv : (∑ i, ‖C i‖ ^ 2) = d * v) :
    ⟪h.basis none, gram C⟫_ℂ = (v : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have he (i : ι) : (∑ j, ⟪h.basis none (i, j), gram C (i, j)⟫_ℂ) =
      (‖C i‖ : ℂ) ^ 2 * (1 / (d : ℂ)) := by
    rw [Finset.sum_eq_single i]
    · change ⟪h.basis none (i, i), ⟪C i, C i⟫_ℂ⟫_ℂ = _
      rw [h.diag, RCLike.inner_apply, inner_self_eq_norm_sq_to_K]
      simp
    · intro j _ hji
      rw [h.off _ _ hji.symm, inner_zero_left]
    · simp
  simp_rw [he, ← Complex.ofReal_pow]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hv, Complex.ofReal_mul]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- Uniform over every finite Hilbert-valued coefficient array. Bessel's inequality
on the Gram matrix charges the constant term first, leaving (d² − 1) v² for the
other terms. No fourth moment estimate on the tested array is an input. -/
theorem evenMoments [IsProbabilityMeasure μ] (h : SpinProducts μ d M φ) (C : ι → E)
    (hd : 0 < d) (hv : (∑ i, ‖C i‖ ^ 2) = d * v) :
    EvenMoments μ (fun ω => ‖∑ i, M ω i • C i‖) v ((1 + (d ^ 2 - 1) / 3) * v ^ 2) := by
  let c := fun k => (⟪h.basis (some k), gram C⟫_ℂ).re
  have hz := h.coeff_zero C hd hv
  apply h.modes.evenMoments (Filter.Eventually.of_forall fun _ => norm_nonneg _) c
  · filter_upwards [h.products] with ω hω
    rw [gram_eval, hω, inner_add_left, hz, sum_inner, Complex.add_re,
      Complex.ofReal_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left]
    simp [c, mul_comm]
  · have hb := (h.orthonormal.sum_inner_products_le (s := Finset.univ) (gram C)).trans
      (gram_bound C)
    rw [Fintype.sum_option, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs, hv] at hb
    have hle : ∑ k, c k ^ 2 ≤ ∑ k, ‖⟪h.basis (some k), gram C⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    linarith only [hb, hle]

theorem half [IsProbabilityMeasure μ] (h : SpinProducts μ 2 M φ) (C : ι → E)
    {v : ℝ} (hv : (∑ i, ‖C i‖ ^ 2) = 2 * v) :
    EvenMoments μ (fun ω => ‖∑ i, M ω i • C i‖) v (2 * v ^ 2) := by
  convert h.evenMoments C (by norm_num) hv using 1
  ring

theorem one [IsProbabilityMeasure μ] (h : SpinProducts μ 3 M φ) (C : ι → E)
    {v : ℝ} (hv : (∑ i, ‖C i‖ ^ 2) = 3 * v) :
    EvenMoments μ (fun ω => ‖∑ i, M ω i • C i‖) v (11 / 3 * v ^ 2) := by
  convert h.evenMoments C (by norm_num) hv using 1
  ring

end SpinProducts

end

end R35
