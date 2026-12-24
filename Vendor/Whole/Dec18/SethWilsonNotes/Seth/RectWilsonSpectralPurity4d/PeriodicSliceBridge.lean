import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.KernelMercer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.CyclicSliceIntegrals
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Periodic Two-Slice Covariance Bridge for Compact PSD Kernels and 4D `SU(2)` Wilson
Connects actual 4D rectangular `SU(2)` Wilson two-slice periodic correlations to
`PosSpectrum.periodic_cov_mixed_le` via the exact pointwise Mercer expansion (`KernelMercer`),
preserving the explicit separation between physical centered `L²(μ)` variance and the
finite-`N` `L∞` thermal remainder `(1 - P(N)) * ‖f_c‖ * ‖g_c‖` (shown unavoidable by
`periodic_l2_counterexample`). Scope: `clay_complete = false`; `0` Clay seams closed. -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace YMCentre.Spectral

section SpectralCov
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

omit [T2Space Ω] [Measure.IsOpenPosMeasure μ] in
private lemma cont_int' {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  (integrable_const ‖(⟨f, hf⟩ : C(Ω, ℝ))‖).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm ⟨f, hf⟩ z)

def matEntry (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (f : C(Ω, ℝ)) (i j : ℕ) : ℝ :=
  ∫ x, f x * eigFun μ r hpos i x * eigFun μ r hpos j x ∂μ

omit [Measure.IsOpenPosMeasure μ] in
private lemma eigFun_sq_int_le (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i : ℕ) :
    ∫ x, eigFun μ r hpos i x ^ 2 ∂μ ≤ 1 := by
  have h := eigFun_integral_mul μ r hpos i i; simp_rw [sq]; rw [h]; split_ifs <;> norm_num

omit [Measure.IsOpenPosMeasure μ] in
private lemma eigFun_abs_mul_int_le (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i j : ℕ) :
    ∫ x, |eigFun μ r hpos i x * eigFun μ r hpos j x| ∂μ ≤ 1 := by
  have hle : ∀ x, |eigFun μ r hpos i x * eigFun μ r hpos j x| ≤ (eigFun μ r hpos i x ^ 2 + eigFun μ r hpos j x ^ 2) / 2 := fun x => by
    rw [abs_mul]; nlinarith [sq_nonneg (|eigFun μ r hpos i x| - |eigFun μ r hpos j x|), sq_abs (eigFun μ r hpos i x), sq_abs (eigFun μ r hpos j x)]
  have hi := cont_int' μ ((eigFun μ r hpos i).continuous.pow 2); have hj := cont_int' μ ((eigFun μ r hpos j).continuous.pow 2)
  refine (integral_mono (cont_int' μ (((eigFun μ r hpos i).continuous.mul (eigFun μ r hpos j).continuous).abs)) ((hi.add hj).div_const 2) hle).trans ?_
  rw [integral_div]; simp only [Pi.add_apply]; rw [integral_add hi hj]; simp only [Pi.pow_apply]; linarith [eigFun_sq_int_le μ r hpos i, eigFun_sq_int_le μ r hpos j]

omit [Measure.IsOpenPosMeasure μ] in
private lemma eigFun_abs_int_le (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i : ℕ) :
    ∫ x, |eigFun μ r hpos i x| ∂μ ≤ 1 := by
  have hle : ∀ x, |eigFun μ r hpos i x| ≤ (eigFun μ r hpos i x ^ 2 + 1) / 2 := fun x => by
    nlinarith [sq_nonneg (|eigFun μ r hpos i x| - 1), sq_abs (eigFun μ r hpos i x)]
  have hi := cont_int' μ ((eigFun μ r hpos i).continuous.pow 2)
  refine (integral_mono (cont_int' μ (eigFun μ r hpos i).continuous.abs) ((hi.add (integrable_const 1)).div_const 2) hle).trans ?_
  rw [integral_div]; simp only [Pi.add_apply]; rw [integral_add hi (integrable_const 1), integral_const, probReal_univ, one_smul]; simp only [Pi.pow_apply]; linarith [eigFun_sq_int_le μ r hpos i]

private lemma integral_mul_kernelPow_diag (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ)
    (h : C(Ω, ℝ)) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, h x * kernelPow μ (kernelGram μ r) (N - 1) (x, x) ∂μ = ∑' i, (specOfKernel μ r hpos).lam i ^ N * matEntry μ r hpos h i i := by
  set s := specOfKernel μ r hpos
  have hF_int : ∀ i, Integrable (fun x => h x * (s.lam i ^ N * (eigFun μ r hpos i x * eigFun μ r hpos i x))) μ := fun i =>
    cont_int' μ (h.continuous.mul (continuous_const.mul ((eigFun μ r hpos i).continuous.mul (eigFun μ r hpos i).continuous)))
  have hnorm_le : ∀ i, ∫ x, ‖h x * (s.lam i ^ N * (eigFun μ r hpos i x * eigFun μ r hpos i x))‖ ∂μ ≤ ‖h‖ * s.lam i ^ N := fun i => by
    have hpt : ∀ x, ‖h x * (s.lam i ^ N * (eigFun μ r hpos i x * eigFun μ r hpos i x))‖ ≤ (‖h‖ * s.lam i ^ N) * eigFun μ r hpos i x ^ 2 := fun x => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg (s.lam_nonneg i) N), ← sq, Real.norm_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm h x) (mul_nonneg (pow_nonneg (s.lam_nonneg i) N) (sq_nonneg (eigFun μ r hpos i x)))).trans_eq (by ring)
    refine (integral_mono (hF_int i).norm ((cont_int' μ ((eigFun μ r hpos i).continuous.pow 2)).const_mul _) hpt).trans ?_
    have hli := s.lam_nonneg i; rw [integral_const_mul]; exact mul_le_of_le_one_right (by positivity) (eigFun_sq_int_le μ r hpos i)
  have hsum := integral_tsum_of_summable_integral_norm hF_int (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm_le ((s.summable_pow hN).mul_left ‖h‖))
  have hpt_eq : ∀ x, h x * kernelPow μ (kernelGram μ r) (N - 1) (x, x) = ∑' i, h x * (s.lam i ^ N * (eigFun μ r hpos i x * eigFun μ r hpos i x)) := fun x => by
    rw [kernelPow_eq_tsum μ r hpos (N - 1) x x, show N - 1 + 1 = N by omega, tsum_mul_left]
  simp_rw [hpt_eq]; rw [← hsum]; congr 1; ext i; unfold matEntry; rw [← integral_const_mul]; congr 1; ext x; ring

private lemma integral_twoSlice_spectral (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ)
    (f g : C(Ω, ℝ)) {N t : ℕ} (ht1 : 1 ≤ t) (htN : t < N) :
    ∫ x, ∫ y, f x * g y * kernelPow μ (kernelGram μ r) (t - 1) (x, y) * kernelPow μ (kernelGram μ r) (N - t - 1) (y, x) ∂μ ∂μ =
      ∑' i, ∑' j, (specOfKernel μ r hpos).lam i ^ t * (specOfKernel μ r hpos).lam j ^ (N - t) * (matEntry μ r hpos f i j * matEntry μ r hpos g j i) := by
  set K := kernelGram μ r; set s := specOfKernel μ r hpos; let Kn := kernelPow μ K (N - t - 1)
  have hKn_sm : StronglyMeasurable fun p : Ω × Ω => Kn (p.2, p.1) := (continuousMap_prod_sm Kn).comp_measurable (measurable_snd.prodMk measurable_fst)
  have hOuter_int : ∀ i, Integrable (fun p : Ω × Ω => s.lam i ^ t * (f p.1 * eigFun μ r hpos i p.1) * (g p.2 * eigFun μ r hpos i p.2) * Kn (p.2, p.1)) (μ.prod μ) := fun i =>
    (integrable_const (s.lam i ^ t * (‖f‖ * ‖eigFun μ r hpos i‖) * (‖g‖ * ‖eigFun μ r hpos i‖) * ‖Kn‖)).mono'
      ((((stronglyMeasurable_const.mul ((f.continuous.mul (eigFun μ r hpos i).continuous).measurable.comp measurable_fst).stronglyMeasurable).mul
        ((g.continuous.mul (eigFun μ r hpos i).continuous).measurable.comp measurable_snd).stronglyMeasurable).mul hKn_sm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        have hli := s.lam_nonneg i; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hli t)]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (norm_nonneg f)) (pow_nonneg hli t))
          (mul_le_mul (ContinuousMap.norm_coe_le_norm g _) (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (norm_nonneg g)) (by positivity) (by positivity))
          (ContinuousMap.norm_coe_le_norm Kn _) (norm_nonneg _) (by positivity))
  have hOuter_norm : ∀ i, ∫ p : Ω × Ω, ‖s.lam i ^ t * (f p.1 * eigFun μ r hpos i p.1) * (g p.2 * eigFun μ r hpos i p.2) * Kn (p.2, p.1)‖ ∂(μ.prod μ) ≤ (‖f‖ * ‖g‖ * ‖Kn‖) * s.lam i ^ t := fun i => by
    have hli := s.lam_nonneg i
    have hpt : ∀ p : Ω × Ω, ‖s.lam i ^ t * (f p.1 * eigFun μ r hpos i p.1) * (g p.2 * eigFun μ r hpos i p.2) * Kn (p.2, p.1)‖ ≤
        (‖f‖ * ‖g‖ * ‖Kn‖ * s.lam i ^ t) * (|eigFun μ r hpos i p.1| * |eigFun μ r hpos i p.2|) := fun p => by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hli t), Real.norm_eq_abs, Real.norm_eq_abs]
      have h123 : ‖f p.1‖ * ‖g p.2‖ * ‖Kn (p.2, p.1)‖ ≤ ‖f‖ * ‖g‖ * ‖Kn‖ :=
        mul_le_mul (mul_le_mul (ContinuousMap.norm_coe_le_norm f p.1) (ContinuousMap.norm_coe_le_norm g p.2) (norm_nonneg _) (norm_nonneg f)) (ContinuousMap.norm_coe_le_norm Kn (p.2, p.1)) (norm_nonneg _) (by positivity)
      calc s.lam i ^ t * (‖f p.1‖ * |eigFun μ r hpos i p.1|) * (‖g p.2‖ * |eigFun μ r hpos i p.2|) * ‖Kn (p.2, p.1)‖
          = (‖f p.1‖ * ‖g p.2‖ * ‖Kn (p.2, p.1)‖) * (s.lam i ^ t * (|eigFun μ r hpos i p.1| * |eigFun μ r hpos i p.2|)) := by ring
        _ ≤ (‖f‖ * ‖g‖ * ‖Kn‖) * (s.lam i ^ t * (|eigFun μ r hpos i p.1| * |eigFun μ r hpos i p.2|)) := mul_le_mul_of_nonneg_right h123 (by positivity)
        _ = (‖f‖ * ‖g‖ * ‖Kn‖ * s.lam i ^ t) * (|eigFun μ r hpos i p.1| * |eigFun μ r hpos i p.2|) := by ring
    have hprod_int : Integrable (fun p : Ω × Ω => |eigFun μ r hpos i p.1| * |eigFun μ r hpos i p.2|) (μ.prod μ) :=
      (cont_int' μ (eigFun μ r hpos i).continuous.abs).mul_prod (cont_int' μ (eigFun μ r hpos i).continuous.abs)
    refine (integral_mono (hOuter_int i).norm (hprod_int.const_mul _) hpt).trans ?_
    rw [integral_const_mul, integral_prod_mul (fun x => |eigFun μ r hpos i x|) (fun y => |eigFun μ r hpos i y|)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (eigFun_abs_int_le μ r hpos i) (eigFun_abs_int_le μ r hpos i) (integral_nonneg fun _ => abs_nonneg _) zero_le_one) (by positivity)).trans_eq (by ring)
  have hTot_int : Integrable (fun p : Ω × Ω => f p.1 * g p.2 * kernelPow μ K (t - 1) (p.1, p.2) * Kn (p.2, p.1)) (μ.prod μ) :=
    (integrable_const (‖f‖ * ‖g‖ * ‖kernelPow μ K (t - 1)‖ * ‖Kn‖)).mono'
      ((((f.continuous.measurable.comp measurable_fst).stronglyMeasurable.mul (g.continuous.measurable.comp measurable_snd).stronglyMeasurable).mul
        (continuousMap_prod_sm (kernelPow μ K (t - 1)))).mul hKn_sm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _) (norm_nonneg f)) (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (by positivity)) (ContinuousMap.norm_coe_le_norm Kn _) (norm_nonneg _) (by positivity))
  rw [← integral_prod _ hTot_int]
  have hrew1 : ∀ p : Ω × Ω, f p.1 * g p.2 * kernelPow μ K (t - 1) (p.1, p.2) * Kn (p.2, p.1) =
      ∑' i, s.lam i ^ t * (f p.1 * eigFun μ r hpos i p.1) * (g p.2 * eigFun μ r hpos i p.2) * Kn (p.2, p.1) := fun p => by
    rw [kernelPow_eq_tsum μ r hpos (t - 1) p.1 p.2, show t - 1 + 1 = t by omega, ← tsum_mul_left, ← tsum_mul_right]; congr 1; ext i; ring
  simp_rw [hrew1]
  rw [← integral_tsum_of_summable_integral_norm hOuter_int (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hOuter_norm ((s.summable_pow ht1).mul_left _))]
  congr 1; ext i
  have hInner_int : ∀ j, Integrable (fun p : Ω × Ω => (s.lam i ^ t * s.lam j ^ (N - t)) * ((f p.1 * eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1) * (g p.2 * eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2))) (μ.prod μ) := fun j =>
    ((cont_int' μ ((f.continuous.mul (eigFun μ r hpos i).continuous).mul (eigFun μ r hpos j).continuous)).mul_prod
      (cont_int' μ ((g.continuous.mul (eigFun μ r hpos j).continuous).mul (eigFun μ r hpos i).continuous))).const_mul _
  have hInner_norm : ∀ j, ∫ p : Ω × Ω, ‖(s.lam i ^ t * s.lam j ^ (N - t)) * ((f p.1 * eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1) * (g p.2 * eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2))‖ ∂(μ.prod μ) ≤
      (‖f‖ * ‖g‖ * s.lam i ^ t) * s.lam j ^ (N - t) := fun j => by
    have hli := s.lam_nonneg i; have hlj := s.lam_nonneg j
    have hpt : ∀ p : Ω × Ω, ‖(s.lam i ^ t * s.lam j ^ (N - t)) * ((f p.1 * eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1) * (g p.2 * eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2))‖ ≤
        (‖f‖ * ‖g‖ * s.lam i ^ t * s.lam j ^ (N - t)) * (|eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1| * |eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2|) := fun p => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hli t), Real.norm_of_nonneg (pow_nonneg hlj (N - t)), norm_mul,
        mul_assoc (f p.1), norm_mul (f p.1), mul_assoc (g p.2), norm_mul (g p.2),
        Real.norm_eq_abs (eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1),
        Real.norm_eq_abs (eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2)]
      have h12 : ‖f p.1‖ * ‖g p.2‖ ≤ ‖f‖ * ‖g‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm f p.1) (ContinuousMap.norm_coe_le_norm g p.2) (norm_nonneg _) (norm_nonneg f)
      calc (s.lam i ^ t * s.lam j ^ (N - t)) * (‖f p.1‖ * |eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1| * (‖g p.2‖ * |eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2|))
          = (‖f p.1‖ * ‖g p.2‖) * ((s.lam i ^ t * s.lam j ^ (N - t)) * (|eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1| * |eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2|)) := by ring
        _ ≤ (‖f‖ * ‖g‖) * ((s.lam i ^ t * s.lam j ^ (N - t)) * (|eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1| * |eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2|)) := mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = (‖f‖ * ‖g‖ * s.lam i ^ t * s.lam j ^ (N - t)) * (|eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1| * |eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2|) := by ring
    have hprod_int : Integrable (fun p : Ω × Ω => |eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1| * |eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2|) (μ.prod μ) :=
      (cont_int' μ (((eigFun μ r hpos i).continuous.mul (eigFun μ r hpos j).continuous).abs)).mul_prod
        (cont_int' μ (((eigFun μ r hpos j).continuous.mul (eigFun μ r hpos i).continuous).abs))
    refine (integral_mono (hInner_int j).norm (hprod_int.const_mul _) hpt).trans ?_
    rw [integral_const_mul, integral_prod_mul (fun x => |eigFun μ r hpos i x * eigFun μ r hpos j x|) (fun y => |eigFun μ r hpos j y * eigFun μ r hpos i y|)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (eigFun_abs_mul_int_le μ r hpos i j) (eigFun_abs_mul_int_le μ r hpos j i) (integral_nonneg fun _ => abs_nonneg _) zero_le_one) (by positivity)).trans_eq (by ring)
  have hrew2 : ∀ p : Ω × Ω, s.lam i ^ t * (f p.1 * eigFun μ r hpos i p.1) * (g p.2 * eigFun μ r hpos i p.2) * Kn (p.2, p.1) =
      ∑' j, (s.lam i ^ t * s.lam j ^ (N - t)) * ((f p.1 * eigFun μ r hpos i p.1 * eigFun μ r hpos j p.1) * (g p.2 * eigFun μ r hpos j p.2 * eigFun μ r hpos i p.2)) := fun p => by
    dsimp only [Kn]; rw [kernelPow_eq_tsum μ r hpos (N - t - 1) p.2 p.1, show N - t - 1 + 1 = N - t by omega, ← tsum_mul_left]; congr 1; ext j; ring
  simp_rw [hrew2]
  rw [← integral_tsum_of_summable_integral_norm hInner_int (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hInner_norm ((s.summable_pow (Nat.sub_pos_of_lt htN)).mul_left _))]
  congr 1; ext j; rw [integral_const_mul, integral_prod_mul (fun x => f x * eigFun μ r hpos i x * eigFun μ r hpos j x) (fun y => g y * eigFun μ r hpos j y * eigFun μ r hpos i y)]; rfl

omit [Measure.IsOpenPosMeasure μ] in
private lemma matEntry_bessel (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (f : C(Ω, ℝ)) (i : ℕ) :
    Summable (fun j => matEntry μ r hpos f i j ^ 2) ∧ ∑' j, matEntry μ r hpos f i j ^ 2 ≤ ∫ x, f x ^ 2 * eigFun μ r hpos i x ^ 2 ∂μ := by
  set s := specOfKernel μ r hpos; let v : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (f * eigFun μ r hpos i)
  have hv_norm : ‖v‖ ^ 2 = ∫ x, f x ^ 2 * eigFun μ r hpos i x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [v]; rw [MeasureTheory.ContinuousMap.inner_toLp]; congr 1; ext x; simp only [ContinuousMap.mul_apply, conj_trivial]; ring
  have hinner : ∀ j, ⟪eigVec μ r hpos j, v⟫_ℝ = matEntry μ r hpos f i j := fun j => by
    rw [L2.inner_def]; unfold matEntry
    refine integral_congr_ae ((eigFun_ae_eq μ r hpos j).mp ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f * eigFun μ r hpos i)).mono fun x hxv hxj => ?_))
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hxv, hxj, ContinuousMap.mul_apply]
  have hfin : ∀ S : Finset ℕ, ∑ j ∈ S, matEntry μ r hpos f i j ^ 2 ≤ ‖v‖ ^ 2 := fun S => by
    let P := S.filter fun j => 0 < s.lam j
    have hsum_eq : ∑ j ∈ S, matEntry μ r hpos f i j ^ 2 = ∑ j ∈ P, matEntry μ r hpos f i j ^ 2 :=
      (Finset.sum_subset (Finset.filter_subset _ S) fun j _ hjP => by
        have hnot : ¬ 0 < s.lam j := fun h => hjP (Finset.mem_filter.2 ⟨‹_›, h⟩)
        have h0 : eigFun μ r hpos j = 0 := by unfold eigFun; rw [if_neg hnot]
        simp [matEntry, h0]).symm
    rw [hsum_eq]
    have horth : Orthonormal ℝ (fun j : {j // j ∈ P} => eigVec μ r hpos j.1) :=
      ⟨fun j => by have hsq : ‖eigVec μ r hpos j.1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, eigVec_inner, if_pos ⟨rfl, (Finset.mem_filter.1 j.2).2⟩]
                   nlinarith [norm_nonneg (eigVec μ r hpos j.1)],
       fun j k hjk => by dsimp only; rw [eigVec_inner, if_neg fun h => hjk (Subtype.ext h.1)]⟩
    have hbes := horth.sum_inner_products_le (s := Finset.univ) v
    simp_rw [Real.norm_eq_abs, sq_abs, hinner] at hbes
    simpa only [Finset.univ_eq_attach, Finset.sum_attach P (fun j => matEntry μ r hpos f i j ^ 2)] using hbes
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hs, hv_norm ▸ le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun n => hfin (Finset.range n))⟩

theorem periodic_kernel_cov_le (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ)
    (fc gc : C(Ω, ℝ)) {N t : ℕ} [NeZero N] (hN : 2 ≤ N) (ht1 : 1 ≤ t) (htN : t < N)
    (hfc : ∫ s : ZMod N → Ω, fc (s 0) * ∏ τ : ZMod N, kernelGram μ r (s τ, s (τ + 1)) ∂(Measure.pi fun _ => μ) = 0)
    (hgc : ∫ s : ZMod N → Ω, gc (s 0) * ∏ τ : ZMod N, kernelGram μ r (s τ, s (τ + 1)) ∂(Measure.pi fun _ => μ) = 0) :
    let K := kernelGram μ r; let s := specOfKernel μ r hpos
    let varF := (∫ s' : ZMod N → Ω, fc (s' 0) ^ 2 * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ)) / s.Z N
    let varG := (∫ s' : ZMod N → Ω, gc (s' 0) ^ 2 * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ)) / s.Z N
    |(∫ s' : ZMod N → Ω, fc (s' 0) * gc (s' (t : ZMod N)) * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ)) / s.Z N| ≤
      ((s.lam 1 / s.lam 0) ^ t + (s.lam 1 / s.lam 0) ^ (N - t) + (1 - s.purity N) / s.purity N) * (Real.sqrt varF * Real.sqrt varG) +
      (1 - s.purity N) * (‖fc‖ * ‖gc‖) := by
  intro K s varF varG
  have hN1 : 1 ≤ N := by omega
  have hsym : ∀ (h : C(Ω, ℝ)) i j, matEntry μ r hpos h i j = matEntry μ r hpos h j i := fun h i j => by unfold matEntry; congr 1; ext x; ring
  have hsq_le : ∀ (h : C(Ω, ℝ)) i, ∫ x, h x ^ 2 * eigFun μ r hpos i x ^ 2 ∂μ ≤ ‖h‖ ^ 2 := fun h i => by
    have hle : ∀ x, h x ^ 2 * eigFun μ r hpos i x ^ 2 ≤ ‖h‖ ^ 2 * eigFun μ r hpos i x ^ 2 := fun x =>
      mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm h x) 2) (sq_nonneg _)
    refine (integral_mono (cont_int' μ ((h.continuous.pow 2).mul ((eigFun μ r hpos i).continuous.pow 2))) ((cont_int' μ ((eigFun μ r hpos i).continuous.pow 2)).const_mul _) hle).trans ?_
    rw [integral_const_mul]; exact mul_le_of_le_one_right (sq_nonneg _) (eigFun_sq_int_le μ r hpos i)
  have hrow : ∀ (h : C(Ω, ℝ)) i, Summable (fun j => matEntry μ r hpos h i j ^ 2) ∧ ∑' j, matEntry μ r hpos h i j ^ 2 ≤ ‖h‖ ^ 2 :=
    fun h i => ⟨(matEntry_bessel μ r hpos h i).1, (matEntry_bessel μ r hpos h i).2.trans (hsq_le h i)⟩
  have hmean0 : ∀ (h : C(Ω, ℝ)), (∫ s' : ZMod N → Ω, h (s' 0) * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ) = 0) →
      ∑' i, PosSpectrum.weight s N i * matEntry μ r hpos h i i = 0 := fun h hh => by
    rw [cyclic_oneSlice_integral μ K h N hN, integral_mul_kernelPow_diag μ r hpos h hN1] at hh
    rw [show (fun i => PosSpectrum.weight s N i * matEntry μ r hpos h i i) = fun i => (s.lam i ^ N * matEntry μ r hpos h i i) / s.Z N from funext fun i => by unfold PosSpectrum.weight; ring, tsum_div_const, hh, zero_div]
  have hvar : ∀ (h : C(Ω, ℝ)), ∑' i, PosSpectrum.weight s N i * (∑' j, matEntry μ r hpos h i j ^ 2) ≤
      Real.sqrt ((∫ s' : ZMod N → Ω, h (s' 0) ^ 2 * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ)) / s.Z N) ^ 2 := fun h => by
    have hvar_eq : (∫ s' : ZMod N → Ω, h (s' 0) ^ 2 * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ)) / s.Z N =
        ∑' i, PosSpectrum.weight s N i * (∫ x, h x ^ 2 * eigFun μ r hpos i x ^ 2 ∂μ) := by
      have h1 := cyclic_oneSlice_integral μ K (h ^ 2) N hN; rw [integral_mul_kernelPow_diag μ r hpos (h ^ 2) hN1] at h1
      simp_rw [ContinuousMap.pow_apply] at h1; rw [h1, ← tsum_div_const]; congr 1; ext i; unfold PosSpectrum.weight matEntry; rw [div_mul_eq_mul_div]
      have hint : ∫ x, (h ^ 2) x * eigFun μ r hpos i x * eigFun μ r hpos i x ∂μ = ∫ x, h x ^ 2 * eigFun μ r hpos i x ^ 2 ∂μ := by
        congr 1; ext x; rw [ContinuousMap.pow_apply]; ring
      rw [hint]
    have hnn : 0 ≤ (∫ s' : ZMod N → Ω, h (s' 0) ^ 2 * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ)) / s.Z N := by
      rw [hvar_eq]; exact tsum_nonneg fun i => mul_nonneg (PosSpectrum.weight_nonneg s hN1 i) (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.sq_sqrt hnn, hvar_eq]
    have hs1 : Summable (fun i => PosSpectrum.weight s N i * (∑' j, matEntry μ r hpos h i j ^ 2)) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (PosSpectrum.weight_nonneg s hN1 i) (tsum_nonneg fun _ => sq_nonneg _)) (fun i => mul_le_mul_of_nonneg_left (hrow h i).2 (PosSpectrum.weight_nonneg s hN1 i)) ((PosSpectrum.summable_weight s hN1).mul_right _)
    have hs2 : Summable (fun i => PosSpectrum.weight s N i * (∫ x, h x ^ 2 * eigFun μ r hpos i x ^ 2 ∂μ)) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (PosSpectrum.weight_nonneg s hN1 i) (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) (fun i => mul_le_mul_of_nonneg_left (hsq_le h i) (PosSpectrum.weight_nonneg s hN1 i)) ((PosSpectrum.summable_weight s hN1).mul_right _)
    exact hs1.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (matEntry_bessel μ r hpos h i).2 (PosSpectrum.weight_nonneg s hN1 i)) hs2
  have hcov_eq : (∫ s' : ZMod N → Ω, fc (s' 0) * gc (s' (t : ZMod N)) * ∏ τ : ZMod N, K (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => μ)) / s.Z N =
      ∑' i, ∑' j, (s.lam i ^ t * s.lam j ^ (N - t) / s.Z N) * (matEntry μ r hpos fc i j * matEntry μ r hpos gc j i) := by
    rw [cyclic_twoSlice_integral μ K fc gc ht1 htN, integral_twoSlice_spectral μ r hpos fc gc ht1 htN, ← tsum_div_const]
    congr 1; ext i; rw [← tsum_div_const]; congr 1; ext j; ring
  rw [hcov_eq]
  exact PosSpectrum.periodic_cov_mixed_le s hN ht1 htN (matEntry μ r hpos fc) (matEntry μ r hpos gc) (hsym fc) (hsym gc)
    (norm_nonneg fc) (norm_nonneg gc) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hrow fc) (hrow gc) (hvar fc) (hvar gc) (hmean0 fc hfc) (hmean0 gc hgc)
end SpectralCov
end YMCentre.Spectral
