import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.PeriodicSliceBridge
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # 4D Rectangular `SU(2)` Wilson Periodic Two-Slice Covariance Bridge
Instantiates `periodic_kernel_cov_le` on the actual 4D rectangular `SU(2)` Wilson lattice Gibbs
measure for all `β ≥ 0`, `N ≥ 2`, `1 ≤ t < N`, and continuous spatial-slice observables `f, g`.
Preserves the explicit separation between physical centered `L²(μ)` variance and the finite-`N`
`L∞` thermal remainder `(1 - P(N)) * ‖f_c‖ * ‖g_c‖` (shown unavoidable by `periodic_l2_counterexample`).
Scope: `clay_complete = false`; `0` Clay seams closed. -/
noncomputable section
open MeasureTheory
namespace YMCentre.Spectral

private lemma cont_int_rect {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {f : RectConfig L → ℝ} (hf : Continuous f) :
    Integrable f (rectHaar L) :=
  (integrable_const ‖(⟨f, hf⟩ : C(RectConfig L, ℝ))‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm ⟨f, hf⟩ z)

/-- Periodic single-slice expectation on the 4D rectangular `SU(2)` Wilson torus `Fin.snoc Lsp N`. -/
def wilsonSliceExp (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (N : ℕ) [NeZero N] (f : C(SliceConfig Lsp, ℝ)) : ℝ :=
  (∫ U, f (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) ∂(rectHaar (Fin.snoc Lsp N))) / rectWilsonZ β (Fin.snoc Lsp N)

/-- Periodic single-slice centered variance on `Fin.snoc Lsp N`. -/
def wilsonSliceVar (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (N : ℕ) [NeZero N] (f : C(SliceConfig Lsp, ℝ)) : ℝ :=
  wilsonSliceExp β Lsp N ((f - ContinuousMap.const _ (wilsonSliceExp β Lsp N f)) ^ 2)

/-- Periodic centered two-slice covariance between time `0` and time `t` on `Fin.snoc Lsp N`. -/
def wilsonTwoSliceCov (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (N t : ℕ) [NeZero N] (f g : C(SliceConfig Lsp, ℝ)) : ℝ :=
  let fc := f - ContinuousMap.const _ (wilsonSliceExp β Lsp N f)
  let gc := g - ContinuousMap.const _ (wilsonSliceExp β Lsp N g)
  (∫ U, fc (rectSliceAt U 0) * gc (rectSliceAt U (t : ZMod N)) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) ∂(rectHaar (Fin.snoc Lsp N))) / rectWilsonZ β (Fin.snoc Lsp N)

/-- Exact both-arcs periodic two-slice covariance bound on the actual 4D rectangular `SU(2)` Wilson measure
for all `β ≥ 0`, `N ≥ 2`, `1 ≤ t < N`, and all continuous spatial-slice observables `f, g`. -/
theorem wilson_periodic_twoSlice_cov_le (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)]
    {N t : ℕ} [NeZero N] (hN : 2 ≤ N) (ht1 : 1 ≤ t) (htN : t < N) (f g : C(SliceConfig Lsp, ℝ)) :
    let s := specOfKernel (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp) (integral_kernelGram_wilsonSqrtKernel_pos β hβ Lsp)
    |wilsonTwoSliceCov β Lsp N t f g| ≤
      ((s.lam 1 / s.lam 0) ^ t + (s.lam 1 / s.lam 0) ^ (N - t) + (1 - s.purity N) / s.purity N) *
        (Real.sqrt (wilsonSliceVar β Lsp N f) * Real.sqrt (wilsonSliceVar β Lsp N g)) +
      (1 - s.purity N) * (‖f - ContinuousMap.const _ (wilsonSliceExp β Lsp N f)‖ * ‖g - ContinuousMap.const _ (wilsonSliceExp β Lsp N g)‖) := by
  intro s
  set r := wilsonSqrtKernel β hβ Lsp; set hpos := integral_kernelGram_wilsonSqrtKernel_pos β hβ Lsp
  set fc : C(SliceConfig Lsp, ℝ) := f - ContinuousMap.const _ (wilsonSliceExp β Lsp N f)
  set gc : C(SliceConfig Lsp, ℝ) := g - ContinuousMap.const _ (wilsonSliceExp β Lsp N g)
  have hZeq : rectWilsonZ β (Fin.snoc Lsp N) = s.Z N := by
    rw [rectWilsonZ_eq_cyclic_trace β Lsp N]; simp_rw [← kernelGram_wilsonSqrtKernel β hβ Lsp]
    rw [cyclic_trace_eq_iteratedKernelTrace (sliceHaar Lsp) (kernelGram (sliceHaar Lsp) r) N hN, iteratedKernelTrace_eq_Z (sliceHaar Lsp) r hpos hN]
  have hZpos : 0 < rectWilsonZ β (Fin.snoc Lsp N) := by rw [hZeq]; exact s.Z_pos (by omega)
  have h1 : ∀ h : C(SliceConfig Lsp, ℝ),
      ∫ U, h (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) ∂(rectHaar (Fin.snoc Lsp N)) =
        ∫ s' : ZMod N → SliceConfig Lsp, h (s' 0) * ∏ τ : ZMod N, kernelGram (sliceHaar Lsp) r (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => sliceHaar Lsp) := fun h => by
    rw [rectWilson_slice_integral β Lsp N (fun s' => h (s' 0)) (h.continuous.comp (continuous_apply 0))]; simp_rw [← kernelGram_wilsonSqrtKernel β hβ Lsp]; rfl
  have hcentered : ∀ h : C(SliceConfig Lsp, ℝ),
      ∫ s' : ZMod N → SliceConfig Lsp, (h - ContinuousMap.const (SliceConfig Lsp) (wilsonSliceExp β Lsp N h)) (s' 0) *
        ∏ τ : ZMod N, kernelGram (sliceHaar Lsp) r (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => sliceHaar Lsp) = 0 := fun h => by
    rw [← h1]
    have hsub : ∀ U : RectConfig (Fin.snoc Lsp N), (h - ContinuousMap.const (SliceConfig Lsp) (wilsonSliceExp β Lsp N h)) (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) =
        h (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) - wilsonSliceExp β Lsp N h * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) := fun U => by simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]; ring
    have hB := continuous_rectBoltz β (Fin.snoc Lsp N)
    have hS : Continuous fun U : RectConfig (Fin.snoc Lsp N) => rectSliceAt U 0 := continuous_rectSliceAt 0
    have hi1 : Integrable (fun U : RectConfig (Fin.snoc Lsp N) => h (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U)) (rectHaar (Fin.snoc Lsp N)) :=
      cont_int_rect ((h.continuous.comp hS).mul hB)
    have hi2 : Integrable (fun U : RectConfig (Fin.snoc Lsp N) => wilsonSliceExp β Lsp N h * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U)) (rectHaar (Fin.snoc Lsp N)) :=
      (cont_int_rect hB).const_mul _
    simp_rw [hsub]; rw [integral_sub hi1 hi2, integral_const_mul]
    change ∫ U, h (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) ∂(rectHaar (Fin.snoc Lsp N)) - wilsonSliceExp β Lsp N h * rectWilsonZ β (Fin.snoc Lsp N) = 0
    unfold wilsonSliceExp; rw [div_mul_cancel₀ _ hZpos.ne', sub_self]
  have hcov : wilsonTwoSliceCov β Lsp N t f g =
      (∫ s' : ZMod N → SliceConfig Lsp, fc (s' 0) * gc (s' (t : ZMod N)) * ∏ τ : ZMod N, kernelGram (sliceHaar Lsp) r (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => sliceHaar Lsp)) / s.Z N := by
    unfold wilsonTwoSliceCov; dsimp only; rw [← hZeq]; congr 1
    rw [rectWilson_slice_integral β Lsp N (fun s' => fc (s' 0) * gc (s' (t : ZMod N))) ((fc.continuous.comp (continuous_apply 0)).mul (gc.continuous.comp (continuous_apply (t : ZMod N))))]
    simp_rw [← kernelGram_wilsonSqrtKernel β hβ Lsp]; rfl
  have hvarF : wilsonSliceVar β Lsp N f = (∫ s' : ZMod N → SliceConfig Lsp, fc (s' 0) ^ 2 * ∏ τ : ZMod N, kernelGram (sliceHaar Lsp) r (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => sliceHaar Lsp)) / s.Z N := by
    change (∫ U, (fc ^ 2) (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) ∂(rectHaar (Fin.snoc Lsp N))) / rectWilsonZ β (Fin.snoc Lsp N) = _
    rw [← hZeq, h1 (fc ^ 2)]; simp_rw [ContinuousMap.pow_apply]
  have hvarG : wilsonSliceVar β Lsp N g = (∫ s' : ZMod N → SliceConfig Lsp, gc (s' 0) ^ 2 * ∏ τ : ZMod N, kernelGram (sliceHaar Lsp) r (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => sliceHaar Lsp)) / s.Z N := by
    change (∫ U, (gc ^ 2) (rectSliceAt U 0) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp N) U) ∂(rectHaar (Fin.snoc Lsp N))) / rectWilsonZ β (Fin.snoc Lsp N) = _
    rw [← hZeq, h1 (gc ^ 2)]; simp_rw [ContinuousMap.pow_apply]
  rw [hcov, hvarF, hvarG]
  exact periodic_kernel_cov_le (sliceHaar Lsp) r hpos fc gc hN ht1 htN (hcentered f) (hcentered g)
end YMCentre.Spectral
