import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.CompactIntegralKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Countable Continuous Feature-Series PSD Integral Operators
Unrestricted pure-Mathlib infrastructure for `YMCentre.Unrestricted` (no character expansion,
no strong-coupling bounds). Given a continuous kernel `K(x, y) = ∑' n, ψ n x * ψ n y` with
`Summable (fun n => ‖ψ n‖ ^ 2)`, proves symmetry, positive semidefiniteness, Hilbert–Schmidt
Bessel trace bound, and kernel-orthogonal feature/slice membership for `integralKernelCLM μ K`. -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace YMCentre.Unrestricted

open YMCentre.Spectral (flipKernel flipKernel_apply integralKernelCont integralKernelCont_apply
  integralKernelCLM integralKernelCLM_apply_ae integralKernelCLM_isCompact integralKernelCLM_adjoint)

/-- A continuous kernel `K` on `Ω × Ω` represented by a square-summable continuous feature family
`ψ : ℕ → C(Ω, ℝ)` with `K(x, y) = ∑' n, ψ n x * ψ n y`. -/
structure FeatureData {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] (K : C(Ω × Ω, ℝ)) where
  ψ : ℕ → C(Ω, ℝ)
  summable_norm_sq : Summable fun n => ‖ψ n‖ ^ 2
  kernel_eq : ∀ x y : Ω, K (x, y) = ∑' n, ψ n x * ψ n y

lemma FeatureData.symm {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (x y : Ω) : K (x, y) = K (y, x) := by
  rw [fd.kernel_eq x y, fd.kernel_eq y x]; congr 1; ext n; ring

lemma FeatureData.flipKernel_eq {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) : flipKernel K = K := by
  ext ⟨x, y⟩; exact fd.symm y x

section Core
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma cont_int {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  (integrable_const ‖(⟨f, hf⟩ : C(Ω, ℝ))‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm (⟨f, hf⟩ : C(Ω, ℝ)) z)

lemma inner_toLp_left (g : C(Ω, ℝ)) (f : Lp ℝ 2 μ) :
    ⟪ContinuousMap.toLp 2 μ ℝ g, f⟫_ℝ = ∫ z, g z * f z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g).mono fun z hz => ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]

lemma toLp_norm_le_sup (g : C(Ω, ℝ)) : ‖ContinuousMap.toLp 2 μ ℝ g‖ ≤ ‖g‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.ContinuousMap.inner_toLp]
  exact (integral_mono (cont_int μ (g.continuous.inner g.continuous)) (integrable_const _) fun x => by
    rw [RCLike.inner_apply, conj_trivial, ← sq, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g x)).trans_eq (by simp)

lemma integralKernelCLM_eq_toLp (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) :
    integralKernelCLM μ r f = ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r f) := by
  apply Lp.ext
  filter_upwards [integralKernelCLM_apply_ae μ r f, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (integralKernelCont μ r f)] with x hx1 hx2
  rw [hx1, hx2, integralKernelCont_apply]

private def intCLM' : C(Ω, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ z, g z ∂μ
      map_add' := fun g₁ g₂ => by simp only [ContinuousMap.add_apply]; exact integral_add (cont_int μ g₁.continuous) (cont_int μ g₂.continuous)
      map_smul' := fun c g => by simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul c _ }
    1 fun g => by
      rw [one_mul]
      calc ‖∫ z, g z ∂μ‖ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ω, ‖g‖ ∂μ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm g z)
        _ = ‖g‖ := by simp

/-- Composition of continuous integral kernels `(x, y) ↦ ∫ z, K₁ (x, z) * K₂ (z, y) ∂μ`. -/
def fKernelComp (K₁ K₂ : C(Ω × Ω, ℝ)) : C(Ω × Ω, ℝ) :=
  ⟨fun p => ∫ z, K₁ (p.1, z) * K₂ (z, p.2) ∂μ,
    (intCLM' μ).continuous.comp ((K₁.curry.continuous.comp continuous_fst).mul ((flipKernel K₂).curry.continuous.comp continuous_snd))⟩

@[simp] theorem fKernelComp_apply (K₁ K₂ : C(Ω × Ω, ℝ)) (x y : Ω) :
    fKernelComp μ K₁ K₂ (x, y) = ∫ z, K₁ (x, z) * K₂ (z, y) ∂μ := rfl

/-- Iterated continuous kernel: `fKernelPow μ K m` represents `K^{(m+1)}`. -/
def fKernelPow (K : C(Ω × Ω, ℝ)) : ℕ → C(Ω × Ω, ℝ)
  | 0 => K
  | m + 1 => fKernelComp μ (fKernelPow K m) K

@[simp] theorem fKernelPow_zero (K : C(Ω × Ω, ℝ)) : fKernelPow μ K 0 = K := rfl
@[simp] theorem fKernelPow_succ (K : C(Ω × Ω, ℝ)) (m : ℕ) : fKernelPow μ K (m + 1) = fKernelComp μ (fKernelPow μ K m) K := rfl

/-- Periodic iterated-kernel trace `∫ x, K^{(n)}(x, x) ∂μ`. -/
def fIteratedTrace (K : C(Ω × Ω, ℝ)) (n : ℕ) : ℝ := ∫ x, fKernelPow μ K (n - 1) (x, x) ∂μ

lemma fKernelComp_assoc [SecondCountableTopology Ω] (K₁ K₂ K₃ : C(Ω × Ω, ℝ)) :
    fKernelComp μ (fKernelComp μ K₁ K₂) K₃ = fKernelComp μ K₁ (fKernelComp μ K₂ K₃) := by
  ext ⟨x, y⟩; simp only [fKernelComp_apply]
  have hint : Integrable (Function.uncurry fun z w => K₁ (x, z) * K₂ (z, w) * K₃ (w, y)) (μ.prod μ) :=
    cont_int (μ.prod μ) (((K₁.continuous.comp (continuous_const.prodMk continuous_fst)).mul
      (K₂.continuous.comp (continuous_fst.prodMk continuous_snd))).mul (K₃.continuous.comp (continuous_snd.prodMk continuous_const)))
  calc ∫ w, (∫ z, K₁ (x, z) * K₂ (z, w) ∂μ) * K₃ (w, y) ∂μ
      = ∫ w, ∫ z, K₁ (x, z) * K₂ (z, w) * K₃ (w, y) ∂μ ∂μ := by congr 1; ext w; rw [integral_mul_const]
    _ = ∫ z, ∫ w, K₁ (x, z) * K₂ (z, w) * K₃ (w, y) ∂μ ∂μ := (integral_integral_swap hint).symm
    _ = ∫ z, K₁ (x, z) * ∫ w, K₂ (z, w) * K₃ (w, y) ∂μ ∂μ := by
        congr 1; ext z; rw [← integral_const_mul]; congr 1; ext w; ring

lemma fKernelPow_add [SecondCountableTopology Ω] (K : C(Ω × Ω, ℝ)) (a b : ℕ) :
    fKernelComp μ (fKernelPow μ K a) (fKernelPow μ K b) = fKernelPow μ K (a + b + 1) := by
  induction b with
  | zero => simp [fKernelPow]
  | succ b ih => rw [fKernelPow_succ, ← fKernelComp_assoc, ih, show a + (b + 1) + 1 = (a + b + 1) + 1 by omega]; rfl

section T2
variable [T2Space Ω]

theorem integralKernelCLM_fKernelComp (K₁ K₂ : C(Ω × Ω, ℝ)) :
    integralKernelCLM μ (fKernelComp μ K₁ K₂) = (integralKernelCLM μ K₁).comp (integralKernelCLM μ K₂) := by
  ext1 f; rw [ContinuousLinearMap.comp_apply, integralKernelCLM_eq_toLp μ (fKernelComp μ K₁ K₂), integralKernelCLM_eq_toLp μ K₁]
  congr 1; ext x; symm; simp only [integralKernelCont_apply, fKernelComp_apply]
  rw [show (∫ z, K₁ (x, z) * (integralKernelCLM μ K₂ f : Ω → ℝ) z ∂μ) =
      ⟪ContinuousMap.toLp 2 μ ℝ (K₁.curry x), integralKernelCLM μ K₂ f⟫_ℝ from (inner_toLp_left μ (K₁.curry x) _).symm,
    integralKernelCLM_adjoint μ K₂, L2.inner_def]
  refine integral_congr_ae ((integralKernelCLM_apply_ae μ (flipKernel K₂) (ContinuousMap.toLp 2 μ ℝ (K₁.curry x))).mono fun y hy => ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, mul_comm (f y)]; congr 1
  refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (K₁.curry x)).mono fun z hz => ?_)
  dsimp only; rw [hz, flipKernel_apply, ContinuousMap.curry_apply]; ring

theorem integralKernelCLM_fKernelPow (K : C(Ω × Ω, ℝ)) (m : ℕ) :
    integralKernelCLM μ (fKernelPow μ K m) = (integralKernelCLM μ K) ^ (m + 1) := by
  induction m with
  | zero => rw [fKernelPow_zero, zero_add, pow_one]
  | succ m ih => rw [fKernelPow_succ, integralKernelCLM_fKernelComp, ih, ← ContinuousLinearMap.mul_def, ← pow_succ]

theorem FeatureData.op_isSymmetric {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) :
    (integralKernelCLM μ K).IsSymmetric := fun f g => by
  have h := (integralKernelCLM_adjoint μ K f g).symm; rwa [fd.flipKernel_eq] at h
end T2

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
private lemma lp_norm_integrable (f : Lp ℝ 2 μ) : Integrable (fun x => ‖f x‖) μ :=
  (Lp.memLp f).integrable one_le_two |>.norm

private lemma feature_eval_inner {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (f : Lp ℝ 2 μ) (x : Ω) :
    integralKernelCont μ K f x = ∑' n, fd.ψ n x * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), f⟫_ℝ := by
  rw [integralKernelCont_apply]
  have hterm : ∀ y, K (x, y) * f y = ∑' n, fd.ψ n x * (fd.ψ n y * f y) := fun y => by
    rw [fd.kernel_eq x y, ← tsum_mul_right]; congr 1; ext n; ring
  have hint : ∀ n, Integrable (fun y => fd.ψ n x * (fd.ψ n y * f y)) μ := fun n =>
    (((Lp.memLp f).integrable one_le_two).bdd_smul ‖fd.ψ n‖ (fd.ψ n).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm (fd.ψ n) y)).const_mul _
  have hnorm : ∀ n, ∫ y, ‖fd.ψ n x * (fd.ψ n y * f y)‖ ∂μ ≤ ‖fd.ψ n‖ ^ 2 * ∫ y, ‖f y‖ ∂μ := fun n => by
    have hpt : ∀ y, ‖fd.ψ n x * (fd.ψ n y * f y)‖ ≤ ‖fd.ψ n‖ ^ 2 * ‖f y‖ := fun y => by
      rw [norm_mul, norm_mul, sq, mul_assoc]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm (fd.ψ n) x)
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (fd.ψ n) y) (norm_nonneg _))
        (by positivity) (norm_nonneg _)
    exact (integral_mono (hint n).norm ((lp_norm_integrable μ f).const_mul _) hpt).trans_eq (integral_const_mul _ _)
  simp_rw [hterm]
  rw [← integral_tsum_of_summable_integral_norm hint (Summable.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm (fd.summable_norm_sq.mul_right _))]
  congr 1; ext n; rw [integral_const_mul, inner_toLp_left]

theorem FeatureData.inner_op_eq_tsum {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (f g : Lp ℝ 2 μ) :
    ⟪f, integralKernelCLM μ K g⟫_ℝ =
      ∑' n, ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), f⟫_ℝ * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), g⟫_ℝ := by
  rw [L2.inner_def]
  have hcongr : ∫ x, ⟪f x, (integralKernelCLM μ K g : Ω → ℝ) x⟫_ℝ ∂μ =
      ∫ x, ∑' n, (fd.ψ n x * f x) * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), g⟫_ℝ ∂μ := by
    refine integral_congr_ae ((integralKernelCLM_apply_ae μ K g).mono fun x hx => ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, ← integralKernelCont_apply, feature_eval_inner μ fd g x, ← tsum_mul_right]
    congr 1; ext n; ring
  have hint : ∀ n, Integrable (fun x => (fd.ψ n x * f x) * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), g⟫_ℝ) μ := fun n =>
    (((Lp.memLp f).integrable one_le_two).bdd_smul ‖fd.ψ n‖ (fd.ψ n).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (fd.ψ n) x)).mul_const _
  have hcs : ∀ n, |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), g⟫_ℝ| ≤ ‖fd.ψ n‖ * ‖g‖ := fun n =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (toLp_norm_le_sup μ (fd.ψ n)) (norm_nonneg g))
  have hnorm : ∀ n, ∫ x, ‖(fd.ψ n x * f x) * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), g⟫_ℝ‖ ∂μ ≤
      ‖fd.ψ n‖ ^ 2 * (‖g‖ * ∫ x, ‖f x‖ ∂μ) := fun n => by
    have hpt : ∀ x, ‖(fd.ψ n x * f x) * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), g⟫_ℝ‖ ≤ (‖fd.ψ n‖ ^ 2 * ‖g‖) * ‖f x‖ := fun x => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs]
      calc ‖fd.ψ n x‖ * ‖f x‖ * |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), g⟫_ℝ|
          ≤ ‖fd.ψ n‖ * ‖f x‖ * (‖fd.ψ n‖ * ‖g‖) := mul_le_mul (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (fd.ψ n) x) (norm_nonneg _))
            (hcs n) (abs_nonneg _) (by positivity)
        _ = (‖fd.ψ n‖ ^ 2 * ‖g‖) * ‖f x‖ := by ring
    exact (integral_mono (hint n).norm ((lp_norm_integrable μ f).const_mul _) hpt).trans_eq (by rw [integral_const_mul]; ring)
  rw [hcongr, ← integral_tsum_of_summable_integral_norm hint (Summable.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm (fd.summable_norm_sq.mul_right _))]
  congr 1; ext n; rw [integral_mul_const, ← inner_toLp_left]

theorem FeatureData.op_nonneg {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (f : Lp ℝ 2 μ) :
    0 ≤ ⟪f, integralKernelCLM μ K f⟫_ℝ := by
  rw [fd.inner_op_eq_tsum μ f f]; exact tsum_nonneg fun n => mul_self_nonneg _

theorem FeatureData.op_bessel_eigenvalue_sum_le {K : C(Ω × Ω, ℝ)} (fd : FeatureData K)
    {ι : Type*} [Fintype ι] {e : ι → Lp ℝ 2 μ} (he : Orthonormal ℝ e)
    {lam : ι → ℝ} (heig : ∀ i, integralKernelCLM μ K (e i) = lam i • e i) :
    ∑ i : ι, lam i ≤ ∑' n, ‖fd.ψ n‖ ^ 2 := by
  have hs : ∀ i, Summable fun n => ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), e i⟫_ℝ ^ 2 := fun i => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (fd.summable_norm_sq.mul_right (‖e i‖ ^ 2))
    have h1 : |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), e i⟫_ℝ| ≤ ‖fd.ψ n‖ * ‖e i‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (toLp_norm_le_sup μ (fd.ψ n)) (norm_nonneg _))
    calc ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), e i⟫_ℝ ^ 2 = |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), e i⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖fd.ψ n‖ * ‖e i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ‖fd.ψ n‖ ^ 2 * ‖e i‖ ^ 2 := by ring
  have hlam : ∀ i, lam i = ∑' n, ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), e i⟫_ℝ ^ 2 := fun i => by
    have h1 : lam i = ⟪e i, integralKernelCLM μ K (e i)⟫_ℝ := by rw [heig i, inner_smul_right, real_inner_self_eq_norm_sq, he.1 i, one_pow, mul_one]
    rw [h1, fd.inner_op_eq_tsum μ (e i) (e i)]; congr 1; ext n; ring
  simp_rw [hlam]; rw [← Summable.tsum_finsetSum fun i _ => hs i]
  refine (Summable.tsum_le_tsum (fun n => ?_) (summable_sum fun i _ => hs i) fd.summable_norm_sq)
  have hbes := he.sum_inner_products_le (s := Finset.univ) (ContinuousMap.toLp 2 μ ℝ (fd.ψ n))
  have hrew : (∑ i : ι, ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), e i⟫_ℝ ^ 2) = ∑ i : ι, ‖⟪e i, ContinuousMap.toLp 2 μ ℝ (fd.ψ n)⟫_ℝ‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [hrew]; exact hbes.trans (pow_le_pow_left₀ (norm_nonneg _) (toLp_norm_le_sup μ (fd.ψ n)) 2)

theorem FeatureData.feat_mem_ker_orth {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (n : ℕ) :
    ContinuousMap.toLp 2 μ ℝ (fd.ψ n) ∈ (LinearMap.ker (integralKernelCLM μ K).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro v hv
  have h0 : ⟪v, integralKernelCLM μ K v⟫_ℝ = 0 := by rw [show integralKernelCLM μ K v = 0 from hv, inner_zero_right]
  rw [fd.inner_op_eq_tsum μ v v] at h0
  have hs : Summable fun m => ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ m), v⟫_ℝ * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ m), v⟫_ℝ :=
    Summable.of_nonneg_of_le (fun _ => mul_self_nonneg _) (fun m => by
      have h1 : |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ m), v⟫_ℝ| ≤ ‖fd.ψ m‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (toLp_norm_le_sup μ (fd.ψ m)) (norm_nonneg _))
      calc ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ m), v⟫_ℝ * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ m), v⟫_ℝ
          = |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ m), v⟫_ℝ| ^ 2 := by rw [sq_abs, sq]
        _ ≤ (‖fd.ψ m‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖fd.ψ m‖ ^ 2 * ‖v‖ ^ 2 := by ring) (fd.summable_norm_sq.mul_right _)
  have hle : ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), v⟫_ℝ ^ 2 ≤ 0 := by
    rw [sq, ← h0]; exact hs.le_tsum n fun m _ => mul_self_nonneg _
  rw [real_inner_comm]; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

theorem FeatureData.slice_mem_ker_orth {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (x : Ω) :
    ContinuousMap.toLp 2 μ ℝ (K.curry x) ∈ (LinearMap.ker (integralKernelCLM μ K).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro v hv
  have h0 : ⟪ContinuousMap.toLp 2 μ ℝ (K.curry x), v⟫_ℝ = integralKernelCont μ K v x := by
    rw [inner_toLp_left, integralKernelCont_apply]; rfl
  rw [real_inner_comm, h0, feature_eval_inner μ fd v x]
  have h0n : ∀ n, fd.ψ n x * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), v⟫_ℝ = 0 := fun n => by
    have hn : ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), v⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 (fd.feat_mem_ker_orth μ n) v hv
    rw [hn, mul_zero]
  simp_rw [h0n]; exact tsum_zero
end Core
end YMCentre.Unrestricted
