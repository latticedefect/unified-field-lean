import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.CompactPSDTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Pointwise Mercer Expansion for Compact PSD Gram Kernels
Extends `CompactPSDTrace` to pointwise `HasSum` expansions of `kernelGram μ r` and all powers
`kernelPow μ (kernelGram μ r) m` (`m ≥ 0`, representing `K^{(m+1)}`) without Dini's theorem. -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace YMCentre.Spectral

section KernelMercer
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

omit [T2Space Ω] [Measure.IsOpenPosMeasure μ] in
private lemma inner_toLp_left' (g : C(Ω, ℝ)) (f : Lp ℝ 2 μ) :
    ⟪ContinuousMap.toLp 2 μ ℝ g, f⟫_ℝ = ∫ z, g z * f z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g).mono fun z hz => ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]

omit [T2Space Ω] [Measure.IsOpenPosMeasure μ] in
private lemma integralKernelCLM_eq_toLp' (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) :
    integralKernelCLM μ r f = ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r f) := by
  apply Lp.ext
  filter_upwards [integralKernelCLM_apply_ae μ r f, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (integralKernelCont μ r f)] with x hx1 hx2
  rw [hx1, hx2, integralKernelCont_apply]

omit [Measure.IsOpenPosMeasure μ] in
private lemma toLp_eigFun (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i : ℕ) :
    ContinuousMap.toLp 2 μ ℝ (eigFun μ r hpos i) = eigVec μ r hpos i :=
  Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (eigFun μ r hpos i)).trans (eigFun_ae_eq μ r hpos i))

omit [Measure.IsOpenPosMeasure μ] in
private lemma eigVec_eq_zero_of_not_pos (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ)
    {i : ℕ} (hi : ¬ 0 < (specOfKernel μ r hpos).lam i) : eigVec μ r hpos i = 0 := by
  have h := eigVec_inner μ r hpos i i
  rw [if_neg fun h' => hi h'.2] at h
  exact inner_self_eq_zero.1 h

private lemma clm_pow_eigenvector' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {v : E} {c : ℝ} (hv : T v = c • v) (k : ℕ) : (T ^ k) v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ T k, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_smul, ih, smul_smul, ← pow_succ']

/-- Pointwise Mercer expansion for `kernelGram μ r = K^{(1)}` via right singular basis of `R`. -/
theorem kernelGram_hasSum (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (x y : Ω) :
    HasSum (fun i => (specOfKernel μ r hpos).lam i * (eigFun μ r hpos i x * eigFun μ r hpos i y)) (kernelGram μ r (x, y)) := by
  set s := specOfKernel μ r hpos
  let R := integralKernelCLM μ r
  let Rs := integralKernelCLM μ (flipKernel r)
  let PIdx := {i : ℕ // 0 < s.lam i}
  let w : PIdx → Lp ℝ 2 μ := fun i => (Real.sqrt (s.lam i.1))⁻¹ • Rs (eigVec μ r hpos i.1)
  have hw_orth : Orthonormal ℝ w := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h1 : ⟪w i, w i⟫_ℝ = 1 := by
        dsimp only [w]; rw [real_inner_smul_left, real_inner_smul_right, ← integralKernelCLM_adjoint μ r]
        change (Real.sqrt (s.lam i.1))⁻¹ * ((Real.sqrt (s.lam i.1))⁻¹ * ⟪eigVec μ r hpos i.1, psdOp μ r (eigVec μ r hpos i.1)⟫_ℝ) = 1
        rw [psdOp_eigVec, real_inner_smul_right, eigVec_inner, if_pos ⟨rfl, i.2⟩, mul_one]
        have hsq : Real.sqrt (s.lam i.1) ≠ 0 := (Real.sqrt_pos.2 i.2).ne'
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt i.2.le, inv_mul_cancel₀ i.2.ne']
      have hsq : ‖w i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h1]
      nlinarith [norm_nonneg (w i)]
    · dsimp only [w]; rw [real_inner_smul_left, real_inner_smul_right, ← integralKernelCLM_adjoint μ r]
      change (Real.sqrt (s.lam i.1))⁻¹ * ((Real.sqrt (s.lam j.1))⁻¹ * ⟪eigVec μ r hpos i.1, psdOp μ r (eigVec μ r hpos j.1)⟫_ℝ) = 0
      rw [psdOp_eigVec, real_inner_smul_right, eigVec_inner, if_neg fun h => hij (Subtype.ext h.1)]; ring
  let KR := LinearMap.ker R.toLinearMap
  let U := KRᗮ
  have : CompleteSpace U := KR.isClosed_orthogonal.completeSpace_coe
  have hw_mem : ∀ i : PIdx, w i ∈ U := fun i => by
    rw [Submodule.mem_orthogonal]; intro z hz
    dsimp only [w]; rw [real_inner_comm, real_inner_smul_left, ← integralKernelCLM_adjoint μ r, show R z = 0 from LinearMap.mem_ker.1 hz, inner_zero_right, mul_zero]
  let wU : PIdx → U := fun i => ⟨w i, hw_mem i⟩
  have hwU_orth : Orthonormal ℝ wU := ⟨fun i => hw_orth.1 i, fun i j h => hw_orth.2 h⟩
  have hbot : (Submodule.span ℝ (Set.range wU))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; apply Subtype.ext
    have hRv_mem : R v.1 ∈ (LinearMap.ker (psdOp μ r).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro z hz
      have h0 : psdOp μ r z = 0 := LinearMap.mem_ker.1 hz
      have hRsz : Rs z = 0 := inner_self_eq_zero.1 ((integralKernelCLM_adjoint μ r z (Rs z)).symm.trans (by change ⟪z, psdOp μ r z⟫_ℝ = 0; rw [h0, inner_zero_right]))
      rw [integralKernelCLM_adjoint μ r, hRsz, inner_zero_left]
    have hRv_zero : ∀ i : ℕ, ⟪R v.1, eigVec μ r hpos i⟫_ℝ = 0 := fun i => by
      by_cases hi : 0 < s.lam i
      · have h0 : ⟪w ⟨i, hi⟩, v.1⟫_ℝ = 0 := (Submodule.coe_inner U (wU ⟨i, hi⟩) v).symm.trans (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (show wU ⟨i, hi⟩ ∈ Set.range wU from ⟨⟨i, hi⟩, rfl⟩)) hv)
        dsimp only [w] at h0; rw [real_inner_smul_left] at h0
        have h1 : ⟪Rs (eigVec μ r hpos i), v.1⟫_ℝ = 0 := (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hi).ne')
        rw [real_inner_comm, integralKernelCLM_adjoint μ r]; exact h1
      · rw [eigVec_eq_zero_of_not_pos μ r hpos hi, inner_zero_right]
    have hRv_norm := kernel_parseval_inner μ r hpos (R v.1) (R v.1) hRv_mem
    simp_rw [hRv_zero, zero_mul] at hRv_norm
    have hRv0 : R v.1 = 0 := inner_self_eq_zero.1 (hRv_norm.unique hasSum_zero)
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_ker.2 hRv0) v.2)
  let b : HilbertBasis PIdx ℝ U := HilbertBasis.mkOfOrthogonalEqBot hwU_orth hbot
  let ux : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (r.curry x)
  let uy : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (r.curry y)
  have hux : ux ∈ U := by
    rw [Submodule.mem_orthogonal]; intro z hz
    have h0 : ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r z) = 0 := by rw [← integralKernelCLM_eq_toLp']; exact LinearMap.mem_ker.1 hz
    rw [← map_zero (ContinuousMap.toLp 2 μ ℝ)] at h0
    rw [real_inner_comm, inner_toLp_left']; exact congrArg (fun f : C(Ω, ℝ) => f x) ((ContinuousMap.toLp_inj μ).mp h0)
  have huw : ∀ (z : Ω) (i : PIdx), ⟪ContinuousMap.toLp 2 μ ℝ (r.curry z), w i⟫_ℝ = Real.sqrt (s.lam i.1) * eigFun μ r hpos i.1 z := fun z i => by
    dsimp only [w]; rw [real_inner_smul_right, inner_toLp_left']
    have hEq : ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r (Rs (eigVec μ r hpos i.1))) = ContinuousMap.toLp 2 μ ℝ (s.lam i.1 • eigFun μ r hpos i.1) := by
      rw [← integralKernelCLM_eq_toLp']; change psdOp μ r (eigVec μ r hpos i.1) = _; rw [psdOp_eigVec, map_smul, toLp_eigFun]
    have hpt := congrArg (fun f : C(Ω, ℝ) => f z) ((ContinuousMap.toLp_inj μ).mp hEq)
    rw [integralKernelCont_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt
    change (Real.sqrt (s.lam i.1))⁻¹ * (∫ t, r (z, t) * (Rs (eigVec μ r hpos i.1) : Ω → ℝ) t ∂μ) = _
    rw [hpt]
    calc (Real.sqrt (s.lam i.1))⁻¹ * (s.lam i.1 * eigFun μ r hpos i.1 z)
        = (Real.sqrt (s.lam i.1))⁻¹ * (Real.sqrt (s.lam i.1) * Real.sqrt (s.lam i.1)) * eigFun μ r hpos i.1 z := by rw [Real.mul_self_sqrt i.2.le]; ring
      _ = Real.sqrt (s.lam i.1) * eigFun μ r hpos i.1 z := by rw [inv_mul_cancel_left₀ (Real.sqrt_pos.2 i.2).ne']
  have hsum_sub : HasSum (fun i : PIdx => s.lam i.1 * (eigFun μ r hpos i.1 x * eigFun μ r hpos i.1 y)) (kernelGram μ r (x, y)) := by
    have h := b.hasSum_inner_mul_inner ⟨ux, hux⟩ (U.orthogonalProjectionOnto uy)
    have hb : ∀ i : PIdx, (b i : Lp ℝ 2 μ) = w i := fun i => congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hwU_orth hbot) i)
    have hxy : ⟪ux, uy⟫_ℝ = kernelGram μ r (x, y) := by
      dsimp only [ux, uy]; rw [MeasureTheory.ContinuousMap.inner_toLp, kernelGram_apply]; congr 1; ext z; simp only [ContinuousMap.curry_apply, conj_trivial]; ring
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨ux, hux⟩ : U) uy, hxy] at h
    refine h.congr_fun fun i => ?_
    rw [Submodule.coe_inner U, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) uy, hb i, real_inner_comm uy (w i)]
    change s.lam i.1 * (eigFun μ r hpos i.1 x * eigFun μ r hpos i.1 y) = ⟪ContinuousMap.toLp 2 μ ℝ (r.curry x), w i⟫_ℝ * ⟪ContinuousMap.toLp 2 μ ℝ (r.curry y), w i⟫_ℝ
    rw [huw x i, huw y i]
    symm
    calc Real.sqrt (s.lam i.1) * eigFun μ r hpos i.1 x * (Real.sqrt (s.lam i.1) * eigFun μ r hpos i.1 y)
        = (Real.sqrt (s.lam i.1) * Real.sqrt (s.lam i.1)) * (eigFun μ r hpos i.1 x * eigFun μ r hpos i.1 y) := by ring
      _ = s.lam i.1 * (eigFun μ r hpos i.1 x * eigFun μ r hpos i.1 y) := by rw [Real.mul_self_sqrt i.2.le]
  refine (Function.Injective.hasSum_iff Subtype.val_injective (f := fun i => s.lam i * (eigFun μ r hpos i x * eigFun μ r hpos i y)) ?_).1 hsum_sub
  intro i hi
  have h0 : s.lam i = 0 := le_antisymm (not_lt.1 fun hpos_i => hi ⟨⟨i, hpos_i⟩, rfl⟩) (s.lam_nonneg i)
  rw [h0, zero_mul]

/-- Pointwise Mercer expansion for all iterated kernel powers `K^{(m+1)}(x, y)`. -/
theorem kernelPow_hasSum (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (m : ℕ) (x y : Ω) :
    HasSum (fun i => (specOfKernel μ r hpos).lam i ^ (m + 1) * (eigFun μ r hpos i x * eigFun μ r hpos i y)) (kernelPow μ (kernelGram μ r) m (x, y)) := by
  cases m with
  | zero => simpa only [zero_add, pow_one, kernelPow_zero] using kernelGram_hasSum μ r hpos x y
  | succ m =>
    set K := kernelGram μ r; set s := specOfKernel μ r hpos
    have hpow_pt : ∀ (k i : ℕ) (z : Ω), ∫ t, kernelPow μ K k (z, t) * eigVec μ r hpos i t ∂μ = s.lam i ^ (k + 1) * eigFun μ r hpos i z := fun k i z => by
      have hEq : ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ (kernelPow μ K k) (eigVec μ r hpos i)) = ContinuousMap.toLp 2 μ ℝ (s.lam i ^ (k + 1) • eigFun μ r hpos i) := by
        rw [← integralKernelCLM_eq_toLp', integralKernelCLM_kernelPow, ← psdOp_eq_integralKernelCLM, clm_pow_eigenvector' (psdOp μ r) (psdOp_eigVec μ r hpos i), map_smul, toLp_eigFun]
      have hpt0 := congrArg (fun f : C(Ω, ℝ) => f z) ((ContinuousMap.toLp_inj μ).mp hEq)
      rw [integralKernelCont_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt0; exact hpt0
    let u : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (K.curry y)
    let v : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ ((kernelPow μ K m).curry x)
    have hu : u ∈ (LinearMap.ker (psdOp μ r).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw; dsimp only [u]; rw [real_inner_comm, inner_toLp_left']
      exact kernelSlice_mem_ker_orth μ r (LinearMap.mem_ker.1 hw) y
    have huv : ⟪u, v⟫_ℝ = kernelPow μ K (m + 1) (x, y) := by
      rw [kernelPow_succ, kernelComp_apply]; dsimp only [u, v]
      rw [MeasureTheory.ContinuousMap.inner_toLp]; congr 1; ext z
      rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply, conj_trivial]
      have hsym : K (y, z) = K (z, y) := by simp only [K, kernelGram_apply]; congr 1; ext t; ring
      rw [hsym, mul_comm]
    have hsum := kernel_parseval_inner μ r hpos u v hu
    rw [huv] at hsum
    refine hsum.congr_fun fun i => ?_
    have h1 : ⟪u, eigVec μ r hpos i⟫_ℝ = s.lam i * eigFun μ r hpos i y := by
      dsimp only [u]; rw [inner_toLp_left']; have h0 := hpow_pt 0 i y; rw [kernelPow_zero, zero_add, pow_one] at h0; exact h0
    have h2 : ⟪eigVec μ r hpos i, v⟫_ℝ = s.lam i ^ (m + 1) * eigFun μ r hpos i x := by
      dsimp only [v]; rw [real_inner_comm, inner_toLp_left']; exact hpow_pt m i x
    rw [h1, h2, pow_succ]; ring

theorem kernelPow_eq_tsum (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (m : ℕ) (x y : Ω) :
    kernelPow μ (kernelGram μ r) m (x, y) = ∑' i, (specOfKernel μ r hpos).lam i ^ (m + 1) * (eigFun μ r hpos i x * eigFun μ r hpos i y) :=
  (kernelPow_hasSum μ r hpos m x y).tsum_eq.symm
end KernelMercer
end YMCentre.Spectral
