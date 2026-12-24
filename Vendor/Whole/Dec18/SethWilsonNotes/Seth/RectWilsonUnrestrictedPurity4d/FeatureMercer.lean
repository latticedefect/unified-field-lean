import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.FeatureSpectralTrace
import Mathlib.Analysis.Normed.Group.FunctionSeries
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Pointwise Mercer Expansion for Continuous Feature-Series PSD Kernels
Proves pointwise `HasSum` expansions for `K(x, y)` and all iterated powers `fKernelPow μ K m`
(`m ≥ 0`, representing `K^{(m+1)}`) via the right-singular Hilbert basis in `lp (fun _ : ℕ => ℝ) 2`. -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace YMCentre.Unrestricted

open YMCentre.Spectral (integralKernelCont integralKernelCont_apply integralKernelCLM
  integralKernelCLM_apply_ae)

section FeatureMercer
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

private abbrev l2Nat := lp (fun _ : ℕ => ℝ) 2

omit [Measure.IsOpenPosMeasure μ] in
private lemma toLp_eigFunF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (i : ℕ) :
    ContinuousMap.toLp 2 μ ℝ (eigFunF μ fd hpos i) = eigVecF μ fd hpos i :=
  Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (eigFunF μ fd hpos i)).trans (eigFunF_ae_eq μ fd hpos i))

omit [Measure.IsOpenPosMeasure μ] in
private lemma eigVecF_eq_zero_of_not_pos {K : C(Ω × Ω, ℝ)} (fd : FeatureData K)
    (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) {i : ℕ} (hi : ¬ 0 < (specOfFeature μ fd hpos).lam i) :
    eigVecF μ fd hpos i = 0 := by
  have h := eigVecF_inner μ fd hpos i i
  rw [if_neg fun h' => hi h'.2] at h; exact inner_self_eq_zero.1 h

private lemma clm_pow_eigenvectorF' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {v : E} {c : ℝ} (hv : T v = c • v) (k : ℕ) : (T ^ k) v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ T k, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_smul, ih, smul_smul, ← pow_succ']

private lemma mkL2Nat (a : ℕ → ℝ) (ha : Summable fun n => a n ^ 2) : Memℓp a 2 :=
  memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using ha)

private lemma l2Nat_sq_summable (c : l2Nat) : Summable fun n => c.1 n ^ 2 := by
  have h := c.2.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using h

/-- Pointwise Mercer expansion for `K = K^{(1)}` from `FeatureData K`. -/
theorem featureKernel_hasSum {K : C(Ω × Ω, ℝ)} (fd : FeatureData K)
    (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (x y : Ω) :
    HasSum (fun i => (specOfFeature μ fd hpos).lam i * (eigFunF μ fd hpos i x * eigFunF μ fd hpos i y)) (K (x, y)) := by
  set s := specOfFeature μ fd hpos; let PIdx := {i : ℕ // 0 < s.lam i}
  have hfe_sum : ∀ f : Lp ℝ 2 μ, Summable fun n => ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), f⟫_ℝ ^ 2 := fun f =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      have h1 : |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), f⟫_ℝ| ≤ ‖fd.ψ n‖ * ‖f‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (toLp_norm_le_sup μ (fd.ψ n)) (norm_nonneg _))
      calc ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), f⟫_ℝ ^ 2 = |⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), f⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖fd.ψ n‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖fd.ψ n‖ ^ 2 * ‖f‖ ^ 2 := by ring) (fd.summable_norm_sq.mul_right _)
  let w : PIdx → l2Nat := fun i =>
    ⟨fun n => (Real.sqrt (s.lam i.1))⁻¹ * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), eigVecF μ fd hpos i.1⟫_ℝ,
      mkL2Nat _ ((hfe_sum (eigVecF μ fd hpos i.1)).mul_left ((Real.sqrt (s.lam i.1))⁻¹ ^ 2) |>.congr fun n => by ring)⟩
  have hw_inner : ∀ i j : PIdx, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    rw [lp.inner_eq_tsum]
    have hrew : (fun n => ⟪(w i).1 n, (w j).1 n⟫_ℝ) = fun n => ((Real.sqrt (s.lam i.1))⁻¹ * (Real.sqrt (s.lam j.1))⁻¹) *
        (⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), eigVecF μ fd hpos i.1⟫_ℝ * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), eigVecF μ fd hpos j.1⟫_ℝ) :=
      funext fun n => by dsimp only [w]; rw [RCLike.inner_apply, conj_trivial]; ring
    rw [hrew, tsum_mul_left, ← fd.inner_op_eq_tsum μ (eigVecF μ fd hpos i.1) (eigVecF μ fd hpos j.1), op_eigVecF, real_inner_smul_right, eigVecF_inner]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos ⟨rfl, i.2⟩, mul_one, ← mul_inv, Real.mul_self_sqrt i.2.le, inv_mul_cancel₀ i.2.ne']
    · rw [if_neg hij, if_neg fun h => hij (Subtype.ext h.1)]; ring
  have hw_orth : Orthonormal ℝ w :=
    ⟨fun i => by have hsq : ‖w i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hw_inner i i, if_pos rfl]
                 nlinarith [norm_nonneg (w i)],
     fun i j hij => by change ⟪w i, w j⟫_ℝ = 0; rw [hw_inner i j, if_neg hij]⟩
  let vx : Ω → l2Nat := fun z =>
    ⟨fun n => fd.ψ n z, mkL2Nat _ (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (fd.ψ n) z)) fd.summable_norm_sq)⟩
  let U : Submodule ℝ l2Nat := (Submodule.span ℝ (Set.range w)).topologicalClosure
  have hUcl : IsClosed (U : Set l2Nat) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace U := hUcl.completeSpace_coe
  let wU : PIdx → U := fun i => ⟨w i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hwU_orth : Orthonormal ℝ wU := ⟨fun i => hw_orth.1 i, fun i j h => hw_orth.2 h⟩
  have hbot : (Submodule.span ℝ (Set.range wU))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; apply Subtype.ext
    have hv_orth : v.1 ∈ (Submodule.span ℝ (Set.range w))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact (Submodule.coe_inner U (wU i) v).symm.trans (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (show wU i ∈ Set.range wU from ⟨i, rfl⟩)) hv))
        (inner_zero_left _) (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero]) (fun c _ _ h1 => by rw [real_inner_smul_left, h1, mul_zero]) hu
    rw [← Submodule.orthogonal_closure] at hv_orth
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal v.2 hv_orth)
  have hvx_mem : ∀ z : Ω, vx z ∈ U := fun z => by
    rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]; intro c hc
    have hmaj : Summable fun n => (c.1 n ^ 2 + ‖fd.ψ n‖ ^ 2) / 2 := ((l2Nat_sq_summable c).add fd.summable_norm_sq).div_const 2
    have hg_cont : Continuous fun t : Ω => ∑' n, c.1 n * fd.ψ n t := continuous_tsum (fun n => continuous_const.mul (fd.ψ n).continuous) hmaj fun n t => by
      rw [norm_mul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (fd.ψ n) t) (abs_nonneg _)).trans
        (by nlinarith [sq_nonneg (|c.1 n| - ‖fd.ψ n‖), sq_abs (c.1 n)])
    let gC : C(Ω, ℝ) := ⟨fun t => ∑' n, c.1 n * fd.ψ n t, hg_cont⟩
    let G : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ gC
    have hG_inner : ∀ f : Lp ℝ 2 μ, ⟪G, f⟫_ℝ = ∑' n, c.1 n * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), f⟫_ℝ := fun f => by
      rw [inner_toLp_left]
      have hpt : ∀ t, gC t * f t = ∑' n, c.1 n * (fd.ψ n t * f t) := fun t => by change (∑' n, c.1 n * fd.ψ n t) * f t = _; rw [← tsum_mul_right]; congr 1; ext n; ring
      have hint : ∀ n, Integrable (fun t => c.1 n * (fd.ψ n t * f t)) μ := fun n =>
        (((Lp.memLp f).integrable one_le_two).bdd_smul ‖fd.ψ n‖ (fd.ψ n).continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm (fd.ψ n) t)).const_mul _
      have hnorm : ∀ n, ∫ t, ‖c.1 n * (fd.ψ n t * f t)‖ ∂μ ≤ ((c.1 n ^ 2 + ‖fd.ψ n‖ ^ 2) / 2) * ∫ t, ‖f t‖ ∂μ := fun n => by
        have hle : ∀ t, ‖c.1 n * (fd.ψ n t * f t)‖ ≤ ((c.1 n ^ 2 + ‖fd.ψ n‖ ^ 2) / 2) * ‖f t‖ := fun t => by
          rw [norm_mul, norm_mul, Real.norm_eq_abs]
          have h1 : |c.1 n| * ‖fd.ψ n t‖ ≤ (c.1 n ^ 2 + ‖fd.ψ n‖ ^ 2) / 2 :=
            (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (fd.ψ n) t) (abs_nonneg _)).trans (by nlinarith [sq_nonneg (|c.1 n| - ‖fd.ψ n‖), sq_abs (c.1 n)])
          calc |c.1 n| * (‖fd.ψ n t‖ * ‖f t‖) = (|c.1 n| * ‖fd.ψ n t‖) * ‖f t‖ := by ring
            _ ≤ ((c.1 n ^ 2 + ‖fd.ψ n‖ ^ 2) / 2) * ‖f t‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        exact (integral_mono (hint n).norm (((Lp.memLp f).integrable one_le_two).norm.const_mul _) hle).trans_eq (integral_const_mul _ _)
      simp_rw [hpt]; rw [← integral_tsum_of_summable_integral_norm hint (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm (hmaj.mul_right _))]
      congr 1; ext n; rw [integral_const_mul, inner_toLp_left]
    have hG_mem : G ∈ (LinearMap.ker (integralKernelCLM μ K).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv; rw [real_inner_comm, hG_inner v]
      have h0n : ∀ n, c.1 n * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), v⟫_ℝ = 0 := fun n => by
        rw [real_inner_comm, (Submodule.mem_orthogonal _ _).1 (fd.feat_mem_ker_orth μ n) v hv, mul_zero]
      simp_rw [h0n]; exact tsum_zero
    have hG_zero : ∀ i : ℕ, ⟪G, eigVecF μ fd hpos i⟫_ℝ = 0 := fun i => by
      by_cases hi : 0 < s.lam i
      · have hcw : ⟪w ⟨i, hi⟩, c⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hc (w ⟨i, hi⟩) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
        rw [lp.inner_eq_tsum] at hcw
        have hrew : (fun n => ⟪(w ⟨i, hi⟩).1 n, c.1 n⟫_ℝ) = fun n => (Real.sqrt (s.lam i))⁻¹ * (c.1 n * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), eigVecF μ fd hpos i⟫_ℝ) :=
          funext fun n => by dsimp only [w]; rw [RCLike.inner_apply, conj_trivial]; ring
        rw [hrew, tsum_mul_left] at hcw
        rw [hG_inner]; exact (mul_eq_zero.1 hcw).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hi).ne')
      · rw [eigVecF_eq_zero_of_not_pos μ fd hpos hi, inner_zero_right]
    have hGn := feature_parseval_inner μ fd hpos G G hG_mem; simp_rw [hG_zero, zero_mul] at hGn
    have hG0 : G = 0 := inner_self_eq_zero.1 (hGn.unique hasSum_zero)
    have hg0 : gC = 0 := (ContinuousMap.toLp_inj μ).mp (hG0.trans (map_zero _).symm)
    rw [lp.inner_eq_tsum]; have hgz := congrArg (fun f : C(Ω, ℝ) => f z) hg0
    refine (Eq.trans ?_ hgz); congr 1; ext n; dsimp only [vx]; rw [RCLike.inner_apply, conj_trivial]; ring
  have hvw : ∀ (z : Ω) (i : PIdx), ⟪vx z, w i⟫_ℝ = Real.sqrt (s.lam i.1) * eigFunF μ fd hpos i.1 z := fun z i => by
    rw [lp.inner_eq_tsum]
    have hrew : (fun n => ⟪(vx z).1 n, (w i).1 n⟫_ℝ) = fun n => (Real.sqrt (s.lam i.1))⁻¹ * (fd.ψ n z * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), eigVecF μ fd hpos i.1⟫_ℝ) :=
      funext fun n => by dsimp only [vx, w]; rw [RCLike.inner_apply, conj_trivial]; ring
    rw [hrew, tsum_mul_left]
    have hEq : ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ K (eigVecF μ fd hpos i.1)) = ContinuousMap.toLp 2 μ ℝ (s.lam i.1 • eigFunF μ fd hpos i.1) := by
      rw [← integralKernelCLM_eq_toLp, op_eigVecF, map_smul, toLp_eigFunF]
    have hpt := congrArg (fun f : C(Ω, ℝ) => f z) ((ContinuousMap.toLp_inj μ).mp hEq)
    rw [ContinuousMap.smul_apply, smul_eq_mul] at hpt
    have hev : ∑' n, fd.ψ n z * ⟪ContinuousMap.toLp 2 μ ℝ (fd.ψ n), eigVecF μ fd hpos i.1⟫_ℝ = integralKernelCont μ K (eigVecF μ fd hpos i.1) z := by
      rw [integralKernelCont_apply]
      have htm : ∀ t, K (z, t) * (eigVecF μ fd hpos i.1 : Ω → ℝ) t = ∑' n, fd.ψ n z * (fd.ψ n t * (eigVecF μ fd hpos i.1 : Ω → ℝ) t) := fun t => by
        rw [fd.kernel_eq z t, ← tsum_mul_right]; congr 1; ext n; ring
      have hint : ∀ n, Integrable (fun t => fd.ψ n z * (fd.ψ n t * (eigVecF μ fd hpos i.1 : Ω → ℝ) t)) μ := fun n =>
        (((Lp.memLp (eigVecF μ fd hpos i.1)).integrable one_le_two).bdd_smul ‖fd.ψ n‖ (fd.ψ n).continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm (fd.ψ n) t)).const_mul _
      have hnm : ∀ n, ∫ t, ‖fd.ψ n z * (fd.ψ n t * (eigVecF μ fd hpos i.1 : Ω → ℝ) t)‖ ∂μ ≤ ‖fd.ψ n‖ ^ 2 * ∫ t, ‖(eigVecF μ fd hpos i.1 : Ω → ℝ) t‖ ∂μ := fun n =>
        (integral_mono (hint n).norm (((Lp.memLp _).integrable one_le_two).norm.const_mul _) fun t => by
          rw [norm_mul, norm_mul, sq, mul_assoc]
          exact mul_le_mul (ContinuousMap.norm_coe_le_norm (fd.ψ n) z) (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (fd.ψ n) t) (norm_nonneg _)) (by positivity) (norm_nonneg _)).trans_eq (integral_const_mul _ _)
      simp_rw [htm]; rw [← integral_tsum_of_summable_integral_norm hint (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hnm (fd.summable_norm_sq.mul_right _))]
      congr 1; ext n; rw [integral_const_mul, inner_toLp_left]
    rw [hev, hpt]
    calc (Real.sqrt (s.lam i.1))⁻¹ * (s.lam i.1 * eigFunF μ fd hpos i.1 z)
        = (Real.sqrt (s.lam i.1))⁻¹ * (Real.sqrt (s.lam i.1) * Real.sqrt (s.lam i.1)) * eigFunF μ fd hpos i.1 z := by rw [Real.mul_self_sqrt i.2.le]; ring
      _ = Real.sqrt (s.lam i.1) * eigFunF μ fd hpos i.1 z := by rw [inv_mul_cancel_left₀ (Real.sqrt_pos.2 i.2).ne']
  let b : HilbertBasis PIdx ℝ U := HilbertBasis.mkOfOrthogonalEqBot hwU_orth hbot
  have hsum_sub : HasSum (fun i : PIdx => s.lam i.1 * (eigFunF μ fd hpos i.1 x * eigFunF μ fd hpos i.1 y)) (K (x, y)) := by
    have h := b.hasSum_inner_mul_inner ⟨vx x, hvx_mem x⟩ (U.orthogonalProjectionOnto (vx y))
    have hb : ∀ i : PIdx, (b i : l2Nat) = w i := fun i => congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hwU_orth hbot) i)
    have hxy : ⟪vx x, vx y⟫_ℝ = K (x, y) := by rw [lp.inner_eq_tsum, fd.kernel_eq x y]; congr 1; ext n; dsimp only [vx]; rw [RCLike.inner_apply, conj_trivial]; ring
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨vx x, hvx_mem x⟩ : U) (vx y), hxy] at h
    refine h.congr_fun fun i => ?_
    rw [Submodule.coe_inner U, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (vx y), hb i, real_inner_comm (vx y) (w i), hvw x i, hvw y i]
    symm; calc Real.sqrt (s.lam i.1) * eigFunF μ fd hpos i.1 x * (Real.sqrt (s.lam i.1) * eigFunF μ fd hpos i.1 y)
        = (Real.sqrt (s.lam i.1) * Real.sqrt (s.lam i.1)) * (eigFunF μ fd hpos i.1 x * eigFunF μ fd hpos i.1 y) := by ring
      _ = s.lam i.1 * (eigFunF μ fd hpos i.1 x * eigFunF μ fd hpos i.1 y) := by rw [Real.mul_self_sqrt i.2.le]
  refine (Function.Injective.hasSum_iff Subtype.val_injective (f := fun i => s.lam i * (eigFunF μ fd hpos i x * eigFunF μ fd hpos i y)) ?_).1 hsum_sub
  intro i hi; rw [le_antisymm (not_lt.1 fun hpos_i => hi ⟨⟨i, hpos_i⟩, rfl⟩) (s.lam_nonneg i), zero_mul]

/-- Pointwise Mercer expansion for all iterated kernel powers `K^{(m+1)}(x, y)`. -/
theorem featureKernelPow_hasSum {K : C(Ω × Ω, ℝ)} (fd : FeatureData K)
    (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (m : ℕ) (x y : Ω) :
    HasSum (fun i => (specOfFeature μ fd hpos).lam i ^ (m + 1) * (eigFunF μ fd hpos i x * eigFunF μ fd hpos i y)) (fKernelPow μ K m (x, y)) := by
  cases m with
  | zero => simpa only [zero_add, pow_one, fKernelPow_zero] using featureKernel_hasSum μ fd hpos x y
  | succ m =>
    set s := specOfFeature μ fd hpos
    have hpow_pt : ∀ (k i : ℕ) (z : Ω), ∫ t, fKernelPow μ K k (z, t) * eigVecF μ fd hpos i t ∂μ = s.lam i ^ (k + 1) * eigFunF μ fd hpos i z := fun k i z => by
      have hEq : ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ (fKernelPow μ K k) (eigVecF μ fd hpos i)) = ContinuousMap.toLp 2 μ ℝ (s.lam i ^ (k + 1) • eigFunF μ fd hpos i) := by
        rw [← integralKernelCLM_eq_toLp, integralKernelCLM_fKernelPow, clm_pow_eigenvectorF' (integralKernelCLM μ K) (op_eigVecF μ fd hpos i), map_smul, toLp_eigFunF]
      have hpt0 := congrArg (fun f : C(Ω, ℝ) => f z) ((ContinuousMap.toLp_inj μ).mp hEq); rw [integralKernelCont_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt0; exact hpt0
    let u : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (K.curry y); let v : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ ((fKernelPow μ K m).curry x)
    have huv : ⟪u, v⟫_ℝ = fKernelPow μ K (m + 1) (x, y) := by
      rw [fKernelPow_succ, fKernelComp_apply]; dsimp only [u, v]
      rw [MeasureTheory.ContinuousMap.inner_toLp]; congr 1; ext z; rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply, conj_trivial, fd.symm y z, mul_comm]
    have hsum := feature_parseval_inner μ fd hpos u v (fd.slice_mem_ker_orth μ y); rw [huv] at hsum
    refine hsum.congr_fun fun i => ?_
    have h1 : ⟪u, eigVecF μ fd hpos i⟫_ℝ = s.lam i * eigFunF μ fd hpos i y := by dsimp only [u]; rw [inner_toLp_left]; have h0 := hpow_pt 0 i y; rw [fKernelPow_zero, zero_add, pow_one] at h0; exact h0
    have h2 : ⟪eigVecF μ fd hpos i, v⟫_ℝ = s.lam i ^ (m + 1) * eigFunF μ fd hpos i x := by dsimp only [v]; rw [real_inner_comm, inner_toLp_left]; exact hpow_pt m i x
    rw [h1, h2, pow_succ]; ring

theorem featureKernelPow_eq_tsum {K : C(Ω × Ω, ℝ)} (fd : FeatureData K)
    (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (m : ℕ) (x y : Ω) :
    fKernelPow μ K m (x, y) = ∑' i, (specOfFeature μ fd hpos).lam i ^ (m + 1) * (eigFunF μ fd hpos i x * eigFunF μ fd hpos i y) :=
  (featureKernelPow_hasSum μ fd hpos m x y).tsum_eq.symm
end FeatureMercer
end YMCentre.Unrestricted
