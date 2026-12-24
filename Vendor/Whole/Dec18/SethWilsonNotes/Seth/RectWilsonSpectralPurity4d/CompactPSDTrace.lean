import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.CompactIntegralKernel
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.CoupledPurityDoubling4d.CoupledPurityDoubling4D
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Iterated Compact PSD Kernel Traces and Exact Spectral Realization
Module B of the 4D rectangular Wilson spectral realization packet (`YMCentre.Spectral`). -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace YMCentre.Spectral

section GreedyEnum
variable {ι : Type*} {w : ι → ℝ} (hw : ∀ a, 0 < w a) (hfin : ∀ ε > 0, {a : ι | ε ≤ w a}.Finite)
include hw hfin
private lemma exists_max_of_nonempty {S : Set ι} (hS : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, w b ≤ w a := by
  obtain ⟨a₀, ha₀⟩ := hS; have hf : (S ∩ {a | w a₀ ≤ w a}).Finite := (hfin _ (hw a₀)).subset Set.inter_subset_right
  obtain ⟨a, ha, hmax⟩ := hf.toFinset.exists_max_image w ⟨a₀, hf.mem_toFinset.2 ⟨ha₀, le_rfl (a := w a₀)⟩⟩; rw [hf.mem_toFinset] at ha
  exact ⟨a, ha.1, fun b hb => if h : w a₀ ≤ w b then hmax b (hf.mem_toFinset.2 ⟨hb, h⟩) else (not_le.1 h).le.trans ha.2⟩
private def greedyStep (U : Finset ι) : Option ι := if h : ((↑U : Set ι)ᶜ).Nonempty then some (exists_max_of_nonempty hw hfin h).choose else none
private def greedyUsed : ℕ → Finset ι | 0 => ∅ | n + 1 => match greedyStep hw hfin (greedyUsed n) with | none => greedyUsed n | some a => insert a (greedyUsed n)
private def greedyPick (n : ℕ) : Option ι := greedyStep hw hfin (greedyUsed hw hfin n)
private def greedyVal (n : ℕ) : ℝ := (greedyPick hw hfin n).elim 0 w
private lemma greedyStep_some {U : Finset ι} {a : ι} (h : greedyStep hw hfin U = some a) : a ∉ U ∧ ∀ b, b ∉ U → w b ≤ w a := by unfold greedyStep at h; split_ifs at h with hne; cases h; exact (exists_max_of_nonempty hw hfin hne).choose_spec
private lemma greedyStep_none {U : Finset ι} (h : greedyStep hw hfin U = none) (b : ι) : b ∈ U := by unfold greedyStep at h; split_ifs at h with hne; by_contra hb; exact hne ⟨b, hb⟩
private lemma greedyUsed_mono : Monotone (greedyUsed hw hfin) := monotone_nat_of_le_succ fun n => by simp only [greedyUsed]; cases greedyStep hw hfin (greedyUsed hw hfin n) with | none => exact Finset.Subset.rfl | some a => exact Finset.subset_insert a _
private lemma greedyPick_mem_used_succ {n : ℕ} {a : ι} (h : greedyPick hw hfin n = some a) : a ∈ greedyUsed hw hfin (n + 1) := by simp only [greedyUsed]; rw [show greedyStep hw hfin (greedyUsed hw hfin n) = some a from h]; exact Finset.mem_insert_self a _
private lemma greedyPick_inj {m n : ℕ} {a : ι} (hm : greedyPick hw hfin m = some a) (hn : greedyPick hw hfin n = some a) : m = n := by by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt <;> [exact (greedyStep_some hw hfin hn).1 (greedyUsed_mono hw hfin hlt (greedyPick_mem_used_succ hw hfin hm)); exact (greedyStep_some hw hfin hm).1 (greedyUsed_mono hw hfin hlt (greedyPick_mem_used_succ hw hfin hn))]
private lemma greedyPick_surj (a : ι) : ∃ n, greedyPick hw hfin n = some a := by
  by_contra hno; push Not at hno
  have hnot : ∀ n, a ∉ greedyUsed hw hfin n := fun n => by
    induction n with | zero => exact Finset.notMem_empty a | succ n ih =>
      simp only [greedyUsed]; cases h : greedyStep hw hfin (greedyUsed hw hfin n) with | none => exact ih | some b => rw [Finset.mem_insert]; push Not; exact ⟨fun hab => by rw [← hab] at h; exact hno n h, ih⟩
  have hsome : ∀ n, ∃ b, greedyPick hw hfin n = some b ∧ w a ≤ w b := fun n => by cases h : greedyPick hw hfin n with | none => exact False.elim (hnot n (greedyStep_none hw hfin h a)) | some b => exact ⟨b, rfl, (greedyStep_some hw hfin h).2 a (hnot n)⟩
  choose b hb hwb using hsome; let F : Finset ι := (hfin (w a) (hw a)).toFinset
  have hsub : (Finset.range (F.card + 1)).image b ⊆ F := fun x hx => by rcases Finset.mem_image.1 hx with ⟨n, _, rfl⟩; exact (hfin (w a) (hw a)).mem_toFinset.2 (hwb n)
  have hcard := Finset.card_le_card hsub; rw [Finset.card_image_of_injective _ (fun m n h => greedyPick_inj hw hfin (hb m) (by rw [h]; exact hb n)), Finset.card_range] at hcard; omega
private lemma greedyVal_nonneg (n : ℕ) : 0 ≤ greedyVal hw hfin n := by unfold greedyVal; cases greedyPick hw hfin n with | none => exact le_rfl | some a => exact (hw a).le
private lemma greedyVal_antitone : Antitone (greedyVal hw hfin) := antitone_nat_of_succ_le fun n => by
  unfold greedyVal; cases h1 : greedyPick hw hfin (n + 1) with
  | none => cases greedyPick hw hfin n with | none => exact le_rfl | some a => exact (hw a).le
  | some b =>
    have hb : b ∉ greedyUsed hw hfin n := fun hm => (greedyStep_some hw hfin h1).1 (greedyUsed_mono hw hfin (Nat.le_succ n) hm)
    cases h0 : greedyPick hw hfin n with | none => exact False.elim (hb (greedyStep_none hw hfin h0 b)) | some a => exact (greedyStep_some hw hfin h0).2 b hb
private lemma greedyVal_zero_pos (hne : Nonempty ι) : 0 < greedyVal hw hfin 0 := by unfold greedyVal; cases h0 : greedyPick hw hfin 0 with | none => obtain ⟨a⟩ := hne; exact False.elim (Finset.notMem_empty a (greedyStep_none hw hfin h0 a)) | some a => exact hw a
private lemma greedyVal_summable {B : ℝ} (hB : ∀ s : Finset ι, ∑ a ∈ s, w a ≤ B) : Summable (greedyVal hw hfin) := by
  refine summable_of_sum_le (c := B) (greedyVal_nonneg hw hfin) fun S => ?_
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) fun n => (greedyPick hw hfin n).toFinset := fun m _ n _ hmn =>
    Finset.disjoint_left.2 fun a hm hn => by
      dsimp only at hm hn; cases hm' : greedyPick hw hfin m with
      | none => simp [hm'] at hm
      | some am => cases hn' : greedyPick hw hfin n with
        | none => simp [hn'] at hn
        | some an => rw [hm', Option.toFinset_some, Finset.mem_singleton] at hm; rw [hn', Option.toFinset_some, Finset.mem_singleton] at hn; subst hm; subst hn; exact hmn (greedyPick_inj hw hfin hm' hn')
  have hterm : ∀ n, greedyVal hw hfin n = ∑ a ∈ (greedyPick hw hfin n).toFinset, w a := fun n => by unfold greedyVal; cases greedyPick hw hfin n with | none => dsimp only [Option.elim]; simp | some a => dsimp only [Option.elim]; simp
  calc ∑ n ∈ S, greedyVal hw hfin n = ∑ n ∈ S, ∑ a ∈ (greedyPick hw hfin n).toFinset, w a := Finset.sum_congr rfl fun n _ => hterm n
    _ = ∑ a ∈ S.biUnion (fun n => (greedyPick hw hfin n).toFinset), w a := (Finset.sum_biUnion hdisj).symm
    _ ≤ B := hB _
end GreedyEnum

section IteratedKernel
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
private lemma continuous_integrable' {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ := (integrable_const ‖(⟨f, hf⟩ : C(Ω, ℝ))‖).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm (⟨f, hf⟩ : C(Ω, ℝ)) z)
private def intCLM' : C(Ω, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun g => ∫ z, g z ∂μ, map_add' := fun g₁ g₂ => by simp only [ContinuousMap.add_apply]; exact integral_add (continuous_integrable' μ g₁.continuous) (continuous_integrable' μ g₂.continuous), map_smul' := fun c g => by simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul c _ } 1 fun g => by
    rw [one_mul]; calc ‖∫ z, g z ∂μ‖ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, ‖g‖ ∂μ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _) (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm g z)
      _ = ‖g‖ := by simp
private lemma inner_toLp_left (g : C(Ω, ℝ)) (f : Lp ℝ 2 μ) : ⟪ContinuousMap.toLp 2 μ ℝ g, f⟫_ℝ = ∫ z, g z * f z ∂μ := by rw [L2.inner_def]; refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g).mono fun z hz => ?_); dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]
private lemma integralKernelCLM_eq_toLp (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) : integralKernelCLM μ r f = ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r f) := by apply Lp.ext; filter_upwards [integralKernelCLM_apply_ae μ r f, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (integralKernelCont μ r f)] with x hx1 hx2; rw [hx1, hx2, integralKernelCont_apply]
/-- Composition of continuous integral kernels `(x, y) ↦ ∫ z, K₁ (x, z) * K₂ (z, y) ∂μ`. -/
def kernelComp (K₁ K₂ : C(Ω × Ω, ℝ)) : C(Ω × Ω, ℝ) := ⟨fun p => ∫ z, K₁ (p.1, z) * K₂ (z, p.2) ∂μ, (intCLM' μ).continuous.comp ((K₁.curry.continuous.comp continuous_fst).mul ((flipKernel K₂).curry.continuous.comp continuous_snd))⟩
@[simp] theorem kernelComp_apply (K₁ K₂ : C(Ω × Ω, ℝ)) (x y : Ω) : kernelComp μ K₁ K₂ (x, y) = ∫ z, K₁ (x, z) * K₂ (z, y) ∂μ := rfl
/-- Iterated continuous kernel: `kernelPow μ K m` represents `K^{(m+1)}`. -/
def kernelPow (K : C(Ω × Ω, ℝ)) : ℕ → C(Ω × Ω, ℝ) | 0 => K | m + 1 => kernelComp μ (kernelPow K m) K
@[simp] theorem kernelPow_zero (K : C(Ω × Ω, ℝ)) : kernelPow μ K 0 = K := rfl
@[simp] theorem kernelPow_succ (K : C(Ω × Ω, ℝ)) (m : ℕ) : kernelPow μ K (m + 1) = kernelComp μ (kernelPow μ K m) K := rfl
/-- Periodic iterated-kernel trace `∫ x, K^{(n)}(x, x) ∂μ`. -/
def iteratedKernelTrace (K : C(Ω × Ω, ℝ)) (n : ℕ) : ℝ := ∫ x, kernelPow μ K (n - 1) (x, x) ∂μ

section T2
variable [T2Space Ω]
theorem integralKernelCLM_kernelComp (K₁ K₂ : C(Ω × Ω, ℝ)) : integralKernelCLM μ (kernelComp μ K₁ K₂) = (integralKernelCLM μ K₁).comp (integralKernelCLM μ K₂) := by
  ext1 f; rw [ContinuousLinearMap.comp_apply, integralKernelCLM_eq_toLp μ (kernelComp μ K₁ K₂), integralKernelCLM_eq_toLp μ K₁]; congr 1; ext x; symm; simp only [integralKernelCont_apply, kernelComp_apply]
  rw [show (∫ z, K₁ (x, z) * (integralKernelCLM μ K₂ f : Ω → ℝ) z ∂μ) = ⟪ContinuousMap.toLp 2 μ ℝ (K₁.curry x), integralKernelCLM μ K₂ f⟫_ℝ from (inner_toLp_left μ (K₁.curry x) _).symm, integralKernelCLM_adjoint μ K₂, L2.inner_def]
  refine integral_congr_ae ((integralKernelCLM_apply_ae μ (flipKernel K₂) (ContinuousMap.toLp 2 μ ℝ (K₁.curry x))).mono fun y hy => ?_); dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, mul_comm (f y)]; congr 1
  refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (K₁.curry x)).mono fun z hz => ?_); dsimp only; rw [hz, flipKernel_apply, ContinuousMap.curry_apply]; ring
theorem integralKernelCLM_kernelPow (K : C(Ω × Ω, ℝ)) (m : ℕ) : integralKernelCLM μ (kernelPow μ K m) = (integralKernelCLM μ K) ^ (m + 1) := by induction m with | zero => rw [kernelPow_zero, zero_add, pow_one] | succ m ih => rw [kernelPow_succ, integralKernelCLM_kernelComp, ih, ← ContinuousLinearMap.mul_def, ← pow_succ]
private abbrev PosEigVal (r : C(Ω × Ω, ℝ)) := {c : ℝ // 0 < c ∧ Module.End.HasEigenvalue (psdOp μ r).toLinearMap c}
private abbrev EigIdx (r : C(Ω × Ω, ℝ)) := Σ c : PosEigVal μ r, Fin (Module.finrank ℝ (Module.End.eigenspace (psdOp μ r).toLinearMap c.1))
private def posEigBasis (r : C(Ω × Ω, ℝ)) (c : PosEigVal μ r) : OrthonormalBasis (Fin (Module.finrank ℝ (Module.End.eigenspace (psdOp μ r).toLinearMap c.1))) ℝ (Module.End.eigenspace (psdOp μ r).toLinearMap c.1) :=
  letI : FiniteDimensional ℝ (Module.End.eigenspace (psdOp μ r).toLinearMap c.1) := ContinuousLinearMap.finite_dimensional_eigenspace (psdOp_isCompact μ r) c.1 c.2.1.ne'
  stdOrthonormalBasis ℝ (Module.End.eigenspace (psdOp μ r).toLinearMap c.1)
private def rawVec (r : C(Ω × Ω, ℝ)) (α : EigIdx μ r) : Lp ℝ 2 μ := (posEigBasis μ r α.1 α.2 : Lp ℝ 2 μ)
private lemma psdOp_rawVec (r : C(Ω × Ω, ℝ)) (α : EigIdx μ r) : psdOp μ r (rawVec μ r α) = α.1.1 • rawVec μ r α := Module.End.mem_eigenspace_iff.1 (posEigBasis μ r α.1 α.2).2
private lemma rawVec_orthonormal (r : C(Ω × Ω, ℝ)) : Orthonormal ℝ (rawVec μ r) :=
  ⟨fun α => (Submodule.norm_coe _).trans ((posEigBasis μ r α.1).orthonormal.1 α.2), fun ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ hne => by
    by_cases hc : c₁ = c₂
    · subst hc; exact (Submodule.coe_inner _ _ _).symm.trans ((posEigBasis μ r c₁).orthonormal.2 fun h => hne (by subst h; rfl))
    · exact (psdOp_isSymmetric μ r).orthogonalFamily_eigenspaces (fun h => hc (Subtype.ext h)) (posEigBasis μ r c₁ i₁) (posEigBasis μ r c₂ i₂)⟩
private lemma rawVec_sum_le (r : C(Ω × Ω, ℝ)) (s : Finset (EigIdx μ r)) : ∑ α ∈ s, α.1.1 ≤ ∫ x, ∫ z, r (x, z) ^ 2 ∂μ ∂μ := by rw [← Finset.sum_coe_sort]; exact psdOp_bessel_eigenvalue_sum_le μ r ⟨fun α => (rawVec_orthonormal μ r).1 α.1, fun α β h => (rawVec_orthonormal μ r).2 fun h' => h (Subtype.ext h')⟩ fun α => psdOp_rawVec μ r α.1
private lemma rawVec_level_finite (r : C(Ω × Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) : {α : EigIdx μ r | ε ≤ α.1.1}.Finite := by
  by_contra hinf; obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, ∫ z, r (x, z) ^ 2 ∂μ ∂μ) / ε); obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  exact not_lt.2 ((le_div_iff₀ hε).2 ((by rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun α hα => hs hα : (N : ℝ) * ε ≤ ∑ α ∈ s, α.1.1).trans (rawVec_sum_le μ r s))) hN
private lemma eigIdx_nonempty (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) : Nonempty (EigIdx μ r) := by
  let c1 : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (1 : C(Ω, ℝ))
  have h11 : ⟪c1, psdOp μ r c1⟫_ℝ = ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ := by
    rw [psdOp_eq_integralKernelCLM]; change ⟪ContinuousMap.toLp 2 μ ℝ (1 : C(Ω, ℝ)), integralKernelCLM μ (kernelGram μ r) c1⟫_ℝ = _; rw [inner_toLp_left]
    refine integral_congr_ae ((integralKernelCLM_apply_ae μ (kernelGram μ r) c1).mono fun x hx => ?_); dsimp only; rw [ContinuousMap.one_apply, one_mul, hx]
    refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (1 : C(Ω, ℝ))).mono fun y hy => ?_); dsimp only; rw [hy, ContinuousMap.one_apply, mul_one]
  have hne : psdOp μ r ≠ 0 := fun h0 => by rw [h0, zero_apply, inner_zero_right] at h11; linarith
  have hex : ∃ c : ℝ, Module.End.HasEigenvalue (psdOp μ r).toLinearMap c ∧ c ≠ 0 := by by_contra hall; push Not at hall; exact hne ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero (psdOp_isCompact μ r) (psdOp_isSymmetric μ r)).1 hall)
  obtain ⟨c, hc, hc0⟩ := hex; have hcpos : 0 < c := lt_of_le_of_ne (eigenvalue_nonneg_of_nonneg hc (psdOp_nonneg μ r)) (Ne.symm hc0)
  let : FiniteDimensional ℝ (Module.End.eigenspace (psdOp μ r).toLinearMap c) := ContinuousLinearMap.finite_dimensional_eigenspace (psdOp_isCompact μ r) c hcpos.ne'
  obtain ⟨v, hv1, hv2⟩ := hc.exists_hasEigenvector; have : Nontrivial (Module.End.eigenspace (psdOp μ r).toLinearMap c) := ⟨⟨⟨v, hv1⟩, 0, fun h => hv2 (congrArg Subtype.val h)⟩⟩
  exact ⟨⟨⟨c, hcpos, hc⟩, ⟨0, Module.finrank_pos⟩⟩⟩
private def eigPick (r : C(Ω × Ω, ℝ)) (i : ℕ) : Option (EigIdx μ r) := greedyPick (w := fun α : EigIdx μ r => α.1.1) (fun α => α.1.2.1) (fun _ hε => rawVec_level_finite μ r hε) i

/-- Multiplicity-exact antitone positive spectrum of `psdOp μ r`. -/
def specOfKernel (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) : YMCentre.IR.CoupledPurityDoubling4D.PosSpectrum :=
  { lam := greedyVal (w := fun α : EigIdx μ r => α.1.1) (fun α => α.1.2.1) (fun _ hε => rawVec_level_finite μ r hε), lam_nonneg := greedyVal_nonneg _ _, lam_antitone := greedyVal_antitone _ _, lam0_pos := greedyVal_zero_pos _ _ (eigIdx_nonempty μ r hpos), summable_lam := greedyVal_summable _ _ (rawVec_sum_le μ r) }
/-- Orthonormal enumerated eigenvectors of `psdOp μ r` (`0` when `lam i = 0`). -/
def eigVec (r : C(Ω × Ω, ℝ)) (_hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i : ℕ) : Lp ℝ 2 μ := (eigPick μ r i).elim 0 (rawVec μ r)
/-- Continuous pointwise representatives of `eigVec μ r hpos i`. -/
def eigFun (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i : ℕ) : C(Ω, ℝ) :=
  if 0 < (specOfKernel μ r hpos).lam i then ((specOfKernel μ r hpos).lam i)⁻¹ • integralKernelCont μ (kernelGram μ r) (eigVec μ r hpos i) else 0
theorem psdOp_eigVec (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i : ℕ) : psdOp μ r (eigVec μ r hpos i) = (specOfKernel μ r hpos).lam i • eigVec μ r hpos i := by
  change psdOp μ r ((eigPick μ r i).elim 0 (rawVec μ r)) = ((eigPick μ r i).elim 0 fun α => α.1.1) • (eigPick μ r i).elim 0 (rawVec μ r)
  cases eigPick μ r i with | none => dsimp only [Option.elim]; rw [map_zero, smul_zero] | some α => exact psdOp_rawVec μ r α
theorem eigVec_inner (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i j : ℕ) : ⟪eigVec μ r hpos i, eigVec μ r hpos j⟫_ℝ = if i = j ∧ 0 < (specOfKernel μ r hpos).lam i then 1 else 0 := by
  change ⟪(eigPick μ r i).elim 0 (rawVec μ r), (eigPick μ r j).elim 0 (rawVec μ r)⟫_ℝ = if i = j ∧ 0 < (eigPick μ r i).elim 0 fun α => α.1.1 then 1 else 0
  cases hi : eigPick μ r i with
  | none => simp
  | some α => cases hj : eigPick μ r j with
    | none => rw [if_neg fun h => by rw [h.1, hj] at hi; cases hi]; simp
    | some β =>
      by_cases hij : i = j
      · subst hij; rw [hi] at hj; cases hj; rw [if_pos ⟨rfl, α.1.2.1⟩]; dsimp only [Option.elim]; rw [real_inner_self_eq_norm_sq, (rawVec_orthonormal μ r).1 α, one_pow]
      · rw [if_neg fun h => hij h.1]; dsimp only [Option.elim]; exact (rawVec_orthonormal μ r).2 fun h => hij (greedyPick_inj _ _ hi (by rw [h]; exact hj))
theorem eigFun_ae_eq (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i : ℕ) : (eigFun μ r hpos i : Ω → ℝ) =ᵐ[μ] (eigVec μ r hpos i : Ω → ℝ) := by
  unfold eigFun; split_ifs with hlam
  · refine (eigenvector_continuous_rep μ r hlam (psdOp_eigVec μ r hpos i)).2.mono fun x hx => ?_; rw [ContinuousMap.smul_apply, smul_eq_mul, integralKernelCont_apply, ← div_eq_inv_mul]; exact hx
  · have hnone : eigPick μ r i = none := by cases h : eigPick μ r i with | none => rfl | some α => exact False.elim (hlam (by change 0 < (eigPick μ r i).elim 0 fun a => a.1.1; rw [h]; exact α.1.2.1))
    rw [show eigVec μ r hpos i = 0 by unfold eigVec; rw [hnone]; rfl]; exact (Lp.coeFn_zero ℝ 2 μ).symm
theorem eigFun_integral_mul (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (i j : ℕ) : ∫ x, eigFun μ r hpos i x * eigFun μ r hpos j x ∂μ = if i = j ∧ 0 < (specOfKernel μ r hpos).lam i then 1 else 0 := by
  rw [← eigVec_inner μ r hpos i j, L2.inner_def]; refine integral_congr_ae ((eigFun_ae_eq μ r hpos i).mp ((eigFun_ae_eq μ r hpos j).mono fun x hxj hxi => ?_)); dsimp only; rw [hxi, hxj, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma span_rawVec_orth_eq_ker (r : C(Ω × Ω, ℝ)) : (Submodule.span ℝ (Set.range (rawVec μ r)))ᗮ = LinearMap.ker (psdOp μ r).toLinearMap := by
  ext w; rw [Submodule.mem_orthogonal, LinearMap.mem_ker]; constructor
  · intro hw
    have horth : psdOp μ r w ∈ (⨆ c : ℝ, Module.End.eigenspace (psdOp μ r).toLinearMap c)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]; intro c; rw [Submodule.mem_orthogonal]; intro u hu
      have hsym : ⟪u, psdOp μ r w⟫_ℝ = ⟪psdOp μ r u, w⟫_ℝ := (psdOp_isSymmetric μ r u w).symm
      rw [hsym, show psdOp μ r u = c • u from Module.End.mem_eigenspace_iff.1 hu, real_inner_smul_left]
      by_cases hu0 : u = 0; · rw [hu0, inner_zero_left, mul_zero]
      by_cases hc0 : c = 0; · rw [hc0, zero_mul]
      have hcEig : Module.End.HasEigenvalue (psdOp μ r).toLinearMap c := Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, hu0⟩
      have hcpos : 0 < c := lt_of_le_of_ne (eigenvalue_nonneg_of_nonneg hcEig (psdOp_nonneg μ r)) (Ne.symm hc0); let b := posEigBasis μ r ⟨c, hcpos, hcEig⟩
      have hcoe : u = ∑ k, ⟪b k, (⟨u, hu⟩ : Module.End.eigenspace (psdOp μ r).toLinearMap c)⟫_ℝ • rawVec μ r ⟨⟨c, hcpos, hcEig⟩, k⟩ := by
        have h := congrArg (Module.End.eigenspace (psdOp μ r).toLinearMap c).subtype (b.sum_repr' ⟨u, hu⟩); rw [map_sum] at h; simp_rw [map_smul] at h; exact h.symm
      rw [hw u (by rw [hcoe]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨c, hcpos, hcEig⟩, k⟩, rfl⟩)), mul_zero]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (psdOp_isCompact μ r) (psdOp_isSymmetric μ r)] at horth; exact (Submodule.mem_bot ℝ).1 horth
  · intro hw u hu
    refine Submodule.span_induction (by
      rintro _ ⟨α, rfl⟩; have h0 : α.1.1 * ⟪rawVec μ r α, w⟫_ℝ = 0 := by rw [← real_inner_smul_left, ← psdOp_rawVec, show ⟪psdOp μ r (rawVec μ r α), w⟫_ℝ = ⟪rawVec μ r α, psdOp μ r w⟫_ℝ from psdOp_isSymmetric μ r _ _, show psdOp μ r w = 0 from hw, inner_zero_right]
      exact (mul_eq_zero.1 h0).resolve_left α.1.2.1.ne') (inner_zero_left _) (fun _ _ _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hu

theorem kernel_parseval_inner (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) (u v : Lp ℝ 2 μ) (hu : u ∈ (LinearMap.ker (psdOp μ r).toLinearMap)ᗮ) :
    HasSum (fun i => ⟪u, eigVec μ r hpos i⟫_ℝ * ⟪eigVec μ r hpos i, v⟫_ℝ) ⟪u, v⟫_ℝ := by
  let K := LinearMap.ker (psdOp μ r).toLinearMap; let U := Kᗮ; have : CompleteSpace U := K.isClosed_orthogonal.completeSpace_coe
  have hmem : ∀ α : EigIdx μ r, rawVec μ r α ∈ U := fun α => by change rawVec μ r α ∈ (LinearMap.ker (psdOp μ r).toLinearMap)ᗮ; rw [← span_rawVec_orth_eq_ker μ r]; exact Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span ⟨α, rfl⟩)
  let eU : EigIdx μ r → U := fun α => ⟨rawVec μ r α, hmem α⟩; have heU : Orthonormal ℝ eU := ⟨fun α => (rawVec_orthonormal μ r).1 α, fun α β h => (rawVec_orthonormal μ r).2 h⟩
  have hbot : (Submodule.span ℝ (Set.range eU))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; apply Subtype.ext
    have hxK : (x : Lp ℝ 2 μ) ∈ K := by
      dsimp only [K]; rw [← span_rawVec_orth_eq_ker μ r, Submodule.mem_orthogonal]; intro z hz
      refine Submodule.span_induction (by rintro _ ⟨α, rfl⟩; exact (Submodule.coe_inner U (eU α) x).symm.trans (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (show eU α ∈ Set.range eU from ⟨α, rfl⟩)) hx)) (inner_zero_left _) (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero]) (fun c _ _ h1 => by rw [real_inner_smul_left, h1, mul_zero]) hz
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hxK x.2)
  let b : HilbertBasis (EigIdx μ r) ℝ U := HilbertBasis.mkOfOrthogonalEqBot heU hbot
  have hsum_raw : HasSum (fun α : EigIdx μ r => ⟪u, rawVec μ r α⟫_ℝ * ⟪rawVec μ r α, v⟫_ℝ) ⟪u, v⟫_ℝ := by
    have h := b.hasSum_inner_mul_inner ⟨u, hu⟩ (U.orthogonalProjectionOnto v); have hb : ∀ α, (b α : Lp ℝ 2 μ) = rawVec μ r α := fun α => congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot heU hbot) α)
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨u, hu⟩ : U) v] at h
    rwa [show (fun α => ⟪(⟨u, hu⟩ : U), b α⟫_ℝ * ⟪b α, U.orthogonalProjectionOnto v⟫_ℝ) = (fun α => ⟪u, rawVec μ r α⟫_ℝ * ⟪rawVec μ r α, v⟫_ℝ) from funext fun α => by rw [Submodule.coe_inner U, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b α) v, hb α]] at h
  choose φ hφ using greedyPick_surj (w := fun α : EigIdx μ r => α.1.1) (fun α => α.1.2.1) (fun _ hε => rawVec_level_finite μ r hε)
  have hφ_inj : Function.Injective φ := fun α β h => Option.some.inj (by rw [← hφ α, h, hφ β])
  refine (Function.Injective.hasSum_iff hφ_inj (f := fun i => ⟪u, eigVec μ r hpos i⟫_ℝ * ⟪eigVec μ r hpos i, v⟫_ℝ) ?_).1 ?_
  · intro i hi; cases h : eigPick μ r i with
    | none => change ⟪u, (eigPick μ r i).elim 0 (rawVec μ r)⟫_ℝ * ⟪(eigPick μ r i).elim 0 (rawVec μ r), v⟫_ℝ = 0; rw [h]; dsimp only [Option.elim]; rw [inner_zero_right, zero_mul]
    | some α => exact False.elim (hi ⟨α, greedyPick_inj _ _ (hφ α) h⟩)
  · rwa [show ((fun i => ⟪u, eigVec μ r hpos i⟫_ℝ * ⟪eigVec μ r hpos i, v⟫_ℝ) ∘ φ) = fun α => ⟪u, rawVec μ r α⟫_ℝ * ⟪rawVec μ r α, v⟫_ℝ from funext fun α => by change ⟪u, (eigPick μ r (φ α)).elim 0 (rawVec μ r)⟫_ℝ * ⟪(eigPick μ r (φ α)).elim 0 (rawVec μ r), v⟫_ℝ = _; rw [show eigPick μ r (φ α) = some α from hφ α]; rfl]

omit [T2Space Ω] in
private lemma kernelGram_symm (r : C(Ω × Ω, ℝ)) (x y : Ω) : kernelGram μ r (x, y) = kernelGram μ r (y, x) := by simp only [kernelGram_apply]; congr 1; ext z; ring
private lemma clm_pow_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) {v : E} {c : ℝ} (hv : T v = c • v) (k : ℕ) : (T ^ k) v = c ^ k • v := by induction k with | zero => simp | succ k ih => rw [pow_succ T k, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_smul, ih, smul_smul, ← pow_succ']

theorem iteratedKernelTrace_eq_Z [Measure.IsOpenPosMeasure μ] (r : C(Ω × Ω, ℝ)) (hpos : 0 < ∫ x, ∫ y, kernelGram μ r (x, y) ∂μ ∂μ) {n : ℕ} (hn : 2 ≤ n) :
    iteratedKernelTrace μ (kernelGram μ r) n = (specOfKernel μ r hpos).Z n := by
  set K := kernelGram μ r; set s := specOfKernel μ r hpos
  have htoLp_eig : ∀ i, ContinuousMap.toLp 2 μ ℝ (eigFun μ r hpos i) = eigVec μ r hpos i := fun i => Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (eigFun μ r hpos i)).trans (eigFun_ae_eq μ r hpos i))
  have hpow_pt : ∀ (m i : ℕ) (x : Ω), ∫ y, kernelPow μ K m (x, y) * eigVec μ r hpos i y ∂μ = s.lam i ^ (m + 1) * eigFun μ r hpos i x := fun m i x => by
    have hEq : ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ (kernelPow μ K m) (eigVec μ r hpos i)) = ContinuousMap.toLp 2 μ ℝ (s.lam i ^ (m + 1) • eigFun μ r hpos i) := by
      rw [← integralKernelCLM_eq_toLp, integralKernelCLM_kernelPow, ← psdOp_eq_integralKernelCLM, clm_pow_eigenvector (psdOp μ r) (psdOp_eigVec μ r hpos i), map_smul, htoLp_eig]
    have hpt0 := congrArg (fun f : C(Ω, ℝ) => f x) ((ContinuousMap.toLp_inj μ).mp hEq); rw [integralKernelCont_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt0; exact hpt0
  have hpt : ∀ x : Ω, kernelPow μ K (n - 1) (x, x) = ∑' i, s.lam i ^ n * (eigFun μ r hpos i x) ^ 2 := fun x => by
    let u : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (K.curry x); let v : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ ((kernelPow μ K (n - 2)).curry x)
    have hu : u ∈ (LinearMap.ker (psdOp μ r).toLinearMap)ᗮ := by rw [Submodule.mem_orthogonal]; intro w hw; dsimp only [u]; rw [real_inner_comm, inner_toLp_left]; exact kernelSlice_mem_ker_orth μ r (LinearMap.mem_ker.1 hw) x
    have huv : kernelPow μ K (n - 1) (x, x) = ⟪u, v⟫_ℝ := by
      rw [show n - 1 = (n - 2) + 1 by omega, kernelPow_succ, kernelComp_apply]; dsimp only [u, v]
      rw [MeasureTheory.ContinuousMap.inner_toLp]; congr 1; ext y; rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply, conj_trivial, kernelGram_symm μ r y x]
    rw [huv, ← (kernel_parseval_inner μ r hpos u v hu).tsum_eq]; congr 1; ext i
    have h1 : ⟪u, eigVec μ r hpos i⟫_ℝ = s.lam i * eigFun μ r hpos i x := by dsimp only [u]; rw [inner_toLp_left]; have h0 := hpow_pt 0 i x; rw [kernelPow_zero, zero_add, pow_one] at h0; exact h0
    have h2 : ⟪eigVec μ r hpos i, v⟫_ℝ = s.lam i ^ (n - 1) * eigFun μ r hpos i x := by dsimp only [v]; rw [real_inner_comm, inner_toLp_left, show n - 1 = (n - 2) + 1 by omega]; exact hpow_pt (n - 2) i x
    rw [h1, h2]; have hpow : s.lam i * s.lam i ^ (n - 1) = s.lam i ^ n := by rw [← pow_succ', show (n - 1) + 1 = n by omega]
    calc s.lam i * eigFun μ r hpos i x * (s.lam i ^ (n - 1) * eigFun μ r hpos i x) = (s.lam i * s.lam i ^ (n - 1)) * (eigFun μ r hpos i x) ^ 2 := by ring
      _ = s.lam i ^ n * (eigFun μ r hpos i x) ^ 2 := by rw [hpow]
  have hF_int : ∀ i : ℕ, Integrable (fun x => s.lam i ^ n * (eigFun μ r hpos i x) ^ 2) μ := fun i => continuous_integrable' μ (continuous_const.mul ((eigFun μ r hpos i).continuous.pow 2))
  have hF_eval : ∀ i : ℕ, ∫ x, s.lam i ^ n * (eigFun μ r hpos i x) ^ 2 ∂μ = s.lam i ^ n := fun i => by
    rw [integral_const_mul]; have hsq : ∫ x, (eigFun μ r hpos i x) ^ 2 ∂μ = if 0 < s.lam i then 1 else 0 := by
      simp_rw [sq]; rw [eigFun_integral_mul μ r hpos i i]; by_cases hlam : 0 < s.lam i <;> [rw [if_pos ⟨rfl, hlam⟩, if_pos hlam]; rw [if_neg fun h => hlam h.2, if_neg hlam]]
    rw [hsq]; split_ifs with hlam <;> [rw [mul_one]; rw [le_antisymm (not_lt.1 hlam) (s.lam_nonneg i), zero_pow (by omega), mul_zero]]
  have hF_norm : ∀ i : ℕ, ∫ x, ‖s.lam i ^ n * (eigFun μ r hpos i x) ^ 2‖ ∂μ = s.lam i ^ n := fun i => by
    simp_rw [show ∀ x, ‖s.lam i ^ n * (eigFun μ r hpos i x) ^ 2‖ = s.lam i ^ n * (eigFun μ r hpos i x) ^ 2 from fun x => Real.norm_of_nonneg (mul_nonneg (pow_nonneg (s.lam_nonneg i) n) (sq_nonneg _))]; exact hF_eval i
  have hsum_int := integral_tsum_of_summable_integral_norm hF_int (by simp_rw [hF_norm]; exact s.summable_pow (by omega))
  calc iteratedKernelTrace μ K n = ∫ x, ∑' i, s.lam i ^ n * (eigFun μ r hpos i x) ^ 2 ∂μ := by unfold iteratedKernelTrace; simp_rw [hpt]
    _ = ∑' i, ∫ x, s.lam i ^ n * (eigFun μ r hpos i x) ^ 2 ∂μ := hsum_int.symm
    _ = s.Z n := by simp_rw [hF_eval]; rfl
end T2
end IteratedKernel
end YMCentre.Spectral
