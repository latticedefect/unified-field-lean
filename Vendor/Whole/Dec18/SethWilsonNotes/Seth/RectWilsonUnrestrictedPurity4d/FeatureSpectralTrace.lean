import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.FeatureKernelOp
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.CoupledPurityDoubling4d.CoupledPurityDoubling4D
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Multiplicity-Exact Spectrum and Iterated Trace for Continuous Feature Kernels
Constructs `specOfFeature : PosSpectrum` (exact multiplicities, zero gap presupposed) and proves
`fIteratedTrace μ K n = (specOfFeature μ fd hpos).Z n` for all `n ≥ 2` without character expansion. -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace YMCentre.Unrestricted

open YMCentre.Spectral (integralKernelCont integralKernelCont_apply integralKernelCLM
  integralKernelCLM_apply_ae integralKernelCLM_isCompact)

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
section SpectralTrace
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
private abbrev PosEigValF {K : C(Ω × Ω, ℝ)} (_fd : FeatureData K) := {c : ℝ // 0 < c ∧ Module.End.HasEigenvalue (integralKernelCLM μ K).toLinearMap c}
private abbrev EigIdxF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) := Σ c : PosEigValF μ fd, Fin (Module.finrank ℝ (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c.1))
private def posEigBasisF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (c : PosEigValF μ fd) : OrthonormalBasis (Fin (Module.finrank ℝ (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c.1))) ℝ (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c.1) :=
  letI : FiniteDimensional ℝ (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c.1) := ContinuousLinearMap.finite_dimensional_eigenspace (integralKernelCLM_isCompact μ K) c.1 c.2.1.ne'
  stdOrthonormalBasis ℝ (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c.1)
private def rawVecF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (α : EigIdxF μ fd) : Lp ℝ 2 μ := (posEigBasisF μ fd α.1 α.2 : Lp ℝ 2 μ)
private lemma op_rawVecF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (α : EigIdxF μ fd) : integralKernelCLM μ K (rawVecF μ fd α) = α.1.1 • rawVecF μ fd α := Module.End.mem_eigenspace_iff.1 (posEigBasisF μ fd α.1 α.2).2
private lemma rawVecF_orthonormal {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) : Orthonormal ℝ (rawVecF μ fd) :=
  ⟨fun α => (Submodule.norm_coe _).trans ((posEigBasisF μ fd α.1).orthonormal.1 α.2), fun ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ hne => by
    by_cases hc : c₁ = c₂
    · subst hc; exact (Submodule.coe_inner _ _ _).symm.trans ((posEigBasisF μ fd c₁).orthonormal.2 fun h => hne (by subst h; rfl))
    · exact (fd.op_isSymmetric μ).orthogonalFamily_eigenspaces (fun h => hc (Subtype.ext h)) (posEigBasisF μ fd c₁ i₁) (posEigBasisF μ fd c₂ i₂)⟩
private lemma rawVecF_sum_le {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (s : Finset (EigIdxF μ fd)) : ∑ α ∈ s, α.1.1 ≤ ∑' n, ‖fd.ψ n‖ ^ 2 := by
  rw [← Finset.sum_coe_sort]
  exact FeatureData.op_bessel_eigenvalue_sum_le μ fd (e := fun α : s => rawVecF μ fd α.1) (lam := fun α : s => α.1.1)
    ⟨fun α => (rawVecF_orthonormal μ fd).1 α.1, fun α β h => (rawVecF_orthonormal μ fd).2 fun h' => h (Subtype.ext h')⟩ fun α => op_rawVecF μ fd α.1
private lemma rawVecF_level_finite {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) {ε : ℝ} (hε : 0 < ε) : {α : EigIdxF μ fd | ε ≤ α.1.1}.Finite := by
  by_contra hinf; obtain ⟨N, hN⟩ := exists_nat_gt ((∑' n, ‖fd.ψ n‖ ^ 2) / ε); obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  exact not_lt.2 ((le_div_iff₀ hε).2 ((by rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun α hα => hs hα : (N : ℝ) * ε ≤ ∑ α ∈ s, α.1.1).trans (rawVecF_sum_le μ fd s))) hN
private lemma eigIdxF_nonempty {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) : Nonempty (EigIdxF μ fd) := by
  let c1 : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (1 : C(Ω, ℝ))
  have h11 : ⟪c1, integralKernelCLM μ K c1⟫_ℝ = ∫ x, ∫ y, K (x, y) ∂μ ∂μ := by
    change ⟪ContinuousMap.toLp 2 μ ℝ (1 : C(Ω, ℝ)), integralKernelCLM μ K c1⟫_ℝ = _; rw [inner_toLp_left]
    refine integral_congr_ae ((integralKernelCLM_apply_ae μ K c1).mono fun x hx => ?_); dsimp only; rw [ContinuousMap.one_apply, one_mul, hx]
    refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (1 : C(Ω, ℝ))).mono fun y hy => ?_); dsimp only; rw [hy, ContinuousMap.one_apply, mul_one]
  have hne : integralKernelCLM μ K ≠ 0 := fun h0 => by rw [h0, zero_apply, inner_zero_right] at h11; linarith
  have hex : ∃ c : ℝ, Module.End.HasEigenvalue (integralKernelCLM μ K).toLinearMap c ∧ c ≠ 0 := by
    by_contra hall; push Not at hall; exact hne ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero (integralKernelCLM_isCompact μ K) (fd.op_isSymmetric μ)).1 hall)
  obtain ⟨c, hc, hc0⟩ := hex; have hcpos : 0 < c := lt_of_le_of_ne (eigenvalue_nonneg_of_nonneg hc (fd.op_nonneg μ)) (Ne.symm hc0)
  let : FiniteDimensional ℝ (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c) := ContinuousLinearMap.finite_dimensional_eigenspace (integralKernelCLM_isCompact μ K) c hcpos.ne'
  obtain ⟨v, hv1, hv2⟩ := hc.exists_hasEigenvector; have : Nontrivial (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c) := ⟨⟨⟨v, hv1⟩, 0, fun h => hv2 (congrArg Subtype.val h)⟩⟩
  exact ⟨⟨⟨c, hcpos, hc⟩, ⟨0, Module.finrank_pos⟩⟩⟩
private def eigPickF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (i : ℕ) : Option (EigIdxF μ fd) := greedyPick (w := fun α : EigIdxF μ fd => α.1.1) (fun α => α.1.2.1) (fun _ hε => rawVecF_level_finite μ fd hε) i

/-- Multiplicity-exact antitone positive spectrum of `integralKernelCLM μ K` from feature data. -/
def specOfFeature {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) : YMCentre.IR.CoupledPurityDoubling4D.PosSpectrum :=
  { lam := greedyVal (w := fun α : EigIdxF μ fd => α.1.1) (fun α => α.1.2.1) (fun _ hε => rawVecF_level_finite μ fd hε)
    lam_nonneg := greedyVal_nonneg _ _, lam_antitone := greedyVal_antitone _ _
    lam0_pos := greedyVal_zero_pos _ _ (eigIdxF_nonempty μ fd hpos), summable_lam := greedyVal_summable _ _ (rawVecF_sum_le μ fd) }
/-- Orthonormal enumerated eigenvectors of `integralKernelCLM μ K` (`0` when `lam i = 0`). -/
def eigVecF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (_hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (i : ℕ) : Lp ℝ 2 μ := (eigPickF μ fd i).elim 0 (rawVecF μ fd)
/-- Continuous pointwise representatives of `eigVecF μ fd hpos i`. -/
def eigFunF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (i : ℕ) : C(Ω, ℝ) :=
  if 0 < (specOfFeature μ fd hpos).lam i then ((specOfFeature μ fd hpos).lam i)⁻¹ • integralKernelCont μ K (eigVecF μ fd hpos i) else 0

theorem op_eigVecF {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (i : ℕ) :
    integralKernelCLM μ K (eigVecF μ fd hpos i) = (specOfFeature μ fd hpos).lam i • eigVecF μ fd hpos i := by
  change integralKernelCLM μ K ((eigPickF μ fd i).elim 0 (rawVecF μ fd)) =
    ((eigPickF μ fd i).elim 0 fun α => α.1.1) • (eigPickF μ fd i).elim 0 (rawVecF μ fd)
  cases eigPickF μ fd i with | none => simp | some α => exact op_rawVecF μ fd α

theorem eigVecF_inner {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (i j : ℕ) :
    ⟪eigVecF μ fd hpos i, eigVecF μ fd hpos j⟫_ℝ = if i = j ∧ 0 < (specOfFeature μ fd hpos).lam i then 1 else 0 := by
  change ⟪(eigPickF μ fd i).elim 0 (rawVecF μ fd), (eigPickF μ fd j).elim 0 (rawVecF μ fd)⟫_ℝ =
    if i = j ∧ 0 < (eigPickF μ fd i).elim 0 fun α => α.1.1 then 1 else 0
  cases hi : eigPickF μ fd i with
  | none => simp
  | some α => cases hj : eigPickF μ fd j with
    | none => rw [if_neg fun h => by rw [h.1, hj] at hi; cases hi]; simp
    | some β =>
      by_cases hij : i = j
      · subst hij; rw [hi] at hj; cases hj; rw [if_pos ⟨rfl, α.1.2.1⟩]; dsimp only [Option.elim]; rw [real_inner_self_eq_norm_sq, (rawVecF_orthonormal μ fd).1 α, one_pow]
      · rw [if_neg fun h => hij h.1]; dsimp only [Option.elim]; exact (rawVecF_orthonormal μ fd).2 fun h => hij (greedyPick_inj _ _ hi (by rw [h]; exact hj))

theorem eigFunF_ae_eq {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (i : ℕ) :
    (eigFunF μ fd hpos i : Ω → ℝ) =ᵐ[μ] eigVecF μ fd hpos i := by
  unfold eigFunF; split_ifs with h
  · have h1 := op_eigVecF μ fd hpos i
    have h2 := integralKernelCLM_apply_ae μ K (eigVecF μ fd hpos i)
    have h3 := Lp.coeFn_smul ((specOfFeature μ fd hpos).lam i) (eigVecF μ fd hpos i)
    filter_upwards [h2, h3] with x hx2 hx3
    rw [ContinuousMap.smul_apply, smul_eq_mul, integralKernelCont_apply, ← hx2, h1, hx3, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ h.ne']
  · have hnone : eigPickF μ fd i = none := by
      cases h' : eigPickF μ fd i with
      | none => rfl
      | some α => exact False.elim (h (by change 0 < (eigPickF μ fd i).elim 0 fun a => a.1.1; rw [h']; exact α.1.2.1))
    rw [show eigVecF μ fd hpos i = 0 by unfold eigVecF; rw [hnone]; rfl]; exact (Lp.coeFn_zero ℝ 2 μ).symm

theorem eigFunF_integral_mul {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) (i j : ℕ) :
    ∫ x, eigFunF μ fd hpos i x * eigFunF μ fd hpos j x ∂μ = if i = j ∧ 0 < (specOfFeature μ fd hpos).lam i then 1 else 0 := by
  rw [← eigVecF_inner μ fd hpos i j, L2.inner_def]
  refine integral_congr_ae ((eigFunF_ae_eq μ fd hpos i).mp ((eigFunF_ae_eq μ fd hpos j).mono fun x hxj hxi => ?_))
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hxi, hxj, mul_comm]

private lemma span_rawVecF_orth_eq_ker {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) :
    (Submodule.span ℝ (Set.range (rawVecF μ fd)))ᗮ = LinearMap.ker (integralKernelCLM μ K).toLinearMap := by
  ext w; rw [Submodule.mem_orthogonal, LinearMap.mem_ker]; constructor
  · intro hw
    have horth : integralKernelCLM μ K w ∈ (⨆ c : ℝ, Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]; intro c; rw [Submodule.mem_orthogonal]; intro u hu
      have hsym : ⟪u, integralKernelCLM μ K w⟫_ℝ = ⟪integralKernelCLM μ K u, w⟫_ℝ := (fd.op_isSymmetric μ u w).symm
      rw [hsym, show integralKernelCLM μ K u = c • u from Module.End.mem_eigenspace_iff.1 hu, real_inner_smul_left]
      by_cases hu0 : u = 0; · rw [hu0, inner_zero_left, mul_zero]
      by_cases hc0 : c = 0; · rw [hc0, zero_mul]
      have hcEig : Module.End.HasEigenvalue (integralKernelCLM μ K).toLinearMap c := Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, hu0⟩
      have hcpos : 0 < c := lt_of_le_of_ne (eigenvalue_nonneg_of_nonneg hcEig (fd.op_nonneg μ)) (Ne.symm hc0); let b := posEigBasisF μ fd ⟨c, hcpos, hcEig⟩
      have hcoe : u = ∑ k, ⟪b k, (⟨u, hu⟩ : Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c)⟫_ℝ • rawVecF μ fd ⟨⟨c, hcpos, hcEig⟩, k⟩ := by
        have h := congrArg (Module.End.eigenspace (integralKernelCLM μ K).toLinearMap c).subtype (b.sum_repr' ⟨u, hu⟩); rw [map_sum] at h; simp_rw [map_smul] at h; exact h.symm
      rw [hw u (by rw [hcoe]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨c, hcpos, hcEig⟩, k⟩, rfl⟩)), mul_zero]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (integralKernelCLM_isCompact μ K) (fd.op_isSymmetric μ)] at horth; exact (Submodule.mem_bot ℝ).1 horth
  · intro hw u hu
    refine Submodule.span_induction (by
      rintro _ ⟨α, rfl⟩; have h0 : α.1.1 * ⟪rawVecF μ fd α, w⟫_ℝ = 0 := by rw [← real_inner_smul_left, ← op_rawVecF, show ⟪integralKernelCLM μ K (rawVecF μ fd α), w⟫_ℝ = ⟪rawVecF μ fd α, integralKernelCLM μ K w⟫_ℝ from fd.op_isSymmetric μ _ _, show integralKernelCLM μ K w = 0 from hw, inner_zero_right]
      exact (mul_eq_zero.1 h0).resolve_left α.1.2.1.ne') (inner_zero_left _) (fun _ _ _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hu

theorem feature_parseval_inner {K : C(Ω × Ω, ℝ)} (fd : FeatureData K) (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ)
    (u v : Lp ℝ 2 μ) (hu : u ∈ (LinearMap.ker (integralKernelCLM μ K).toLinearMap)ᗮ) :
    HasSum (fun i => ⟪u, eigVecF μ fd hpos i⟫_ℝ * ⟪eigVecF μ fd hpos i, v⟫_ℝ) ⟪u, v⟫_ℝ := by
  let Ker := LinearMap.ker (integralKernelCLM μ K).toLinearMap; let U := Kerᗮ; have : CompleteSpace U := Ker.isClosed_orthogonal.completeSpace_coe
  have hmem : ∀ α : EigIdxF μ fd, rawVecF μ fd α ∈ U := fun α => by change rawVecF μ fd α ∈ (LinearMap.ker (integralKernelCLM μ K).toLinearMap)ᗮ; rw [← span_rawVecF_orth_eq_ker μ fd]; exact Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span ⟨α, rfl⟩)
  let eU : EigIdxF μ fd → U := fun α => ⟨rawVecF μ fd α, hmem α⟩; have heU : Orthonormal ℝ eU := ⟨fun α => (rawVecF_orthonormal μ fd).1 α, fun α β h => (rawVecF_orthonormal μ fd).2 h⟩
  have hbot : (Submodule.span ℝ (Set.range eU))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; apply Subtype.ext
    have hxK : (x : Lp ℝ 2 μ) ∈ Ker := by
      dsimp only [Ker]; rw [← span_rawVecF_orth_eq_ker μ fd, Submodule.mem_orthogonal]; intro z hz
      refine Submodule.span_induction (by rintro _ ⟨α, rfl⟩; exact (Submodule.coe_inner U (eU α) x).symm.trans (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (show eU α ∈ Set.range eU from ⟨α, rfl⟩)) hx)) (inner_zero_left _) (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero]) (fun c _ _ h1 => by rw [real_inner_smul_left, h1, mul_zero]) hz
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hxK x.2)
  let b : HilbertBasis (EigIdxF μ fd) ℝ U := HilbertBasis.mkOfOrthogonalEqBot heU hbot
  have hsum_raw : HasSum (fun α : EigIdxF μ fd => ⟪u, rawVecF μ fd α⟫_ℝ * ⟪rawVecF μ fd α, v⟫_ℝ) ⟪u, v⟫_ℝ := by
    have h := b.hasSum_inner_mul_inner ⟨u, hu⟩ (U.orthogonalProjectionOnto v); have hb : ∀ α, (b α : Lp ℝ 2 μ) = rawVecF μ fd α := fun α => congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot heU hbot) α)
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨u, hu⟩ : U) v] at h
    rwa [show (fun α => ⟪(⟨u, hu⟩ : U), b α⟫_ℝ * ⟪b α, U.orthogonalProjectionOnto v⟫_ℝ) = (fun α => ⟪u, rawVecF μ fd α⟫_ℝ * ⟪rawVecF μ fd α, v⟫_ℝ) from funext fun α => by rw [Submodule.coe_inner U, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b α) v, hb α]] at h
  choose φ hφ using greedyPick_surj (w := fun α : EigIdxF μ fd => α.1.1) (fun α => α.1.2.1) (fun _ hε => rawVecF_level_finite μ fd hε)
  have hφ_inj : Function.Injective φ := fun α β h => Option.some.inj (by rw [← hφ α, h, hφ β])
  refine (Function.Injective.hasSum_iff hφ_inj (f := fun i => ⟪u, eigVecF μ fd hpos i⟫_ℝ * ⟪eigVecF μ fd hpos i, v⟫_ℝ) ?_).1 ?_
  · intro i hi; cases h : eigPickF μ fd i with
    | none => change ⟪u, (eigPickF μ fd i).elim 0 (rawVecF μ fd)⟫_ℝ * ⟪(eigPickF μ fd i).elim 0 (rawVecF μ fd), v⟫_ℝ = 0; rw [h]; dsimp only [Option.elim]; rw [inner_zero_right, zero_mul]
    | some α => exact False.elim (hi ⟨α, greedyPick_inj _ _ (hφ α) h⟩)
  · rwa [show ((fun i => ⟪u, eigVecF μ fd hpos i⟫_ℝ * ⟪eigVecF μ fd hpos i, v⟫_ℝ) ∘ φ) = fun α => ⟪u, rawVecF μ fd α⟫_ℝ * ⟪rawVecF μ fd α, v⟫_ℝ from funext fun α => by change ⟪u, (eigPickF μ fd (φ α)).elim 0 (rawVecF μ fd)⟫_ℝ * ⟪(eigPickF μ fd (φ α)).elim 0 (rawVecF μ fd), v⟫_ℝ = _; rw [show eigPickF μ fd (φ α) = some α from hφ α]; rfl]

private lemma clm_pow_eigenvectorF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {v : E} {c : ℝ} (hv : T v = c • v) (k : ℕ) : (T ^ k) v = c ^ k • v := by
  induction k with | zero => simp | succ k ih => rw [pow_succ T k, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_smul, ih, smul_smul, ← pow_succ']

theorem fIteratedTrace_eq_Z [Measure.IsOpenPosMeasure μ] {K : C(Ω × Ω, ℝ)} (fd : FeatureData K)
    (hpos : 0 < ∫ x, ∫ y, K (x, y) ∂μ ∂μ) {n : ℕ} (hn : 2 ≤ n) :
    fIteratedTrace μ K n = (specOfFeature μ fd hpos).Z n := by
  set s := specOfFeature μ fd hpos
  have htoLp_eig : ∀ i, ContinuousMap.toLp 2 μ ℝ (eigFunF μ fd hpos i) = eigVecF μ fd hpos i := fun i =>
    Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (eigFunF μ fd hpos i)).trans (eigFunF_ae_eq μ fd hpos i))
  have hpow_pt : ∀ (m i : ℕ) (x : Ω), ∫ y, fKernelPow μ K m (x, y) * eigVecF μ fd hpos i y ∂μ = s.lam i ^ (m + 1) * eigFunF μ fd hpos i x := fun m i x => by
    have hEq : ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ (fKernelPow μ K m) (eigVecF μ fd hpos i)) = ContinuousMap.toLp 2 μ ℝ (s.lam i ^ (m + 1) • eigFunF μ fd hpos i) := by
      rw [← integralKernelCLM_eq_toLp, integralKernelCLM_fKernelPow, clm_pow_eigenvectorF (integralKernelCLM μ K) (op_eigVecF μ fd hpos i), map_smul, htoLp_eig]
    have hpt0 := congrArg (fun f : C(Ω, ℝ) => f x) ((ContinuousMap.toLp_inj μ).mp hEq); rw [integralKernelCont_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt0; exact hpt0
  have hpt : ∀ x : Ω, fKernelPow μ K (n - 1) (x, x) = ∑' i, s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2 := fun x => by
    let u : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (K.curry x); let v : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ ((fKernelPow μ K (n - 2)).curry x)
    have huv : fKernelPow μ K (n - 1) (x, x) = ⟪u, v⟫_ℝ := by
      rw [show n - 1 = (n - 2) + 1 by omega, fKernelPow_succ, fKernelComp_apply]; dsimp only [u, v]
      rw [MeasureTheory.ContinuousMap.inner_toLp]; congr 1; ext y; rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply, conj_trivial, fd.symm y x]
    rw [huv, ← (feature_parseval_inner μ fd hpos u v (fd.slice_mem_ker_orth μ x)).tsum_eq]; congr 1; ext i
    have h1 : ⟪u, eigVecF μ fd hpos i⟫_ℝ = s.lam i * eigFunF μ fd hpos i x := by dsimp only [u]; rw [inner_toLp_left]; have h0 := hpow_pt 0 i x; rw [fKernelPow_zero, zero_add, pow_one] at h0; exact h0
    have h2 : ⟪eigVecF μ fd hpos i, v⟫_ℝ = s.lam i ^ (n - 1) * eigFunF μ fd hpos i x := by dsimp only [v]; rw [real_inner_comm, inner_toLp_left, show n - 1 = (n - 2) + 1 by omega]; exact hpow_pt (n - 2) i x
    rw [h1, h2]; have hpow : s.lam i * s.lam i ^ (n - 1) = s.lam i ^ n := by rw [← pow_succ', show (n - 1) + 1 = n by omega]
    calc s.lam i * eigFunF μ fd hpos i x * (s.lam i ^ (n - 1) * eigFunF μ fd hpos i x) = (s.lam i * s.lam i ^ (n - 1)) * (eigFunF μ fd hpos i x) ^ 2 := by ring
      _ = s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2 := by rw [hpow]
  have hF_int : ∀ i : ℕ, Integrable (fun x => s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2) μ := fun i => cont_int μ (continuous_const.mul ((eigFunF μ fd hpos i).continuous.pow 2))
  have hF_eval : ∀ i : ℕ, ∫ x, s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2 ∂μ = s.lam i ^ n := fun i => by
    rw [integral_const_mul]; have hsq : ∫ x, (eigFunF μ fd hpos i x) ^ 2 ∂μ = if 0 < s.lam i then 1 else 0 := by
      simp_rw [sq]; rw [eigFunF_integral_mul μ fd hpos i i]; by_cases hlam : 0 < s.lam i <;> [rw [if_pos ⟨rfl, hlam⟩, if_pos hlam]; rw [if_neg fun h => hlam h.2, if_neg hlam]]
    rw [hsq]; split_ifs with hlam <;> [rw [mul_one]; rw [le_antisymm (not_lt.1 hlam) (s.lam_nonneg i), zero_pow (by omega), mul_zero]]
  have hF_norm : ∀ i : ℕ, ∫ x, ‖s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2‖ ∂μ = s.lam i ^ n := fun i => by
    simp_rw [show ∀ x, ‖s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2‖ = s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2 from fun x => Real.norm_of_nonneg (mul_nonneg (pow_nonneg (s.lam_nonneg i) n) (sq_nonneg _))]; exact hF_eval i
  have hsum_int := integral_tsum_of_summable_integral_norm hF_int (by simp_rw [hF_norm]; exact s.summable_pow (by omega))
  calc fIteratedTrace μ K n = ∫ x, ∑' i, s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2 ∂μ := by unfold fIteratedTrace; simp_rw [hpt]
    _ = ∑' i, ∫ x, s.lam i ^ n * (eigFunF μ fd hpos i x) ^ 2 ∂μ := hsum_int.symm
    _ = s.Z n := by simp_rw [hF_eval]; rfl
end SpectralTrace
end YMCentre.Unrestricted
