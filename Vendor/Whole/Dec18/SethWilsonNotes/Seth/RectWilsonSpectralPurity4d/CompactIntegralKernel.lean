import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Compact Integral Kernel Operators & Positive Semidefinite Gram Operators
Module A of the 4D rectangular Wilson spectral realization packet (`YMCentre.Spectral`). -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace YMCentre.Spectral
/-- Transposed kernel `(x, y) ↦ r (y, x)`. -/
def flipKernel {Ω : Type*} [TopologicalSpace Ω] (r : C(Ω × Ω, ℝ)) : C(Ω × Ω, ℝ) := r.comp ⟨Prod.swap, continuous_swap⟩
@[simp] theorem flipKernel_apply {Ω : Type*} [TopologicalSpace Ω] (r : C(Ω × Ω, ℝ)) (p : Ω × Ω) : flipKernel r p = r (p.2, p.1) := rfl
@[simp] theorem flipKernel_flipKernel {Ω : Type*} [TopologicalSpace Ω] (r : C(Ω × Ω, ℝ)) : flipKernel (flipKernel r) = r := by ext ⟨_, _⟩; rfl
section IntegralKernel
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
private lemma continuous_integrable {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ := by
  let g : C(Ω, ℝ) := ⟨f, hf⟩
  exact (integrable_const ‖g‖).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm g z)
omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
private lemma integral_norm_le_norm (f : Lp ℝ 2 μ) : ∫ z, ‖f z‖ ∂μ ≤ ‖f‖ := by
  have h1 : Integrable (fun z => ‖f z‖) μ := ((Lp.memLp f).integrable one_le_two).norm
  have h2 : Integrable (fun z => ‖f z‖ ^ 2) μ := by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_sq
  have hsq : ∫ z, ‖f z‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, L2.inner_def]; exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [sq])
  let m : ℝ := ∫ z, ‖f z‖ ∂μ; have hm0 : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _; have hvar : 0 ≤ ∫ z, (‖f z‖ - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h1m : Integrable (fun z => (2 * m) * ‖f z‖) μ := h1.const_mul (2 * m); have hsub : Integrable (fun z => ‖f z‖ ^ 2 - (2 * m) * ‖f z‖) μ := h2.sub h1m
  have hexp : ∫ z, (‖f z‖ - m) ^ 2 ∂μ = ‖f‖ ^ 2 - m ^ 2 := by
    have heq : (fun z => (‖f z‖ - m) ^ 2) = fun z => (‖f z‖ ^ 2 - (2 * m) * ‖f z‖) + m ^ 2 := by ext z; ring
    rw [heq, integral_add hsub (integrable_const _), integral_sub h2 h1m, integral_const_mul, integral_const, probReal_univ, one_smul, hsq]; change ‖f‖ ^ 2 - 2 * m * m + m ^ 2 = ‖f‖ ^ 2 - m ^ 2; ring
  nlinarith [norm_nonneg f, hm0, hvar, hexp]
private lemma integrable_mul_lp (g : C(Ω, ℝ)) (f : Lp ℝ 2 μ) : Integrable (fun z => g z * f z) μ :=
  ((Lp.memLp f).integrable one_le_two).bdd_smul ‖g‖ g.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm g z)
private def intPairing (f : Lp ℝ 2 μ) : C(Ω, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ z, g z * f z ∂μ,
      map_add' := fun g₁ g₂ => by simp only [ContinuousMap.add_apply, add_mul]; exact integral_add (integrable_mul_lp μ g₁ f) (integrable_mul_lp μ g₂ f),
      map_smul' := fun c g => by simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]; exact integral_const_mul c _ } ‖f‖ fun g =>
    calc ‖∫ z, g z * f z ∂μ‖ ≤ ∫ z, ‖g z * f z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖g‖ * ‖f z‖ ∂μ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (((Lp.memLp f).integrable one_le_two).norm.const_mul ‖g‖)
          (Filter.Eventually.of_forall fun z => by dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g z) (norm_nonneg _))
      _ = ‖g‖ * ∫ z, ‖f z‖ ∂μ := integral_const_mul _ _
      _ ≤ ‖f‖ * ‖g‖ := (mul_le_mul_of_nonneg_left (integral_norm_le_norm μ f) (norm_nonneg g)).trans_eq (mul_comm _ _)
private lemma opNorm_intPairing_le (f : Lp ℝ 2 μ) : ‖intPairing μ f‖ ≤ ‖f‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
/-- Continuous pointwise integral transform `x ↦ ∫ z, r (x, z) * f z ∂μ`. -/
def integralKernelCont (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) : C(Ω, ℝ) := ⟨fun x => ∫ z, r (x, z) * f z ∂μ, (intPairing μ f).continuous.comp r.curry.continuous⟩
@[simp] theorem integralKernelCont_apply (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) (x : Ω) : integralKernelCont μ r f x = ∫ z, r (x, z) * f z ∂μ := rfl
private lemma norm_integralKernelCont_le (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) : ‖integralKernelCont μ r f‖ ≤ ‖r‖ * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg r) (norm_nonneg f))]; intro x
  have hcur : ‖r.curry x‖ ≤ ‖r‖ := (ContinuousMap.norm_le _ (norm_nonneg r)).2 fun z => ContinuousMap.norm_coe_le_norm r (x, z)
  exact ((ContinuousLinearMap.le_opNorm (intPairing μ f) (r.curry x)).trans (mul_le_mul_of_nonneg_right (opNorm_intPairing_le μ f) (norm_nonneg _))).trans
    ((mul_le_mul_of_nonneg_left hcur (norm_nonneg f)).trans_eq (mul_comm _ _))
private lemma toLp_norm_le_self (h : C(Ω, ℝ)) : ‖ContinuousMap.toLp 2 μ ℝ h‖ ≤ ‖h‖ := by
  have hle : ‖(ContinuousMap.toLp 2 μ ℝ : C(Ω, ℝ) →L[ℝ] Lp ℝ 2 μ)‖ ≤ 1 := by simpa [measureUnivNNReal] using ContinuousMap.toLp_norm_le (α := Ω) (E := ℝ) (p := 2) (𝕜 := ℝ) μ
  simpa using (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg h))
/-- Bounded integral operator `f ↦ (x ↦ ∫ z, r (x, z) * f z ∂μ)` on `L²(μ)`. -/
def integralKernelCLM (r : C(Ω × Ω, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r f),
      map_add' := fun f g => by
        rw [← map_add]; congr 1; ext x; simp only [integralKernelCont_apply, ContinuousMap.add_apply]
        rw [← integral_add (show Integrable (fun z => r (x, z) * f z) μ from integrable_mul_lp μ (r.curry x) f) (show Integrable (fun z => r (x, z) * g z) μ from integrable_mul_lp μ (r.curry x) g)]
        refine integral_congr_ae ((Lp.coeFn_add f g).mono fun z hz => ?_); dsimp only; rw [hz, Pi.add_apply, mul_add],
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext x; simp only [integralKernelCont_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [← integral_const_mul]; refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun z hz => ?_); dsimp only; rw [hz, Pi.smul_apply, smul_eq_mul]; ring }
    ‖r‖ fun f => (toLp_norm_le_self μ _).trans (norm_integralKernelCont_le μ r f)
theorem integralKernelCLM_apply_ae (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (integralKernelCLM μ r f : Ω → ℝ) x = ∫ z, r (x, z) * f z ∂μ := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (integralKernelCont μ r f)
theorem integralKernelCLM_opNorm_le (r : C(Ω × Ω, ℝ)) : ‖integralKernelCLM μ r‖ ≤ ‖r‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg r) _
private lemma integralKernelCLM_zero : integralKernelCLM μ (0 : C(Ω × Ω, ℝ)) = 0 := by
  ext1 f; change ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ 0 f) = 0; rw [← map_zero (ContinuousMap.toLp 2 μ ℝ)]; congr 1; ext x; simp
private lemma integralKernelCLM_add (r₁ r₂ : C(Ω × Ω, ℝ)) : integralKernelCLM μ (r₁ + r₂) = integralKernelCLM μ r₁ + integralKernelCLM μ r₂ := by
  ext1 f; change ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ (r₁ + r₂) f) = ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r₁ f) + ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r₂ f)
  rw [← map_add]; congr 1; ext x; simp only [integralKernelCont_apply, ContinuousMap.add_apply, add_mul]
  exact integral_add (show Integrable (fun z => r₁ (x, z) * f z) μ from integrable_mul_lp μ (r₁.curry x) f) (show Integrable (fun z => r₂ (x, z) * f z) μ from integrable_mul_lp μ (r₂.curry x) f)
private lemma integralKernelCLM_smul (c : ℝ) (r : C(Ω × Ω, ℝ)) : integralKernelCLM μ (c • r) = c • integralKernelCLM μ r := by
  ext1 f; change ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ (c • r) f) = c • ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ r f)
  rw [← map_smul]; congr 1; ext x; simp only [integralKernelCont_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _
private lemma integralKernelCLM_sub (r₁ r₂ : C(Ω × Ω, ℝ)) : integralKernelCLM μ (r₁ - r₂) = integralKernelCLM μ r₁ - integralKernelCLM μ r₂ :=
  calc integralKernelCLM μ (r₁ - r₂) = integralKernelCLM μ (r₁ + (-1 : ℝ) • r₂) := by rw [neg_one_smul, sub_eq_add_neg]
    _ = integralKernelCLM μ r₁ + (-1 : ℝ) • integralKernelCLM μ r₂ := by rw [integralKernelCLM_add, integralKernelCLM_smul]
    _ = integralKernelCLM μ r₁ - integralKernelCLM μ r₂ := by rw [neg_one_smul ℝ (integralKernelCLM μ r₂), ← sub_eq_add_neg]
private def prodFst (a : C(Ω, ℝ)) : C(Ω × Ω, ℝ) := a.comp ContinuousMap.fst
private def prodSnd (b : C(Ω, ℝ)) : C(Ω × Ω, ℝ) := b.comp ContinuousMap.snd
private def sepSub (Ω : Type*) [TopologicalSpace Ω] : Submodule ℝ C(Ω × Ω, ℝ) := Submodule.span ℝ { h | ∃ a b : C(Ω, ℝ), h = prodFst a * prodSnd b }
private def sepAlg (Ω : Type*) [TopologicalSpace Ω] : Subalgebra ℝ C(Ω × Ω, ℝ) where
  carrier := sepSub Ω; zero_mem' := (sepSub Ω).zero_mem; add_mem' := (sepSub Ω).add_mem
  one_mem' := Submodule.subset_span ⟨1, 1, by ext ⟨_, _⟩; simp [prodFst, prodSnd]⟩
  mul_mem' {f g} hf hg := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact (sepSub Ω).add_mem hu hv) (fun c _ _ hu => by rw [smul_mul_assoc]; exact (sepSub Ω).smul_mem c hu) hf
    rintro _ ⟨a₁, b₁, rfl⟩; refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact (sepSub Ω).add_mem hu hv) (fun c _ _ hu => by rw [mul_smul_comm]; exact (sepSub Ω).smul_mem c hu) hg
    rintro _ ⟨a₂, b₂, rfl⟩; exact Submodule.subset_span ⟨a₁ * a₂, b₁ * b₂, by ext ⟨_, _⟩; simp [prodFst, prodSnd]; ring⟩
  algebraMap_mem' c := by simpa [Algebra.algebraMap_eq_smul_one] using (sepSub Ω).smul_mem c (Submodule.subset_span ⟨1, 1, by ext ⟨_, _⟩; simp [prodFst, prodSnd]⟩)

section T2
variable [T2Space Ω]
omit [MeasurableSpace Ω] [BorelSpace Ω] in
private lemma sepAlg_separatesPoints : (sepAlg Ω).SeparatesPoints := by
  intro p q hpq
  have hsep1 : ∀ {x y : Ω}, x ≠ y → ∃ a : C(Ω, ℝ), a x ≠ a y := fun {x y} hxy => by
    obtain ⟨a, ha0, ha1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton (Set.disjoint_singleton.2 hxy); exact ⟨a, by rw [ha0 rfl, ha1 rfl]; exact zero_ne_one⟩
  by_cases h1 : p.1 ≠ q.1
  · obtain ⟨a, ha⟩ := hsep1 h1; exact ⟨⇑(prodFst a), ⟨prodFst a, Submodule.subset_span ⟨a, 1, by ext ⟨_, _⟩; simp [prodFst, prodSnd]⟩, rfl⟩, ha⟩
  · obtain ⟨b, hb⟩ := hsep1 (fun h => hpq (Prod.ext (not_ne_iff.1 h1) h)); exact ⟨⇑(prodSnd b), ⟨prodSnd b, Submodule.subset_span ⟨1, b, by ext ⟨_, _⟩; simp [prodFst, prodSnd]⟩, rfl⟩, hb⟩
omit [MeasurableSpace Ω] [BorelSpace Ω] in
private lemma exists_sepAlg_seq (r : C(Ω × Ω, ℝ)) : ∃ g : ℕ → C(Ω × Ω, ℝ), (∀ n, g n ∈ sepAlg Ω) ∧ ∀ n, ‖g n - r‖ < ((n : ℝ) + 1)⁻¹ := by
  have h : ∀ n : ℕ, ∃ g ∈ sepAlg Ω, ‖g - r‖ < ((n : ℝ) + 1)⁻¹ := fun n => by
    obtain ⟨⟨g, hg⟩, hlt⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints (sepAlg Ω) sepAlg_separatesPoints r ((n : ℝ) + 1)⁻¹ (by positivity); exact ⟨g, hg, hlt⟩
  choose g hg hgn using h; exact ⟨g, hg, hgn⟩
private lemma inv_nat_lt {ε : ℝ} {N n : ℕ} (hε : 0 < ε) (hN : ε⁻¹ < (N : ℝ)) (hn : N ≤ n) : ((n : ℝ) + 1)⁻¹ < ε := by
  rw [inv_lt_comm₀ (by positivity) hε]; exact hN.trans_le (by exact_mod_cast (Nat.le_succ N).trans (Nat.succ_le_succ hn))
private lemma continuousMap_prod_stronglyMeasurable (r : C(Ω × Ω, ℝ)) : StronglyMeasurable (r : Ω × Ω → ℝ) := by
  have hsm : ∀ {g : C(Ω × Ω, ℝ)}, g ∈ sepAlg Ω → StronglyMeasurable (g : Ω × Ω → ℝ) := fun {g} hg =>
    Submodule.span_induction (by rintro _ ⟨a, b, rfl⟩; exact (a.continuous.measurable.comp measurable_fst).stronglyMeasurable.mul (b.continuous.measurable.comp measurable_snd).stronglyMeasurable)
      stronglyMeasurable_const (fun _ _ _ _ hu hv => hu.add hv) (fun c _ _ hu => hu.const_smul c) hg
  obtain ⟨g, hg, hgn⟩ := exists_sepAlg_seq r; refine stronglyMeasurable_of_tendsto Filter.atTop (fun n => hsm (hg n)) (tendsto_pi_nhds.2 fun p => ?_)
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (ContinuousMap.norm_coe_le_norm (g n - r) p).trans_lt ((hgn n).trans (inv_nat_lt hε hN hn))⟩

theorem integralKernelCLM_isCompact (r : C(Ω × Ω, ℝ)) : IsCompactOperator (integralKernelCLM μ r) := by
  have hcomp : ∀ {g : C(Ω × Ω, ℝ)}, g ∈ sepAlg Ω → IsCompactOperator (integralKernelCLM μ g) := fun {g} hg => by
    refine Submodule.span_induction ?_ (by rw [integralKernelCLM_zero]; exact isCompactOperator_zero) (fun _ _ _ _ hu hv => by rw [integralKernelCLM_add]; exact hu.add hv) (fun c _ _ hu => by rw [integralKernelCLM_smul]; exact hu.smul c) hg
    rintro _ ⟨a, b, rfl⟩
    have hrank1 : integralKernelCLM μ (prodFst a * prodSnd b) = (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousMap.toLp 2 μ ℝ a)).comp (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ b)) := by
      ext1 f; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply]; apply Lp.ext
      have hinner : ⟪ContinuousMap.toLp 2 μ ℝ b, f⟫_ℝ = ∫ z, b z * f z ∂μ := by
        rw [L2.inner_def]; refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ b).mono fun z hz => ?_); dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]
      filter_upwards [integralKernelCLM_apply_ae μ (prodFst a * prodSnd b) f, Lp.coeFn_smul ⟪ContinuousMap.toLp 2 μ ℝ b, f⟫_ℝ (ContinuousMap.toLp 2 μ ℝ a), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ a] with x hx hsm ha
      rw [hx, hsm, Pi.smul_apply, smul_eq_mul, ha, hinner, ← integral_mul_const]; congr 1; ext z; simp [prodFst, prodSnd]; ring
    rw [hrank1]; exact (isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousMap.toLp 2 μ ℝ a))).comp_clm (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ b))
  obtain ⟨g, hg, hgn⟩ := exists_sepAlg_seq r; refine isCompactOperator_of_tendsto (l := Filter.atTop) ?_ (Filter.Eventually.of_forall fun n => hcomp (hg n))
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  exact ⟨N, fun n hn => by rw [dist_eq_norm, ← integralKernelCLM_sub]; exact (integralKernelCLM_opNorm_le μ (g n - r)).trans_lt ((hgn n).trans (inv_nat_lt hε hN hn))⟩

theorem integralKernelCLM_adjoint (r : C(Ω × Ω, ℝ)) (f g : Lp ℝ 2 μ) :
    ⟪f, integralKernelCLM μ r g⟫_ℝ = ⟪integralKernelCLM μ (flipKernel r) f, g⟫_ℝ := by
  have hint : Integrable (Function.uncurry fun x z => f x * (r (x, z) * g z)) (μ.prod μ) :=
    ((((Lp.memLp f).integrable one_le_two).norm.mul_prod ((Lp.memLp g).integrable one_le_two).norm).const_mul ‖r‖).mono'
      (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul ((continuousMap_prod_stronglyMeasurable r).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
      (Filter.Eventually.of_forall fun p => by
        change ‖f p.1 * (r p * g p.2)‖ ≤ ‖r‖ * (‖f p.1‖ * ‖g p.2‖); rw [norm_mul, norm_mul]
        exact (by ring : ‖f p.1‖ * (‖r p‖ * ‖g p.2‖) = ‖r p‖ * (‖f p.1‖ * ‖g p.2‖)).trans_le (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm r p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  have h1 : ⟪f, integralKernelCLM μ r g⟫_ℝ = ∫ x, ∫ z, f x * (r (x, z) * g z) ∂μ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ((integralKernelCLM_apply_ae μ r g).mono fun x hx => ?_)
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm (∫ z, r (x, z) * g z ∂μ) (f x)]; exact (integral_const_mul (f x) _).symm
  have h2 : ⟪integralKernelCLM μ (flipKernel r) f, g⟫_ℝ = ∫ z, ∫ x, f x * (r (x, z) * g z) ∂μ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ((integralKernelCLM_apply_ae μ (flipKernel r) f).mono fun z hz => ?_)
    simp only [RCLike.inner_apply, conj_trivial, hz]; rw [← integral_const_mul (g z)]; congr 1; ext x; rw [flipKernel_apply]; ring
  rw [h1, h2, integral_integral_swap hint]
end T2

private def intCLM : C(Ω, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun g => ∫ z, g z ∂μ, map_add' := fun g₁ g₂ => by simp only [ContinuousMap.add_apply]; exact integral_add (continuous_integrable μ g₁.continuous) (continuous_integrable μ g₂.continuous), map_smul' := fun c g => by simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul c _ } 1 fun g => by
      rw [one_mul]; calc ‖∫ z, g z ∂μ‖ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ω, ‖g‖ ∂μ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _) (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm g z)
        _ = ‖g‖ := by simp
/-- Symmetric positive semidefinite Gram kernel `(x, y) ↦ ∫ z, r (x, z) * r (y, z) ∂μ`. -/
def kernelGram (r : C(Ω × Ω, ℝ)) : C(Ω × Ω, ℝ) :=
  ⟨fun p => ∫ z, r (p.1, z) * r (p.2, z) ∂μ, (intCLM μ).continuous.comp ((r.curry.continuous.comp continuous_fst).mul (r.curry.continuous.comp continuous_snd))⟩
@[simp] theorem kernelGram_apply (r : C(Ω × Ω, ℝ)) (x y : Ω) : kernelGram μ r (x, y) = ∫ z, r (x, z) * r (y, z) ∂μ := rfl
/-- Symmetric PSD compact operator `T_r ∘ T_r^*` on `L²(μ)`. -/
def psdOp (r : C(Ω × Ω, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (integralKernelCLM μ r).comp (integralKernelCLM μ (flipKernel r))

section PSD
variable [T2Space Ω]
theorem psdOp_eq_integralKernelCLM (r : C(Ω × Ω, ℝ)) : psdOp μ r = integralKernelCLM μ (kernelGram μ r) := by
  ext1 f; apply Lp.ext; filter_upwards [integralKernelCLM_apply_ae μ r (integralKernelCLM μ (flipKernel r) f), integralKernelCLM_apply_ae μ (kernelGram μ r) f] with x hx1 hx2
  rw [psdOp, ContinuousLinearMap.comp_apply, hx1, hx2]
  have hinner : ∫ z, r (x, z) * (integralKernelCLM μ (flipKernel r) f : Ω → ℝ) z ∂μ = ∫ z, ∫ y, r (x, z) * (r (y, z) * f y) ∂μ ∂μ :=
    integral_congr_ae ((integralKernelCLM_apply_ae μ (flipKernel r) f).mono fun z hz => by dsimp only; rw [hz, ← integral_const_mul]; rfl)
  have hint : Integrable (Function.uncurry fun z y => r (x, z) * (r (y, z) * f y)) (μ.prod μ) :=
    (((integrable_const (1 : ℝ)).mul_prod ((Lp.memLp f).integrable one_le_two).norm).const_mul (‖r‖ ^ 2)).mono'
      (((r.curry x).continuous.measurable.comp measurable_fst).stronglyMeasurable.aestronglyMeasurable.mul ((continuousMap_prod_stronglyMeasurable (flipKernel r)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
      (Filter.Eventually.of_forall fun p => by
        change ‖r (x, p.1) * (r (p.2, p.1) * f p.2)‖ ≤ ‖r‖ ^ 2 * (1 * ‖f p.2‖); rw [norm_mul, norm_mul, one_mul, sq]
        exact (by ring : ‖r (x, p.1)‖ * (‖r (p.2, p.1)‖ * ‖f p.2‖) = (‖r (x, p.1)‖ * ‖r (p.2, p.1)‖) * ‖f p.2‖).trans_le
          (mul_le_mul_of_nonneg_right (mul_le_mul (ContinuousMap.norm_coe_le_norm r (x, p.1)) (ContinuousMap.norm_coe_le_norm r (p.2, p.1)) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
  rw [hinner, integral_integral_swap hint]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change ∫ z, r (x, z) * (r (y, z) * f y) ∂μ = (∫ z, r (x, z) * r (y, z) ∂μ) * f y; rw [← integral_mul_const]; congr 1; ext z; ring

private lemma psdOp_inner (r : C(Ω × Ω, ℝ)) (f g : Lp ℝ 2 μ) : ⟪f, psdOp μ r g⟫_ℝ = ⟪integralKernelCLM μ (flipKernel r) f, integralKernelCLM μ (flipKernel r) g⟫_ℝ :=
  integralKernelCLM_adjoint μ r f (integralKernelCLM μ (flipKernel r) g)
theorem psdOp_isSymmetric (r : C(Ω × Ω, ℝ)) : (psdOp μ r).toLinearMap.IsSymmetric := fun f g => by change ⟪psdOp μ r f, g⟫_ℝ = ⟪f, psdOp μ r g⟫_ℝ; rw [real_inner_comm, psdOp_inner, real_inner_comm, ← psdOp_inner]
theorem psdOp_nonneg (r : C(Ω × Ω, ℝ)) (f : Lp ℝ 2 μ) : 0 ≤ ⟪f, psdOp μ r f⟫_ℝ := by rw [psdOp_inner]; exact real_inner_self_nonneg
theorem psdOp_isCompact (r : C(Ω × Ω, ℝ)) : IsCompactOperator (psdOp μ r) := (integralKernelCLM_isCompact μ r).comp_clm (integralKernelCLM μ (flipKernel r))

theorem psdOp_bessel_eigenvalue_sum_le (r : C(Ω × Ω, ℝ)) {ι : Type*} [Fintype ι] {e : ι → Lp ℝ 2 μ} {lam : ι → ℝ}
    (he : Orthonormal ℝ e) (hlam : ∀ i, psdOp μ r (e i) = lam i • e i) : ∑ i, lam i ≤ ∫ x, ∫ z, r (x, z) ^ 2 ∂μ ∂μ := by
  let slice : Ω → Lp ℝ 2 μ := fun z => ContinuousMap.toLp 2 μ ℝ ((flipKernel r).curry z)
  have hslice : Continuous slice := (ContinuousMap.toLp 2 μ ℝ).continuous.comp (flipKernel r).curry.continuous
  have hlam_eq : ∀ i, lam i = ∫ z, ⟪e i, slice z⟫_ℝ ^ 2 ∂μ := fun i => by
    have h1 : lam i = ⟪e i, psdOp μ r (e i)⟫_ℝ := by rw [hlam i, inner_smul_right, real_inner_self_eq_norm_sq, he.1 i]; ring
    rw [h1, psdOp_inner, L2.inner_def]; refine integral_congr_ae ((integralKernelCLM_apply_ae μ (flipKernel r) (e i)).mono fun z hz => ?_)
    have hiz : ⟪e i, slice z⟫_ℝ = ∫ x, r (x, z) * e i x ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ((flipKernel r).curry z)).mono fun x hx => ?_); dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]; rfl
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, hiz, sq]; rfl
  have hnorm : ∀ z, ‖slice z‖ ^ 2 = ∫ x, r (x, z) ^ 2 ∂μ := fun z => by rw [← real_inner_self_eq_norm_sq, MeasureTheory.ContinuousMap.inner_toLp]; congr 1; ext x; simp [sq]
  have hint_i : ∀ i, Integrable (fun z => ⟪e i, slice z⟫_ℝ ^ 2) μ := fun i => continuous_integrable μ ((continuous_const.inner hslice).pow 2)
  have hsum_le : ∑ i, lam i ≤ ∫ z, ∫ x, r (x, z) ^ 2 ∂μ ∂μ := by
    simp_rw [hlam_eq]; rw [← integral_finsetSum _ fun i _ => hint_i i]
    have hpt : ∀ z, ∑ i, ⟪e i, slice z⟫_ℝ ^ 2 ≤ ‖slice z‖ ^ 2 := fun z => by simpa [Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le (s := Finset.univ) (slice z)
    exact (integral_mono (integrable_finsetSum _ fun i _ => hint_i i) (continuous_integrable μ (hslice.norm.pow 2)) hpt).trans_eq (integral_congr_ae (Filter.Eventually.of_forall hnorm))
  have hint_sq : Integrable (Function.uncurry fun z x => r (x, z) ^ 2) (μ.prod μ) :=
    (integrable_const (‖r‖ ^ 2)).mono' ((continuousMap_prod_stronglyMeasurable (flipKernel r)).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by change ‖r (p.2, p.1) ^ 2‖ ≤ ‖r‖ ^ 2; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm r (p.2, p.1)) 2)
  exact hsum_le.trans_eq (integral_integral_swap hint_sq)

theorem kernelSlice_mem_ker_orth [Measure.IsOpenPosMeasure μ] (r : C(Ω × Ω, ℝ)) {v : Lp ℝ 2 μ} (hv : psdOp μ r v = 0) :
    ∀ x : Ω, ∫ y, kernelGram μ r (x, y) * v y ∂μ = 0 := by
  intro x; rw [psdOp_eq_integralKernelCLM] at hv; change ContinuousMap.toLp 2 μ ℝ (integralKernelCont μ (kernelGram μ r) v) = 0 at hv
  rw [← map_zero (ContinuousMap.toLp 2 μ ℝ)] at hv; exact congrArg (fun f : C(Ω, ℝ) => f x) ((ContinuousMap.toLp_inj μ).mp hv)

theorem eigenvector_continuous_rep (r : C(Ω × Ω, ℝ)) {e : Lp ℝ 2 μ} {lam : ℝ} (hlam : 0 < lam) (he : psdOp μ r e = lam • e) :
    Continuous (fun x => (∫ y, kernelGram μ r (x, y) * e y ∂μ) / lam) ∧ (fun x => (∫ y, kernelGram μ r (x, y) * e y ∂μ) / lam) =ᵐ[μ] (e : Ω → ℝ) := by
  refine ⟨(integralKernelCont μ (kernelGram μ r) e).continuous.div_const lam, ?_⟩
  rw [psdOp_eq_integralKernelCLM] at he; filter_upwards [integralKernelCLM_apply_ae μ (kernelGram μ r) e, Lp.coeFn_smul lam e] with x hx hsm
  rw [he] at hx; rw [← hx, hsm, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hlam.ne']
end PSD
end IntegralKernel
end YMCentre.Spectral
