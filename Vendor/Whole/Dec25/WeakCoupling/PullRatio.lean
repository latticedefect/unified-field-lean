import Vendor.Whole.Dec25.HurwitzGauge.SymmetricGap
import Vendor.Whole.Dec24.CentreFlux.GaussVacuum

/-!
# The spectral ratio of a kernel that factors through a map

`K_A(u, u') = a(u) K_B(j u, j u') a(u')` for a continuous map `j : A → B` and a positive function `a` with
`∫ F(j u) a(u)² dμ = ∫ F dν` for every continuous `F`.

* `pullC`: `f ↦ a · (f ∘ j)`; it keeps inner products (`inner_pull`) and intertwines the two operators (`kerOp_pull`).
* `ratio_transfer`: a ratio `r < 1` passes between two operators whose eigenvectors correspond with their inner products.
* **`hasRatio_pull`**: for symmetric positive kernels and `0 ≤ r < 1`, `HasRatio (kerOp μ K_A) r ↔ HasRatio (kerOp ν K_B) r`, no loss.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory Filter Topology RH.TransferOperator RH.HurwitzGauge

/-- A ratio below one passes from `T₁` to `T₂` when the eigenvectors of `T₂` go to eigenvectors of `T₁` with their inner products, and
every eigenvalue of `T₁` is one of `T₂`. -/
theorem ratio_transfer {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂]
    [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁]
    {T₁ : H₁ →L[ℝ] H₁} {T₂ : H₂ →L[ℝ] H₂} (hs₁ : (T₁ : H₁ →ₗ[ℝ] H₁).IsSymmetric) (hc : IsCompactOperator T₂)
    (hs₂ : (T₂ : H₂ →ₗ[ℝ] H₂).IsSymmetric) {r₀ : ℝ} (hr₀ : r₀ < 1) (h₀ : HasRatio T₂ r₀) (ψ : H₂ → H₁)
    (hψ : ∀ x (κ : ℝ), κ ≠ 0 → T₂ x = κ • x → T₁ (ψ x) = κ • ψ x)
    (hψi : ∀ x y (κ κ' : ℝ), κ ≠ 0 → κ' ≠ 0 → T₂ x = κ • x → T₂ y = κ' • y → inner ℝ (ψ x) (ψ y) = inner ℝ x y)
    (hback : ∀ x (κ : ℝ), κ ≠ 0 → ‖x‖ = 1 → T₁ x = κ • x → ∃ y : H₂, ‖y‖ = 1 ∧ T₂ y = κ • y) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (h : HasRatio T₁ r) : HasRatio T₂ r := by
  obtain ⟨l₁, Ω₁, hl₁, hΩ₁, hT₁, hf₁⟩ := h
  obtain ⟨l₂, Ω₂, hl₂, hΩ₂, hT₂, hf₂⟩ := h₀
  have hn : ∀ x (κ : ℝ), κ ≠ 0 → T₂ x = κ • x → ‖x‖ = 1 → ‖ψ x‖ = 1 := fun x κ hκ hx h1 => by
    have h2 := hψi x x κ κ hκ hκ hx hx
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1] at h2
    nlinarith [norm_nonneg (ψ x)]
  have e : l₁ = l₂ := by
    refine le_antisymm ?_ ?_
    · obtain ⟨y, hy1, hy⟩ := hback Ω₁ l₁ hl₁.ne' hΩ₁ hT₁
      have := norm_le_of_ratio hs₂ hl₂ hr₀.le hΩ₂ hT₂ hf₂ y
      rwa [hy, norm_smul, hy1, mul_one, mul_one, Real.norm_eq_abs, abs_of_pos hl₁] at this
    · have := norm_le_of_ratio hs₁ hl₁ hr.le hΩ₁ hT₁ hf₁ (ψ Ω₂)
      rwa [hψ Ω₂ l₂ hl₂.ne' hT₂, norm_smul, hn Ω₂ l₂ hl₂.ne' hT₂ hΩ₂, mul_one, mul_one, Real.norm_eq_abs, abs_of_pos hl₂] at this
  subst e
  refine hasRatio_of_eigen_symm hc hs₂ hl₂ hr₀ hr0 hΩ₂ hT₂ hf₂ fun κ η hκ hη1 hη ho => ?_
  have h1 := RH.CentreFlux.eq_smul_top hl₁ hr hT₁ hΩ₁ hf₁ (hψ Ω₂ l₁ hl₂.ne' hT₂)
  have h2 : inner ℝ Ω₁ (ψ Ω₂) ≠ 0 := fun h0 => by
    have h3 := hn Ω₂ l₁ hl₂.ne' hT₂ hΩ₂
    rw [h1, h0, zero_smul, norm_zero] at h3
    exact zero_ne_one h3
  have h4 : inner ℝ Ω₁ (ψ η) = 0 := by
    have h5 := hψi Ω₂ η l₁ κ hl₂.ne' hκ hT₂ hη
    rw [ho, h1, real_inner_smul_left] at h5
    exact (mul_eq_zero.1 h5).resolve_left h2
  have h6 := hf₁ (ψ η) h4
  rwa [hψ η κ hκ hη, norm_smul, hn η κ hκ hη hη1, mul_one, mul_one, Real.norm_eq_abs] at h6

section pull

variable {A B : Type} [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [CompactSpace B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
  {KA : C(A × A, ℝ)} {KB : C(B × B, ℝ)} (j : C(A, B)) (a : C(A, ℝ))

theorem int_any {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsFiniteMeasure m] {f : X → ℝ} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `f ↦ a · (f ∘ j)`. -/
def pullC (f : C(B, ℝ)) : C(A, ℝ) := a * f.comp j

theorem pullC_apply (f : C(B, ℝ)) (u : A) : pullC j a f u = a u * f (j u) := rfl

variable (hiso : ∀ F : C(B, ℝ), ∫ u, F (j u) * a u ^ 2 ∂μ = ∫ v, F v ∂ν)

include hiso in
theorem inner_pull (f g : C(B, ℝ)) : inner ℝ (cls μ (pullC j a f)) (cls μ (pullC j a g)) = inner ℝ (cls ν f) (cls ν g) := by
  rw [inner_cls, inner_cls, ← show ∫ v, (f * g) v ∂ν = ∫ v, f v * g v ∂ν from rfl, ← hiso]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [pullC_apply, ContinuousMap.mul_apply]; ring

theorem cls_smul {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsFiniteMeasure m] (c : ℝ) (f : C(X, ℝ)) : cls m (c • f) = c • cls m f :=
  map_smul (ContinuousMap.toLp 2 m ℝ) c f

theorem cls_sub {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsFiniteMeasure m] (f g : C(X, ℝ)) : cls m (f - g) = cls m f - cls m g :=
  map_sub (ContinuousMap.toLp 2 m ℝ) f g

include hiso in
/-- The class of `pullC f` and the class of `f` determine each other. -/
theorem pull_eq_iff (f g : C(B, ℝ)) : cls μ (pullC j a f) = cls μ (pullC j a g) ↔ cls ν f = cls ν g := by
  have e : pullC j a f - pullC j a g = pullC j a (f - g) := by
    ext u; simp only [ContinuousMap.sub_apply, pullC_apply]; ring
  rw [← sub_eq_zero, ← cls_sub, e, ← sub_eq_zero (a := cls ν f), ← cls_sub, ← norm_eq_zero, ← norm_eq_zero (a := cls ν (f - g))]
  have h := inner_pull μ ν j a hiso (f - g) (f - g)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  constructor
  · intro h0; rw [h0] at h; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · intro h0; rw [h0] at h; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

variable (hK : ∀ u u', KA (u, u') = a u * KB (j u, j u') * a u')

include hiso hK in
theorem act_pull (f : C(B, ℝ)) : act μ KA (pullC j a f) = pullC j a (act ν KB f) := by
  ext u
  rw [act_apply, pullC_apply, act_apply]
  let F : C(B, ℝ) := ⟨fun v => KB (j u, v) * f v, (KB.continuous.comp (by fun_prop)).mul f.continuous⟩
  rw [show ∫ v, KB (j u, v) * f v ∂ν = ∫ v, F v ∂ν from rfl, ← hiso F, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
  show KA (u, u') * (a u' * f (j u')) = a u * (KB (j u, j u') * f (j u') * a u' ^ 2)
  rw [hK]; ring

include hiso hK in
theorem kerOp_pull (f : C(B, ℝ)) : kerOp μ KA (cls μ (pullC j a f)) = cls μ (pullC j a (act ν KB f)) := by
  rw [← cls_act, act_pull μ ν j a hiso hK]

include hiso hK in
theorem eigen_down {f : C(B, ℝ)} {κ : ℝ} (h : kerOp μ KA (cls μ (pullC j a f)) = κ • cls μ (pullC j a f)) :
    kerOp ν KB (cls ν f) = κ • cls ν f := by
  have e : κ • pullC j a f = pullC j a (κ • f) := by
    ext u; simp only [ContinuousMap.smul_apply, pullC_apply, smul_eq_mul]; ring
  rw [kerOp_pull μ ν j a hiso hK, ← cls_smul, e, pull_eq_iff μ ν j a hiso, cls_act, cls_smul] at h
  exact h

include hiso hK in
theorem eigen_up {f : C(B, ℝ)} {κ : ℝ} (h : kerOp ν KB (cls ν f) = κ • cls ν f) :
    kerOp μ KA (cls μ (pullC j a f)) = κ • cls μ (pullC j a f) := by
  have e : κ • pullC j a f = pullC j a (κ • f) := by
    ext u; simp only [ContinuousMap.smul_apply, pullC_apply, smul_eq_mul]; ring
  rw [kerOp_pull μ ν j a hiso hK, ← cls_smul, e, pull_eq_iff μ ν j a hiso, cls_act, cls_smul]
  exact h

include hK in
/-- Every eigenvector of `K_A` of a nonzero eigenvalue is a pulled back function. -/
theorem eigen_is_pull {x : L2 μ} {κ : ℝ} (hκ : κ ≠ 0) (hx : kerOp μ KA x = κ • x) : ∃ f : C(B, ℝ), cls μ (pullC j a f) = x := by
  obtain ⟨g, hg, hge⟩ := exists_continuous_eigen μ KA hκ hx
  have hc : Continuous fun v : B => κ⁻¹ * ∫ u, KB (v, j u) * (a u * g u) ∂μ := by
    have h := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ)
      (f := fun (v : B) (u : A) => KB (v, j u) * (a u * g u))
      ((KB.continuous.comp (by fun_prop)).mul (by fun_prop)) isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact continuous_const.mul h
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [← hg]
  congr 1
  ext u
  rw [pullC_apply]
  show a u * (κ⁻¹ * ∫ u', KB (j u, j u') * (a u' * g u') ∂μ) = g u
  have h1 : act μ KA g u = κ * g u := by rw [hge]; rfl
  rw [act_apply] at h1
  have h2 : ∫ u', KA (u, u') * g u' ∂μ = a u * ∫ u', KB (j u, j u') * (a u' * g u') ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
    simp only [hK]; ring
  rw [h2] at h1
  calc _ = κ⁻¹ * (a u * ∫ u', KB (j u, j u') * (a u' * g u') ∂μ) := by ring
    _ = g u := by rw [h1, inv_mul_cancel_left₀ hκ]

include hiso hK in
open Classical in
/-- **The ratio is the same for the two kernels.** -/
theorem hasRatio_pull (hsA : ∀ x y, KA (x, y) = KA (y, x)) (hsB : ∀ x y, KB (x, y) = KB (y, x)) (hA : ∀ p, 0 < KA p) (hB : ∀ p, 0 < KB p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : HasRatio (kerOp μ KA) r ↔ HasRatio (kerOp ν KB) r := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have floor : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {K : C(X × X, ℝ)}, (∀ p, 0 < K p) →
      ∃ c, 0 < c ∧ ∀ p, c ≤ K p := fun {X _ _ _ K} h => by
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X × X)) K.continuous.continuousOn
    exact ⟨K p, h p, fun q => hp (Set.mem_univ q)⟩
  have : Nonempty A := nonempty_of_isProbabilityMeasure μ
  have : Nonempty B := nonempty_of_isProbabilityMeasure ν
  obtain ⟨cA, hcA, hA'⟩ := floor hA
  obtain ⟨cB, hcB, hB'⟩ := floor hB
  obtain ⟨rA, -, hrA, hgA⟩ := exists_hasRatio_symm μ hsA hcA hA'
  obtain ⟨rB, -, hrB, hgB⟩ := exists_hasRatio_symm ν hsB hcB hB'
  have symA := kerOp_symm μ hsA
  have symB := kerOp_symm ν hsB
  have rep : ∀ {x : L2 ν} {κ : ℝ}, κ ≠ 0 → kerOp ν KB x = κ • x → ∃ f : C(B, ℝ), cls ν f = x := fun hκ hx =>
    let ⟨f, hf, _⟩ := exists_continuous_eigen ν KB hκ hx
    ⟨f, hf⟩
  constructor
  · intro h
    refine ratio_transfer symA (kerOp_compact ν KB) symB hrB hgB
      (fun x => if h : ∃ f : C(B, ℝ), cls ν f = x then cls μ (pullC j a h.choose) else 0) ?_ ?_ ?_ hr0 hr h
    · intro x κ hκ hx
      have hf := rep hκ hx
      simp only [dif_pos hf]
      exact eigen_up μ ν j a hiso hK (by rw [hf.choose_spec]; exact hx)
    · intro x y κ κ' hκ hκ' hx hy
      have hf := rep hκ hx
      have hg := rep hκ' hy
      simp only [dif_pos hf, dif_pos hg]
      rw [inner_pull μ ν j a hiso, hf.choose_spec, hg.choose_spec]
    · intro x κ hκ hx1 hx
      obtain ⟨f, hf⟩ := eigen_is_pull μ j a hK hκ hx
      refine ⟨cls ν f, ?_, eigen_down μ ν j a hiso hK (by rw [hf]; exact hx)⟩
      have h1 := inner_pull μ ν j a hiso f f
      rw [hf, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx1] at h1
      nlinarith [norm_nonneg (cls ν f)]
  · intro h
    refine ratio_transfer symB (kerOp_compact μ KA) symA hrA hgA
      (fun x => if h : ∃ f : C(B, ℝ), cls μ (pullC j a f) = x then cls ν h.choose else 0) ?_ ?_ ?_ hr0 hr h
    · intro x κ hκ hx
      have hf := eigen_is_pull μ j a hK hκ hx
      simp only [dif_pos hf]
      exact eigen_down μ ν j a hiso hK (by rw [hf.choose_spec]; exact hx)
    · intro x y κ κ' hκ hκ' hx hy
      have hf := eigen_is_pull μ j a hK hκ hx
      have hg := eigen_is_pull μ j a hK hκ' hy
      simp only [dif_pos hf, dif_pos hg]
      rw [← inner_pull μ ν j a hiso, hf.choose_spec, hg.choose_spec]
    · intro x κ hκ hx1 hx
      obtain ⟨f, hf⟩ := rep hκ hx
      refine ⟨cls μ (pullC j a f), ?_, eigen_up μ ν j a hiso hK (by rw [hf]; exact hx)⟩
      have h1 := inner_pull μ ν j a hiso f f
      rw [hf, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx1] at h1
      nlinarith [norm_nonneg (cls μ (pullC j a f))]

end pull

end RH.WeakCoupling

#print axioms RH.WeakCoupling.ratio_transfer
#print axioms RH.WeakCoupling.hasRatio_pull
