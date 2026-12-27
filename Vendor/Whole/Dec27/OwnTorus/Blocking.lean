import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Two far regions, and what a blocking does to their dependence

Tom, 2026-12-27: "go please", to one coupling for two volumes.

`Mixed π ε`: the law `π` of a pair is within `ε` of the product of its two marginals, tested on every measurable function bounded by 1.

* **`mixed_of_blocked`**: let `π'` be the law of the pair for the blocked field and `κ`, `η` the laws of the fine pair given the blocked one, each from its own side. If the fine law is within `δ` of what they make of `π'`, then `Mixed π' ε` gives `Mixed π (ε + 3δ)`.
* **`mixed_chain`**: down `n` blockings the errors add: `ε + 3 ∑ δ_k`.

Every law here lives on one volume at one coupling. Nothing is said of the partition function.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OwnTorus

open MeasureTheory ProbabilityTheory

variable {E F E' F' : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace E'] [MeasurableSpace F']

/-- **The two ends are within `ε` of being independent.** -/
def Mixed (π : Measure (E × F)) (ε : ℝ) : Prop :=
  ∀ f : E × F → ℝ, Measurable f → (∀ p, |f p| ≤ 1) → |∫ p, f p ∂π - ∫ x, ∫ z, f (x, z) ∂(π.map Prod.snd) ∂(π.map Prod.fst)| ≤ ε

theorem Mixed.mono {π : Measure (E × F)} {ε ε' : ℝ} (h : Mixed π ε) (he : ε ≤ ε') : Mixed π ε' := fun f hf h1 => (h f hf h1).trans he

theorem abs_integral_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (h : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1) (Filter.Eventually.of_forall h)
  simpa using this

theorem int_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall h)

/-- What the two one-sided laws make of a test function. -/
def pull (κ : Kernel E' E) (η : Kernel F' F) (f : E × F → ℝ) (q : E' × F') : ℝ := ∫ x, ∫ z, f (x, z) ∂(η q.2) ∂(κ q.1)

section
variable (κ : Kernel E' E) (η : Kernel F' F) [IsMarkovKernel κ] [IsMarkovKernel η]

theorem pull_le {f : E × F → ℝ} (h : ∀ p, |f p| ≤ 1) (q : E' × F') : |pull κ η f q| ≤ 1 :=
  abs_integral_le_one _ fun x => abs_integral_le_one _ fun z => h (x, z)

theorem pull_meas {f : E × F → ℝ} (hf : Measurable f) : Measurable (pull κ η f) := by
  have h1 : StronglyMeasurable fun p : (E' × F') × E => ∫ z, f (p.2, z) ∂(η p.1.2) := by
    have hg : StronglyMeasurable (Function.uncurry fun (p : (E' × F') × E) (z : F) => f (p.2, z)) := (hf.comp (by fun_prop)).stronglyMeasurable
    exact hg.integral_kernel_prod_right' (κ := η.comap (fun p : (E' × F') × E => p.1.2) (by fun_prop))
  exact (h1.integral_kernel_prod_right' (κ := κ.comap (fun q : E' × F' => q.1) measurable_fst)).measurable

/-- **A blocking keeps two far regions nearly independent.** -/
theorem mixed_of_blocked {π : Measure (E × F)} [IsProbabilityMeasure π] {π' : Measure (E' × F')} [IsProbabilityMeasure π'] {ε δ : ℝ} (h' : Mixed π' ε)
    (hleak : ∀ f : E × F → ℝ, Measurable f → (∀ p, |f p| ≤ 1) → |∫ p, f p ∂π - ∫ q, pull κ η f q ∂π'| ≤ δ) : Mixed π (ε + 3 * δ) := by
  intro f hf h1
  have p1 : IsProbabilityMeasure (π.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have p2 : IsProbabilityMeasure (π.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have p1' : IsProbabilityMeasure (π'.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have p2' : IsProbabilityMeasure (π'.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  -- the first marginal: a test function of the first variable
  let g₁ : E → ℝ := fun x => ∫ z, f (x, z) ∂(π.map Prod.snd)
  have g₁m : Measurable g₁ := (hf.stronglyMeasurable.integral_prod_right').measurable
  have g₁b : ∀ x, |g₁ x| ≤ 1 := fun x => abs_integral_le_one _ fun z => h1 (x, z)
  have s1 := hleak (fun p => g₁ p.1) (g₁m.comp measurable_fst) fun p => g₁b p.1
  have e1 : ∫ p, g₁ p.1 ∂π = ∫ x, g₁ x ∂(π.map Prod.fst) := (integral_map measurable_fst.aemeasurable g₁m.aestronglyMeasurable).symm
  have e2 : ∀ q : E' × F', pull κ η (fun p => g₁ p.1) q = ∫ x, g₁ x ∂(κ q.1) := fun q => by unfold pull; simp
  -- the second marginal: a test function of the second variable
  let g₂ : F → ℝ := fun z => ∫ a, ∫ x, f (x, z) ∂(κ a) ∂(π'.map Prod.fst)
  have g₂m : Measurable g₂ := by
    have hg : StronglyMeasurable (Function.uncurry fun (p : F × E') (x : E) => f (x, p.1)) := (hf.comp (by fun_prop)).stronglyMeasurable
    have h2 : StronglyMeasurable fun p : F × E' => ∫ x, f (x, p.1) ∂(κ p.2) := hg.integral_kernel_prod_right' (κ := κ.comap (fun p : F × E' => p.2) measurable_snd)
    exact h2.integral_prod_right'.measurable
  have g₂b : ∀ z, |g₂ z| ≤ 1 := fun z => abs_integral_le_one _ fun a => abs_integral_le_one _ fun x => h1 (x, z)
  have s2 := hleak (fun p => g₂ p.2) (g₂m.comp measurable_snd) fun p => g₂b p.2
  have e3 : ∫ p, g₂ p.2 ∂π = ∫ z, g₂ z ∂(π.map Prod.snd) := (integral_map measurable_snd.aemeasurable g₂m.aestronglyMeasurable).symm
  have e4 : ∀ q : E' × F', pull κ η (fun p => g₂ p.2) q = ∫ z, g₂ z ∂(η q.2) := fun q => by unfold pull; simp
  -- the two expressions in the middle agree
  have k1 : StronglyMeasurable fun a : E' => ∫ x, g₁ x ∂(κ a) := g₁m.stronglyMeasurable.integral_kernel
  have k2 : StronglyMeasurable fun b : F' => ∫ z, g₂ z ∂(η b) := g₂m.stronglyMeasurable.integral_kernel
  have m1 : ∫ q, ∫ x, g₁ x ∂(κ q.1) ∂π' = ∫ a, ∫ x, g₁ x ∂(κ a) ∂(π'.map Prod.fst) := (integral_map measurable_fst.aemeasurable k1.aestronglyMeasurable).symm
  have m2 : ∫ q, ∫ z, g₂ z ∂(η q.2) ∂π' = ∫ b, ∫ z, g₂ z ∂(η b) ∂(π'.map Prod.snd) := (integral_map measurable_snd.aemeasurable k2.aestronglyMeasurable).symm
  have w1 : ∫ a, ∫ x, g₁ x ∂(κ a) ∂(π'.map Prod.fst) = ∫ z, g₂ z ∂(π.map Prod.snd) := by
    have hsw : ∀ a, ∫ x, g₁ x ∂(κ a) = ∫ z, ∫ x, f (x, z) ∂(κ a) ∂(π.map Prod.snd) := fun a => integral_integral_swap (int_bdd _ hf h1)
    simp only [hsw]
    refine integral_integral_swap (f := fun a z => ∫ x, f (x, z) ∂(κ a)) (int_bdd _ ?_ fun p => abs_integral_le_one _ fun x => h1 (x, p.2))
    have hg : StronglyMeasurable (Function.uncurry fun (p : E' × F) (x : E) => f (x, p.2)) := (hf.comp (by fun_prop)).stronglyMeasurable
    exact (hg.integral_kernel_prod_right' (κ := κ.comap (fun p : E' × F => p.1) measurable_fst)).measurable
  have w2 : ∫ b, ∫ z, g₂ z ∂(η b) ∂(π'.map Prod.snd) = ∫ a, ∫ b, pull κ η f (a, b) ∂(π'.map Prod.snd) ∂(π'.map Prod.fst) := by
    have hm : Measurable fun p : F × E' => ∫ x, f (x, p.1) ∂(κ p.2) := by
      have hg : StronglyMeasurable (Function.uncurry fun (p : F × E') (x : E) => f (x, p.1)) := (hf.comp (by fun_prop)).stronglyMeasurable
      exact (hg.integral_kernel_prod_right' (κ := κ.comap (fun p : F × E' => p.2) measurable_snd)).measurable
    have hsw : ∀ b, ∫ z, g₂ z ∂(η b) = ∫ a, pull κ η f (a, b) ∂(π'.map Prod.fst) := fun b => by
      have a1 : ∫ z, g₂ z ∂(η b) = ∫ a, ∫ z, ∫ x, f (x, z) ∂(κ a) ∂(η b) ∂(π'.map Prod.fst) :=
        integral_integral_swap (f := fun z a => ∫ x, f (x, z) ∂(κ a)) (int_bdd _ hm fun p => abs_integral_le_one _ fun x => h1 (x, p.1))
      rw [a1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      exact integral_integral_swap (f := fun z x => f (x, z)) (int_bdd _ (hf.comp measurable_swap) fun p => h1 (p.2, p.1))
    simp only [hsw]
    exact integral_integral_swap (f := fun b a => pull κ η f (a, b)) (int_bdd _ ((pull_meas κ η hf).comp measurable_swap) fun p => pull_le κ η h1 (p.2, p.1))
  have s3 := h' (pull κ η f) (pull_meas κ η hf) (pull_le κ η h1)
  have s4 := hleak f hf h1
  simp only [e2] at s1
  simp only [e4] at s2
  rw [e1, m1, w1] at s1
  rw [e3, m2, w2] at s2
  rw [abs_le] at s1 s2 s3 s4 ⊢
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2]

end

/-- **Down a chain of blockings the errors add.** Level `0` is the coarsest; `π (k + 1)` is the fine law of the step `k`. -/
theorem mixed_chain {A B : ℕ → Type*} [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (B k)] (π : ∀ k, Measure (A k × B k)) [∀ k, IsProbabilityMeasure (π k)]
    (κ : ∀ k, Kernel (A k) (A (k + 1))) (η : ∀ k, Kernel (B k) (B (k + 1))) [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)] {ε : ℝ} {δ : ℕ → ℝ} (h0 : Mixed (π 0) ε)
    (n : ℕ) (hleak : ∀ k < n, ∀ f : A (k + 1) × B (k + 1) → ℝ, Measurable f → (∀ p, |f p| ≤ 1) → |∫ p, f p ∂π (k + 1) - ∫ q, pull (κ k) (η k) f q ∂π k| ≤ δ k) :
    Mixed (π n) (ε + 3 * ∑ k ∈ Finset.range n, δ k) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h := mixed_of_blocked (κ n) (η n) (ih fun k hk => hleak k (by omega)) (hleak n (by omega))
    rw [Finset.sum_range_succ]
    exact h.mono (by linarith)

end RH.OwnTorus

end
