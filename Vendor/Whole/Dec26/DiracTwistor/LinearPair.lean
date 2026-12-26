import Vendor.Whole.Dec25.RootIILimit.CausalWave

/-!
# A pair of linear equations has a solution through every starting value, on both sides of the start

`exists_pair_ode`: `f' = m₁ f + m₂ g`, `g' = m₃ f + m₄ g` with coefficients continuous on `[c − δ, c + δ]` has a solution on `(c − δ, c + δ)` with any values at `c`. It is the tree's `exists_linear_ode`
(forward from the start, coefficients continuous everywhere), used twice and glued at `c`. Nothing here is about the hole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology

/-- The linear map of four numbers on pairs. -/
def pairCLM (m₁ m₂ m₃ m₄ : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![m₁, m₂; m₃, m₄]

theorem pairCLM_apply (m₁ m₂ m₃ m₄ : ℂ) (v : EuclideanSpace ℂ (Fin 2)) : pairCLM m₁ m₂ m₃ m₄ v 0 = m₁ * v 0 + m₂ * v 1 ∧ pairCLM m₁ m₂ m₃ m₄ v 1 = m₃ * v 0 + m₄ * v 1 := by
  constructor <;> simp [pairCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pairCLM_cont {X : Type*} [TopologicalSpace X] {m₁ m₂ m₃ m₄ : X → ℂ} (h₁ : Continuous m₁) (h₂ : Continuous m₂) (h₃ : Continuous m₃) (h₄ : Continuous m₄) :
    Continuous fun x => pairCLM (m₁ x) (m₂ x) (m₃ x) (m₄ x) := by
  have h : Continuous (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearMap := LinearMap.continuous_of_finiteDimensional _
  refine h.comp (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simpa

theorem exists_two_sided {A : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} (hA : Continuous A) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℂ (Fin 2)) :
    ∃ u : ℝ → EuclideanSpace ℂ (Fin 2), u c = x ∧ ∀ r ∈ Ioo (c - δ) (c + δ), HasDerivAt u (A r (u r)) r := by
  obtain ⟨u, u0, hu⟩ := RH.GravityLaw.RootIILimit.exists_linear_ode hA (σ := c) (τ := c + δ) (by linarith) x
  obtain ⟨v, v0, hv⟩ := RH.GravityLaw.RootIILimit.exists_linear_ode (A := fun s => -A (-s)) (by fun_prop) (σ := -c) (τ := -c + δ) (by linarith) x
  have hv' : ∀ r ∈ Icc (c - δ) c, HasDerivWithinAt (fun r => v (-r)) (A r (v (-r))) (Icc (c - δ) c) r := fun r hr => by
    have h1 := (hv (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r (hasDerivAt_neg r).hasDerivWithinAt (s := Icc (c - δ) c) fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
    refine h1.congr_deriv ?_
    simp
  classical
  refine ⟨fun r => if r ≤ c then v (-r) else u r, by simp [v0], fun r hr => ?_⟩
  rcases lt_trichotomy r c with h | h | h
  · have e : (fun r => if r ≤ c then v (-r) else u r) =ᶠ[𝓝 r] fun r => v (-r) := by
      filter_upwards [gt_mem_nhds h] with z hz
      exact if_pos hz.le
    simp only [if_pos h.le]
    exact ((hv' r ⟨hr.1.le, h.le⟩).hasDerivAt (Icc_mem_nhds hr.1 h)).congr_of_eventuallyEq e
  · subst h
    have h1 : HasDerivWithinAt (fun z => if z ≤ r then v (-z) else u z) (A r (v (-r))) (Icc (r - δ) r) r :=
      (hv' r ⟨hr.1.le, le_rfl⟩).congr (fun z hz => if_pos hz.2) (if_pos le_rfl)
    have h2 : HasDerivWithinAt (fun z => if z ≤ r then v (-z) else u z) (A r (v (-r))) (Icc r (r + δ)) r := by
      have h3 := hu r ⟨le_rfl, hr.2.le⟩
      rw [u0, ← v0] at h3
      refine h3.congr (fun z hz => ?_) ?_
      · rcases hz.1.eq_or_lt with h4 | h4
        · subst h4; simp [u0, v0]
        · exact if_neg (not_le.2 h4)
      · simp [u0, v0]
    simp only [le_refl, if_true]
    refine (h1.union h2).hasDerivAt ?_
    rw [Icc_union_Icc_eq_Icc hr.1.le hr.2.le]
    exact Icc_mem_nhds hr.1 hr.2
  · have e : (fun r => if r ≤ c then v (-r) else u r) =ᶠ[𝓝 r] u := by
      filter_upwards [lt_mem_nhds h] with z hz
      exact if_neg (not_le.2 hz)
    simp only [if_neg (not_le.2 h)]
    exact ((hu r ⟨h.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds h hr.2)).congr_of_eventuallyEq e

/-- **A pair of linear equations has a solution through any starting value, on both sides of the start.** -/
theorem exists_pair_ode {m₁ m₂ m₃ m₄ : ℝ → ℂ} {c δ : ℝ} (hδ : 0 < δ) (h₁ : ContinuousOn m₁ (Icc (c - δ) (c + δ))) (h₂ : ContinuousOn m₂ (Icc (c - δ) (c + δ)))
    (h₃ : ContinuousOn m₃ (Icc (c - δ) (c + δ))) (h₄ : ContinuousOn m₄ (Icc (c - δ) (c + δ))) (x y : ℂ) :
    ∃ f g : ℝ → ℂ, f c = x ∧ g c = y ∧ ∀ r ∈ Ioo (c - δ) (c + δ), HasDerivAt f (m₁ r * f r + m₂ r * g r) r ∧ HasDerivAt g (m₃ r * f r + m₄ r * g r) r := by
  let cl : ℝ → ℝ := fun r => max (c - δ) (min (c + δ) r)
  have hcl : Continuous cl := by fun_prop
  have hmem : ∀ r, cl r ∈ Icc (c - δ) (c + δ) := fun r => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hid : ∀ r ∈ Ioo (c - δ) (c + δ), cl r = r := fun r hr => by
    simp only [cl]; rw [min_eq_right hr.2.le, max_eq_right hr.1.le]
  have ext : ∀ {m : ℝ → ℂ}, ContinuousOn m (Icc (c - δ) (c + δ)) → Continuous fun r => m (cl r) := fun h => h.comp_continuous hcl hmem
  obtain ⟨u, u0, hu⟩ := exists_two_sided (pairCLM_cont (ext h₁) (ext h₂) (ext h₃) (ext h₄)) c hδ !₂[x, y]
  refine ⟨fun r => u r 0, fun r => u r 1, by simp [u0], by simp [u0], fun r hr => ?_⟩
  have hd := hu r hr
  rw [hid r hr] at hd
  have comp : ∀ i : Fin 2, HasDerivAt (fun r => u r i) (pairCLM (m₁ r) (m₂ r) (m₃ r) (m₄ r) (u r) i) r := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hd
  have hp := pairCLM_apply (m₁ r) (m₂ r) (m₃ r) (m₄ r) (u r)
  exact ⟨(comp 0).congr_deriv hp.1, (comp 1).congr_deriv hp.2⟩

end RH.DiracTwistor
