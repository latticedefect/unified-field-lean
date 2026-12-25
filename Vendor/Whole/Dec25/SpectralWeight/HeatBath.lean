import Vendor.Whole.Dec25.SpectralWeight.FlipContraction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The heat-bath flips of a positive weight on a product of compact spaces, and the decay of a boundary condition

`G` is a compact space with a probability measure `ν`, `I` a finite set of sites, `ρ > 0` a continuous weight on `I → G`.

* `mean μ ρ φ = ∫ φ ρ / ∫ ρ`; `flip ν ρ i φ`: the mean of `φ` in the variable `i`, the others fixed.
* `ov J y z`: the configuration `z` on `J` and `y` off it. `mean_ov_flip`: a flip at a site of `J` does not change the mean with
  the boundary condition `y`.
* **`boundary_decay`**: if the one-site laws move by at most `C i j` when the variable `j` is changed and the rows of `C` satisfy
  `∑_j C i j w j ≤ α w i` on `J`, `α < 1`, then two boundary conditions change the mean of `φ` by at most `2 (∑ w ℓ)/W`, `ℓ` the
  oscillations of `φ` and `W` a lower bound of the weights off `J`.

The sweeps are ym_gap's (`FlipContraction.lean`: `IsFlip`, `sweep`, `leak`, `osc_le_sum`); the resampling of one coordinate is
`YMIRBasin.ConcreteLink.integral_pi_update`. ym_gap's flips themselves (`WilsonFlip.lean`) are on OpenAI's lattice with Wilson's
weight; here the weight is any positive continuous one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory Filter Topology Function

/-! ## Means -/

section means

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- The mean of `φ` with the weight `ρ`. -/
def mean (ρ φ : X → ℝ) : ℝ := (∫ x, φ x * ρ x ∂μ) / ∫ x, ρ x ∂μ

theorem integrable_cont {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem int_pos {f : X → ℝ} (hf : Continuous f) (h : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  obtain ⟨x₀⟩ : Nonempty X := μ.nonempty_of_neZero
  obtain ⟨t, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨x₀, trivial⟩ hf.continuousOn
  have h1 := integral_mono (integrable_const (f t)) (integrable_cont μ hf) fun x => hmin (Set.mem_univ x)
  have h2 : f t ≤ ∫ x, f x ∂μ := by simpa using h1
  exact (h t).trans_le h2

variable {ρ : X → ℝ} (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)

include hρ hp

theorem abs_mean_sub_le {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) {d : ℝ} (h : ∀ x, |φ x - ψ x| ≤ d) :
    |mean μ ρ φ - mean μ ρ ψ| ≤ d := by
  have hZ := int_pos μ hρ hp
  unfold mean
  rw [← sub_div, abs_div, abs_of_pos hZ, div_le_iff₀ hZ, ← integral_sub (f := fun x => φ x * ρ x)
    (g := fun x => ψ x * ρ x) (integrable_cont μ (hφ.mul hρ)) (integrable_cont μ (hψ.mul hρ)), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (integrable_cont μ ((hφ.mul hρ).sub (hψ.mul hρ))).abs
    (integrable_cont μ (continuous_const.mul hρ)) fun x => ?_)
  show |φ x * ρ x - ψ x * ρ x| ≤ d * ρ x
  rw [← sub_mul, abs_mul, abs_of_pos (hp x)]
  exact mul_le_mul_of_nonneg_right (h x) (hp x).le

theorem mean_const (c : ℝ) : mean μ ρ (fun _ => c) = c := by
  unfold mean
  rw [integral_const_mul, mul_div_assoc, div_self (int_pos μ hρ hp).ne', mul_one]

end means

theorem mean_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ φ : X → ℝ) {k : ℝ} (hk : k ≠ 0) :
    mean μ (fun x => k * ρ x) φ = mean μ ρ φ := by
  unfold mean
  have h : ∀ x, φ x * (k * ρ x) = k * (φ x * ρ x) := fun x => by ring
  simp only [h]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hk]

/-! ## Flips -/

variable {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] {I : Type*} [Fintype I] [DecidableEq I]

/-- **The flip of the site `i`**: the mean of `φ` in the variable `i`, the others fixed. -/
def flip (ρ : (I → G) → ℝ) (i : I) (φ : (I → G) → ℝ) (z : I → G) : ℝ :=
  mean ν (fun g => ρ (update z i g)) fun g => φ (update z i g)

theorem cont_update (i : I) (z : I → G) : Continuous fun g : G => update z i g :=
  Continuous.update continuous_const i continuous_id

theorem cont_integral_update (i : I) {F : (I → G) → ℝ} (hF : Continuous F) :
    Continuous fun z : I → G => ∫ g, F (update z i g) ∂ν := by
  have hc : Continuous (Function.uncurry fun (z : I → G) (g : G) => F (update z i g)) :=
    hF.comp (Continuous.update continuous_fst i continuous_snd)
  have := continuous_parametric_integral_of_continuous (μ := ν) hc isCompact_univ
  simpa using this

/-- The configuration `z` on `J`, `y` off it. -/
def ov (J : Finset I) (y z : I → G) : I → G := fun i => if i ∈ J then z i else y i

theorem continuous_ov (J : Finset I) (y : I → G) : Continuous (ov J y) := by
  refine continuous_pi fun i => ?_
  unfold ov
  by_cases h : i ∈ J
  · simp only [h, if_true]; exact continuous_apply i
  · simp only [h, if_false]; exact continuous_const

theorem ov_update {J : Finset I} (y z : I → G) {i : I} (hi : i ∈ J) (g : G) :
    ov J y (update z i g) = update (ov J y z) i g := by
  funext j
  unfold ov
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj]

section one

variable {ρ : (I → G) → ℝ} (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)

include hρ hp

theorem flip_cont (i : I) {φ : (I → G) → ℝ} (hφ : Continuous φ) : Continuous (flip ν ρ i φ) :=
  (cont_integral_update ν i (F := fun x => φ x * ρ x) (hφ.mul hρ)).div (cont_integral_update ν i hρ)
    fun x => (int_pos ν (hρ.comp (cont_update i x)) fun _ => hp _).ne'

/-- **A flip at a site of `J` preserves the mean with a boundary condition off `J`.** -/
theorem mean_ov_flip {J : Finset I} (y : I → G) {i : I} (hi : i ∈ J) {φ : (I → G) → ℝ} (hφ : Continuous φ) :
    mean (Measure.pi fun _ : I => ν) (fun z => ρ (ov J y z)) (fun z => flip ν ρ i φ (ov J y z)) =
      mean (Measure.pi fun _ : I => ν) (fun z => ρ (ov J y z)) fun z => φ (ov J y z) := by
  unfold mean
  congr 1
  have c0 := continuous_ov (G := G) J y
  have c1 : Continuous fun z => flip ν ρ i φ (ov J y z) * ρ (ov J y z) :=
    ((flip_cont ν hρ hp i hφ).comp c0).mul (hρ.comp c0)
  have c2 : Continuous fun z => φ (ov J y z) * ρ (ov J y z) := (hφ.comp c0).mul (hρ.comp c0)
  rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) (fun z => flip ν ρ i φ (ov J y z) * ρ (ov J y z)) (integrable_cont _ c1) i,
    YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) (fun z => φ (ov J y z) * ρ (ov J y z)) (integrable_cont _ c2) i]
  congr 1; funext z
  have h2 : ∀ g, flip ν ρ i φ (ov J y (update z i g)) = flip ν ρ i φ (ov J y z) := fun g => by
    rw [ov_update y z hi]; unfold flip; simp only [update_idem]
  simp only [h2]
  rw [integral_const_mul]
  simp only [ov_update y z hi]
  exact div_mul_cancel₀ _ (int_pos ν (hρ.comp (cont_update i _)) fun _ => hp _).ne'

/-- The one-site laws at the sites of `J` move by at most `C i j` when the variable `j` is changed. -/
def Moves (ρ : (I → G) → ℝ) (J : Finset I) (C : I → I → ℝ) : Prop :=
  ∀ i ∈ J, ∀ j, j ≠ i → ∀ (z z' : I → G), (∀ k, k ≠ j → z k = z' k) → ∀ (φ : G → ℝ) (d : ℝ), Continuous φ →
    (∀ g g', |φ g - φ g'| ≤ d) →
    |mean ν (fun g => ρ (update z i g)) φ - mean ν (fun g => ρ (update z' i g)) φ| ≤ C i j * d

theorem isFlip {J : Finset I} {C : I → I → ℝ} (hC : Moves ν ρ J C) :
    IsFlip (X := fun _ : I => G) Continuous (flip ν ρ) C J := by
  intro i hi φ d hφ hd _
  refine ⟨flip_cont ν hρ hp i hφ, fun j z z' hzz => ?_⟩
  unfold upd
  split_ifs with hj
  · subst hj
    have h : ∀ g, update z j g = update z' j g := fun g => by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk, hzz k hk]
    unfold flip
    simp only [h, sub_self, abs_zero, le_refl]
  · have h1 := hC i hi j hj z z' hzz (fun g => φ (update z' i g)) (d i) (hφ.comp (cont_update i z')) fun g g' =>
      hd i _ _ fun k hk => by simp [hk]
    have h2 := abs_mean_sub_le ν (hρ.comp (cont_update i z)) (fun _ => hp _) (hφ.comp (cont_update i z))
      (hφ.comp (cont_update i z')) (d := d j) fun g => hd j _ _ fun k hk => by
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, hzz k hk]
    exact (abs_sub_le _ _ _).trans (add_le_add h2 h1)

/-- **The decay of a boundary condition.** -/
theorem boundary_decay {J : Finset I} {C : I → I → ℝ} (hC : Moves ν ρ J C) (hC0 : ∀ i j, 0 ≤ C i j) {w : I → ℝ}
    (hw1 : ∀ j ∈ J, 1 ≤ w j) {W : ℝ} (hW : 0 < W) (hwW : ∀ j, j ∉ J → W ≤ w j) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1)
    (hrow : ∀ i ∈ J, ∑ j, C i j * w j ≤ α * w i) {φ : (I → G) → ℝ} (hφ : Continuous φ) {ℓ : I → ℝ}
    (hℓ : OscBound (X := fun _ : I => G) φ ℓ) (hℓ0 : ∀ k, 0 ≤ ℓ k) (y y' : I → G) :
    |mean (Measure.pi fun _ : I => ν) (fun z => ρ (ov J y z)) (fun z => φ (ov J y z)) -
      mean (Measure.pi fun _ : I => ν) (fun z => ρ (ov J y' z)) fun z => φ (ov J y' z)| ≤ 2 * (mass w ℓ / W) := by
  set E : (I → G) → ((I → G) → ℝ) → ℝ := fun y ψ =>
    mean (Measure.pi fun _ : I => ν) (fun z => ρ (ov J y z)) fun z => ψ (ov J y z) with hE
  have hfl := isFlip ν hρ hp hC
  -- sweeps preserve the means
  have hsw : ∀ (L : List I), (∀ i ∈ L, i ∈ J) → ∀ (y : I → G) (ψ : (I → G) → ℝ), Continuous ψ →
      Continuous (sweep (X := fun _ : I => G) (flip ν ρ) L ψ) ∧ E y (sweep (X := fun _ : I => G) (flip ν ρ) L ψ) = E y ψ := by
    intro L
    induction L with
    | nil => exact fun _ y ψ hψ => ⟨hψ, rfl⟩
    | cons i L ih =>
      intro hL y ψ hψ
      have h1 := ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)) y (flip ν ρ i ψ) (flip_cont ν hρ hp i hψ)
      exact ⟨h1.1, h1.2.trans (mean_ov_flip ν hρ hp y (hL i (List.mem_cons_self ..)) hψ)⟩
  have hit : ∀ (K : ℕ) (y : I → G),
      Continuous ((sweep (X := fun _ : I => G) (flip ν ρ) J.toList)^[K] φ) ∧
        E y ((sweep (X := fun _ : I => G) (flip ν ρ) J.toList)^[K] φ) = E y φ := by
    intro K y
    induction K with
    | zero => exact ⟨hφ, rfl⟩
    | succ K ih =>
      rw [iterate_succ_apply']
      have h1 := hsw J.toList (fun i hi => Finset.mem_toList.1 hi) y _ ih.1
      exact ⟨h1.1, h1.2.trans ih.2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, -, hosc, hsum⟩ := leak hfl hC0 hw1 hW hwW hα0 hα hrow J.toList J.nodup_toList (by simp) hφ hℓ hℓ0
    (ε := ε / 2) (by linarith)
  set ψ := (sweep (X := fun _ : I => G) (flip ν ρ) J.toList)^[K] φ with hψ
  have hclose : ∀ y₁, |E y₁ ψ - ψ y| ≤ ε / 2 + mass w ℓ / W := fun y₁ => by
    have c0 := continuous_ov (G := G) J y₁
    have h1 := abs_mean_sub_le (Measure.pi fun _ : I => ν) (hρ.comp c0) (fun _ => hp _) ((hit K y).1.comp c0)
      (continuous_const (y := ψ y)) (d := ε / 2 + mass w ℓ / W) fun z => (osc_le_sum hosc _ _).trans hsum
    rwa [mean_const (Measure.pi fun _ : I => ν) (hρ.comp c0) (fun _ => hp _)] at h1
  have h1 := hclose y
  have h2 := hclose y'
  rw [(hit K y).2] at h1
  rw [(hit K y').2] at h2
  show |E y φ - E y' φ| ≤ _
  rw [abs_sub_comm] at h2
  calc |E y φ - E y' φ| ≤ |E y φ - ψ y| + |ψ y - E y' φ| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end one

end RH.SpectralWeight

#print axioms RH.SpectralWeight.boundary_decay
