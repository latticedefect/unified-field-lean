import Vendor.Whole.Dec25.SpectralWeight.WilsonInfluence

/-!
# Plaquette correlations decay with constants that do not depend on the side of the torus

* `slicePlaq x j`: the action density of a spatial plaquette, a continuous function of the slice, `‖·‖ ≤ 2`.
* **`plaquette_decay`**: for `SU(N)`, `0 ≤ β ≤ 1/14`, and **`plaquette_decay_two`** for `SU(2)`, `0 ≤ β ≤ 1/8`: in the vacuum of
  the 4D transfer operator the two-point function of any two spatial plaquettes at time distance `t`, minus the product of
  their means, is at most `4 e^{-δ t}`, with one `δ` for every side `L ≥ L₀`.

`plaquette_decay` is `RH.TransferCluster.uniformGap_cluster` at the gaps of this folder. It is a statement about the vacuum of the
transfer operator (time extent infinite). The doubling defect of a finite torus is in `DoublingDefect.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 RH.TransferOperator RH.HurwitzGauge

variable {N n L : ℕ} [NeZero L]

/-- The action density of the spatial plaquette at `x` in the plane `j`. -/
def slicePlaq (x : SliceSite L) (j : Fin 3) : C(SliceConfig N L, ℝ) :=
  ⟨fun U => plaq N (slicePlaquette U x (pl1 j) (pl2 j)), by
    unfold slicePlaquette; exact (continuous_plaq N).comp (by fun_prop)⟩

theorem norm_slicePlaq_le (x : SliceSite L) (j : Fin 3) : ‖slicePlaq (N := N) x j‖ ≤ 2 :=
  (ContinuousMap.norm_le _ two_pos.le).2 fun U => by
    show |plaq N _| ≤ 2
    rw [abs_of_nonneg (plaq_nonneg N _)]; exact plaq_le_two N _

/-- The decay of the plaquette two-point function of the vacuum, with one rate at every large side. -/
def PlaquetteDecay (N : ℕ) (β : ℝ) : Prop :=
  ∃ δ > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ (lam : ℝ) (Ω : C(SliceConfig N L, ℝ)), 0 < lam ∧
    act (sliceHaar N L) (transferKernel N L β) Ω = lam • Ω ∧ ∫ U, Ω U * Ω U ∂sliceHaar N L = 1 ∧
      ∀ (x y : SliceSite L) (j k : Fin 3) (t : ℕ),
        |chainZ (sliceHaar N L) (transferKernel N L β) t (slicePlaq x j * Ω) (slicePlaq y k * Ω) / lam ^ t -
          (∫ U, slicePlaq x j U * Ω U ^ 2 ∂sliceHaar N L) * (∫ U, slicePlaq y k U * Ω U ^ 2 ∂sliceHaar N L)| ≤
          4 * Real.exp (-δ * t)

theorem plaquetteDecay_of_uniformGap {β : ℝ} (h : UniformGap N β) : PlaquetteDecay N β := by
  obtain ⟨δ, hδ, L₀, hL⟩ := RH.TransferCluster.uniformGap_cluster h
  refine ⟨δ, hδ, L₀, fun L _ hL₀ => ?_⟩
  obtain ⟨lam, Ω, hl, hact, h1, hc⟩ := hL L hL₀
  refine ⟨lam, Ω, hl, hact, h1, fun x y j k t => (hc _ _ t).trans ?_⟩
  have h2 := mul_le_mul (norm_slicePlaq_le (N := N) x j) (norm_slicePlaq_le (N := N) y k) (norm_nonneg _) two_pos.le
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-δ * t)).le
  linarith

/-- **`SU(N)`, `0 ≤ β ≤ 1/14`.** -/
theorem plaquette_decay (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) : PlaquetteDecay N β :=
  plaquetteDecay_of_uniformGap (uniformGap_fourteenth N hβ h)

/-- **`SU(2)`, `0 ≤ β ≤ 1/8`.** -/
theorem plaquette_decay_two {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : PlaquetteDecay 2 β :=
  plaquetteDecay_of_uniformGap (uniformGap_two_eighth hβ h)

end RH.SpectralWeight

#print axioms RH.SpectralWeight.plaquette_decay
#print axioms RH.SpectralWeight.plaquette_decay_two
