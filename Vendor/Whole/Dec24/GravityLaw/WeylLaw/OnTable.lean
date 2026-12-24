import Vendor.Whole.Dec24.GravityLaw.WeylLaw
import Vendor.Whole.Dec24.GravityLaw.WaveBasis

/-!
# Weyl's law for the complete set of Hecke waves of the table

`table_weyl_law`: there is a Hilbert basis of `L²(tile)` made of Hecke waves (`RH.GravityLaw.WaveBasis.exists_waveBasis`),
and for every such basis, whatever its index set, the number `N(T)` of its waves with `|Im s_j| ≤ T` is finite, within
`23 T^{5/3}` of `T²/24` for `T ≥ 1`, and `N(T)/T² → area(tile)/(4π) = 1/24`.

On the proof path: the count of the quantum states of Einstein's equations near a singularity, at one point of space.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set Filter RH.BilliardBound

open scoped Real

/-- Weyl's law for any Hilbert basis of Hecke waves in the sense of `RH.GravityLaw.WaveBasis`. -/
theorem weyl_of_waveBasis {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
    (h : WaveBasis.IsWaveBasis b ψ s lam) :
    (∀ T : ℝ, {j | |(s j).im| ≤ T}.Finite) ∧
    (∀ T : ℝ, 1 ≤ T → |(waveCount s T : ℝ) - T ^ 2 / 24| ≤ 23 * T ^ (5 / 3 : ℝ)) ∧
    Tendsto (fun T : ℝ => (waveCount s T : ℝ) / T ^ 2) atTop (nhds (1 / 24)) :=
  ⟨finite_waves b (fun i => (h i).wave) fun i => (h i).rep,
    fun _ hT => weyl_remainder b (fun i => (h i).wave) (fun i => (h i).rep) hT,
    weyl_law b (fun i => (h i).wave) fun i => (h i).rep⟩

/-- **Weyl's law on the table**, for a basis that exists. -/
theorem table_weyl_law : ∃ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    WaveBasis.IsWaveBasis b ψ s lam ∧ (∀ T : ℝ, {j | |(s j).im| ≤ T}.Finite) ∧
    (∀ T : ℝ, 1 ≤ T → |(waveCount s T : ℝ) - T ^ 2 / 24| ≤ 23 * T ^ (5 / 3 : ℝ)) ∧
    Tendsto (fun T : ℝ => (waveCount s T : ℝ) / T ^ 2) atTop
      (nhds ((volume : Measure UpperHalfPlane).real tile / (4 * π))) := by
  obtain ⟨b, ψ, s, lam, h, -⟩ := WaveBasis.exists_waveBasis
  have h1 := weyl_of_waveBasis h
  exact ⟨b, ψ, s, lam, h, h1.1, h1.2.1, weyl_law_area b (fun i => (h i).wave) fun i => (h i).rep⟩

end RH.GravityLaw.WeylLaw
