import Vendor.Whole.Dec30.WaveSystem.TrackL2.Energy

/-!
# Track L2 (L6b), module 9: the statement for the assembly (L6d)

The found table for Track L2 is in `TrackL2/Packet.lean`. This module collects modules 3, 4 and 8 for the test vectors of L6a
(`TrackL1.tvec M (modeSet M J Λ) v`), and adds the one join L6d needs to apply them under its hypothesis `cusp = ⊥`:
`mem_Hc_of_cusp_eq_bot` (if there are no even cusp forms, every vector orthogonal to the constants lies in `Hc`; from
`WaveSystem.decomp_pseis`, Track E1's `Kc`, `mem_Hc`).

## Normalisation

`F(t) = testF M A v t = ∫_tile conj E(z, ½ + it) f(z) dμ(z)` (`f = cut M (md M) A v` at `(Re z, Im z)`, `E = TrackC2.Es`,
i.e. `eisCont`), `κ = 1/(2π)`, `eisTransform f = (2π)^{−½} F` a.e.

## Here

* **`mem_Hc_of_cusp_eq_bot`**: `cusp = ⊥ → ⟪1, x⟫ = 0 → x ∈ Hc`.
* **`test_transform`**: for `f = tvec M (modeSet M J Λ) v ∈ Hc`: (0) `eisTransform f = (2π)^{−½} F` a.e.; (1)
  `‖f‖² = (1/2π) ∫ |F|²`; (2) `(¼ + t²)|F|²` integrable and `(1/2π) ∫ (¼ + t²)|F|² ≤ tenergy`, and for `R ≥ 0`
  `(1/2π) ∫_{|t|>R} |F|² ≤ tenergy/(¼ + R²)`.
* **`test_transform_orthonormal`** (3): for an orthonormal family of test vectors in `Hc`, `(1/2π) ∫ conj F_i F_j = δ_{ij}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Real
open RH.BilliardBound (H)
open RH.WaveSystem (cusp)
open RH.WaveSystem.TrackD1 (oneH)
open RH.WaveSystem.TrackE1 (Hc)
open RH.GravityLaw.WeylLaw (Ix)

/-- **With no even cusp forms, `Hc` is everything orthogonal to the constants.** -/
theorem mem_Hc_of_cusp_eq_bot (hc : cusp = ⊥) {x : H} (h1 : inner ℂ oneH x = 0) : x ∈ Hc := by
  rw [TrackE1.mem_Hc]
  refine ⟨?_, h1⟩
  have h := RH.WaveSystem.decomp_pseis
  rw [hc, sup_bot_eq] at h
  rw [TrackE1.Kc, h]
  trivial

/-- **The transform of a test function of L6a** (L6b). For `f = tvec M (modeSet M J Λ) v ∈ Hc` and
`F(t) = ∫_tile conj E(z, ½ + it) f(z) dμ(z)`:
(0) `eisTransform f = (2π)^{−½} F` a.e.; (1) `‖f‖² = (1/2π) ∫ |F|²`; (2) `(¼ + t²)|F|²` is integrable,
`(1/2π) ∫ (¼ + t²) |F|² ≤ tenergy`, and `(1/2π) ∫_{|t| > R} |F|² ≤ tenergy/(¼ + R²)` for `R ≥ 0`. -/
theorem test_transform {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v ∈ Hc) :
    (TrackE1.eisTransform ⟨_, hx⟩ : ℝ → ℂ) =ᵐ[volume]
        (fun t => cTwoPi * testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t) ∧
      ‖RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v‖ ^ 2 =
        1 / (2 * π) * ∫ t, ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2 ∧
      Integrable (fun t => (1 / 4 + t ^ 2) * ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2) ∧
      1 / (2 * π) * ∫ t, (1 / 4 + t ^ 2) * ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2 ≤
        RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v ∧
      ∀ R : ℝ, 0 ≤ R →
        1 / (2 * π) * ∫ t in {t : ℝ | R < |t|}, ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2 ≤
          RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v / (1 / 4 + R ^ 2) := by
  have hA : ∀ α ∈ RH.WaveSystem.TrackL1.modeSet M J Λ, α.1 ∈ RH.GravityLaw.WeylLaw.loBoxes M J :=
    fun _ hα => RH.WaveSystem.TrackL1.modeSet_lo hα
  obtain ⟨h1, h2⟩ := energy_tvec hM J Λ v hx
  exact ⟨eisTransform_tvec hA v hx, plancherel_tvec hA v hx, h1, h2, fun R hR => tail_tvec hM J Λ v hx hR⟩

/-- **(3) Orthonormal test vectors in `Hc` have orthonormal transforms** in `L²(ℝ, dt/2π)`. -/
theorem test_transform_orthonormal {ι : Type*} [DecidableEq ι] (M J : ℕ) (Λ : ℝ) (v : ι → Ix → ℂ)
    (hx : ∀ i, RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) (v i) ∈ Hc)
    (ho : Orthonormal ℂ fun i => RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) (v i)) (i j : ι) :
    (1 / (2 * π) : ℂ) * ∫ t, conj (testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) (v i) t) *
      testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) (v j) t = if i = j then 1 else 0 :=
  orthonormal_testF (fun _ hα => RH.WaveSystem.TrackL1.modeSet_lo hα) v hx ho i j

end RH.WaveSystem.TrackL2
