import Vendor.Whole.Dec30.WaveSystem.TrackE1.HalfLine
import Vendor.Whole.Dec30.WaveSystem.TrackE2.Join

/-!
# Layer 2c complete: the even continuous spectrum of the space of lattices, diagonalised

Wave system (`dag/plans/2026-12-30_wave_system.md`), the join of Tracks E1 and E2.

**Tree hits used by name.**
* Track E1 (`RH.WaveSystem.TrackE1`): `Hc` (the continuous subspace: the closed span of the pseudo-Eisenstein series orthogonal to
  the constants), `cusp`, **`decomp_three`** (`(ℂ ∙ 1) ⊔ Hc ⊔ cusp = ⊤`, pairwise orthogonal), `cconst`, `Qv`, `QcL`, `Qv_mem_Hc`,
  `denseRange_QcL`, **`eisTransform : Hc →ₗᵢ L²(ℝ)`** with `eisTransform_pseis_ae` (`Ψ_P − c_P·1 ↦ (8π)^{−½} eisT P`),
  `range_eisTransform` (onto the functions with `F(−t) = φ(½ + it) F(t)`), **`eisHalf : Hc ≃ₗᵢ L²(ℝ₊)`** with `eisHalf_pseis_ae`
  (`↦ (4π)^{−½} eisT P` on `t > 0`).
* Track E2 (`RH.WaveSystem.TrackE2`): `pseisS` (the smooth pseudo-Eisenstein series), `lap_pseisS` (`ΔΨ_P = Ψ_{P.lap}`),
  `memLp_lap_pseisS`, `toLp_lap_pseisS` (the class of `ΔΨ_P` is `pseisH P.lap`), `eisT_lap` (`eisT P.lap = (¼ + t²) eisT P`),
  `hhat_lap_one` (`ĥ_{P.lap}(1) = 0`).

**Here.**
* `cconst_lap`, **`Qv_lap`**: `Ψ_{P.lap}` has no constant part, and its mean-free part is the class of `ΔΨ_P`.
* **`eisTransform_lap`**: `𝓔(ΔΨ_P)(t) = (¼ + t²) 𝓔(Ψ_P − c_P·1)(t)` for a.e. `t`; **`eisHalf_lap`**: the same on `L²(ℝ₊)`.
* **`continuous_spectrum`**: `L²(tile) = ℂ·1 ⊕ Hc ⊕ cusp`, and a unitary `U : Hc ≃ₗᵢ L²(ℝ₊)` which on the dense family
  `Ψ_P − c_P·1` is `(4π)^{−½}` times the Eisenstein transform and turns the Laplacian into multiplication by `¼ + t²`.

**What it teaches.** The even continuous spectrum of the space of lattices is one copy of `L²(ℝ₊, dt)`, and the Laplacian is
multiplication by `¼ + t²` on it: each eigenvalue in `[¼, ∞)` once, the bottom `¼` where the two cusp exponents `s` and `1 − s`
meet. Everything else in the even half is the constants and the cusp forms. This is the continuous part of the Roelcke–Selberg
decomposition, and the translation representation layer L3 needs: the wave equation `u_tt = −(Δ − ¼)u` becomes
`û_tt = −t² û`, free waves `e^{±itτ}` on the half line in the spectral variable.

**What is not here.** `Δ` as an unbounded self-adjoint operator on all of `Hc` (its closure from the dense family); the discrete
spectrum of `cusp` (layer 2a, step 4); the wave group (L3).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex MeasureTheory Set
open scoped Real
open RH.BilliardBound (H tile)
open RH.WaveSystem.TrackD1 (pseisH oneH)

/-- **`Δ` kills the constant part**: `c_{P.lap} = (3/π) ĥ_{P.lap}(1) = 0`. -/
theorem cconst_lap (P : Profile) : TrackE1.cconst P.lap = 0 := by
  rw [TrackE1.cconst, TrackE2.hhat_lap_one, mul_zero]

/-- **The mean-free part of `Ψ_{P.lap}` is the class of `ΔΨ_P`.** -/
theorem Qv_lap (P : Profile) : TrackE1.Qv P.lap = (TrackE2.memLp_lap_pseisS P).toLp _ := by
  rw [TrackE1.Qv, cconst_lap, zero_smul, sub_zero, TrackE2.toLp_lap_pseisS]

theorem QcL_eq (P : Profile) :
    TrackE1.QcL P = ⟨pseisH P - TrackE1.cconst P • oneH, TrackE1.Qv_mem_Hc P⟩ := Subtype.ext rfl

/-- **In the Eisenstein transform the Laplacian is multiplication by `¼ + t²`**:
`𝓔(Ψ_{P.lap} − 0)(t) = (¼ + t²) 𝓔(Ψ_P − c_P·1)(t)` for a.e. `t`. -/
theorem eisTransform_lap (P : Profile) :
    (TrackE1.eisTransform (TrackE1.QcL P.lap) : ℝ → ℂ) =ᵐ[volume]
      fun t => ((1 / 4 + t ^ 2 : ℝ) : ℂ) * TrackE1.eisTransform (TrackE1.QcL P) t := by
  rw [QcL_eq, QcL_eq]
  filter_upwards [TrackE1.eisTransform_pseis_ae P.lap, TrackE1.eisTransform_pseis_ae P] with t h1 h2
  rw [h1, h2, TrackE2.eisT_lap]
  ring

/-- **The same on the half line**: under `eisHalf : Hc ≃ₗᵢ L²(ℝ₊)`, `Δ` is multiplication by `¼ + t²`. -/
theorem eisHalf_lap (P : Profile) :
    (TrackE1.eisHalf (TrackE1.QcL P.lap) : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun t => ((1 / 4 + t ^ 2 : ℝ) : ℂ) * TrackE1.eisHalf (TrackE1.QcL P) t := by
  rw [QcL_eq, QcL_eq]
  filter_upwards [TrackE1.eisHalf_pseis_ae P.lap, TrackE1.eisHalf_pseis_ae P] with t h1 h2
  rw [h1, h2, TrackE2.eisT_lap]
  ring

/-- **The even continuous spectrum of the space of lattices, diagonalised.** `L²(tile) = ℂ·1 ⊕ Hc ⊕ cusp`; and there is a unitary
`U : Hc ≃ₗᵢ L²(ℝ₊)` such that, on the dense family `Ψ_P − c_P·1` (`denseRange_QcL`), `U` is `(4π)^{−½}` times the Eisenstein
transform `eisT P`, the class of `ΔΨ_P` is the image of `P.lap` in that family, and `U` turns `Δ` into multiplication by
`¼ + t²`. -/
theorem continuous_spectrum :
    (ℂ ∙ oneH) ⊔ TrackE1.Hc ⊔ cusp = ⊤ ∧ DenseRange TrackE1.QcL ∧
      ∃ U : TrackE1.Hc ≃ₗᵢ[ℂ] TrackE1.L2p, ∀ P : Profile,
        (U (TrackE1.QcL P) : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
            (fun t => ((Real.sqrt (4 * π))⁻¹ : ℂ) * eisT P t) ∧
          ((TrackE1.QcL P.lap : TrackE1.Hc) : H) = (TrackE2.memLp_lap_pseisS P).toLp _ ∧
          (U (TrackE1.QcL P.lap) : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
            (fun t => ((1 / 4 + t ^ 2 : ℝ) : ℂ) * U (TrackE1.QcL P) t) := by
  refine ⟨TrackE1.decomp_three, TrackE1.denseRange_QcL, TrackE1.eisHalf, fun P => ⟨?_, ?_, eisHalf_lap P⟩⟩
  · rw [QcL_eq]
    exact TrackE1.eisHalf_pseis_ae P
  · rw [TrackE1.coe_QcL]
    exact Qv_lap P

end RH.WaveSystem
