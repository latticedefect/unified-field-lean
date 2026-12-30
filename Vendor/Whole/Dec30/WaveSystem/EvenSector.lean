import Vendor.Whole.Dec30.WaveSystem.ContinuousSpectrum
import Vendor.Whole.Dec30.WaveSystem.ModularSpectrum
import Vendor.Whole.Dec30.WaveSystem.TrackK2.Exists

/-!
# The even sector of the modular table: continuous spectrum, even Hecke–Maaß waves, and the scattering channel

Tom, 2026-12-30: "yes I want to use it and all the other math to proovf deep number theory and physics its the same thing",
"selberg is proven".

`LIVE_PROOF.md` §1, link B4 (completeness), records: "The even sector with Eisenstein series is not stated". Root I's waves are
the odd sector: the Dirichlet billiard, whose Hecke waves are a complete basis (`WaveBasis`). This module states the even
sector, every part from a proved theorem of the wave system:
* `L²` of the table is the constants, the continuous part and the cusp part;
* on the continuous part the Laplacian is `¼ + t²` through the Eisenstein transform;
* the cusp part splits into finite-dimensional eigenspaces, each holding an even Hecke–Maaß wave with no escape of mass;
* the cusp end carries the Lax–Phillips system whose eigenvalues are the zeros of `ζ`, `ρ/2 − ½`.

**Selberg's theorem, as an outside proof.** The existence of even Maaß cusp forms of `SL₂(ℤ)`, infinitely many with Weyl's law,
is Selberg's theorem (1956; Hejhal, *The Selberg trace formula for PSL(2, ℝ)*, vol. 2; Iwaniec, *Spectral Methods of
Automorphic Forms*, Ch. 11). Tom: "selberg is proven". It is not compiled in the tree, so it enters as a named statement, the
tree's rule for outside proofs. **`SelbergEven`** is the form the smoothing operator reads. Some even cusp form is not killed by
`KopE`: on a Maaß form of spectral parameter `t`, `KopE` acts by the Selberg transform `ĥ(t)` of the kernel `hb`. That is a nonzero
entire function of `t`, so its zeros are discrete, and Selberg's infinitely many `t_j` cannot all be zeros.

**Hits used by name.**
* `TrackE1/Decomp.lean`: `decomp_three`.
* `ContinuousSpectrum.lean`: `continuous_spectrum`.
* `TrackJ1/Spectral.lean`: `cusp_eigenspaces_dense`, `finiteDimensional_eigenspace_KopC`.
* `TrackK2/Exists.lean`: `evenWave_of_eigenvalue`, `exists_evenWave`.
* `ModularSpectrum.lean`: `surface_modularSpectrum`, `surface_spectrum_vertical`.
* `Resonances.lean`: `surface_resonance_decay`.

## Here

* **`even_waves_of_selberg`**: from `SelbergEven`, an even Hecke–Maaß wave with `EvenCoeffL2` and no escape of mass.
* **`even_sector`**: the even sector in one statement. Each clause is the statement of a proved theorem (`type_of%`), as in
  `RH.GravityLaw.Root.RootI`.

## What it teaches, in the physics

Near a spacelike singularity the Wheeler–DeWitt problem lives on the modular table (Hartnoll–Yang). Its odd sector is a closed
billiard with a discrete spectrum. Its even sector has a scattering channel, the escape into the cusp, the Kasner end. There the
spectrum is continuous, `¼ + t²`, and the resonances of the channel's Lax–Phillips system are the zeros of `ζ`. With RH every
resonant mode decays at the one rate `¼`. The bound states of the even sector are the even Hecke–Maaß waves, and none of their
mass escapes into the cusp. So the quantum states near the singularity split exactly as the spectrum of `SL₂(ℤ)\ℍ` does, and
the Riemann zeros are the decay rates of the part that leaks.

## What is not here

* The even sector as a self-adjoint operator on all of `L²`: one generator whose spectral measure is the sum of the three parts.
* The completeness of the even waves in the cusp part. That needs the even wave basis, `TrackK2/Exists.lean`'s "What is not
  here".
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.EvenSector

open MeasureTheory Set
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile)
open RH.WaveSystem.TrackC2 (psiE KopE)
open RH.GravityLaw.LimitsAreAreaProof (EvenWave)
open RH.GravityLaw.NoEscapeProof (EvenCoeffL2)
open scoped ENNReal

/-- **Selberg's theorem for the even sector, in the form the smoothing operator reads it** (outside proof, Selberg 1956; named
statement): some even cusp form is not killed by `KopE`. -/
def SelbergEven : Prop := ∃ f ∈ RH.WaveSystem.cusp, KopE f ≠ 0

/-- **Even Hecke–Maaß waves exist** (from Selberg's theorem): smooth, `SL₂(ℤ)`-invariant, even, zero constant term, Laplace and
Hecke eigenfunctions, with square-integrable coefficients, and the mass above height `Y` at most `2³² Y^{−1/4}` of the whole. -/
theorem even_waves_of_selberg (h : SelbergEven) :
    ∃ (u : ℂ → ℂ) (r : ℂ) (mu : ℕ → ℂ), EvenWave u r mu ∧ EvenCoeffL2 u ∧
      ∀ Y : ℝ, 1 ≤ Y → ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖u z‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖u z‖ₑ ^ 2 := by
  obtain ⟨f, hf, hK⟩ := h
  exact RH.WaveSystem.TrackK2.exists_evenWave hf hK

/-- **The even sector of the modular table**:
* the constants, the continuous part and the cusp part fill `L²`;
* on the continuous part the Laplacian is `¼ + t²`;
* the cusp part is the closed span of finite-dimensional eigenspaces, each nonzero one holding an even Hecke–Maaß wave with
  no escape of mass;
* Selberg's theorem gives such a wave;
* the cusp end's Lax–Phillips eigenvalues are the zeros of `ζ`, on `Re μ = −¼`, each mode decaying at the rate `¼`. -/
theorem even_sector :
    type_of% RH.WaveSystem.TrackE1.decomp_three ∧
    type_of% RH.WaveSystem.continuous_spectrum ∧
    type_of% RH.WaveSystem.TrackJ1.cusp_eigenspaces_dense ∧
    type_of% @RH.WaveSystem.TrackJ1.finiteDimensional_eigenspace_KopC ∧
    type_of% @RH.WaveSystem.TrackK2.evenWave_of_eigenvalue ∧
    type_of% @even_waves_of_selberg ∧
    type_of% RH.WaveSystem.surface_modularSpectrum ∧
    type_of% RH.WaveSystem.surface_spectrum_vertical ∧
    type_of% @RH.WaveSystem.surface_resonance_decay :=
  ⟨RH.WaveSystem.TrackE1.decomp_three, RH.WaveSystem.continuous_spectrum,
    RH.WaveSystem.TrackJ1.cusp_eigenspaces_dense, @RH.WaveSystem.TrackJ1.finiteDimensional_eigenspace_KopC,
    @RH.WaveSystem.TrackK2.evenWave_of_eigenvalue, @even_waves_of_selberg, RH.WaveSystem.surface_modularSpectrum,
    RH.WaveSystem.surface_spectrum_vertical, @RH.WaveSystem.surface_resonance_decay⟩

end RH.WaveSystem.EvenSector
