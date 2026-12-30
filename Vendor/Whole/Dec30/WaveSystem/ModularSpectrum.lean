import Vendor.Whole.Dec30.WaveSystem.TrackH1.Eigen
import Vendor.Whole.Dec30.WaveSystem.TrackH2.Pole
import Vendor.Whole.Dec30.WaveSystem.Resonances

/-!
# `ModularSpectrum` for the Lax–Phillips system of the modular surface

Wave system (`dag/plans/2026-12-30_wave_system.md`), layer L5 complete: the join of Tracks H1, H2 and `Resonances.lean`.

**Tree hits used by name.**
* Track H1 (`RH.WaveSystem.TrackH1`): **`isEigen_iff_orth`** (`surface.IsEigen μ ↔ Re μ < 0 ∧ resL(½ − μ̄)` is orthogonal to `scat` of
  every `g ∈ L²(−∞, 0] ∩ expLᗮ`: on `K` the compressed group is the truncated shift, whose eigenvectors are these exponentials),
  `half_lt_re_of`.
* Track H2 (`RH.WaveSystem.TrackH2`): **`modular_of_orth`** (that orthogonality gives a pole `s` of `φ` in `0 < Re s < ½` with
  `μ = s − ½`: `⟪resL s₀, scat g⟫ = φ(s₀)⟪resL s₀, g⟫`, the explicit test vector `gT`, the exclusion of `s₀ = 1` by
  `⟪expL, scat gT⟫ = 3/(4π)`, and zeros of `φ` reflected to poles).
* `Resonances.lean`: **`surface_modularSpectrum_mpr`** (every resonance is an eigenvalue).
* Track G2: `surface`, `surface_rh_iff_vertical`, `surface_rh_iff_decay` (the tree's `rh_iff_LP_vertical`, `rh_iff_LP_decay` for
  `surface`, given `ModularSpectrum`).
* `RH.Paths.Scattering.isPole_phi_iff` (poles of `φ` in the strip are the `s` with `ζ(2s) = 0`); `RH.Physics.rh` (the tree's RH).
* The open declaration this closes: `laxPhillips_modular_exists` (`intake/raw/plans_2026-11-01/scattering/Scattering.lean:1219`,
  cut from the vendored `Vendor/Nov01/Scattering.lean` as open), whose docstring asks for `H` the automorphic energy space of
  `SL₂(ℤ)\ℍ` and `D±` the data outgoing / incoming in the cusp: here `H = En` (the energy space of the even continuous spectrum)
  and `D±` the closed spans of the cusp waves (TrackG2 `closure_span_outData`, `closure_span_inData`).

**Here.**
* **`surface_modularSpectrum`**: the eigenvalues of the surface's Lax–Phillips semigroup are exactly `s − ½`, `s` a pole of `φ` in
  `0 < Re s < ½`.
* **`surface_isEigen_iff_zeta`**: `surface.IsEigen μ ↔ ∃ ρ, ζ(ρ) = 0, 0 < Re ρ < 1, μ = ρ/2 − ½`.
* **`laxPhillips_modular_exists`**: the original open statement, word for word.
* **`surface_rh_iff_vertical`**, **`surface_rh_iff_decay`**: RH ⟺ the surface's Lax–Phillips spectrum lies on `Re μ = −¼` ⟺ every
  eigenmode decays like `e^{−t/4}`, with no hypothesis left.
* **`surface_spectrum_vertical`**: with the tree's RH, every eigenvalue has `Re μ = −¼`.

**What it teaches.** The space of lattices carries its own scattering system: the wave equation on its even continuous spectrum,
with incoming and outgoing data the waves entering and leaving the cusp. Its compressed semigroup has as eigenvalues exactly the
zeros of `ζ`, halved and shifted, `ρ/2 − ½`, nothing put in by hand. On `K` the semigroup is the truncated shift, so its
eigenvectors are exponentials; an exponential survives in `K` exactly when the scattering coefficient `φ` vanishes at its point;
and `φ`'s zeros on `Re s > ½` are the reflections of its poles `ρ/2`. RH is then the statement that the space of lattices rings
down at one rate, `e^{−t/4}`.

**What is not here.** Completeness of the resonance vectors in `K` (the full model-space decomposition; not needed for
`ModularSpectrum`); the odd sector (no continuous spectrum, done in `BilliardBound`/`WaveBasis`) and the even cusp forms (2a step 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex
open RH.WaveSystem.TrackF2 (En)
open RH.WaveSystem.TrackG2 (surface)
open RH.Paths.Scattering (phi IsPole)

/-- **`ModularSpectrum` for the Lax–Phillips system of the modular surface.** -/
theorem surface_modularSpectrum : surface.ModularSpectrum := fun μ =>
  ⟨fun h => by
    obtain ⟨hμ, horth⟩ := (TrackH1.isEigen_iff_orth μ).1 h
    exact TrackH2.modular_of_orth (TrackH1.half_lt_re_of hμ) horth,
   surface_modularSpectrum_mpr μ⟩

/-- **The spectrum is the zeros of `ζ`**: `surface.IsEigen μ ↔ μ = ρ/2 − ½` for a nontrivial zero `ρ`. -/
theorem surface_isEigen_iff_zeta (μ : ℂ) :
    surface.IsEigen μ ↔ ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ μ = ρ / 2 - 1 / 2 := by
  rw [surface_modularSpectrum μ]
  constructor
  · rintro ⟨s, h0, h1, hs, rfl⟩
    refine ⟨2 * s, (RH.Paths.Scattering.isPole_phi_iff h0 h1).1 hs, ?_, ?_, by ring⟩ <;>
      simp [Complex.mul_re] <;> linarith
  · rintro ⟨ρ, hz, h0, h1, rfl⟩
    have hr : (ρ / 2).re = ρ.re / 2 := by simp
    have hs0 : 0 < (ρ / 2).re := by rw [hr]; linarith
    have hs1 : (ρ / 2).re < 1 / 2 := by rw [hr]; linarith
    refine ⟨ρ / 2, hs0, hs1, (RH.Paths.Scattering.isPole_phi_iff hs0 hs1).2 ?_, rfl⟩
    rwa [show 2 * (ρ / 2) = ρ by ring]

/-- **The open declaration of the scattering file, closed** (`laxPhillips_modular_exists`), with `H` the automorphic energy space
of the even continuous spectrum and `D±` the cusp data. -/
theorem laxPhillips_modular_exists :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (L : RH.Paths.Scattering.LaxPhillips H), L.ModularSpectrum :=
  ⟨En, inferInstance, inferInstance, inferInstance, surface, surface_modularSpectrum⟩

/-- **RH ⟺ the surface's Lax–Phillips spectrum lies on `Re μ = −¼`**, with no hypothesis left. -/
theorem surface_rh_iff_vertical : RiemannHypothesis ↔ ∀ μ : ℂ, surface.IsEigen μ → μ.re = -1 / 4 :=
  TrackG2.surface_rh_iff_vertical surface_modularSpectrum

/-- **RH ⟺ every eigenmode of the surface's Lax–Phillips semigroup decays like `e^{−t/4}`**, with no hypothesis left. -/
theorem surface_rh_iff_decay :
    RiemannHypothesis ↔ ∀ (μ : ℂ) (x : En), x ∈ surface.K → x ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → surface.Z t x = Complex.exp (μ * t) • x) →
      ∀ t : ℝ, 0 ≤ t → ‖surface.Z t x‖ ≤ Real.exp (-t / 4) * ‖x‖ :=
  TrackG2.surface_rh_iff_decay surface_modularSpectrum

/-- **With the tree's RH, the space of lattices rings down at one rate**: every eigenvalue has `Re μ = −¼`. -/
theorem surface_spectrum_vertical : ∀ μ : ℂ, surface.IsEigen μ → μ.re = -1 / 4 :=
  surface_rh_iff_vertical.1 RH.Physics.rh

end RH.WaveSystem
