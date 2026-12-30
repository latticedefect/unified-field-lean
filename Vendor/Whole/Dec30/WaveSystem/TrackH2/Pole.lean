import Vendor.Whole.Dec30.WaveSystem.TrackH2.AtOne

/-!
# Wave system, the `⇒` half, Track H2, module 5: from a zero of `φ` right of `½` to a pole in the strip

**Tree hits used by name** (found-table in module 1).
* `Definitions/Def_RH_Triangle_Scattering.lean`: `phi` (`φ(s) = Λ(2s − 1)/Λ(2s)`), `IsPole`, `LaxPhillips.ModularSpectrum`
  (its right side `∃ s, 0 < Re s < ½ ∧ IsPole φ s ∧ μ = s − ½` is the conclusion of `modular_of_orth`).
* `Vendor/Nov01/Scattering.lean`: **`Λ_ne_zero_of_one_le_re`** (`Λ ≠ 0` on `Re ≥ 1`), **`zeta_eq_zero_iff_Λ`**,
  **`isPole_phi_iff_vendored`** (in `0 < Re s < ½`: `IsPole φ s ↔ ζ(2s) = 0`).
* `Vendor/Nov01/XiConj.lean`: **`completedRiemannZeta_conj_vendored`** (`Λ(s̄) = conj Λ(s)`); Mathlib's
  `completedRiemannZeta_one_sub` (`Λ(1 − s) = Λ(s)`).
* Module 3: **`phi_eq_zero_of_orth`**. Module 4: **`not_orth_one`**.
* Read: `TrackH1/Eigen.lean`, `isEigen_iff_orth` and `half_lt_re_of` (an eigenvalue `μ` of `surface` is exactly a `μ` with
  `Re μ < 0` and `resL (½ − μ̄) ⊥ scat g` for every admissible `g`); `modular_of_orth` takes that hypothesis verbatim
  (with `TrackG1.expL`, which is `TrackG2.expL` by `rfl`).

**Here.**
* `completed_two_mul_ne`: `Λ(2s₀) ≠ 0` for `Re s₀ > ½`; **`completed_eq_zero_of_phi`**: so `φ(s₀) = 0` means
  `Λ(2s₀ − 1) = 0`.
* **`re_lt_one_of_phi_zero`**: `φ(s₀) = 0`, `Re s₀ > ½` ⟹ `Re s₀ < 1` (`Λ(2s₀ − 1) ≠ 0` for `Re(2s₀ − 1) ≥ 1`).
* **`pole_of_phi_zero`**: then `s = 1 − s̄₀` has `0 < Re s < ½`, `IsPole φ s`, and `s − ½ = ½ − s̄₀`
  (`Λ(2s) = Λ(1 − conj(2s₀ − 1)) = conj Λ(2s₀ − 1) = 0`, so `ζ(2s) = 0`).
* **`ne_one_of_orth`**, **`pole_of_orth`**: if `resL s₀ ⊥ scat g` for every admissible `g` (`Re s₀ > ½`, nothing else
  assumed), then `s₀ ≠ 1`, `φ(s₀) = 0`, `Re s₀ < 1`, and `1 − s̄₀` is a pole in the strip.
* **`modular_of_orth`**: for `Re μ < 0` and `resL (½ − μ̄) ⊥ scat g` for every admissible `g`:
  `∃ s, 0 < Re s ∧ Re s < ½ ∧ IsPole φ s ∧ μ = s − ½`, `ModularSpectrum`'s right side, with `s = ½ + μ`.

**What is not here.** The assembly with H1's `isEigen_iff_orth` into `surface.ModularSpectrum` (the coordinator's).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH2

open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate InnerProductSpace

open RH.WaveSystem.TrackB (L2R DmL2)
open RH.WaveSystem.TrackF2 (scat)
open RH.WaveSystem.TrackG1 (resL expL)
open RH.Paths.Scattering (phi IsPole)

/-- `Λ(2s₀) ≠ 0` for `Re s₀ > ½`. -/
theorem completed_two_mul_ne {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) : completedRiemannZeta (2 * s₀) ≠ 0 :=
  RH.Paths.Scattering.Λ_ne_zero_of_one_le_re (by simp [Complex.mul_re]; linarith)

/-- **A zero of `φ` right of `½` is a zero of the numerator**: `Λ(2s₀ − 1) = 0`. -/
theorem completed_eq_zero_of_phi {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (h0 : phi s₀ = 0) :
    completedRiemannZeta (2 * s₀ - 1) = 0 := by
  unfold phi at h0
  exact (div_eq_zero_iff.mp h0).resolve_right (completed_two_mul_ne hs₀)

/-- **`φ` has no zeros on `Re s ≥ 1`**: a zero with `Re s₀ > ½` has `Re s₀ < 1`. -/
theorem re_lt_one_of_phi_zero {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (h0 : phi s₀ = 0) : s₀.re < 1 := by
  by_contra hle
  push Not at hle
  exact RH.Paths.Scattering.Λ_ne_zero_of_one_le_re (s := 2 * s₀ - 1) (by simp [Complex.mul_re]; linarith)
    (completed_eq_zero_of_phi hs₀ h0)

/-- **From a zero to a pole**: `φ(s₀) = 0`, `Re s₀ > ½` ⟹ `½ < Re s₀ < 1`, and `s = 1 − s̄₀` is a pole of `φ` in
`0 < Re s < ½` with `s − ½ = ½ − s̄₀`. -/
theorem pole_of_phi_zero {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (h0 : phi s₀ = 0) :
    s₀.re < 1 ∧ 0 < (1 - conj s₀).re ∧ (1 - conj s₀).re < 1 / 2 ∧ IsPole phi (1 - conj s₀) ∧
      (1 - conj s₀) - 1 / 2 = 1 / 2 - conj s₀ := by
  have hlt := re_lt_one_of_phi_zero hs₀ h0
  have hre : (1 - conj s₀).re = 1 - s₀.re := by simp
  refine ⟨hlt, by rw [hre]; linarith, by rw [hre]; linarith, ?_, by ring⟩
  rw [RH.Paths.Scattering.isPole_phi_iff_vendored (by rw [hre]; linarith) (by rw [hre]; linarith),
    RH.Paths.Scattering.zeta_eq_zero_iff_Λ (by simp [Complex.mul_re]; linarith)]
  have e : 2 * (1 - conj s₀) = 1 - conj (2 * s₀ - 1) := by
    simp only [map_sub, map_mul, map_ofNat, map_one]
    ring
  rw [e, completedRiemannZeta_one_sub, RH.Thesis.Xi.completedRiemannZeta_conj_vendored,
    completed_eq_zero_of_phi hs₀ h0, map_zero]

/-- **The orthogonality excludes `s₀ = 1`.** -/
theorem ne_one_of_orth {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re)
    (h : ∀ g : L2R, g ∈ DmL2 → ⟪expL, g⟫_ℂ = 0 → ⟪resL s₀ hs₀, scat g⟫_ℂ = 0) : s₀ ≠ 1 := by
  rintro rfl
  exact not_orth_one hs₀ h

/-- **Step 3 and step 4 of the `⇒` half**: if `resL s₀ ⊥ scat g` for every `g ∈ L²(−∞, 0]` with `⟪expL, g⟫ = 0`
(`Re s₀ > ½`, nothing else), then `s₀ ≠ 1`, `φ(s₀) = 0`, `Re s₀ < 1`, and `1 − s̄₀` is a pole of `φ` in the strip. -/
theorem pole_of_orth {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re)
    (h : ∀ g : L2R, g ∈ DmL2 → ⟪expL, g⟫_ℂ = 0 → ⟪resL s₀ hs₀, scat g⟫_ℂ = 0) :
    s₀ ≠ 1 ∧ phi s₀ = 0 ∧ s₀.re < 1 ∧ 0 < (1 - conj s₀).re ∧ (1 - conj s₀).re < 1 / 2 ∧
      IsPole phi (1 - conj s₀) ∧ (1 - conj s₀) - 1 / 2 = 1 / 2 - conj s₀ := by
  have h1 := ne_one_of_orth hs₀ h
  have h0 := phi_eq_zero_of_orth hs₀ h1 h
  exact ⟨h1, h0, pole_of_phi_zero hs₀ h0⟩

/-- **`ModularSpectrum`'s right side from the orthogonality**: for `Re μ < 0` with `resL (½ − μ̄) ⊥ scat g` for every
admissible `g`, `μ = s − ½` for the pole `s = ½ + μ` of `φ` in `0 < Re s < ½`. The hypothesis is the right side of H1's
`isEigen_iff_orth`. -/
theorem modular_of_orth {μ : ℂ} (hs : 1 / 2 < (1 / 2 - conj μ).re)
    (h : ∀ g : L2R, g ∈ DmL2 → ⟪expL, g⟫_ℂ = 0 → ⟪resL (1 / 2 - conj μ) hs, scat g⟫_ℂ = 0) :
    ∃ s : ℂ, 0 < s.re ∧ s.re < 1 / 2 ∧ IsPole phi s ∧ μ = s - 1 / 2 := by
  obtain ⟨-, -, -, h0, h1, hp, -⟩ := pole_of_orth hs h
  refine ⟨1 - conj (1 / 2 - conj μ), h0, h1, hp, ?_⟩
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp only [map_sub, map_div₀, map_one, h2, Complex.conj_conj]
  ring

end RH.WaveSystem.TrackH2
