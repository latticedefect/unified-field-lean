import Vendor.Whole.Dec30.WaveSystem.TrackB.HilbertSum
import Vendor.Whole.Dec30.WaveSystem.TrackB.FiniteLine
import Vendor.Whole.Dec30.LatticeHP.LatticeGenerator
import Theorems.Thm_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_vertical
import Theorems.Thm_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_decay

/-!
# Wave system, Track B, module 5: the cusp model, a Lax–Phillips system with `ModularSpectrum`

Plan: `dag/plans/2026-12-30_wave_system.md`, layer L4 stage 1, instantiated at the resonances of the space of lattices.

## Hits used

* `Vendor/Whole/Dec30/LatticeHP/LatticeGenerator.lean`: `RH.LatticeGenerator.Res` (the poles of `φ = ξ(2s − 1)/ξ(2s)` in
  `0 < Re s < ½`, read off the lattice sum), `resEquiv` (`Res ≃` nontrivial zeros of `ζ`, `s ↦ 2s`), `res_quarter`
  (`Re s = ¼`, from the tree's RH).
* `Definitions/Def_RH_Triangle_Scattering.lean`: `LaxPhillips.ModularSpectrum`.
* `Theorems/Thm_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_vertical.lean`, `..._rh_iff_LP_decay.lean`:
  `LaxPhillips.rh_iff_LP_vertical`, `LaxPhillips.rh_iff_LP_decay` (given `ModularSpectrum`).
* Module `HilbertSum`: `hsLP`, `hsLP_isEigen_iff`, `hsLP_Z`. Module `HalfLine`: `lineLP`, `lineLP_isEigen_imp`. Module
  `FiniteLine`: `lineLP_isEigen_iff_of_finite`, `lineLP_K_of_finite`.

## Results

`cuspRate r = r − ½` for a resonance `r`; `Re (r − ½) < 0` because `Re r < ½` (no RH used).

* **`cuspLP`**: the Lax–Phillips system on `ℓ²(Res, L²(ℝ))`, translations on every line, the profile `e_{r − ½}` on line `r`.
* **`cuspLP_modularSpectrum`**: `cuspLP.ModularSpectrum`. Its eigenvalues are exactly `s − ½` for the poles `s` of `φ` in the
  strip. This is the first `LaxPhillips` system in the tree of which `ModularSpectrum` is a theorem rather than a hypothesis.
* **`cuspLP_isEigen_iff_zeta`**: `IsEigen μ ↔ ∃ ρ`, a nontrivial zero of `ζ`, with `μ = ρ/2 − ½`.
* **`cusp_rh_iff_vertical`**, **`cusp_rh_iff_decay`**: the tree's `rh_iff_LP_vertical`, `rh_iff_LP_decay` hold of `cuspLP`
  with no hypothesis left.
* **`cuspLP_eigen_re`**: every eigenvalue has `Re μ = −¼` (`res_quarter`); `cuspLP_eigenmode`: `Z(t) e_r = e^{(r − ½) t} e_r`,
  so every eigenmode decays at exactly the rate `¼`.
* **`cuspLineLP_isEigen_imp`**: one channel. On the single line `L²(ℝ)` with `Dp = {f supported in [0, ∞), ⊥ e_{r − ½}
  for every resonance r}`, every eigenvalue is `s − ½` for a pole `s` of `φ` in the strip.
* **`cuspFiniteLP_isEigen_iff`**, `cuspFiniteLP_K`: one channel, finitely many resonances. For any finite set `F` of
  resonances, the single line with the profiles `e_{r − ½}`, `r ∈ F`, removed from `Dp` has eigenvalues exactly `r − ½`,
  `r ∈ F`, and `K = span {e_{r − ½} : r ∈ F}`. With `F` the resonances matching the first `N` zeros of `ζ`, this is a
  one-channel Lax–Phillips system whose spectrum is exactly those `N` zeros.

**This is a model** (label as such, per the brief): its waves live on one line per resonance, a direct sum of independent
channels whose rates are put in by hand from `Res`. It realizes the spectral side of Lax–Phillips's theorem for
`SL₂(ℤ)\ℍ` by translations alone; it is not the automorphic wave group of the modular surface.

**What it teaches.** With the tree's RH every eigenmode of the cusp model decays at the single rate `¼`: the zeros of `ζ`, read
as scattering resonances of the space of lattices, are exactly the exponential decay modes of a translation semigroup
compressed between an incoming and an outgoing space, and RH is the statement that they all decay together.

## What is not here

* The identification of `cuspLP` with the automorphic wave group of `SL₂(ℤ)\ℍ` (plan, layers L2c, L3, L5): the
  Eisenstein transform as the translation representation, and the scattering function `φ(½ + iσ)` as the map from incoming
  to outgoing representers.
* The converse in the one-channel system `cuspLineLP` (every resonance is an eigenvalue): it needs minimality of the
  exponentials `e_{r − ½}` in `L²(0, ∞)`, equivalently the Blaschke condition for the matching points of the half-plane,
  which needs the Paley–Wiener/Hardy-space theory absent from Mathlib and the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackB

open RH.Paths.Scattering RH.LatticeGenerator

/-- The decay rate of a resonance: `r − ½`. -/
def cuspRate (r : Res) : ℂ := r.1 - 1 / 2

theorem cuspRate_re (r : Res) : (cuspRate r).re < 0 := by
  have := r.2.2.1
  simp only [cuspRate, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
  linarith

/-- **The cusp model**: one line of `L²(ℝ)` per resonance of the space of lattices, translations on every line, the profile
`1_{x ≥ 0} e^{conj(r − ½) x}` on line `r`. A model: independent channels, rates from `Res`. -/
def cuspLP : LaxPhillips (HS Res) := hsLP cuspRate cuspRate_re

/-- **`ModularSpectrum` holds for the cusp model**: its eigenvalues are exactly `s − ½`, `s` a pole of `φ` in `0 < Re s < ½`. -/
theorem cuspLP_modularSpectrum : cuspLP.ModularSpectrum := by
  intro ν
  rw [cuspLP, hsLP_isEigen_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, rfl⟩
  · rintro ⟨s, h0, h1, hs, rfl⟩
    exact ⟨⟨s, h0, h1, hs⟩, rfl⟩

/-- **The eigenvalues are the zeros of `ζ`**: `IsEigen μ ↔ μ = ρ/2 − ½` for a nontrivial zero `ρ`. -/
theorem cuspLP_isEigen_iff_zeta (μ : ℂ) :
    cuspLP.IsEigen μ ↔ ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ μ = ρ / 2 - 1 / 2 := by
  rw [cuspLP, hsLP_isEigen_iff]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨hz, h0, h1⟩ := (resEquiv r).2
    exact ⟨2 * r.1, hz, h0, h1, by simp [cuspRate]⟩
  · rintro ⟨ρ, hz, h0, h1, rfl⟩
    exact ⟨resEquiv.symm ⟨ρ, hz, h0, h1⟩, rfl⟩

/-- **RH ⟺ the cusp model's spectrum is on `Re μ = −¼`** (the tree's `rh_iff_LP_vertical`, its hypothesis now proved). -/
theorem cusp_rh_iff_vertical : RiemannHypothesis ↔ ∀ μ : ℂ, cuspLP.IsEigen μ → μ.re = -1 / 4 :=
  LaxPhillips.rh_iff_LP_vertical cuspLP cuspLP_modularSpectrum

/-- **RH ⟺ every eigenmode of the cusp model decays at least like `e^{−t/4}`** (the tree's `rh_iff_LP_decay`). -/
theorem cusp_rh_iff_decay :
    RiemannHypothesis ↔ ∀ (μ : ℂ) (x : HS Res), x ∈ cuspLP.K → x ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → cuspLP.Z t x = Complex.exp (μ * t) • x) →
      ∀ t : ℝ, 0 ≤ t → ‖cuspLP.Z t x‖ ≤ Real.exp (-t / 4) * ‖x‖ :=
  LaxPhillips.rh_iff_LP_decay cuspLP cuspLP_modularSpectrum

/-- **Every eigenvalue of the cusp model has `Re μ = −¼`** (`res_quarter`, the tree's RH). -/
theorem cuspLP_eigen_re {μ : ℂ} (h : cuspLP.IsEigen μ) : μ.re = -1 / 4 := by
  obtain ⟨r, rfl⟩ := (hsLP_isEigen_iff cuspRate cuspRate_re μ).1 h
  simp only [cuspRate, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, res_quarter r]
  norm_num

/-- Each resonance is an eigenmode: `Z(t) e_r = e^{(r − ½) t} e_r` for `t ≥ 0`. -/
theorem cuspLP_eigenmode (r : Res) {t : ℝ} (ht : 0 ≤ t) :
    cuspLP.Z t (hsProfile cuspRate cuspRate_re r) =
      Complex.exp ((r.1 - 1 / 2) * t) • hsProfile cuspRate cuspRate_re r :=
  hsLP_Z cuspRate cuspRate_re r ht

/-- **One channel**: on the single line, with every resonance's profile removed from `Dp`. -/
def cuspLineLP : LaxPhillips L2R := lineLP cuspRate cuspRate_re

/-- **In one channel every eigenvalue is a resonance shifted by `−½`.** -/
theorem cuspLineLP_isEigen_imp {μ : ℂ} (h : cuspLineLP.IsEigen μ) :
    ∃ s : ℂ, 0 < s.re ∧ s.re < 1 / 2 ∧ IsPole phi s ∧ μ = s - 1 / 2 := by
  obtain ⟨r, rfl⟩ := lineLP_isEigen_imp cuspRate cuspRate_re h
  exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, rfl⟩

/-- **One channel, finitely many resonances**: the single line with the profiles of the resonances in `F` removed from `Dp`. -/
def cuspFiniteLP (F : Finset Res) : LaxPhillips L2R :=
  lineLP (fun r : F => cuspRate r.1) fun r => cuspRate_re r.1

theorem cuspRate_injective : Function.Injective cuspRate := by
  intro a b h
  exact Subtype.ext (by simpa [cuspRate] using h)

/-- **Its eigenvalues are exactly `r − ½`, `r ∈ F`.** -/
theorem cuspFiniteLP_isEigen_iff (F : Finset Res) (μ : ℂ) :
    (cuspFiniteLP F).IsEigen μ ↔ ∃ r ∈ F, μ = r.1 - 1 / 2 := by
  rw [cuspFiniteLP, lineLP_isEigen_iff_of_finite (fun r : F => cuspRate_re r.1)
    (cuspRate_injective.comp Subtype.val_injective)]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.1, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

/-- `K = span {e_{r − ½} : r ∈ F}`. -/
theorem cuspFiniteLP_K (F : Finset Res) {x : L2R} :
    x ∈ (cuspFiniteLP F).K ↔
      x ∈ Submodule.span ℂ (Set.range fun r : F => expL2 (cuspRate r.1) (cuspRate_re r.1)) :=
  lineLP_K_of_finite (fun r : F => cuspRate_re r.1)

end RH.WaveSystem.TrackB
