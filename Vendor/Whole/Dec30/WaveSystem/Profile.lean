import Vendor.Whole.Dec30.WaveSystem.PhiBound

/-!
# Layer 2c, shared conventions: profiles, their transform, the line form, the Eisenstein transform

Layer 2c of the wave system (`dag/plans/2026-12-30_wave_system.md`). The pseudo-Eisenstein series of a profile is built in
`TrackD1/` (the automorphic side) and the contour argument in `TrackD2/` (the analytic side); they meet in `ipLine`.

* **`Profile`**: `k : ℝ → ℂ`, smooth with compact support, read on heights as `h(y) = k(log y)` (`Profile.h`).
* **`hhat P s = ∫ k(u) e^{−su} du`** `= ∫₀^∞ h(y) y^{−s} dy/y`, the Mellin transform of `h` in the classical normalisation
  (entire, since `k` has compact support).
* **`Profile.lap`**: the profile `k′ − k″`. On heights `−y² h″(y) = (k′ − k″)(log y)`, so the Laplacian of the pseudo-Eisenstein
  series of `P` is that of `P.lap`, and `hhat P.lap s = s(1 − s) hhat P s`.
* **`ipLine g h σ`** `= ∫ conj k_g(u) k_h(u) e^{−u} du + (1/2π) ∫ φ(σ + it) ĥ_h(σ + it) conj ĥ_g(σ − it) dt`: twice the inner
  product of the pseudo-Eisenstein series of `g` and `h` on the tile, for `σ > 1` (TrackD1), and, by moving the line to `Re s = ½`
  past the pole of `φ` at `1`, `(3/π) ĥ_h(1) conj ĥ_g(1) + (1/4π) ∫ eisT_h conj eisT_g` (TrackD2).
* **`eisT P t = ĥ(½ + it) + φ(½ − it) ĥ(½ − it)`**: twice `⟪E(·, ½ + it), Ψ_P⟫` on the tile, the Eisenstein transform.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex
open scoped ComplexConjugate Real

/-- **A profile**: a smooth compactly supported `k : ℝ → ℂ`, read on heights as `h(y) = k(log y)`. -/
structure Profile where
  k : ℝ → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) k
  compact : HasCompactSupport k

namespace Profile

/-- The profile on heights, `h(y) = k(log y)` (used for `y > 0`). -/
def h (P : Profile) (y : ℝ) : ℂ := P.k (Real.log y)

/-- **The Laplacian on profiles**: `k′ − k″`, so that `−y² h″(y) = (k′ − k″)(log y)`. -/
def lap (P : Profile) : Profile where
  k := deriv P.k - deriv (deriv P.k)
  smooth := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv P.k) := by
      have := (contDiff_infty_iff_deriv.mp P.smooth).2
      exact this
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv P.k)) := (contDiff_infty_iff_deriv.mp h1).2
    exact h1.sub h2
  compact := (P.compact.deriv).sub (P.compact.deriv.deriv)

end Profile

/-- **The transform of a profile**: `ĥ(s) = ∫ k(u) e^{−su} du = ∫₀^∞ h(y) y^{−s} dy/y`. -/
def hhat (P : Profile) (s : ℂ) : ℂ := ∫ u : ℝ, P.k u * cexp (-(s * u))

/-- **The line form**: `∫ conj k_g(u) k_h(u) e^{−u} du + (1/2π) ∫ φ(σ + it) ĥ_h(σ + it) conj ĥ_g(σ − it) dt`. -/
def ipLine (g h : Profile) (σ : ℝ) : ℂ :=
  (∫ u : ℝ, conj (g.k u) * h.k u * (Real.exp (-u) : ℂ)) +
    (1 / (2 * π) : ℂ) * ∫ t : ℝ, RH.Paths.Scattering.phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) *
      conj (hhat g ((σ : ℂ) - t * I))

/-- **The Eisenstein transform of a profile** on the critical line: `ĥ(½ + it) + φ(½ − it) ĥ(½ − it)`. -/
def eisT (P : Profile) (t : ℝ) : ℂ :=
  hhat P (1 / 2 + t * I) + RH.Paths.Scattering.phi (1 / 2 - t * I) * hhat P (1 / 2 - t * I)

end RH.WaveSystem
