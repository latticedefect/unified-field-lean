import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Structure
import Vendor.Whole.Dec30.WaveSystem.ModularSpectrum

/-!
# Wave system, Track J2: the surface's time-`τ` map in the same discrete structure as the graph

## Hits used

* `WaveSystem/TrackG2/Surface.lean`: **`RH.WaveSystem.TrackG2.surface`** (the Lax–Phillips system of the modular surface on
  `En`).
* `WaveSystem/ModularSpectrum.lean`: **`RH.WaveSystem.surface_isEigen_iff_zeta`** (`surface.IsEigen μ ↔ ∃ ρ, ζ(ρ) = 0,
  0 < Re ρ < 1, μ = ρ/2 − ½`).
* Module 1: **`ofLP`**, **`ofLP_isEigenZ`**, `ofLP_K`.

## This module

* **`surfaceZ τ`**: the surface's wave group sampled at a time `τ ≥ 0`, a `LaxPhillipsZ` with the surface's own `K`
  (`surfaceZ_K`).
* **`surfaceZ_isEigenZ`**: every nontrivial zero `ρ` of `ζ` gives the eigenvalue `e^{(ρ/2 − ½)τ}` of its compressed step, of
  modulus `e^{(Re ρ − 1)τ/2} < 1`.

So the surface (`surfaceZ τ`) and the 167 network with a cusp (`model167 12`, module 7) are two instances of one structure,
`LaxPhillipsZ`, and in both the compressed step's eigenvalues are the zeros of the scattering function in the region of
incoming data: `ζ(ρ) = 0` for the surface, `S(λ̄) = 0` for the graph.

What is not here: the converse for `surfaceZ τ` (an eigenvalue of one sampled step need not come from one of the continuous group:
`e^{μτ}` determines `μ` only modulo `2πi/τ`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open RH.WaveSystem.TrackG2 (surface)
open RH.WaveSystem.TrackF2 (En)

/-- **The surface's wave group at the time `τ`**, as a discrete-time Lax–Phillips system. -/
def surfaceZ (τ : ℝ) (hτ : 0 ≤ τ) : LaxPhillipsZ En := ofLP surface τ hτ

theorem surfaceZ_K (τ : ℝ) (hτ : 0 ≤ τ) : (surfaceZ τ hτ).K = surface.K := rfl

/-- **Each nontrivial zero `ρ` of `ζ` gives the eigenvalue `e^{(ρ/2 − ½)τ}` of the surface's compressed step.** -/
theorem surfaceZ_isEigenZ {τ : ℝ} (hτ : 0 ≤ τ) {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (surfaceZ τ hτ).IsEigenZ (Complex.exp ((ρ / 2 - 1 / 2) * τ)) :=
  ofLP_isEigenZ surface hτ ((RH.WaveSystem.surface_isEigen_iff_zeta _).2 ⟨ρ, hz, h0, h1, rfl⟩)

end RH.WaveSystem.TrackJ2
