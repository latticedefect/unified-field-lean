import Vendor.Whole.Dec25.RootIILimit.ConeClassic

/-!
# The quantum lattices of tables follow Einstein's equations: definitions

`Root.ClassicalLimit` asks of a family of quantum fields `Q ħ` that every Gowdy solution of Einstein's vacuum equations, as long as its points stay in one copy of the table, is followed by unit vectors as `ħ → 0`.
Here `Q ħ` is the lattice itself, on `N ħ + 1` points, with Planck's constant `ħ` and no renormalisation (`Z = 1`), and `N ħ → ∞` as `ħ → 0`.

* `IsWave L T0 Z`: `Z (t, θ)` is a map of class `C³` into the half plane, of period `L` in `θ`, that solves the wave map equation of the Gowdy metrics,
  `Z_tt = e^{−2t} Z_θθ − (i/Im Z)(Z_t² − e^{−2t} Z_θ²)`.
  These are the field equations for `P` and `P'`; the equations for `λ`, with the momentum constraint, are not part of it.
* `cpl`: the coupling `∑_i d(z_i, z_{i+1})²` as a function of complex coordinates.
* `far η q`: the configurations with a point at the distance `η` or more from `q`.

The classical lattice is `RootIILimit.IsLatticeWaveMap` (`ConeClassic.lean`), the quantum lattice `Root.IsLatticeFlow` (`Root/Wave.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter UpperHalfPlane MeasureTheory RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open scoped Topology

/-- The derivative in the time. -/
def dt (Z : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ := fderiv ℝ Z r (1, 0)

/-- The derivative along the circle. -/
def dθ (Z : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ := fderiv ℝ Z r (0, 1)

/-- **A Gowdy wave map on the times after `T0`**, in the coordinates `(t, θ)`. -/
structure IsWave (L T0 : ℝ) (Z : ℝ × ℝ → ℂ) : Prop where
  smooth : ∀ r : ℝ × ℝ, T0 < r.1 → ContDiffAt ℝ 3 Z r
  per : ∀ t x : ℝ, T0 < t → Z (t, x + L) = Z (t, x)
  upper : ∀ r : ℝ × ℝ, T0 < r.1 → 0 < (Z r).im
  eqn : ∀ r : ℝ × ℝ, T0 < r.1 → dt (dt Z) r = (Real.exp (-r.1) : ℂ) ^ 2 * dθ (dθ Z) r -
    Complex.I / ((Z r).im : ℂ) * (dt Z r ^ 2 - (Real.exp (-r.1) : ℂ) ^ 2 * dθ Z r ^ 2)

variable {N : ℕ}

/-- The coupling of neighbouring points in complex coordinates. -/
def cpl (ζ : Fin N → ℂ) : ℝ := ∑ i, sqd (ζ i, ζ (finRotate N i))

theorem cpl_cz (z : Fin N → ℍ) : cpl (cz z) = coupling z := Finset.sum_congr rfl fun i _ => sqd_coe (z i) (z (finRotate N i))

/-- The configurations with a point at the distance `η` or more from the configuration `q`, in the coordinates of the half plane. -/
def far (η : ℝ) (q : Fin N → ℂ) : Set (Fin N → ℍ) := {w | ∃ j, η ≤ ‖(w j : ℂ) - q j‖}

theorem measurableSet_far (η : ℝ) (q : Fin N → ℂ) : MeasurableSet (far η q) := by
  have h : far η q = ⋃ j, {w : Fin N → ℍ | η ≤ ‖(w j : ℂ) - q j‖} := by ext w; simp [far]
  rw [h]
  exact MeasurableSet.iUnion fun j => (isClosed_le continuous_const
    (((continuous_coe.comp (continuous_apply j)).sub continuous_const).norm)).measurableSet

end RH.GravityLaw.EinsteinLimit
