import Vendor.Whole.Dec24.GravityLaw.HoleTable
import Vendor.Whole.Dec24.PenroseProcess.StiffnessAreaLaw

/-!
# The inner horizon of the hole of `q` turns at the Wilson factor of the bridge coupling of `q`

A join between two bodies of work (`dag/plans/2026-12-25_big_picture.md` §5, C2).

* Gravity: between its horizons a Kerr hole is a Gowdy space-time, and the shape of its symmetry torus ends at the boundary
  points `−Ω₊` and `−Ω₋` of the modular table (`RH.GravityLaw.KerrTorus`). For the hole of rung `D = q + 1`,
  `Ω₋ = q Ω₊` (`inner_horizon_cover_rung`) and `Ω₊ = 2/(√q (q + 1))` (`RH.GravityLaw.HoleTable.rung_omp`).
* Yang–Mills: at the bridge coupling `couplingStar q` the one-plaquette Wilson factor is the spin `a/M = 2√q/(q + 1)` of
  that hole (`RH.PenroseProcess.wilson_factor_eq_spin`), which is Ramanujan's bound over the photon's eigenvalue.

They are one number: the inner horizon's angular velocity is the Wilson factor.

* `inner_omega_eq_spin`: `Ω₋ = a/M` for the hole of `q` (its inner horizon is at `½`).
* **`inner_omega_eq_wilson`**: `Ω₋ = decayRatio 1 (couplingStar q)`.
* `tension_eq_neg_log_inner_omega`: the string tension at the bridge coupling is `−log Ω₋`.
* `outer_omega_eq_wilson_div`: `Ω₊` is the Wilson factor over `q`.
-/

set_option autoImplicit false

namespace RH.PictureJoins

open Real RH.KerrComplexTime RH.GravityLaw.KerrTorus RH.GravityLaw.HoleTable RH.PenroseProcess RH.WilsonLoops
  RH.ClassGaugeBridge

private theorem spin_aux {s : ℝ} (hs : 0 < s) : s ^ 2 * (2 / (s * (s ^ 2 + 1))) = s / 2 / ((s ^ 2 + 1) / 4) := by
  have h1 : s ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `Ω₋ = q Ω₊` for the hole of `q`. -/
theorem inner_omega_eq_mul_outer {q : ℝ} (hq : 1 < q) :
    omm ((q + 1) / 4) (√q / 2) = q * omp ((q + 1) / 4) (√q / 2) := by
  have h := (inner_horizon_cover_rung (D := q + 1) (by linarith)).1
  rw [add_sub_cancel_right] at h
  exact h

/-- **The inner horizon of the hole of `q` turns at the hole's spin**, `Ω₋ = a/M`. -/
theorem inner_omega_eq_spin {q : ℝ} (hq : 1 < q) : omm ((q + 1) / 4) (√q / 2) = √q / 2 / ((q + 1) / 4) := by
  have hs : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have h2 : √q ^ 2 = q := Real.sq_sqrt (by linarith)
  have h := spin_aux hs
  rw [h2] at h
  rw [inner_omega_eq_mul_outer hq, rung_omp hq]
  exact h

/-- **The inner horizon's angular velocity is the one-plaquette Wilson factor at the bridge coupling of `q`.** The boundary
point of the modular table at which the torus of the hole of `q` ends is minus the Wilson factor. -/
theorem inner_omega_eq_wilson {q : ℝ} (hq : 1 < q) :
    omm ((q + 1) / 4) (√q / 2) = decayRatio 1 (couplingStar q) := by
  rw [inner_omega_eq_spin hq, wilson_factor_eq_spin hq]

/-- **The string tension at the bridge coupling of `q` is minus the logarithm of `Ω₋`.** -/
theorem tension_eq_neg_log_inner_omega {q : ℝ} (hq : 1 < q) :
    tension 1 (couplingStar q) = -Real.log (omm ((q + 1) / 4) (√q / 2)) := by
  rw [tension, inner_omega_eq_wilson hq]

/-- **The outer horizon turns at the Wilson factor over `q`**: the torus begins at `−W/q` and ends at `−W`. -/
theorem outer_omega_eq_wilson_div {q : ℝ} (hq : 1 < q) :
    omp ((q + 1) / 4) (√q / 2) = decayRatio 1 (couplingStar q) / q := by
  have hq0 : q ≠ 0 := by linarith
  rw [← inner_omega_eq_wilson hq, inner_omega_eq_mul_outer hq, mul_div_cancel_left₀ _ hq0]

end RH.PictureJoins
