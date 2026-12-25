import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Nov17.YmGapNewer.WickAngle
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTauWire

/-!
# The boost of a neighbour step is the Wick angle at `q = p²`

Tom, 2026-12-24: "does this wire to anything", then "do all of the above" (the rapidity `log p` of the step against the
tree's Wick rapidity `½ log q`, and the notes' "Kneser step = `T(p²)`").

`RH.D16Rung.map_nbrIso` writes a Kneser step at `p` as a shear, the boost `boostU p`, and a shear. `WickAngle` gives a
Hecke step at `q` the hyperbolic angle `½ log q` and the circular angle `wickAngle q = gd (½ log q)`. Here the two are
joined at `q = p²`.

* `wickAngle_sq`: `wickAngle (p²) = gd (log p)`, so `log p = ½ log q` is the Wick distance of the rung `q = p²`.
* `boost_wick`: the boost's `cosh = (p + 1/p)/2` is the secant of that angle, its `sinh = (p − 1/p)/2` the tangent, and
  its velocity `(p − 1/p)/(p + 1/p)` the sine.
* `boostU_wick`: so on `s = a + b`, `τ = a − b` the boost of the step is the matrix `[[sec θ, −tan θ], [−tan θ, sec θ]]`
  with `θ = wickAngle (p²)`: the Wick rotation of a turn by `θ`.
* `step_gap`: the gap of that rung, `(√q − 1)²` of `WickAngle.gap_eq`, is `(p − 1)² = (p² + 1)(1 − cos θ)`.
* `jitter_tau_sq`: the Kneser step of `E8` at an odd prime `p` with the harmonic weight, `RH.E8Jitterbug.jitter`, is
  `30720 (p − 1)(p⁵ + p⁴ + p³ + p² + p + τ(p²)/p⁸)`: its Hecke eigenvalue is the one at `p²`
  (`RH.E8Jitterbug.jitter_eq`, restated with `RH.HeckeTau.tau`).

Why it is here: the neighbour step at `p` carries the Hecke data of the rung `q = p²` (`jitter_tau_sq`), and its boost in
the plane `U` is the Wick distance of that same rung (`wickAngle_sq`, `boostU_wick`). The step, the Hecke operator and
the Wick rotation are read at one `q`.

Not here: a theorem that derives the eigenvalue `τ(p²)` from the boost; the two facts are joined at the same `q`, each
proved on its own side.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Real WickAngle RH.D16Rung

/-- **The Wick angle at `q = p²` is the Gudermannian of `log p`**: the rapidity `log p` of a step at `p` is the Wick
distance `½ log q` of the rung `q = p²`. -/
theorem wickAngle_sq {p : ℝ} (_hp : 0 < p) : wickAngle (p ^ 2) = gd (log p) := by
  unfold wickAngle
  rw [log_pow]
  congr 1
  push_cast
  ring

/-- **The boost of the step in Wick form.** `cosh = (p + 1/p)/2` is the secant of `wickAngle (p²)`, `sinh = (p − 1/p)/2`
its tangent, and the velocity `(p − 1/p)/(p + 1/p)` its sine. -/
theorem boost_wick {p : ℝ} (hp : 0 < p) :
    cos (wickAngle (p ^ 2)) = 1 / ((p + p⁻¹) / 2) ∧ tan (wickAngle (p ^ 2)) = (p - p⁻¹) / 2 ∧
      sin (wickAngle (p ^ 2)) = (p - p⁻¹) / (p + p⁻¹) := by
  have h : p + p⁻¹ ≠ 0 := by positivity
  rw [wickAngle_sq hp, cos_gd, tan_gd, sin_gd, tanh_eq_sinh_div_cosh, cosh_log hp, sinh_log hp]
  refine ⟨rfl, rfl, ?_⟩
  field_simp

/-- **The boost of the step is the Wick rotation of the turn by `wickAngle (p²)`.** On `s = a + b`, `τ = a − b`:
`s' = sec θ · s − tan θ · τ`, `τ' = sec θ · τ − tan θ · s`. -/
theorem boostU_wick {V : Type*} [AddCommGroup V] [Module ℚ V] {c : ℚ} (hc : 0 < c) (X : V × ℚ × ℚ) :
    (((boostU c X).2.1 + (boostU c X).2.2 : ℚ) : ℝ) =
        1 / cos (wickAngle ((c : ℝ) ^ 2)) * ((X.2.1 + X.2.2 : ℚ) : ℝ) -
          tan (wickAngle ((c : ℝ) ^ 2)) * ((X.2.1 - X.2.2 : ℚ) : ℝ) ∧
      (((boostU c X).2.1 - (boostU c X).2.2 : ℚ) : ℝ) =
        1 / cos (wickAngle ((c : ℝ) ^ 2)) * ((X.2.1 - X.2.2 : ℚ) : ℝ) -
          tan (wickAngle ((c : ℝ) ^ 2)) * ((X.2.1 + X.2.2 : ℚ) : ℝ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨hcos, htan, -⟩ := boost_wick hc'
  obtain ⟨h1, h2⟩ := boostU_lorentz hc.ne' X
  rw [hcos, htan, one_div_one_div, h1, h2]
  constructor <;> (push_cast; ring)

/-- **The gap of the rung `q = p²` is `(p − 1)²`**, and it is `(p² + 1)(1 − cos θ)` at the step's Wick angle. -/
theorem step_gap {p : ℝ} (hp : 0 < p) : (p - 1) ^ 2 = (p ^ 2 + 1) * (1 - cos (wickAngle (p ^ 2))) := by
  have h := gap_eq (q := p ^ 2) (by positivity)
  rwa [sqrt_sq hp.le] at h

/-- **The Kneser step of `E8` at `p` carries the Hecke eigenvalue at `p²`.** With the harmonic weight, the step is
`30720 (p − 1)(p⁵ + p⁴ + p³ + p² + p + τ(p²)/p⁸)`. -/
theorem jitter_tau_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    RH.E8Jitterbug.jitter p = 30720 * ((p : ℂ) - 1) *
      ((p : ℂ) ^ 5 + (p : ℂ) ^ 4 + (p : ℂ) ^ 3 + (p : ℂ) ^ 2 + p + RH.HeckeTau.tau (p ^ 2) / (p : ℂ) ^ 8) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [RH.E8Jitterbug.jitter_eq hp2,
    show PowerSeries.coeff (p ^ 2) (UpperHalfPlane.qExpansion 1 ModularForm.discriminant) =
      RH.HeckeTau.tau (p ^ 2) from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

/-- **One rung for the three.** At an odd prime `p`, with `q = p²`: the step of `E8` carries `τ(q)`; the rapidity of its
boost is `½ log q`; and the secant of the Wick angle of `q` is the boost's `cosh`. -/
theorem step_rung (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    RH.E8Jitterbug.jitter p = 30720 * ((p : ℂ) - 1) *
        ((p : ℂ) ^ 5 + (p : ℂ) ^ 4 + (p : ℂ) ^ 3 + (p : ℂ) ^ 2 + p + RH.HeckeTau.tau (p ^ 2) / (p : ℂ) ^ 8) ∧
      log (p : ℝ) = log ((p : ℝ) ^ 2) / 2 ∧
      cosh (log (p : ℝ)) = 1 / cos (wickAngle ((p : ℝ) ^ 2)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨jitter_tau_sq p hp2, ?_, ?_⟩
  · rw [log_pow]
    push_cast
    ring
  · rw [(boost_wick hp).1, one_div_one_div, cosh_log hp]

end RH.PlaneJoins

#print axioms RH.PlaneJoins.wickAngle_sq
#print axioms RH.PlaneJoins.boost_wick
#print axioms RH.PlaneJoins.boostU_wick
#print axioms RH.PlaneJoins.step_gap
#print axioms RH.PlaneJoins.jitter_tau_sq
#print axioms RH.PlaneJoins.step_rung
