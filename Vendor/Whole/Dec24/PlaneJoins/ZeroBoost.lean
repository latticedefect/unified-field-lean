import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.HoleStep
import Vendor.Nov22.ErgoBand
import Vendor.Whole.Dec24.PrimeLayer.DecayCone
import Vendor.Whole.Dec14.DoubleCopy.DoubleCopy

/-!
# The step's boost is the photon's; a zero has none

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".

The tree measures how far a point `Re s = σ` is from the critical line by one quantity, written three ways:
`RH.ErgoBand.imAngle q σ = (σ − ½) log q`, `RH.PrimeLayer.boost ρ x = (Re ρ − ½) log x`, and for the vacuum
`RH.BoostRotation.rapidity q = ½ log q`. `RH.ErgoBand.pole_at_touch` puts the pole `s = 1` at the touch angle
`RH.TouchStep.touch (q + 1) = ½ log (r₊/r₋)` of the photon's hole, and `RH.PrimeLayer.zeros_unboosted` (from the tree's
proof of RH, no hypothesis) says a nontrivial zero of `ζ` has boost 0.

`RH.D16Rung.boostU p`, the middle factor of a Kneser step at `p`, has rapidity `log p`. Here it is placed in that scale.

* **`step_rapidity_touch`**: at `q = p²`, `log p` is the touch angle of the photon's hole, the Hecke angle of the pole
  `s = 1`, the boost of `ρ = 1`, and the vacuum's rapidity.
* **`zero_boost_vs_step`**: every nontrivial zero of `ζ` has boost 0 at `x = p²`, where the step has boost `log p > 0`;
  and the Hecke angle at `q = p²` vanishes exactly on `σ = ½` (`RH.ErgoBand.line_iff_real_angle_vendored`).
* `boostU_scaled`: `p · boostU p` acts on the plane as `diag(1, p²)`.
* **`boost_double_copy`**: its trace `p² + 1` is `RH.DoubleCopy.gravity p (p + 1)`, the double copy of the photon at
  `p`, which is `2p cosh (log p)` and the second Hecke power of the photon minus `p` (`gravity_eq_hecke`); by
  `RH.DoubleCopy.gravity_vacuum_square` it is the vacuum of the rung `p²`.

Why it is here: the step's boost is at the photon's end of the scale (the pole, `Re = 1`), and the zeros are at the
other end (the line, `Re = ½`, boost 0). In the record's words for `RH.DoubleCopy`, the boost of a neighbour step is
the gravity mode of the photon.

Not here: any statement that a neighbour step moves a zero. The step and the zeros are placed on one scale; nothing is
derived from one to the other.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Real RH.D16Rung

/-- **The rapidity of a step at `p` is the photon's, at the rung `q = p²`**: it is the touch angle of the photon's hole,
the Hecke angle of the pole `s = 1`, the boost of `ρ = 1`, and the vacuum's rapidity. -/
theorem step_rapidity_touch {p : ℕ} (hp : 1 < p) :
    Real.log p = RH.TouchStep.touch (((p ^ 2 : ℕ) : ℝ) + 1) ∧
      Real.log p = RH.ErgoBand.imAngle (p ^ 2) 1 ∧
      Real.log p = RH.PrimeLayer.boost 1 ((p : ℝ) ^ 2) ∧
      Real.log p = RH.BoostRotation.rapidity ((p : ℝ) ^ 2) := by
  have hq : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp
  have hlog : Real.log (((p ^ 2 : ℕ) : ℝ)) / 2 = Real.log p := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have ht : RH.TouchStep.touch (((p ^ 2 : ℕ) : ℝ) + 1) = Real.log p := by
    rw [RH.ErgoBand.touch_eq_half_log hq, hlog]
  refine ⟨ht.symm, ?_, ?_, ?_⟩
  · rw [RH.ErgoBand.pole_at_touch hq, ht]
  · unfold RH.PrimeLayer.boost
    rw [Complex.one_re, Real.log_pow]
    push_cast
    ring
  · rw [RH.BoostRotation.rapidity_pow]
    unfold RH.BoostRotation.rapidity
    push_cast
    ring

/-- **A zero has no boost where the step has `log p`.** From the tree's RH: every nontrivial zero of `ζ` has boost 0 at
`x = p²`; the step's boost there is `log p > 0`; and the Hecke angle at `q = p²` vanishes exactly on the critical
line. -/
theorem zero_boost_vs_step {p : ℕ} (hp : 1 < p) :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2 * (n + 1)) → ρ ≠ 1 →
        RH.PrimeLayer.boost ρ ((p : ℝ) ^ 2) = 0) ∧
      RH.PrimeLayer.boost 1 ((p : ℝ) ^ 2) = Real.log p ∧ 0 < Real.log p ∧
      ∀ σ : ℝ, RH.ErgoBand.imAngle (p ^ 2) σ = 0 ↔ σ = 1 / 2 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hq : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp
  refine ⟨fun ρ h0 ht h1 => (RH.PrimeLayer.zeros_unboosted ρ h0 ht h1 (by positivity)).1,
    (step_rapidity_touch hp).2.2.1.symm, Real.log_pos hp', fun σ => RH.ErgoBand.line_iff_real_angle_vendored hq σ⟩

/-- `p · boostU p` acts on the plane as `diag(1, p²)`. -/
theorem boostU_scaled {V : Type*} [AddCommGroup V] [Module ℚ V] {p : ℚ} (hp : p ≠ 0) (X : V × ℚ × ℚ) :
    p * (boostU p X).2.1 = X.2.1 ∧ p * (boostU p X).2.2 = p ^ 2 * X.2.2 := by
  obtain ⟨x, a, b⟩ := X
  rw [boostU_apply]
  constructor
  · show p * (a / p) = a
    field_simp
  · show p * (p * b) = p ^ 2 * b
    ring

/-- **The boost of the step is the double copy of the photon.** The trace `p² + 1` of `p · boostU p` on the plane is
`RH.DoubleCopy.gravity p (p + 1)`; that is `2p cosh (log p)`, with `log p` the step's rapidity; and it is the second
Hecke power of the photon at `p`, minus `p`. -/
theorem boost_double_copy {p : ℝ} (hp : 0 < p) :
    p * (boostMat p).trace = RH.DoubleCopy.gravity p (p + 1) ∧
      RH.DoubleCopy.gravity p (p + 1) = 2 * p * cosh (Real.log p) ∧
      RH.DoubleCopy.gravity p (p + 1) = RH.BoostRotation.heckePow p (p + 1) 2 - p ∧
      RH.DoubleCopy.gravity p (p + 1) = 2 * √(p ^ 2) * cosh (RH.BoostRotation.rapidity (p ^ 2)) := by
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  refine ⟨?_, ?_, RH.DoubleCopy.gravity_eq_hecke p (p + 1), RH.DoubleCopy.gravity_vacuum_square hp⟩
  · rw [boostMat_trace, (RH.DoubleCopy.gravity_vacuum hp).1]
    linear_combination hpp
  · rw [(RH.DoubleCopy.gravity_vacuum hp).2]
    unfold RH.BoostRotation.rapidity
    congr 2
    ring

end RH.PlaneJoins

#print axioms RH.PlaneJoins.step_rapidity_touch
#print axioms RH.PlaneJoins.zero_boost_vs_step
#print axioms RH.PlaneJoins.boostU_scaled
#print axioms RH.PlaneJoins.boost_double_copy
