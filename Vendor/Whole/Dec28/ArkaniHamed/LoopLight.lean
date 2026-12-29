import Vendor.Whole.Dec25.PositiveGeometry.PenroseLightCone

/-!
# The loops of the four-particle amplitude are points of space-time

Tom, 2026-12-28: "should we dig in deep into Nima's work and do a through deep dive page on the viewer and start to link more stuff".

Arkani-Hamed and Trnka (arXiv:1312.2007, (12.1)-(12.3)): at `L` loops the four-particle amplituhedron is `L` matrices `[1 x 0 −w; 0 y 1 z]` with positive entries, and for every
pair the 4 × 4 minor is positive: `(x − x')(z − z') + (y − y')(w − w') < 0`.

* **`loop_eq_interval`**: that minor is the interval of `PenroseLightCone.lean` between the points `(x, −w, y, −z)` and `(x', −w', y', −z')`.
* **`loops_meet_iff`**: it is zero exactly when one light ray joins the two points.

So a point of the shape is `L` events of a real space-time of signature `(2, 2)`, every pair with an interval of one sign.

**Triviality check.** A determinant and `share_ray_iff`; the content is what it identifies. Not here: the canonical form of the shape, or that it is an amplitude.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ArkaniHamedJoin

open Matrix RH.PositiveGeometry

/-- The bracket of four twistors, expanded along the first, over any commutative ring. -/
theorem br4_expand {R : Type*} [CommRing R] (a b c d : Fin 4 → R) : br4 a b c d =
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) + b 3 * (c 1 * d 2 - c 2 * d 1))
    - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0))
    + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 1 - c 1 * d 0))
    - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  simp [br4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **The bracket of two loops of the four-particle amplitude is the interval between two points of space-time.** The loop `[1 x 0 −w; 0 y 1 z]` is the point `(x, −w, y, −z)`. -/
theorem loop_eq_interval (x y z w x' y' z' w' : ℝ) :
    br4 ![1, x, 0, -w] ![0, y, 1, z] ![1, x', 0, -w'] ![0, y', 1, z'] = interval (x, -w, y, -z) (x', -w', y', -z') := by
  rw [br4_expand]
  simp [interval]
  ring

/-- Two loops meet exactly when one light ray joins their points. -/
theorem loops_meet_iff (x y z w x' y' z' w' : ℝ) :
    br4 ![1, x, 0, -w] ![0, y, 1, z] ![1, x', 0, -w'] ![0, y', 1, z'] = 0 ↔
      ∃ l : ℝ × ℝ, l ≠ 0 ∧ tw (x, -w, y, -z) l = tw (x', -w', y', -z') l := by
  rw [loop_eq_interval, share_ray_iff]

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.loop_eq_interval
#print axioms RH.ArkaniHamedJoin.loops_meet_iff
