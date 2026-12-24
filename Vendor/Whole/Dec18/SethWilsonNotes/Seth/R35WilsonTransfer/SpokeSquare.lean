import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace R35.Spokes

def squareReadings : Prop := ∀ {G R : Type} [Group G] (f : G → R)
    (_hconj : ∀ u v, f (u * v * u⁻¹) = f v) (_hinv : ∀ u, f u⁻¹ = f u)
    (a b c d : G),
    f (a * b * c⁻¹ * d⁻¹) = f (c * (b⁻¹ * a⁻¹) * d) ∧
    f (a * b * c⁻¹ * d⁻¹) = f (a⁻¹ * (d * c) * b⁻¹) ∧
    f (a * b * c⁻¹ * d⁻¹) = f (c⁻¹ * (d⁻¹ * a) * b)

/-- A class function invariant under inversion assigns one value to the
four readings of a square, each starting along the first axis. -/
theorem square_orientations : squareReadings := by
  intro G R _ f hconj hinv a b c d
  have rot (u v : G) : f (u * v) = f (v * u) := by
    simpa only [← mul_assoc, mul_inv_cancel_right] using hconj u (v * u)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hinv (a * b * c⁻¹ * d⁻¹)]
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using rot d (c * (b⁻¹ * a⁻¹))
  · rw [← hinv (a * b * c⁻¹ * d⁻¹)]
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using rot (d * c * b⁻¹) a⁻¹
  · simpa only [mul_assoc] using rot (a * b) (c⁻¹ * d⁻¹)

end R35.Spokes
