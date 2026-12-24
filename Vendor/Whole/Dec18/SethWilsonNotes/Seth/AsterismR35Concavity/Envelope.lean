import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Block

set_option autoImplicit false

namespace R35

/-- Any larger nonnegative input may replace the exact scalar Lᵖ norm. -/
theorem envelope_mono (m b : ℝ) :
    MonotoneOn (fun a : ℝ => Real.sqrt (profile m b (a ^ 2))) (Set.Ici 0) := by
  intro x hx y _ hxy
  exact Real.sqrt_le_sqrt
    (monotoneOn_profile m b (sq_nonneg x) (sq_nonneg y) (pow_le_pow_left₀ hx hxy 2))

/-- The unclamped scalar formula bounds the action on every real two-vector. -/
theorem block_action_le (a b c d u v : ℝ) :
    (a * u + b * v) ^ 2 + (c * u + d * v) ^ 2 ≤
      (block a b c d) ^ 2 * (u ^ 2 + v ^ 2) := by
  have dot (s t x y : ℝ) :
      s * x + t * y ≤ Real.sqrt (s ^ 2 + t ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    linarith only [sq_nonneg (s * y - t * x)]
  have h := dot (a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2) (2 * (a * b + c * d))
    (u ^ 2 - v ^ 2) (2 * u * v)
  have disc :
      (a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2) ^ 2 + (2 * (a * b + c * d)) ^ 2 =
        (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2 := by ring
  have len : (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by ring
  rw [disc, len, Real.sqrt_sq (by positivity)] at h
  unfold block
  rw [Real.sq_sqrt (by positivity)]
  linarith only [h]

end R35
