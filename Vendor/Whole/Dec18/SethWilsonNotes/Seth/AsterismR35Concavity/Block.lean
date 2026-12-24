import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Inner

set_option autoImplicit false

namespace R35

/-- The two-by-two scalar formula for nonnegative entries. -/
noncomputable def block (a b c d : ℝ) : ℝ :=
  Real.sqrt (((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
    Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2)) / 2)

theorem block_nonneg (a b c d : ℝ) : 0 ≤ block a b c d := Real.sqrt_nonneg _

/-- The absolute values and both clamps in the source formula. -/
noncomputable def block2x2Op (a b c d : ℝ) : ℝ :=
  let tr := |a| ^ 2 + |b| ^ 2 + |c| ^ 2 + |d| ^ 2
  let det := |a| * |d| - |b| * |c|
  Real.sqrt (max 0 ((tr + Real.sqrt (max 0 (tr ^ 2 - 4 * det ^ 2))) / 2))

theorem block2x2Op_eq (a b c d : ℝ) : block2x2Op a b c d = block |a| |b| |c| |d| := by
  have h (t : ℝ) : Real.sqrt (max 0 t) = Real.sqrt t := by
    rcases le_total 0 t with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
  simp only [block2x2Op, block, h]

private theorem triangle (u v s t : ℝ) :
    Real.sqrt ((u + s) ^ 2 + (v + t) ^ 2) ≤
      Real.sqrt (u ^ 2 + v ^ 2) + Real.sqrt (s ^ 2 + t ^ 2) := by
  have h : u * s + v * t ≤ Real.sqrt (u ^ 2 + v ^ 2) * Real.sqrt (s ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    linarith only [sq_nonneg (u * t - v * s)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [h]

/-- Write the discriminant as a squared planar length. The increment from
the top-left entry has coordinates (a², 2ab). -/
private theorem block_le_left (a b c d : ℝ) :
    block a b c d ≤ Real.sqrt (profile (block 0 b c d) b (a ^ 2)) := by
  have disc (x : ℝ) :
      (x ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (x * d - b * c) ^ 2 =
        (c ^ 2 - b ^ 2 - d ^ 2 + x ^ 2) ^ 2 + (2 * c * d + 2 * x * b) ^ 2 := by ring
  have inc : Real.sqrt ((a ^ 2) ^ 2 + (2 * a * b) ^ 2) =
      2 * Real.sqrt ((a ^ 2) ^ 2 / 4 + b ^ 2 * a ^ 2) := by
    rw [show (a ^ 2) ^ 2 + (2 * a * b) ^ 2 =
      2 ^ 2 * ((a ^ 2) ^ 2 / 4 + b ^ 2 * a ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h := triangle (c ^ 2 - b ^ 2 - d ^ 2) (2 * c * d) (a ^ 2) (2 * a * b)
  rw [inc] at h
  unfold block profile
  apply Real.sqrt_le_sqrt
  rw [Real.sq_sqrt (by positivity), disc, disc]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, zero_add]
  linarith only [h]

private theorem block_swap (a b c d : ℝ) : block a b c d = block a c b d := by
  unfold block
  rw [add_right_comm (a ^ 2) (b ^ 2) (c ^ 2), mul_comm b c]

/-- The source formula with absolute values for arbitrary real entries. -/
theorem block2x2Op_le (a b c d : ℝ) :
    block2x2Op a b c d ≤
      Real.sqrt (profile (block2x2Op 0 b c d) (min |b| |c|) (a ^ 2)) := by
  rw [block2x2Op_eq, block2x2Op_eq, abs_zero, ← sq_abs a]
  rcases le_total |b| |c| with h | h
  · rw [min_eq_left h]
    exact block_le_left _ _ _ _
  · rw [min_eq_right h, block_swap |a|, block_swap 0]
    exact block_le_left _ _ _ _

theorem block_le (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    block a b c d ≤ Real.sqrt (profile (block 0 b c d) (min b c) (a ^ 2)) := by
  simpa only [block2x2Op_eq, abs_zero, abs_of_nonneg ha, abs_of_nonneg hb,
    abs_of_nonneg hc, abs_of_nonneg hd] using block2x2Op_le a b c d

end R35
