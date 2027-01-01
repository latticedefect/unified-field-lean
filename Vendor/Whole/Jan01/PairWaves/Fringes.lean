import Vendor.Whole.Jan01.PairWaves.Interference
import Vendor.Whole.Jan01.SchrodingerJoin.Interference

/-!
# The pair's two waves in the law of the slit

`RH.SchrodingerJoin.two_ways` (join 835) says that two ways to one place add as amplitudes, with a third term beside the two strengths. The two bodies of `Interference.lean` are two ways, and here is their third term.

* **`dark`**: at the orbit's own rate the third term is minus the sum of the other two: nothing arrives.
* **`bright`**: at twice the rate it is as large as it can be: the strength is the square of the sum.

**Triviality check.** Each is `two_ways` at the pair's sizes `m_i a_i` and `m_i a_i²`. The sizes are those of one instant, seen from far away: the delay across the orbit is not in them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.ShrinkingPair

variable {m : Fin 2 → ℝ}

/-- The size of body `i`'s wave at the order `n`: its mass times the `n`-th power of its arm. -/
def size (m : Fin 2 → ℝ) (r : ℝ) (n : ℕ) (i : Fin 2) : ℂ := ((m i * arm m r i ^ n : ℝ) : ℂ)

theorem size_first (hm : ∀ i, 0 < m i) (r : ℝ) : size m r 1 0 + size m r 1 1 = 0 := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have h : m 0 * arm m r 0 ^ 1 + m 1 * arm m r 1 ^ 1 = 0 := by
    simp only [arm, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  rw [size, size, ← Complex.ofReal_add, h, Complex.ofReal_zero]

/-- **Dark at the orbit's rate**: the third term takes away the other two. -/
theorem dark (hm : ∀ i, 0 < m i) (r : ℝ) : 2 * (size m r 1 0 * star (size m r 1 1)).re = -(‖size m r 1 0‖ ^ 2 + ‖size m r 1 1‖ ^ 2) := by
  have h := RH.SchrodingerJoin.two_ways (size m r 1 0) (size m r 1 1)
  rw [size_first hm, norm_zero] at h
  linarith

/-- **Bright at twice the rate**: the strength is the square of the sum. -/
theorem bright (hm : ∀ i, 0 < m i) (r : ℝ) : ‖size m r 2 0 + size m r 2 1‖ ^ 2 = (‖size m r 2 0‖ + ‖size m r 2 1‖) ^ 2 := by
  have p : ∀ i, 0 ≤ m i * arm m r i ^ 2 := fun i => mul_nonneg (hm i).le (sq_nonneg _)
  rw [RH.SchrodingerJoin.two_ways]
  simp only [size, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (p _)]
  ring

end RH.PairWaves

end

#print axioms RH.PairWaves.dark
#print axioms RH.PairWaves.bright
