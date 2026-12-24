import Mathlib
open Filter Topology MeasureTheory Set Real

example {w : ℕ → ℝ} {a : ℝ} (hw : HasSum (fun k : ℕ => w (k + 1)) a) :
    HasSum (fun k : ℕ => w ((k : ℤ).natAbs)) (w 0 + a) := by
    simp only [Int.natAbs_natCast]
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one, add_sub_cancel_left]
    exact hw

example (k : ℕ) : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega

example {w : ℕ → ℝ} {a : ℝ} (hw : HasSum (fun k : ℕ => w (k + 1)) a) : HasSum (fun k : ℕ => w (-((k : ℤ) + 1)).natAbs) a := by
    have e : ∀ k : ℕ, (-((k : ℤ) + 1)).natAbs = k + 1 := fun k => by omega
    simp only [e]
    exact hw

example {w : ℕ → ℝ} {a : ℝ} (h1 : HasSum (fun k : ℕ => w ((k : ℤ).natAbs)) (w 0 + a)) (h2 : HasSum (fun k : ℕ => w (-((k : ℤ) + 1)).natAbs) a) : HasSum (fun m : ℤ => w m.natAbs) (w 0 + 2 * a) := by
  have := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => w m.natAbs) h1 h2
  rwa [add_assoc, ← two_mul] at this
