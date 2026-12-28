import Vendor.Whole.Dec27.Collatz.Words

/-!
# An orbit drops exactly when a prefix contracts and the start lies above that prefix's loop point

Tom, 2026-12-28: "Put it in Lean. Prove orbit drops iff the prefix contracts and n exceeds its loop point".

**What was there.** The composite of `k` steps, `2^k T^k(n) = 3^m n + S` (`orbit_affine`, `m` the odd steps, `S = gapSum n k`);
the loop of fractions of every pattern at `S/(2^k − 3^m)` (`pat_loop`, `CycleDivide`); `Drops n` and `collatz_iff_drops`,
`least_not_drops` (`Words`); `two_pow_ne_three_pow'`.

**The loop point.** `loopPt n k = S/(2^k − 3^m)`, the loop of fractions of the word of the first `k` steps of `n`.

* **`loop_identity`**: `S − (2^k − 3^m) n = 2^k (T^k(n) − n)` in `ℤ`. Read at the real place (**`orbit_sub_loopPt`**):
  `T^k(n) − x = (3^m/2^k)(n − x)`, the `k` steps move `n` towards (or away from) the loop point `x` by the factor `3^m/2^k`. Read at
  2 (`two_pow_dvd_loop`): `2^k ∣ S − (2^k − 3^m) n`, the loop point is congruent to `n` mod `2^k` in `ℤ_(2)`.
* **`drops_iff_loop`**: `T^k(n) < n` exactly when the prefix contracts, `3^m < 2^k`, and `n` lies above its loop point,
  `S/(2^k − 3^m) < n`.
* **`cycle_iff_loopPt`**: for `k ≥ 1`, `T^k(n) = n` exactly when `n` is its loop point.
* **`collatz_iff_loop`**: the conjecture holds exactly when every `n ≥ 2` lies above the loop point of some contracting prefix of
  its own orbit. **`not_drops_iff`**: `n` never drops exactly when at every `k` the prefix expands or `n` is at most its loop point;
  **`least_below_loops`**: the least element of an orbit that never reaches 1 (a second cycle's, an escaping orbit's) is at most the
  loop point of every contracting prefix of its orbit.

**What it teaches.** Both halves of the conjecture are one inequality between a number and the loop point of its own word. The
abelian part of the word decides whether the prefix contracts (`3^m < 2^k`, the counts); the order decides where the loop point is
(`S`). A cycle is a number equal to its loop point; an escaping orbit's least element sits at or below the loop point of every
contracting prefix; and the numbers that never drop, which have density zero (`density_not_drops`), are exactly those.

**Triviality check.** `loop_identity` is `orbit_affine` rearranged; the rest is the sign of `2^k (T^k(n) − n)` and division by
`2^k − 3^m`. What is new is the criterion stated on the loop point. **Not here:** a bound placing `n` above some loop point.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

/-- **The loop point of the first `k` steps of `n`**: `S/(2^k − 3^m)`. -/
def loopPt (n k : ℕ) : ℚ := (gapSum n k : ℚ) / (2 ^ k - 3 ^ (oddSteps n k).card)

/-- **The loop identity**: `S − (2^k − 3^m) n = 2^k (T^k(n) − n)`. -/
theorem loop_identity (n k : ℕ) :
    (gapSum n k : ℤ) - (2 ^ k - 3 ^ (oddSteps n k).card) * n = 2 ^ k * ((orbit n k : ℤ) - n) := by
  have h := orbit_affine n k
  have h' : ((2 ^ k * orbit n k : ℕ) : ℤ) = ((3 ^ (oddSteps n k).card * n + gapSum n k : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linear_combination (-1 : ℤ) * h'

/-- The loop identity in `ℚ`. -/
theorem loop_identity_rat (n k : ℕ) :
    (gapSum n k : ℚ) - (2 ^ k - 3 ^ (oddSteps n k).card) * n = 2 ^ k * ((orbit n k : ℚ) - n) := by
  have h := loop_identity n k
  have h' : (((gapSum n k : ℤ) - (2 ^ k - 3 ^ (oddSteps n k).card) * n : ℤ) : ℚ) =
      ((2 ^ k * ((orbit n k : ℤ) - n) : ℤ) : ℚ) := by rw [h]
  push_cast at h'
  exact h'

/-- **At 2**: `2^k ∣ S − (2^k − 3^m) n`; the loop point is congruent to `n` mod `2^k`. -/
theorem two_pow_dvd_loop (n k : ℕ) : (2 : ℤ) ^ k ∣ (gapSum n k : ℤ) - (2 ^ k - 3 ^ (oddSteps n k).card) * n :=
  ⟨(orbit n k : ℤ) - n, loop_identity n k⟩

/-- **At the real place**: `T^k(n) − x = (3^m/2^k)(n − x)` for the loop point `x`. -/
theorem orbit_sub_loopPt (n k : ℕ) (h : (2 : ℚ) ^ k ≠ 3 ^ (oddSteps n k).card) :
    (orbit n k : ℚ) - loopPt n k = (3 ^ (oddSteps n k).card / 2 ^ k) * (n - loopPt n k) := by
  have hG : (2 : ℚ) ^ k - 3 ^ (oddSteps n k).card ≠ 0 := sub_ne_zero.2 h
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hid := loop_identity_rat n k
  rw [loopPt]
  field_simp
  linear_combination (-(2 : ℚ) ^ k + 3 ^ (oddSteps n k).card) * hid

/-- **An orbit drops at step `k` exactly when the prefix contracts and `n` lies above its loop point.** -/
theorem drops_iff_loop (n k : ℕ) :
    orbit n k < n ↔ 3 ^ (oddSteps n k).card < 2 ^ k ∧ loopPt n k < n := by
  have hid := loop_identity_rat n k
  set m := (oddSteps n k).card
  set S := gapSum n k
  have hS : (0 : ℚ) ≤ S := Nat.cast_nonneg _
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have h2 : (0 : ℚ) < 2 ^ k := by positivity
  constructor
  · intro h
    have h1 : (orbit n k : ℚ) < n := by exact_mod_cast h
    have h3 : (S : ℚ) - (2 ^ k - 3 ^ m) * n < 0 := by
      rw [hid]; exact mul_neg_of_pos_of_neg h2 (by linarith)
    have hG : (0 : ℚ) < 2 ^ k - 3 ^ m := by
      by_contra hG
      push Not at hG
      have : ((2 : ℚ) ^ k - 3 ^ m) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hG hn
      linarith
    refine ⟨?_, ?_⟩
    · have : (3 : ℚ) ^ m < 2 ^ k := by linarith
      exact_mod_cast this
    · rw [loopPt, div_lt_iff₀ hG]
      linarith
  · rintro ⟨hc, hx⟩
    have hc' : (3 : ℚ) ^ m < 2 ^ k := by exact_mod_cast hc
    have hG : (0 : ℚ) < 2 ^ k - 3 ^ m := by linarith
    rw [loopPt, div_lt_iff₀ hG] at hx
    have h3 : (2 : ℚ) ^ k * ((orbit n k : ℚ) - n) < 0 := by rw [← hid]; linarith
    have h4 : (orbit n k : ℚ) - n < 0 := by
      by_contra h5
      push Not at h5
      have := mul_nonneg h2.le h5
      linarith
    have : (orbit n k : ℚ) < n := by linarith
    exact_mod_cast this

/-- **For `k ≥ 1`, a cycle of length `k` through `n` is `n` equal to its loop point.** -/
theorem cycle_iff_loopPt (n : ℕ) {k : ℕ} (hk : 0 < k) : orbit n k = n ↔ loopPt n k = n := by
  have hid := loop_identity_rat n k
  have hne : (2 : ℚ) ^ k ≠ 3 ^ (oddSteps n k).card := by
    have := RH.TwoLogs.two_pow_ne_three_pow' (b₂ := (oddSteps n k).card) hk
    exact_mod_cast this
  have hG : (2 : ℚ) ^ k - 3 ^ (oddSteps n k).card ≠ 0 := sub_ne_zero.2 hne
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [loopPt, div_eq_iff hG]
  constructor
  · intro h
    have h' : (orbit n k : ℚ) = n := by exact_mod_cast h
    rw [h', sub_self, mul_zero] at hid
    linarith
  · intro h
    have h' : (2 : ℚ) ^ k * ((orbit n k : ℚ) - n) = 0 := by rw [← hid, h]; ring
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd h0 h2
    · have : (orbit n k : ℚ) = n := by linarith
      exact_mod_cast this

/-- **The conjecture on the loop points**: every `n ≥ 2` lies above the loop point of some contracting prefix of its orbit. -/
theorem collatz_iff_loop :
    CollatzConjecture ↔ ∀ n, 2 ≤ n → ∃ k, 3 ^ (oddSteps n k).card < 2 ^ k ∧ loopPt n k < n := by
  rw [collatz_iff_drops]
  exact forall_congr' fun n => imp_congr_right fun _ => exists_congr fun k => drops_iff_loop n k

/-- **`n` never drops exactly when at every step the prefix expands or `n` is at most its loop point.** -/
theorem not_drops_iff (n : ℕ) :
    ¬ Drops n ↔ ∀ k, 2 ^ k ≤ 3 ^ (oddSteps n k).card ∨ (n : ℚ) ≤ loopPt n k := by
  unfold Drops
  simp only [drops_iff_loop, not_exists, not_and_or, not_lt]

/-- **The least element of an orbit that never reaches 1 is at most the loop point of every contracting prefix of its orbit.**
This is the least element of a second cycle and of an escaping orbit alike. -/
theorem least_below_loops {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    ∃ i, 2 ≤ orbit n i ∧ ∀ k, 3 ^ (oddSteps (orbit n i) k).card < 2 ^ k → ((orbit n i : ℕ) : ℚ) ≤ loopPt (orbit n i) k := by
  obtain ⟨i, hi2, hnd, -⟩ := least_not_drops hn h1
  refine ⟨i, hi2, fun k hk => ?_⟩
  rcases (not_drops_iff _).1 hnd k with h | h
  · exact absurd hk (not_lt.2 h)
  · exact h

end RH.Collatz
