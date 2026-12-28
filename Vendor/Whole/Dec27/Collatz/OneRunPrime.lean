import Vendor.Whole.Dec27.Collatz.LoopDen

/-!
# A failing gap prime for every one-run pattern whose `3^k` does not begin with `k` ones in binary

Tom, 2026-12-28: "Cycle half. Seek a failing gap prime for every nontrivial pattern; drop half left aside".

**What was there.** A pattern carries a whole-number cycle exactly when `G = 2^K − 3^m` divides `S` (`pattern_cycle_iff`), exactly
when its loop modification has no legs, the legs being the primes `p` of the gap with `p^{v_p(G)} ∤ S` (`mem_loop_legs_iff`,
`loop_legs_eq_den`, `cycle_iff_balanced`). Steiner's circuits (`CycleCircuit`): a cycle with one run of `k` odd steps satisfies
`2^{k+l} − 3^k ∣ 2^l − 1` and, through the two-log bound, `k ≤ 1.7·10¹³` (`circuit_steiner`, `circuit_run_le`). In
`FifthsCircle`: `log 3/log 2` is irrational, the Pythagorean comma; no continued fraction of `log 3/log 2` and no high-precision
bounds on `log 2`, `log 3` are in the tree.

**The one-run patterns.** `oneRun k`: `k` odd steps, then even ones; over `K = k + l` steps `m = k` (`patOdd_oneRun`) and
`S = 3^k − 2^k` (`patGap_oneRun`).

* **`one_run_cycle_iff`**: for `3^k < 2^{k+l}`, the pattern carries a whole-number cycle exactly when `2^{k+l} − 3^k ∣ 2^l − 1`
  (`3^k − 2^k = −G + 2^k (2^l − 1)`, and `G` is odd).
* **`one_run_cycle_bits`**: so a one-run cycle has `2^{k+l} − 2^l < 3^k`: the binary expansion of `3^k` begins with `k` ones.
* **`one_run_failing_prime`**: if `3^k` does not begin with `k` ones (`3^k ≤ 2^{k+l} − 2^l`), the loop modification of the pattern has a
  leg: a prime of the gap at which the cycle test fails.

**What it teaches.** For one run of odd steps the cycle test at every prime of the gap together comes down to the leading binary
digits of one number, `3^k`: the pattern fails unless `3^k` lies in the last `2^l` below `2^{k+l}`, that is unless `k log₂ 3` is
within about `2^{1−k}/log 2` of an integer from below. That is a single Diophantine condition on `log₂ 3`; the two-log bound
excludes it past `k ≈ 1.7·10¹³` (`circuit_run_le`), and computed at stdout it holds below `k = 5000` only at `k = 1`, the loop
`1 → 2 → 1`.

**Triviality check.** `one_run_cycle_iff` is `pattern_cycle_iff` with `S` and a coprimality; the bits are `G ≤ 2^l − 1` from the
divisibility. **Not here:** the range `2 ≤ k ≤ 1.7·10¹³`, which needs the continued fraction of `log 3/log 2` to about 27 digits
(a certified computation), and every pattern with two or more runs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-- One run: `k` odd steps, then even ones. -/
def oneRun (k : ℕ) (i : ℕ) : Bool := decide (i < k)

theorem patOdd_oneRun (k j : ℕ) : patOdd (oneRun k) (k + j) = k := by
  unfold patOdd
  have : (range (k + j)).filter (fun i => oneRun k i = true) = range k := by
    ext i
    simp only [mem_filter, mem_range, oneRun, decide_eq_true_eq]
    omega
  rw [this, card_range]

theorem patGap_oneRun_le (k : ℕ) : ∀ i ≤ k, patGap (oneRun k) i = 3 ^ i - 2 ^ i
  | 0, _ => by simp [patGap]
  | i + 1, hi => by
    have ih := patGap_oneRun_le k i (by omega)
    have hε : oneRun k i = true := by simp [oneRun]; omega
    rw [patGap, if_pos hε, ih, pow_succ, pow_succ]
    have h : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by norm_num) i
    set a := 3 ^ i
    set b := 2 ^ i
    omega

theorem patGap_oneRun (k j : ℕ) : patGap (oneRun k) (k + j) = 3 ^ k - 2 ^ k := by
  induction j with
  | zero => exact patGap_oneRun_le k k le_rfl
  | succ j ih =>
    have hε : oneRun k (k + j) = false := by simp [oneRun]
    rw [show k + (j + 1) = (k + j) + 1 by ring, patGap, hε]
    simpa using ih

/-- The gap of a one-run pattern is odd, so prime to every power of 2. -/
theorem one_run_gap_coprime {k l : ℕ} (hkl : 0 < k + l) (e : ℕ) :
    IsCoprime ((2 : ℤ) ^ (k + l) - 3 ^ k) (2 ^ e) := by
  have hodd : Odd ((2 : ℤ) ^ (k + l) - 3 ^ k) :=
    Even.sub_odd ((even_two).pow_of_ne_zero hkl.ne') (Odd.pow (by decide))
  obtain ⟨t, ht⟩ := hodd
  have h2 : IsCoprime ((2 : ℤ) ^ (k + l) - 3 ^ k) 2 := ⟨1, -t, by rw [ht]; ring⟩
  exact h2.pow_right

/-- **A one-run pattern carries a cycle exactly when `2^{k+l} − 3^k ∣ 2^l − 1`.** -/
theorem one_run_cycle_iff {k l : ℕ} (hlt : 3 ^ k < 2 ^ (k + l)) :
    (∃ N : ℕ, orbit N (k + l) = N ∧ ∀ i < k + l, (orbit N i % 2 = 1 ↔ oneRun k i = true)) ↔
      ((2 : ℤ) ^ (k + l) - 3 ^ k) ∣ (2 ^ l - 1) := by
  have hlt' : 3 ^ patOdd (oneRun k) (k + l) < 2 ^ (k + l) := by rw [patOdd_oneRun]; exact hlt
  have hkl : 0 < k + l := by
    rcases Nat.eq_zero_or_pos (k + l) with h | h
    · rw [h] at hlt; simp at hlt
    · exact h
  rw [pattern_cycle_iff _ hlt', patOdd_oneRun, patGap_oneRun]
  have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hcast : ((3 ^ k - 2 ^ k : ℕ) : ℤ) = 3 ^ k - 2 ^ k := by push_cast [Nat.cast_sub hle]; ring
  rw [hcast]
  have e : (3 : ℤ) ^ k - 2 ^ k = -((2 : ℤ) ^ (k + l) - 3 ^ k) + 2 ^ k * (2 ^ l - 1) := by ring
  rw [e, dvd_add_right (dvd_neg.2 dvd_rfl)]
  exact ⟨fun h => IsCoprime.dvd_of_dvd_mul_left (one_run_gap_coprime hkl k) h, fun h => dvd_mul_of_dvd_right h _⟩

/-- **A one-run cycle needs `3^k` to begin with `k` ones in binary**: `2^{k+l} − 2^l < 3^k`. -/
theorem one_run_cycle_bits {k l : ℕ} (hlt : 3 ^ k < 2 ^ (k + l))
    (hc : ∃ N : ℕ, orbit N (k + l) = N ∧ ∀ i < k + l, (orbit N i % 2 = 1 ↔ oneRun k i = true)) :
    (2 : ℤ) ^ (k + l) - 2 ^ l < 3 ^ k := by
  have hd := (one_run_cycle_iff hlt).1 hc
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      simp at hlt
      omega
    · exact h
  have hG : (0 : ℤ) < 2 ^ (k + l) - 3 ^ k := by
    have : ((3 ^ k : ℕ) : ℤ) < ((2 ^ (k + l) : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this
    linarith
  have hpos : (0 : ℤ) < 2 ^ l - 1 := by
    have : (2 : ℤ) ≤ 2 ^ l := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    linarith
  have hle := Int.le_of_dvd hpos hd
  linarith

/-- **A failing gap prime**: if `3^k` does not begin with `k` ones in binary, the one-run pattern's loop modification has a leg. -/
theorem one_run_failing_prime {k l : ℕ} (hlt : 3 ^ k < 2 ^ (k + l)) (hbits : (3 : ℤ) ^ k ≤ 2 ^ (k + l) - 2 ^ l) :
    (loopMod (oneRun k) (k + l)
      (three_pow_ne_two_pow_of_lt (by rw [patOdd_oneRun]; exact hlt))).legs.Nonempty := by
  have hlt' : 3 ^ patOdd (oneRun k) (k + l) < 2 ^ (k + l) := by rw [patOdd_oneRun]; exact hlt
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hup : (loopMod (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')).up = 1 := by
    have hl := loop_legs_eq_den (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')
    rw [hempty, patLoopPt_den] at hl
    have hne0 := (loopMod (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')).up_ne_zero
    rcases Nat.primeFactors_eq_empty.1 hl.symm with h | h
    · exact absurd h (by
        unfold RH.AbsoluteShtuka.LegModification.up
        exact hne0)
    · exact h
  have hbal : (loopMod (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')).Balanced := by
    rw [RH.AbsoluteShtuka.LegModification.balanced_iff, loopMod_down, hup]
  have hc := (cycle_iff_balanced (oneRun k) hlt').2 hbal
  have := one_run_cycle_bits hlt hc
  linarith

end RH.Collatz
