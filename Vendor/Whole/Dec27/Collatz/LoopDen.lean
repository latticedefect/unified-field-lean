import Vendor.Whole.Dec27.Collatz.LoopPoint
import Vendor.Whole.Dec27.Collatz.KneserLoop

/-!
# The loop point's denominator is the eigenlattice index; its primes are the legs

Tom, 2026-12-28: "pretty cool huh", "how to prove?".

**What was there.** The loop point `loopPt n k = S/(2^k − 3^m)` and the drop criterion (`LoopPoint`); the eigenlattice of the
holonomy, of index `eigenIndex = |G|/gcd(G, S)` (`index_eigenLattice`, `EigenLattice`), the loop's modification `loopMod` with
`up = eigenIndex` and legs its primes (`eigenMod_up`, `mem_loop_legs_iff`), balanced exactly on cycles (`cycle_iff_balanced`,
`KneserLoop.cycle_iff_trivial`). Mathlib: `Rat.den_divInt` (`(a /. b).den = |b|/gcd(b, a)`), `Rat.divInt_eq_div`.

**The proof.** With `g = gcd(G, S)`, `S = g s` and `G = g d` with `s`, `d` coprime (`eigenD_mul`, `eigenD_coprime`), so
`S/G = s/d` is in lowest terms and its denominator is `|d| = |G|/g`, the index.

* `patLoopPt ε K`: the loop point of a pattern; `loopPt_eq_pat`: for the word of `n` it is `loopPt n k`.
* `den_div_int`: `(S/G).den = |G|/gcd(G, S)`; `eigenIndex_eq`: `eigenIndex = |b − a|/gcd(b − a, S)`.
* **`patLoopPt_den`**: the loop point's denominator is the step up of the loop's modification, the eigenlattice index.
* **`loop_legs_eq_den`**: the legs, the primes of the gap where the cycle test fails, are the primes of the loop point's
  denominator.
* **`cycle_iff_den_one`**: a pattern with `3^m < 2^K` carries a whole-number cycle exactly when its loop point is a whole number.
* `loopPt_den`: the same for the word of a natural `n`.

**What it teaches.** The loop point is one rational number read at every place. At the real place its position against `n`
decides whether `n` drops (`drops_iff_loop`); at 2 it is congruent to `n` mod `2^k` (`two_pow_dvd_loop`); at the primes of the gap
its denominator is the lattice modification, and the primes where it fails to be integral are the legs. A cycle is a loop point
that is a whole number and equals its start.

**Triviality check.** `den_divInt` and matching two gcds; `cycle_iff_den_one` is `pattern_cycle_iff` through it. What is new is the
identification of the modification's index with the loop point's denominator. **Not here:** any bound on that denominator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

/-- The loop point of the first `K` letters of a pattern: `S/(2^K − 3^m)`. -/
def patLoopPt (ε : ℕ → Bool) (K : ℕ) : ℚ := (patGap ε K : ℚ) / (2 ^ K - 3 ^ patOdd ε K)

/-- For the word of `n` it is `loopPt n k`. -/
theorem loopPt_eq_pat (n k : ℕ) : loopPt n k = patLoopPt (natPat n) k := by
  rw [loopPt, patLoopPt, patGap_natPat, patOdd_natPat]

/-- **The denominator of `S/G`** is `|G|/gcd(G, S)`. -/
theorem den_div_int (S G : ℤ) (hG : G ≠ 0) : ((S : ℚ) / G).den = G.natAbs / Int.gcd G S := by
  rw [← Rat.divInt_eq_div, Rat.den_divInt, if_neg hG]

/-- The eigenlattice index is `|b − a|/gcd(b − a, S)`. -/
theorem eigenIndex_eq (a S b : ℤ) (hab : a ≠ b) : eigenIndex a S b = (b - a).natAbs / Int.gcd (b - a) S := by
  have hd := eigenD_mul (S := S) hab
  have hg : (eigenGcd a S b).natAbs = Int.gcd (b - a) S := by
    rw [eigenGcd, ← Int.coe_gcd, Int.natAbs_natCast]
  have hg0 : 0 < (eigenGcd a S b).natAbs := Int.natAbs_pos.2 (eigenGcd_ne_zero hab)
  rw [eigenIndex, ← hg, ← hd, Int.natAbs_mul, Nat.mul_div_cancel _ hg0]

/-- **The loop point's denominator is the step up of the loop's modification**, the index of the eigenlattice. -/
theorem patLoopPt_den (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) :
    (patLoopPt ε K).den = (loopMod ε K hne).up := by
  rw [loopMod, eigenMod_up, eigenIndex_eq _ _ _ hne]
  have hG : (2 : ℤ) ^ K - 3 ^ patOdd ε K ≠ 0 := sub_ne_zero.2 hne.symm
  have h := den_div_int (patGap ε K : ℤ) (2 ^ K - 3 ^ patOdd ε K) hG
  rw [patLoopPt]
  push_cast at h
  exact h

/-- **The legs are the primes of the loop point's denominator.** -/
theorem loop_legs_eq_den (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) :
    (loopMod ε K hne).legs = (patLoopPt ε K).den.primeFactors := by
  rw [patLoopPt_den ε K hne, loopMod, eigenMod_up]
  rfl

/-- **A pattern carries a whole-number cycle exactly when its loop point is a whole number.** -/
theorem cycle_iff_den_one (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔ (patLoopPt ε K).den = 1 := by
  rw [cycle_iff_balanced ε hlt, RH.AbsoluteShtuka.LegModification.balanced_iff, patLoopPt_den _ _
    (three_pow_ne_two_pow_of_lt hlt), loopMod_down, eq_comm]

/-- **For the word of a natural `n`**: the loop point's denominator is the step up of its modification. -/
theorem loopPt_den (n k : ℕ) (hne : (3 : ℤ) ^ patOdd (natPat n) k ≠ 2 ^ k) :
    (loopPt n k).den = (loopMod (natPat n) k hne).up := by
  rw [loopPt_eq_pat, patLoopPt_den _ _ hne]

end RH.Collatz
