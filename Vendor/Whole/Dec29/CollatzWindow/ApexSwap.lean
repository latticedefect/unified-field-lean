import Vendor.Whole.Dec29.CollatzWindow.Boosts
import Vendor.Whole.Dec29.AmplituhedronCodes.FlipTiling

/-!
# The amplituhedron's parity swaps the two apexes: the loop at `−1` and the cycle `1 → 2 → 1` are one word in two parities

Tom, 2026-12-29: "its future and past the direction in time or backwards, and the amplitudehodron", "so the sheet swap brings it back
eventually", "its the amplitudehdron", "Prove the apex swap".

**What was there.** The amplituhedron as binary code (`RH.AmplituhedronCodes`, §Dec29): a sign word, its flip word `flip` (a one where
neighbouring signs differ), `nflips_eq_wt`, and the parity of Arkani-Hamed, Thomas and Trnka's §11, `Z_a ↦ (−1)^a Z_a`, which re-signs by
the alternating word `alt` and exchanges flips with agreements, `k ↦ N − k` (**`parity_flips`**). On the Collatz side the pattern
machinery (`patStep`, `patOrbit`, `patOdd`, `patGap`, `pat_loop`, `pattern_cycle_iff`), the sheets of `Boosts.lean` (`arrow_of_time`: the
loops at `−5` and `−17` live where `3^m > 2^K`), and the cycle `1 → 2 → 1`.

**1. The parity on Collatz words.** `parityPat ε` flips the letter at every odd place. **`parityPat_involutive`**: twice is the identity.
`collatzSigns ε N`, the sign word of the first `N + 1` steps (a one at an odd step). **`collatzSigns_parity`**: the parity of a word is its
sign word re-signed by `alt`, the amplituhedron's own parity. **`parity_flips_collatz`**: so it exchanges the run boundaries of a word with
its run interiors, `k ↦ N − k`.

**2. The two apexes swap.** `pastApex` (every step odd) and `futureApex` (odd, even, odd, even). **`natPat_one`**: the future apex is the
word of 1, the cycle `1 → 2 → 1` (**`orbit_one_even`**). **`pastApex_loop`**: the past apex closes on `−1` at every length.
**`futureApex_loop`**: the future apex closes on 1. **`parity_past`**, **`parity_future`**: the parity sends each apex to the other.
**`apex_flips`**: the past apex has no flips, the future apex flips at every slot. **`apex_swap`**: together. **`parity_zero_two`**: it also
pairs the fixed point `0` (no odd steps) with the word of 2, `natPat 2`: the four trivial loop points pair as `−1 ↔ 1`, `0 ↔ 2`.

**3. It does not carry the excited loops.** `minusFive`, the loop `−5 → −7 → −10` read twice (`110110`). **`parity_sends_minus_five`**:
its loop point is `−5`, the parity's image `100011` has loop point `89/37` (`37 = 2^6 − 3^3`, `89` its corner), and no whole number
follows the image. **`parity_sends_minus_seventeen`**: the loop through `−17`, read twice (`K = 22`, `m = 14`), goes to a word with
`m = 11` whose loop point is `19097717/4017157`, followed by no whole number. At stdout, over every word of even length up to 16, 38
close on a whole number and the parity keeps exactly the 32 that repeat the trivial loops.

**What it teaches.** The bipyramid's two apexes, the loop at `−1` on the past sheet (`K/m = 1`) and the ground state `1 → 2 → 1` on the
future sheet (`K/m = 2`), are one word in the amplituhedron's two parities: every slot an agreement, or every slot a flip. The parity is an
involution, so the swap brings the apex back. The ground states pair across the light cone; the loops whose integrality is earned do not:
`−5` and `−17` have no partner on the future sheet under this swap, because the parity keeps the word's letters but not whether
`2^K − 3^m` divides its corner. A swap that keeps that divisibility is what would carry loops between the sheets.

**Triviality check.** `parityPat` is pointwise `xor` with the parity of the place; the apex statements are evaluations and two
inductions; `parity_flips_collatz` is `parity_flips` through `collatzSigns_parity`; the `−5` and `−17` statements are evaluations with
`pattern_cycle_iff`. No range moves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-! ## 1. The parity on Collatz words -/

/-- **The amplituhedron's parity on a Collatz word**: flip the letter at every odd place. -/
def parityPat (ε : ℕ → Bool) : ℕ → Bool := fun i => xor (ε i) (decide (i % 2 = 1))

/-- **The parity is an involution.** -/
theorem parityPat_involutive (ε : ℕ → Bool) : parityPat (parityPat ε) = ε := by
  funext i
  simp [parityPat]

/-- The sign word of the first `N + 1` steps: a one at an odd step. -/
def collatzSigns (ε : ℕ → Bool) (N : ℕ) : Fin (N + 1) → ZMod 2 := fun j => if ε j then 1 else 0

/-- **The parity is the amplituhedron's re-signing by `(−1)^a`.** -/
theorem collatzSigns_parity (ε : ℕ → Bool) (N : ℕ) :
    collatzSigns (parityPat ε) N = collatzSigns ε N + RH.AmplituhedronCodes.alt N := by
  funext j
  have hz : ((j : ℕ) : ZMod 2) = if (j : ℕ) % 2 = 1 then 1 else 0 := by
    rw [← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h <;> simp [h]
  simp only [collatzSigns, parityPat, RH.AmplituhedronCodes.alt, Pi.add_apply, hz]
  by_cases h : (j : ℕ) % 2 = 1 <;> by_cases he : ε j = true <;> simp [h, he]
  all_goals rfl

/-- **The parity exchanges a word's flips with its agreements**: `k ↦ N − k` (`parity_flips`). -/
theorem parity_flips_collatz (ε : ℕ → Bool) (N : ℕ) :
    RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (collatzSigns (parityPat ε) N)) =
      N - RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (collatzSigns ε N)) := by
  rw [collatzSigns_parity]
  exact RH.AmplituhedronCodes.parity_flips _

/-! ## 2. The two apexes swap -/

/-- **The past apex**: every step odd, the loop at `−1`. -/
def pastApex : ℕ → Bool := fun _ => true

/-- **The future apex**: odd, even, odd, even, the cycle `1 → 2 → 1`. -/
def futureApex : ℕ → Bool := fun i => decide (i % 2 = 0)

theorem orbit_one_even : ∀ j, orbit 1 (2 * j) = 1
  | 0 => rfl
  | j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, orbit_succ, orbit_succ, orbit_one_even j]
    rfl

/-- **The future apex is the word of 1.** -/
theorem natPat_one : natPat 1 = futureApex := by
  funext i
  unfold natPat futureApex
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by ring, orbit_one_even]
    simp
  · rw [orbit_succ, orbit_one_even]
    have : T 1 = 2 := rfl
    rw [this]
    simp [Nat.add_mod]

/-- **The past apex closes on `−1` at every length.** -/
theorem pastApex_loop : ∀ K, patOrbit pastApex (-1) K = -1
  | 0 => rfl
  | K + 1 => by
    rw [patOrbit, pastApex_loop K]
    simp [pastApex, patStep]
    norm_num

/-- **The future apex closes on 1.** -/
theorem futureApex_loop : patOrbit futureApex 1 2 = 1 := by
  simp [patOrbit, patStep, futureApex]
  norm_num

theorem parity_past : parityPat pastApex = futureApex := by
  funext i
  simp only [parityPat, pastApex, futureApex]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

theorem parity_future : parityPat futureApex = pastApex := by
  rw [← parity_past, parityPat_involutive]

/-- **The past apex has no flips; the future apex flips at every slot.** -/
theorem apex_flips (N : ℕ) :
    RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (collatzSigns pastApex N)) = 0 ∧
      RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (collatzSigns futureApex N)) = N := by
  have h0 : RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (collatzSigns pastApex N)) = 0 := by
    have hf : RH.AmplituhedronCodes.flip (collatzSigns pastApex N) = 0 := by
      funext i
      simp only [RH.AmplituhedronCodes.flip, collatzSigns, pastApex, if_true, Pi.zero_apply]
      rfl
    rw [hf]
    simp [RH.CodeLadder.wt]
  refine ⟨h0, ?_⟩
  rw [← parity_past, parity_flips_collatz, h0, Nat.sub_zero]

/-- **The apex swap**: the amplituhedron's parity sends the word of the loop at `−1` to the word of `1 → 2 → 1` and back; the first has
no flips and closes on `−1`, the second flips at every slot and closes on 1. -/
theorem apex_swap :
    parityPat pastApex = natPat 1 ∧ parityPat (natPat 1) = pastApex ∧
      (∀ K, patOrbit pastApex (-1) K = -1) ∧ patOrbit (natPat 1) 1 2 = 1 ∧
      (∀ N, RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (collatzSigns pastApex N)) = 0 ∧
        RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (collatzSigns (natPat 1) N)) = N) := by
  rw [natPat_one]
  exact ⟨parity_past, parity_future, pastApex_loop, futureApex_loop, apex_flips⟩

/-- **It pairs `0` with `2` too**: the word with no odd step goes to the word of 2. -/
theorem parity_zero_two : parityPat (fun _ => false) = natPat 2 := by
  have h2 : natPat 2 = fun i => decide (i % 2 = 1) := by
    funext i
    have e : ∀ j, orbit 2 (2 * j) = 2 ∧ orbit 2 (2 * j + 1) = 1 := by
      intro j
      induction j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j ih =>
        refine ⟨?_, ?_⟩
        · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, orbit_succ, ih.2]; rfl
        · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, orbit_succ, orbit_succ, ih.2]; rfl
    unfold natPat
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by ring, (e j).1]; simp
    · rw [(e j).2]; simp [Nat.add_mod]
  rw [h2]
  funext i
  simp [parityPat]

/-! ## 3. It does not carry the excited loops -/

/-- The loop point of the first `K` letters: `S/(2^K − 3^m)`. -/
def loopRat (ε : ℕ → Bool) (K : ℕ) : ℚ := patGap ε K / (2 ^ K - 3 ^ patOdd ε K)

/-- The loop `−5 → −7 → −10`, read twice: `110110`. -/
def minusFive : ℕ → Bool := fun i => decide (i % 3 ≠ 2)

/-- **The parity sends `−5` to `89/37`**: the loop point of `110110` is `−5`, that of its image `100011` is `89/37`, the image's own loop
of fractions closes there (`pat_loop`), and no whole number follows the image. -/
theorem parity_sends_minus_five :
    loopRat minusFive 6 = -5 ∧ loopRat (parityPat minusFive) 6 = 89 / 37 ∧
      patOrbit (parityPat minusFive) (89 / 37) 6 = 89 / 37 ∧
      ¬ ∃ N : ℕ, orbit N 6 = N ∧ ∀ i < 6, (orbit N i % 2 = 1 ↔ parityPat minusFive i = true) := by
  have o1 : patOdd minusFive 6 = 4 := by decide
  have g1 : patGap minusFive 6 = 85 := by decide
  have o2 : patOdd (parityPat minusFive) 6 = 3 := by decide
  have g2 : patGap (parityPat minusFive) 6 = 89 := by decide
  have l2 : loopRat (parityPat minusFive) 6 = 89 / 37 := by
    unfold loopRat; rw [o2, g2]; norm_num
  refine ⟨by unfold loopRat; rw [o1, g1]; norm_num, l2, ?_, ?_⟩
  · have h := pat_loop (parityPat minusFive) 6 (by rw [o2]; norm_num)
    rw [o2, g2] at h
    norm_num at h ⊢
    exact h
  · rw [pattern_cycle_iff _ (by rw [o2]; norm_num), o2, g2]
    norm_num

/-- The loop through `−17`, read twice. -/
def minusSeventeen : ℕ → Bool := fun i => decide (i % 11 < 4 ∨ (5 ≤ i % 11 ∧ i % 11 < 8))

/-- **The parity sends `−17` to `19097717/4017157`**, followed by no whole number. -/
theorem parity_sends_minus_seventeen :
    loopRat minusSeventeen 22 = -17 ∧ loopRat (parityPat minusSeventeen) 22 = 19097717 / 4017157 ∧
      ¬ ∃ N : ℕ, orbit N 22 = N ∧ ∀ i < 22, (orbit N i % 2 = 1 ↔ parityPat minusSeventeen i = true) := by
  have o1 : patOdd minusSeventeen 22 = 14 := by decide
  have g1 : patGap minusSeventeen 22 = 10007305 := by decide
  have o2 : patOdd (parityPat minusSeventeen) 22 = 11 := by decide
  have g2 : patGap (parityPat minusSeventeen) 22 = 19097717 := by decide
  refine ⟨by unfold loopRat; rw [o1, g1]; norm_num, by unfold loopRat; rw [o2, g2]; norm_num, ?_⟩
  rw [pattern_cycle_iff _ (by rw [o2]; norm_num), o2, g2]
  norm_num

end RH.CollatzWindow
