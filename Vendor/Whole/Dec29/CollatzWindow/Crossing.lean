import Vendor.Whole.Dec29.CollatzWindow.ApexSwap

/-!
# A swap of the sheets that keeps `2^K − 3^m ∣ S` is a second cycle: the future sheet has no room for the past loops

Tom, 2026-12-29: "Divisibility-keeping swap. Look for a sheet swap that keeps 2^K − 3^m | S, so loops cross the cone".

**What was there.** `pattern_cycle_iff`, `pattern_point` (a pattern with `D ∣ S` on the future sheet is the word of a whole-number
cycle); `cycles_million` (§314: no nontrivial cycle with at most 2965 odd steps); `natPat_one`, `parity_zero_two`, `apex_swap`
(§332: the amplituhedron's parity carries the loop at `−1` to `1 → 2 → 1` and sends `−5` to `89/37`).

**The search, at stdout.** For every length `K ≤ 14` the words with `D ∣ S` are: on the past sheet `1^K` (the loop at `−1`), with the
three rotations of `110` (`−5, −7, −10`) when `3 ∣ K` and the eleven rotations of the `−17` word when `11 ∣ K`; on the future sheet only
`0^K` (the fixed point `0`) and, for even `K`, `(10)^{K/2}` and `(01)^{K/2}` (the cycle `1 → 2 → 1`). No length-preserving candidate keeps
the divisibility on every such word: complement, reversal, re-signing by every periodic mask of period at most 4 (the amplituhedron's
parity is period 2), and their compositions with reversal all fail. The substitutions `1 ↦ u`, `0 ↦ v` with `|u|, |v| ≤ 3` that keep it
are the identity and those that send every word to the powers of one loop word: they collapse, and none carries `−5` or `−17` to a loop
of positive numbers.

**1. The future sheet, up to 2965 odd steps.** **`future_integral_words`**: a word with `3^m < 2^K`, `m ≤ 2965` and `D ∣ S` agrees on its
first `K` letters with `0^K`, with the word of 1, or with the word of 2. **`crossing_needs_length`**: so a divisibility-keeping image of any
word on the future sheet that is not one of these has at least 2966 odd steps: carrying the loop at `−5` (2 odd steps) to a loop of
positive numbers other than `1 → 2 → 1` multiplies its odd steps by at least 1483, and the loop at `−17` (7) by at least 424.

**2. No room at length 3 and 11.** A word of length `K` is a number below `2^K` read by its bits (`bitPat`). **`count_three`**: at length 3
four words keep the divisibility on the past sheet (`111`, `110`, `101`, `011`: the loops at `−1` and `−5, −7, −10`) and one on the future
sheet (`000`). **`count_eleven`**: at length 11, twelve and one. **`no_swap_three`**, **`no_swap_eleven`**: no map of words of one length
that keeps the divisibility carries the past loops injectively onto the future sheet (pigeonhole).

**What it teaches.** A swap of the sheets that keeps `2^K − 3^m ∣ S` and does not collapse the past loops would land them on loops of
positive numbers other than `1 → 2 → 1`, and every such loop has at least 2966 odd steps: the swap and a second cycle are the same object.
The amplituhedron's parity is the best a length-preserving swap can do: it carries the apex `−1` to the ground state, the one place on
the future sheet where a past loop can land, and must send the rest (`−5`, `−17`) off the integers. Below 2966 odd steps the future sheet
holds three words per length; the past sheet holds four at length 3 and twelve at length 11.

**Triviality check.** `future_integral_words` is `pattern_cycle_iff` with `cycles_million`; `crossing_needs_length` is its contrapositive;
`count_three` and `count_eleven` are evaluations; `no_swap_*` is the pigeonhole principle. No range moves beyond §314.
**Not here:** a divisibility-keeping swap that crosses the cone (it would be a second cycle, of at least 2966 odd steps).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-! ## 1. The future sheet, up to 2965 odd steps -/

/-- **On the future sheet, up to 2965 odd steps, the only words that keep `2^K − 3^m ∣ S` are `0^K` and the words of 1 and 2.** -/
theorem future_integral_words {ε : ℕ → Bool} {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) (hm : patOdd ε K ≤ 2965)
    (hD : ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ)) :
    (∀ i < K, ε i = false) ∨ (∀ i < K, ε i = natPat 1 i) ∨ (∀ i < K, ε i = natPat 2 i) := by
  rcases Nat.eq_zero_or_pos (patOdd ε K) with h0 | h0
  · left
    intro i hi
    by_contra hne
    have hmem : i ∈ (range K).filter (fun j => ε j = true) := by
      simp only [mem_filter, mem_range]; exact ⟨hi, by simpa using hne⟩
    have : 0 < patOdd ε K := by unfold patOdd; exact card_pos.2 ⟨i, hmem⟩
    omega
  · right
    obtain ⟨N, hN0, hN, hcard, hpat⟩ := pattern_point h0 ((pattern_cycle_iff ε hlt).2 hD)
    have hK0 : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · subst h; simp at hlt
      · exact h
    rcases cycles_million hN0 hK0 hN (by rw [hcard]; exact hm) with h1 | h2
    · left; intro i hi; rw [← hpat i hi, h1]
    · right; intro i hi; rw [← hpat i hi, h2]

/-- **A divisibility-keeping image off the ground states has at least 2966 odd steps.** -/
theorem crossing_needs_length {ε : ℕ → Bool} {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K)
    (hD : ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ))
    (hnt : ¬ ((∀ i < K, ε i = false) ∨ (∀ i < K, ε i = natPat 1 i) ∨ (∀ i < K, ε i = natPat 2 i))) :
    2966 ≤ patOdd ε K := by
  by_contra h
  exact hnt (future_integral_words hlt (by omega) hD)

/-! ## 2. No room at length 3 and 11 -/

/-- A word of length `K` as a number below `2^K`, read by its bits. -/
def bitPat (r : ℕ) : ℕ → Bool := fun i => r.testBit i

/-- On the past sheet with `D ∣ S`: `2^K < 3^m` and `3^m − 2^K ∣ S`. -/
def pastLoop (K r : ℕ) : Bool :=
  decide (2 ^ K < 3 ^ patOdd (bitPat r) K) && decide ((3 ^ patOdd (bitPat r) K - 2 ^ K) ∣ patGap (bitPat r) K)

/-- On the future sheet with `D ∣ S`: `3^m < 2^K` and `2^K − 3^m ∣ S`. -/
def futureLoop (K r : ℕ) : Bool :=
  decide (3 ^ patOdd (bitPat r) K < 2 ^ K) && decide ((2 ^ K - 3 ^ patOdd (bitPat r) K) ∣ patGap (bitPat r) K)

/-- **At length 3: four loops on the past sheet, one on the future sheet.** -/
theorem count_three : ((range (2 ^ 3)).filter (fun r => pastLoop 3 r = true)).card = 4 ∧
    ((range (2 ^ 3)).filter (fun r => futureLoop 3 r = true)).card = 1 := by decide +kernel

/-- **At length 11: twelve loops on the past sheet, one on the future sheet.** -/
theorem count_eleven : ((range (2 ^ 11)).filter (fun r => pastLoop 11 r = true)).card = 12 ∧
    ((range (2 ^ 11)).filter (fun r => futureLoop 11 r = true)).card = 1 := by decide +kernel

/-- Pigeonhole for words of one length. -/
theorem no_swap_of_card {K : ℕ}
    (hc : ((range (2 ^ K)).filter (fun r => futureLoop K r = true)).card <
      ((range (2 ^ K)).filter (fun r => pastLoop K r = true)).card) :
    ¬ ∃ Φ : ℕ → ℕ, (∀ r ∈ (range (2 ^ K)).filter (fun r => pastLoop K r = true),
        Φ r ∈ (range (2 ^ K)).filter (fun r => futureLoop K r = true)) ∧
      Set.InjOn Φ ((range (2 ^ K)).filter (fun r => pastLoop K r = true)) := by
  rintro ⟨Φ, hmap, hinj⟩
  have := Finset.card_le_card_of_injOn Φ hmap hinj
  omega

/-- **No divisibility-keeping swap of words of length 3 carries the past loops injectively onto the future sheet.** -/
theorem no_swap_three :
    ¬ ∃ Φ : ℕ → ℕ, (∀ r ∈ (range (2 ^ 3)).filter (fun r => pastLoop 3 r = true),
        Φ r ∈ (range (2 ^ 3)).filter (fun r => futureLoop 3 r = true)) ∧
      Set.InjOn Φ ((range (2 ^ 3)).filter (fun r => pastLoop 3 r = true)) :=
  no_swap_of_card (by rw [count_three.1, count_three.2]; norm_num)

/-- **Nor of length 11, where the loop at `−17` lives.** -/
theorem no_swap_eleven :
    ¬ ∃ Φ : ℕ → ℕ, (∀ r ∈ (range (2 ^ 11)).filter (fun r => pastLoop 11 r = true),
        Φ r ∈ (range (2 ^ 11)).filter (fun r => futureLoop 11 r = true)) ∧
      Set.InjOn Φ ((range (2 ^ 11)).filter (fun r => pastLoop 11 r = true)) :=
  no_swap_of_card (by rw [count_eleven.1, count_eleven.2]; norm_num)

end RH.CollatzWindow
