import Vendor.Whole.Dec29.CollatzWindow.Sandwich

/-!
# Three speculative plays on Collatz: named guesses, each wired by proof to one half of the conjecture

Tom, 2026-12-29: "make a few speculative lean plays".

Each play is a **named hypothesis** (a `def … : Prop`), never asserted. What is proved is only the wiring: the hypothesis implies a
statement about cycles or escapes, from the tree's theorems. The guesses were tested at stdout first; the tests are reported with
each.

**Play 1: the gap's prime filters outrun the patterns.** At each prime power of `2^K − 3^m` about one pattern in `p^e` passes
(§340, §341), so about `C(K, m)/D` patterns of type `(K, m)` close. `closingCount K m` counts the starts `r < 2^K` whose first `K` steps
have `m` odd ones and `2^K − 3^m ∣ S`. **`FiltersOutrun`**: for every charged type on the future sheet, `closingCount · D ≤ K · C(K, m)`.
**`cycle_gap_le_of_filters`**: under it every nontrivial cycle has `2^K − 3^m ≤ K · C(K, m)`. At stdout, `2^K − 3^m > K · C(K, m)` for every
`(K, m)` with `2966 ≤ m < 3200` (and every 97th `m` to 6000) and every charge allowed by `charge_lower` (`c ≥ m log₂ (6/5)`), 129 735 pairs:
so the guess would leave no cycle there. Without the charge bound it fails at charges 1 to 216; the low charges must come from the heat.
For lengths up to 20 the guess holds exactly (no charged type closes at all).

**Play 2: a frozen start leaves the light cone.** **`FrozenDips`**: every `x > 10^6` has a prefix whose winding falls below the escape
threshold `k (2/log₂ 3 − 1 − C/x)`, `C = 2 log 2/(3 (log 3)²)`. **`collatz_of_frozenDips`**: it gives the whole conjecture, both halves:
an orbit that never reaches 1 has a point `x > 10^6` that never dips (`escape_deficit`). At stdout every `x` in `[10^6 + 1, 10^6 + 20000]`
dips within 154 steps. The guess is the conjecture in relativistic form (a start that reaches 1 dips, since the cycle `1 → 2 → 1` winds at
rate 0): its content is the reading, not a reduction.

**Play 3: the amplituhedron's parity keeps closing words closing.** **`ParityKeepsClosing`**: for a word on the future sheet with an odd
step and `2^K − 3^m ∣ S`, its parity image (§332) also has `2^{K} − 3^{m'} ∣ S'`. **`parity_play`**: under it, such a word whose parity image
stays on the future sheet with at most 2965 odd steps is the ground state read from 2. So a nontrivial cycle would have to send its parity
image across the light cone or past 2965 odd steps. At stdout the guess holds on all 36 future closing words of length up to 18 except the
zero word at odd lengths, which the hypothesis excludes by asking for an odd step.

**What it teaches.** Play 1 carries real weight: the 1/p filters at every prime of the gap, multiplied, would beat the number of patterns
on every allowed charge in the tested range, and only the low charges, already excluded by the heat, escape the count. Play 2 is the
conjecture itself, read as "every frozen start eventually falls off the light cone". Play 3 would push every nontrivial cycle across the
cone through the amplituhedron's parity. None of the three hypotheses is proved.

**Triviality check.** `cycle_gap_le_of_filters` is Terras (`parity_mod`) and `orbit_affine` on the cycle's own residue;
`collatz_of_frozenDips` is `escape_deficit`; `parity_play` is `future_integral_words` with the parity's involution. The hypotheses are
open; no range moves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-! ## Play 1: the gap's prime filters outrun the patterns -/

/-- The starts `r < 2^K` whose first `K` steps have `m` odd ones and `2^K − 3^m ∣ S`. -/
def closingCount (K m : ℕ) : ℕ :=
  ((range (2 ^ K)).filter (fun r => patOdd (natPat r) K = m ∧ (2 ^ K - 3 ^ m) ∣ patGap (natPat r) K)).card

/-- **Play 1 (a guess)**: on every charged type of the future sheet, `closingCount · (2^K − 3^m) ≤ K · C(K, m)`. -/
def FiltersOutrun : Prop :=
  ∀ K m : ℕ, 0 < m → 3 ^ m < 2 ^ K → K < 2 * m → closingCount K m * (2 ^ K - 3 ^ m) ≤ K * K.choose m

/-- **Under Play 1, every nontrivial cycle has `2^K − 3^m ≤ K · C(K, m)`.** -/
theorem cycle_gap_le_of_filters (h : FiltersOutrun) {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (hnt : ¬ (n = 1 ∨ n = 2)) : 2 ^ K - 3 ^ (oddSteps n K).card ≤ K * K.choose (oddSteps n K).card := by
  set m := (oddSteps n K).card with hmdef
  obtain ⟨hne, hlt⟩ := three_pow_lt_two_pow hn hK0 hK
  have hm : 0 < m := hne.card_pos
  have hK2 : K < 2 * m := by
    have h1 := K_le_two_m hn hK
    have h2 : K ≠ 2 * m := fun he => hnt ((knot_zero_iff hn hK0 hK).1 he)
    omega
  have hagree : ∀ i < K, natPat (n % 2 ^ K) i = natPat n i := by
    intro i hi; unfold natPat; rw [← parity_mod n hi]
  have hO : patOdd (natPat (n % 2 ^ K)) K = m := by rw [patOdd_congr hagree, patOdd_natPat]
  have hG : patGap (natPat (n % 2 ^ K)) K = gapSum n K := by rw [patGap_congr hagree, patGap_natPat]
  have hS : gapSum n K = (2 ^ K - 3 ^ m) * n := by
    have hA := orbit_affine n K
    rw [hK] at hA
    rw [Nat.sub_mul]
    exact Nat.eq_sub_of_add_eq (by rw [hA]; ring)
  have hmem : n % 2 ^ K ∈ (range (2 ^ K)).filter
      (fun r => patOdd (natPat r) K = m ∧ (2 ^ K - 3 ^ m) ∣ patGap (natPat r) K) := by
    refine mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), hO, ?_⟩
    rw [hG, hS]
    exact dvd_mul_right _ _
  have hc : 0 < closingCount K m := card_pos.2 ⟨_, hmem⟩
  calc 2 ^ K - 3 ^ m ≤ closingCount K m * (2 ^ K - 3 ^ m) := Nat.le_mul_of_pos_left _ hc
    _ ≤ K * K.choose m := h K m hm hlt hK2

/-! ## Play 2: a frozen start leaves the light cone -/

/-- **Play 2 (a guess)**: every `x > 10^6` has a prefix whose winding falls below the escape threshold. -/
def FrozenDips : Prop :=
  ∀ x : ℕ, 1000000 < x → ∃ k : ℕ,
    2 * ((oddSteps x k).card : ℝ) - k < (k : ℝ) * (2 * log 2 / log 3 - 1 - 2 * log 2 / (3 * log 3 ^ 2 * x))

/-- **Under Play 2, every positive start reaches 1.** -/
theorem collatz_of_frozenDips (h : FrozenDips) : CollatzConjecture := by
  intro n hn
  by_contra hno
  push Not at hno
  obtain ⟨x, hx, -, hall⟩ := escape_deficit hn hno
  obtain ⟨k, hk⟩ := h x (by omega)
  have := hall k
  linarith

/-! ## Play 3: the amplituhedron's parity keeps closing words closing -/

/-- **Play 3 (a guess)**: a closing word of the future sheet with an odd step has a closing parity image. -/
def ParityKeepsClosing : Prop :=
  ∀ (ε : ℕ → Bool) (K : ℕ), 0 < patOdd ε K → 3 ^ patOdd ε K < 2 ^ K →
    ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ) →
      ((2 : ℤ) ^ K - 3 ^ patOdd (parityPat ε) K) ∣ (patGap (parityPat ε) K : ℤ)

theorem patOdd_all_true {ε : ℕ → Bool} {K : ℕ} (h : ∀ i < K, ε i = true) : patOdd ε K = K := by
  unfold patOdd
  rw [filter_true_of_mem (fun i hi => h i (mem_range.1 hi)), card_range]

theorem patOdd_all_false {ε : ℕ → Bool} {K : ℕ} (h : ∀ i < K, ε i = false) : patOdd ε K = 0 := by
  unfold patOdd
  rw [filter_false_of_mem (fun i hi => by simp [h i (mem_range.1 hi)]), card_empty]

/-- **Under Play 3**, a closing word of the future sheet with an odd step, whose parity image stays on the future sheet with at most
2965 odd steps, is the ground state read from 2. -/
theorem parity_play (h : ParityKeepsClosing) {ε : ℕ → Bool} {K : ℕ} (hm : 0 < patOdd ε K) (hlt : 3 ^ patOdd ε K < 2 ^ K)
    (hD : ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ)) (hlt' : 3 ^ patOdd (parityPat ε) K < 2 ^ K)
    (hm' : patOdd (parityPat ε) K ≤ 2965) : ∀ i < K, ε i = natPat 2 i := by
  have hP := h ε K hm hlt hD
  have hinv : ∀ i, ε i = xor (parityPat ε i) (decide (i % 2 = 1)) := fun i => (congrFun (parityPat_involutive ε) i).symm
  rcases future_integral_words hlt' hm' hP with hA | hB | hC
  · intro i hi
    rw [hinv i, hA i hi, ← congrFun parity_zero_two i]
    rfl
  · exfalso
    have hall : ∀ i < K, ε i = true := by
      intro i hi
      rw [hinv i, hB i hi]
      have := congrFun (apex_swap.2.1) i
      exact this
    have hK : patOdd ε K = K := patOdd_all_true hall
    rw [hK] at hlt
    have : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
    omega
  · exfalso
    have hall : ∀ i < K, ε i = false := by
      intro i hi
      rw [hinv i, hC i hi]
      have h2 := congrFun (parityPat_involutive (fun _ => false)) i
      rw [parity_zero_two] at h2
      exact h2
    have := patOdd_all_false hall
    omega

end RH.CollatzWindow
