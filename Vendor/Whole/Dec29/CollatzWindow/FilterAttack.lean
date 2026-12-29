import Vendor.Whole.Dec29.CollatzWindow.Plays

/-!
# The attack on the filter guess: the window law at the full gap, and why it cannot reach `FiltersOutrun`

Tom, 2026-12-29: "Attack the filter guess. Try to prove FiltersOutrun from the window law and the walk on (S, 3^m)".

**What was there.** `window_at_most_one` (§341: at a prime `p`, sliding the last odd step through `orderOf 2` places, at most one
placement passes), `prependMap_bijective` (the walk on `(S, 3^m)` mod `N` is doubly stochastic), `phaseSum_lastAt`, `dvd_iff_phaseSum`;
`closingCount`, `FiltersOutrun`, `cycle_gap_le_of_filters` (§355); `gap_not_three`.

**1. The window law at the full gap.** **`window_distinct_mod`**, **`window_at_most_one_mod`**: for every `N` prime to 6, not only primes,
sliding the last odd step of a word through `orderOf 2` consecutive places in `ZMod N` gives pairwise distinct phase sums, so at most one
placement has `N ∣ S` (trailing halvings do not change `S`, **`patGap_lastAt_tail`**). **`gap_coprime_two`**, **`gap_coprime_three`**: the
gap `2^K − 3^m` is prime to 6. **`closing_window`**: so for each prefix, at most one completion of type `(K, m)` closes in every window
of `orderOf 2` places mod `2^K − 3^m`.

**2. What the window law can count, at stdout.** Grouping words by their prefix, the closing words of type `(K, m)` number at most
`C(K, m)/ord_D(2) + C(K − 1, m − 1)`; the second term, one free completion per prefix, dominates. At `(24, 14)` this allows 1 144 070
closing words, against `K · C(K, m)/D = 3.92` in the guess; at `(40, 24)`, `3.8 · 10^10` against `3.08`. The window law is short of the
guess by the size of the gap.

**3. Where the guess sits.** **`filters_at_iff`**: at every type with `K · C(K, m) < 2^K − 3^m`, the guess at that type holds exactly when no
word of that type closes. At stdout this is every type the heat allows with `2966 ≤ m < 3200` (§355). So in the range that matters the
guess is the cycle half itself: there are fewer patterns than residues mod `D`, and "one pattern in `D`" means "none".

**What it teaches.** The `1/p` laws are real at each prime and exact per period of 2, but they are statements about a fixed modulus as the
words grow. The cycle half asks about the modulus `D ≈ 2^K Λ`, which grows with the words and exceeds their number on every allowed type:
there the share is either `0` or at least `1/C(K, m)`, never `1/D`. An equidistribution argument cannot tell the two apart, so
`FiltersOutrun` cannot be derived from the window law or the walk: proving it at the allowed types is proving there are no cycles there.
The walk on `(S, 3^m)` has `K` steps on a state space of size about `D · ord(3)`, far too few to mix at that modulus.

**Triviality check.** `window_distinct_mod` is `window_distinct` with units in place of a field; `closing_window` applies it at the gap;
`filters_at_iff` is arithmetic. The attack does not prove `FiltersOutrun`; it shows why it cannot come from these tools. No range moves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-! ## 1. The window law at the full gap -/

/-- **Through one period of 2 mod `N` the phase sums are pairwise distinct**, for every `N` prime to 6. -/
theorem window_distinct_mod {N : ℕ} (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (ε : ℕ → Bool) (L : ℕ) {k₁ k₂ : ℕ}
    (h1 : L ≤ k₁) (h1' : L ≤ k₂) (hl1 : k₁ < L + orderOf (2 : ZMod N)) (hl2 : k₂ < L + orderOf (2 : ZMod N))
    (heq : phaseSum N (lastAt ε L k₁) (k₁ + 1) = phaseSum N (lastAt ε L k₂) (k₂ + 1)) : k₁ = k₂ := by
  rw [phaseSum_lastAt N ε h1, phaseSum_lastAt N ε h1', add_right_inj] at heq
  have hc : IsUnit (((3 : ZMod N)⁻¹) ^ patOdd ε L) :=
    (IsUnit.of_mul_eq_one 3 (by rw [mul_comm]; exact three_mul_inv h3)).pow _
  have hpow : (2 : ZMod N) ^ k₁ = 2 ^ k₂ := hc.mul_right_cancel heq
  have u2 : IsUnit (2 : ZMod N) := (ZMod.unitOfCoprime 2 h2).isUnit
  have key : ∀ a b : ℕ, a < b → (2 : ZMod N) ^ a = 2 ^ b → orderOf (2 : ZMod N) ≤ b - a := by
    intro a b hab h
    have e : (2 : ZMod N) ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e] at h
    have h1 : (2 : ZMod N) ^ (b - a) = 1 := (u2.pow a).mul_left_cancel (by rw [mul_one]; exact h.symm)
    exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · have := key k₁ k₂ h hpow; omega
  · exact h
  · have := key k₂ k₁ h hpow.symm; omega

/-- Trailing halvings do not change `S`. -/
theorem patGap_lastAt_tail (ε : ℕ → Bool) {L k : ℕ} (hLk : L ≤ k) :
    ∀ K, k < K → patGap (lastAt ε L k) K = patGap (lastAt ε L k) (k + 1)
  | 0, h => by omega
  | K + 1, h => by
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with e | e
    · rw [e]
    · have hK : lastAt ε L k K = false := by simp [lastAt, show ¬ K < L by omega, show K ≠ k by omega]
      rw [show patGap (lastAt ε L k) (K + 1) = (if lastAt ε L k K = true then 3 * patGap (lastAt ε L k) K + 2 ^ K
          else patGap (lastAt ε L k) K) from rfl, hK]
      simp only [Bool.false_eq_true, if_false]
      exact patGap_lastAt_tail ε hLk K e

/-- **At most one placement in a period of 2 mod `N` has `N ∣ S`**, for every `N` prime to 6. -/
theorem window_at_most_one_mod {N : ℕ} (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (ε : ℕ → Bool) (L K : ℕ)
    {k₁ k₂ : ℕ} (h1 : L ≤ k₁) (h1' : L ≤ k₂) (hl1 : k₁ < L + orderOf (2 : ZMod N))
    (hl2 : k₂ < L + orderOf (2 : ZMod N)) (hK1 : k₁ < K) (hK2 : k₂ < K)
    (hp1 : N ∣ patGap (lastAt ε L k₁) K) (hp2 : N ∣ patGap (lastAt ε L k₂) K) : k₁ = k₂ := by
  rw [patGap_lastAt_tail ε h1 K hK1] at hp1
  rw [patGap_lastAt_tail ε h1' K hK2] at hp2
  exact window_distinct_mod h2 h3 ε L h1 h1' hl1 hl2
    (by rw [(dvd_iff_phaseSum h3 _ _).1 hp1, (dvd_iff_phaseSum h3 _ _).1 hp2])

theorem gap_coprime_two {K m : ℕ} (hK : 0 < K) (hlt : 3 ^ m < 2 ^ K) : Nat.Coprime 2 (2 ^ K - 3 ^ m) := by
  refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h => ?_
  have h3 : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : 2 ^ K % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    rw [pow_succ]; simp
  omega

theorem gap_coprime_three {K m : ℕ} (hm : 0 < m) (hlt : 3 ^ m < 2 ^ K) : Nat.Coprime 3 (2 ^ K - 3 ^ m) := by
  refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h => gap_not_three K hm ?_
  have hc : ((2 ^ K - 3 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ K - 3 ^ m := by push_cast [Nat.cast_sub hlt.le]; ring
  rw [← hc]; exact_mod_cast h

/-- **The window law at the gap**: for each prefix with `m − 1` odd steps, at most one completion of type `(K, m)` closes in every
window of `orderOf 2` places mod `2^K − 3^m`. -/
theorem closing_window (ε : ℕ → Bool) (L K : ℕ) (hK : 0 < K) (hlt : 3 ^ (patOdd ε L + 1) < 2 ^ K) {k₁ k₂ : ℕ}
    (h1 : L ≤ k₁) (h1' : L ≤ k₂)
    (hl1 : k₁ < L + orderOf (2 : ZMod (2 ^ K - 3 ^ (patOdd ε L + 1))))
    (hl2 : k₂ < L + orderOf (2 : ZMod (2 ^ K - 3 ^ (patOdd ε L + 1)))) (hK1 : k₁ < K) (hK2 : k₂ < K)
    (hp1 : (2 ^ K - 3 ^ (patOdd ε L + 1)) ∣ patGap (lastAt ε L k₁) K)
    (hp2 : (2 ^ K - 3 ^ (patOdd ε L + 1)) ∣ patGap (lastAt ε L k₂) K) : k₁ = k₂ :=
  window_at_most_one_mod (gap_coprime_two hK hlt) (gap_coprime_three (Nat.succ_pos _) hlt) ε L K h1 h1' hl1 hl2 hK1 hK2
    hp1 hp2

/-! ## 3. Where the guess sits -/

/-- **At a type with `K · C(K, m) < 2^K − 3^m`, the guess holds exactly when no word of that type closes.** -/
theorem filters_at_iff {K m : ℕ} (hbig : K * K.choose m < 2 ^ K - 3 ^ m) :
    closingCount K m * (2 ^ K - 3 ^ m) ≤ K * K.choose m ↔ closingCount K m = 0 := by
  constructor
  · intro h
    by_contra hc
    have : 2 ^ K - 3 ^ m ≤ closingCount K m * (2 ^ K - 3 ^ m) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
    omega
  · intro h
    rw [h, zero_mul]
    exact Nat.zero_le _

end RH.CollatzWindow
