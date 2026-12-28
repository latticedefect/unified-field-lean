import Vendor.Whole.Dec27.Collatz.Words
import Vendor.Whole.Dec27.Collatz.CycleAbc

/-!
# The Frobenius word and the Frey curve of a word are one object; abc counts its legs

Tom, 2026-12-27: "frey curve and abc?".

**What was there.** The Frey modification of `A + B = C` (`RH.AbsoluteShtuka.freyMod`, `Vendor/Whole/Dec14/AbsoluteShtuka`):
the rank-one lattice `Δℤ ⊆ ℤ` with `Δ = 16 (ABC)²` (`freyMod_up`), its legs the primes of `ABC`; OpenAI's effective abc
`C ≤ cutoff δ · rad(ABC)^{1+δ}` (`RH.AbcEffective.explicit_abc`), with `rad n = ∏_{p ∣ n} p`; Szpiro in leg form
(`frey_szpiro_legs_explicit`); on a cycle, `CycleAbc` (`two_pow_le_cutoff_gap`, `cycle_least_le_abc`). From `Words`: the
Frobenius word of the first `k` steps, `σ₃^m σ₂^{−k}` on `ℚ(ζ_N)` (`frobWord`), trivial exactly when `N ∣ 2^k − 3^m`
(`frobWord_eq_one_iff`).

The word of `k` steps with `m` odd ones carries the triple `3^m + (2^k − 3^m) = 2^k` whenever `3^m < 2^k` (a contracting
word; every cycle's word is one, `three_pow_lt_two_pow`). Its Frey modification is `freyWord k m`.

* **`frobWord_eq_one_iff_disc`**: for every `N` prime to 6, the Frobenius word fixes `ℚ(ζ_N)` exactly when `N²` divides the
  discriminant `16 (3^m (2^k − 3^m) 2^k)²` of the Frey curve. At `N = p^e` the height of the cyclotomic `p`-tower up to which
  the word is trivial is half the valuation of the discriminant at `p`; at `p = 5` this is `gap_depth` of `CycleIcosian`.
* **`mem_legs_iff_frobWord`**: a prime `p ≥ 5` is a leg of the Frey curve exactly when the Frobenius word is trivial on
  `ℚ(ζ_p)`. The legs are 2, 3 and these.
* **`abc_frey_legs`**: abc on the triple: `2^k ≤ cutoff δ · (∏_{legs} p)^{1+δ}`. The product of 6 and the primes where the
  Frobenius word of a contracting word is trivial is at least `(2^k / cutoff δ)^{1/(1+δ)}`.
* `cycle_frey`: on a cycle, the same, and every such prime divides the cycle's `S` (`cycle_frobWord`).

**Triviality check.** `frobWord_eq_one_iff_disc` is `N ∣ G ⟺ N² ∣ 16 (3^m G 2^k)²` for `N` prime to 6 on top of
`frobWord_eq_one_iff`; `abc_frey_legs` is OpenAI's effective abc, the radical being the product of the legs by definition.
What is joined: three of the tree's objects attached to one word — its Frobenius element in every cyclotomic field, its Frey
curve's discriminant, and the abc radical — see the same primes. **Not here:** a lower bound for `2^k − 3^m` beyond abc's,
and anything excluding a cycle: abc makes the gap's primes many, and each must divide `S`, but no bound on `S` from the word
is proved that contradicts it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset OAI.NumberTheory.ABC

theorem gap_coprime {k m : ℕ} (h : 3 ^ m < 2 ^ k) : Nat.Coprime (3 ^ m) (2 ^ k - 3 ^ m) :=
  (Nat.coprime_sub_self_right h.le).2 (Nat.Coprime.pow m k (by norm_num))

/-- **The Frey modification of a contracting word**: the triple `3^m + (2^k − 3^m) = 2^k`. -/
def freyWord (k m : ℕ) (h : 3 ^ m < 2 ^ k) : RH.AbsoluteShtuka.LegModification ℤ :=
  RH.AbsoluteShtuka.freyMod (3 ^ m) (2 ^ k - 3 ^ m) (2 ^ k) (pow_pos (by norm_num) m) (Nat.sub_pos_of_lt h)
    (Nat.add_sub_cancel' h.le)

theorem freyWord_legs (k m : ℕ) (h : 3 ^ m < 2 ^ k) :
    (freyWord k m h).legs = (3 ^ m * (2 ^ k - 3 ^ m) * 2 ^ k).primeFactors := rfl

theorem freyWord_up (k m : ℕ) (h : 3 ^ m < 2 ^ k) :
    (freyWord k m h).up = 16 * (3 ^ m * (2 ^ k - 3 ^ m) * 2 ^ k) ^ 2 :=
  RH.AbsoluteShtuka.freyMod_up _ _ _

/-- A number prime to 6 divides the Frey product exactly when it divides the gap. -/
theorem dvd_frey_iff {k m d : ℕ} (h2 : Nat.Coprime 2 d) (h3 : Nat.Coprime 3 d) :
    d ∣ 3 ^ m * (2 ^ k - 3 ^ m) * 2 ^ k ↔ d ∣ 2 ^ k - 3 ^ m := by
  have c3 : Nat.Coprime d (3 ^ m) := Nat.Coprime.pow_right m h3.symm
  have c2 : Nat.Coprime d (2 ^ k) := Nat.Coprime.pow_right k h2.symm
  constructor
  · intro hd
    exact c3.dvd_of_dvd_mul_left (c2.dvd_of_dvd_mul_right hd)
  · intro hd
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd _) _

/-- For `d` odd: `d² ∣ 16 X²` exactly when `d ∣ X`. -/
theorem sq_dvd_disc_iff {d X : ℕ} (h2 : Nat.Coprime 2 d) : d ^ 2 ∣ 16 * X ^ 2 ↔ d ∣ X := by
  have c : Nat.Coprime (d ^ 2) 16 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
    exact Nat.Coprime.pow 2 4 h2.symm
  rw [c.dvd_mul_left, Nat.pow_dvd_pow_iff two_ne_zero]

/-- The integer gap and the natural one. -/
theorem int_gap_dvd_iff {k m N : ℕ} (h : 3 ^ m < 2 ^ k) : (N : ℤ) ∣ 2 ^ k - 3 ^ m ↔ N ∣ 2 ^ k - 3 ^ m := by
  have e : ((2 ^ k - 3 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ k - 3 ^ m := by rw [Nat.cast_sub h.le]; push_cast; ring
  rw [← e, Int.natCast_dvd_natCast]

/-- **The Frobenius word fixes `ℚ(ζ_N)` exactly when `N²` divides the Frey curve's discriminant.** -/
theorem frobWord_eq_one_iff_disc (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) {k n : ℕ}
    (h : 3 ^ (oddSteps n k).card < 2 ^ k) :
    frobWord N h2 h3 k n = 1 ↔ N ^ 2 ∣ (freyWord k _ h).up := by
  rw [frobWord_eq_one_iff, int_gap_dvd_iff h, freyWord_up, sq_dvd_disc_iff h2, dvd_frey_iff h2 h3]

/-- **The legs of the Frey curve beyond 2 and 3 are the primes at which the Frobenius word is trivial.** -/
theorem mem_legs_iff_frobWord (p : ℕ) [NeZero p] (hp : p.Prime) (h2 : Nat.Coprime 2 p) (h3 : Nat.Coprime 3 p) {k n : ℕ}
    (h : 3 ^ (oddSteps n k).card < 2 ^ k) :
    p ∈ (freyWord k _ h).legs ↔ frobWord p h2 h3 k n = 1 := by
  rw [frobWord_eq_one_iff, int_gap_dvd_iff h, freyWord_legs, Nat.mem_primeFactors, dvd_frey_iff h2 h3]
  constructor
  · exact fun hh => hh.2.1
  · intro hd
    refine ⟨hp, hd, ?_⟩
    have := Nat.sub_pos_of_lt h
    positivity

/-- **abc on the legs**: `2^k ≤ cutoff δ · (∏_{legs} p)^{1+δ}`, the legs being 2, 3 and the primes where the Frobenius
word is trivial. -/
theorem abc_frey_legs (δ : ℝ) (hδ : 0 < δ) {k m : ℕ} (h : 3 ^ m < 2 ^ k) :
    ((2 ^ k : ℕ) : ℝ) ≤ (Effective.cutoff δ : ℝ) * (((freyWord k m h).legs.prod id : ℕ) : ℝ) ^ (1 + δ) :=
  RH.AbcEffective.explicit_abc δ hδ (pow_pos (by norm_num) m) (Nat.sub_pos_of_lt h) (gap_coprime h)
    (Nat.add_sub_cancel' h.le)

/-- **On a cycle**: its word contracts, abc bounds the product of its legs from below, and at every leg `p ≥ 5`, where the
Frobenius word is trivial, `p` divides the cycle's `S`. -/
theorem cycle_frey (δ : ℝ) (hδ : 0 < δ) {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ h : 3 ^ (oddSteps n K).card < 2 ^ K,
      ((2 ^ K : ℕ) : ℝ) ≤ (Effective.cutoff δ : ℝ) * (((freyWord K _ h).legs.prod id : ℕ) : ℝ) ^ (1 + δ) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∈ (freyWord K _ h).legs → (p : ℤ) ∣ gapSum n K := by
  obtain ⟨-, h⟩ := three_pow_lt_two_pow hn hK0 hK
  refine ⟨h, abc_frey_legs δ hδ h, fun p hp hp2 hp3 hleg => ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  exact cycle_frobWord p h2 h3 hK ((mem_legs_iff_frobWord p hp h2 h3 h).1 hleg)

end RH.Collatz
