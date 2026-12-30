import Vendor.Whole.Dec30.GoldenLadder.OddRungs
import Vendor.Whole.Dec30.FibSquares.FibSquares

/-!
# On the golden ladder, 144 is the only closure: rung 5

Tom, 2026-12-30: "Prove the 144 theorem".

**What the tree had**, used here by name: the count on an odd rung `m` of the golden ladder whose Lucas number is `2ᵃ` times a squarefree odd
number, `120 (1 + ⋯ + 4ᵃ) ∏ (p + 1)²` points on the shell `F(2m)` of `E₈` in the golden window (`RH.GoldenLadder.odd_rung`); that its
primes are `±1` modulo 5 (`split_of_dvd_lucas`); `lucas_sq_odd`, `rung_three`. The record of `RH.SeedShell` calls it an accident of size that
the 144 copies of the 600-cell on shell 55 are also `F(12)`.

* **`fib_rung_iff`**: on an odd rung whose Lucas number is odd and squarefree, the number of copies of the 600-cell is a Fibonacci number
  exactly at rung 1 (one copy, the 120 units) and rung 5 (`144 = F(12)` copies, shell 55).
* **`fib_prime_rung_iff`**: on an odd rung whose Lucas number is prime, exactly at rung 5.
* `fib_rung_three`: rung 3, whose Lucas number is 4, has `21 = F(8)` copies. So the hypothesis that the Lucas number is odd is needed.

**What it teaches.** On these rungs the count is a square, one factor `∏ (p + 1)` for each of the two sides of `ℤ[φ]`. A square is Fibonacci only
at 0, 1 and 144 (`RH.FibSquares.fib_isSquare_iff`), and `∏ (p + 1) = 12` leaves the one prime 11, the prime with one step for each
vertex of the icosahedron. So the closure is an accident of size that happens once, and the reason it cannot happen again is that `−1` is not a
square modulo `3, 7, 47, 2207, …`.

**Not covered.** The odd rungs whose Lucas number is divisible by 4 (their counts carry a factor 21; computed to rung 29, only rung 3 is
Fibonacci), those with a repeated split prime (rung 55 is the first), and the even rungs.
-/

set_option autoImplicit false

namespace RH.FibSquares

open RH.GoldenLadder RH.SeedShell

local notation "φ" => Real.goldenRatio

attribute [-instance] Classical.decEq Classical.propDecidable

/-- An odd rung is told by its Lucas number: `L(m) = 1` only at `m = 1`. -/
theorem lucas_eq_one {m : ℕ} (hm : Odd m) (h : lucas m = 1) : m = 1 := by
  have hs := lucas_sq_odd hm
  rw [h] at hs
  have hF : Nat.fib m = 1 := by
    have : (Nat.fib m : ℤ) ^ 2 = 1 := by linarith
    have h2 : Nat.fib m ^ 2 = 1 := by exact_mod_cast this
    exact (pow_eq_one_iff.1 h2).resolve_right (by norm_num)
  by_contra hne
  have h3 : 2 < m := by obtain ⟨k, rfl⟩ := hm; omega
  have := (Nat.fib_lt_fib le_rfl).2 h3
  rw [hF] at this
  exact absurd this (by decide)

/-- `L(m) = 11` only at `m = 5`, among odd `m`. -/
theorem lucas_eq_eleven {m : ℕ} (hm : Odd m) (h : lucas m = 11) : m = 5 := by
  have hs := lucas_sq_odd hm
  rw [h] at hs
  have hF : Nat.fib m = 5 := by
    have : (Nat.fib m : ℤ) ^ 2 = 25 := by linarith
    have h2 : Nat.fib m ^ 2 = 5 ^ 2 := by exact_mod_cast this
    exact Nat.pow_left_injective (n := 2) (by norm_num) h2
  have h5 : m ≤ 5 := by
    by_contra hlt
    have := (Nat.fib_lt_fib (show 2 ≤ 5 by norm_num)).2 (not_le.1 hlt)
    rw [hF] at this
    exact absurd this (by decide)
  interval_cases m <;> first | rfl | (exfalso; revert hF; decide)

/-- **The copies of the 600-cell on an odd rung with `L(m)` odd and squarefree are a Fibonacci number exactly at rungs 1 and 5.** -/
theorem fib_rung_iff {m : ℕ} (hm : Odd m) {n : ℕ} (hn : Squarefree n) (hodd : Odd n) (hL : lucas m = n) :
    (∃ j, {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard = 120 * Nat.fib j) ↔ m = 1 ∨ m = 5 := by
  have hcount := odd_rung hm 0 n (by norm_num) hn hodd (by rw [hL]; simp)
  rw [hcount, Finset.prod_pow]
  have h20 : twoFac 0 = 1 := by decide
  rw [h20, mul_one]
  constructor
  · rintro ⟨j, hj⟩
    have hj' : (∏ p ∈ n.primeFactors, (p + 1)) ^ 2 = Nat.fib j := Nat.eq_of_mul_eq_mul_left (by norm_num) hj
    have hmem : (∏ p ∈ n.primeFactors, (p + 1)) ^ 2 ∈ ({0, 1, 144} : Set ℕ) := by
      rw [← square_fib_values]; exact ⟨⟨_, pow_two _⟩, j, hj'.symm⟩
    have hprod := Nat.prod_primeFactors_of_squarefree hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    -- every prime of `n` is 11 as soon as `p + 1` divides 12
    rcases hmem with h | h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) (Finset.prod_ne_zero_iff.2 fun p _ => Nat.succ_ne_zero p)
    · left
      have h1 : ∏ p ∈ n.primeFactors, (p + 1) = 1 := (pow_eq_one_iff.1 h).resolve_right (by norm_num)
      have he : n.primeFactors = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have h2 := (Finset.prod_eq_one_iff.1 h1) p hp
        have := (Nat.prime_of_mem_primeFactors hp).pos
        omega
      rw [he, Finset.prod_empty] at hprod
      exact lucas_eq_one hm (by rw [hL, ← hprod]; rfl)
    · right
      have h12 : ∏ p ∈ n.primeFactors, (p + 1) = 12 :=
        Nat.pow_left_injective (n := 2) (by norm_num) (h.trans (by norm_num))
      have hall : ∀ p ∈ n.primeFactors, p = 11 := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpn := Nat.dvd_of_mem_primeFactors hp
        have : Fact p.Prime := ⟨hpp⟩
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpn)
        have h5 := split_of_dvd_lucas hm p hp2 (by rw [hL]; exact Int.natCast_dvd_natCast.2 hpn)
        have hd : p + 1 ∣ 12 := by rw [← h12]; exact Finset.dvd_prod_of_mem (fun p => p + 1) hp
        have hle : p ≤ 11 := by have := Nat.le_of_dvd (by norm_num) hd; omega
        have h1 := hpp.one_lt
        interval_cases p <;> omega
      have hs : n.primeFactors = {11} := by
        apply Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨?_, hall⟩
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he, Finset.prod_empty] at h12
        exact absurd h12 (by norm_num)
      rw [hs, Finset.prod_singleton] at hprod
      exact lucas_eq_eleven hm (by rw [hL, ← hprod]; rfl)
  · rintro (rfl | rfl)
    · have h1 : n = 1 := by have : (n : ℤ) = 1 := by rw [← hL]; rfl
                            exact_mod_cast this
      subst h1
      exact ⟨1, by rw [Nat.primeFactors_one, Finset.prod_empty]; decide⟩
    · have h1 : n = 11 := by have : (n : ℤ) = 11 := by rw [← hL]; rfl
                             exact_mod_cast this
      subst h1
      refine ⟨12, ?_⟩
      rw [Nat.Prime.primeFactors (by norm_num), Finset.prod_singleton]
      decide

/-- **On the odd rungs whose Lucas number is prime, the count closes on a Fibonacci number only at rung 5**: shell 55, `120 · 144` points,
`144 = F(12)`. -/
theorem fib_prime_rung_iff {m : ℕ} (hm : Odd m) {p : ℕ} (hp : p.Prime) (hL : lucas m = p) :
    (∃ j, {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard = 120 * Nat.fib j) ↔ m = 5 := by
  have hodd : Odd p := by
    refine hp.odd_of_ne_two ?_
    rintro rfl
    have hs := lucas_sq_odd hm
    rw [hL] at hs
    push_cast at hs
    omega
  rw [fib_rung_iff hm hp.squarefree hodd hL]
  refine or_iff_right ?_
  rintro rfl
  have : (p : ℤ) = 1 := by rw [← hL]; rfl
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- Rung 3, whose Lucas number is 4: `21 = F(8)` copies. -/
theorem fib_rung_three : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 3) ∧ across v < φ⁻¹}.ncard = 120 * Nat.fib 8 := by
  rw [rung_three]; decide

end RH.FibSquares
