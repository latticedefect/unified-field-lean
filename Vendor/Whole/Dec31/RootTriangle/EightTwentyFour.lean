import Vendor.Nov01.E8Arithmetic
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder

/-!
# What `2, 3, 5` set at 8 and at 24

Tom, 2026-12-31: "this 2,3,5 builds all other primes by powers and summation and sets at least the ones in pnysics at 8, 24".

An even unimodular lattice of rank `2k` has a theta series of weight `k`, and the primes of the Eisenstein series of weight `k` are those with
`p − 1 ∣ k` (von Staudt–Clausen). Rank 8 is `k = 4` and rank 24 is `k = 12`.

* **`eight`**: the primes with `p − 1 ∣ 4` are exactly `2, 3, 5`; `p⁴ = 1` mod `240 = 2⁴ · 3 · 5` for every other prime, and `240`, the number of roots of
  E₈, is the largest number with that property.
* **`eight_sets_primes`**: the eight exponents of E₈ are `1` and the seven primes `7, 11, 13, 17, 19, 23, 29`: all that `2, 3, 5` leave below `30`.
* **`twentyfour`**: the primes with `p − 1 ∣ 12` are exactly `2, 3, 5, 7, 13`; `p¹² = 1` mod `65520 = 2⁴ · 3² · 5 · 7 · 13` for every other prime, and
  `65520`, a third of Leech's `196560` shortest vectors, is the largest with that property.

**What it teaches.** At 8 the primes are `2, 3, 5` and no others; at 24 exactly two join, `7` and `13`.

**Not here.** That the theta series is the Eisenstein series at rank 8 and what Leech adds at rank 24 are in the tree (`RH.PlaneJoins.leech_65520`). No
physical constant. `137` and `107` are not among these primes.
-/

set_option autoImplicit false

namespace RH.RootTriangle

open RH.Connect.E8Arithmetic

/-- **At 8 the primes are `2, 3, 5`.** -/
theorem eight :
    (∀ p : ℕ, p.Prime → (p - 1 ∣ 4 ↔ p ∈ ({2, 3, 5} : Finset ℕ))) ∧
      (∀ p : ℕ, p.Prime → p ∉ ({2, 3, 5} : Finset ℕ) → 240 ∣ p ^ 4 - 1) ∧
      (∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∉ ({2, 3, 5} : Finset ℕ) → n ∣ p ^ 4 - 1) → n ∣ 240) := by
  refine ⟨fun p hp => ⟨fun h => ?_, fun h => ?_⟩, fun p hp hn => ?_, fun n h => ?_⟩
  · have hle := Nat.le_of_dvd (by norm_num) h
    have h5 : p ≤ 5 := by omega
    interval_cases p <;> revert hp h <;> decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h2 : p % 2 ≠ 0 := fun h => hn.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have h3 : p % 3 ≠ 0 := fun h => hn.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have h5 : p % 5 ≠ 0 := fun h => hn.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have key : ∀ r < 240, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ^ 4 % 240 = 1 := by decide +kernel
    have := key (p % 240) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega) (by omega)
    rw [← Nat.pow_mod] at this
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 (show 1 ≡ p ^ 4 [MOD 240] from this.symm)
  · have := Nat.dvd_gcd (h 7 (by norm_num) (by decide)) (h 11 (by norm_num) (by decide))
    norm_num at this
    exact this

/-- **The eight exponents of E₈ are `1` and seven primes**: all that `2, 3, 5` leave below `30`. -/
theorem eight_sets_primes :
    e8Exponents = {1, 7, 11, 13, 17, 19, 23, 29} ∧ e8Exponents.card = 8 ∧ ∀ m ∈ e8Exponents, m = 1 ∨ m.Prime := by
  have h : e8Exponents = {1, 7, 11, 13, 17, 19, 23, 29} := by decide +kernel
  refine ⟨h, by rw [h]; rfl, fun m hm => ?_⟩
  rw [h] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **At 24 the primes are `2, 3, 5, 7, 13`.** -/
theorem twentyfour :
    (∀ p : ℕ, p.Prime → (p - 1 ∣ 12 ↔ p ∈ ({2, 3, 5, 7, 13} : Finset ℕ))) ∧
      (∀ p : ℕ, p.Prime → p ∉ ({2, 3, 5, 7, 13} : Finset ℕ) → 65520 ∣ p ^ 12 - 1) ∧
      (∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∉ ({2, 3, 5, 7, 13} : Finset ℕ) → n ∣ p ^ 12 - 1) → n ∣ 65520) := by
  refine ⟨RH.ZetaLadder.vonStaudt_twelve.2.2.2.1, fun p hp hn => ?_, fun n h => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨n2, n3, n5, n7, n13⟩ := hn
    have nd : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := fun q hq hne h =>
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have h2 := nd 2 (by norm_num) n2
    have h3 := nd 3 (by norm_num) n3
    have h5 := nd 5 (by norm_num) n5
    have h7 := nd 7 (by norm_num) n7
    have h13 := nd 13 (by norm_num) n13
    have k16 : ∀ r < 16, r % 2 ≠ 0 → r ^ 12 % 16 = 1 := by decide +kernel
    have k9 : ∀ r < 9, r % 3 ≠ 0 → r ^ 12 % 9 = 1 := by decide +kernel
    have k5 : ∀ r < 5, r ≠ 0 → r ^ 12 % 5 = 1 := by decide +kernel
    have k7 : ∀ r < 7, r ≠ 0 → r ^ 12 % 7 = 1 := by decide +kernel
    have k13 : ∀ r < 13, r ≠ 0 → r ^ 12 % 13 = 1 := by decide +kernel
    have e16 := k16 (p % 16) (Nat.mod_lt _ (by norm_num)) (by omega)
    have e9 := k9 (p % 9) (Nat.mod_lt _ (by norm_num)) (by omega)
    have e5 := k5 (p % 5) (Nat.mod_lt _ (by norm_num)) h5
    have e7 := k7 (p % 7) (Nat.mod_lt _ (by norm_num)) h7
    have e13 := k13 (p % 13) (Nat.mod_lt _ (by norm_num)) h13
    rw [← Nat.pow_mod] at e16 e9 e5 e7 e13
    have h1 : 1 ≤ p ^ 12 := Nat.one_le_pow _ _ hp.pos
    have dv : ∀ q : ℕ, 1 % q = 1 → p ^ 12 % q = 1 → q ∣ p ^ 12 - 1 := fun q hq hp1 =>
      (Nat.modEq_iff_dvd' h1).1 (show 1 % q = p ^ 12 % q by rw [hq, hp1])
    have d1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (dv 16 (by norm_num) e16) (dv 9 (by norm_num) e9)
    have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (dv 5 (by norm_num) e5)
    have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (dv 7 (by norm_num) e7)
    have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (dv 13 (by norm_num) e13)
    rwa [show 16 * 9 * 5 * 7 * 13 = 65520 by norm_num] at d4
  · have h11 := h 11 (by norm_num) (by decide)
    have h17 := h 17 (by norm_num) (by decide)
    have h19 := h 19 (by norm_num) (by decide)
    have h23 := h 23 (by norm_num) (by decide)
    have e : Nat.gcd (Nat.gcd (11 ^ 12 - 1) (17 ^ 12 - 1)) (Nat.gcd (19 ^ 12 - 1) (23 ^ 12 - 1)) = 65520 := by norm_num
    exact e ▸ Nat.dvd_gcd (Nat.dvd_gcd h11 h17) (Nat.dvd_gcd h19 h23)

end RH.RootTriangle
