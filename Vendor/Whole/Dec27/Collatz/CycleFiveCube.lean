import Vendor.Whole.Dec27.Collatz.CycleFiveTower

/-!
# `5³ ∣ S`: the test at 125

Tom, 2026-12-27: "Do 5³ ∣ S", "Alternating-sum test at 125, using 3⁻¹ mod 125; no other primes".

**The test** (§1). Mod 125, `3⁻¹ = 42` (`3 · 42 = 126`) and `2 · 42 = 84`. By `RH.Collatz.patGap_heights_inv`, with
`d(j) = j − c(j)` the halvings before the odd step `j`:

  `125 ∣ S ⟺ Σ_{odd j} 84^{c(j)} 2^{d(j)} ≡ 0 mod 125` (**`onetwentyfive_dvd_patGap_iff`**).

The weight `84` is the `−1` of 5 and the `9` of 25 lifted: `84 ≡ −1 mod 5`, `84 ≡ 9 mod 25` (`eightyfour_lifts`), so the test at 125
refines `RH.Collatz.five_dvd_patGap_iff` and `twentyfive_dvd_patGap_iff`.

**In powers of 2** (§2). From the tower, `3 ≡ 2⁷ mod 125`, so `84 = 2 · 3⁻¹ ≡ 2^{−6} ≡ 2^{94}` (`eightyfour_eq_two_pow`), and each
term is a power of 2: `125 ∣ S ⟺ Σ_{odd j} 2^{(j + 93 c(j)) mod 100} ≡ 0 mod 125` (**`onetwentyfive_dvd_patGap_iff_two_pow`**),
the exponent read mod 100, the order of 2 mod 125.

**On a cycle** (§3). If `K ≡ 7m mod 100` (`RH.Collatz.onetwentyfive_dvd_gap_iff`), the sum vanishes mod 125
(**`cycle_onetwentyfive`**). The pattern of the stall itself, `K = 7`, `m = 1`, gap `125`, fails: one odd step (`stall_pattern_fails`).

**Triviality check.** §1 reduces `patGap_heights_inv` mod 125; §2 rewrites the weight with the tower. What is added is the form:
at 125 the test is a sum of powers of 2 over the odd steps, the exponent `j + 93 c(j)` advancing by one at a halving and by
94 at an odd step. **Not here:** other primes; `5⁴` and higher.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-! ## 1. The test -/

/-- **At 125**: `125 ∣ S ⟺ Σ_{odd j} 84^{c(j)} 2^{j − c(j)} ≡ 0 mod 125`. -/
theorem onetwentyfive_dvd_patGap_iff (ε : ℕ → Bool) (K : ℕ) :
    125 ∣ patGap ε K ↔
      ∑ j ∈ (range K).filter (fun j => ε j = true), (84 : ZMod 125) ^ patOdd ε j * 2 ^ (j - patOdd ε j) = 0 := by
  have hh := patGap_heights_inv (R := ZMod 125) (u := 42) rfl ε K
  have hterm : ∀ j ∈ (range K).filter (fun j => ε j = true),
      (2 : ZMod 125) ^ j * 42 ^ patOdd ε j = 84 ^ patOdd ε j * 2 ^ (j - patOdd ε j) := by
    intro j _
    rw [two_pow_mul_pow (42 : ZMod 125) (patOdd_le ε j), show (2 : ZMod 125) * 42 = 84 from rfl]
  rw [sum_congr rfl hterm] at hh
  rw [← ZMod.natCast_eq_zero_iff]
  set T := ∑ j ∈ (range K).filter (fun j => ε j = true), (84 : ZMod 125) ^ patOdd ε j * 2 ^ (j - patOdd ε j)
  have hinv : (42 : ZMod 125) * 3 = 1 := rfl
  constructor
  · intro hS
    rw [hS, mul_zero] at hh
    have : (42 : ZMod 125) ^ patOdd ε K * (3 ^ patOdd ε K * T) = 0 := by rw [← hh, mul_zero]
    rwa [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul] at this
  · intro hT
    rw [hT, mul_zero] at hh
    have : (42 : ZMod 125) * (3 * (patGap ε K : ZMod 125)) = 0 := by rw [hh, mul_zero]
    rwa [← mul_assoc, hinv, one_mul] at this

/-- **The weight lifts the lower ones**: `84 ≡ −1 mod 5` and `84 ≡ 9 mod 25`, with `3 · 42 ≡ 1`. -/
theorem eightyfour_lifts : (84 : ℤ) % 5 = (-1 : ℤ) % 5 ∧ (84 : ℤ) % 25 = 9 ∧ (3 * 42 : ℤ) % 125 = 1 ∧ (2 * 42 : ℤ) = 84 := by
  norm_num

/-! ## 2. In powers of 2 -/

theorem zmod125_eq_of_mod {a b : ℕ} (h : a % 125 = b % 125) : ((a : ℕ) : ZMod 125) = (b : ZMod 125) :=
  (ZMod.natCast_eq_natCast_iff' a b 125).2 h

theorem two_pow_hundred_onetwentyfive : (2 : ZMod 125) ^ 100 = 1 := by
  have h := zmod125_eq_of_mod (a := 2 ^ 100) (b := 1) (by norm_num)
  rw [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
  exact h

theorem two_pow_mod_onetwentyfive (K : ℕ) : (2 : ZMod 125) ^ K = 2 ^ (K % 100) := by
  conv_lhs => rw [← Nat.mod_add_div K 100, pow_add, pow_mul]
  rw [two_pow_hundred_onetwentyfive, one_pow, mul_one]

/-- **`84 ≡ 2^{94} mod 125`**: `2 · 3⁻¹ = 2 · 2^{−7} = 2^{−6}`, with `3 ≡ 2⁷` from the tower. -/
theorem eightyfour_eq_two_pow : (84 : ZMod 125) = 2 ^ 94 ∧ (3 : ZMod 125) = 2 ^ 7 := by
  constructor
  · have h := zmod125_eq_of_mod (a := 84) (b := 2 ^ 94) (by norm_num)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  · have h := zmod125_eq_of_mod (a := 3) (b := 2 ^ 7) (by norm_num)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h

/-- **At 125 in powers of 2**: `125 ∣ S ⟺ Σ_{odd j} 2^{(j + 93 c(j)) mod 100} ≡ 0 mod 125`. -/
theorem onetwentyfive_dvd_patGap_iff_two_pow (ε : ℕ → Bool) (K : ℕ) :
    125 ∣ patGap ε K ↔
      ∑ j ∈ (range K).filter (fun j => ε j = true), (2 : ZMod 125) ^ ((j + 93 * patOdd ε j) % 100) = 0 := by
  rw [onetwentyfive_dvd_patGap_iff]
  have hterm : ∀ j ∈ (range K).filter (fun j => ε j = true),
      (84 : ZMod 125) ^ patOdd ε j * 2 ^ (j - patOdd ε j) = 2 ^ ((j + 93 * patOdd ε j) % 100) := by
    intro j _
    have hc := patOdd_le ε j
    rw [eightyfour_eq_two_pow.1, ← pow_mul, ← pow_add, ← two_pow_mod_onetwentyfive]
    congr 1
    omega
  rw [sum_congr rfl hterm]

/-! ## 3. On a cycle -/

/-- **At 125, on a cycle**: if `K ≡ 7m mod 100`, then `Σ_{odd j} 84^{c(j)} 2^{j − c(j)} ≡ 0 mod 125`. -/
theorem cycle_onetwentyfive {n K : ℕ} (hK : orbit n K = n) (h125 : (100 : ℤ) ∣ (K : ℤ) - 7 * (oddSteps n K).card) :
    ∑ j ∈ (range K).filter (fun j => natPat n j = true),
      (84 : ZMod 125) ^ patOdd (natPat n) j * 2 ^ (j - patOdd (natPat n) j) = 0 := by
  have hD := (onetwentyfive_dvd_gap_iff K _).2 h125
  have hS : (5 : ℤ) ^ 3 ∣ gapSum n K := dvd_trans hD (cycle_dvd hK)
  have hS' : 125 ∣ patGap (natPat n) K := by
    rw [patGap_natPat]
    have : ((125 : ℕ) : ℤ) ∣ ((gapSum n K : ℕ) : ℤ) := by norm_num at hS ⊢; exact hS
    exact_mod_cast this
  exact (onetwentyfive_dvd_patGap_iff _ _).1 hS'

/-- **The stall's own pattern fails at 125**: `K = 7`, `m = 1` has gap `125`, but one odd step leaves `S` a power of 2. -/
theorem stall_pattern_fails (ε : ℕ → Bool) (h1 : patOdd ε 7 = 1) :
    (2 : ℤ) ^ 7 - 3 ^ patOdd ε 7 = 125 ∧ ¬125 ∣ patGap ε 7 := by
  refine ⟨by rw [h1]; norm_num, fun h => five_one_odd ε 7 h1 (dvd_trans (by norm_num) h)⟩

end RH.Collatz
