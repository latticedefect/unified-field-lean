import Vendor.Whole.Dec27.Collatz.CycleFiveCube

/-!
# The test at every power of 5: one power of 2 per odd step

Tom, 2026-12-27: "okay so prove it". The claim of §121: at every power of 5 the cycle condition `5^e ∣ S` is a sum of powers of 2,
one per odd step.

**The test** (§1). Let `φ = 4 · 5^{e−1}` and `3 ≡ 2^a mod 5^e` (`RH.Collatz.three_is_two_pow`). Then `2^φ ≡ 1 mod 5^e`
(`two_pow_phi_zmod`, from `five_pow_dvd_two_pow_sub_one_iff`), so `3⁻¹ ≡ 2^{a(φ − 1)}` (`three_mul_inv_zmod`), and by
`patGap_heights_inv`, with `c(j)` the odd steps before `j`:

  `5^e ∣ S ⟺ Σ_{odd j} 2^{(j + a(φ − 1) c(j)) mod φ} ≡ 0 mod 5^e` (**`five_pow_dvd_patGap_iff`**).

At `e = 1`, `a = 3`: the exponent is `j + c(j) mod 4`, the classes of `five_count`; at `e = 3`, `a = 7`: `j + 93 c(j) mod 100`, the
form of `onetwentyfive_dvd_patGap_iff_two_pow`.

**Every cycle, every power of 5** (§2). For every `e ≥ 1` there is an `a` such that every cycle whose gap `5^e` divides has
`K ≡ am mod φ` and `Σ_{odd j} 2^{(j + a(φ − 1) c(j)) mod φ} ≡ 0 mod 5^e` (**`cycle_every_five_power`**).

**Triviality check.** `patGap_heights_inv` at `u = 2^{a(φ−1)}` and the order of 2 mod `5^e`. What is added is that one statement
covers every power of 5: the 5-part of every cycle condition is a vanishing sum of powers of 2.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-- `2^φ = 1` in `ZMod (5^e)`, `φ = 4 · 5^{e−1}`. -/
theorem two_pow_phi_zmod {e : ℕ} (he : 1 ≤ e) : (2 : ZMod (5 ^ e)) ^ (4 * 5 ^ (e - 1)) = 1 := by
  have h := (five_pow_dvd_two_pow_sub_one_iff (K := 4 * 5 ^ (e - 1)) he).2 (dvd_refl _)
  have h1 : 1 ≤ 2 ^ (4 * 5 ^ (e - 1)) := Nat.one_le_two_pow
  have hc : ((2 ^ (4 * 5 ^ (e - 1)) : ℕ) : ZMod (5 ^ e)) = ((1 : ℕ) : ZMod (5 ^ e)) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact ((Nat.modEq_iff_dvd' h1).2 h).symm
  rw [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hc
  exact hc

/-- `2^x = 2^{x mod φ}` in `ZMod (5^e)`. -/
theorem two_pow_mod_phi {e : ℕ} (he : 1 ≤ e) (x : ℕ) :
    (2 : ZMod (5 ^ e)) ^ x = 2 ^ (x % (4 * 5 ^ (e - 1))) := by
  conv_lhs => rw [← Nat.mod_add_div x (4 * 5 ^ (e - 1)), pow_add, pow_mul]
  rw [two_pow_phi_zmod he, one_pow, mul_one]

/-- From `5^e ∣ 2^a − 3`: `3 = 2^a` in `ZMod (5^e)`. -/
theorem three_eq_two_pow_zmod {e a : ℕ} (ha : (5 : ℤ) ^ e ∣ 2 ^ a - 3) : (3 : ZMod (5 ^ e)) = 2 ^ a := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ a - 3) (5 ^ e)).2 (by push_cast; exact ha)
  push_cast at h
  exact (sub_eq_zero.1 h).symm

/-- **`3⁻¹ = 2^{a(φ − 1)}`** in `ZMod (5^e)`. -/
theorem three_mul_inv_zmod {e a : ℕ} (he : 1 ≤ e) (ha : (5 : ℤ) ^ e ∣ 2 ^ a - 3) :
    (3 : ZMod (5 ^ e)) * 2 ^ (a * (4 * 5 ^ (e - 1) - 1)) = 1 := by
  have hφ : 1 ≤ 4 * 5 ^ (e - 1) := by have := Nat.one_le_pow (e - 1) 5 (by norm_num); omega
  have hexp : a + a * (4 * 5 ^ (e - 1) - 1) = (4 * 5 ^ (e - 1)) * a := by
    have h1 : 1 + (4 * 5 ^ (e - 1) - 1) = 4 * 5 ^ (e - 1) := by omega
    calc a + a * (4 * 5 ^ (e - 1) - 1) = a * (1 + (4 * 5 ^ (e - 1) - 1)) := by ring
      _ = (4 * 5 ^ (e - 1)) * a := by rw [h1, mul_comm]
  rw [three_eq_two_pow_zmod ha, ← pow_add, hexp, pow_mul, two_pow_phi_zmod he, one_pow]

/-! ## 1. The test -/

/-- **The test at `5^e`**: `5^e ∣ S ⟺ Σ_{odd j} 2^{(j + a(φ − 1) c(j)) mod φ} ≡ 0 mod 5^e`, `φ = 4 · 5^{e−1}`, `3 ≡ 2^a`. -/
theorem five_pow_dvd_patGap_iff {e a : ℕ} (he : 1 ≤ e) (ha : (5 : ℤ) ^ e ∣ 2 ^ a - 3) (ε : ℕ → Bool) (K : ℕ) :
    5 ^ e ∣ patGap ε K ↔
      ∑ j ∈ (range K).filter (fun j => ε j = true),
        (2 : ZMod (5 ^ e)) ^ ((j + a * (4 * 5 ^ (e - 1) - 1) * patOdd ε j) % (4 * 5 ^ (e - 1))) = 0 := by
  set u : ZMod (5 ^ e) := 2 ^ (a * (4 * 5 ^ (e - 1) - 1)) with hudef
  have hu : (3 : ZMod (5 ^ e)) * u = 1 := three_mul_inv_zmod he ha
  have hh := patGap_heights_inv hu ε K
  have hterm : ∀ j ∈ (range K).filter (fun j => ε j = true),
      (2 : ZMod (5 ^ e)) ^ j * u ^ patOdd ε j =
        2 ^ ((j + a * (4 * 5 ^ (e - 1) - 1) * patOdd ε j) % (4 * 5 ^ (e - 1))) := by
    intro j _
    rw [hudef, ← pow_mul, ← pow_add, two_pow_mod_phi he]
  rw [sum_congr rfl hterm] at hh
  set T := ∑ j ∈ (range K).filter (fun j => ε j = true),
    (2 : ZMod (5 ^ e)) ^ ((j + a * (4 * 5 ^ (e - 1) - 1) * patOdd ε j) % (4 * 5 ^ (e - 1)))
  rw [← ZMod.natCast_eq_zero_iff]
  have hu' : u * 3 = 1 := by rw [mul_comm]; exact hu
  constructor
  · intro hS
    rw [hS, mul_zero] at hh
    have : u ^ patOdd ε K * (3 ^ patOdd ε K * T) = 0 := by rw [← hh, mul_zero]
    rwa [← mul_assoc, ← mul_pow, hu', one_pow, one_mul] at this
  · intro hT
    rw [hT, mul_zero] at hh
    have : u * (3 * (patGap ε K : ZMod (5 ^ e))) = 0 := by rw [hh, mul_zero]
    rwa [← mul_assoc, hu', one_mul] at this

/-! ## 2. Every cycle, every power of 5 -/

/-- **On a cycle, at a power of 5 of its gap**: if `5^e ∣ 2^K − 3^m` and `3 ≡ 2^a`, then `K ≡ am mod φ` and the sum of powers of 2
vanishes mod `5^e`. -/
theorem cycle_five_pow {n K e a : ℕ} (he : 1 ≤ e) (ha : (5 : ℤ) ^ e ∣ 2 ^ a - 3) (hK : orbit n K = n)
    (hD : (5 : ℤ) ^ e ∣ 2 ^ K - 3 ^ (oddSteps n K).card) :
    (4 * 5 ^ (e - 1) : ℤ) ∣ (K : ℤ) - a * (oddSteps n K).card ∧
      ∑ j ∈ (range K).filter (fun j => natPat n j = true),
        (2 : ZMod (5 ^ e)) ^ ((j + a * (4 * 5 ^ (e - 1) - 1) * patOdd (natPat n) j) % (4 * 5 ^ (e - 1))) = 0 := by
  refine ⟨(five_pow_dvd_gap_iff he ha K _).1 hD, ?_⟩
  have hS : (5 : ℤ) ^ e ∣ gapSum n K := dvd_trans hD (cycle_dvd hK)
  have hS' : 5 ^ e ∣ patGap (natPat n) K := by
    rw [patGap_natPat]
    have : ((5 ^ e : ℕ) : ℤ) ∣ ((gapSum n K : ℕ) : ℤ) := by push_cast; exact hS
    exact_mod_cast this
  exact (five_pow_dvd_patGap_iff he ha _ _).1 hS'

/-- **Every power of 5**: for every `e ≥ 1` there is an exponent `a` with `3 ≡ 2^a mod 5^e` such that every cycle whose gap `5^e`
divides has `K ≡ am mod 4 · 5^{e−1}` and `Σ_{odd j} 2^{(j + a(φ − 1) c(j)) mod φ} ≡ 0 mod 5^e`. -/
theorem cycle_every_five_power (e : ℕ) (he : 1 ≤ e) :
    ∃ a : ℕ, (5 : ℤ) ^ e ∣ 2 ^ a - 3 ∧
      ∀ n K : ℕ, orbit n K = n → (5 : ℤ) ^ e ∣ 2 ^ K - 3 ^ (oddSteps n K).card →
        (4 * 5 ^ (e - 1) : ℤ) ∣ (K : ℤ) - a * (oddSteps n K).card ∧
          ∑ j ∈ (range K).filter (fun j => natPat n j = true),
            (2 : ZMod (5 ^ e)) ^ ((j + a * (4 * 5 ^ (e - 1) - 1) * patOdd (natPat n) j) % (4 * 5 ^ (e - 1))) = 0 := by
  obtain ⟨a, ha⟩ := three_is_two_pow e
  exact ⟨a, ha, fun n K hK hD => cycle_five_pow he ha hK hD⟩

end RH.Collatz
