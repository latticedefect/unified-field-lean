import Vendor.Whole.Dec27.Collatz.CycleFive

/-!
# The tower of 5: 3 as a power of 2 mod every power of 5, and the stall at 125

Tom, 2026-12-27: "Pretty sure somthing was not working every power of degress 25", "maybe that is the reset", "put in lean".

**Every power of 5** (§1). By lifting the exponent (`padicValNat.pow_sub_pow` at `p = 5`, `16 − 1 = 15`), `5^e ∣ 16^n − 1` exactly
when `5^{e−1} ∣ n` (`five_pow_dvd_sixteen_pow_sub_one`), and `5^e ∣ 2^K − 1` exactly when `4 · 5^{e−1} ∣ K`
(**`five_pow_dvd_two_pow_sub_one_iff`**): 2 has order `4 · 5^{e−1}` mod `5^e`, a primitive root at every level. So
`5^e ∣ 2^x − 2^y` exactly when `4 · 5^{e−1} ∣ x − y` (**`five_pow_dvd_two_pow_sub_two_pow`**), and 3 is a power of 2 mod every
`5^e` (**`three_is_two_pow`**).

**The gap** (§2). If `3 ≡ 2^a mod 5^e`, then `5^e ∣ 2^K − 3^m` exactly when `K ≡ a m mod 4 · 5^{e−1}` (**`five_pow_dvd_gap_iff`**),
and the exponents lift: one that works mod `5^{e+1}` is congruent mod `4 · 5^{e−1}` to one that works mod `5^e` (`tower_lift`).

**The tower and its stall** (§3). `a = 3, 7, 7, 107, 607` mod `5, 25, 125, 625, 3125` (`tower_levels`), each the one below plus
`4 · 5^{e−1}` times a digit `1, 0, 1, 1`. The digit `0` is the stall at 125: `2⁷ − 3 = 125 = 5³` exactly (**`tower_stall`**), so
`3 ≡ 2⁷` holds mod 125 and not mod 625. And `2⁷ − 3¹` is the gap of the cycle equation for `K = 7`, `m = 1`
(`stall_is_gap`): the stall is a gap of the Collatz equation that is a pure power of 5. The gap at 125: `125 ∣ 2^K − 3^m` exactly
when `K ≡ 7m mod 100` (`onetwentyfive_dvd_gap_iff`), with the 7 of the level below.

**Triviality check.** §1 is lifting the exponent; §3 is arithmetic. What is added is the tower read as the 5-part of the gap of
every cycle, and that its one stall below 3125 is itself a gap, `2⁷ − 3 = 5³`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

/-! ## 1. Every power of 5 -/

theorem padicValNat_five_fifteen : padicValNat 5 15 = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show (15 : ℕ) = 5 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]

/-- **Lifting the exponent at 5**: `5^e ∣ 16^n − 1 ⟺ 5^{e−1} ∣ n`, for `e, n ≥ 1`. -/
theorem five_pow_dvd_sixteen_pow_sub_one {e n : ℕ} (he : 1 ≤ e) (hn : n ≠ 0) :
    5 ^ e ∣ 16 ^ n - 1 ↔ 5 ^ (e - 1) ∣ n := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hl := padicValNat.pow_sub_pow (p := 5) (by decide) (x := 16) (y := 1) (by norm_num) (by norm_num)
    (by norm_num) hn
  rw [one_pow, show (16 : ℕ) - 1 = 15 by norm_num, padicValNat_five_fifteen] at hl
  have h0 : 16 ^ n - 1 ≠ 0 := by
    have : 1 < 16 ^ n := Nat.one_lt_pow hn (by norm_num)
    omega
  rw [padicValNat_dvd_iff_le h0, padicValNat_dvd_iff_le hn, hl]
  omega

theorem two_pow_mod_five_nat (K : ℕ) : 2 ^ K % 5 = 2 ^ (K % 4) % 5 := by
  conv_lhs => rw [← Nat.mod_add_div K 4, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (2 ^ 4)]
  norm_num

/-- `5 ∣ 2^K − 1 ⟺ 4 ∣ K`. -/
theorem five_dvd_two_pow_sub_one {K : ℕ} : 5 ∣ 2 ^ K - 1 ↔ 4 ∣ K := by
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hr := Nat.mod_lt K (by norm_num : 4 > 0)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have hm : (2 ^ K - 1) % 5 = 0 ↔ 2 ^ K % 5 = 1 := by omega
  rw [hm, two_pow_mod_five_nat]
  interval_cases (K % 4) <;> norm_num

/-- **2 has order `4 · 5^{e−1}` mod `5^e`**: `5^e ∣ 2^K − 1 ⟺ 4 · 5^{e−1} ∣ K`, for every `e ≥ 1`. -/
theorem five_pow_dvd_two_pow_sub_one_iff {e K : ℕ} (he : 1 ≤ e) : 5 ^ e ∣ 2 ^ K - 1 ↔ 4 * 5 ^ (e - 1) ∣ K := by
  constructor
  · intro h
    have h5 : 5 ∣ 2 ^ K - 1 := dvd_trans (dvd_pow_self 5 (by omega)) h
    obtain ⟨n, rfl⟩ := five_dvd_two_pow_sub_one.1 h5
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num] at h
      exact Nat.mul_dvd_mul_left 4 ((five_pow_dvd_sixteen_pow_sub_one he hn.ne').1 h)
  · rintro ⟨t, rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · rw [mul_assoc, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num]
      exact (five_pow_dvd_sixteen_pow_sub_one he (by positivity)).2 (dvd_mul_right _ _)

/-- **`5^e ∣ 2^x − 2^y ⟺ 4 · 5^{e−1} ∣ x − y`** (in `ℤ`). -/
theorem five_pow_dvd_two_pow_sub_two_pow {e : ℕ} (he : 1 ≤ e) (x y : ℕ) :
    (5 : ℤ) ^ e ∣ 2 ^ x - 2 ^ y ↔ (4 * 5 ^ (e - 1) : ℤ) ∣ (x : ℤ) - y := by
  have hcop : ∀ z : ℕ, IsCoprime ((5 : ℤ) ^ e) (2 ^ z) := fun z => IsCoprime.pow ⟨1, -2, by norm_num⟩
  have key : ∀ z t : ℕ, ((5 : ℤ) ^ e ∣ 2 ^ z * (2 ^ t - 1) ↔ (4 * 5 ^ (e - 1) : ℤ) ∣ t) := by
    intro z t
    have hiff : (5 : ℤ) ^ e ∣ 2 ^ z * (2 ^ t - 1) ↔ (5 : ℤ) ^ e ∣ 2 ^ t - 1 :=
      ⟨fun h => (hcop z).dvd_of_dvd_mul_left h, fun h => h.mul_left _⟩
    rw [hiff]
    have h1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have hc : ((2 ^ t - 1 : ℕ) : ℤ) = 2 ^ t - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    rw [← hc, show ((5 : ℤ) ^ e) = ((5 ^ e : ℕ) : ℤ) by push_cast; ring,
      show ((4 * 5 ^ (e - 1) : ℤ)) = ((4 * 5 ^ (e - 1) : ℕ) : ℤ) by push_cast; ring,
      Int.natCast_dvd_natCast, Int.natCast_dvd_natCast]
    exact five_pow_dvd_two_pow_sub_one_iff he
  rcases le_total y x with hxy | hxy
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [show (2 : ℤ) ^ (y + t) - 2 ^ y = 2 ^ y * (2 ^ t - 1) by ring, key]
    push_cast
    ring_nf
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [show (2 : ℤ) ^ x - 2 ^ (x + t) = -(2 ^ x * (2 ^ t - 1)) by ring, dvd_neg, key]
    push_cast
    rw [show (x : ℤ) - (x + t) = -t by ring, dvd_neg]

/-- **3 is a power of 2 mod every power of 5.** -/
theorem three_is_two_pow (e : ℕ) : ∃ a : ℕ, (5 : ℤ) ^ e ∣ 2 ^ a - 3 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact ⟨0, by simp⟩
  classical
  set q := 5 ^ e
  set φ := 4 * 5 ^ (e - 1)
  have hq : 0 < q := by positivity
  have hφ : Nat.totient q = φ := by
    rw [Nat.totient_prime_pow (by norm_num) he]
    simp only [φ]
    ring
  let f : ℕ → ℕ := fun a => 2 ^ a % q
  have hinj : Set.InjOn f (Finset.range φ : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hd : (5 : ℤ) ^ e ∣ 2 ^ a - 2 ^ b := by
      have : (2 ^ a : ℕ) ≡ 2 ^ b [MOD q] := hab
      have := (Nat.modEq_iff_dvd.1 this.symm)
      push_cast at this
      simpa [q] using this
    have := (five_pow_dvd_two_pow_sub_two_pow he a b).1 hd
    have hφpos : (0 : ℤ) < 4 * 5 ^ (e - 1) := by positivity
    obtain ⟨c, hc⟩ := this
    have hφ' : ((φ : ℕ) : ℤ) = 4 * 5 ^ (e - 1) := by push_cast [φ]; ring
    have ha' : (a : ℤ) < 4 * 5 ^ (e - 1) := by rw [← hφ']; exact_mod_cast ha
    have hb' : (b : ℤ) < 4 * 5 ^ (e - 1) := by rw [← hφ']; exact_mod_cast hb
    have hc0 : c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (4 * 5 ^ (e - 1) : ℤ) * c ≤ -(4 * 5 ^ (e - 1)) := by nlinarith
        omega
      · have : (4 * 5 ^ (e - 1) : ℤ) ≤ (4 * 5 ^ (e - 1)) * c := by nlinarith
        omega
    rw [hc0, mul_zero] at hc
    omega
  have hsub : (Finset.range φ).image f ⊆ (Finset.range q).filter (Nat.Coprime q) := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hq), ?_⟩
    have hc : Nat.Coprime q (2 ^ a) := Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 5 2)
    show Nat.gcd q (2 ^ a % q) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hc
  have hcard : ((Finset.range q).filter (Nat.Coprime q)).card ≤ ((Finset.range φ).image f).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← hφ, Nat.totient]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have h3 : 3 ∈ (Finset.range q).filter (Nat.Coprime q) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
    · have : 5 ≤ q := Nat.le_self_pow he.ne' 5
      omega
    · exact Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 5 3)
  rw [← heq] at h3
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h3
  refine ⟨a, ?_⟩
  have h5q : 5 ≤ q := Nat.le_self_pow he.ne' 5
  have hmod : 2 ^ a ≡ 3 [MOD q] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (by omega : 3 < q)]
    exact ha
  have := (Nat.modEq_iff_dvd.1 hmod.symm)
  push_cast at this
  simpa [q] using this

/-! ## 2. The gap -/

/-- **The 5-part of the gap**: if `3 ≡ 2^a mod 5^e`, then `5^e ∣ 2^K − 3^m ⟺ K ≡ a m mod 4 · 5^{e−1}`. -/
theorem five_pow_dvd_gap_iff {e a : ℕ} (he : 1 ≤ e) (ha : (5 : ℤ) ^ e ∣ 2 ^ a - 3) (K m : ℕ) :
    (5 : ℤ) ^ e ∣ 2 ^ K - 3 ^ m ↔ (4 * 5 ^ (e - 1) : ℤ) ∣ (K : ℤ) - a * m := by
  have h3 : (3 : ℤ) ≡ 2 ^ a [ZMOD 5 ^ e] := (Int.modEq_iff_dvd.2 ha)
  have h3m : (3 : ℤ) ^ m ≡ (2 ^ a) ^ m [ZMOD 5 ^ e] := h3.pow m
  have hsame : (5 : ℤ) ^ e ∣ 2 ^ K - 3 ^ m ↔ (5 : ℤ) ^ e ∣ 2 ^ K - 2 ^ (a * m) := by
    rw [pow_mul] at *
    constructor
    · intro h
      have := (Int.modEq_iff_dvd.1 h3m)
      have : (5 : ℤ) ^ e ∣ (2 ^ K - 3 ^ m) + ((2 ^ a) ^ m - 3 ^ m) * (-1) := dvd_add h (dvd_mul_of_dvd_left this _)
      convert this using 1; ring
    · intro h
      have := (Int.modEq_iff_dvd.1 h3m)
      have : (5 : ℤ) ^ e ∣ (2 ^ K - (2 ^ a) ^ m) + ((2 ^ a) ^ m - 3 ^ m) := dvd_add h this
      convert this using 1; ring
  rw [hsame, five_pow_dvd_two_pow_sub_two_pow he]
  push_cast
  rfl

/-- **The exponents lift**: one that works mod `5^{e+1}` is congruent mod `4 · 5^{e−1}` to one that works mod `5^e`. -/
theorem tower_lift {e a a' : ℕ} (he : 1 ≤ e) (ha : (5 : ℤ) ^ e ∣ 2 ^ a - 3) (ha' : (5 : ℤ) ^ (e + 1) ∣ 2 ^ a' - 3) :
    (4 * 5 ^ (e - 1) : ℤ) ∣ (a' : ℤ) - a := by
  have ha'' : (5 : ℤ) ^ e ∣ 2 ^ a' - 3 := dvd_trans (pow_dvd_pow 5 (Nat.le_succ e)) ha'
  have : (5 : ℤ) ^ e ∣ 2 ^ a' - 2 ^ a := by
    have := dvd_sub ha'' ha
    convert this using 1; ring
  exact (five_pow_dvd_two_pow_sub_two_pow he a' a).1 this

/-! ## 3. The tower and its stall -/

/-- **The tower**: `3 ≡ 2^a` with `a = 3, 7, 7, 107, 607` mod `5, 25, 125, 625, 3125`, and not with the level below's exponent where
it moves. -/
theorem dvd_two_pow_sub_three {q a : ℕ} (h3 : 3 ≤ 2 ^ a) (h : (2 ^ a - 3) % q = 0) : (q : ℤ) ∣ 2 ^ a - 3 := by
  have hd := Nat.dvd_of_mod_eq_zero h
  have hc : ((2 ^ a - 3 : ℕ) : ℤ) = 2 ^ a - 3 := by rw [Nat.cast_sub h3]; push_cast; ring
  rw [← hc]
  exact_mod_cast hd

theorem not_dvd_two_pow_sub_three {q a : ℕ} (h3 : 3 ≤ 2 ^ a) (h : (2 ^ a - 3) % q ≠ 0) : ¬(q : ℤ) ∣ 2 ^ a - 3 := by
  have hc : ((2 ^ a - 3 : ℕ) : ℤ) = 2 ^ a - 3 := by rw [Nat.cast_sub h3]; push_cast; ring
  rw [← hc, Int.natCast_dvd_natCast]
  exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem tower_levels :
    (5 : ℤ) ^ 1 ∣ 2 ^ 3 - 3 ∧ (5 : ℤ) ^ 2 ∣ 2 ^ 7 - 3 ∧ (5 : ℤ) ^ 3 ∣ 2 ^ 7 - 3 ∧ (5 : ℤ) ^ 4 ∣ 2 ^ 107 - 3 ∧
      (5 : ℤ) ^ 5 ∣ 2 ^ 607 - 3 ∧ ¬(5 : ℤ) ^ 2 ∣ 2 ^ 3 - 3 ∧ ¬(5 : ℤ) ^ 4 ∣ 2 ^ 7 - 3 ∧ ¬(5 : ℤ) ^ 5 ∣ 2 ^ 107 - 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast dvd_two_pow_sub_three (q := 5 ^ 1) (a := 3) (by norm_num) (by decide)
  · exact_mod_cast dvd_two_pow_sub_three (q := 5 ^ 2) (a := 7) (by norm_num) (by decide)
  · exact_mod_cast dvd_two_pow_sub_three (q := 5 ^ 3) (a := 7) (by norm_num) (by decide)
  · exact_mod_cast dvd_two_pow_sub_three (q := 5 ^ 4) (a := 107) (by norm_num) (by norm_num)
  · have h3 : 3 ≤ 2 ^ 607 := le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have hm : 2 ^ 607 % 3125 = 3 := by
      rw [show 607 = 7 + 100 * 6 by norm_num, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 100)]
      norm_num
    have hm' : (2 ^ 607 - 3) % 5 ^ 5 = 0 := by norm_num; omega
    exact_mod_cast dvd_two_pow_sub_three (q := 5 ^ 5) (a := 607) h3 hm'
  · exact_mod_cast not_dvd_two_pow_sub_three (q := 5 ^ 2) (a := 3) (by norm_num) (by decide)
  · exact_mod_cast not_dvd_two_pow_sub_three (q := 5 ^ 4) (a := 7) (by norm_num) (by decide)
  · exact_mod_cast not_dvd_two_pow_sub_three (q := 5 ^ 5) (a := 107) (by norm_num) (by norm_num)

/-- **The stall**: `2⁷ − 3 = 125 = 5³`, so `3 ≡ 2⁷` holds mod 125 and not mod 625; the digit of the tower at 125 is `0`. -/
theorem tower_stall : (2 : ℤ) ^ 7 - 3 = 5 ^ 3 ∧ ¬(5 : ℤ) ^ 4 ∣ 2 ^ 7 - 3 ∧
    (7 : ℤ) - 3 = 4 * 1 ∧ (7 : ℤ) - 7 = 20 * 0 ∧ (107 : ℤ) - 7 = 100 * 1 ∧ (607 : ℤ) - 107 = 500 * 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The stall is a gap**: `2⁷ − 3¹`, the gap of the cycle equation for `K = 7`, `m = 1`, is `5³`. -/
theorem stall_is_gap : (2 : ℤ) ^ 7 - 3 ^ 1 = 5 ^ 3 := by norm_num

/-- **At 125**: `125 ∣ 2^K − 3^m ⟺ K ≡ 7m mod 100`. -/
theorem onetwentyfive_dvd_gap_iff (K m : ℕ) : (5 : ℤ) ^ 3 ∣ 2 ^ K - 3 ^ m ↔ (100 : ℤ) ∣ (K : ℤ) - 7 * m := by
  have h := five_pow_dvd_gap_iff (e := 3) (a := 7) (by norm_num) tower_levels.2.2.1 K m
  norm_num at h
  exact h

/-- At 625: `625 ∣ 2^K − 3^m ⟺ K ≡ 107m mod 500`. -/
theorem sixtwentyfive_dvd_gap_iff (K m : ℕ) : (5 : ℤ) ^ 4 ∣ 2 ^ K - 3 ^ m ↔ (500 : ℤ) ∣ (K : ℤ) - 107 * m := by
  have h := five_pow_dvd_gap_iff (e := 4) (a := 107) (by norm_num) tower_levels.2.2.2.1 K m
  norm_num at h
  exact h

end RH.Collatz
