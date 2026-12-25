import Vendor.Whole.Dec25.CongruentNumbers.TunnellCounts

/-!
# Tunnell's condition fails at every prime `p ≡ 3 mod 8`

**`signedCount_prime_emod`**: for a prime `p ≡ 3 mod 8`, `Σ (−1)^z` over `x² + 2y² + 8z² = p` is `4 mod 8`, so it is not `0` and
`#{x² + 2y² + 8z² = p} ≠ 2 #{x² + 2y² + 32z² = p}` (**`not_tunnellCondition_prime`**).

The solutions with `z ≠ 0` have `x, y, z` all nonzero (`x` is odd, and `x² + 8z² ≢ 3 mod 8`), so they come in sign orbits of `8`
with one sign each (`sum_Icc_even`, three times). The solutions with `z = 0` are the representations `p = x² + 2y²`: there is one
with `x, y > 0` (**`exists_sq_add_two_sq`**: `−2` is a square mod `p`, and a pigeonhole on `u − a v` gives `p ∣ x² + 2y²` with
`x² + 2y² < 3p`) and only one (**`sq_add_two_sq_unique`**: `(ad − bc)(ad + bc) = p(d² − b²)`), so there are four.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open Finset

/-! ## 1. Sums over `[−m, m]` of even functions -/

/-- For `g` even with `g 0 = 0`, `Σ_{x ∈ [−m, m]} g x = 2 Σ_{x ∈ [1, m]} g x`. -/
theorem sum_Icc_even (g : ℤ → ℤ) (hg : ∀ x, g (-x) = g x) (h0 : g 0 = 0) (m : ℕ) :
    ∑ x ∈ Icc (-(m : ℤ)) m, g x = 2 * ∑ x ∈ Icc (1 : ℤ) m, g x := by
  rw [← sum_filter_add_sum_filter_not (Icc (-(m : ℤ)) m) (fun x => 0 < x),
    ← sum_filter_add_sum_filter_not ((Icc (-(m : ℤ)) m).filter (fun x => ¬ 0 < x)) (fun x => x < 0)]
  have e1 : (Icc (-(m : ℤ)) m).filter (fun x => 0 < x) = Icc (1 : ℤ) m := by
    ext x; simp only [mem_filter, mem_Icc]; omega
  have e2 : ∑ x ∈ ((Icc (-(m : ℤ)) m).filter (fun x => ¬ 0 < x)).filter (fun x => x < 0), g x =
      ∑ x ∈ Icc (1 : ℤ) m, g x := by
    apply sum_nbij' (fun x => -x) (fun x => -x)
    · intro x hx; simp only [mem_filter, mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_filter, mem_Icc] at hx ⊢; omega
    · intro x _; simp
    · intro x _; simp
    · intro x _; rw [hg]
  have e3 : ∑ x ∈ ((Icc (-(m : ℤ)) m).filter (fun x => ¬ 0 < x)).filter (fun x => ¬ x < 0), g x = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_filter, mem_Icc] at hx
    rw [show x = 0 by omega, h0]
  rw [e1, e2, e3]
  ring

/-! ## 2. `p = x² + 2y²`: existence and uniqueness -/

/-- **Every prime `p ≡ 1, 3 mod 8` is `x² + 2y²` with `x, y > 0`.** -/
theorem exists_sq_add_two_sq {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ^ 2 + 2 * y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 hp8
  set k := Nat.sqrt p with hkdef
  have hk1 : p < (k + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hk2 : k ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) fun h => ?_
    rcases hp.eq_one_or_self_of_dvd k ⟨k, by rw [← h]; ring⟩ with h1 | h1
    · rw [h1] at h; exact hp.one_lt.ne (by simpa using h)
    · rw [h1] at h; nlinarith [hp.two_le]
  have hsq : ¬ IsSquare (p : ℤ) := (Nat.prime_iff_prime_int.1 hp).not_isSquare
  -- pigeonhole on `u − a v`
  have hc : (univ : Finset (ZMod p)).card < ((range (k + 1)) ×ˢ (range (k + 1))).card := by
    rw [card_univ, ZMod.card, card_product, card_range]
    nlinarith
  obtain ⟨⟨u1, v1⟩, h1, ⟨u2, v2⟩, h2, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun q : ℕ × ℕ => (q.1 : ZMod p) - a * q.2) (fun _ _ => mem_univ _)
  simp only [mem_product, mem_range] at h1 h2
  simp only at heq
  set X : ℤ := (u1 : ℤ) - u2 with hX
  set Y : ℤ := (v1 : ℤ) - v2 with hY
  have hXY : ((X : ℤ) : ZMod p) = a * ((Y : ℤ) : ZMod p) := by
    rw [hX, hY]; push_cast; linear_combination heq
  have hdvd : (p : ℤ) ∣ X ^ 2 + 2 * Y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hXY]
    linear_combination (((Y : ℤ) : ZMod p)) ^ 2 * ha.symm
  have hkX : X ^ 2 ≤ (k : ℤ) ^ 2 := by
    have : -(k : ℤ) ≤ X ∧ X ≤ k := by omega
    nlinarith
  have hkY : Y ^ 2 ≤ (k : ℤ) ^ 2 := by
    have : -(k : ℤ) ≤ Y ∧ Y ≤ k := by omega
    nlinarith
  have hk2' : (k : ℤ) ^ 2 < p := by exact_mod_cast hk2
  have hpos : 0 < X ^ 2 + 2 * Y ^ 2 := by
    rcases eq_or_ne Y 0 with hY0 | hY0
    · have hX0 : X ≠ 0 := by
        intro hX0; apply hne; rw [Prod.mk.injEq]; omega
      rw [hY0]; positivity
    · have := sq_pos_of_ne_zero hY0; nlinarith [sq_nonneg X]
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : 0 < c := by
    by_contra h; push Not at h
    have : (p : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hc3 : c < 3 := by
    by_contra h; push Not at h
    have : (p : ℤ) * 3 ≤ p * c := by nlinarith [hp.pos]
    linarith
  interval_cases c
  · -- `X² + 2Y² = p`
    refine ⟨|X|, |Y|, abs_pos.2 ?_, abs_pos.2 ?_, by rw [sq_abs, sq_abs]; linarith⟩
    · intro hX0; rw [hX0] at hc
      have : (2 : ℤ) ∣ p := ⟨Y ^ 2, by linarith⟩
      have h2 : (2 : ℕ) ∣ p := by exact_mod_cast this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2).symm
    · intro hY0; rw [hY0] at hc
      exact hsq ⟨X, by linarith⟩
  · -- `X² + 2Y² = 2p`: `X = 2X'`, `Y² + 2X'² = p`
    obtain ⟨X', hX'⟩ : 2 ∣ X := by
      have : (2 : ℤ) ∣ X ^ 2 := ⟨p - Y ^ 2, by linarith⟩
      exact Int.Prime.dvd_pow' Nat.prime_two this
    rw [hX'] at hc
    have hc' : Y ^ 2 + 2 * X' ^ 2 = p := by linarith
    refine ⟨|Y|, |X'|, abs_pos.2 ?_, abs_pos.2 ?_, by rw [sq_abs, sq_abs]; exact hc'⟩
    · intro hY0; rw [hY0] at hc'
      have : (2 : ℤ) ∣ p := ⟨X' ^ 2, by linarith⟩
      have h2 : (2 : ℕ) ∣ p := by exact_mod_cast this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2).symm
    · intro hX0; rw [hX0] at hc'
      have : Y ^ 2 ≤ (k : ℤ) ^ 2 := hkY
      linarith

/-- **The representation `p = x² + 2y²` with `x, y > 0` is unique.** -/
theorem sq_add_two_sq_unique {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h1 : a ^ 2 + 2 * b ^ 2 = p) (h2 : c ^ 2 + 2 * d ^ 2 = p) : a = c ∧ b = d := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hkey : (a * d - b * c) * (a * d + b * c) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * h1 - b ^ 2 * h2
  have hbr' : (a * c - 2 * b * d) ^ 2 + 2 * (a * d + b * c) ^ 2 = (p : ℤ) ^ 2 := by
    calc _ = (a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) := by ring
      _ = (p : ℤ) ^ 2 := by rw [h1, h2]; ring
  have ha2 : a ^ 2 < p := by linarith [pow_pos hb 2]
  have hd2 : d ^ 2 < p := by linarith [pow_pos hc 2, pow_pos hd 2]
  have hb2 : b ^ 2 < p := by linarith [pow_pos ha 2, pow_pos hb 2]
  have hc2 : c ^ 2 < p := by linarith [pow_pos hd 2]
  have had : a * d < p := by
    have h5 : (a * d) ^ 2 < (p : ℤ) ^ 2 := by
      calc (a * d) ^ 2 = a ^ 2 * d ^ 2 := by ring
        _ < (p : ℤ) * p := mul_lt_mul'' ha2 hd2 (sq_nonneg _) (sq_nonneg _)
        _ = (p : ℤ) ^ 2 := by ring
    by_contra h6; push Not at h6
    have : (p : ℤ) ^ 2 ≤ (a * d) ^ 2 := pow_le_pow_left₀ hp0.le h6 2
    linarith
  have hbc : b * c < p := by
    have h5 : (b * c) ^ 2 < (p : ℤ) ^ 2 := by
      calc (b * c) ^ 2 = b ^ 2 * c ^ 2 := by ring
        _ < (p : ℤ) * p := mul_lt_mul'' hb2 hc2 (sq_nonneg _) (sq_nonneg _)
        _ = (p : ℤ) ^ 2 := by ring
    by_contra h6; push Not at h6
    have : (p : ℤ) ^ 2 ≤ (b * c) ^ 2 := pow_le_pow_left₀ hp0.le h6 2
    linarith
  rcases hprime.dvd_or_dvd ⟨_, hkey⟩ with h | h
  · obtain ⟨e, he⟩ := h
    have he0 : e = 0 := by
      have h3 : (p : ℤ) * e < p * 1 := by rw [← he, mul_one]; linarith [mul_pos hb hc]
      have h4 : (p : ℤ) * (-1) < p * e := by rw [← he]; linarith [mul_pos ha hd]
      have := lt_of_mul_lt_mul_left h3 hp0.le
      have := lt_of_mul_lt_mul_left h4 hp0.le
      omega
    rw [he0, mul_zero] at he
    have hbd2 : d ^ 2 = b ^ 2 := by
      have : (p : ℤ) * (d ^ 2 - b ^ 2) = 0 := by rw [← hkey, he, zero_mul]
      have := (mul_eq_zero.1 this).resolve_left hp0.ne'
      linarith
    have hbd : b = d := ((pow_left_inj₀ hd.le hb.le two_ne_zero).1 hbd2).symm
    refine ⟨?_, hbd⟩
    rw [← hbd] at he
    have : (a - c) * b = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hb.ne')
  · obtain ⟨e, he⟩ := h
    have he1 : e = 1 := by
      have h3 : (p : ℤ) * e < p * 2 := by rw [← he]; linarith
      have h4 : (p : ℤ) * 0 < p * e := by rw [← he, mul_zero]; linarith [mul_pos ha hd, mul_pos hb hc]
      have := lt_of_mul_lt_mul_left h3 hp0.le
      have := lt_of_mul_lt_mul_left h4 hp0.le
      omega
    rw [he1, mul_one] at he
    rw [he] at hbr'
    nlinarith [sq_nonneg (a * c - 2 * b * d), pow_pos hp0 2]

/-! ## 3. Four representations, and the signed count -/

/-- `Σ_{x,y ∈ [−p, p]} [x² + 2y² = p] = 4` for a prime `p ≡ 1, 3 mod 8`. -/
theorem sum_reps_eq_four {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∑ x ∈ Icc (-(p : ℤ)) p, ∑ y ∈ Icc (-(p : ℤ)) p, (if x ^ 2 + 2 * y ^ 2 = p then (1 : ℤ) else 0) = 4 := by
  obtain ⟨x0, y0, hx0, hy0, h0⟩ := exists_sq_add_two_sq hp hp8
  have hsq : ¬ IsSquare (p : ℤ) := (Nat.prime_iff_prime_int.1 hp).not_isSquare
  have hpo : p % 2 = 1 := by omega
  have hy : ∀ x : ℤ, ∑ y ∈ Icc (-(p : ℤ)) p, (if x ^ 2 + 2 * y ^ 2 = p then (1 : ℤ) else 0) =
      2 * ∑ y ∈ Icc (1 : ℤ) p, (if x ^ 2 + 2 * y ^ 2 = p then (1 : ℤ) else 0) := fun x =>
    sum_Icc_even _ (fun y => by simp) (by
      rw [if_neg]; intro h; exact hsq ⟨x, by rw [← sq]; linarith⟩) p
  have hx := sum_Icc_even (fun x => ∑ y ∈ Icc (-(p : ℤ)) p, (if x ^ 2 + 2 * y ^ 2 = p then (1 : ℤ) else 0))
    (fun x => by simp) (by
      apply sum_eq_zero; intro y _; rw [if_neg]; intro h
      have : (2 : ℤ) ∣ p := ⟨y ^ 2, by linarith⟩
      omega) p
  rw [hx, sum_congr rfl (fun x _ => hy x)]
  have hx0p : x0 ≤ p := by nlinarith
  have hy0p : y0 ≤ p := by nlinarith
  have hone : ∑ x ∈ Icc (1 : ℤ) p, 2 * ∑ y ∈ Icc (1 : ℤ) p, (if x ^ 2 + 2 * y ^ 2 = p then (1 : ℤ) else 0) = 2 := by
    rw [sum_eq_single x0]
    · rw [sum_eq_single y0]
      · rw [if_pos h0]; ring
      · intro y hy hne; rw [if_neg]; intro h
        simp only [mem_Icc] at hy
        exact hne (sq_add_two_sq_unique hp hx0 (by omega) hx0 hy0 h h0).2
      · intro h; exact absurd (mem_Icc.2 ⟨by omega, hy0p⟩) h
    · intro x hx hne
      rw [sum_eq_zero, mul_zero]
      intro y hy; rw [if_neg]; intro h
      simp only [mem_Icc] at hx hy
      exact hne (sq_add_two_sq_unique hp (by omega) (by omega) hx0 hy0 h h0).1
    · intro h; exact absurd (mem_Icc.2 ⟨by omega, hx0p⟩) h
  rw [hone]
  ring

theorem ne_of_mod_eight {p : ℕ} (hp8 : p % 8 = 3) (x z : ℤ) : x ^ 2 + 8 * z ^ 2 ≠ p := by
  intro h
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  have hp' : ((p : ℕ) : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, hp8]; rfl
  rw [hp', show (8 : ZMod 8) = 0 by decide, zero_mul, add_zero] at h8
  have key : ∀ a : ZMod 8, a ^ 2 ≠ 3 := by decide
  exact key _ h8

/-- **For a prime `p ≡ 3 mod 8`, `Σ (−1)^z` over `x² + 2y² + 8z² = p` is `4 mod 8`.** -/
theorem signedCount_prime_emod {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) : signedCount 2 p % 8 = 4 := by
  have hpo : p % 2 = 1 := by omega
  set F : ℤ → ℤ → ℤ → ℤ := fun x y z =>
    if x ^ 2 + 2 * y ^ 2 + 8 * z ^ 2 = p then (-1) ^ z.natAbs else 0 with hF
  have hS : signedCount 2 p = ∑ x ∈ Icc (-(p : ℤ)) p, ∑ y ∈ Icc (-(p : ℤ)) p, ∑ z ∈ Icc (-(p : ℤ)) p, F x y z := by
    rw [signedCount, sum_filter, tripleBox, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [hF, Nat.cast_ofNat]
    by_cases h : x ^ 2 + 2 * y ^ 2 + 8 * z ^ 2 = p
    · rw [if_pos ⟨odd_of_eq (t := 2) even_two hpo (by exact_mod_cast h), h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  set F' : ℤ → ℤ → ℤ → ℤ := fun x y z => if z = 0 then 0 else F x y z with hF'
  have hsplit : ∀ x y, ∑ z ∈ Icc (-(p : ℤ)) p, F x y z =
      (if x ^ 2 + 2 * y ^ 2 = p then (1 : ℤ) else 0) + ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z := by
    intro x y
    have e : ∀ z ∈ Icc (-(p : ℤ)) p, F x y z = (if z = 0 then F x y z else 0) + F' x y z := by
      intro z _; simp only [hF']; split_ifs <;> simp
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq', if_pos (by simp)]
    simp [hF]
  have hz : ∀ x y, ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z = 2 * ∑ z ∈ Icc (1 : ℤ) p, F' x y z := fun x y =>
    sum_Icc_even (F' x y) (fun z => by simp [hF', hF]) (by simp [hF']) p
  have hy : ∀ x, ∑ y ∈ Icc (-(p : ℤ)) p, ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z =
      2 * ∑ y ∈ Icc (1 : ℤ) p, ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z := fun x =>
    sum_Icc_even (fun y => ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z) (fun y => by simp [hF', hF]) (by
      apply sum_eq_zero; intro z _
      simp only [hF', hF]
      split_ifs with h1 h2
      · rfl
      · exact absurd (by linarith : x ^ 2 + 8 * z ^ 2 = (p : ℤ)) (ne_of_mod_eight hp8 x z)
      · rfl) p
  have hx : ∑ x ∈ Icc (-(p : ℤ)) p, ∑ y ∈ Icc (-(p : ℤ)) p, ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z =
      2 * ∑ x ∈ Icc (1 : ℤ) p, ∑ y ∈ Icc (-(p : ℤ)) p, ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z :=
    sum_Icc_even (fun x => ∑ y ∈ Icc (-(p : ℤ)) p, ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z)
      (fun x => by simp [hF', hF]) (by
        apply sum_eq_zero; intro y _; apply sum_eq_zero; intro z _
        simp only [hF', hF]
        split_ifs with h1 h2
        · rfl
        · exfalso
          have : (2 : ℤ) ∣ p := ⟨y ^ 2 + 4 * z ^ 2, by linarith⟩
          omega
        · rfl) p
  have e4 : ∀ x, ∑ y ∈ Icc (-(p : ℤ)) p, ∑ z ∈ Icc (-(p : ℤ)) p, F' x y z =
      4 * ∑ y ∈ Icc (1 : ℤ) p, ∑ z ∈ Icc (1 : ℤ) p, F' x y z := by
    intro x
    rw [hy x, sum_congr rfl (fun y _ => hz x y), ← mul_sum]
    ring
  have h4 := sum_reps_eq_four hp (Or.inr hp8)
  rw [hS, sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hsplit x y))]
  simp only [sum_add_distrib]
  rw [h4, hx, sum_congr rfl (fun x _ => e4 x), ← mul_sum]
  omega

/-- **Tunnell's condition fails at every prime `p ≡ 3 mod 8`.** -/
theorem not_tunnellCondition_prime {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) : ¬ TunnellCondition p := by
  rw [tunnellCondition_iff_signedCount (Or.inl (by omega)), if_pos (by omega)]
  intro h
  have := signedCount_prime_emod hp hp8
  rw [h] at this
  norm_num at this

end RH.CongruentNumber
