import Mathlib

/-!
# `4p = s² + 7b²` determines `s` up to sign

Tom, 2026-12-29: "Build A, B, C", "Klein Jacobi side, E mod 7, uniqueness; Deuring for E stays named".

* `even_of_four_mul`: for an odd prime `p`, `4p = s² + 7b²` forces `s` and `b` to be even. If both were odd, `s² + 7b² ≡ 0 (mod 8)`
  and `p` would be even; if one were odd, `s² + 7b²` would be odd.
* `eq_or_eq_neg_of_sq_add_seven`: for a prime `p`, `p = x² + 7y² = x'² + 7y'²` gives `x' = ±x`. The proof:
  - `p` divides `(xx' + 7yy')(xx' − 7yy') = p(p − 7y² − 7y'²)`, so `p` divides one factor; changing the sign of `y'` makes it the first.
  - Brahmagupta's identity is `(xx' + 7yy')² + 7(xy' − x'y)² = p²`.
  - With `xx' + 7yy' = pm`, `m² ≤ 1`.
  - `m = 0` would make `7k² = p²`, impossible.
  - So `xy' = x'y`, and then `x'²p = x²p`.
* `eq_or_eq_neg_of_four_mul`: for an odd prime, `4p = s² + 7b² = s'² + 7b'²` gives `s' = ±s`.

This is the uniqueness of a prime's representation by the norm form of `ℤ[(1 + √−7)/2]`, done by hand.
-/

set_option autoImplicit false

namespace RH.KleinCount

/-- **For an odd prime, `4p = s² + 7b²` forces `s` and `b` even.** -/
theorem even_of_four_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s b : ℤ}
    (h : 4 * (p : ℤ) = s ^ 2 + 7 * b ^ 2) : Even s ∧ Even b := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hpk : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  rcases Int.even_or_odd s with hs | ⟨m, rfl⟩ <;> rcases Int.even_or_odd b with hb | ⟨n, rfl⟩
  · exact ⟨hs, hb⟩
  · obtain ⟨m, rfl⟩ := hs
    have e : 4 * (p : ℤ) = 4 * (m ^ 2 + 7 * n ^ 2 + 7 * n) + 7 := by linear_combination h
    omega
  · obtain ⟨n, rfl⟩ := hb
    have e : 4 * (p : ℤ) = 4 * (m ^ 2 + m + 7 * n ^ 2) + 1 := by linear_combination h
    omega
  · obtain ⟨a, ha⟩ := Int.even_mul_succ_self m
    obtain ⟨c, hc⟩ := Int.even_mul_succ_self n
    have e : 4 * (p : ℤ) = 4 * (m * (m + 1)) + 28 * (n * (n + 1)) + 8 := by linear_combination h
    rw [ha, hc] at e
    omega

/-- No integer squares to 7. -/
theorem sq_ne_seven (k : ℤ) : k ^ 2 ≠ 7 := by
  intro h
  rcases le_or_gt k (-3) with h1 | h1
  · nlinarith
  rcases le_or_gt k 2 with h2 | h2
  · nlinarith
  · nlinarith

/-- The case `p ∣ xx' + 7yy'`. -/
theorem eq_or_eq_neg_of_dvd {p : ℕ} (hp : p.Prime) {x y x' y' : ℤ} (h : (p : ℤ) = x ^ 2 + 7 * y ^ 2)
    (h' : (p : ℤ) = x' ^ 2 + 7 * y' ^ 2) (hd : (p : ℤ) ∣ x * x' + 7 * y * y') : x' = x ∨ x' = -x := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨m, hm⟩ := hd
  have hb : (x * x' + 7 * y * y') ^ 2 + 7 * (x * y' - x' * y) ^ 2 = (p : ℤ) ^ 2 := by
    have e : (p : ℤ) ^ 2 = (x ^ 2 + 7 * y ^ 2) * (x' ^ 2 + 7 * y' ^ 2) := by rw [← h, ← h']; ring
    rw [e]
    ring
  rw [hm] at hb
  have hk : (x * y' - x' * y) = 0 := by
    have hm1 : m ^ 2 ≤ 1 := by
      by_contra hc
      have hc := lt_of_not_ge hc
      have : (p : ℤ) ^ 2 * 2 ≤ ((p : ℤ) * m) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x * y' - x' * y)]
    have hm0 : m ≠ 0 := by
      rintro rfl
      have e : 7 * (x * y' - x' * y) ^ 2 = (p : ℤ) ^ 2 := by simpa using hb
      have h7 : (7 : ℤ) ∣ (p : ℤ) ^ 2 := ⟨_, e.symm⟩
      have h7p : (7 : ℤ) ∣ (p : ℤ) := Int.Prime.dvd_pow' (by norm_num) h7
      have hp7 : p = 7 := by
        have : (7 : ℕ) ∣ p := by exact_mod_cast h7p
        exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this).symm
      subst hp7
      have : (x * y' - x' * y) ^ 2 = 7 := by push_cast at e; linarith
      exact sq_ne_seven _ this
    have hm2 : m ^ 2 = 1 := by
      have : 0 < m ^ 2 := by positivity
      omega
    have : 7 * (x * y' - x' * y) ^ 2 = 0 := by
      have : ((p : ℤ) * m) ^ 2 = (p : ℤ) ^ 2 := by rw [mul_pow, hm2, mul_one]
      linarith
    have : (x * y' - x' * y) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have hsq : x' ^ 2 * (p : ℤ) = x ^ 2 * (p : ℤ) := by
    have hxy : x * y' = x' * y := by linarith
    have e1 : x' ^ 2 * (p : ℤ) = x' ^ 2 * x ^ 2 + 7 * (x' * y) ^ 2 := by rw [h]; ring
    have e2 : x ^ 2 * (p : ℤ) = x ^ 2 * x' ^ 2 + 7 * (x * y') ^ 2 := by rw [h']; ring
    rw [e1, e2, hxy]
    ring
  have : x' ^ 2 = x ^ 2 := mul_right_cancel₀ hp0.ne' hsq
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

/-- **A prime's representation `p = x² + 7y²` is unique up to signs**: `x' = ±x`. -/
theorem eq_or_eq_neg_of_sq_add_seven {p : ℕ} (hp : p.Prime) {x y x' y' : ℤ} (h : (p : ℤ) = x ^ 2 + 7 * y ^ 2)
    (h' : (p : ℤ) = x' ^ 2 + 7 * y' ^ 2) : x' = x ∨ x' = -x := by
  have hdvd : (p : ℤ) ∣ (x * x' + 7 * y * y') * (x * x' + 7 * y * (-y')) :=
    ⟨p - 7 * y ^ 2 - 7 * y' ^ 2, by linear_combination (-x' ^ 2) * h + (-((p : ℤ) - 7 * y ^ 2)) * h'⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with hd | hd
  · exact eq_or_eq_neg_of_dvd hp h h' hd
  · exact eq_or_eq_neg_of_dvd hp h (by rw [h']; ring) hd

/-- **For an odd prime, `4p = s² + 7b²` determines `s` up to sign.** -/
theorem eq_or_eq_neg_of_four_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s b s' b' : ℤ}
    (h : 4 * (p : ℤ) = s ^ 2 + 7 * b ^ 2) (h' : 4 * (p : ℤ) = s' ^ 2 + 7 * b' ^ 2) : s' = s ∨ s' = -s := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := even_of_four_mul hp hp2 h
  obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := even_of_four_mul hp hp2 h'
  have e4 : 4 * (p : ℤ) = 4 * (x ^ 2 + 7 * y ^ 2) := by linear_combination h
  have e4' : 4 * (p : ℤ) = 4 * (x' ^ 2 + 7 * y' ^ 2) := by linear_combination h'
  have e : (p : ℤ) = x ^ 2 + 7 * y ^ 2 := by linarith
  have e' : (p : ℤ) = x' ^ 2 + 7 * y' ^ 2 := by linarith
  rcases eq_or_eq_neg_of_sq_add_seven hp e e' with r | r
  · left; rw [r]
  · right; rw [r]; ring

end RH.KleinCount
