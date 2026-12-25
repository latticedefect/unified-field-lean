import Vendor.Whole.Dec25.CongruentNumbers.Two

/-!
# `10` is not a congruent number

A rational right triangle of area `10` scales to a primitive integer triangle `(A, B, C)` with `AB = 5t²`, `t ≠ 0`
(`exists_primitive`, `20 = 5 · 2²`). There is none (`no_area_ten`), by descent on the hypotenuse, in the manner of Genocchi.
With `A = m² − n²`, `B = 2mn`, `mn(m − n)(m + n) = 10s²`, the four factors pairwise coprime and `(m − n)(m + n)` odd, so
`mn = 2Q` with `Q (m − n)(m + n) = 5s²`:
* `(m − n)(m + n) = 5e²`: one of `m ± n` is `5` times an odd square, the other an odd square, so `2m ≡ 6 mod 8` and `m` is
  odd; then `n` is even and `m` is a square, `m ≡ 1 mod 8`;
* `(m − n)(m + n) = e²`: `m ± n = c², d²`, so `2n = c² − d² ≡ 0 mod 8`, `n` is even, `m` odd, and `m · n/2 = 5f²`:
  * `m = 5a²`, `n = 2b²`: `c² = 5a² + 2b²` forces `5 ∣ b` (`2` is not a square mod `5`), against `gcd(m, n) = 1`;
  * `m = a²`, `n = 10b²`: `u = (c + d)/2`, `v = (c − d)/2` give a primitive triangle `(u, v, |a|)` with `uv = 5b²` and
    hypotenuse `|a| < m² + n²` (`exists_halves`).

So every rational point of `y² = x³ − 100x` has finite order (`isOfFinAddOrder_curve_ten`).
-/

set_option autoImplicit false

namespace RH.CongruentNumber

/-- `c² = 5a² + 2b²` forces `5 ∣ b`. -/
theorem five_dvd_of_sq_eq {a b c : ℤ} (h : c ^ 2 = 5 * a ^ 2 + 2 * b ^ 2) : (5 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 5, x ^ 2 = 2 * y ^ 2 → y = 0 := by decide
  have h' : ((c : ZMod 5)) ^ 2 = 2 * ((b : ZMod 5)) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at this
    rw [show (5 : ZMod 5) = 0 by decide, zero_mul, zero_add] at this
    exact this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).1 (key _ _ h')

theorem prime_five_int : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)

set_option maxHeartbeats 400000 in
/-- **No primitive integer right triangle has `AB = 5s²`**, `s ≠ 0`: descent on the hypotenuse. -/
theorem no_area_ten (N : ℕ) : ∀ A B C s : ℤ, C.natAbs = N → 0 < A → 0 < B → 0 < C → IsCoprime A B →
    A ^ 2 + B ^ 2 = C ^ 2 → s ≠ 0 → A * B = 5 * s ^ 2 → False := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A B C s hN hA hB hC hAB hpyth hs harea
  wlog hAo : A % 2 = 1 generalizing A B
  · have hBo : B % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one B with hBe | hBo
      · exfalso
        have h2A : (2 : ℤ) ∣ A := Int.dvd_of_emod_eq_zero (by omega)
        exact absurd (hAB.isUnit_of_dvd' h2A (Int.dvd_of_emod_eq_zero hBe)) (by norm_num [Int.isUnit_iff])
      · exact hBo
    exact this B A hB hA hAB.symm (by linarith) (by linarith) hBo
  have ht : PythagoreanTriple A B C := by delta PythagoreanTriple; linear_combination hpyth
  obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ := ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hAB) hAo hC
  have hmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr h4
  have hm : 0 < m := by
    rcases h6.lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; simp at h2; linarith
  have hn : 0 < n := by nlinarith
  have hnm : n < m := by nlinarith
  have hpar : (m + n) % 2 = 1 := by omega
  obtain ⟨s₁, rfl⟩ : ∃ s₁, s = 2 * s₁ := by
    have h2' : (2 : ℤ) ∣ 5 * s ^ 2 := ⟨(m ^ 2 - n ^ 2) * m * n, by rw [← harea, h1, h2]; ring⟩
    rcases Int.prime_two.dvd_or_dvd h2' with h | h
    · norm_num at h
    · exact Int.prime_two.dvd_of_dvd_pow h
  have hprod : m * n * ((m - n) * (m + n)) = 10 * s₁ ^ 2 := by
    have : (m ^ 2 - n ^ 2) * (2 * m * n) = 5 * (2 * s₁) ^ 2 := by rw [← h1, ← h2]; exact harea
    exact mul_left_cancel₀ two_ne_zero (by linear_combination this)
  have hcs : IsCoprime (m + n) (m - n) := coprime_add_sub hmn hpar
  have hc1 : IsCoprime m (m + n) := by
    have := hmn.add_mul_left_right 1; rwa [mul_one, add_comm] at this
  have hc2 : IsCoprime m (m - n) := by
    have := hmn.neg_right.add_mul_left_right 1; rwa [mul_one, show -n + m = m - n by ring] at this
  have hc3 : IsCoprime n (m + n) := by
    have := hmn.symm.add_mul_left_right 1; rwa [mul_one] at this
  have hc4 : IsCoprime n (m - n) := by
    have := hmn.symm.add_mul_left_right (-1); rwa [show m + n * -1 = m - n by ring] at this
  have hp1 : 0 < m - n := by linarith
  have hp2 : 0 < m + n := by linarith
  have hP : 0 < (m - n) * (m + n) := mul_pos hp1 hp2
  have hQP : IsCoprime (m * n) ((m - n) * (m + n)) := (hc2.mul_right hc1).mul_left (hc4.mul_right hc3)
  have hmn2 : (m * n) % 2 = 0 := by
    rw [Int.mul_emod]; rcases h5 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h]
  obtain ⟨Q, hQ⟩ : ∃ Q, m * n = 2 * Q := ⟨m * n / 2, by omega⟩
  have hQ0 : 0 < Q := by have := mul_pos hm hn; linarith
  have hQP' : IsCoprime Q ((m - n) * (m + n)) := hQP.of_isCoprime_of_dvd_left ⟨2, by rw [hQ]; ring⟩
  have hprod' : Q * ((m - n) * (m + n)) = 5 * s₁ ^ 2 :=
    mul_left_cancel₀ two_ne_zero (by rw [← mul_assoc, ← hQ]; linear_combination hprod)
  have hco : ∀ x : ℤ, x ^ 2 % 2 = 1 → x ^ 2 % 8 = 1 := fun x hx => sq_emod_eight (by rwa [← sq_emod_two])
  have hd5 : ¬ ((5 : ℤ) ∣ m ∧ (5 : ℤ) ∣ n) := fun ⟨h1', h2'⟩ =>
    absurd (hmn.isUnit_of_dvd' h1' h2') (by norm_num [Int.isUnit_iff])
  rcases sq_or_prime_sq prime_five_int (by norm_num) hQ0 hP hQP' hprod' with ⟨f, e, hf, he⟩ | ⟨f, e, hf, he⟩
  · -- `(m − n)(m + n)` a square
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm he
    have ec := hco c (by rw [← hc]; exact hpar)
    have ed := hco d (by rw [← hd]; omega)
    have hne : n % 2 = 0 := by omega
    have hmo : m % 2 = 1 := by omega
    obtain ⟨n', hn'⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    have hn'0 : 0 < n' := by linarith
    have hmn' : IsCoprime m n' := (hmn.symm.of_isCoprime_of_dvd_left ⟨2, by rw [hn']; ring⟩).symm
    have h' : m * n' = 5 * f ^ 2 := by
      have : 2 * (m * n') = 2 * (5 * f ^ 2) := by rw [← hf]; linear_combination hQ - m * hn'
      exact mul_left_cancel₀ two_ne_zero this
    rcases sq_or_prime_sq prime_five_int (by norm_num) hm hn'0 hmn' h' with ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
    · -- `m = 5a²`, `n = 2b²`: impossible mod `5`
      have h5b : (5 : ℤ) ∣ b := five_dvd_of_sq_eq (a := a) (by rw [← hc, ha, hn', hb])
      exact hd5 ⟨⟨a ^ 2, by rw [ha]⟩, by obtain ⟨j, rfl⟩ := h5b; exact ⟨10 * j ^ 2, by rw [hn', hb]; ring⟩⟩
    · -- `m = a²`, `n = 10b²`: the descent
      obtain ⟨u, v, hu, hv, huv, hsum, hprd⟩ := exists_halves hn hnm hpar hcs hc hd
      have huv5 : u * v = 5 * b ^ 2 := by linarith
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb; linarith
      have ha0 : 0 < |a| := abs_pos.2 (by rintro rfl; simp at ha; linarith)
      have hlt : (|a|).natAbs < N := by
        rw [← hN, h3]
        apply Int.ofNat_lt.mp
        rw [Int.natAbs_abs, Int.natAbs_of_nonneg (by positivity : (0 : ℤ) ≤ m ^ 2 + n ^ 2)]
        calc (a.natAbs : ℤ) ≤ a ^ 2 := Int.natAbs_le_self_sq a
          _ = m := ha.symm
          _ ≤ m ^ 2 := Int.le_self_sq m
          _ < m ^ 2 + n ^ 2 := by linarith [pow_pos hn 2]
      exact ih _ hlt u v |a| b rfl hu hv ha0 huv (by rw [sq_abs, ← ha, hsum]) hb0 huv5
  · -- `(m − n)(m + n)` five times a square
    have h2m : (2 * m) % 8 = 6 := by
      rcases sq_or_prime_sq prime_five_int (by norm_num) hp1 hp2 hcs.symm he with ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩
      · have ec := hco c (by omega)
        have ed := hco d (by omega)
        omega
      · have ec := hco c (by omega)
        have ed := hco d (by omega)
        omega
    have hmo : m % 2 = 1 := by omega
    have hne : n % 2 = 0 := by omega
    obtain ⟨n', hn'⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    have hn'0 : 0 < n' := by linarith
    have hmn' : IsCoprime m n' := (hmn.symm.of_isCoprime_of_dvd_left ⟨2, by rw [hn']; ring⟩).symm
    have h' : m * n' = f ^ 2 := by
      have : 2 * (m * n') = 2 * f ^ 2 := by rw [← hf]; linear_combination hQ - m * hn'
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨⟨a, ha⟩, -⟩ := sq_sq_of_mul hm hn'0 hmn' h'
    have ea := hco a (by rw [← ha]; exact hmo)
    omega

/-- **`10` is not a congruent number.** -/
theorem not_isCongruent_ten : ¬ IsCongruent 10 := by
  intro h
  obtain ⟨A, B, C, t, hA, hB, hC, hAB, hpy, ht, harea⟩ :=
    exists_primitive h (k := 5) (e := 2) prime_five_int.squarefree two_ne_zero (by norm_num)
  exact no_area_ten C.natAbs A B C t rfl hA hB hC hAB hpy ht harea

/-- **Every rational point of `y² = x³ − 100x` has finite order.** -/
theorem isOfFinAddOrder_curve_ten (P : (curve 10).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra h
  exact not_isCongruent_ten (isCongruent_of_not_isOfFinAddOrder (by norm_num) h)

end RH.CongruentNumber
