import Vendor.Whole.Dec25.CongruentNumbers.Three
import Mathlib.NumberTheory.FLT.Four

/-!
# `2` is not a congruent number

A rational right triangle of area `n` scales to a primitive integer triangle `(A, B, C)` with `AB = k t²`, `t ≠ 0`, whenever
`2n = k e²` with `k` squarefree (`exists_primitive`; for `n = 2`, `k = 1`). With `A = m² − n²`, `B = 2mn`, the factors
`m, n, m − n, m + n` are pairwise coprime with product twice a square, so `m ± n = c², d²` and the even one of `m, n` is
twice a square (`no_area_two`):
* `m` even: `c² + d² = 2m ≡ 0 mod 4`, against `c² ≡ d² ≡ 1 mod 8`;
* `n` even: `u = (c + d)/2`, `v = (c − d)/2` have `u² + v² = m`, `2uv = n` (`exists_halves`), so `uv` is a square, `u, v`
  are squares, and `u⁴ + v⁴ = m` is a square, against Fermat (`not_fermat_42`).

So every rational point of `y² = x³ − 4x` has finite order (`isOfFinAddOrder_curve_two`).
-/

set_option autoImplicit false

namespace RH.CongruentNumber

/-- An odd square is `1 mod 8`. -/
theorem sq_emod_eight {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h8 with h | h | h | h <;> rw [h] <;> norm_num

/-- Coprime positive integers whose product is a prime `p` times a square: one is `p` times a square, the other a square. -/
theorem sq_or_prime_sq {p x y s : ℤ} (hp : Prime p) (hp0 : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (hxy : IsCoprime x y) (h : x * y = p * s ^ 2) :
    (∃ a b, x = p * a ^ 2 ∧ y = b ^ 2) ∨ (∃ a b, x = a ^ 2 ∧ y = p * b ^ 2) := by
  rcases hp.dvd_or_dvd ⟨s ^ 2, h⟩ with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · have h' : x' * y = s ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_sq_of_mul (pos_of_mul_pos_right hx hp0.le) hy hxy.of_mul_left_right h'
    exact Or.inl ⟨a, b, by rw [ha], hb⟩
  · have h' : x * y' = s ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_sq_of_mul hx (pos_of_mul_pos_right hy hp0.le) hxy.of_mul_right_right h'
    exact Or.inr ⟨a, b, ha, by rw [hb]⟩

/-- **The half-sum and half-difference**: from `m + n = c²`, `m − n = d²` (`m + n` odd, coprime to `m − n`, `0 < n < m`),
coprime `u, v > 0` with `u² + v² = m` and `2uv = n`. -/
theorem exists_halves {m n c d : ℤ} (hn : 0 < n) (hnm : n < m) (hpar : (m + n) % 2 = 1)
    (hcs : IsCoprime (m + n) (m - n)) (hc : m + n = c ^ 2) (hd : m - n = d ^ 2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ IsCoprime u v ∧ u ^ 2 + v ^ 2 = m ∧ 2 * (u * v) = n := by
  set c' := |c|
  set d' := |d|
  have hc' : c' ^ 2 = m + n := by rw [sq_abs]; exact hc.symm
  have hd' : d' ^ 2 = m - n := by rw [sq_abs]; exact hd.symm
  have hc0 : 0 < c' := abs_pos.2 (by rintro rfl; simp at hc; linarith)
  have hd0 : 0 < d' := abs_pos.2 (by rintro rfl; simp at hd; linarith)
  have hdc : d' < c' := by rw [← sq_lt_sq₀ hd0.le hc0.le, hc', hd']; linarith
  have hco : c' % 2 = 1 := by rw [← sq_emod_two, hc']; exact hpar
  have hdo : d' % 2 = 1 := by rw [← sq_emod_two, hd']; omega
  have hcd : IsCoprime c' d' := by
    have : IsCoprime (c' ^ 2) (d' ^ 2) := by rw [hc', hd']; exact hcs
    exact (IsCoprime.pow_iff two_pos two_pos).1 this
  obtain ⟨u, hu⟩ : ∃ u, c' + d' = 2 * u := ⟨(c' + d') / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, c' - d' = 2 * v := ⟨(c' - d') / 2, by omega⟩
  have hcuv : c' = u + v := by linarith
  have hduv : d' = u - v := by linarith
  refine ⟨u, v, by linarith, by linarith, ?_, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hcd
    exact ⟨x + y, x - y, by linear_combination hxy - x * hcuv - y * hduv⟩
  · have e1 : 4 * (u ^ 2 + v ^ 2) = (c' + d') ^ 2 + (c' - d') ^ 2 := by rw [hu, hv]; ring
    have : 4 * (u ^ 2 + v ^ 2) = 4 * m := by rw [e1]; linear_combination 2 * hc' + 2 * hd'
    linarith
  · have e1 : 4 * (u * v) = (c' + d') * (c' - d') := by rw [hu, hv]; ring
    have : 4 * (u * v) = 2 * n := by rw [e1]; linear_combination hc' - hd'
    linarith

/-- **A rational right triangle of area `n` scales to a primitive one**: if `2n = k e²` with `k` squarefree and `e ≠ 0`,
there is a primitive integer right triangle `(A, B, C)` with `AB = k t²`, `t ≠ 0`. -/
theorem exists_primitive {n : ℚ} (h : IsCongruent n) {k e : ℤ} (hk : Squarefree k) (he : e ≠ 0)
    (hke : 2 * n = k * e ^ 2) :
    ∃ A B C t : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ IsCoprime A B ∧ A ^ 2 + B ^ 2 = C ^ 2 ∧ t ≠ 0 ∧
      A * B = k * t ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, habc, hab⟩ := h
  set D : ℤ := a.den * b.den * c.den with hDdef
  have hD : 0 < D := by positivity
  have hnum (q : ℚ) (j : ℤ) (hj : (q.den : ℤ) ∣ j) : ∃ Q : ℤ, (Q : ℚ) = q * j := by
    obtain ⟨i, rfl⟩ := hj
    refine ⟨q.num * i, ?_⟩
    push_cast
    rw [← Rat.mul_den_eq_num q]; ring
  obtain ⟨A, hA⟩ := hnum a D ⟨b.den * c.den, by rw [hDdef]; ring⟩
  obtain ⟨B, hB⟩ := hnum b D ⟨a.den * c.den, by rw [hDdef]; ring⟩
  obtain ⟨C, hC⟩ := hnum c D ⟨a.den * b.den, by rw [hDdef]; ring⟩
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hA0 : 0 < A := by
    have : (0 : ℚ) < A := by rw [hA]; positivity
    exact_mod_cast this
  have hB0 : 0 < B := by
    have : (0 : ℚ) < B := by rw [hB]; positivity
    exact_mod_cast this
  have hC0 : 0 < C := by
    have : (0 : ℚ) < C := by rw [hC]; positivity
    exact_mod_cast this
  have hpy : A ^ 2 + B ^ 2 = C ^ 2 := by
    have : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 = (C : ℚ) ^ 2 := by rw [hA, hB, hC]; linear_combination (D : ℚ) ^ 2 * habc
    exact_mod_cast this
  have harea : A * B = k * (e * D) ^ 2 := by
    have : (A : ℚ) * B = k * ((e : ℚ) * D) ^ 2 := by
      rw [hA, hB]; linear_combination (2 * (D : ℚ) ^ 2) * hab + (D : ℚ) ^ 2 * hke
    exact_mod_cast this
  obtain ⟨g, A₁, B₁, hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left B hA0.ne')
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hgC : (g : ℤ) ∣ C := by
    have : (g : ℤ) ^ 2 ∣ C ^ 2 := ⟨A₁ ^ 2 + B₁ ^ 2, by rw [← hpy]; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
  obtain ⟨C₁, rfl⟩ := hgC
  have hgD : (g : ℤ) ∣ e * D := dvd_of_sq_dvd_mul_sq hk hg'.ne' ⟨A₁ * B₁, by linear_combination -harea⟩
  obtain ⟨t, ht⟩ := hgD
  have hA₁ : 0 < A₁ := by nlinarith
  have hB₁ : 0 < B₁ := by nlinarith
  have hC₁ : 0 < C₁ := by nlinarith
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ht
    rcases mul_eq_zero.1 ht with h | h
    · exact he h
    · exact hD.ne' h
  refine ⟨A₁, B₁, C₁, t, hA₁, hB₁, hC₁, Int.isCoprime_iff_gcd_eq_one.mpr hcop, ?_, ht0, ?_⟩
  · have : (g : ℤ) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) = (g : ℤ) ^ 2 * C₁ ^ 2 := by linear_combination hpy
    exact mul_left_cancel₀ (pow_ne_zero 2 hg'.ne') this
  · have : (g : ℤ) ^ 2 * (A₁ * B₁) = (g : ℤ) ^ 2 * (k * t ^ 2) := by rw [ht] at harea; linear_combination harea
    exact mul_left_cancel₀ (pow_ne_zero 2 hg'.ne') this

/-- **No primitive integer right triangle has `AB` a nonzero square.** -/
theorem no_area_two : ∀ A B C s : ℤ, 0 < A → 0 < B → 0 < C → IsCoprime A B →
    A ^ 2 + B ^ 2 = C ^ 2 → s ≠ 0 → A * B = s ^ 2 → False := by
  intro A B C s hA hB hC hAB hpyth hs harea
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
    have : (2 : ℤ) ∣ s ^ 2 := ⟨(m ^ 2 - n ^ 2) * m * n, by rw [← harea, h1, h2]; ring⟩
    exact Int.prime_two.dvd_of_dvd_pow this
  have hprod : m * n * ((m - n) * (m + n)) = 2 * s₁ ^ 2 := by
    have : (m ^ 2 - n ^ 2) * (2 * m * n) = (2 * s₁) ^ 2 := by rw [← h1, ← h2]; exact harea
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
  have hco : ∀ x : ℤ, x ^ 2 = m + n → x % 2 = 1 := fun x hx => by rw [← sq_emod_two, hx]; exact hpar
  have hdo : ∀ x : ℤ, x ^ 2 = m - n → x % 2 = 1 := fun x hx => by rw [← sq_emod_two, hx]; omega
  rcases h5 with ⟨hme, hno⟩ | ⟨hmo, hne⟩
  · -- `m` even: `c² + d² = 2m ≡ 0 mod 4`
    obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
    have h' : m' * (n * ((m - n) * (m + n))) = s₁ ^ 2 :=
      mul_left_cancel₀ two_ne_zero (by rw [hm'] at hprod ⊢; linear_combination hprod)
    have hcm : IsCoprime m' (n * ((m - n) * (m + n))) := by
      have : IsCoprime m (n * ((m - n) * (m + n))) := hmn.mul_right (hc2.mul_right hc1)
      exact this.of_isCoprime_of_dvd_left ⟨2, by rw [hm']; ring⟩
    obtain ⟨-, ⟨y1, hy1⟩⟩ := sq_sq_of_mul (by linarith) (mul_pos hn (mul_pos hp1 hp2)) hcm h'
    obtain ⟨-, ⟨y2, hy2⟩⟩ := sq_sq_of_mul hn (mul_pos hp1 hp2) (hc4.mul_right hc3) hy1
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm hy2
    have e1 := sq_emod_eight (hco c hc.symm)
    have e2 := sq_emod_eight (hdo d hd.symm)
    omega
  · -- `n` even: `u⁴ + v⁴ = m`, a square
    obtain ⟨n', hn'⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    have h' : m * (n' * ((m - n) * (m + n))) = s₁ ^ 2 :=
      mul_left_cancel₀ two_ne_zero (by rw [hn'] at hprod ⊢; linear_combination hprod)
    have hn'0 : 0 < n' := by linarith
    have hcn : IsCoprime n' ((m - n) * (m + n)) :=
      (hc4.mul_right hc3).of_isCoprime_of_dvd_left ⟨2, by rw [hn']; ring⟩
    have hcm : IsCoprime m (n' * ((m - n) * (m + n))) := by
      have : IsCoprime m n' := hmn.symm.of_isCoprime_of_dvd_left ⟨2, by rw [hn']; ring⟩ |>.symm
      exact this.mul_right (hc2.mul_right hc1)
    obtain ⟨⟨a, ha⟩, ⟨y1, hy1⟩⟩ := sq_sq_of_mul hm (mul_pos hn'0 (mul_pos hp1 hp2)) hcm h'
    obtain ⟨⟨b, hb⟩, ⟨y2, hy2⟩⟩ := sq_sq_of_mul hn'0 (mul_pos hp1 hp2) hcn hy1
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm hy2
    obtain ⟨u, v, hu, hv, huv, hsum, hprd⟩ := exists_halves hn hnm hpar hcs hc hd
    have huvb : u * v = b ^ 2 := by linarith
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := sq_sq_of_mul hu hv huv huvb
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
    exact not_fermat_42 hx0 hy0 (c := a) (by rw [← ha, ← hsum, hx, hy]; ring)

/-- **`2` is not a congruent number.** -/
theorem not_isCongruent_two : ¬ IsCongruent 2 := by
  intro h
  obtain ⟨A, B, C, t, hA, hB, hC, hAB, hpy, ht, harea⟩ :=
    exists_primitive h (k := 1) (e := 2) squarefree_one two_ne_zero (by norm_num)
  exact no_area_two A B C t hA hB hC hAB hpy ht (by rw [harea, one_mul])

/-- **Every rational point of `y² = x³ − 4x` has finite order.** -/
theorem isOfFinAddOrder_curve_two (P : (curve 2).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra h
  exact not_isCongruent_two (isCongruent_of_not_isOfFinAddOrder (by norm_num) h)

end RH.CongruentNumber
