import Mathlib

/-!
# Congruent numbers, the curve `y² = x³ − n²x`, and Fermat's theorem that `1` is not congruent

`n` is congruent when it is the area of a right triangle with rational sides (`IsCongruent`). A point of `y² = x³ − n²x`
with `y ≠ 0` gives such a triangle, with sides `|(x² − n²)/y|`, `|2nx/y|`, `|(x² + n²)/y|` (`isCongruent_of_eq`); a point of
infinite order has `y ≠ 0`, since `y = 0` gives a point of order `2` (`isCongruent_of_not_isOfFinAddOrder`).

**Fermat**: `x⁴ − y⁴ = z²` has no solution in nonzero integers (`fermat_minus`), by descent on `|x|`. Take a coprime solution
(`coprime_reduction`); `(y², z, x²)` is a primitive Pythagorean triple. If `y` is odd, `y² = m² − n²`, `x² = m² + n²` give the
smaller solution `(m, n, xy)`. If `y` is even, `y² = 2mn` splits `m, n` into a square and twice a square (`even_split`), so
`x² = P⁴ + 4Q⁴`, and a second triple gives `P² = e⁴ − f⁴` with `|e| < x` (`descent_step`).

So `1` is not congruent (`not_isCongruent_one`): a triangle of area `1` gives `c⁴ − 16 = (a² − b²)²`, that is
`p⁴ − (2q)⁴ = r²` for `c = p/q`. Hence every rational point of `y² = x³ − x` has finite order (`isOfFinAddOrder_curve_one`).
-/

set_option autoImplicit false

namespace RH.CongruentNumber

/-- `n` is a congruent number: the area of a right triangle with rational sides. -/
def IsCongruent (n : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- The congruent number curve `y² = x³ − n²x`. -/
def curve (n : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -n ^ 2, 0⟩

/-! ## 1. Points and triangles -/

/-- A rational point of `y² = x³ − n²x` with `y ≠ 0` gives a right triangle of area `n`. -/
theorem isCongruent_of_eq {n x y : ℚ} (hn : 0 < n) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    IsCongruent n := by
  have hy2 : 0 < y ^ 2 := by positivity
  have hx : x ≠ 0 := by rintro rfl; apply hy; simpa using h
  have hxn : x ^ 2 - n ^ 2 ≠ 0 := by
    intro h0
    have : y ^ 2 = x * (x ^ 2 - n ^ 2) := by rw [h]; ring
    rw [h0, mul_zero] at this
    exact hy (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  refine ⟨|(x ^ 2 - n ^ 2) / y|, |2 * n * x / y|, |(x ^ 2 + n ^ 2) / y|, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_pos.2 (div_ne_zero hxn hy)
  · exact abs_pos.2 (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn.ne') hx) hy)
  · exact abs_pos.2 (div_ne_zero (by positivity) hy)
  · rw [sq_abs, sq_abs, sq_abs]
    field_simp
    ring
  · rw [← abs_mul, div_mul_div_comm]
    have e : (x ^ 2 - n ^ 2) * (2 * n * x) = 2 * n * y ^ 2 := by rw [h]; ring
    rw [e, show y * y = y ^ 2 by ring, mul_div_assoc, div_self hy2.ne', mul_one, abs_of_pos (by positivity)]
    ring

/-- A point of infinite order on `y² = x³ − n²x` gives a right triangle of area `n`. -/
theorem isCongruent_of_not_isOfFinAddOrder {n : ℚ} (hn : 0 < n) {P : (curve n).toAffine.Point}
    (hP : ¬IsOfFinAddOrder P) : IsCongruent n := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact absurd (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨1, one_pos, by rw [one_nsmul]; rfl⟩) hP
  · by_cases hy : y = 0
    · subst hy
      refine absurd (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, ?_⟩) hP
      have hneg : -(WeierstrassCurve.Affine.Point.some x 0 hxy) = WeierstrassCurve.Affine.Point.some x 0 hxy := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        congr 1
        simp [WeierstrassCurve.Affine.negY, curve]
      rw [two_nsmul]
      nth_rewrite 2 [← hneg]
      exact add_neg_cancel _
    · have := hxy.1
      rw [WeierstrassCurve.Affine.equation_iff] at this
      simp only [curve] at this
      exact isCongruent_of_eq (x := x) hn hy (by linear_combination this)

/-! ## 2. Fermat: `x⁴ − y⁴ = z²` has no solution in nonzero integers -/

theorem isCoprime_sq_two {P : ℤ} (hP : P % 2 = 1) : IsCoprime (P ^ 2) 2 := by
  obtain ⟨k, hk⟩ : ∃ k, P = 2 * k + 1 := ⟨P / 2, by omega⟩
  exact ⟨1, -(2 * k ^ 2 + 2 * k), by rw [hk]; ring⟩

theorem odd_sq_of_odd {a : ℤ} (h : a % 2 = 1) : a ^ 2 % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  ring_nf; omega

theorem odd_of_odd_sq {a : ℤ} (h : a ^ 2 % 2 = 1) : a % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one a with h0 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    ring_nf at h; omega
  · exact h1

/-- From `x² = P⁴ + 4Q⁴` (`P` odd, prime to `Q`, `Q ≠ 0`, `x > 0`), a solution of `e⁴ − f⁴ = P²` with `|e| < x`. -/
theorem descent_step {x P Q : ℤ} (hx : 0 < x) (hP : P % 2 = 1) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (h : x ^ 2 = P ^ 4 + 4 * Q ^ 4) :
    ∃ e f : ℤ, e ≠ 0 ∧ f ≠ 0 ∧ e ^ 4 - f ^ 4 = P ^ 2 ∧ e.natAbs < x.natAbs := by
  have ht : PythagoreanTriple (P ^ 2) (2 * Q ^ 2) x := by
    delta PythagoreanTriple; linear_combination -h
  have hcop : Int.gcd (P ^ 2) (2 * Q ^ 2) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ((isCoprime_sq_two hP).mul_right hPQ.pow)
  obtain ⟨r, s, h1, h2, h3, h4, -, h6⟩ := ht.coprime_classification' hcop (odd_sq_of_odd hP) hx
  have hrs : Q ^ 2 = r * s := by linarith
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hr : 0 < r := by
    rcases h6.lt_or_eq with h | h
    · exact h
    · rw [← h] at hrs; simp at hrs; exact absurd hrs hQ
  have hs : 0 < s := by
    by_contra hs; push Not at hs
    nlinarith
  obtain ⟨e, he⟩ := Int.sq_of_gcd_eq_one h4 hrs.symm
  have he' : r = e ^ 2 := by
    rcases he with he | he
    · exact he
    · nlinarith [sq_nonneg e]
  rw [mul_comm] at hrs
  obtain ⟨f, hf⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact h4) hrs.symm
  have hf' : s = f ^ 2 := by
    rcases hf with hf | hf
    · exact hf
    · nlinarith [sq_nonneg f]
  refine ⟨e, f, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp at he'; omega
  · rintro rfl; simp at hf'; omega
  · rw [h1, he', hf']; ring
  · apply Int.ofNat_lt.mp
    rw [← Int.eq_natAbs_of_nonneg hx.le]
    calc (e.natAbs : ℤ) ≤ e ^ 2 := Int.natAbs_le_self_sq e
      _ = r := he'.symm
      _ ≤ r ^ 2 := Int.le_self_sq r
      _ < r ^ 2 + s ^ 2 := by nlinarith
      _ = x := h3.symm

/-- A solution has a solution with `x > 0` and `x, y` coprime, and no larger `|x|`. -/
theorem coprime_reduction {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 ∧ IsCoprime x' y' ∧
      x'.natAbs ≤ x.natAbs ∧ 0 < x' := by
  have hgpos : 0 < x.gcd y := Int.gcd_pos_of_ne_zero_left y hx
  have hcop0 := Int.gcd_div_gcd_div_gcd hgpos
  obtain ⟨x1, hx1⟩ := Int.gcd_dvd_left x y
  obtain ⟨y1, hy1⟩ := Int.gcd_dvd_right x y
  generalize hG : ((x.gcd y : ℕ) : ℤ) = g at hx1 hy1 hcop0
  have hg0 : 0 < g := by rw [← hG]; exact_mod_cast hgpos
  have hgne : g ≠ 0 := hg0.ne'
  subst hx1 hy1
  have hg4 : g ^ 4 ∣ z ^ 2 := ⟨x1 ^ 4 - y1 ^ 4, by rw [← h]; ring⟩
  have hg2 : g ^ 2 ∣ z := by
    rw [show g ^ 4 = (g ^ 2) ^ 2 by ring] at hg4
    exact (Int.pow_dvd_pow_iff two_ne_zero).1 hg4
  obtain ⟨z1, rfl⟩ := hg2
  have hx1' : x1 ≠ 0 := by rintro rfl; simp at hx
  have hy1' : y1 ≠ 0 := by rintro rfl; simp at hy
  have hz1' : z1 ≠ 0 := by rintro rfl; simp at hz
  have h1 : x1 ^ 4 - y1 ^ 4 = z1 ^ 2 := by
    have : g ^ 4 * (x1 ^ 4 - y1 ^ 4) = g ^ 4 * z1 ^ 2 := by linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 4 hgne) this
  have hcop : IsCoprime x1 y1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    rwa [Int.mul_ediv_cancel_left _ hgne, Int.mul_ediv_cancel_left _ hgne] at hcop0
  have hle : x1.natAbs ≤ (g * x1).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨|x1|, y1, z1, abs_ne_zero.2 hx1', hy1', hz1', by rw [Even.pow_abs (by decide)]; exact h1,
    ?_, by rwa [Int.natAbs_abs], abs_pos.2 hx1'⟩
  rcases abs_choice x1 with ha | ha <;> rw [ha]
  · exact hcop
  · exact hcop.neg_left

/-- In the even case: `mn = 2w²`, `m, n > 0` coprime, `m` even, `n` odd give `m = 2a²`, `n = b²`. -/
theorem even_split {m n w : ℤ} (hm : 0 < m) (hn : 0 < n) (hmn : IsCoprime m n) (hme : m % 2 = 0)
    (hno : n % 2 = 1) (hw : m * n = 2 * w ^ 2) :
    ∃ a b : ℤ, m = 2 * a ^ 2 ∧ n = b ^ 2 ∧ a ≠ 0 ∧ b % 2 = 1 ∧ IsCoprime b a := by
  obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
  have hm' : 0 < m' := by omega
  have hw' : m' * n = w ^ 2 := by linarith
  have hc : IsCoprime m' n := hmn.of_mul_left_right
  obtain ⟨a, ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) hw'
  have ha' : m' = a ^ 2 := by rcases ha with ha | ha; exact ha; nlinarith [sq_nonneg a]
  rw [mul_comm] at hw'
  obtain ⟨b, hb⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc.symm) hw'
  have hb' : n = b ^ 2 := by rcases hb with hb | hb; exact hb; nlinarith [sq_nonneg b]
  refine ⟨a, b, by rw [ha'], hb', ?_, ?_, ?_⟩
  · rintro rfl; simp at ha'; omega
  · exact odd_of_odd_sq (hb' ▸ hno)
  · have : IsCoprime (b ^ 2) (a ^ 2) := by rw [← hb', ← ha']; exact hc.symm
    exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).1 this

/-- **Fermat: `x⁴ − y⁴ = z²` has no solution in nonzero integers**, by descent on `|x|`. -/
theorem fermat_minus (N : ℕ) : ∀ x y z : ℤ, x.natAbs = N → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ^ 4 - y ^ 4 = z ^ 2 → False := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x0 y0 z0 hN hx0 hy0 hz0 h0
  obtain ⟨x, y, z, hx, hy, hz, h, hcop, hle, hxpos⟩ := coprime_reduction hx0 hy0 hz0 h0
  have hlt {a : ℤ} (ha : a.natAbs < x.natAbs) : a.natAbs < N := by omega
  have hyz : IsCoprime (y ^ 2) z := by
    have h1 : IsCoprime (y ^ 4) (x ^ 4) := (hcop.symm).pow
    have h2 : IsCoprime (y ^ 4) (z ^ 2) := by
      rw [← h, show x ^ 4 - y ^ 4 = x ^ 4 + y ^ 4 * (-1) by ring]
      exact h1.add_mul_left_right (-1)
    exact ((IsCoprime.pow_iff (by norm_num : 0 < 4) (by norm_num : 0 < 2)).1 h2).pow_left
  rcases Int.emod_two_eq_zero_or_one y with hye | hyo
  · have hxo : x % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one x with hxe | hxo
      · exfalso
        have h2x : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hxe
        have h2y : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hye
        exact absurd (hcop.isUnit_of_dvd' h2x h2y) (by norm_num [Int.isUnit_iff])
      · exact hxo
    have hzo : z % 2 = 1 := by
      apply odd_of_odd_sq
      rw [← h]
      obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, y = 2 * j := ⟨y / 2, by omega⟩
      ring_nf; omega
    have ht : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
      delta PythagoreanTriple; linear_combination -h
    obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ :=
      ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hyz.symm) hzo (by positivity)
    obtain ⟨w, rfl⟩ : ∃ w, y = 2 * w := ⟨y / 2, by omega⟩
    have hmn : m * n = 2 * w ^ 2 := by linarith
    have hy2 : 0 < (2 * w) ^ 2 := by positivity
    have hm : 0 < m := by
      rcases h6.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h2; linarith
    have hn : 0 < n := by
      by_contra hn; push Not at hn; nlinarith
    have hcmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr h4
    rcases h5 with ⟨hme, hno⟩ | ⟨hmo, hne⟩
    · obtain ⟨a, b, rfl, rfl, ha, hb, hba⟩ := even_split hm hn hcmn hme hno hmn
      obtain ⟨e, f, he, hf, hef, hex⟩ := descent_step hxpos hb hba ha (by rw [h3]; ring)
      exact ih _ (hlt hex) e f b rfl he hf (by rintro rfl; simp at hn) hef
    · obtain ⟨a, b, rfl, rfl, ha, hb, hba⟩ :=
        even_split hn hm hcmn.symm hne hmo (by rw [mul_comm]; exact hmn)
      obtain ⟨e, f, he, hf, hef, hex⟩ := descent_step hxpos hb hba ha (by rw [h3]; ring)
      exact ih _ (hlt hex) e f b rfl he hf (by rintro rfl; simp at hm) hef
  · have ht : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
      delta PythagoreanTriple; linear_combination -h
    obtain ⟨m, n, h1, h2, h3, h4, -, h6⟩ :=
      ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hyz) (odd_sq_of_odd hyo) (by positivity)
    have hn : n ≠ 0 := by rintro rfl; simp at h2; exact hz h2
    have hm : m ≠ 0 := by
      rintro rfl
      have : y ^ 2 = -n ^ 2 := by rw [h1]; ring
      have : y ^ 2 ≤ 0 := by rw [this]; exact neg_nonpos.2 (sq_nonneg n)
      exact hy (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg y)))
    have hmx : m.natAbs < x.natAbs := by
      rw [Int.natAbs_lt_iff_sq_lt]
      have : 0 < n ^ 2 := by positivity
      nlinarith
    exact ih _ (hlt hmx) m n (x * y) rfl hm hn (mul_ne_zero hx hy) (by
      have : m ^ 4 - n ^ 4 = (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) := by ring
      rw [this, ← h1, ← h3]; ring)

/-! ## 3. `1` is not congruent -/

/-- A rational whose square is an integer is an integer. -/
theorem exists_int_of_sq_int {r : ℚ} {k : ℤ} (h : r ^ 2 = k) : ∃ m : ℤ, (m : ℚ) = r := by
  have hint : IsIntegral ℤ r := ⟨Polynomial.X ^ 2 - Polynomial.C k, Polynomial.monic_X_pow_sub_C _ two_ne_zero,
    by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, h]; simp⟩
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨m, by simpa using hm⟩

/-- **`1` is not a congruent number** (Fermat). -/
theorem not_isCongruent_one : ¬ IsCongruent 1 := by
  rintro ⟨a, b, c, ha, hb, hc, habc, hab⟩
  have hab2 : a * b = 2 := by linarith
  have hkey : c ^ 4 - 16 = (a ^ 2 - b ^ 2) ^ 2 := by
    have : c ^ 4 = (a ^ 2 + b ^ 2) ^ 2 := by rw [habc]; ring
    rw [this]
    nlinarith [hab2]
  have hab' : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h0
    have hab_eq : a = b := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
    subst hab_eq
    have h2 : a ^ 2 = 2 := by nlinarith
    exact irrational_sqrt_two ⟨a, by
      rw [← Real.sqrt_sq (by exact_mod_cast ha.le : (0 : ℝ) ≤ a)]
      congr 1
      exact_mod_cast h2⟩
  set p := c.num
  set q := (c.den : ℤ)
  have hq : (q : ℚ) ≠ 0 := by simp [q]
  have hcpq : c = p / q := by simp [p, q, Rat.num_div_den]
  set r : ℚ := (q : ℚ) ^ 2 * (a ^ 2 - b ^ 2)
  have hr2 : r ^ 2 = ((p ^ 4 - (2 * q) ^ 4 : ℤ) : ℚ) := by
    have : (a ^ 2 - b ^ 2) ^ 2 = (p / q : ℚ) ^ 4 - 16 := by rw [← hcpq, hkey]
    simp only [r]
    rw [mul_pow, this]
    push_cast
    field_simp
    ring
  obtain ⟨z, hz⟩ := exists_int_of_sq_int hr2
  have hp0 : p ≠ 0 := by
    intro h0; rw [hcpq, h0] at hc; simp at hc
  have hq0 : 2 * q ≠ 0 := by
    have : q ≠ 0 := by exact_mod_cast hq
    omega
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp only [Int.cast_zero, r] at hz
    exact (mul_ne_zero (pow_ne_zero 2 hq) hab') hz.symm
  refine fermat_minus p.natAbs p (2 * q) z rfl hp0 hq0 hz0 ?_
  have : ((z ^ 2 : ℤ) : ℚ) = ((p ^ 4 - (2 * q) ^ 4 : ℤ) : ℚ) := by rw [Int.cast_pow, hz]; exact hr2
  exact_mod_cast this.symm

/-- **Every rational point of `y² = x³ − x` has finite order.** -/
theorem isOfFinAddOrder_curve_one (P : (curve 1).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra h
  exact not_isCongruent_one (isCongruent_of_not_isOfFinAddOrder one_pos h)

end RH.CongruentNumber
