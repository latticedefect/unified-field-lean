import Vendor.Whole.Dec25.CongruentNumbers.Triangle

/-!
# `3` is not a congruent number

A rational right triangle of area `3` scales to a primitive integer triangle `(A, B, C)` with `AB = 6s²`, `s ≠ 0`
(`dvd_of_sq_dvd_mul_sq`: `g² ∣ 6L²` gives `g ∣ L`, since `6` is squarefree). There is none (`no_area_three`), by descent on
the hypotenuse, in the manner of Fermat and Genocchi. Write `A = m² − n²`, `B = 2mn`; then `mn(m − n)(m + n) = 3s²` with the
four factors pairwise coprime, so one of them is three times a square and the others are squares (`sq_or_three_sq`):
* `3 ∣ m` or `3 ∣ m + n`: a sum of two squares divisible by `3`, so both are, against `gcd(m, n) = 1`;
* `3 ∣ m − n`: with `m = a²`, `n = b²`, `a ± b` are `3e², f²` or `e², 3f²`, and `2(a² + b²) = 9e⁴ + f⁴` is impossible mod `3`
  (`case_D`);
* `3 ∣ n`: `m = a²`, `n = 3b²`, `m ± n = c², d²`, and `((c + d)/2, (c − d)/2, |a|)` is a primitive triangle with area
  `3(b/2)²` and smaller hypotenuse (`case_B`).

So every rational point of `y² = x³ − 9x` has finite order (`isOfFinAddOrder_curve_three`).
-/

set_option autoImplicit false

namespace RH.CongruentNumber

/-- Coprime positive integers whose product is a square are squares. -/
theorem sq_sq_of_mul {x y s : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y) (h : x * y = s ^ 2) :
    (∃ a, x = a ^ 2) ∧ ∃ b, y = b ^ 2 := by
  obtain ⟨a, ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hxy) h
  obtain ⟨b, hb⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hxy.symm) (by rw [mul_comm]; exact h)
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
  · rcases ha with ha | ha; exact ha; nlinarith [sq_nonneg a]
  · rcases hb with hb | hb; exact hb; nlinarith [sq_nonneg b]

/-- Coprime positive integers whose product is three times a square: one is three times a square, the other a square. -/
theorem sq_or_three_sq {x y s : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y) (h : x * y = 3 * s ^ 2) :
    (∃ a b, x = 3 * a ^ 2 ∧ y = b ^ 2) ∨ (∃ a b, x = a ^ 2 ∧ y = 3 * b ^ 2) := by
  rcases Int.prime_three.dvd_or_dvd ⟨s ^ 2, h⟩ with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · have h' : x' * y = s ^ 2 := by linarith
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_sq_of_mul (by linarith) hy hxy.of_mul_left_right h'
    exact Or.inl ⟨a, b, by rw [ha], hb⟩
  · have h' : x * y' = s ^ 2 := by linarith
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_sq_of_mul hx (by linarith) hxy.of_mul_right_right h'
    exact Or.inr ⟨a, b, ha, by rw [hb]⟩

/-- `3 ∣ x² + y²` forces `3 ∣ x` and `3 ∣ y`. -/
theorem three_dvd_of_sq_add_sq {x y : ℤ} (h : (3 : ℤ) ∣ x ^ 2 + y ^ 2) : (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  have key : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have h' : ((x : ZMod 3)) ^ 2 + ((y : ZMod 3)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2) 3).2 h
    push_cast at this; exact this
  obtain ⟨hx, hy⟩ := key _ _ h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx, (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).1 hy⟩

/-- `2c² ≡ f⁴ mod 3` forces `3 ∣ f`. -/
theorem three_dvd_of_two_sq_eq {c f g : ℤ} (h : 2 * c ^ 2 = 9 * g + f ^ 4) : (3 : ℤ) ∣ f := by
  have key : ∀ a b : ZMod 3, 2 * a ^ 2 = b ^ 4 → b = 0 := by decide
  have h' : 2 * ((c : ZMod 3)) ^ 2 = ((f : ZMod 3)) ^ 4 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    rw [show (9 : ZMod 3) = 0 by decide, zero_mul, zero_add] at this
    exact this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd f 3).1 (key _ _ h')

theorem coprime_add_sub {m n : ℤ} (h : IsCoprime m n) (hpar : (m + n) % 2 = 1) :
    IsCoprime (m + n) (m - n) := by
  have h1 : IsCoprime (m + n) m := by
    have := h.symm.add_mul_left_left 1
    rwa [mul_one, add_comm] at this
  have h2 : IsCoprime (m + n) 2 := by
    obtain ⟨k, hk⟩ : ∃ k, m + n = 2 * k + 1 := ⟨(m + n) / 2, by omega⟩
    exact ⟨1, -k, by rw [hk]; ring⟩
  have h3 : IsCoprime (m + n) (2 * m) := h2.mul_right h1
  have := h3.add_mul_left_right (-1)
  rwa [show 2 * m + (m + n) * -1 = m - n by ring] at this

theorem not_three_dvd_both {m n : ℤ} (h : IsCoprime m n) (hm : (3 : ℤ) ∣ m) (hn : (3 : ℤ) ∣ n) : False :=
  absurd (h.isUnit_of_dvd' hm hn) (by norm_num [Int.isUnit_iff])

theorem sq_emod_two (a : ℤ) : (a ^ 2) % 2 = a % 2 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    ring_nf; omega
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    ring_nf; omega

/-- Case `m − n = 3d²`, `m = a²`, `n = b²`, `m + n = c²` is impossible mod `3`. -/
theorem case_D {a b c d : ℤ} (hab : IsCoprime a b) (hb : 0 < b) (hba : b < a)
    (hpar : (a + b) % 2 = 1) (hc : a ^ 2 + b ^ 2 = c ^ 2) (hd : a ^ 2 - b ^ 2 = 3 * d ^ 2) : False := by
  have hcs := coprime_add_sub hab hpar
  have hprod : (a + b) * (a - b) = 3 * d ^ 2 := by linear_combination hd
  rcases sq_or_three_sq (by linarith) (by linarith) hcs hprod with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
  · have h2 : 2 * c ^ 2 = 9 * e ^ 4 + f ^ 4 := by
      have : 2 * c ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 := by linear_combination -2 * hc
      rw [this, he, hf]; ring
    have h3f : (3 : ℤ) ∣ f := three_dvd_of_two_sq_eq h2
    have h3f' : (3 : ℤ) ∣ a - b := by rw [hf]; exact dvd_pow h3f two_ne_zero
    exact absurd (hcs.isUnit_of_dvd' ⟨e ^ 2, he⟩ h3f') (by norm_num [Int.isUnit_iff])
  · have h2 : 2 * c ^ 2 = 9 * f ^ 4 + e ^ 4 := by
      have : 2 * c ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 := by linear_combination -2 * hc
      rw [this, he, hf]; ring
    have h3e : (3 : ℤ) ∣ e := three_dvd_of_two_sq_eq h2
    have h3e' : (3 : ℤ) ∣ a + b := by rw [he]; exact dvd_pow h3e two_ne_zero
    exact absurd (hcs.isUnit_of_dvd' h3e' ⟨f ^ 2, hf⟩) (by norm_num [Int.isUnit_iff])

/-- The descent step: from `m = a²`, `n = 3b²`, `m + n = c²`, `m − n = d²`, a primitive triangle `(u, v, |a|)` with
`uv = 6b'²`, `b' ≠ 0`, and `|a| < m² + n²`. -/
theorem case_B {m n a b c d : ℤ} (hn : 0 < n) (hnm : n < m) (hpar : (m + n) % 2 = 1)
    (hcs : IsCoprime (m + n) (m - n)) (hma : m = a ^ 2) (hnb : n = 3 * b ^ 2) (hc : m + n = c ^ 2)
    (hd : m - n = d ^ 2) :
    ∃ u v a' s' : ℤ, 0 < u ∧ 0 < v ∧ 0 < a' ∧ IsCoprime u v ∧ u ^ 2 + v ^ 2 = a' ^ 2 ∧ s' ≠ 0 ∧
      u * v = 6 * s' ^ 2 ∧ a'.natAbs < (m ^ 2 + n ^ 2).natAbs := by
  have hm : 0 < m := by linarith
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
  have huv2 : u ^ 2 + v ^ 2 = a ^ 2 := by
    have : 4 * (u ^ 2 + v ^ 2) = 4 * m := by
      have e1 : 4 * (u ^ 2 + v ^ 2) = (c' + d') ^ 2 + (c' - d') ^ 2 := by rw [hu, hv]; ring
      rw [e1]; linear_combination 2 * hc' + 2 * hd'
    rw [← hma]; linarith
  have h2uv : 2 * (u * v) = 3 * b ^ 2 := by
    have : 4 * (u * v) = 6 * b ^ 2 := by
      have e1 : 4 * (u * v) = (c' + d') * (c' - d') := by rw [hu, hv]; ring
      rw [e1]; linear_combination hc' - hd' + 2 * hnb
    linarith
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := by
    have : (b ^ 2) % 2 = 0 := by omega
    rw [sq_emod_two] at this
    exact ⟨b / 2, by omega⟩
  have huv6 : u * v = 6 * b' ^ 2 := by linarith
  refine ⟨u, v, |a|, b', by linarith, by linarith, abs_pos.2 (by rintro rfl; simp at hma; linarith), ?_,
    by rw [sq_abs]; exact huv2, by rintro rfl; simp at hnb; linarith, huv6, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hcd
    exact ⟨x + y, x - y, by linear_combination hxy - x * hcuv - y * hduv⟩
  · apply Int.ofNat_lt.mp
    rw [Int.natAbs_abs, Int.natAbs_of_nonneg (by positivity : (0 : ℤ) ≤ m ^ 2 + n ^ 2)]
    calc (a.natAbs : ℤ) ≤ a ^ 2 := Int.natAbs_le_self_sq a
      _ = m := hma.symm
      _ ≤ m ^ 2 := Int.le_self_sq m
      _ < m ^ 2 + n ^ 2 := by nlinarith

/-- **No primitive integer right triangle has area `3s²`**, `s ≠ 0`: descent on the hypotenuse. -/
theorem no_area_three (N : ℕ) : ∀ A B C s : ℤ, C.natAbs = N → 0 < A → 0 < B → 0 < C → IsCoprime A B →
    A ^ 2 + B ^ 2 = C ^ 2 → s ≠ 0 → A * B = 6 * s ^ 2 → False := by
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
  have hprod : m * (n * ((m - n) * (m + n))) = 3 * s ^ 2 := by
    have : (m ^ 2 - n ^ 2) * (2 * m * n) = 6 * s ^ 2 := by rw [← h1, ← h2]; exact harea
    have h2' : 2 * (m * (n * ((m - n) * (m + n)))) = 2 * (3 * s ^ 2) := by linear_combination this
    exact mul_left_cancel₀ two_ne_zero h2'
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
  rcases sq_or_three_sq hm (by positivity) (hmn.mul_right (hc2.mul_right hc1)) hprod with
    ⟨a, y1, hma, hy1⟩ | ⟨a, y1, hma, hy1⟩
  · obtain ⟨⟨b, hnb⟩, ⟨e, he⟩⟩ := sq_sq_of_mul hn (by positivity) (hc4.mul_right hc3) hy1
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm he
    have h3 : (3 : ℤ) ∣ c ^ 2 + d ^ 2 := ⟨2 * a ^ 2, by linear_combination -hc - hd + 2 * hma⟩
    obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ := three_dvd_of_sq_add_sq h3
    have h3n : (3 : ℤ) ∣ n := by
      have : 2 * n = 3 * (3 * (c' ^ 2 - d' ^ 2)) := by linear_combination hc - hd
      exact (Int.prime_three.dvd_or_dvd ⟨3 * (c' ^ 2 - d' ^ 2), this⟩).resolve_left (by norm_num)
    exact not_three_dvd_both hmn ⟨a ^ 2, hma⟩ h3n
  · rcases sq_or_three_sq hn (by positivity) (hc4.mul_right hc3) hy1 with ⟨b, e, hnb, he⟩ | ⟨b, e, hnb, he⟩
    · obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm he
      obtain ⟨u, v, a', s', hu, hv, ha', huv, hpy, hs', har, hlt⟩ := case_B hn hnm hpar hcs hma hnb hc hd
      rw [← h3, hN] at hlt
      exact ih _ hlt u v a' s' rfl hu hv ha' huv hpy hs' har
    · rcases sq_or_three_sq hp1 hp2 hcs.symm he with ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩
      · have hab : IsCoprime |a| |b| := by
          have : IsCoprime (a ^ 2) (b ^ 2) := by rw [← hma, ← hnb]; exact hmn
          have h' := (IsCoprime.pow_iff two_pos two_pos).1 this
          exact h'.abs_left.abs_right
        have ha0 : 0 < |a| := abs_pos.2 (by rintro rfl; simp at hma; linarith)
        have hb0 : 0 < |b| := abs_pos.2 (by rintro rfl; simp at hnb; linarith)
        have hab' : |b| < |a| := by
          rw [← sq_lt_sq₀ hb0.le ha0.le, sq_abs, sq_abs]; rw [← hma, ← hnb]; exact hnm
        have hpar' : (|a| + |b|) % 2 = 1 := by
          have h1' : (|a| ^ 2 + |b| ^ 2) % 2 = 1 := by rw [sq_abs, sq_abs, ← hma, ← hnb]; exact hpar
          have e1 := sq_emod_two |a|
          have e2 := sq_emod_two |b|
          omega
        exact case_D (c := c) (d := d) hab hb0 hab' hpar' (by rw [sq_abs, sq_abs, ← hma, ← hnb]; exact hc)
          (by rw [sq_abs, sq_abs, ← hma, ← hnb]; exact hd)
      · have h3 : (3 : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨c ^ 2, by rw [← hma, ← hnb, hc]⟩
        obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := three_dvd_of_sq_add_sq h3
        exact not_three_dvd_both hmn ⟨3 * a' ^ 2, by rw [hma]; ring⟩ ⟨3 * b' ^ 2, by rw [hnb]; ring⟩

/-- `g² ∣ k L²` with `k` squarefree gives `g ∣ L`. -/
theorem dvd_of_sq_dvd_mul_sq {g L k : ℤ} (hk : Squarefree k) (hg : g ≠ 0) (h : g ^ 2 ∣ k * L ^ 2) : g ∣ L := by
  obtain ⟨d, g', L', hd, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left L hg)
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h' : g' ^ 2 ∣ k * L' ^ 2 := by
    obtain ⟨e, he⟩ := h
    refine ⟨e, ?_⟩
    have : (d : ℤ) ^ 2 * (k * L' ^ 2) = (d : ℤ) ^ 2 * (g' ^ 2 * e) := by linear_combination he
    exact mul_left_cancel₀ (pow_ne_zero 2 hd') this
  have hc : IsCoprime (g' ^ 2) (L' ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow
  have h2 : g' * g' ∣ k := by rw [← sq]; exact hc.dvd_of_dvd_mul_right h'
  rcases Int.isUnit_iff.1 (hk g' h2) with rfl | rfl
  · exact ⟨L', by ring⟩
  · exact ⟨-L', by ring⟩

/-- **`3` is not a congruent number.** -/
theorem not_isCongruent_three : ¬ IsCongruent 3 := by
  rintro ⟨a, b, c, ha, hb, hc, habc, hab⟩
  set D : ℤ := a.den * b.den * c.den with hDdef
  have hD : 0 < D := by positivity
  have hnum (q : ℚ) (k : ℤ) (hk : (q.den : ℤ) ∣ k) : ∃ Q : ℤ, (Q : ℚ) = q * k := by
    obtain ⟨j, rfl⟩ := hk
    refine ⟨q.num * j, ?_⟩
    push_cast
    rw [← Rat.mul_den_eq_num q]; ring
  obtain ⟨A, hA⟩ := hnum a D ⟨b.den * c.den, by rw [hDdef]; ring⟩
  obtain ⟨B, hB⟩ := hnum b D ⟨a.den * c.den, by rw [hDdef]; ring⟩
  obtain ⟨C, hC⟩ := hnum c D ⟨a.den * b.den, by rw [hDdef]; ring⟩
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hA0 : 0 < A := by have : (0 : ℚ) < A := by rw [hA]; positivity
                         exact_mod_cast this
  have hB0 : 0 < B := by have : (0 : ℚ) < B := by rw [hB]; positivity
                         exact_mod_cast this
  have hC0 : 0 < C := by have : (0 : ℚ) < C := by rw [hC]; positivity
                         exact_mod_cast this
  have hpy : A ^ 2 + B ^ 2 = C ^ 2 := by
    have : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 = (C : ℚ) ^ 2 := by rw [hA, hB, hC]; linear_combination (D : ℚ) ^ 2 * habc
    exact_mod_cast this
  have harea : A * B = 6 * D ^ 2 := by
    have : (A : ℚ) * B = 6 * (D : ℚ) ^ 2 := by rw [hA, hB]; linear_combination (2 * (D : ℚ) ^ 2) * hab
    exact_mod_cast this
  obtain ⟨g, A₁, B₁, hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left B hA0.ne')
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hgC : (g : ℤ) ∣ C := by
    have : (g : ℤ) ^ 2 ∣ C ^ 2 := ⟨A₁ ^ 2 + B₁ ^ 2, by rw [← hpy]; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
  obtain ⟨C₁, rfl⟩ := hgC
  have hgD : (g : ℤ) ∣ D := by
    have h6 : Squarefree (6 : ℤ) := by
      have h : Squarefree (6 : ℕ) := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num]
        exact (Nat.squarefree_mul_iff).2
          ⟨by norm_num, Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
      have := (Int.squarefree_natCast (n := 6)).2 h
      simpa using this
    refine dvd_of_sq_dvd_mul_sq (k := 6) h6 hg'.ne' ⟨A₁ * B₁, ?_⟩
    linear_combination -harea
  obtain ⟨t, ht⟩ := hgD
  have hA₁ : 0 < A₁ := by nlinarith
  have hB₁ : 0 < B₁ := by nlinarith
  have hC₁ : 0 < C₁ := by nlinarith
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
  refine no_area_three C₁.natAbs A₁ B₁ C₁ t rfl hA₁ hB₁ hC₁ (Int.isCoprime_iff_gcd_eq_one.mpr hcop) ?_ ht0 ?_
  · have : (g : ℤ) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) = (g : ℤ) ^ 2 * C₁ ^ 2 := by linear_combination hpy
    exact mul_left_cancel₀ (pow_ne_zero 2 hg'.ne') this
  · have : (g : ℤ) ^ 2 * (A₁ * B₁) = (g : ℤ) ^ 2 * (6 * t ^ 2) := by rw [ht] at harea; linear_combination harea
    exact mul_left_cancel₀ (pow_ne_zero 2 hg'.ne') this

/-- **Every rational point of `y² = x³ − 9x` has finite order.** -/
theorem isOfFinAddOrder_curve_three (P : (curve 3).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra h
  exact not_isCongruent_three (isCongruent_of_not_isOfFinAddOrder (by norm_num) h)

end RH.CongruentNumber
