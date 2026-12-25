import Vendor.Whole.Dec25.CongruentNumbers.Ten

/-!
# Genocchi's families: in each class `1, 2, 3 mod 8`, an infinite family of non-congruent numbers

Tom, 2026-12-25: "Do n ≡ 1, 2, 3 mod 8". In these classes the sign of `L(y² = x³ − n²x, s)` is `+1`, so parity does not
decide, and some `n` are congruent (`34`, `41`, `219`) and some are not (`1`, `2`, `3`, `10`). The descents of `Three.lean`
(for `3`) and `Ten.lean` (for `10`) at every prime of the class, the residues mod `3` and `5` replaced by quadratic residues
mod `p`: `−1` is not a square mod `p ≡ 3 mod 4` (`prime_dvd_of_sq_add_sq`) and `2` is not a square mod `p ≡ ±3 mod 8`
(`prime_dvd_of_two_sq_eq`, `prime_dvd_of_sq_eq`, `prime_dvd_of_two_sq_eq'`).

* **`not_isCongruent_prime`** (class `3`): no prime `p ≡ 3 mod 8` is congruent;
* **`not_isCongruent_two_mul_prime`** (class `2`): no `2p`, `p ≡ 5 mod 8` prime, is congruent;
* **`not_isCongruent_mul_primes`** (class `1`): no `pq`, `p ≠ q` primes `≡ 3 mod 8`, is congruent. With `A = m² − n²`,
  `B = 2mn`, the primes `p, q` sit in the factors `m, n, m − n, m + n`; mod `8` the parts of `m ± n` agree
  (`mixed_case`: otherwise `m ≡ 2 mod 4` and `mn ≡ 2 mod 4`), and `m ≢ 3 mod 4` for a square `m`; mod `p` (`−1` and `2` not
  squares) the placements in `m`, `m + n`, `m − n` fail; `p, q` both in `n` is the descent.

So every rational point of `y² = x³ − n²x` has finite order for these `n` (`isOfFinAddOrder_curve_prime`, `_two_mul_prime`,
`_mul_primes`).
-/

set_option autoImplicit false

namespace RH.CongruentNumber

section Genocchi

variable (p : ℕ) [hp : Fact p.Prime]

theorem prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out

variable {p}

/-- `p ≡ 3 mod 4` and `p ∣ x² + y²` force `p ∣ x` and `p ∣ y`. -/
theorem prime_dvd_of_sq_add_sq (hp4 : p % 4 = 3) {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have h' : ((x : ZMod p)) ^ 2 + ((y : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2) p).2 h
    push_cast at this; exact this
  by_cases hy : (y : ZMod p) = 0
  · refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 ?_, (ZMod.intCast_zmod_eq_zero_iff_dvd y p).1 hy⟩
    rw [hy] at h'
    simpa using h'
  · exfalso
    have : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p) / y, by field_simp; linear_combination -h'⟩
    exact ZMod.exists_sq_eq_neg_one_iff.1 this hp4

/-- `p ≡ ±3 mod 8` and `2c² ≡ f⁴ mod p` force `p ∣ f`. -/
theorem prime_dvd_of_two_sq_eq (hp8 : p % 8 = 3 ∨ p % 8 = 5) {c f g : ℤ}
    (h : 2 * c ^ 2 = (p : ℤ) ^ 2 * g + f ^ 4) : (p : ℤ) ∣ f := by
  have h' : 2 * ((c : ZMod p)) ^ 2 = ((f : ZMod p)) ^ 4 := by
    have := congrArg (Int.cast : ℤ → ZMod p) h
    push_cast at this
    rwa [ZMod.natCast_self, zero_pow two_ne_zero, zero_mul, zero_add] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hf
  have hc : (c : ZMod p) ≠ 0 := by
    intro hc
    rw [hc] at h'
    exact hf ((pow_eq_zero_iff (n := 4) (by norm_num)).1 (by rw [← h']; ring))
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have : IsSquare (2 : ZMod p) := ⟨(f : ZMod p) ^ 2 / c, by field_simp; linear_combination h'⟩
  rcases (ZMod.exists_sq_eq_two_iff hp2).1 this with h1 | h1 <;> omega

/-- `p ≡ ±3 mod 8` and `c² = pa² + 2b²` force `p ∣ b`. -/
theorem prime_dvd_of_sq_eq (hp8 : p % 8 = 3 ∨ p % 8 = 5) {a b c : ℤ} (h : c ^ 2 = p * a ^ 2 + 2 * b ^ 2) :
    (p : ℤ) ∣ b := by
  have h' : ((c : ZMod p)) ^ 2 = 2 * ((b : ZMod p)) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod p) h
    push_cast at this
    rwa [ZMod.natCast_self, zero_mul, zero_add] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hb
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have : IsSquare (2 : ZMod p) := ⟨(c : ZMod p) / b, by field_simp; linear_combination -h'⟩
  rcases (ZMod.exists_sq_eq_two_iff hp2).1 this with h1 | h1 <;> omega

theorem not_prime_dvd_both {m n : ℤ} (h : IsCoprime m n) (hm : (p : ℤ) ∣ m) (hn : (p : ℤ) ∣ n) : False :=
  (prime_int p).not_isUnit (h.isUnit_of_dvd' hm hn)

/-- Case `m − n = p d²`, `m = a²`, `n = b²`, `m + n = c²` is impossible mod `p`. -/
theorem case_D_prime (hp8 : p % 8 = 3) {a b c d : ℤ} (hab : IsCoprime a b) (hb : 0 < b) (hba : b < a)
    (hpar : (a + b) % 2 = 1) (hc : a ^ 2 + b ^ 2 = c ^ 2) (hd : a ^ 2 - b ^ 2 = p * d ^ 2) : False := by
  have hcs := coprime_add_sub hab hpar
  have hprod : (a + b) * (a - b) = p * d ^ 2 := by linear_combination hd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  rcases sq_or_prime_sq (prime_int p) hp0 (by linarith) (by linarith) hcs hprod with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
  · have h2 : 2 * c ^ 2 = (p : ℤ) ^ 2 * e ^ 4 + f ^ 4 := by
      have : 2 * c ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 := by linear_combination -2 * hc
      rw [this, he, hf]; ring
    have hpf : (p : ℤ) ∣ f := prime_dvd_of_two_sq_eq (Or.inl hp8) h2
    exact not_prime_dvd_both hcs ⟨e ^ 2, he⟩ (by rw [hf]; exact dvd_pow hpf two_ne_zero)
  · have h2 : 2 * c ^ 2 = (p : ℤ) ^ 2 * f ^ 4 + e ^ 4 := by
      have : 2 * c ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 := by linear_combination -2 * hc
      rw [this, he, hf]; ring
    have hpe : (p : ℤ) ∣ e := prime_dvd_of_two_sq_eq (Or.inl hp8) h2
    exact not_prime_dvd_both hcs (by rw [he]; exact dvd_pow hpe two_ne_zero) ⟨f ^ 2, hf⟩

omit hp in
/-- The descent step: from `m = a²`, `n = pb²`, `m ± n = c², d²`, a primitive triangle `(u, v, |a|)` with `uv = 2pb'²`. -/
theorem case_B_prime (hp8 : p % 8 = 3) {m n a b c d : ℤ} (hn : 0 < n) (hnm : n < m) (hpar : (m + n) % 2 = 1)
    (hcs : IsCoprime (m + n) (m - n)) (hma : m = a ^ 2) (hnb : n = p * b ^ 2) (hc : m + n = c ^ 2)
    (hd : m - n = d ^ 2) :
    ∃ u v a' s' : ℤ, 0 < u ∧ 0 < v ∧ 0 < a' ∧ IsCoprime u v ∧ u ^ 2 + v ^ 2 = a' ^ 2 ∧ s' ≠ 0 ∧
      u * v = 2 * p * s' ^ 2 ∧ a'.natAbs < (m ^ 2 + n ^ 2).natAbs := by
  obtain ⟨u, v, hu, hv, huv, hsum, hprd⟩ := exists_halves hn hnm hpar hcs hc hd
  have hb2 : (2 : ℤ) ∣ b := by
    have h2 : (2 : ℤ) ∣ p * b ^ 2 := ⟨u * v, by rw [← hnb]; linarith⟩
    rcases Int.prime_two.dvd_or_dvd h2 with h | h
    · exfalso; omega
    · exact Int.prime_two.dvd_of_dvd_pow h
  obtain ⟨b', rfl⟩ := hb2
  refine ⟨u, v, |a|, b', hu, hv, abs_pos.2 (by rintro rfl; simp at hma; linarith), huv,
    by rw [sq_abs, ← hma, hsum], by rintro rfl; simp at hnb; linarith, ?_, ?_⟩
  · have : 2 * (u * v) = 2 * (2 * p * b' ^ 2) := by rw [hprd, hnb]; ring
    exact mul_left_cancel₀ two_ne_zero this
  · apply Int.ofNat_lt.mp
    rw [Int.natAbs_abs, Int.natAbs_of_nonneg (by positivity : (0 : ℤ) ≤ m ^ 2 + n ^ 2)]
    calc (a.natAbs : ℤ) ≤ a ^ 2 := Int.natAbs_le_self_sq a
      _ = m := hma.symm
      _ ≤ m ^ 2 := Int.le_self_sq m
      _ < m ^ 2 + n ^ 2 := by linarith [pow_pos hn 2]

set_option maxHeartbeats 400000 in
/-- **No primitive integer right triangle has `AB = 2ps²`**, `s ≠ 0`, `p ≡ 3 mod 8`: descent on the hypotenuse. -/
theorem no_area_prime (hp8 : p % 8 = 3) (N : ℕ) : ∀ A B C s : ℤ, C.natAbs = N → 0 < A → 0 < B → 0 < C →
    IsCoprime A B → A ^ 2 + B ^ 2 = C ^ 2 → s ≠ 0 → A * B = 2 * p * s ^ 2 → False := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hp4 : p % 4 = 3 := by omega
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
  have hprod : m * (n * ((m - n) * (m + n))) = p * s ^ 2 := by
    have : (m ^ 2 - n ^ 2) * (2 * m * n) = 2 * p * s ^ 2 := by rw [← h1, ← h2]; exact harea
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
  rcases sq_or_prime_sq (prime_int p) hp0 hm (mul_pos hn (mul_pos hp1 hp2)) (hmn.mul_right (hc2.mul_right hc1))
    hprod with ⟨a, y1, hma, hy1⟩ | ⟨a, y1, hma, hy1⟩
  · obtain ⟨⟨b, hnb⟩, ⟨e, he⟩⟩ := sq_sq_of_mul hn (mul_pos hp1 hp2) (hc4.mul_right hc3) hy1
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm he
    have h3' : (p : ℤ) ∣ c ^ 2 + d ^ 2 := ⟨2 * a ^ 2, by linear_combination -hc - hd + 2 * hma⟩
    obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ := prime_dvd_of_sq_add_sq hp4 h3'
    have hpn : (p : ℤ) ∣ n := by
      have : 2 * n = p * (p * (c' ^ 2 - d' ^ 2)) := by linear_combination hc - hd
      exact ((prime_int p).dvd_or_dvd ⟨p * (c' ^ 2 - d' ^ 2), this⟩).resolve_left (fun h => by have := Int.le_of_dvd (by norm_num) h; omega)
    exact not_prime_dvd_both hmn ⟨a ^ 2, hma⟩ hpn
  · rcases sq_or_prime_sq (prime_int p) hp0 hn (mul_pos hp1 hp2) (hc4.mul_right hc3) hy1 with
      ⟨b, e, hnb, he⟩ | ⟨b, e, hnb, he⟩
    · obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm he
      obtain ⟨u, v, a', s', hu, hv, ha', huv, hpy, hs', har, hlt⟩ := case_B_prime hp8 hn hnm hpar hcs hma hnb hc hd
      rw [← h3, hN] at hlt
      exact ih _ hlt u v a' s' rfl hu hv ha' huv hpy hs' har
    · rcases sq_or_prime_sq (prime_int p) hp0 hp1 hp2 hcs.symm he with ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩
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
        exact case_D_prime hp8 (c := c) (d := d) hab hb0 hab' hpar'
          (by rw [sq_abs, sq_abs, ← hma, ← hnb]; exact hc) (by rw [sq_abs, sq_abs, ← hma, ← hnb]; exact hd)
      · have h3' : (p : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨c ^ 2, by rw [← hma, ← hnb, hc]⟩
        obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := prime_dvd_of_sq_add_sq hp4 h3'
        exact not_prime_dvd_both hmn ⟨p * a' ^ 2, by rw [hma]; ring⟩ ⟨p * b' ^ 2, by rw [hnb]; ring⟩

/-- **No prime `p ≡ 3 mod 8` is a congruent number** (Genocchi). -/
theorem not_isCongruent_prime (hp8 : p % 8 = 3) : ¬ IsCongruent p := by
  intro h
  have hsq : Squarefree (2 * (p : ℤ)) := by
    have h2p : Squarefree (2 * p) := Nat.squarefree_mul_iff.2
      ⟨(Nat.coprime_primes Nat.prime_two hp.out).2 (by omega), Nat.prime_two.prime.squarefree,
        hp.out.prime.squarefree⟩
    have := (Int.squarefree_natCast (n := 2 * p)).2 h2p
    push_cast at this; exact this
  obtain ⟨A, B, C, t, hA, hB, hC, hAB, hpy, ht, harea⟩ :=
    exists_primitive h (k := 2 * p) (e := 1) hsq one_ne_zero (by push_cast; ring)
  exact no_area_prime hp8 C.natAbs A B C t rfl hA hB hC hAB hpy ht harea

/-- **Every rational point of `y² = x³ − p²x` has finite order**, `p ≡ 3 mod 8` prime. -/
theorem isOfFinAddOrder_curve_prime (hp8 : p % 8 = 3) (P : (curve p).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra h
  exact not_isCongruent_prime hp8 (isCongruent_of_not_isOfFinAddOrder (by exact_mod_cast hp.out.pos) h)

set_option maxHeartbeats 400000 in
/-- **No primitive integer right triangle has `AB = ps²`**, `s ≠ 0`, `p ≡ 5 mod 8`: descent on the hypotenuse. -/
theorem no_area_two_prime (hp8 : p % 8 = 5) (N : ℕ) : ∀ A B C s : ℤ, C.natAbs = N → 0 < A → 0 < B → 0 < C →
    IsCoprime A B → A ^ 2 + B ^ 2 = C ^ 2 → s ≠ 0 → A * B = p * s ^ 2 → False := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hp8' : (p : ℤ) % 8 = 5 := by omega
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
    have h2' : (2 : ℤ) ∣ p * s ^ 2 := ⟨(m ^ 2 - n ^ 2) * m * n, by rw [← harea, h1, h2]; ring⟩
    rcases Int.prime_two.dvd_or_dvd h2' with h | h
    · exfalso; omega
    · exact Int.prime_two.dvd_of_dvd_pow h
  have hprod : m * n * ((m - n) * (m + n)) = 2 * p * s₁ ^ 2 := by
    have : (m ^ 2 - n ^ 2) * (2 * m * n) = p * (2 * s₁) ^ 2 := by rw [← h1, ← h2]; exact harea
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
  have hprod' : Q * ((m - n) * (m + n)) = p * s₁ ^ 2 :=
    mul_left_cancel₀ two_ne_zero (by rw [← mul_assoc, ← hQ]; linear_combination hprod)
  have hco : ∀ x : ℤ, x ^ 2 % 2 = 1 → x ^ 2 % 8 = 1 := fun x hx => sq_emod_eight (by rwa [← sq_emod_two])
  have hpd : ∀ x : ℤ, ((p : ℤ) * x ^ 2) % 2 = 1 → ((p : ℤ) * x ^ 2) % 8 = 5 := fun x hx => by
    have hx' := hco x (Int.odd_iff.1 (Int.odd_mul.1 (Int.odd_iff.2 hx)).2)
    have := Int.mul_emod (p : ℤ) (x ^ 2) 8
    rw [hp8', hx'] at this
    omega
  rcases sq_or_prime_sq (prime_int p) hp0 hQ0 hP hQP' hprod' with ⟨f, e, hf, he⟩ | ⟨f, e, hf, he⟩
  · -- `(m − n)(m + n)` a square
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm he
    have ec := hco c (by rw [← hc]; exact hpar)
    have ed := hco d (by rw [← hd]; omega)
    have hne : n % 2 = 0 := by omega
    have hmo : m % 2 = 1 := by omega
    obtain ⟨n', hn'⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    have hn'0 : 0 < n' := by linarith
    have hmn' : IsCoprime m n' := (hmn.symm.of_isCoprime_of_dvd_left ⟨2, by rw [hn']; ring⟩).symm
    have h' : m * n' = p * f ^ 2 := by
      have : 2 * (m * n') = 2 * (p * f ^ 2) := by rw [← hf]; linear_combination hQ - m * hn'
      exact mul_left_cancel₀ two_ne_zero this
    rcases sq_or_prime_sq (prime_int p) hp0 hm hn'0 hmn' h' with ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
    · -- `m = pa²`, `n = 2b²`: impossible mod `p`
      have hpb : (p : ℤ) ∣ b := prime_dvd_of_sq_eq (Or.inr hp8) (a := a) (by rw [← hc, ha, hn', hb])
      obtain ⟨j, rfl⟩ := hpb
      exact not_prime_dvd_both hmn ⟨a ^ 2, by rw [ha]⟩ ⟨2 * p * j ^ 2, by rw [hn', hb]; ring⟩
    · -- `m = a²`, `n = 2pb²`: the descent
      obtain ⟨u, v, hu, hv, huv, hsum, hprd⟩ := exists_halves hn hnm hpar hcs hc hd
      have huv5 : u * v = p * b ^ 2 := by
        have : 2 * (u * v) = 2 * (p * b ^ 2) := by rw [hprd, hn', hb]
        exact mul_left_cancel₀ two_ne_zero this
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
  · -- `(m − n)(m + n)` `p` times a square
    have h2m : (2 * m) % 8 = 6 := by
      rcases sq_or_prime_sq (prime_int p) hp0 hp1 hp2 hcs.symm he with ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩
      · have ec := hco c (by omega)
        have ed := hpd d (by omega)
        omega
      · have ec := hpd c (by omega)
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

/-- **No `2p` with `p ≡ 5 mod 8` prime is a congruent number** (Genocchi). -/
theorem not_isCongruent_two_mul_prime (hp8 : p % 8 = 5) : ¬ IsCongruent (2 * p) := by
  intro h
  obtain ⟨A, B, C, t, hA, hB, hC, hAB, hpy, ht, harea⟩ :=
    exists_primitive h (k := p) (e := 2) (prime_int p).squarefree two_ne_zero (by push_cast; ring)
  exact no_area_two_prime hp8 C.natAbs A B C t rfl hA hB hC hAB hpy ht harea

/-- **Every rational point of `y² = x³ − 4p²x` has finite order**, `p ≡ 5 mod 8` prime. -/
theorem isOfFinAddOrder_curve_two_mul_prime (hp8 : p % 8 = 5) (P : (curve (2 * p)).toAffine.Point) :
    IsOfFinAddOrder P := by
  by_contra h
  exact not_isCongruent_two_mul_prime hp8
    (isCongruent_of_not_isOfFinAddOrder (by have := hp.out.pos; positivity) h)

end Genocchi

section TwoPrimes

/-- `p ≡ ±3 mod 8` and `2c² ≡ f² mod p` force `p ∣ f`. -/
theorem prime_dvd_of_two_sq_eq' {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3 ∨ p % 8 = 5) {c f g : ℤ}
    (h : 2 * c ^ 2 = p * g + f ^ 2) : (p : ℤ) ∣ f := by
  have h' : 2 * ((c : ZMod p)) ^ 2 = ((f : ZMod p)) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod p) h
    push_cast at this
    rwa [ZMod.natCast_self, zero_mul, zero_add] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hf
  have hc : (c : ZMod p) ≠ 0 := by
    intro hc
    rw [hc] at h'
    exact hf ((pow_eq_zero_iff (n := 2) (by norm_num)).1 (by rw [← h']; ring))
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have : IsSquare (2 : ZMod p) := ⟨(f : ZMod p) / c, by field_simp; linear_combination h'⟩
  rcases (ZMod.exists_sq_eq_two_iff hp2).1 this with h1 | h1 <;> omega

theorem prime_dvd_of_dvd_two_mul {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) {a : ℤ} (h : (p : ℤ) ∣ 2 * a) :
    (p : ℤ) ∣ a :=
  ((prime_int p).dvd_or_dvd h).resolve_left (fun h => by have := Int.le_of_dvd (by norm_num) h; omega)

/-- Coprime positive integers whose product is `pq` times a square, `p, q` prime. -/
theorem sq_split_two {p q x y s : ℤ} (hp : Prime p) (hq : Prime q) (hp0 : 0 < p) (hq0 : 0 < q) (hx : 0 < x)
    (hy : 0 < y) (hxy : IsCoprime x y) (h : x * y = p * q * s ^ 2) :
    (∃ a b, x = p * q * a ^ 2 ∧ y = b ^ 2) ∨ (∃ a b, x = p * a ^ 2 ∧ y = q * b ^ 2) ∨
      (∃ a b, x = q * a ^ 2 ∧ y = p * b ^ 2) ∨ (∃ a b, x = a ^ 2 ∧ y = p * q * b ^ 2) := by
  rcases hp.dvd_or_dvd ⟨q * s ^ 2, by rw [h]; ring⟩ with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · have h' : x' * y = q * s ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    rcases sq_or_prime_sq hq hq0 (pos_of_mul_pos_right hx hp0.le) hy hxy.of_mul_left_right h' with
      ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
    · exact Or.inl ⟨a, b, by rw [ha]; ring, hb⟩
    · exact Or.inr (Or.inl ⟨a, b, by rw [ha], hb⟩)
  · have h' : x * y' = q * s ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    rcases sq_or_prime_sq hq hq0 hx (pos_of_mul_pos_right hy hp0.le) hxy.of_mul_right_right h' with
      ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, ha, by rw [hb]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, ha, by rw [hb]; ring⟩))

theorem sq_emod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    left; ring_nf; omega
  · have := sq_emod_eight h; omega

theorem mul_sq_emod_eight (r : ℤ) {x : ℤ} (hx : x ^ 2 % 8 = 1) : (r * x ^ 2) % 8 = r % 8 := by
  have := Int.mul_emod r (x ^ 2) 8
  rw [hx] at this
  omega

theorem odd_of_mul_odd {r x : ℤ} (h : (r * x) % 2 = 1) : x % 2 = 1 :=
  Int.odd_iff.1 (Int.odd_mul.1 (Int.odd_iff.2 h)).2

/-- `(m − n)(m + n) = r e²` and `mn = t f²` (`r, t ≡ 3 mod 8`) are impossible: `2m ≡ 4 mod 8`, and then `mn ≡ 2 mod 4`. -/
theorem mixed_case {r t : ℕ} [Fact r.Prime] (hr : r % 8 = 3) (ht : t % 8 = 3) {m n e f : ℤ}
    (hp1 : 0 < m - n) (hp2 : 0 < m + n) (hpar : (m + n) % 2 = 1) (hcs : IsCoprime (m + n) (m - n))
    (hP : (m - n) * (m + n) = r * e ^ 2) (hQ : m * n = t * f ^ 2) : False := by
  have hr0 : (0 : ℤ) < r := by omega
  have hco : ∀ x : ℤ, x ^ 2 % 2 = 1 → x ^ 2 % 8 = 1 := fun x hx => sq_emod_eight (by rwa [← sq_emod_two])
  have hr8 : (r : ℤ) % 8 = 3 := by omega
  have h2m : (2 * m) % 8 = 4 := by
    rcases sq_or_prime_sq (prime_int r) hr0 hp1 hp2 hcs.symm hP with ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩
    · have ec := hco c (by omega)
      have ed := mul_sq_emod_eight r (hco d (odd_of_mul_odd (r := r) (by omega)))
      omega
    · have ec := mul_sq_emod_eight r (hco c (odd_of_mul_odd (r := r) (by omega)))
      have ed := hco d (by omega)
      omega
  obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
  have hm'o : m' % 2 = 1 := by omega
  have hno : n % 2 = 1 := by omega
  have hf : Even f := by
    have : Even ((t : ℤ) * f ^ 2) := ⟨m' * n, by rw [← hQ, hm']; ring⟩
    rcases Int.even_mul.1 this with h | h
    · exfalso; rw [Int.even_iff] at h; omega
    · exact (Int.even_pow.1 h).1
  obtain ⟨f', rfl⟩ := hf
  have heq : m' * n = 2 * (t * f' ^ 2) := by
    have : 2 * (m' * n) = 2 * (2 * (t * f' ^ 2)) := by rw [← mul_assoc, ← hm', hQ]; ring
    exact mul_left_cancel₀ two_ne_zero this
  have hodd : (m' * n) % 2 = 1 := Int.odd_iff.1 (Int.odd_mul.2 ⟨Int.odd_iff.2 hm'o, Int.odd_iff.2 hno⟩)
  omega

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

set_option maxHeartbeats 800000 in
/-- **No primitive integer right triangle has `AB = 2pqs²`**, `s ≠ 0`, `p, q ≡ 3 mod 8`: descent on the hypotenuse. -/
theorem no_area_two_primes (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (N : ℕ) : ∀ A B C s : ℤ, C.natAbs = N → 0 < A →
    0 < B → 0 < C → IsCoprime A B → A ^ 2 + B ^ 2 = C ^ 2 → s ≠ 0 → A * B = 2 * p * q * s ^ 2 → False := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hp4 : p % 4 = 3 := by omega
  have hp8' : (p : ℤ) % 8 = 3 := by omega
  have hq8' : (q : ℤ) % 8 = 3 := by omega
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
  have hprod : m * n * ((m - n) * (m + n)) = p * q * s ^ 2 := by
    have : (m ^ 2 - n ^ 2) * (2 * m * n) = 2 * p * q * s ^ 2 := by rw [← h1, ← h2]; exact harea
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
  have hQP : IsCoprime (m * n) ((m - n) * (m + n)) := (hc2.mul_right hc1).mul_left (hc4.mul_right hc3)
  have hco : ∀ x : ℤ, x ^ 2 % 2 = 1 → x ^ 2 % 8 = 1 := fun x hx => sq_emod_eight (by rwa [← sq_emod_two])
  rcases sq_split_two (prime_int p) (prime_int q) hp0 hq0 (mul_pos hm hn) (mul_pos hp1 hp2) hQP hprod with
    ⟨f, e, hf, he⟩ | ⟨f, e, hf, he⟩ | ⟨f, e, hf, he⟩ | ⟨f, e, hf, he⟩
  · -- `(m − n)(m + n)` a square, `mn = pq f²`
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := sq_sq_of_mul hp1 hp2 hcs.symm he
    have ec := hco c (by rw [← hc]; exact hpar)
    have ed := hco d (by rw [← hd]; omega)
    rcases sq_split_two (prime_int p) (prime_int q) hp0 hq0 hm hn hmn hf with
      ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
    · -- `m = pq a²`: `p ∣ c² + d²`
      have h3' : (p : ℤ) ∣ c ^ 2 + d ^ 2 := ⟨2 * q * a ^ 2, by linear_combination -hc - hd + 2 * ha⟩
      obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ := prime_dvd_of_sq_add_sq hp4 h3'
      have hpn : (p : ℤ) ∣ n :=
        prime_dvd_of_dvd_two_mul hp8 ⟨p * (c' ^ 2 - d' ^ 2), by linear_combination hc - hd⟩
      exact not_prime_dvd_both hmn ⟨q * a ^ 2, by rw [ha]; ring⟩ hpn
    · -- `m = p a²`: `m ≡ 1 mod 4` against `pa² ≡ 3 mod 8`
      have hmo : m % 2 = 1 := by omega
      have ea := mul_sq_emod_eight p (hco a (odd_of_mul_odd (r := p) (by rw [← ha]; exact hmo)))
      omega
    · have hmo : m % 2 = 1 := by omega
      have ea := mul_sq_emod_eight q (hco a (odd_of_mul_odd (r := q) (by rw [← ha]; exact hmo)))
      omega
    · -- `m = a²`, `n = pq b²`: the descent
      obtain ⟨u, v, hu, hv, huv, hsum, hprd⟩ := exists_halves hn hnm hpar hcs hc hd
      have hb2 : (2 : ℤ) ∣ b := by
        have h2' : (2 : ℤ) ∣ (p * q) * b ^ 2 := ⟨u * v, by rw [← hb]; linarith⟩
        rcases Int.prime_two.dvd_or_dvd h2' with h | h
        · exfalso
          rcases Int.prime_two.dvd_or_dvd h with h | h <;> omega
        · exact Int.prime_two.dvd_of_dvd_pow h
      obtain ⟨b', rfl⟩ := hb2
      have huv' : u * v = 2 * p * q * b' ^ 2 := by
        have : 2 * (u * v) = 2 * (2 * p * q * b' ^ 2) := by rw [hprd, hb]; ring
        exact mul_left_cancel₀ two_ne_zero this
      have hb0 : b' ≠ 0 := by rintro rfl; simp at hb; linarith
      have ha0 : 0 < |a| := abs_pos.2 (by rintro rfl; simp at ha; linarith)
      have hlt : (|a|).natAbs < N := by
        rw [← hN, h3]
        apply Int.ofNat_lt.mp
        rw [Int.natAbs_abs, Int.natAbs_of_nonneg (by positivity : (0 : ℤ) ≤ m ^ 2 + n ^ 2)]
        calc (a.natAbs : ℤ) ≤ a ^ 2 := Int.natAbs_le_self_sq a
          _ = m := ha.symm
          _ ≤ m ^ 2 := Int.le_self_sq m
          _ < m ^ 2 + n ^ 2 := by linarith [pow_pos hn 2]
      exact ih _ hlt u v |a| b' rfl hu hv ha0 huv (by rw [sq_abs, ← ha, hsum]) hb0 huv'
  · -- `mn = p f²`, `(m − n)(m + n) = q e²`
    exact mixed_case (r := q) (t := p) hq8 hp8 hp1 hp2 hpar hcs he hf
  · exact mixed_case (r := p) (t := q) hp8 hq8 hp1 hp2 hpar hcs he hf
  · -- `mn` a square, `(m − n)(m + n) = pq e²`
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_sq_of_mul hm hn hmn hf
    rcases sq_split_two (prime_int p) (prime_int q) hp0 hq0 hp1 hp2 hcs.symm he with
      ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩ | ⟨d, c, hd, hc⟩
    · -- `m − n = pq d²`: `p ∣ (a + b)(a − b)` and `2(a² + b²) = (a + b)² + (a − b)²` with `2` not a square
      have hdiv : (p : ℤ) ∣ (a + b) * (a - b) := ⟨q * d ^ 2, by linear_combination hd - ha + hb⟩
      have hsum2 : 2 * c ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 := by linear_combination 2 * ha + 2 * hb - 2 * hc
      have key : (p : ℤ) ∣ a + b ∧ (p : ℤ) ∣ a - b := by
        rcases (prime_int p).dvd_or_dvd hdiv with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨⟨k, hk⟩, prime_dvd_of_two_sq_eq' (Or.inl hp8) (c := c) (g := p * k ^ 2) ?_⟩
          rw [hsum2, hk]; ring
        · refine ⟨prime_dvd_of_two_sq_eq' (Or.inl hp8) (c := c) (g := p * k ^ 2) ?_, ⟨k, hk⟩⟩
          rw [hsum2, hk]; ring
      have hpa : (p : ℤ) ∣ a := prime_dvd_of_dvd_two_mul hp8 (by
        have := dvd_add key.1 key.2; rwa [show a + b + (a - b) = 2 * a by ring] at this)
      have hpb : (p : ℤ) ∣ b := prime_dvd_of_dvd_two_mul hp8 (by
        have := dvd_sub key.1 key.2; rwa [show a + b - (a - b) = 2 * b by ring] at this)
      exact not_prime_dvd_both hmn (by rw [ha]; exact dvd_pow hpa two_ne_zero)
        (by rw [hb]; exact dvd_pow hpb two_ne_zero)
    · -- `m − n = p d²`, `m + n = q c²`: `m ≡ 3 mod 4`, not a square
      have ec := mul_sq_emod_eight q (hco c (odd_of_mul_odd (r := q) (by omega)))
      have ed := mul_sq_emod_eight p (hco d (odd_of_mul_odd (r := p) (by omega)))
      have := sq_emod_four a
      omega
    · have ec := mul_sq_emod_eight p (hco c (odd_of_mul_odd (r := p) (by omega)))
      have ed := mul_sq_emod_eight q (hco d (odd_of_mul_odd (r := q) (by omega)))
      have := sq_emod_four a
      omega
    · -- `m + n = pq c²`: `p ∣ a² + b²`
      have h3' : (p : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨q * c ^ 2, by linear_combination -ha - hb + hc⟩
      obtain ⟨ha', hb'⟩ := prime_dvd_of_sq_add_sq hp4 h3'
      exact not_prime_dvd_both hmn (by rw [ha]; exact dvd_pow ha' two_ne_zero)
        (by rw [hb]; exact dvd_pow hb' two_ne_zero)

/-- **No `pq` with `p ≠ q` primes `≡ 3 mod 8` is a congruent number** (class `1 mod 8`). -/
theorem not_isCongruent_mul_primes (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    ¬ IsCongruent (p * q) := by
  intro h
  have hsq : Squarefree (2 * (p : ℤ) * q) := by
    have h2p : Squarefree (2 * p * q) := Nat.squarefree_mul_iff.2
      ⟨Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hq.out).2 (by omega))
          ((Nat.coprime_primes hp.out hq.out).2 hpq),
        Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_primes Nat.prime_two hp.out).2 (by omega),
          Nat.prime_two.prime.squarefree, hp.out.prime.squarefree⟩, hq.out.prime.squarefree⟩
    have := (Int.squarefree_natCast (n := 2 * p * q)).2 h2p
    push_cast at this; exact this
  obtain ⟨A, B, C, t, hA, hB, hC, hAB, hpy, ht, harea⟩ :=
    exists_primitive h (k := 2 * p * q) (e := 1) hsq one_ne_zero (by push_cast; ring)
  exact no_area_two_primes hp8 hq8 C.natAbs A B C t rfl hA hB hC hAB hpy ht harea

/-- **Every rational point of `y² = x³ − p²q²x` has finite order**, `p ≠ q` primes `≡ 3 mod 8`. -/
theorem isOfFinAddOrder_curve_mul_primes (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q)
    (P : (curve (p * q)).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra h
  exact not_isCongruent_mul_primes hp8 hq8 hpq
    (isCongruent_of_not_isOfFinAddOrder (by have := hp.out.pos; have := hq.out.pos; positivity) h)

end TwoPrimes

end RH.CongruentNumber
