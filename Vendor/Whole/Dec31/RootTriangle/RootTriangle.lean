import Vendor.Oct31.ThermoCore
import Vendor.Whole.Dec13.RhoDelta.Fabric
import Vendor.Whole.Dec25.CongruentNumbers.TunnellPrimeCount
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# The triangle `2² + (√5)² = 3²` is the pair `φ²`, `φ⁻²`, and every odd prime splits over `−1` and `2`

Tom, 2026-12-31, on `docs/DERIVATION_CHAIN_CLEAN.md`: "everything rduced down to 2,3,5 and powers", "I have a feeling this is th
ecore and the fronbienus friekn splits and lets it add"; then "Prove it".

The document's §2.7.6 takes the roots `√2, √3, √5` as primary and draws the triangle `2² + (√5)² = 3²`. For a pair with sum `t` and
product `q` the gap squared is `t² − 4q`; the triangle is that identity at `t = 3`, `q = 1`, and the pair is `φ²`, `φ⁻²`.
Its product is `1`, so it has the shape of a Frobenius pair and is not one at any prime; what Frobenius does to it is in `TrueFrobenius.lean`.

* **`triangle`**: `φ² + φ⁻² = 3`, `φ² · φ⁻² = 1`, `(φ² − φ⁻²)² = 3² − 2² = 5`.
* **`smallest_gap`**: among whole sums `t` of a real pair of distinct numbers with product `1`, the gap squared is at least `5`, and it is
  `5` exactly at `t = ±3`: the triangle is the first one.
* **`triangle_hole`**: it is the tree's hole of `λ = 3`, `q = 1` (`RH.RhoDelta.hole_frobenius`): horizons `φ²/2` and `φ⁻²/2`.
* **`powers`**: the powers of the pair add to Lucas numbers and differ by `√5` times Fibonacci numbers. **`chain_numbers`**: the sums
  `3, 7, 18, 47` and `11`, the gaps `5, 13, 55, 89, 144`; **`doubling`**: the run `3, 7, 47, …` is `Thermo47.cheb 3`.
* **`three_forms`**: every odd prime is `x² + y²`, `x² + 2y²` or `x² − 2y²`. **`splits_and_adds`**: so for one `d` of `−1, −2, 2` it is
  `z · z̄` in `ℤ[√d]`, and `z + z̄` is the whole number `2 Re z`.
* **`signs_mod_120`**: the sign of `a` at an odd number `b` (Jacobi's symbol; at a prime, Frobenius on `√a`), for every `a ∣ 30` of either
  sign, depends only on `b mod 120`.

**What it teaches.** `2, 3, 5` sit in the triangle as product, sum and gap of one pair, and the document's sums are the powers of that pair.
A prime becomes a sum of two terms because it splits, and one of `−1, 2, −2` always splits it.

**Triviality check.** `triangle` and `triangle_hole` are short computations; what they add is the join. `three_forms` holds for every odd prime,
so it singles out none of the document's numbers. `12, 107, 137` are not sums or gaps of the pair, and no physical constant is derived here.
`x² + 2y²` was in the tree (`RH.CongruentNumber.exists_sq_add_two_sq`) and `x² + y²` is Mathlib's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RootTriangle

open Real Finset

/-! ## 1. The triangle -/

theorem phi_sq : goldenRatio ^ 2 = (3 + √5) / 2 := by
  rw [goldenRatio_sq, goldenRatio]; ring

theorem phi_sq_inv : (goldenRatio ^ 2)⁻¹ = (3 - √5) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [phi_sq]
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination (-1 / 4 : ℝ) * h5

/-- **The triangle `2² + (√5)² = 3²` is the pair `φ²`, `φ⁻²`**: sum `3`, product `1`, gap squared `3² − 2² = 5`. -/
theorem triangle :
    goldenRatio ^ 2 + (goldenRatio ^ 2)⁻¹ = 3 ∧ goldenRatio ^ 2 * (goldenRatio ^ 2)⁻¹ = 1 ∧
      goldenRatio ^ 2 - (goldenRatio ^ 2)⁻¹ = √5 ∧
      (goldenRatio ^ 2 - (goldenRatio ^ 2)⁻¹) ^ 2 = 3 ^ 2 - 2 ^ 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, mul_inv_cancel₀ (pow_ne_zero 2 goldenRatio_pos.ne'), ?_, ?_⟩
  · rw [phi_sq_inv, phi_sq]; ring
  · rw [phi_sq_inv, phi_sq]; ring
  · rw [phi_sq_inv, phi_sq]; linear_combination h5

/-- **The first gap is `5`.** Two distinct real numbers with product `1` and whole sum `t` have gap squared at least `5`, with equality
exactly when `t = ±3`. -/
theorem smallest_gap {x y : ℝ} {t : ℤ} (hne : x ≠ y) (hq : x * y = 1) (ht : x + y = t) :
    5 ≤ (x - y) ^ 2 ∧ ((x - y) ^ 2 = 5 ↔ t = 3 ∨ t = -3) := by
  have hgap : (x - y) ^ 2 = ((t ^ 2 - 4 : ℤ) : ℝ) := by
    push_cast; rw [← ht]; linear_combination (-4 : ℝ) * hq
  have hpos : (0 : ℝ) < (x - y) ^ 2 := by have := sub_ne_zero.2 hne; positivity
  rw [hgap] at hpos ⊢
  have h0 : 0 < t ^ 2 - 4 := by exact_mod_cast hpos
  have h3 : 3 ≤ t ∨ t ≤ -3 := by
    by_contra hc
    push Not at hc
    have h1 : -2 ≤ t := by omega
    have h2 : t ≤ 2 := by omega
    nlinarith
  refine ⟨by exact_mod_cast (show (5 : ℤ) ≤ t ^ 2 - 4 by rcases h3 with h | h <;> nlinarith), ?_⟩
  constructor
  · intro h
    have h' : t ^ 2 - 4 = 5 := by exact_mod_cast h
    have : (t - 3) * (t + 3) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h | h
    · left; omega
    · right; omega
  · rintro (rfl | rfl) <;> norm_num

/-- **The triangle's hole**: the hole of `λ = 3`, `q = 1` has horizons `φ²/2` and `φ⁻²/2`, and its polynomial
`X² − 3X + 1` is `(X − φ²)(X − φ⁻²)`. -/
theorem triangle_hole :
    RH.KerrComplexTime.rp (3 / 4) (√1 / 2) = goldenRatio ^ 2 / 2 ∧
      RH.KerrComplexTime.rm (3 / 4) (√1 / 2) = (goldenRatio ^ 2)⁻¹ / 2 ∧
      ∀ x : ℝ, x ^ 2 - 3 * x + 1 = (x - goldenRatio ^ 2) * (x - (goldenRatio ^ 2)⁻¹) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hD : RH.KerrComplexTime.D (3 / 4) (√1 / 2) = √5 / 4 := by
    rw [RH.KerrComplexTime.D, Real.sqrt_one,
      show ((3 : ℝ) / 4) ^ 2 - (1 / 2) ^ 2 = (√5 / 4) ^ 2 by rw [div_pow √5, h5]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have e1 : RH.KerrComplexTime.rp (3 / 4) (√1 / 2) = goldenRatio ^ 2 / 2 := by
    rw [RH.KerrComplexTime.rp, hD, phi_sq]; ring
  have e2 : RH.KerrComplexTime.rm (3 / 4) (√1 / 2) = (goldenRatio ^ 2)⁻¹ / 2 := by
    rw [RH.KerrComplexTime.rm, hD, phi_sq_inv]; ring
  refine ⟨e1, e2, fun x => ?_⟩
  have h := RH.RhoDelta.hole_frobenius (q := 1) (lam := 3) (by norm_num) (by norm_num) x
  rw [e1, e2] at h
  rw [h]; ring

/-! ## 2. The powers of the pair -/

/-- **The powers add to Lucas numbers and differ by `√5` times Fibonacci numbers.** -/
theorem powers (n : ℕ) :
    goldenRatio ^ n + goldenConj ^ n = Thermo47.lucas n ∧
      goldenRatio ^ n - goldenConj ^ n = √5 * Nat.fib n := by
  refine ⟨(Thermo47.lucas_binet_vendored n).symm, ?_⟩
  rw [Real.coe_fib_eq]
  field_simp

/-- **The document's numbers on the pair**: the sums at `n = 2, 4, 5, 6, 8` and the gaps over `√5` at `n = 5, 7, 10, 11, 12`. -/
theorem chain_numbers :
    (goldenRatio ^ 2 + goldenConj ^ 2 = 3 ∧ goldenRatio ^ 4 + goldenConj ^ 4 = 7 ∧ goldenRatio ^ 5 + goldenConj ^ 5 = 11 ∧
        goldenRatio ^ 6 + goldenConj ^ 6 = 18 ∧ goldenRatio ^ 8 + goldenConj ^ 8 = 47) ∧
      (goldenRatio ^ 5 - goldenConj ^ 5 = √5 * 5 ∧ goldenRatio ^ 7 - goldenConj ^ 7 = √5 * 13 ∧
        goldenRatio ^ 10 - goldenConj ^ 10 = √5 * 55 ∧ goldenRatio ^ 11 - goldenConj ^ 11 = √5 * 89 ∧
        goldenRatio ^ 12 - goldenConj ^ 12 = √5 * 144) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(powers 2).1, show Thermo47.lucas 2 = 3 by decide]; norm_num
  · rw [(powers 4).1, show Thermo47.lucas 4 = 7 by decide]; norm_num
  · rw [(powers 5).1, show Thermo47.lucas 5 = 11 by decide]; norm_num
  · rw [(powers 6).1, show Thermo47.lucas 6 = 18 by decide]; norm_num
  · rw [(powers 8).1, show Thermo47.lucas 8 = 47 by decide]; norm_num
  · rw [(powers 5).2, show Nat.fib 5 = 5 by decide]; norm_num
  · rw [(powers 7).2, show Nat.fib 7 = 13 by decide]; norm_num
  · rw [(powers 10).2, show Nat.fib 10 = 55 by decide]; norm_num
  · rw [(powers 11).2, show Nat.fib 11 = 89 by decide]; norm_num
  · rw [(powers 12).2, show Nat.fib 12 = 144 by decide]; norm_num

/-- **The doubling run is the squaring of the pair**: `φ^(2^(k+1)) + ψ^(2^(k+1))` is `Thermo47.cheb 3 k`, which is `3, 7, 47, 2207, …`. -/
theorem doubling (k : ℕ) :
    goldenRatio ^ 2 ^ (k + 1) + goldenConj ^ 2 ^ (k + 1) = Thermo47.cheb 3 k := by
  rw [(powers _).1, Thermo47.cheb3_eq_lucas_vendored]

/-! ## 3. Every odd prime splits over `−1` and `2` -/

/-- **Every prime `p ≡ 7 mod 8` is `x² − 2y²`.** `2` is a square mod `p`; a pigeonhole gives `x² − 2y² = −p`, and `1 + √2`, of norm `−1`,
turns the sign. -/
theorem exists_sq_sub_two_sq {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7) : ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr hp8)
  set k := Nat.sqrt p with hkdef
  have hk1 : p < (k + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hk2 : k ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) fun h => ?_
    exact (Nat.prime_iff_prime_int.1 hp).not_isSquare ⟨k, by rw [← h]; push_cast; ring⟩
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
  have hdvd : (p : ℤ) ∣ X ^ 2 - 2 * Y ^ 2 := by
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
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- `x² = 2y²` only at zero
  have hne0 : X ^ 2 - 2 * Y ^ 2 ≠ 0 := by
    intro h0
    rcases eq_or_ne Y 0 with hY0 | hY0
    · have hX0 : X = 0 := by rw [hY0] at h0; exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
      apply hne; rw [Prod.mk.injEq]; omega
    · have hYR : (Y : ℝ) ≠ 0 := by exact_mod_cast hY0
      have hR : (X : ℝ) ^ 2 = 2 * (Y : ℝ) ^ 2 := by exact_mod_cast (show X ^ 2 = 2 * Y ^ 2 by linarith)
      have hs : ((|X| : ℤ) : ℝ) / ((|Y| : ℤ) : ℝ) = √2 := by
        symm
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
        push_cast
        rw [div_mul_div_comm, abs_mul_abs_self, abs_mul_abs_self, eq_div_iff (mul_ne_zero hYR hYR)]
        linarith
      exact irrational_sqrt_two ⟨(|X| : ℤ) / (|Y| : ℤ), by rw [← hs]; push_cast; rfl⟩
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : c < 1 := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg Y]
  have hc2 : -2 < c := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg X]
  have hc0 : c ≠ 0 := by rintro rfl; exact hne0 (by rw [hc, mul_zero])
  have hcm : c = -1 := by omega
  subst hcm
  exact ⟨X + 2 * Y, X + Y, by linear_combination -hc⟩

/-- **Every odd prime is `x² + y²`, `x² + 2y²` or `x² − 2y²`.** -/
theorem three_forms {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ x y : ℤ, x ^ 2 + y ^ 2 = p) ∨ (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = p) ∨ (∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  rcases (show p % 4 = 1 ∨ p % 8 = 3 ∨ p % 8 = 7 by omega) with h | h | h
  · obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    exact Or.inl ⟨x, y, by exact_mod_cast hxy⟩
  · obtain ⟨x, y, -, -, hxy⟩ := RH.CongruentNumber.exists_sq_add_two_sq hp (Or.inr h)
    exact Or.inr (Or.inl ⟨x, y, hxy⟩)
  · exact Or.inr (Or.inr (exists_sq_sub_two_sq hp h))

/-- **It splits, and that lets it add.** For every odd prime `p` there is `d` among `−1, −2, 2` and `z = x + y√d` with `p = z · z̄`; the pair
adds to the whole number `2x`, and the product written out is the sum `x² − d y²`. -/
theorem splits_and_adds {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ d : ℤ, (d = -1 ∨ d = -2 ∨ d = 2) ∧ ∃ z : ℤ√d,
      ((p : ℤ) : ℤ√d) = z * star z ∧ z + star z = ((2 * z.re : ℤ) : ℤ√d) ∧ (p : ℤ) = z.re ^ 2 - d * z.im ^ 2 := by
  have key : ∀ d x y : ℤ, x ^ 2 - d * y ^ 2 = p → ∃ z : ℤ√d,
      ((p : ℤ) : ℤ√d) = z * star z ∧ z + star z = ((2 * z.re : ℤ) : ℤ√d) ∧ (p : ℤ) = z.re ^ 2 - d * z.im ^ 2 := by
    intro d x y h
    refine ⟨⟨x, y⟩, ?_, ?_, h.symm⟩
    · rw [← Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_def, ← h]
      congr 1; ring
    · ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_intCast]; ring
      · simp only [Zsqrtd.im_add, Zsqrtd.im_star, Zsqrtd.im_intCast]; ring
  rcases three_forms hp hp2 with ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩
  · exact ⟨-1, Or.inl rfl, key _ x y (by linarith)⟩
  · exact ⟨-2, Or.inr (Or.inl rfl), key _ x y (by linarith)⟩
  · exact ⟨2, Or.inr (Or.inr rfl), key _ x y h⟩

/-! ## 4. The signs on `√−1, √2, √3, √5` are read off `b mod 120` -/

/-- **The signs depend on `b mod 120 = 2³ · 3 · 5`.** For `a` of either sign dividing `30` and odd `b ≡ c mod 120`, Jacobi's symbols
`(a/b)` and `(a/c)` agree. At a prime `b` this is Frobenius's sign on `√a`. -/
theorem signs_mod_120 {a : ℤ} (ha : a.natAbs ∣ 30) {b c : ℕ} (hb : Odd b) (hbc : b % 120 = c % 120) :
    jacobiSym a b = jacobiSym a c := by
  have hc : Odd c := by rw [Nat.odd_iff] at hb ⊢; omega
  have hd : 4 * a.natAbs ∣ 120 := Nat.mul_dvd_mul_left 4 ha
  rw [jacobiSym.mod_right a hb, jacobiSym.mod_right a hc, show b % (4 * a.natAbs) = c % (4 * a.natAbs) from
    Nat.ModEq.of_dvd hd hbc]

end RH.RootTriangle
