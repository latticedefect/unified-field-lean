import Vendor.Whole.Dec24.LehmerClasses.TauKolbergC
import Vendor.Whole.Dec24.LehmerClasses.KolbergOpen

/-!
# Kolberg's congruence `τ(n) ≡ 705 σ₁₁(n) (mod 2¹⁴)` on `n ≡ 7 (mod 8)`, proved

`TauKolbergC` gives `2¹⁹ ∣ M(n) (τ(n) − F(n))` at every `n`, with `M(x) = x⁵(x − 4)(x − 1)²(x − 3)(x − 5)` and
`F(n) = Σⱼ cⱼ nʲ σ₁₁₋₂ⱼ(n)`, `c = (224, 34044, −52782, 176049, −113416, −158806)`. Two steps finish Kolberg's congruence.

* **The class multiplier is `32 ·` odd on the class.** `M(8t + 7) = 32 (1 + 2 W(t))` (`Mk_class7`), so `2¹⁴ ∣ τ(n) − F(n)`
  for `n ≡ 7 (mod 8)` (`tau_sub_Fk_mod16384`). An integer polynomial in `θ` takes the same parity at every odd `n`, so it
  cannot be a unit on `7 (mod 8)` and vanish on `1 (mod 8)`; the roots `1, 1, 3, 5` of `M` cost exactly `2⁵` on the class
  (one power each for `1, 1, 5`, two for `3`), which is why the identity of `TauKolbergC` lives modulo `2¹⁹` and not
  `2¹⁴`. The roots `0, 0, 0, 0, 0, 4` kill the even `n`.
* **`F ≡ 705 σ₁₁` on the class, by pairing divisors.** `F(n) − 705 σ₁₁(n) = Σ_{de = n} φ(d, e)` with
  `φ(d, e) = Σⱼ cⱼ d¹¹⁻ʲ eʲ − 705 d¹¹` (`Fk_sub_sigma`). The swap `d ↔ e` of the divisor antidiagonal
  (`Nat.map_swap_divisorsAntidiagonal`) gives `2 (F(n) − 705 σ₁₁(n)) = Σ (φ(d, e) + φ(e, d))`, and
  `φ(d, e) + φ(e, d) = d¹¹ H(e/d)` in `ℤ/2¹⁵` with `H(r) = φ(1, r) + φ(r, 1)`. `F` was chosen so that
  `H(7 + 8t) ≡ 0 (mod 2¹⁵)` for every `t` (`psiK_seven`: `H(7 + 8t) = 2¹⁵ A(t) + 2¹⁴ k t²(t + 1)`, `t(t + 1)` even), and
  `e/d ≡ 7 (mod 8)` when `de ≡ 7 (mod 8)` (`phiK_pair_dvd`).

**`kolberg705 : Kolberg705`**: `τ(n) ≡ 705 σ₁₁(n) (mod 2¹⁴)` for every `n ≡ 7 (mod 8)`.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.RamanujanBlock (sZ tauZ)
open scoped ArithmeticFunction.sigma

attribute [local instance 2000] ZMod.decidableEq

/-! ## 1. On the class `7 (mod 8)` the multiplier is `32 ·` odd -/

/-- `M(8t + 7) = 32 (1 + 2 W(t))`. -/
theorem Mk_class7 (t : ℤ) : ∃ w : ℤ, Mk (8 * t + 7) = 32 * (1 + 2 * w) :=
  ⟨16777216 * t ^ 10 + 117440512 * t ^ 9 + 365690880 * t ^ 8 + 666173440 * t ^ 7 + 785035264 * t ^ 6 +
    624187392 * t ^ 5 + 338406208 * t ^ 4 + 123217360 * t ^ 3 + 28750260 * t ^ 2 + 3868011 * t + 226894,
    by unfold Mk; ring⟩

/-- **`τ(n) ≡ F(n) (mod 2¹⁴)` for `n ≡ 7 (mod 8)`.** -/
theorem tau_sub_Fk_mod16384 {n : ℕ} (hn : n % 8 = 7) : (16384 : ℤ) ∣ tauZ n - Fk n := by
  have h := tauZ_kolberg_mod n
  have hn' : (n : ℤ) = 8 * ((n / 8 : ℕ) : ℤ) + 7 := by omega
  obtain ⟨w, hw⟩ := Mk_class7 ((n / 8 : ℕ) : ℤ)
  rw [hn', hw] at h
  obtain ⟨k, hk⟩ := h
  have h2 : (16384 : ℤ) ∣ (1 + 2 * w) * (tauZ n - Fk n) :=
    ⟨k, Int.eq_of_mul_eq_mul_left (by norm_num : (32 : ℤ) ≠ 0) (by linear_combination hk)⟩
  have hc : IsCoprime (16384 : ℤ) (1 + 2 * w) := by
    have h2' : IsCoprime (2 : ℤ) (1 + 2 * w) := ⟨-w, 1, by ring⟩
    have := h2'.pow_left (m := 14)
    norm_num at this
    exact this
  exact hc.dvd_of_dvd_mul_left h2

/-! ## 2. On the class `7 (mod 8)`, `F ≡ 705 σ₁₁` by pairing `d ↔ n/d` -/

/-- `φ(d, e) = Σⱼ cⱼ d¹¹⁻ʲ eʲ − 705 d¹¹`: the term of `F(n) − 705 σ₁₁(n)` at the divisor pair `de = n`. -/
def phiK {R : Type*} [CommRing R] (d e : R) : R :=
  224 * d ^ 11 + 34044 * d ^ 10 * e - 52782 * d ^ 9 * e ^ 2 + 176049 * d ^ 8 * e ^ 3 - 113416 * d ^ 7 * e ^ 4 -
    158806 * d ^ 6 * e ^ 5 - 705 * d ^ 11

theorem phiK_intCast {m : ℕ} (a b : ℤ) : ((phiK a b : ℤ) : ZMod m) = phiK (a : ZMod m) (b : ZMod m) := by
  unfold phiK; push_cast; ring

/-- **`H(7 + 8t) ≡ 0 (mod 2¹⁵)`**, `H(r) = φ(1, r) + φ(r, 1)`: `H(7 + 8t) = 2¹⁵ A(t) + 2¹⁴ k t²(t + 1)`. -/
theorem psiK_seven (t : ℤ) : (32768 : ℤ) ∣ phiK 1 (7 + 8 * t) + phiK (7 + 8 * t) 1 := by
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self t
  refine ⟨-126091264 * t ^ 11 - 98074624 * t ^ 10 + 4235276288 * t ^ 9 + 22884151296 * t ^ 8 +
    59953804160 * t ^ 7 + 97164065120 * t ^ 6 + 105334624076 * t ^ 5 + 78338633420 * t ^ 4 -
    26541579499 * t ^ 2 + 2576494896 * t + 226912443 + 79383004041 * t * m, ?_⟩
  unfold phiK
  linear_combination (16384 * 79383004041 * t) * hm

/-- In `ℤ/8`, an odd `a` with `a² b = 7` forces `b = 7`. -/
theorem zmod8_pair : ∀ a b : ZMod 8, a.val % 2 = 1 → a * (a * b) = 7 → b = 7 := by decide

/-- **`φ(d, e) + φ(e, d) ≡ 0 (mod 2¹⁵)`** whenever `de ≡ 7 (mod 8)`. -/
theorem phiK_pair_dvd (d e : ℕ) (h : d * e % 8 = 7) : (32768 : ℤ) ∣ phiK (d : ℤ) e + phiK (e : ℤ) d := by
  have h2 : d * e % 2 = 1 := by rw [← Nat.mod_mod_of_dvd (d * e) (show 2 ∣ 8 by norm_num), h]
  obtain ⟨hdo, -⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr h2)
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp hdo
  have hcop : Nat.Coprime d 32768 := by
    rw [show (32768 : ℕ) = 2 ^ 15 by norm_num]
    exact Nat.Coprime.pow_right 15 (Nat.coprime_two_right.mpr hdo)
  have hinv : ((d : ZMod 32768) * (d : ZMod 32768)⁻¹) = 1 := ZMod.coe_mul_inv_eq_one d hcop
  obtain ⟨r, hr⟩ : ∃ r : ZMod 32768, (e : ZMod 32768) = d * r :=
    ⟨(e : ZMod 32768) * (d : ZMod 32768)⁻¹, by linear_combination (-(e : ZMod 32768)) * hinv⟩
  have key : phiK (d : ZMod 32768) (e : ZMod 32768) + phiK (e : ZMod 32768) (d : ZMod 32768) =
      (d : ZMod 32768) ^ 11 * (phiK 1 r + phiK r 1) := by
    rw [hr]; unfold phiK; ring
  -- `r ≡ 7 (mod 8)`
  let f := ZMod.castHom (show 8 ∣ 32768 by norm_num) (ZMod 8)
  have h8 : f (d : ZMod 32768) * (f (d : ZMod 32768) * f r) = 7 := by
    have e1 : f ((d : ZMod 32768) * (e : ZMod 32768)) = 7 := by
      rw [← Nat.cast_mul, map_natCast, ← ZMod.natCast_mod, h]; rfl
    rw [hr, map_mul, map_mul] at e1
    exact e1
  have hfd : (f (d : ZMod 32768)).val % 2 = 1 := by
    rw [map_natCast, ZMod.val_natCast]; omega
  have hfr : f r = 7 := zmod8_pair _ _ hfd h8
  have hrv : r.val % 8 = 7 := by
    have e2 : f r = ((r.val : ℕ) : ZMod 8) := by
      simp only [f, ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [e2] at hfr
    have := congrArg ZMod.val hfr
    rwa [ZMod.val_natCast] at this
  obtain ⟨q, hq⟩ : ∃ q : ℕ, r.val = 7 + 8 * q := ⟨r.val / 8, by omega⟩
  have hrq : r = (((7 + 8 * (q : ℤ) : ℤ)) : ZMod 32768) := by
    rw [← ZMod.natCast_zmod_val r, hq]; push_cast; ring
  have hH : phiK (1 : ZMod 32768) r + phiK r 1 = 0 := by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32768).2 (psiK_seven (q : ℤ))
    rw [Int.cast_add, phiK_intCast, phiK_intCast, Int.cast_one] at h1
    rw [hrq]; exact h1
  have hz : ((phiK (d : ℤ) e + phiK (e : ℤ) d : ℤ) : ZMod 32768) = 0 := by
    rw [Int.cast_add, phiK_intCast, phiK_intCast, Int.cast_natCast, Int.cast_natCast, key, hH, mul_zero]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32768).1 hz

/-- `σₖ(n) = Σ_{de = n} dᵏ`. -/
theorem sigma_antidiag (n k : ℕ) : (σ k n : ℤ) = ∑ x ∈ n.divisorsAntidiagonal, (x.1 : ℤ) ^ k := by
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
  exact (Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℤ) ^ k)).symm

/-- `nʲ σₖ(n) = Σ_{de = n} dᵏ⁺ʲ eʲ`. -/
theorem npow_sigma_antidiag (n j k : ℕ) :
    (n : ℤ) ^ j * σ k n = ∑ x ∈ n.divisorsAntidiagonal, (x.1 : ℤ) ^ (k + j) * (x.2 : ℤ) ^ j := by
  rw [sigma_antidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  rw [← h1]; push_cast; ring

/-- **`F(n) − 705 σ₁₁(n) = Σ_{de = n} φ(d, e)`.** -/
theorem Fk_sub_sigma (n : ℕ) :
    Fk n - 705 * σ 11 n = ∑ x ∈ n.divisorsAntidiagonal, phiK (x.1 : ℤ) (x.2 : ℤ) := by
  have e : Fk n - 705 * (σ 11 n : ℤ) = 224 * ((n : ℤ) ^ 0 * σ 11 n) + 34044 * ((n : ℤ) ^ 1 * σ 9 n) -
      52782 * ((n : ℤ) ^ 2 * σ 7 n) + 176049 * ((n : ℤ) ^ 3 * σ 5 n) - 113416 * ((n : ℤ) ^ 4 * σ 3 n) -
      158806 * ((n : ℤ) ^ 5 * σ 1 n) - 705 * ((n : ℤ) ^ 0 * σ 11 n) := by
    unfold Fk; ring
  rw [e, npow_sigma_antidiag n 0 11, npow_sigma_antidiag n 1 9, npow_sigma_antidiag n 2 7,
    npow_sigma_antidiag n 3 5, npow_sigma_antidiag n 4 3, npow_sigma_antidiag n 5 1]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold phiK; ring

/-- **`F(n) ≡ 705 σ₁₁(n) (mod 2¹⁴)` for `n ≡ 7 (mod 8)`.** -/
theorem Fk_class7 {n : ℕ} (hn : n % 8 = 7) : (16384 : ℤ) ∣ Fk n - 705 * σ 11 n := by
  rw [Fk_sub_sigma]
  have hswap : ∑ x ∈ n.divisorsAntidiagonal, phiK (x.1 : ℤ) (x.2 : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, phiK (x.2 : ℤ) (x.1 : ℤ) := by
    conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal, Finset.sum_map]
    rfl
  have h2 : (32768 : ℤ) ∣ 2 * ∑ x ∈ n.divisorsAntidiagonal, phiK (x.1 : ℤ) (x.2 : ℤ) := by
    rw [two_mul]
    nth_rewrite 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun x hx => ?_
    obtain ⟨h1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    exact phiK_pair_dvd x.1 x.2 (by rw [h1]; exact hn)
  obtain ⟨k, hk⟩ := h2
  exact ⟨k, Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination hk)⟩

/-! ## 3. Kolberg's congruence -/

/-- **Kolberg's congruence on `n ≡ 7 (mod 8)`**: `τ(n) ≡ 705 σ₁₁(n) (mod 2¹⁴)`. -/
theorem kolberg705 : Kolberg705 := by
  intro n hn
  have := dvd_add (tau_sub_Fk_mod16384 hn) (Fk_class7 hn)
  rwa [show tauZ n - Fk n + (Fk n - 705 * σ 11 n) = tauZ n - 705 * σ 11 n by ring] at this

end RH.LehmerClasses
