import Vendor.Whole.Dec29.KleinCount.JacobiCount

/-!
# The Klein quartic at `p ≡ 1 (mod 7)`: `#X(𝔽_p) = p + 1 + 3s` with `4p = s² + 7b²`

Tom, 2026-12-29: "Build A, B, C", "Klein Jacobi side, E mod 7, uniqueness; Deuring for E stays named".

Let `χ` be a character of `𝔽_p^×` of order 7 and `ζ` a primitive 7th root of unity in `ℂ`. For `x ∉ {0, 1}`, `χ(x)⁴ χ(1 − x)` is a power
`ζᵏ`. Let `c_k` count the `x` with exponent `k`. `JacobiCount.lean` gave `#X(𝔽_p) = 3 + 7 c₀`. The Jacobi sum
`J = J(χ⁴, χ) = Σ_k c_k ζᵏ` decides `c₀`:
* `jacobiSum_eq_inv`: `J(A, B) = A(−1) J(A, (AB)⁻¹)`, by the substitution `x ↦ x/(x − 1)`. So `J(χ⁴, χ) = J(χ, χ²) = Σ c_k ζ²ᵏ`.
* `lin7`: `1, ζ, …, ζ⁵` are linearly independent over `ℚ` (the minimal polynomial is `Φ₇`, of degree 6). So `c₁ = c₂ = c₄` and
  `c₃ = c₅ = c₆`: the Galois orbits `{1, 2, 4}` and `{3, 5, 6}`.
* `J · J(χ⁻⁴, χ⁻¹) = p` (Mathlib's `jacobiSum_mul_jacobiSum_inv`), where `J(χ⁻⁴, χ⁻¹) = Σ c_k ζ⁻ᵏ`.
* With `η = ζ + ζ² + ζ⁴`, `η' = ζ³ + ζ⁵ + ζ⁶`, `η + η' = −1`, `η η' = 2`, this reads
  `c₀² − c₀(c₁ + c₃) + 2c₁² − 3c₁c₃ + 2c₃² = p`.
* `kleinCount_jacobi`: with `s = 2c₀ − c₁ − c₃` and `b = c₁ − c₃`, `4p = s² + 7b²` and `#X(𝔽_p) = p + 1 + 3s`, using
  `c₀ + 3c₁ + 3c₃ = p − 2`.

No hypothesis: this is Weil's evaluation of the Klein quartic's count by a Jacobi sum of order 7, at every prime `p ≡ 1 (mod 7)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KleinCount

open Finset RH.RHCurves

variable {p : ℕ} [hp : Fact p.Prime]

theorem mulChar_ne_zero (A : MulChar (ZMod p) ℂ) {a : ZMod p} (ha : a ≠ 0) : A a ≠ 0 := by
  intro h0
  have : A a * A a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  rw [h0, zero_mul] at this
  exact zero_ne_one this

/-- **`J(A, B) = A(−1) J(A, (AB)⁻¹)`**, by `x ↦ x/(x − 1)` on `𝔽_p ∖ {0, 1}`. -/
theorem jacobiSum_eq_inv (A B : MulChar (ZMod p) ℂ) :
    jacobiSum A B = A (-1) * jacobiSum A (A * B)⁻¹ := by
  rw [jacobiSum_eq_sum_sdiff, jacobiSum_eq_sum_sdiff, mul_sum]
  have hmem : ∀ x : ZMod p, x ∈ (univ \ {0, 1} : Finset (ZMod p)) ↔ x ≠ 0 ∧ x ≠ 1 := by
    intro x
    simp
  have hmap : ∀ x ∈ (univ \ {0, 1} : Finset (ZMod p)), x / (x - 1) ∈ (univ \ {0, 1} : Finset (ZMod p)) := by
    intro x hx
    rw [hmem] at hx ⊢
    obtain ⟨h0, h1⟩ := hx
    have h1' : x - 1 ≠ 0 := sub_ne_zero.2 h1
    refine ⟨div_ne_zero h0 h1', fun e => ?_⟩
    rw [div_eq_one_iff_eq h1'] at e
    have : (1 : ZMod p) = 0 := by linear_combination e
    exact one_ne_zero this
  have hinv : ∀ x ∈ (univ \ {0, 1} : Finset (ZMod p)), x / (x - 1) / (x / (x - 1) - 1) = x := by
    intro x hx
    rw [hmem] at hx
    have h1' : x - 1 ≠ 0 := sub_ne_zero.2 hx.2
    have e : x / (x - 1) - 1 = 1 / (x - 1) := by
      field_simp
      ring
    rw [e]
    field_simp
  refine sum_nbij' (fun x => x / (x - 1)) (fun x => x / (x - 1)) hmap hmap hinv hinv ?_
  intro x hx
  rw [hmem] at hx
  obtain ⟨h0, h1⟩ := hx
  have h1' : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have h1'' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e1 : 1 - x / (x - 1) = (1 - x)⁻¹ := by
    field_simp
    ring
  have e2 : x - 1 = -1 * (1 - x) := by ring
  rw [e1, MulChar.inv_apply', inv_inv, MulChar.coeToFun_mul, Pi.mul_apply, div_eq_mul_inv, map_mul,
    chi_inv A h1', e2, map_mul]
  have hA1 := mulChar_ne_zero A (neg_ne_zero.2 (one_ne_zero (α := ZMod p)))
  have hA2 := mulChar_ne_zero A h1''
  field_simp

/-- **`1, ζ, …, ζ⁵` are linearly independent over `ℚ`** for a primitive 7th root of unity `ζ ∈ ℂ`. -/
theorem lin7 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) (a0 a1 a2 a3 a4 a5 : ℚ)
    (h : (a0 : ℂ) + a1 * ζ + a2 * ζ ^ 2 + a3 * ζ ^ 3 + a4 * ζ ^ 4 + a5 * ζ ^ 5 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 := by
  open Polynomial in
  have hP0 : (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 : ℚ[X]) = 0 := by
    by_contra hne
    have hev : aeval ζ (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 : ℚ[X]) = 0 := by
      simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast]
      exact h
    have h1 := minpoly.degree_le_of_ne_zero ℚ ζ hne hev
    rw [← cyclotomic_eq_minpoly_rat hζ (by norm_num), degree_cyclotomic, Nat.totient_prime (by norm_num)] at h1
    have h2 : (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 : ℚ[X]).degree ≤ 5 := by
      compute_degree
    have := h1.trans h2
    norm_num at this
  have c : ∀ k, (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a4 * Polynomial.X ^ 4 +
      Polynomial.C a5 * Polynomial.X ^ 5 : Polynomial ℚ).coeff k = 0 := fun k => by
    rw [hP0, Polynomial.coeff_zero]
  have e0 := c 0
  have e1 := c 1
  have e2 := c 2
  have e3 := c 3
  have e4 := c 4
  have e5 := c 5
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at e0 e1 e2 e3 e4 e5
  exact ⟨e0, e1, e2, e3, e4, e5⟩

/-- **The Klein quartic at `p ≡ 1 (mod 7)`**: `#X(𝔽_p) = p + 1 + 3s` with `4p = s² + 7b²`, from the Jacobi sum `J(χ⁴, χ)`. -/
theorem kleinCount_jacobi (h7 : p % 7 = 1) :
    ∃ s b : ℤ, 4 * (p : ℤ) = s ^ 2 + 7 * b ^ 2 ∧ (kleinCount p : ℤ) = p + 1 + 3 * s := by
  classical
  have h2p := hp.out.two_le
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 7 := ⟨_, Complex.isPrimitiveRoot_exp 7 (by norm_num)⟩
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (by rw [ZMod.card]; omega) hζ
  have h7ζ : ζ ^ 7 = 1 := hζ.pow_eq_one
  have hmem : ∀ x : ZMod p, x ∈ (univ \ {0, 1} : Finset (ZMod p)) ↔ x ≠ 0 ∧ x ≠ 1 := by
    intro x
    simp
  have hξ7 : ∀ x ∈ (univ \ {0, 1} : Finset (ZMod p)), (χ x ^ 4 * χ (1 - x)) ^ 7 = 1 := by
    intro x hx
    rw [hmem] at hx
    rw [mul_pow, ← pow_mul, mul_comm 4 7, pow_mul, chi_pow_seven χ hχ hx.1,
      chi_pow_seven χ hχ (sub_ne_zero.2 hx.2.symm), one_pow, one_mul]
  let c : ℕ → ℕ := fun k => ((univ \ {0, 1} : Finset (ZMod p)).filter (fun x => χ x ^ 4 * χ (1 - x) = ζ ^ k)).card
  have decomp : ∀ f : ℂ → ℂ, ∑ x ∈ (univ \ {0, 1} : Finset (ZMod p)), f (χ x ^ 4 * χ (1 - x)) =
      ∑ k ∈ range 7, (c k : ℂ) * f (ζ ^ k) := by
    intro f
    have inner : ∀ x ∈ (univ \ {0, 1} : Finset (ZMod p)), f (χ x ^ 4 * χ (1 - x)) =
        ∑ k ∈ range 7, if χ x ^ 4 * χ (1 - x) = ζ ^ k then f (ζ ^ k) else 0 := by
      intro x hx
      obtain ⟨k0, hk0, e0⟩ := hζ.eq_pow_of_pow_eq_one (hξ7 x hx)
      rw [sum_eq_single k0]
      · rw [if_pos e0.symm, e0]
      · intro k hk hne
        rw [if_neg]
        intro e
        exact hne (hζ.pow_inj (mem_range.1 hk) hk0 (e.symm.trans e0.symm))
      · intro hk
        exact absurd (mem_range.2 hk0) hk
    rw [sum_congr rfl inner, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  -- the three Jacobi sums
  have hJ : jacobiSum (χ ^ 4) χ = ∑ k ∈ range 7, (c k : ℂ) * ζ ^ k := by
    rw [jacobiSum_eq_sum_sdiff]
    have := decomp (fun z => z)
    rw [← this]
    refine sum_congr rfl fun x _ => ?_
    rw [MulChar.pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0)]
  have hJ2 : jacobiSum χ (χ ^ 2) = ∑ k ∈ range 7, (c k : ℂ) * (ζ ^ k) ^ 2 := by
    rw [jacobiSum_eq_sum_sdiff, ← decomp (fun z => z ^ 2)]
    refine sum_congr rfl fun x hx => ?_
    rw [hmem] at hx
    rw [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), mul_pow, ← pow_mul,
      show χ x ^ (4 * 2) = χ x ^ 7 * χ x by ring, chi_pow_seven χ hχ hx.1, one_mul]
  have hJinv : jacobiSum (χ ^ 4)⁻¹ χ⁻¹ = ∑ k ∈ range 7, (c k : ℂ) * (ζ ^ k)⁻¹ := by
    rw [jacobiSum_eq_sum_sdiff, ← decomp (fun z => z⁻¹)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', MulChar.pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0),
      mul_inv]
  have hcard : ∑ k ∈ range 7, (c k : ℂ) = (p : ℂ) - 2 := by
    have := decomp (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    rw [← this, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_pair (zero_ne_one (α := ZMod p))]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  -- `J(χ⁴, χ) = J(χ, χ²)`
  have hrot : jacobiSum (χ ^ 4) χ = jacobiSum χ (χ ^ 2) := by
    rw [jacobiSum_comm, jacobiSum_eq_inv χ (χ ^ 4), chi_neg_one χ hχ, one_mul]
    congr 1
    rw [← pow_succ']
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show 4 + 1 + 2 = 7 by rfl, ← hχ, pow_orderOf_eq_one]
  -- `|J|² = p`
  have hdvd : ∀ k, χ ^ k = 1 → 7 ∣ k := fun k hk => by
    rw [← hχ]
    exact orderOf_dvd_of_pow_eq_one hk
  have hnorm : jacobiSum (χ ^ 4) χ * jacobiSum (χ ^ 4)⁻¹ χ⁻¹ = (p : ℂ) := by
    have hc : ringChar ℂ ≠ ringChar (ZMod p) := by
      rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
      exact hp.out.ne_zero.symm
    rw [jacobiSum_mul_jacobiSum_inv hc (fun e => by have := hdvd 4 e; omega)
      (fun e => by have := hdvd 1 (by rw [pow_one]; exact e); omega)
      (fun e => by rw [← pow_succ] at e; have := hdvd 5 e; omega), ZMod.card]
  -- expand
  have hΦ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num : 1 < 7)
    simpa [sum_range_succ] using this
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one] at hJ hJ2 hJinv hcard
  have hrel : ((c 1 : ℂ) - c 4) * ζ + ((c 2 : ℂ) - c 1) * ζ ^ 2 + ((c 3 : ℂ) - c 5) * ζ ^ 3 +
      ((c 4 : ℂ) - c 2) * ζ ^ 4 + ((c 5 : ℂ) - c 6) * ζ ^ 5 + ((c 6 : ℂ) - c 3) * ζ ^ 6 = 0 := by
    have e := hJ.symm.trans (hrot.trans hJ2)
    linear_combination e + ((c 4 : ℂ) * ζ + (c 5 : ℂ) * ζ ^ 3 + (c 6 : ℂ) * ζ ^ 5) * h7ζ
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := lin7 hζ (-((c 6 : ℚ) - c 3)) ((c 1 : ℚ) - c 4 - ((c 6 : ℚ) - c 3))
    ((c 2 : ℚ) - c 1 - ((c 6 : ℚ) - c 3)) ((c 3 : ℚ) - c 5 - ((c 6 : ℚ) - c 3))
    ((c 4 : ℚ) - c 2 - ((c 6 : ℚ) - c 3)) ((c 5 : ℚ) - c 6 - ((c 6 : ℚ) - c 3)) (by
      push_cast
      linear_combination hrel - ((c 6 : ℂ) - c 3) * hΦ)
  have k63 : c 6 = c 3 := by exact_mod_cast (by linarith : (c 6 : ℚ) = c 3)
  have k14 : c 4 = c 1 := by exact_mod_cast (by linarith : (c 4 : ℚ) = c 1)
  have k21 : c 2 = c 1 := by exact_mod_cast (by linarith : (c 2 : ℚ) = c 1)
  have k53 : c 5 = c 3 := by exact_mod_cast (by linarith : (c 5 : ℚ) = c 3)
  -- the norm
  have i1 : (ζ ^ 1)⁻¹ = ζ ^ 6 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h7ζ)
  have i2 : (ζ ^ 2)⁻¹ = ζ ^ 5 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h7ζ)
  have i3 : (ζ ^ 3)⁻¹ = ζ ^ 4 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h7ζ)
  have i4 : (ζ ^ 4)⁻¹ = ζ ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h7ζ)
  have i5 : (ζ ^ 5)⁻¹ = ζ ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h7ζ)
  have i6 : (ζ ^ 6)⁻¹ = ζ ^ 1 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h7ζ)
  rw [pow_one] at i1 i6
  rw [i1, i2, i3, i4, i5, i6, inv_one] at hJinv
  rw [hJ, hJinv, k63, k14, k21, k53] at hnorm
  have hsum : (ζ + ζ ^ 2 + ζ ^ 4) + (ζ ^ 3 + ζ ^ 5 + ζ ^ 6) = -1 := by linear_combination hΦ
  have hprod : (ζ + ζ ^ 2 + ζ ^ 4) * (ζ ^ 3 + ζ ^ 5 + ζ ^ 6) = 2 := by
    linear_combination (3 + ζ + ζ ^ 2 + ζ ^ 3) * h7ζ + hΦ
  have hN : ((c 0 : ℂ) ^ 2 - c 0 * (c 1 + c 3) + 2 * (c 1 : ℂ) ^ 2 - 3 * c 1 * c 3 + 2 * (c 3 : ℂ) ^ 2) = p := by
    rw [← hnorm]
    linear_combination (-(((c 0 : ℂ) * (c 1 + c 3) + c 1 * c 3 *
      ((ζ + ζ ^ 2 + ζ ^ 4) + (ζ ^ 3 + ζ ^ 5 + ζ ^ 6) - 1)))) * hsum -
      ((c 1 : ℂ) ^ 2 + (c 3 : ℂ) ^ 2 - 2 * c 1 * c 3) * hprod
  have hNz : ((c 0 : ℤ) ^ 2 - c 0 * (c 1 + c 3) + 2 * (c 1 : ℤ) ^ 2 - 3 * c 1 * c 3 + 2 * (c 3 : ℤ) ^ 2) = p := by
    exact_mod_cast hN
  rw [k63, k14, k21, k53] at hcard
  have hcz : (c 0 : ℤ) + 3 * c 1 + 3 * c 3 = p - 2 := by
    have : (c 0 : ℂ) + 3 * c 1 + 3 * c 3 = (p : ℂ) - 2 := by linear_combination hcard
    exact_mod_cast this
  -- the count
  have hk := kleinCount_eq_good χ hχ h7
  have hc0 : ((univ \ {0, 1} : Finset (ZMod p)).filter (fun x => χ x ^ 4 * χ (1 - x) = 1)).card = c 0 := by
    simp only [c, pow_zero]
  rw [hc0] at hk
  refine ⟨2 * c 0 - c 1 - c 3, c 1 - c 3, ?_, ?_⟩
  · linear_combination (-4) * hNz
  · rw [hk]
    push_cast
    linarith

end RH.KleinCount
