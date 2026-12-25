import Vendor.Whole.Dec22.HartnollAdelic.WaveSymSq

/-!
# The Euler product of `∑ b(k²) k^{−w}`

For `b : ℕ → ℂ` with Hecke's recursion (`HeckeRec`):
* `sqArg_local_hasSum`: `∑_j b(p^{2j}) X^j = (1 + X)/(1 − (b(p)² − 2)X + X²)` when the series converges and `|X| < 1`.
* `sqArg_hasProd`: `∑_k b(k²) k^{−w}` is the product of these factors at `X = p^{−w}`, for `Re w > 7` and `|b(n)| ≤ n³`.
* `sqArg_eq_symSqL`: then `∑_k b(k²) k^{−w} = L(Sym² b, w)/ζ(2w)`.
The second clause of `LocalFactors` (`Shimura/Interface.lean`) is the last one for `Re w > 8`.

**Used by name.** `RH.BilliardBound.HeckeRec`, `HeckeRec.pow_two_step`, `HeckeRec.mul`
(`Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean`); `symSqL` (`WaveSymSq.lean`, same folder), whose theorems
`sq_local_hasSum_of_summable`, `sq_hasProd_of_summable`, `sq_eq_zeta_of_summable` for `∑ b(n)² n^{−w}` are the model of the
proofs; Mathlib's `EulerProduct.eulerProduct_hasProd`, `riemannZeta_eulerProduct_hasProd`.

**New.** The same three statements for the coefficients at the squares, `b(k²)` in the place of `b(k)²`. They hold for every
`b` with Hecke's recursion and the bound; nothing about waves is used.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex RH.BilliardBound

variable {b : ℕ → ℂ}

/-- `b(p^{2(j+2)}) = (b(p)² − 2) b(p^{2(j+1)}) − b(p^{2j})`. -/
theorem sqArg_step (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    b (p ^ (2 * (j + 2))) = (b p ^ 2 - 2) * b (p ^ (2 * (j + 1))) - b (p ^ (2 * j)) := by
  have h4 : b (p ^ (2 * (j + 2))) = b p * b (p ^ (2 * j + 3)) - b (p ^ (2 * (j + 1))) :=
    hb.pow_two_step hp (2 * j + 2)
  have h3 : b (p ^ (2 * j + 3)) = b p * b (p ^ (2 * (j + 1))) - b (p ^ (2 * j + 1)) :=
    hb.pow_two_step hp (2 * j + 1)
  have h2 : b (p ^ (2 * (j + 1))) = b p * b (p ^ (2 * j + 1)) - b (p ^ (2 * j)) := hb.pow_two_step hp (2 * j)
  rw [h4, h3]
  linear_combination h2

/-- **The local factor of `∑ b(k²) k^{−w}`**: `∑_j b(p^{2j}) X^j = (1 + X)/(1 − (b(p)² − 2)X + X²)`. -/
theorem sqArg_local_hasSum (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) {X : ℂ}
    (hsum : Summable fun j : ℕ => b (p ^ (2 * j)) * X ^ j) (hX : ‖X‖ < 1) :
    HasSum (fun j : ℕ => b (p ^ (2 * j)) * X ^ j) ((1 + X) * (1 - (b p ^ 2 - 2) * X + X ^ 2)⁻¹) := by
  set c : ℕ → ℂ := fun j => b (p ^ (2 * j)) * X ^ j with hc
  set S := ∑' j, c j with hS
  have e1 : S = c 0 + ∑' j, c (j + 1) := by
    rw [hS, ← hsum.sum_add_tsum_nat_add 1]
    simp
  have e2 : S = c 0 + c 1 + ∑' j, c (j + 2) := by
    rw [hS, ← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have hrec : ∀ j, c (j + 2) = (b p ^ 2 - 2) * X * c (j + 1) - X ^ 2 * c j := by
    intro j
    simp only [hc]
    rw [sqArg_step hb hp j]
    ring
  have hs1 : Summable fun j => c (j + 1) := (summable_nat_add_iff 1).2 hsum
  have h2 : ∑' j, c (j + 2) = (b p ^ 2 - 2) * X * ∑' j, c (j + 1) - X ^ 2 * S := by
    rw [tsum_congr hrec, (hs1.mul_left _).tsum_sub (hsum.mul_left _), tsum_mul_left, tsum_mul_left]
  have hc0 : c 0 = 1 := by simp [hc, hb.one]
  have hc1 : c 1 = (b p ^ 2 - 1) * X := by
    have h := hb.pow_two_step hp 0
    simp only [zero_add, pow_one, pow_zero, hb.one] at h
    simp only [hc, mul_one, pow_one]
    rw [h]
    ring
  have hT1 : ∑' j, c (j + 1) = S - c 0 := by linear_combination -e1
  have hmul : S * (1 - (b p ^ 2 - 2) * X + X ^ 2) = 1 + X := by
    rw [h2, hT1, hc0, hc1] at e2
    linear_combination e2
  have hD : 1 - (b p ^ 2 - 2) * X + X ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have hX1 : X = -1 := by linear_combination -hmul
    rw [hX1, norm_neg, norm_one] at hX
    exact lt_irrefl _ hX
  rw [← hmul, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  exact hsum.hasSum

/-- `∑ |b(k²)| |k^{−w}|` converges for `Re w > 7` when `|b(n)| ≤ n³`. -/
theorem summable_sqArg (hb0 : b 0 = 0) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {w : ℂ} (hw : 7 < w.re) :
    Summable fun k : ℕ => ‖b (k ^ 2) * (k : ℂ) ^ (-w)‖ := by
  have hg : Summable fun n : ℕ => (n : ℝ) ^ (6 - w.re) := Real.summable_nat_rpow.2 (by linarith)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hb0, zero_mul, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    have h6 : ‖b (n ^ 2)‖ ≤ (n : ℝ) ^ 6 := by
      calc ‖b (n ^ 2)‖ ≤ ((n ^ 2 : ℕ) : ℝ) ^ 3 := hbn _ (pow_pos h 2)
        _ = (n : ℝ) ^ 6 := by push_cast; ring
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos h, neg_re]
    calc ‖b (n ^ 2)‖ * (n : ℝ) ^ (-w.re) ≤ (n : ℝ) ^ 6 * (n : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (n : ℝ) ^ (6 - w.re) := by
          rw [sub_eq_add_neg, Real.rpow_add hn]
          norm_cast

/-- **The Euler product of `∑ b(k²) k^{−w}`** for `Re w > 7`, when `|b(n)| ≤ n³`. -/
theorem sqArg_hasProd (hb : HeckeRec b) (hb0 : b 0 = 0) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {w : ℂ}
    (hw : 7 < w.re) :
    HasProd (fun p : Nat.Primes => (1 + (p : ℂ) ^ (-w)) *
      (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
      (∑' k : ℕ, b (k ^ 2) * (k : ℂ) ^ (-w)) := by
  set f : ℕ → ℂ := fun k => b (k ^ 2) * (k : ℂ) ^ (-w) with hf
  have hf1 : f 1 = 1 := by simp [hf, hb.one]
  have hf0 : f 0 = 0 := by simp [hf, hb0]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [hf]
    rw [_root_.mul_pow, hb.mul (m ^ 2) (n ^ 2) (h.pow 2 2), Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hsumf : Summable (fun n => ‖f n‖) := summable_sqArg hb0 hbn hw
  have he := EulerProduct.eulerProduct_hasProd hf1 hmul hsumf hf0
  refine he.congr_fun fun p => ?_
  have hpp := p.2
  have hXn : ‖(p : ℂ) ^ (-w)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
  have hpt : ∀ e : ℕ, f ((p : ℕ) ^ e) = b ((p : ℕ) ^ (2 * e)) * ((p : ℂ) ^ (-w)) ^ e := fun e => by
    simp only [hf]
    rw [← pow_mul, mul_comm e 2]
    congr 1
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have hloc_sum : Summable fun e : ℕ => b ((p : ℕ) ^ (2 * e)) * ((p : ℂ) ^ (-w)) ^ e := by
    have h1 : Summable fun e : ℕ => ‖f ((p : ℕ) ^ e)‖ :=
      hsumf.comp_injective (Nat.pow_right_injective hpp.two_le)
    exact h1.of_norm.congr hpt
  rw [← (sqArg_local_hasSum hb hpp hloc_sum hXn).tsum_eq]
  exact (tsum_congr hpt).symm

/-- **`∑ b(k²) k^{−w} = L(Sym² b, w)/ζ(2w)`** for `Re w > 7`, when `|b(n)| ≤ n³`. -/
theorem sqArg_eq_symSqL (hb : HeckeRec b) (hb0 : b 0 = 0) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {w : ℂ}
    (hw : 7 < w.re) :
    ∑' k : ℕ, b (k ^ 2) * (k : ℂ) ^ (-w) = symSqL b w / riemannZeta (2 * w) := by
  have h2w : 1 < (2 * w).re := by simp; linarith
  have hz2 : riemannZeta (2 * w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2w
  have hG := (sqArg_hasProd hb hb0 hbn hw).mul (riemannZeta_eulerProduct_hasProd (s := 2 * w) h2w)
  have hL : HasProd (fun p : Nat.Primes =>
      ((1 - (p : ℂ) ^ (-w)) * (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2))⁻¹)
      ((∑' k : ℕ, b (k ^ 2) * (k : ℂ) ^ (-w)) * riemannZeta (2 * w)) := by
    refine hG.congr_fun fun p => ?_
    have e2 : (p : ℂ) ^ (-(2 * w)) = ((p : ℂ) ^ (-w)) ^ 2 := by
      rw [show -(2 * w) = ((2 : ℕ) : ℂ) * (-w) by push_cast; ring, Complex.cpow_nat_mul]
    have hXn : ‖(p : ℂ) ^ (-w)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos p.2.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    rw [e2]
    set X := (p : ℂ) ^ (-w)
    set Q := 1 - (b p ^ 2 - 2) * X + X ^ 2
    have hp1 : 1 + X ≠ 0 := by
      intro h0
      rw [show X = -1 by linear_combination h0, norm_neg, norm_one] at hXn
      exact lt_irrefl _ hXn
    rw [show 1 - X ^ 2 = (1 + X) * (1 - X) by ring, mul_inv, mul_inv]
    calc (1 - X)⁻¹ * Q⁻¹ = ((1 + X) * (1 + X)⁻¹) * ((1 - X)⁻¹ * Q⁻¹) := by rw [mul_inv_cancel₀ hp1, one_mul]
      _ = _ := by ring
  have hS : symSqL b w = (∑' k : ℕ, b (k ^ 2) * (k : ℂ) ^ (-w)) * riemannZeta (2 * w) := hL.tprod_eq
  rw [hS, mul_div_cancel_right₀ _ hz2]

end RH.GravityLaw.SymSqEntireProof.Shimura

end

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.sqArg_local_hasSum
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.sqArg_hasProd
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.sqArg_eq_symSqL
