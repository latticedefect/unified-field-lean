import Vendor.Whole.Dec22.HartnollAdelic.WaveEuler
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The Rankin–Selberg Euler product of an odd Hecke wave

For `b : ℕ → ℂ` with Hecke's recursion (`HeckeRec`) and `|b(n)| ≤ n³`:

* `HeckeRec.sq_pow_three_step`: along a prime's powers the squares satisfy
  `b(p^{k+3})² = (b(p)² − 1)(b(p^{k+2})² − b(p^{k+1})²) + b(p^k)²`.
* `HeckeRec.sq_local_hasSum_of_summable`: `∑_e b(p^e)² X^e = (1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²))` when the series
  converges and `|X| < 1`; it converges for `p⁶|X| < 1` (`sq_local_hasSum`).
* `HeckeRec.sq_hasProd_of_summable`: `∑ b(n)² n^{−w}` is the product of these local factors at `X = p^{−w}`, for `Re w > 1`
  whenever `∑ |b(n)|² n^{−Re w}` converges; by `|b(n)| ≤ n³` it does for `Re w > 7` (`summable_sq`, `sq_hasProd`).
* `HeckeRec.sq_eq_zeta_of_summable`: then `∑ b(n)² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)`, with
  `L(Sym² b, w) = ∏_p ((1 − p^{−w})(1 − (b(p)² − 2)p^{−w} + p^{−2w}))⁻¹` (`symSqL`); for `Re w > 7`, `sq_eq_zeta`.
* `HeckeRec.im_eq_zero`: `b` is real when `b(p)` is real at every prime.

For every odd Hecke wave (`HeckeWave.symSq`): its Hecke eigenvalues are real (`HeckeWave.lam_real`), so `b(n)` is real and
`∑ |b(n)|² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)` for `Re w > 7`.

On the proof path: `|C_n|² = |C₁|²|b(n)|²` are the coefficients of the Rankin–Selberg integral
`2∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq (s − ½) σ ∑_n |C_n|² |n|^{−σ}` (`HeckeWave.rankin_selberg`); this writes its
Dirichlet series as `ζ L(Sym²)/ζ(2σ)`, the symmetric square that `SymSquare.lean` builds at each prime.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter

/-- `L(Sym² b, w) = ∏_p ((1 − p^{−w})(1 − (b(p)² − 2) p^{−w} + p^{−2w}))⁻¹`: at each prime, with `α + β = b(p)` and
`αβ = 1`, the factor is `((1 − α²X)(1 − X)(1 − β²X))⁻¹`, `X = p^{−w}`. -/
noncomputable def symSqL (b : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∏' p : Nat.Primes, ((1 - (p : ℂ) ^ (-w)) * (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2))⁻¹

namespace HeckeRec

variable {b : ℕ → ℂ} (hb : HeckeRec b)
include hb

/-! ## 1. The squares along a prime's powers -/

/-- `b(p^{k+3})² = (b(p)² − 1)(b(p^{k+2})² − b(p^{k+1})²) + b(p^k)²`. -/
theorem sq_pow_three_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    b (p ^ (k + 3)) ^ 2 = (b p ^ 2 - 1) * (b (p ^ (k + 2)) ^ 2 - b (p ^ (k + 1)) ^ 2) + b (p ^ k) ^ 2 := by
  have h3 : b (p ^ (k + 3)) = b p * b (p ^ (k + 2)) - b (p ^ (k + 1)) := hb.pow_two_step hp (k + 1)
  have h2 : b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - b (p ^ k) := hb.pow_two_step hp k
  rw [h3, h2]
  ring

/-- **The local factor of `∑ b(n)² n^{−w}`**: `∑_e b(p^e)² X^e = (1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²))` when the series
converges and `|X| < 1`. -/
theorem sq_local_hasSum_of_summable {p : ℕ} (hp : p.Prime) {X : ℂ}
    (hsum : Summable fun e : ℕ => b (p ^ e) ^ 2 * X ^ e) (hX : ‖X‖ < 1) :
    HasSum (fun e : ℕ => b (p ^ e) ^ 2 * X ^ e) ((1 + X) * ((1 - X) * (1 - (b p ^ 2 - 2) * X + X ^ 2))⁻¹) := by
  set c : ℕ → ℂ := fun e => b (p ^ e) ^ 2 * X ^ e with hc
  set S := ∑' e, c e with hS
  have e1 : S = c 0 + ∑' e, c (e + 1) := by
    rw [hS, ← hsum.sum_add_tsum_nat_add 1]
    simp
  have e2 : S = c 0 + c 1 + ∑' e, c (e + 2) := by
    rw [hS, ← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have e3 : S = c 0 + c 1 + c 2 + ∑' e, c (e + 3) := by
    rw [hS, ← hsum.sum_add_tsum_nat_add 3]
    simp [Finset.sum_range_succ]
  have hrec : ∀ e, c (e + 3) =
      (b p ^ 2 - 1) * X * c (e + 2) - (b p ^ 2 - 1) * X ^ 2 * c (e + 1) + X ^ 3 * c e := by
    intro e
    simp only [hc]
    rw [hb.sq_pow_three_step hp e]
    ring
  have hs1 : Summable fun e => c (e + 1) := (summable_nat_add_iff 1).2 hsum
  have hs2 : Summable fun e => c (e + 2) := (summable_nat_add_iff 2).2 hsum
  have h3 : ∑' e, c (e + 3) = (b p ^ 2 - 1) * X * ∑' e, c (e + 2) - (b p ^ 2 - 1) * X ^ 2 * ∑' e, c (e + 1) +
      X ^ 3 * S := by
    rw [tsum_congr hrec, ((hs2.mul_left _).sub (hs1.mul_left _)).tsum_add (hsum.mul_left _),
      (hs2.mul_left _).tsum_sub (hs1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hc0 : c 0 = 1 := by simp [hc, hb.one]
  have hc1 : c 1 = b p ^ 2 * X := by simp [hc]
  have hc2 : c 2 = (b p ^ 2 - 1) ^ 2 * X ^ 2 := by
    have h := hb.pow_two_step hp 0
    simp only [zero_add, pow_one, pow_zero, hb.one] at h
    simp only [hc]
    rw [h]
    ring
  have hT1 : ∑' e, c (e + 1) = S - c 0 := by linear_combination -e1
  have hT2 : ∑' e, c (e + 2) = S - c 0 - c 1 := by linear_combination -e2
  have hmul : S * ((1 - X) * (1 - (b p ^ 2 - 2) * X + X ^ 2)) = 1 + X := by
    rw [h3, hT2, hT1, hc0, hc1, hc2] at e3
    linear_combination e3
  have hD : (1 - X) * (1 - (b p ^ 2 - 2) * X + X ^ 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have hX1 : X = -1 := by linear_combination -hmul
    rw [hX1, norm_neg, norm_one] at hX
    exact lt_irrefl _ hX
  rw [show (1 + X) * ((1 - X) * (1 - (b p ^ 2 - 2) * X + X ^ 2))⁻¹ = S by
    rw [← hmul, mul_assoc, mul_inv_cancel₀ hD, mul_one]]
  exact hsum.hasSum

/-- The local factor when `p⁶ |X| < 1` and `|b(n)| ≤ n³`. -/
theorem sq_local_hasSum {p : ℕ} (hp : p.Prime) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {X : ℂ}
    (hX : (p : ℝ) ^ 6 * ‖X‖ < 1) :
    HasSum (fun e : ℕ => b (p ^ e) ^ 2 * X ^ e) ((1 + X) * ((1 - X) * (1 - (b p ^ 2 - 2) * X + X ^ 2))⁻¹) := by
  refine hb.sq_local_hasSum_of_summable hp ?_ ?_
  · refine Summable.of_norm_bounded (g := fun e : ℕ => ((p : ℝ) ^ 6 * ‖X‖) ^ e)
      (summable_geometric_of_lt_one (by positivity) hX) fun e => ?_
    rw [norm_mul, norm_pow, norm_pow, _root_.mul_pow, ← pow_mul]
    have h1 := hbn (p ^ e) (pow_pos hp.pos e)
    have h2 : ‖b (p ^ e)‖ ^ 2 ≤ (p : ℝ) ^ (6 * e) := by
      calc ‖b (p ^ e)‖ ^ 2 ≤ (((p ^ e : ℕ) : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (p : ℝ) ^ (6 * e) := by push_cast; ring
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    nlinarith [norm_nonneg X]

/-! ## 2. The Euler product -/

omit hb in
/-- `∑ |b(n)|² n^{−σ}` converges for `σ > 7` when `|b(n)| ≤ n³`. -/
theorem summable_sq (hb0 : b 0 = 0) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {σ : ℝ} (hσ : 7 < σ) :
    Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
  have hg : Summable fun n : ℕ => (n : ℝ) ^ (6 - σ) := Real.summable_nat_rpow.2 (by linarith)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [hb0]
    exact Real.rpow_nonneg le_rfl _
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    have h6 : ‖b n‖ ^ 2 ≤ (n : ℝ) ^ 6 := by
      calc ‖b n‖ ^ 2 ≤ ((n : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbn n h) 2
        _ = (n : ℝ) ^ 6 := by ring
    calc ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ 6 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (n : ℝ) ^ (6 - σ) := by
          rw [sub_eq_add_neg, Real.rpow_add hn]
          norm_cast

/-- **The Euler product of `∑ b(n)² n^{−w}`** for `Re w > 1`, when `∑ |b(n)|² n^{−Re w}` converges: each local series is
a subseries of it. -/
theorem sq_hasProd_of_summable (hb0 : b 0 = 0) {w : ℂ} (hw : 1 < w.re)
    (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-w.re)) :
    HasProd (fun p : Nat.Primes => (1 + (p : ℂ) ^ (-w)) *
      ((1 - (p : ℂ) ^ (-w)) * (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2))⁻¹)
      (∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-w)) := by
  set f : ℕ → ℂ := fun n => b n ^ 2 * (n : ℂ) ^ (-w) with hf
  have hf1 : f 1 = 1 := by simp [hf, hb.one]
  have hf0 : f 0 = 0 := by simp [hf, hb0]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [hf]
    rw [hb.mul m n h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hsumf : Summable (fun n => ‖f n‖) := by
    refine hsum.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [hf0, hb0]
    · simp only [hf]
      rw [norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos h, neg_re]
  have he := EulerProduct.eulerProduct_hasProd hf1 hmul hsumf hf0
  have hfun : (fun p : Nat.Primes => (1 + (p : ℂ) ^ (-w)) *
      ((1 - (p : ℂ) ^ (-w)) * (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2))⁻¹) =
      fun p : Nat.Primes => ∑' e, f ((p : ℕ) ^ e) := by
    funext p
    have hpp := p.2
    have hXn : ‖(p : ℂ) ^ (-w)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
    have hpt : ∀ e : ℕ, f ((p : ℕ) ^ e) = b ((p : ℕ) ^ e) ^ 2 * ((p : ℂ) ^ (-w)) ^ e := fun e => by
      simp only [hf]
      congr 1
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    have hloc_sum : Summable fun e : ℕ => b ((p : ℕ) ^ e) ^ 2 * ((p : ℂ) ^ (-w)) ^ e := by
      have h1 : Summable fun e : ℕ => ‖f ((p : ℕ) ^ e)‖ :=
        hsumf.comp_injective (Nat.pow_right_injective hpp.two_le)
      exact h1.of_norm.congr hpt
    have hloc := hb.sq_local_hasSum_of_summable hpp hloc_sum hXn
    rw [← hloc.tsum_eq]
    exact (tsum_congr hpt).symm
  rw [hfun]
  exact he

/-- **The Euler product of `∑ b(n)² n^{−w}`** for `Re w > 7`, when `|b(n)| ≤ n³`. -/
theorem sq_hasProd (hb0 : b 0 = 0) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {w : ℂ} (hw : 7 < w.re) :
    HasProd (fun p : Nat.Primes => (1 + (p : ℂ) ^ (-w)) *
      ((1 - (p : ℂ) ^ (-w)) * (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2))⁻¹)
      (∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-w)) :=
  hb.sq_hasProd_of_summable hb0 (by linarith) (summable_sq hb0 hbn hw)

/-- **`∑ b(n)² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)`** for `Re w > 1`, when `∑ |b(n)|² n^{−Re w}` converges: the local factor is
`(1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²)) = (1 − X)⁻¹ · (1 − X²) · ((1 − X)(1 − (b(p)² − 2)X + X²))⁻¹`. -/
theorem sq_eq_zeta_of_summable (hb0 : b 0 = 0) {w : ℂ} (hw : 1 < w.re)
    (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-w.re)) :
    ∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-w) = riemannZeta w * symSqL b w / riemannZeta (2 * w) := by
  have h2w : 1 < (2 * w).re := by simp; linarith
  have hW := hb.sq_hasProd_of_summable hb0 hw hsum
  have hZ1 := riemannZeta_eulerProduct_hasProd (s := w) (by linarith)
  have hZ2 := riemannZeta_eulerProduct_hasProd (s := 2 * w) h2w
  have hz1 : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have hz2 : riemannZeta (2 * w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2w
  have hG := (hW.mul hZ2).div₀ hZ1 hz1
  have hL : HasProd (fun p : Nat.Primes =>
      ((1 - (p : ℂ) ^ (-w)) * (1 - (b p ^ 2 - 2) * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2))⁻¹)
      ((∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-w)) * riemannZeta (2 * w) / riemannZeta w) := by
    refine hG.congr_fun fun p => ?_
    have e2 : (p : ℂ) ^ (-(2 * w)) = ((p : ℂ) ^ (-w)) ^ 2 := by
      rw [show -(2 * w) = ((2 : ℕ) : ℂ) * (-w) by push_cast; ring, Complex.cpow_nat_mul]
    have hXn : ‖(p : ℂ) ^ (-w)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos p.2.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    have h1X2 : 1 - ((p : ℂ) ^ (-w)) ^ 2 ≠ 0 := by
      intro h0
      have h1 : ‖((p : ℂ) ^ (-w)) ^ 2‖ = 1 := by
        rw [show ((p : ℂ) ^ (-w)) ^ 2 = 1 by linear_combination -h0, norm_one]
      rw [norm_pow] at h1
      have := pow_lt_one₀ (norm_nonneg _) hXn two_ne_zero
      linarith
    rw [e2]
    set X := (p : ℂ) ^ (-w)
    set Q := 1 - (b p ^ 2 - 2) * X + X ^ 2
    rw [div_eq_mul_inv, inv_inv]
    have h1 : (1 + X) * (1 - X) * (1 - X ^ 2)⁻¹ = 1 := by
      rw [show (1 + X) * (1 - X) = 1 - X ^ 2 by ring, mul_inv_cancel₀ h1X2]
    calc ((1 - X) * Q)⁻¹ = ((1 - X) * Q)⁻¹ * ((1 + X) * (1 - X) * (1 - X ^ 2)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  have hS : symSqL b w = (∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-w)) * riemannZeta (2 * w) / riemannZeta w :=
    hL.tprod_eq
  rw [hS, mul_div_assoc', mul_div_cancel_left₀ _ hz1, mul_div_cancel_right₀ _ hz2]

/-- **`∑ b(n)² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)`** for `Re w > 7`, when `|b(n)| ≤ n³`. -/
theorem sq_eq_zeta (hb0 : b 0 = 0) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {w : ℂ} (hw : 7 < w.re) :
    ∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-w) = riemannZeta w * symSqL b w / riemannZeta (2 * w) :=
  hb.sq_eq_zeta_of_summable hb0 (by linarith) (summable_sq hb0 hbn hw)

/-- **`b` is real** when `b(p)` is real at every prime. -/
theorem im_eq_zero (hb0 : b 0 = 0) (hp : ∀ p : ℕ, p.Prime → (b p).im = 0) : ∀ n : ℕ, (b n).im = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [hb0]
      · simp [hb.one]
    · set q := n.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h' | h'
        · rw [h', mul_zero] at hm
          omega
        · exact h'
      have hlt : m < n := by
        have := hq.two_le
        rw [hm]
        nlinarith
      have hrec := hb.hecke q hq m hm0
      rw [← hm] at hrec
      have hbn : b n = b q * b m - (if q ∣ m then b (m / q) else 0) := by
        rw [hrec]
        ring
      rw [hbn]
      split_ifs with hd
      · have hlt' : m / q < n := lt_of_le_of_lt (Nat.div_le_self m q) hlt
        simp [Complex.mul_im, hp q hq, ih m hlt, ih (m / q) hlt']
      · simp [Complex.mul_im, hp q hq, ih m hlt]

end HeckeRec

/-! ## 3. The wave -/

namespace HeckeWave

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
include h

/-- **The Rankin–Selberg Dirichlet series of an odd Hecke wave.** With `C₁`, `b` of `HeckeWave.euler`: `b(n)` is real
(`lam_real`, `HeckeRec.im_eq_zero`), and for `Re w > 7`, `∑ |b(n)|² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)`. -/
theorem symSq : ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧
    (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, (b n).im = 0) ∧
    ∀ w : ℂ, 7 < w.re →
      ∑' n : ℕ, ((‖b n‖ ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-w) = riemannZeta w * symSqL b w / riemannZeta (2 * w) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hbn, -⟩ := h.euler
  have hreal : ∀ n : ℕ, (b n).im = 0 := hHR.im_eq_zero hb0 fun p hp => by
    rw [hbp p hp]
    simp [Complex.div_ofReal_im, h.lam_real hp]
  refine ⟨C₁, b, hC1, hHR, hcoef, hbp, hreal, fun w hw => ?_⟩
  have hsq : ∀ n : ℕ, ((‖b n‖ ^ 2 : ℝ) : ℂ) = b n ^ 2 := fun n => by
    have e : b n = ((b n).re : ℂ) := Complex.ext (by simp) (by simp [hreal n])
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  simp_rw [hsq]
  exact hHR.sq_eq_zeta hb0 hbn hw

end HeckeWave

end RH.BilliardBound
