import Vendor.Whole.Dec25.CurveZeta.PointCounts
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The local zeta function of an elliptic curve over `𝔽_p`, from its point counts

For an elliptic curve `W` over `𝔽_p` the zeta function of Weil and Serre at `p` is built from the number of points over every
extension field:

  `Z_p(s) = exp (Σ_{n ≥ 1} #W(𝔽_{pⁿ}) p^{−ns} / n)`  (`localZeta`).

`localZeta_eq`: for `Re s > 2`,

  `Z_p(s) = (1 − p^{−s})⁻¹ (1 − p^{−(s−1)})⁻¹ (1 − a_p p^{−s} + p·p^{−2s})`,

the local factor of `ζ(s) ζ(s − 1) / L(E, s)`. The proof sums the counts of `PointCounts.lean` (`count_eq_complex`,
`#W(𝔽_{pⁿ}) = pⁿ + 1 − αⁿ − βⁿ`) as four logarithm series (Mathlib's `Complex.hasSum_taylorSeries_neg_log`).

No bound of Hasse's is assumed. The count at `n = 2` is not negative, so `α² + β² ≤ p² + 1`, and with `αβ = p` this gives
`|α|² ≤ p² + p + 1 < p⁴` (`norm_sq_root_le`, `norm_root_lt`): enough for the four series to converge right of `Re s = 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveZeta

open Complex

variable (p : ℕ) [Fact p.Prime]

/-- **The local zeta function of `W` at `p`, from its point counts**: `exp (Σ_{n} #W(𝔽_{pⁿ}) p^{−ns} / n)` (the `n = 0` term
is `0`, as `x / 0 = 0`). -/
def localZeta (W : WeierstrassCurve (ZMod p)) (s : ℂ) : ℂ :=
  Complex.exp (∑' n : ℕ, (count p W n : ℂ) * ((p : ℂ) ^ (-s)) ^ n / n)

/-- The count over `𝔽_{p²}` bounds the roots: `|α|² ≤ p² + p + 1`. -/
theorem norm_sq_root_le (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {α β : ℂ} (hs : α + β = trace p W)
    (hm : α * β = p) : ‖α‖ ^ 2 ≤ (p : ℝ) ^ 2 + p + 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc := count_eq p W (n := 2) two_ne_zero
  have hsum : (α ^ 2 + β ^ 2 : ℂ) = ((powerSum (trace p W) p 2 : ℤ) : ℂ) :=
    (powerSum_eq hs (by exact_mod_cast hm) 2).symm
  have hps : powerSum (trace p W) p 2 = trace p W * trace p W - p * 2 := by simp [powerSum]
  have hup : (powerSum (trace p W) p 2 : ℝ) ≤ (p : ℝ) ^ 2 + 1 := by
    have : (0 : ℤ) ≤ (count p W 2 : ℤ) := Int.natCast_nonneg _
    have h' : powerSum (trace p W) p 2 ≤ (p : ℤ) ^ 2 + 1 := by linarith
    exact_mod_cast h'
  have hlo : -(2 * (p : ℝ)) ≤ (powerSum (trace p W) p 2 : ℝ) := by
    rw [hps]; push_cast; nlinarith [sq_nonneg (trace p W : ℝ)]
  have habs : ‖α ^ 2 + β ^ 2‖ ≤ (p : ℝ) ^ 2 + 1 := by
    rw [hsum, Complex.norm_intCast, abs_le]
    constructor <;> nlinarith
  have hαβ : ‖α‖ * ‖β‖ = p := by rw [← norm_mul, hm, Complex.norm_natCast]
  rcases le_total ‖β‖ ‖α‖ with h | h
  · have hb : ‖β‖ ^ 2 ≤ p := by nlinarith [norm_nonneg β]
    have : ‖α ^ 2‖ ≤ ‖α ^ 2 + β ^ 2‖ + ‖β ^ 2‖ := by
      calc ‖α ^ 2‖ = ‖(α ^ 2 + β ^ 2) - β ^ 2‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_pow, norm_pow] at this
    linarith
  · nlinarith [norm_nonneg α, norm_nonneg β]

/-- `|α| < p²`. -/
theorem norm_root_lt (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {α β : ℂ} (hs : α + β = trace p W)
    (hm : α * β = p) : ‖α‖ < (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h := norm_sq_root_le p W hs hm
  have h4 : (p : ℝ) ^ 2 + p + 1 < ((p : ℝ) ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp2) (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3 + 2 * (p : ℝ) ^ 2 + 3 * p + 5)]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)

theorem norm_cpow_neg (s : ℂ) : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos, Complex.neg_re]

theorem norm_mul_cpow_lt_one {c : ℂ} (hc : ‖c‖ ≤ (p : ℝ) ^ 2) {s : ℂ} (hs : 2 < s.re) :
    ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [norm_mul, norm_cpow_neg]
  have h1 : (p : ℝ) ^ (-s.re) * (p : ℝ) ^ (2 : ℝ) < 1 := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h2 : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ 2 := by norm_cast
  calc ‖c‖ * (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ < 1 := by rw [← h2, mul_comm]; exact h1

theorem one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at hz
  exact lt_irrefl _ hz

omit [Fact p.Prime] in
theorem norm_natCast_le_sq : ‖(p : ℂ)‖ ≤ (p : ℝ) ^ 2 := by
  rw [Complex.norm_natCast]; exact_mod_cast Nat.le_self_pow two_ne_zero p

theorem norm_one_le_sq : ‖(1 : ℂ)‖ ≤ (p : ℝ) ^ 2 := by
  rw [norm_one]; exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos

/-- The series of the local zeta function is the sum of four logarithm series. -/
theorem hasSum_log (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {α β : ℂ} (hs : α + β = trace p W)
    (hm : α * β = p) {s : ℂ} (hσ : 2 < s.re) :
    HasSum (fun n : ℕ => (count p W n : ℂ) * ((p : ℂ) ^ (-s)) ^ n / n)
      (-log (1 - p * (p : ℂ) ^ (-s)) + -log (1 - (p : ℂ) ^ (-s)) -
        (-log (1 - α * (p : ℂ) ^ (-s)) + -log (1 - β * (p : ℂ) ^ (-s)))) := by
  have hβ : ‖β‖ < (p : ℝ) ^ 2 := norm_root_lt p W (by rw [add_comm]; exact hs) (by rw [mul_comm]; exact hm)
  have hα : ‖α‖ < (p : ℝ) ^ 2 := norm_root_lt p W hs hm
  have h1 := hasSum_taylorSeries_neg_log (norm_mul_cpow_lt_one p (norm_natCast_le_sq p) hσ)
  have h2 := hasSum_taylorSeries_neg_log (z := (p : ℂ) ^ (-s)) (by
    simpa using norm_mul_cpow_lt_one p (norm_one_le_sq p) hσ)
  have h3 := hasSum_taylorSeries_neg_log (norm_mul_cpow_lt_one p hα.le hσ)
  have h4 := hasSum_taylorSeries_neg_log (norm_mul_cpow_lt_one p hβ.le hσ)
  have hf : (fun n : ℕ => (count p W n : ℂ) * ((p : ℂ) ^ (-s)) ^ n / n) = fun n : ℕ =>
      (((p : ℂ) * (p : ℂ) ^ (-s)) ^ n / n + ((p : ℂ) ^ (-s)) ^ n / n) -
        ((α * (p : ℂ) ^ (-s)) ^ n / n + (β * (p : ℂ) ^ (-s)) ^ n / n) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [count_eq_complex p W hs hm hn, mul_pow, mul_pow, mul_pow]
      ring
  rw [hf]
  exact (h1.add h2).sub (h3.add h4)

/-- **The local zeta function from the point counts is the local factor of `ζ(s) ζ(s − 1) / L(E, s)`**: for `Re s > 2`,
`Z_p(s) = (1 − p^{−s})⁻¹ (1 − p^{−(s−1)})⁻¹ (1 − a_p p^{−s} + p·p^{−2s})`. -/
theorem localZeta_eq (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {s : ℂ} (hσ : 2 < s.re) :
    localZeta p W s = (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - (p : ℂ) ^ (-(s - 1)))⁻¹ *
      (1 - (trace p W : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2) := by
  obtain ⟨α, β, hs, hm⟩ := exists_roots (trace p W) p
  have hm' : α * β = (p : ℂ) := by exact_mod_cast hm
  have hβ : ‖β‖ < (p : ℝ) ^ 2 := norm_root_lt p W (by rw [add_comm]; exact hs) (by rw [mul_comm]; exact hm')
  have hα : ‖α‖ < (p : ℝ) ^ 2 := norm_root_lt p W hs hm'
  have hA := one_sub_ne_zero (norm_mul_cpow_lt_one p (norm_natCast_le_sq p) hσ)
  have hB : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
    have := one_sub_ne_zero (norm_mul_cpow_lt_one p (norm_one_le_sq p) hσ)
    simpa using this
  have hC := one_sub_ne_zero (norm_mul_cpow_lt_one p hα.le hσ)
  have hD := one_sub_ne_zero (norm_mul_cpow_lt_one p hβ.le hσ)
  rw [localZeta, (hasSum_log p W hs hm' hσ).tsum_eq]
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_neg,
    Complex.exp_neg, Complex.exp_log hA, Complex.exp_log hB, Complex.exp_log hC, Complex.exp_log hD]
  have hcp : (p : ℂ) ^ (-(s - 1)) = (p : ℂ) * (p : ℂ) ^ (-s) := by
    rw [show -(s - 1) = -s + 1 by ring, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
      Complex.cpow_one, mul_comm]
  rw [hcp]
  have hq : (1 - α * (p : ℂ) ^ (-s)) * (1 - β * (p : ℂ) ^ (-s)) =
      1 - (trace p W : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [← hs, ← hm']; ring
  rw [← hq]
  field_simp

end RH.CurveZeta
