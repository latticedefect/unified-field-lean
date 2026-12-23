import Vendor.Whole.Dec22.HartnollAdelic.WaveNoGlue
import Vendor.Whole.Dec22.HartnollAdelic.SymSqJoin
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# The `L`-function of an odd Hecke wave on `Re w > 1`

For `b : ℕ → ℂ` with Hecke's recursion:

* `HeckeRec.local_hasSum_of_summable`: `∑_e b(p^e) X^e = (1 − b(p) X + X²)⁻¹` whenever the series converges.
* `HeckeRec.euler_of_summable`: `∑ b(n) n^{−w} = ∏_p (1 − b(p) p^{−w} + p^{−2w})⁻¹` whenever `∑ |b(n)| n^{−Re w}` converges.
* `summable_norm_of_sq`: `∑ |b(n)| n^{−σ}` converges when `∑ |b(n)|² n^{−σ}` does and `σ > 1` (`2|b| ≤ |b|² + 1`).

For every odd Hecke wave (`HeckeWave.euler_one`): `∑ |b(n)|² n^{−σ}` converges for `σ > 1` (`HeckeWave.symSq_bridge`), so
`L(w) = ∑ b(n) n^{−w}` converges absolutely and is the Euler product on `Re w > 1`, and the completed
`Λ(w) = 4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)` holds on `Re w > 3/2` (identity theorem from `HeckeWave.lambda`'s `Re w > 9/2`).

On the proof path: the half plane where the wave's `L`-function is its Euler product, from `Re w > 4` (the trivial bound)
to `Re w > 1` (Ramanujan on average), the same half plane as `ζ`'s.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter MeasureTheory Topology

namespace HeckeRec

variable {b : ℕ → ℂ} (hb : HeckeRec b)
include hb

/-- **The local factor** `∑_e b(p^e) X^e = (1 − b(p) X + X²)⁻¹`, whenever the series converges. -/
theorem local_hasSum_of_summable {p : ℕ} (hp : p.Prime) {X : ℂ} (hsum : Summable fun e : ℕ => b (p ^ e) * X ^ e) :
    HasSum (fun e : ℕ => b (p ^ e) * X ^ e) (1 - b p * X + X ^ 2)⁻¹ := by
  set c : ℕ → ℂ := fun e => b (p ^ e) * X ^ e with hc
  set S := ∑' e, c e with hS
  have h1 : S = c 0 + c 1 + ∑' e, c (e + 2) := by
    rw [hS, ← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have h2 : ∀ e, c (e + 2) = b p * X * c (e + 1) - X ^ 2 * c e := by
    intro e
    simp only [hc]
    rw [hb.pow_two_step hp e]
    ring
  have hs1 : Summable fun e => c (e + 1) := (summable_nat_add_iff 1).2 hsum
  have hshift : ∑' e, c (e + 1) = S - c 0 := by
    rw [hS, hsum.tsum_eq_zero_add]
    ring
  have h3 : ∑' e, c (e + 2) = b p * X * (S - c 0) - X ^ 2 * S := by
    rw [tsum_congr h2, (hs1.mul_left (b p * X)).tsum_sub (hsum.mul_left (X ^ 2)), tsum_mul_left, tsum_mul_left,
      hshift]
  have hc0 : c 0 = 1 := by simp [hc, hb.one]
  have hc1 : c 1 = b p * X := by simp [hc]
  have hmul : S * (1 - b p * X + X ^ 2) = 1 := by
    have := h1
    rw [h3, hc0, hc1] at this
    linear_combination this
  have hne : (1 - b p * X + X ^ 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  rw [show (1 - b p * X + X ^ 2)⁻¹ = S from (eq_inv_of_mul_eq_one_left hmul).symm]
  exact hsum.hasSum

/-- **The Euler product** `∑ b(n) n^{−w} = ∏_p (1 − b(p) p^{−w} + p^{−2w})⁻¹`, whenever `∑ |b(n)| n^{−Re w}` converges:
each local series is a subseries. -/
theorem euler_of_summable (hb0 : b 0 = 0) {w : ℂ} (hsum : Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-w.re)) :
    HasProd (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
      (∑' n : ℕ, b n * (n : ℂ) ^ (-w)) := by
  set f : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-w) with hf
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
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos h, neg_re]
  have he := EulerProduct.eulerProduct_hasProd hf1 hmul hsumf hf0
  have hfun : (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹) =
      fun p : Nat.Primes => ∑' e, f ((p : ℕ) ^ e) := by
    funext p
    have hpp := p.2
    have hpt : ∀ e : ℕ, f ((p : ℕ) ^ e) = b ((p : ℕ) ^ e) * ((p : ℂ) ^ (-w)) ^ e := fun e => by
      simp only [hf]
      congr 1
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    have hloc_sum : Summable fun e : ℕ => b ((p : ℕ) ^ e) * ((p : ℂ) ^ (-w)) ^ e := by
      have h1 : Summable fun e : ℕ => ‖f ((p : ℕ) ^ e)‖ :=
        hsumf.comp_injective (Nat.pow_right_injective hpp.two_le)
      exact h1.of_norm.congr hpt
    have hloc := hb.local_hasSum_of_summable hpp hloc_sum
    rw [← hloc.tsum_eq]
    exact (tsum_congr hpt).symm
  rw [hfun]
  exact he

end HeckeRec

/-- `∑ |b(n)| n^{−σ}` converges when `∑ |b(n)|² n^{−σ}` does and `σ > 1`: `2|b| ≤ |b|² + 1`. -/
theorem summable_norm_of_sq {b : ℕ → ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hsq : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-σ) := by
  have hz : Summable fun n : ℕ => (n : ℝ) ^ (-σ) := Real.summable_nat_rpow.2 (by linarith)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((hsq.add hz).div_const 2)
  have hx : 0 ≤ (n : ℝ) ^ (-σ) := by positivity
  have h2 : 2 * ‖b n‖ ≤ ‖b n‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖b n‖ - 1)]
  have := mul_le_mul_of_nonneg_right h2 hx
  linarith

/-- Two normalized coefficient formulas for the same wave agree: `C₁' b'(n) = C₁ b(n)` for `n ≥ 1`, so with
`b(1) = b'(1) = 1` the normalizations are equal. -/
theorem norm_coeff_unique {ψ : ℂ → ℂ} {s : ℂ} {C₁ C₁' : ℂ} {b b' : ℕ → ℂ} (hC1 : C₁ ≠ 0)
    (hb1 : b 1 = 1) (hb1' : b' 1 = 1) (hb0 : b 0 = 0) (hb0' : b' 0 = 0)
    (hb : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y)
    (hb' : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁' * b' n * prof (s - 1 / 2) (freq n) y) :
    C₁' = C₁ ∧ b' = b := by
  have key : ∀ n : ℕ, 0 < n → C₁' * b' n = C₁ * b n := fun n hn => by
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    obtain ⟨y₀, hy₀, hP⟩ := prof_ne_zero (s - 1 / 2) (freq_pos hn')
    exact mul_right_cancel₀ hP ((hb' n hn y₀ hy₀).symm.trans (hb n hn y₀ hy₀))
  have hC : C₁' = C₁ := by simpa [hb1, hb1'] using key 1 one_pos
  refine ⟨hC, funext fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [hb0, hb0']
  · have := key n h
    rw [hC] at this
    exact mul_left_cancel₀ hC1 this

/-- **The `L`-function of an odd Hecke wave on `Re w > 1`.** With `C₁ ≠ 0` and `b` of `HeckeWave.euler`:
`∑ b(n) n^{−w}` converges absolutely and equals `∏_p (1 − b(p) p^{−w} + p^{−2w})⁻¹` for `Re w > 1`, and
`Λ(w) = ∫₀^∞ ∂_xψ(iy) y^{w−1} dy = 4πi C₁ (2π)^{−(w+½)} M(w + ½) ∑ b(n) n^{−(w−½)}` for `Re w > 3/2`. -/
theorem HeckeWave.euler_one {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ w : ℂ, 1 < w.re → Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-w.re)) ∧
      (∀ w : ℂ, 1 < w.re →
        HasProd (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
          (∑' n : ℕ, b n * (n : ℂ) ^ (-w))) ∧
      ∀ w : ℂ, 3 / 2 < w.re →
        mellin (gx ψ) w = 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
          ∑' n : ℕ, b n * (n : ℂ) ^ (-(w - 1 / 2)) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, -, hsq, -⟩ := h.symSq_bridge
  obtain ⟨C₁', b', -, hHR', hb0', hcoef', -, -, -, hent, hmel⟩ := h.lambda
  obtain ⟨hC, hbb⟩ := norm_coeff_unique hC1 hHR.one hHR'.one hb0 hb0' hcoef hcoef'
  rw [hC, hbb] at hmel
  have hsum : ∀ w : ℂ, 1 < w.re → Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-w.re) :=
    fun w hw => summable_norm_of_sq hw (hsq w.re hw)
  refine ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hsum, fun w hw => hHR.euler_of_summable hb0 (hsum w hw), ?_⟩
  -- the identity theorem on `Re w > 3/2`
  set ν := s - 1 / 2 with hν
  have hνre : ν.re = 0 := by simp [hν, h.half]
  set G : ℂ → ℂ := fun w => 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin ν (w + 1 / 2) with hG
  have hGd : ∀ w : ℂ, -1 / 2 < w.re → DifferentiableAt ℂ G w := by
    intro w hw
    have hz1 : 0 < ((w + 1 / 2 + ν) / 2).re := by simp [hνre]; linarith
    have hz2 : 0 < ((w + 1 / 2 - ν) / 2).re := by simp [hνre]; linarith
    have hg1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w + 1 / 2 + ν) / 2)) w :=
      (differentiableAt_Gamma_of_re_pos hz1).comp w (by fun_prop)
    have hg2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w + 1 / 2 - ν) / 2)) w :=
      (differentiableAt_Gamma_of_re_pos hz2).comp w (by fun_prop)
    have hc1 : DifferentiableAt ℂ (fun w : ℂ => ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2))) w :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => -(w + 1 / 2)) w).const_cpow
        (Or.inl (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)))
    have hc2 : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (w + 1 / 2 - 1)) w :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1 / 2 - 1) w).const_cpow (Or.inl two_ne_zero)
    simp only [hG, besselMellin]
    exact (((differentiableAt_const _).mul hc1).mul ((hc2.mul hg1).mul hg2))
  -- the `L`-series is `LSeries b`, analytic on `Re u > 1`
  have hLS : ∀ u : ℂ, ∑' n : ℕ, b n * (n : ℂ) ^ (-u) = LSeries b u := fun u => by
    rw [LSeries]
    exact tsum_congr fun n => (LSeries.term_def₀ hb0 u n).symm
  have habs : LSeries.abscissaOfAbsConv b ≤ (1 : ℝ) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    have h1 : Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-y) := by
      simpa using hsum (y : ℂ) (by simpa using hy)
    refine Summable.of_norm (h1.congr fun n => ?_)
    rw [LSeries.term_def₀ hb0, norm_mul]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [hb0]
    · rw [Complex.norm_natCast_cpow_of_pos hn]
      simp
  have hLa : AnalyticOnNhd ℂ (LSeries b) {u : ℂ | 1 < u.re} := fun u hu =>
    LSeries_analyticOnNhd b u (lt_of_le_of_lt habs (by exact_mod_cast hu))
  set U : Set ℂ := {w | 3 / 2 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set H : ℂ → ℂ := fun w => G w * LSeries b (w - 1 / 2) with hH
  have hHa : AnalyticOnNhd ℂ H U := by
    have hd : DifferentiableOn ℂ H U := by
      intro w hw
      have hw' : 3 / 2 < w.re := hw
      have hL0 : DifferentiableAt ℂ (LSeries b ∘ fun w : ℂ => w - 1 / 2) w :=
        ((hLa (w - 1 / 2) (by simp; linarith)).differentiableAt).comp w (by fun_prop)
      have hL : DifferentiableAt ℂ (fun w : ℂ => LSeries b (w - 1 / 2)) w := hL0
      exact ((hGd w (by linarith)).mul hL).differentiableWithinAt
    exact hd.analyticOnNhd hUo
  have hΛa : AnalyticOnNhd ℂ (mellin (gx ψ)) U :=
    DifferentiableOn.analyticOnNhd (fun w _ => (hent w).differentiableWithinAt) hUo
  have h5 : (5 : ℂ) ∈ U := by show (3 : ℝ) / 2 < (5 : ℂ).re; norm_num
  have hev : mellin (gx ψ) =ᶠ[𝓝 (5 : ℂ)] H := by
    have ho : IsOpen {w : ℂ | 9 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (9 : ℝ) / 2 < (5 : ℂ).re by norm_num)] with w hw
    rw [hmel w hw]
    simp only [hH, hG]
    rw [hLS]
  have hEq := hΛa.eqOn_of_preconnected_of_eventuallyEq hHa (convex_halfSpace_re_gt _).isPreconnected h5 hev
  intro w hw
  rw [hEq hw]
  simp only [hH, hG]
  rw [hLS]

end RH.BilliardBound
