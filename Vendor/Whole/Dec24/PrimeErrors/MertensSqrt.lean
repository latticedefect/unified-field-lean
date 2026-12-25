import Vendor.Whole.Dec24.PrimeErrors.InvZeta
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_vertical_line_shift
import Vendor.Whole.Nov01.Doors.Door4.Door4
import Theorems.Thm_RH_Thesis_MoebiusDoor_moebiusIntegral_differentiableOn
import Theorems.Thm_RH_Thesis_MoebiusDoor_zeta_mul_moebiusIntegral_eq_one
import Theorems.Thm_RH_Thesis_MoebiusDoor_riemannZeta_ne_zero_of_half_lt_re
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_mertens
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_mertens_exponent

/-!
# `M(x) = O(x^{½ + ε})`: the Mertens door read forwards

`RiemannHypothesis` gives `RH.Thesis.MoebiusDoor.MertensSqrt`: for every `ε > 0`, `|M(x)| ≤ C x^{½ + ε}` for `x ≥ 1`,
`M(x) = ∑_{n ≤ x} μ(n)` (Littlewood; Titchmarsh 14.25). This is the statement `RH.Door4.mertensSqrt_of_rh`, left as a `sorry` in
`Vendor/Whole/Nov01/Doors/Door4/Door4.lean`, proved here in the same words (`mertensSqrt_of_thesisRH`), and from the root
`RH.riemann_hypothesis` with no hypothesis (`mertensSqrt`). With the sealed door `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` it is an
equivalence (`rh_iff_mertensSqrt`), and the theorems that take `MertensSqrt` or a one-sided bound on `M` are stated without it.

Used by name, not proved again:
* `SelbergZeros.Perron.kernel` (the Perron integral of `y^s/(s(s + 1))`), `factor_int`, `height_int`, `avg_sub`, `avg_const`
  (`Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean`);
* `Zeta23.WeilEF.vertical_line_shift` (the shift of an absolutely convergent vertical integral);
* `RH.PrimeErrors.regularized_bounds` (`1/ζ(s) = O((1 + |t|)^ε)` on `Re s ≥ ½ + δ`, `InvZeta.lean`).

The join. `riesz_perron` is Perron's formula for the Riesz mean `∑_{n ≤ x} a(n)(x − n)` of any absolutely convergent Dirichlet
series at `2`. For `a = μ` at `x = N + 1` and `x = N` the difference is exactly `M(N)`, so `M(N)` is the integral of
`ζ(s)⁻¹ ((N+1)^{s+1} − N^{s+1})/(s(s+1))` on `Re s = 2` (`mertens_perron`), absolutely convergent. The kernel is
`O(N^{σ + θ} (1 + |t|)^{−1−θ})` (`kernel_diff_bound`), so on `Re s = ½ + δ` the integral is `O(N^{½ + δ + θ})`: no truncated Perron
formula is used.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeErrors

open Complex MeasureTheory Filter Topology
open SelbergZeros.Perron (line line_re line_im line_cont κ κ_diff factor avg)
open SelbergZeros.Zeta (regularized height height_ge height_pos)
open RH.Thesis.MoebiusDoor (mertens MertensSqrt moebiusIntegral)
open scoped ArithmeticFunction.Moebius

/-! ### Perron's formula for a Riesz mean -/

/-- One term of a Dirichlet series against the Perron factor: `a(n) n^{−s} · x^s/(s(s+1)) = a(n) · (x/n)^s/(s(s+1))`. -/
theorem term_mul_factor (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    LSeries.term a s n * factor x s = a n * factor (x / n) s := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (((x / (n : ℝ)) : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hp).ne'),
      ← ofReal_log (div_pos hx hp).le, Real.log_div hx.ne' hp.ne', ofReal_sub,
      ofReal_log hx.le, ofReal_log hp.le, ofReal_natCast, sub_mul, exp_sub,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  rw [LSeries.term_of_ne_zero hn.ne', factor, factor, he]
  ring

/-- **Perron's formula for a Riesz mean**: for a Dirichlet series `L(a, s)` absolutely convergent at `s = 2` and `x > 0`,
`x · (1/2π) ∫ L(a, 2 + it) x^{2+it}/((2+it)(3+it)) dt = ∑_{n ≤ x} a(n) (x − n)`. It is `SelbergZeros.Perron.kernel` summed over
`n`; for `a = Λ` it is `SelbergZeros.Perron.formula`. -/
theorem riesz_perron (a : ℕ → ℂ) (ha : LSeriesSummable a 2) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * avg (fun t => LSeries a (line 2 t) * factor x (line 2 t)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - n) := by
  set T : ℕ → ℝ → ℂ := fun n t => LSeries.term a (line 2 t) n * factor x (line 2 t) with hT
  have hint : ∀ n, Integrable (T n) := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hT, LSeries.term]
    · have h : 0 < x / n := by positivity
      rw [show T n = fun t => a n * factor (x / n) (line 2 t) from funext fun t => term_mul_factor a hx hn _]
      exact (SelbergZeros.Perron.factor_int h (by norm_num : (11 : ℝ) / 20 ≤ 2)).const_mul _
  have hnorm : ∀ n t, ‖T n t‖ = ‖LSeries.term a 2 n‖ * ‖factor x (line 2 t)‖ := by
    intro n t
    simp only [hT, norm_mul, LSeries.norm_term_eq, line_re, re_ofNat]
  have habs : Summable fun n => ∫ t : ℝ, ‖T n t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact (Summable.norm (show Summable (LSeries.term a 2) from ha)).mul_right _
  have hsum : HasSum (fun n => avg (T n)) (avg fun t => LSeries a (line 2 t) * factor x (line 2 t)) := by
    have hv := hasSum_integral_of_summable_integral_norm hint habs
    have he : (fun t => ∑' n, T n t) = fun t => LSeries a (line 2 t) * factor x (line 2 t) := by
      funext t
      have hi : HasSum (LSeries.term a (line 2 t)) (LSeries a (line 2 t)) :=
        ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp ha : LSeriesSummable a (line 2 t)).LSeriesHasSum
      exact (hi.mul_right _).tsum_eq
    rw [he] at hv
    exact hv.const_smul _
  have hterm : ∀ n, (x : ℂ) * avg (T n) = if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n * ((x : ℂ) - n) else 0 := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [avg, hT, LSeries.term]
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show T n = fun t => a n * factor (x / n) (line 2 t) from funext fun t => term_mul_factor a hx hn _,
      SelbergZeros.Perron.avg_const, SelbergZeros.Perron.kernel (div_pos hx hp) (by norm_num)]
    simp only [Finset.mem_Icc, Nat.succ_le_iff.mpr hn, true_and, Nat.le_floor_iff hx.le, one_lt_div hp]
    rcases lt_trichotomy (n : ℝ) x with h | h | h
    · rw [if_pos h, if_pos h.le]
      push_cast
      have hu := ofReal_ne_zero.mpr hx.ne'
      have hm : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    · simp [← h]
    · simp [not_le.mpr h, not_lt.mpr h.le]
  have hs : HasSum (fun n => (x : ℂ) * avg (T n)) (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x : ℂ) * avg (T n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [hterm, if_neg hn]
  rw [(hsum.mul_left (x : ℂ)).unique hs]
  exact Finset.sum_congr rfl fun n hn => by rw [hterm, if_pos hn]

/-- `M(N)` is a difference of two Riesz means of `μ`: `∑_{n ≤ N+1} μ(n)(N + 1 − n) − ∑_{n ≤ N} μ(n)(N − n) = M(N)`. -/
theorem mertens_eq_riesz_sub (N : ℕ) :
    ((mertens (N : ℝ) : ℤ) : ℂ) = ∑ n ∈ Finset.Icc 1 (N + 1), (μ n : ℂ) * (((N : ℂ) + 1) - n) -
      ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * ((N : ℂ) - n) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), mertens, Nat.floor_natCast, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  push_cast
  rw [sub_self, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun n _ => by ring

/-! ### The integrand -/

/-- `1/ζ` with its value `0` at the pole: `(s − 1)/Z(s)`, `Z(s) = (s − 1)ζ(s)` the pole-removed zeta function
`SelbergZeros.Zeta.regularized`. -/
def recip (s : ℂ) : ℂ := (s - 1) / regularized s

/-- `recip s = ζ(s)⁻¹` for `s ≠ 1`. -/
theorem recip_eq {s : ℂ} (hs : s ≠ 1) : recip s = (riemannZeta s)⁻¹ := by
  rw [recip, SelbergZeros.Zeta.regularized_eq hs, ← div_div, div_self (sub_ne_zero.mpr hs), one_div]

/-- For `Re s > 1`, `recip s = ∑ μ(n) n^{−s}`. -/
theorem recip_eq_LSeries {s : ℂ} (hs : 1 < s.re) : recip s = LSeries (fun n => (μ n : ℂ)) s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [recip_eq hs1]
  exact inv_eq_of_mul_eq_one_right h

/-- The Perron integrand of `M(N)`: `ζ(s)⁻¹ · ((N+1)^{s+1} − N^{s+1})/(s(s+1))`. -/
def mertensIntegrand (N : ℕ) (s : ℂ) : ℂ :=
  recip s * (κ s * (((N + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)))

/-- `1 + |Im s| ≤ 3 ‖s‖` for `Re s ≥ ½`. -/
theorem height_le {s : ℂ} (hs : 1 / 2 ≤ s.re) : height s.im ≤ 3 * ‖s‖ := by
  unfold height
  linarith [Complex.abs_im_le_norm s, Complex.re_le_norm s]

/-- `‖1/(s(s+1))‖ ≤ 9 (1 + |Im s|)^{−2}` for `Re s ≥ ½`. -/
theorem kappa_le {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖κ s‖ ≤ 9 * height s.im ^ (-(2 : ℝ)) := by
  have hp := height_pos s.im
  have hh := height_le hs
  have hu := height_le (show 1 / 2 ≤ (s + 1).re by rw [add_re, one_re]; linarith)
  rw [add_im, one_im, add_zero] at hu
  have hn : 0 < ‖s‖ := by linarith
  have hn' : 0 < ‖s + 1‖ := by linarith
  rw [κ, norm_inv, norm_mul, Real.rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul hh hu hp.le (by positivity)]

/-- `‖(N+1)^{s+1} − N^{s+1}‖ ≤ ‖s + 1‖ (N+1)^{Re s}` for `N ≥ 1`, `Re s ≥ 0`: the mean value inequality for `u ↦ u^{s+1}`. -/
theorem cpow_diff_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖((N + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖ ≤ ‖s + 1‖ * (N + 1 : ℝ) ^ s.re := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [add_re, one_re, zero_re] at this
    linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun u : ℝ => (u : ℂ) ^ (s + 1))
    (f' := fun u : ℝ => (s + 1) * (u : ℂ) ^ (s + 1 - 1)) (s := Set.Icc (N : ℝ) (N + 1)) (x := (N : ℝ)) (y := (N + 1 : ℝ))
    (C := ‖s + 1‖ * (N + 1 : ℝ) ^ s.re)
    (fun u hu => (hasDerivAt_ofReal_cpow_const (hN0.trans_le hu.1).ne' hs1).hasDerivWithinAt)
    (fun u hu => by
      have hu0 : 0 < u := hN0.trans_le hu.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, add_sub_cancel_right]
      gcongr
      exact hu.2)
    (convex_Icc _ _) (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  simpa using key

/-- **The kernel of `M(N)`**: for `N ≥ 1`, `Re s ≥ ½`, `0 ≤ θ ≤ 1`,
`‖((N+1)^{s+1} − N^{s+1})/(s(s+1))‖ ≤ 18 (N+1)^{Re s + θ} (1 + |Im s|)^{−(1+θ)}`. The geometric mean, with weights `1 − θ` and `θ`,
of the bound `cpow_diff_le` and the trivial bound `2 (N+1)^{Re s + 1}`. -/
theorem kernel_diff_bound {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 ≤ s.re) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖κ s * (((N + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1))‖ ≤
      18 * (N + 1 : ℝ) ^ (s.re + θ) * height s.im ^ (-(1 + θ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP : (0 : ℝ) < (N + 1 : ℝ) := by linarith
  have hp := height_pos s.im
  have hh := height_le hs
  have hu := height_le (show 1 / 2 ≤ (s + 1).re by rw [add_re, one_re]; linarith)
  rw [add_im, one_im, add_zero] at hu
  have hb0 : 0 < ‖s‖ := by linarith
  have ha0 : 0 < ‖s + 1‖ := by linarith
  set D : ℝ := ‖((N + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have h1 : D ≤ ‖s + 1‖ * (N + 1 : ℝ) ^ s.re := cpow_diff_le hN (by linarith)
  have h2 : D ≤ 2 * (N + 1 : ℝ) ^ (s.re + 1) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hP, Complex.norm_cpow_eq_rpow_re_of_pos hN0, add_re, one_re]
    have : (N : ℝ) ^ (s.re + 1) ≤ (N + 1 : ℝ) ^ (s.re + 1) := by gcongr; linarith
    linarith
  -- the geometric mean
  have h3 : D ≤ ‖s + 1‖ ^ (1 - θ) * 2 * (N + 1 : ℝ) ^ (s.re + θ) := by
    calc D = D ^ (1 - θ) * D ^ θ := by
          rw [← Real.rpow_add_of_nonneg hD0 (by linarith) hθ, sub_add_cancel, Real.rpow_one]
      _ ≤ (‖s + 1‖ * (N + 1 : ℝ) ^ s.re) ^ (1 - θ) * (2 * (N + 1 : ℝ) ^ (s.re + 1)) ^ θ := by
          gcongr
      _ = ‖s + 1‖ ^ (1 - θ) * (2 : ℝ) ^ θ * (N + 1 : ℝ) ^ (s.re + θ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le,
            show s.re + θ = s.re * (1 - θ) + (s.re + 1) * θ by ring, Real.rpow_add hP]
          ring
      _ ≤ ‖s + 1‖ ^ (1 - θ) * 2 * (N + 1 : ℝ) ^ (s.re + θ) := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1
  have h4 : ‖s + 1‖ ^ (1 - θ) = ‖s + 1‖ * ‖s + 1‖ ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add ha0, Real.rpow_one]
  have h5 : ‖s + 1‖ ^ (-θ) ≤ 3 * height s.im ^ (-θ) := by
    calc ‖s + 1‖ ^ (-θ) ≤ (height s.im / 3) ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = (3 : ℝ) ^ θ * height s.im ^ (-θ) := by
          rw [Real.div_rpow hp.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
      _ ≤ 3 * height s.im ^ (-θ) := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hθ1
  have h6 : ‖s‖⁻¹ ≤ 3 * (height s.im)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ hb0]
    linarith
  have h7 : height s.im ^ (-(1 + θ)) = (height s.im)⁻¹ * height s.im ^ (-θ) := by
    rw [neg_add, Real.rpow_add hp, Real.rpow_neg_one]
  rw [norm_mul, κ, norm_inv, norm_mul]
  calc (‖s‖ * ‖s + 1‖)⁻¹ * D
      ≤ (‖s‖ * ‖s + 1‖)⁻¹ * (‖s + 1‖ ^ (1 - θ) * 2 * (N + 1 : ℝ) ^ (s.re + θ)) := by gcongr
    _ = ‖s‖⁻¹ * ‖s + 1‖ ^ (-θ) * (2 * (N + 1 : ℝ) ^ (s.re + θ)) := by
        rw [h4]; field_simp
    _ ≤ (3 * (height s.im)⁻¹) * (3 * height s.im ^ (-θ)) * (2 * (N + 1 : ℝ) ^ (s.re + θ)) := by gcongr
    _ = 18 * (N + 1 : ℝ) ^ (s.re + θ) * height s.im ^ (-(1 + θ)) := by rw [h7]; ring

/-- When `ζ` has no zero right of `½`, `recip` is holomorphic on `Re s > ½`. -/
theorem recip_diff (h : SelbergZeros.Zeta.ZeroFree) {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ recip s :=
  (differentiableAt_id.sub_const 1).div (SelbergZeros.Zeta.entire s) (h s hs)

/-- When `ζ` has no zero right of `½`, the integrand of `M(N)` is holomorphic on `Re s > ½`. -/
theorem mertensIntegrand_diff (h : SelbergZeros.Zeta.ZeroFree) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (mertensIntegrand N) s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) s := fun x hx =>
    (differentiableAt_id.add_const 1).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  exact (recip_diff h hs).mul ((κ_diff (by linarith)).mul ((hpow _ (by linarith)).sub (hpow _ hN0)))

/-- `recip` on the strip: for `0 < δ ≤ 1`, `ε > 0`, `‖recip s‖ ≤ C (1 + |Im s|)^ε` on `½ + δ ≤ Re s ≤ 2` (the point `s = 1`
included). `regularized_bounds` divided by `‖Z(s)‖`. -/
theorem recip_bound (h : SelbergZeros.Zeta.ZeroFree) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → ‖recip s‖ ≤ C * height s.im ^ ε := by
  obtain ⟨C, hC, hb⟩ := regularized_bounds h hδ hδ1 hε
  refine ⟨C, hC, fun s hl hu => ?_⟩
  rw [recip, norm_div, div_le_iff₀ (norm_pos_iff.mpr (h s (by linarith)))]
  exact (hb s hl hu).1

/-- `t ↦ recip(2 + it) x^{2+it}/((2+it)(3+it))` is integrable, `x > 0`. -/
theorem recip_factor_int (h : SelbergZeros.Zeta.ZeroFree) {x : ℝ} (hx : 0 < x) :
    Integrable fun t => recip (line 2 t) * factor x (line 2 t) := by
  obtain ⟨C, hC, hb⟩ := recip_bound h one_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
  have hc : Continuous fun t => recip (line 2 t) * factor x (line 2 t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (((recip_diff h (by rw [line_re]; norm_num)).mul
        (SelbergZeros.Perron.factor_diff hx (by rw [line_re]; norm_num))).continuousAt.comp
          (line_cont 2).continuousAt : _)
  refine ((SelbergZeros.Perron.height_int (by norm_num : (1 : ℝ) < 3 / 2)).const_mul (C * (x ^ (2 : ℝ) * 9))).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1 := hb (line 2 t) (by rw [line_re]; norm_num) (by rw [line_re])
  have h2 := kappa_le (s := line 2 t) (by rw [line_re]; norm_num)
  rw [line_im] at h1 h2
  have hp := height_pos t
  rw [norm_mul, SelbergZeros.Perron.factor_norm hx]
  calc ‖recip (line 2 t)‖ * (x ^ (2 : ℝ) * ‖κ (line 2 t)‖)
      ≤ (C * height t ^ (1 / 2 : ℝ)) * (x ^ (2 : ℝ) * (9 * height t ^ (-(2 : ℝ)))) := by gcongr
    _ = C * (x ^ (2 : ℝ) * 9) * (height t ^ (1 / 2 : ℝ) * height t ^ (-(2 : ℝ))) := by ring
    _ = C * (x ^ (2 : ℝ) * 9) * height t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hp]; norm_num

/-- **Perron's formula for `M(N)`**, absolutely convergent: for `N ≥ 1`,
`M(N) = (1/2π) ∫ ζ(s)⁻¹ ((N+1)^{s+1} − N^{s+1})/(s(s+1)) dt`, `s = 2 + it`. The difference of `riesz_perron` for `μ` at `N + 1` and
`N`. -/
theorem mertens_perron (h : SelbergZeros.Zeta.ZeroFree) {N : ℕ} (hN : 1 ≤ N) :
    ((mertens (N : ℝ) : ℤ) : ℂ) = avg fun t => mertensIntegrand N (line 2 t) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by linarith
  have hmu : LSeriesSummable (fun n => (μ n : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)
  have hL : ∀ t, LSeries (fun n => (μ n : ℂ)) (line 2 t) = recip (line 2 t) := fun t =>
    (recip_eq_LSeries (by rw [line_re]; norm_num)).symm
  have h1 := riesz_perron _ hmu hN1
  have h2 := riesz_perron _ hmu hN0
  simp only [hL] at h1 h2
  have hfl : ⌊(N + 1 : ℝ)⌋₊ = N + 1 := by
    rw [show (N + 1 : ℝ) = ((N + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hfl] at h1
  rw [Nat.floor_natCast] at h2
  have e1 : ((N + 1 : ℝ) : ℂ) = (N : ℂ) + 1 := by push_cast; ring
  have e2 : ((N : ℝ) : ℂ) = (N : ℂ) := ofReal_natCast N
  rw [mertens_eq_riesz_sub]
  rw [← e1, ← e2, ← h1, ← h2, ← SelbergZeros.Perron.avg_const, ← SelbergZeros.Perron.avg_const,
    ← SelbergZeros.Perron.avg_sub ((recip_factor_int h hN1).const_mul _) ((recip_factor_int h hN0).const_mul _)]
  congr 1
  funext t
  rw [mertensIntegrand, factor, factor, Complex.cpow_add _ _ (ofReal_ne_zero.mpr hN1.ne'),
    Complex.cpow_add _ _ (ofReal_ne_zero.mpr hN0.ne'), Complex.cpow_one, Complex.cpow_one]
  ring

/-! ### The bound -/

/-- `(1 + |t|)^{−r} → 0` as `t → ±∞`, `r > 0`. -/
theorem height_rpow_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => height t ^ (-r)) atTop (𝓝 0) ∧ Tendsto (fun t => height t ^ (-r)) atBot (𝓝 0) :=
  ⟨(tendsto_rpow_neg_atTop hr).comp (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop),
    (tendsto_rpow_neg_atTop hr).comp (tendsto_atTop_add_const_left _ 1 tendsto_abs_atBot_atTop)⟩

/-- **`M(N) = O((N+1)^{½ + δ + θ})`** when `ζ` has no zero right of `½`, for `0 < δ ≤ 1`, `0 < θ ≤ 1`: `mertens_perron`, moved to
`Re s = ½ + δ` by `Zeta23.WeilEF.vertical_line_shift`, with `recip_bound` at `ε = θ/2` and `kernel_diff_bound`. -/
theorem mertens_nat_bound (h : SelbergZeros.Zeta.ZeroFree) {δ θ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → |(mertens (N : ℝ) : ℝ)| ≤ C * (N + 1 : ℝ) ^ (1 / 2 + δ + θ) := by
  obtain ⟨C, hC, hb⟩ := recip_bound h hδ hδ1 (half_pos hθ)
  set φ : ℝ → ℝ := fun t => height t ^ (-(1 + θ / 2)) with hφ
  have hφi : Integrable φ := SelbergZeros.Perron.height_int (by linarith)
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => (Real.rpow_pos_of_pos (height_pos t) _).le
  have hI0 : 0 ≤ ∫ t, φ t := integral_nonneg hφ0
  have hpt : ∀ N : ℕ, 1 ≤ N → ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖mertensIntegrand N s‖ ≤ 18 * C * (N + 1 : ℝ) ^ (s.re + θ) * φ s.im := by
    intro N hN s hl hu
    have hp := height_pos s.im
    rw [mertensIntegrand, norm_mul]
    calc ‖recip s‖ * ‖κ s * (((N + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1))‖
        ≤ (C * height s.im ^ (θ / 2)) * (18 * (N + 1 : ℝ) ^ (s.re + θ) * height s.im ^ (-(1 + θ))) :=
          mul_le_mul (hb s hl hu) (kernel_diff_bound hN (by linarith) hθ.le hθ1) (norm_nonneg _) (by positivity)
      _ = 18 * C * (N + 1 : ℝ) ^ (s.re + θ) * (height s.im ^ (θ / 2) * height s.im ^ (-(1 + θ))) := by ring
      _ = 18 * C * (N + 1 : ℝ) ^ (s.re + θ) * φ s.im := by
          rw [← Real.rpow_add hp, hφ]; ring_nf
  refine ⟨(2 * Real.pi)⁻¹ * (18 * C * ∫ t, φ t) + 1, by positivity, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith
  have hshift := Zeta23.WeilEF.vertical_line_shift (f := mertensIntegrand N) (a := 1 / 2 + δ) (b := 2) (by linarith)
    (fun s hl _ => mertensIntegrand_diff h hN (by linarith))
    (hφi.const_mul (18 * C * (N + 1 : ℝ) ^ (2 + θ)))
    (fun σ t hl hu => by
      have h1 := hpt N hN (σ + t * I) (by simpa using hl) (by simpa using hu)
      have hre : ((σ : ℂ) + t * I).re = σ := by simp
      have him : ((σ : ℂ) + t * I).im = t := by simp
      rw [hre, him] at h1
      refine h1.trans ?_
      have := hφ0 t
      gcongr)
    (by
      have ht := ((height_rpow_tendsto (by linarith : 0 < 1 + θ / 2)).1).const_mul (18 * C * (N + 1 : ℝ) ^ (2 + θ))
      rw [mul_zero] at ht
      exact ht)
    (by
      have ht := ((height_rpow_tendsto (by linarith : 0 < 1 + θ / 2)).2).const_mul (18 * C * (N + 1 : ℝ) ^ (2 + θ))
      rw [mul_zero] at ht
      exact ht)
  have hP := mertens_perron h hN
  rw [avg] at hP
  have hint : ‖∫ t : ℝ, mertensIntegrand N (((1 / 2 + δ : ℝ) : ℂ) + t * I)‖ ≤
      18 * C * (N + 1 : ℝ) ^ (1 / 2 + δ + θ) * ∫ t, φ t := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hφi.const_mul _) (Eventually.of_forall fun t => ?_)
    have h1 := hpt N hN (((1 / 2 + δ : ℝ) : ℂ) + t * I) (by simp) (by simp; linarith)
    have hre : (((1 / 2 + δ : ℝ) : ℂ) + t * I).re = 1 / 2 + δ := by simp
    have him : (((1 / 2 + δ : ℝ) : ℂ) + t * I).im = t := by simp
    rwa [hre, him] at h1
  have hnorm : |(mertens (N : ℝ) : ℝ)| = ‖((mertens (N : ℝ) : ℤ) : ℂ)‖ := (Complex.norm_intCast _).symm
  have hline : ∫ t : ℝ, mertensIntegrand N (line 2 t) =
      ∫ t : ℝ, mertensIntegrand N (((1 / 2 + δ : ℝ) : ℂ) + t * I) := hshift
  have hpow : 0 < (N + 1 : ℝ) ^ (1 / 2 + δ + θ) := by positivity
  rw [hnorm, hP, hline, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, mertensIntegrand N (((1 / 2 + δ : ℝ) : ℂ) + t * I)‖
      ≤ (2 * Real.pi)⁻¹ * (18 * C * (N + 1 : ℝ) ^ (1 / 2 + δ + θ) * ∫ t, φ t) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * (18 * C * ∫ t, φ t)) * (N + 1 : ℝ) ^ (1 / 2 + δ + θ) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ * (18 * C * ∫ t, φ t) + 1) * (N + 1 : ℝ) ^ (1 / 2 + δ + θ) := by
        gcongr; linarith

/-- **`MertensSqrt` from the zero-free half-plane**: if `ζ` has no zero right of `½`, then for every `ε > 0`,
`|M(x)| ≤ C x^{½ + ε}` for `x ≥ 1`. `mertens_nat_bound` at `N = ⌊x⌋`, `δ = θ = min(ε, 1)/2`. -/
theorem mertensSqrt_of_zeroFree (h : SelbergZeros.Zeta.ZeroFree) : MertensSqrt := by
  intro ε hε
  have hm0 : 0 < min ε 1 / 2 := by positivity
  have hm1 : min ε 1 / 2 ≤ 1 := by linarith [min_le_right ε 1]
  obtain ⟨C, hC, hb⟩ := mertens_nat_bound h hm0 hm1 hm0 hm1
  refine ⟨C * 2 ^ (1 / 2 + ε), by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hfl : mertens (⌊x⌋₊ : ℝ) = mertens x := by unfold mertens; rw [Nat.floor_natCast]
  have h1 := hb ⌊x⌋₊ hN
  rw [hfl] at h1
  have hle : (⌊x⌋₊ + 1 : ℝ) ≤ 2 * x := by linarith [Nat.floor_le hx0.le]
  have h1le : (1 : ℝ) ≤ (⌊x⌋₊ + 1 : ℝ) := by
    have : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  calc |(mertens x : ℝ)| ≤ C * (⌊x⌋₊ + 1 : ℝ) ^ (1 / 2 + min ε 1 / 2 + min ε 1 / 2) := h1
    _ ≤ C * (⌊x⌋₊ + 1 : ℝ) ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1le (by linarith [min_le_left ε 1])) hC.le
    _ ≤ C * (2 * x) ^ (1 / 2 + ε) := by gcongr
    _ = C * 2 ^ (1 / 2 + ε) * x ^ (1 / 2 + ε) := by
        rw [Real.mul_rpow (by norm_num) hx0.le]; ring

/-! ### The door, both ways -/

/-- **`RiemannHypothesis` gives `MertensSqrt`**: `|M(x)| ≤ C x^{½ + ε}` for `x ≥ 1`, for every `ε > 0`. -/
theorem mertensSqrt_of_rh (h : RiemannHypothesis) : MertensSqrt := mertensSqrt_of_zeroFree (zeroFree_of_rh h)

/-- The statement of `RH.Door4.mertensSqrt_of_rh`, the `sorry` of `Door4.lean`, proved: the thesis's form of RH gives
`MertensSqrt`. -/
theorem mertensSqrt_of_thesisRH (h : RH.Thesis.RiemannHypothesis) : MertensSqrt :=
  mertensSqrt_of_rh (RH.Door4.rh_of_thesisRH h)

/-- **`MertensSqrt` is a theorem**: for every `ε > 0` there is `C` with `|M(x)| ≤ C x^{½ + ε}` for all `x ≥ 1`. From the root
`RH.riemann_hypothesis`. -/
theorem mertensSqrt : MertensSqrt := mertensSqrt_of_rh RH.riemann_hypothesis

/-- **The Mertens door is an equivalence**: `RiemannHypothesis ↔ MertensSqrt`. Forwards `mertensSqrt_of_rh`, backwards the sealed
door `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` in Mathlib's form (`RH.Door4.rh_of_mertensSqrt_mathlib`). -/
theorem rh_iff_mertensSqrt : RiemannHypothesis ↔ MertensSqrt :=
  ⟨mertensSqrt_of_rh, RH.Door4.rh_of_mertensSqrt_mathlib⟩

/-- The same equivalence for the thesis's form of RH. -/
theorem thesisRH_iff_mertensSqrt : RH.Thesis.RiemannHypothesis ↔ MertensSqrt :=
  ⟨mertensSqrt_of_thesisRH, RH.Thesis.MoebiusDoor.rh_of_mertensSqrt⟩

/-! ### What took `MertensSqrt`, filled -/

/-- `F(s) = s ∫₁^∞ M(t) t^{−s−1} dt` is holomorphic on `Re s > ½`: `RH.Thesis.MoebiusDoor.moebiusIntegral_differentiableOn`
at `mertensSqrt`. -/
theorem moebiusIntegral_differentiableOn : DifferentiableOn ℂ moebiusIntegral {s : ℂ | 1 / 2 < s.re} :=
  RH.Thesis.MoebiusDoor.moebiusIntegral_differentiableOn mertensSqrt

/-- `ζ(s) · s ∫₁^∞ M(t) t^{−s−1} dt = 1` for `Re s > ½`, `s ≠ 1`: `RH.Thesis.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one` at
`mertensSqrt`. -/
theorem zeta_mul_moebiusIntegral_eq_one {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * moebiusIntegral s = 1 :=
  RH.Thesis.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one mertensSqrt hs hs1

/-- **`1/ζ(s) = s ∫₁^∞ M(t) t^{−s−1} dt` on the whole half-plane `Re s > ½`**, `s ≠ 1`. -/
theorem inv_zeta_eq_moebiusIntegral {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    (riemannZeta s)⁻¹ = moebiusIntegral s :=
  inv_eq_of_mul_eq_one_right (zeta_mul_moebiusIntegral_eq_one hs hs1)

/-- `ζ(s) ≠ 0` for `½ < Re s < 1`: `RH.Thesis.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re` at `mertensSqrt`. -/
theorem riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) : riemannZeta s ≠ 0 :=
  RH.Thesis.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re mertensSqrt hs hs1

/-! ### The one-sided doors read forwards -/

/-- `MertensSqrt` gives the input of the one-sided Mertens doors, for either sign, at every exponent. -/
theorem oneSided_of_mertensSqrt (h : MertensSqrt) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, _, hb⟩ := h ε hε
  refine ⟨C, 1, fun x hx => (le_abs_self _).trans ?_⟩
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [abs_mul, hs, one_mul]
  exact hb x hx

/-- **The one-sided bound on `M(x)`, a theorem**: for either sign `σ = ±1` and every `ε > 0`, `σ M(x) ≤ C x^{½ + ε}` for all large
`x`. It is the hypothesis of `RH.OneSided.riemannHypothesis_of_oneSided_mertens`, and at one `ε = e` that of
`RH.OneSided.zeta_ne_zero_of_oneSided_mertens_exponent`. -/
theorem oneSided_mertens (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + ε) :=
  oneSided_of_mertensSqrt mertensSqrt σ hσ

/-- **The one-sided Mertens door is an equivalence**: for either sign, `RiemannHypothesis` holds if and only if for every `ε > 0`,
`σ M(x) ≤ C x^{½ + ε}` for all large `x`. Backwards `RH.OneSided.riemannHypothesis_of_oneSided_mertens`. -/
theorem rh_iff_oneSided_mertens (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + ε) :=
  ⟨fun h => oneSided_of_mertensSqrt (mertensSqrt_of_rh h) σ hσ, RH.OneSided.riemannHypothesis_of_oneSided_mertens σ hσ⟩

/-- One side of `M` bounds both: if for one sign `σ M(x) ≤ C x^{½ + ε}` for all large `x`, for every `ε > 0`, then
`|M(x)| ≤ C x^{½ + ε}` for `x ≥ 1`, for every `ε > 0`. The one-sided door followed by `mertensSqrt_of_rh`. -/
theorem mertensSqrt_of_oneSided (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + ε)) : MertensSqrt :=
  mertensSqrt_of_rh (RH.OneSided.riemannHypothesis_of_oneSided_mertens σ hσ h)

/-- `RH.OneSided.zeta_ne_zero_of_oneSided_mertens_exponent` filled: with its bound supplied by `oneSided_mertens`, `ζ(s) ≠ 0` for
`Re s > ½ + e`, for every `e > 0`. -/
theorem zeta_ne_zero_of_exponent {e : ℝ} (he : 0 < e) {s : ℂ} (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 :=
  RH.OneSided.zeta_ne_zero_of_oneSided_mertens_exponent 1 (Or.inl rfl) e he (oneSided_mertens 1 (Or.inl rfl) e he) s hs

end RH.PrimeErrors

end

#print axioms RH.PrimeErrors.riesz_perron
#print axioms RH.PrimeErrors.kernel_diff_bound
#print axioms RH.PrimeErrors.recip_bound
#print axioms RH.PrimeErrors.mertens_perron
#print axioms RH.PrimeErrors.mertens_nat_bound
#print axioms RH.PrimeErrors.mertensSqrt_of_zeroFree
#print axioms RH.PrimeErrors.mertensSqrt_of_rh
#print axioms RH.PrimeErrors.mertensSqrt_of_thesisRH
#print axioms RH.PrimeErrors.mertensSqrt
#print axioms RH.PrimeErrors.rh_iff_mertensSqrt
#print axioms RH.PrimeErrors.thesisRH_iff_mertensSqrt
#print axioms RH.PrimeErrors.moebiusIntegral_differentiableOn
#print axioms RH.PrimeErrors.zeta_mul_moebiusIntegral_eq_one
#print axioms RH.PrimeErrors.inv_zeta_eq_moebiusIntegral
#print axioms RH.PrimeErrors.riemannZeta_ne_zero_of_half_lt_re
#print axioms RH.PrimeErrors.oneSided_mertens
#print axioms RH.PrimeErrors.rh_iff_oneSided_mertens
#print axioms RH.PrimeErrors.mertensSqrt_of_oneSided
#print axioms RH.PrimeErrors.zeta_ne_zero_of_exponent
