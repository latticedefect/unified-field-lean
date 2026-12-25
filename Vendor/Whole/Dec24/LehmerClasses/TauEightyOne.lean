import Vendor.Whole.Dec24.LehmerClasses.TauOneTwentyFive

/-!
# `τ(n) ≡ n² σ₇(n) + 9 n⁴ σ₃(n) − 9 n⁵ σ₁(n) (mod 3⁴)` at every `n`

In the coordinates `P = S₁`, `X = (S₃ − S₁)/3`, `Y = (S₅ − S₁)/3` (`fX3`, `fY3`; integral since `d³ ≡ d⁵ ≡ d (mod 3)`),
Ramanujan's equations have no `3` in their denominators:

* `2 θP = 2P − 4P² + 5X`, `10 θX = −20P² − 80PX − 5X + 7Y`, `14 θY = 220P² + 1600PX + 2400X² − 168PY − 5X + 7Y`

(`nfP1₃`, `nfX1₃`, `nfY1₃`, each times `70`), and so is `Δ`: `4Δ = 4P + 5X + 7Y + 400S₃² − 588S₅² + 32000S₃³`
(`nfD₃`). Differentiating gives `70ʲ θʲX` as an integer polynomial in `P, X, Y` (`nfP2₃` … `nfP5₃`, `nfX2₃` … `nfX4₃`).
Fermat on `n`, `n(n − 1)(n − 2) ≡ 0 (mod 3)`, gives `θ³f − 3θ²f + 2θf ∈ 3 ℤ[[q]]` (`theta_three_ff`). One
polynomial identity (`series_mod81`, checked by `linear_combination`) reads

`70⁵ (Δ − θ²S₇ − 9 θ⁴S₃ + 9 θ⁵P) = 81 Q + 27·70⁵ (X + Y − P³)(θ³P − 3θ²P + 2θP)`,

so `Δ − θ²S₇ − 9θ⁴S₃ + 9θ⁵P ∈ 81 ℤ[[q]]`. On coefficients: **`τ(n) ≡ n² σ₇(n) + 9 n⁴ σ₃(n) − 9 n⁵ σ₁(n) (mod 81)`**
for every `n` (`tauZ_mod81`; the weight-12 combination was found by solving on the coefficients, the Swinnerton-Dyer
congruence `τ(n) ≡ n⁻⁶¹⁰ σ₁₂₃₁(n) (mod 3⁶)` read mod `3⁴`). At a prime, `τ(p) ≡ p²(1 + p⁷) + 9p⁴(1 + p³) − 9p⁵(1 + p)`
(`tau_mod81_prime`), whose roots mod 81 are `0` and `−1` (`zmod81_root`): **`τ(p) = 0` forces `p ≡ −1 (mod 81)`**
(`tau_zero_mod81`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.LehmerClasses

open RH.RamanujanBlock (sZ tauZ)
open scoped ArithmeticFunction.sigma

/-! ## 1. The coordinates `X = (S₃ − S₁)/3`, `Y = (S₅ − S₁)/3` -/

/-- `X = (S₃ − S₁)/3`. -/
def fX3 : PowerSeries ℤ := PowerSeries.mk fun n => ((σ 3 n : ℤ) - σ 1 n) / 3

/-- `Y = (S₅ − S₁)/3`. -/
def fY3 : PowerSeries ℤ := PowerSeries.mk fun n => ((σ 5 n : ℤ) - σ 1 n) / 3

/-- **`S₃ = S₁ + 3X`** (`d³ ≡ d (mod 3)`). -/
theorem sZ3_eq_fX3 : sZ 3 = sZ 1 + 3 * fX3 := by
  ext n
  have hd := dvd_sigma_sub 3 (k := 3) (j := 1) (by norm_num) (by norm_num) (by norm_num) n
  push_cast at hd
  rw [map_add, RH.RamanujanBlock.coeff_ofNat_mul, coeff_sZ, coeff_sZ, fX3, PowerSeries.coeff_mk,
    Int.mul_ediv_cancel' hd]
  ring

/-- **`S₅ = S₁ + 3Y`** (`d⁵ ≡ d (mod 3)`). -/
theorem sZ5_eq_fY3 : sZ 5 = sZ 1 + 3 * fY3 := by
  ext n
  have hd := dvd_sigma_sub 3 (k := 5) (j := 1) (by norm_num) (by norm_num) (by norm_num) n
  push_cast at hd
  rw [map_add, RH.RamanujanBlock.coeff_ofNat_mul, coeff_sZ, coeff_sZ, fY3, PowerSeries.coeff_mk,
    Int.mul_ediv_cancel' hd]
  ring

/-- `θʲ X`. -/
def Xj (j : ℕ) : PowerSeries ℤ := theta^[j] fX3

/-- `θʲ Y`. -/
def Yj (j : ℕ) : PowerSeries ℤ := theta^[j] fY3

theorem theta_Xj (j : ℕ) : theta (Xj j) = Xj (j + 1) := (Function.iterate_succ_apply' theta j fX3).symm

theorem theta_Yj (j : ℕ) : theta (Yj j) = Yj (j + 1) := (Function.iterate_succ_apply' theta j fY3).symm

/-- **Fermat on `n`**: `θ³f − 3θ²f + 2θf ∈ 3 ℤ[[q]]` for every `f` (`n(n − 1)(n − 2) ≡ 0 (mod 3)`). -/
theorem theta_three_ff (f : PowerSeries ℤ) :
    ∃ Q : PowerSeries ℤ, theta^[3] f - 3 * theta^[2] f + 2 * theta f = 3 * Q := by
  have hz : ∀ x : ZMod 3, x ^ 3 - 3 * x ^ 2 + 2 * x = 0 := by decide
  have hd : ∀ n : ℕ, (3 : ℤ) ∣ (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 + 2 * n := fun n => by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 + 2 * n) 3).1 (by
      push_cast
      exact hz _)
    exact_mod_cast h
  refine ⟨PowerSeries.mk fun n => ((n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 + 2 * n) / 3 * PowerSeries.coeff n f, ?_⟩
  ext n
  have h3 := Int.ediv_mul_cancel (hd n)
  rw [map_add, map_sub, coeff_iterate_theta, RH.RamanujanBlock.coeff_ofNat_mul, coeff_iterate_theta,
    RH.RamanujanBlock.coeff_ofNat_mul, coeff_theta, RH.RamanujanBlock.coeff_ofNat_mul, PowerSeries.coeff_mk]
  linear_combination (-(PowerSeries.coeff n f)) * h3

/-! ## 2. Ramanujan's equations in `P, X, Y`, and their derivatives -/

/-- `70 θP = 70P − 140P² + 175X` (`rel_tP`, cancelling `3`). -/
theorem nfP1₃ : 70 * Pj 1 = 70 * Pj 0 + 175 * Xj 0 - 140 * Pj 0 ^ 2 := by
  have h := rel_tP
  rw [sZ3_eq_fX3] at h
  simp only [Pj, Xj, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 3 (by linear_combination 35 * h)

/-- `70 θX = −140P² − 560PX − 35X + 49Y` (`rel_tA − 5 rel_tP`, cancelling `9`). -/
theorem nfX1₃ : 70 * Xj 1 = 49 * Yj 0 - 35 * Xj 0 - 560 * Pj 0 * Xj 0 - 140 * Pj 0 ^ 2 := by
  have h := rel_tA
  have hP := rel_tP
  rw [sZ3_eq_fX3, sZ5_eq_fY3] at h
  rw [sZ3_eq_fX3] at hP
  simp only [theta_add, theta_ofNat_mul] at h
  simp only [Pj, Xj, Yj, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 9 (by linear_combination 7 * h - 35 * hP)

/-- `70 θY = 1100P² + 8000PX + 12000X² − 840PY − 25X + 35Y` (`rel_tB − 7 rel_tP`, cancelling `9`). -/
theorem nfY1₃ : 70 * Yj 1 = 35 * Yj 0 - 25 * Xj 0 + 8000 * Pj 0 * Xj 0 - 840 * Pj 0 * Yj 0 + 1100 * Pj 0 ^ 2
    + 12000 * Xj 0 ^ 2 := by
  have h := rel_tB
  have hP := rel_tP
  rw [sZ3_eq_fX3, sZ5_eq_fY3] at h
  rw [sZ3_eq_fX3] at hP
  simp only [theta_add, theta_ofNat_mul] at h
  simp only [Pj, Xj, Yj, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 9 (by linear_combination 5 * h - 35 * hP)

/-- `4900 θ^2P`. -/
theorem nfP2₃ : 4900 * Pj 2 =
    4900 * Pj 0 + 6125 * Xj 0 + 8575 * Yj 0 - 147000 * Pj 0 * Xj 0 - 53900 * Pj 0 ^ 2
    + 39200 * Pj 0 ^ 3 := by
  have h := congrArg theta nfP1₃
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Xj, theta_Yj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 70 * h + (70 - 280 * Pj 0) * nfP1₃ + (175) * nfX1₃

/-- `4900 θ^2X`. -/
theorem nfX2₃ : 4900 * Xj 2 =
    343000 * Pj 0 * Xj 0 - 68600 * Pj 0 * Yj 0 + 39200 * Pj 0 ^ 2 + 490000 * Xj 0 ^ 2
    + 392000 * Pj 0 ^ 2 * Xj 0 + 117600 * Pj 0 ^ 3 := by
  have h := congrArg theta nfX1₃
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Xj, theta_Yj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 70 * h + (-(280 * Pj 0) - 560 * Xj 0) * nfP1₃ + (-(35) - 560 * Pj 0) * nfX1₃ + (49) * nfY1₃

/-- `343000 θ^3P`. -/
theorem nfP3₃ : 343000 * Pj 3 =
    343000 * Pj 0 + 428750 * Xj 0 + 600250 * Yj 0 + 41160000 * Pj 0 * Xj 0
    - 14406000 * Pj 0 * Yj 0 + 343000 * Pj 0 ^ 2 + 77175000 * Xj 0 ^ 2 + 123480000 * Pj 0 ^ 2 * Xj 0
    + 43904000 * Pj 0 ^ 3 - 16464000 * Pj 0 ^ 4 := by
  have h := congrArg theta nfP2₃
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Xj, theta_Yj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 70 * h + (4900 - 107800 * Pj 0 - 147000 * Xj 0 + 117600 * Pj 0 ^ 2) * nfP1₃ + (6125
    - 147000 * Pj 0) * nfX1₃ + (8575) * nfY1₃

/-- `343000 θ^3X`. -/
theorem nfX3₃ : 343000 * Xj 3 =
    27440000 * Pj 0 * Xj 0 + 9604000 * Pj 0 * Yj 0 + 5488000 * Pj 0 ^ 2
    + 36015000 * Xj 0 * Yj 0 + 25725000 * Xj 0 ^ 2 - 1234800000 * Pj 0 * Xj 0 ^ 2 - 823200000 * Pj 0 ^ 2 * Xj 0
    + 86436000 * Pj 0 ^ 2 * Yj 0 - 109760000 * Pj 0 ^ 3 - 329280000 * Pj 0 ^ 3 * Xj 0 - 104272000 * Pj 0 ^ 4 := by
  have h := congrArg theta nfX2₃
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Xj, theta_Yj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 70 * h + (78400 * Pj 0 + 343000 * Xj 0 - 68600 * Yj 0 + 784000 * Pj 0 * Xj 0
    + 352800 * Pj 0 ^ 2) * nfP1₃ + (343000 * Pj 0 + 980000 * Xj 0 + 392000 * Pj 0 ^ 2) * nfX1₃
    + (-(68600 * Pj 0)) * nfY1₃

/-- `24010000 θ^4P`. -/
theorem nfP4₃ : 24010000 * Pj 4 =
    24010000 * Pj 0 + 30012500 * Xj 0 + 42017500 * Yj 0 + 6482700000 * Pj 0 * Xj 0
    + 600250000 * Pj 0 ^ 2 + 5042100000 * Xj 0 * Yj 0 + 9003750000 * Xj 0 ^ 2 - 216090000000 * Pj 0 * Xj 0 ^ 2
    - 129654000000 * Pj 0 ^ 2 * Xj 0 + 20168400000 * Pj 0 ^ 2 * Yj 0 - 12485200000 * Pj 0 ^ 3
    - 115248000000 * Pj 0 ^ 3 * Xj 0 - 40336800000 * Pj 0 ^ 4 + 9219840000 * Pj 0 ^ 5 := by
  have h := congrArg theta nfP3₃
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Xj, theta_Yj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 70 * h + (343000 + 686000 * Pj 0 + 41160000 * Xj 0 - 14406000 * Yj 0 + 246960000 * Pj 0 * Xj 0
    + 131712000 * Pj 0 ^ 2 - 65856000 * Pj 0 ^ 3) * nfP1₃ + (428750 + 41160000 * Pj 0 + 154350000 * Xj 0
    + 123480000 * Pj 0 ^ 2) * nfX1₃ + (600250 - 14406000 * Pj 0) * nfY1₃

/-- `24010000 θ^4X`. -/
theorem nfX4₃ : 24010000 * Xj 4 =
    2641100000 * Pj 0 * Xj 0 + 2352980000 * Pj 0 * Yj 0 + 768320000 * Pj 0 ^ 2
    + 4201750000 * Xj 0 * Yj 0 + 2100875000 * Xj 0 ^ 2 + 1764735000 * Yj 0 ^ 2 - 141178800000 * Pj 0 * Xj 0 * Yj 0
    + 86436000000 * Pj 0 * Xj 0 ^ 2 - 56183400000 * Pj 0 ^ 2 * Xj 0 - 39664520000 * Pj 0 ^ 2 * Yj 0
    - 17863440000 * Pj 0 ^ 3 + 216090000000 * Xj 0 ^ 3 + 2420208000000 * Pj 0 ^ 2 * Xj 0 ^ 2
    + 1598105600000 * Pj 0 ^ 3 * Xj 0 - 112943040000 * Pj 0 ^ 3 * Yj 0 + 227230640000 * Pj 0 ^ 4
    + 322694400000 * Pj 0 ^ 4 * Xj 0 + 104491520000 * Pj 0 ^ 5 := by
  have h := congrArg theta nfX3₃
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Xj, theta_Yj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 70 * h + (10976000 * Pj 0 + 27440000 * Xj 0 + 9604000 * Yj 0 - 1646400000 * Pj 0 * Xj 0
    + 172872000 * Pj 0 * Yj 0 - 329280000 * Pj 0 ^ 2 - 1234800000 * Xj 0 ^ 2 - 987840000 * Pj 0 ^ 2 * Xj 0
    - 417088000 * Pj 0 ^ 3) * nfP1₃ + (27440000 * Pj 0 + 51450000 * Xj 0 + 36015000 * Yj 0 - 2469600000 * Pj 0 * Xj 0
    - 823200000 * Pj 0 ^ 2 - 329280000 * Pj 0 ^ 3) * nfX1₃ + (9604000 * Pj 0 + 36015000 * Xj 0
    + 86436000 * Pj 0 ^ 2) * nfY1₃

/-- `1680700000 θ^5P`. -/
theorem nfP5₃ : 1680700000 * Pj 5 =
    1680700000 * Pj 0 + 2100875000 * Xj 0 + 2941225000 * Yj 0
    + 756315000000 * Pj 0 * Xj 0 + 282357600000 * Pj 0 * Yj 0 + 122691100000 * Pj 0 ^ 2 + 882367500000 * Xj 0 * Yj 0
    + 882367500000 * Xj 0 ^ 2 + 247062900000 * Yj 0 ^ 2 - 21176820000000 * Pj 0 * Xj 0 * Yj 0
    - 15126300000000 * Pj 0 * Xj 0 ^ 2 - 22185240000000 * Pj 0 ^ 2 * Xj 0 - 3529470000000 * Pj 0 ^ 2 * Yj 0
    - 3697540000000 * Pj 0 ^ 3 + 22689450000000 * Xj 0 ^ 3 + 453789000000000 * Pj 0 ^ 2 * Xj 0 ^ 2
    + 282357600000000 * Pj 0 ^ 3 * Xj 0 - 28235760000000 * Pj 0 ^ 3 * Yj 0 + 34286280000000 * Pj 0 ^ 4
    + 121010400000000 * Pj 0 ^ 4 * Xj 0 + 41950272000000 * Pj 0 ^ 5 - 6453888000000 * Pj 0 ^ 6 := by
  have h := congrArg theta nfP4₃
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Xj, theta_Yj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 70 * h + (24010000 + 1200500000 * Pj 0 + 6482700000 * Xj 0 - 259308000000 * Pj 0 * Xj 0
    + 40336800000 * Pj 0 * Yj 0 - 37455600000 * Pj 0 ^ 2 - 216090000000 * Xj 0 ^ 2 - 345744000000 * Pj 0 ^ 2 * Xj 0
    - 161347200000 * Pj 0 ^ 3 + 46099200000 * Pj 0 ^ 4) * nfP1₃ + (30012500 + 6482700000 * Pj 0 + 18007500000 * Xj 0
    + 5042100000 * Yj 0 - 432180000000 * Pj 0 * Xj 0 - 129654000000 * Pj 0 ^ 2 - 115248000000 * Pj 0 ^ 3) * nfX1₃
    + (42017500 + 5042100000 * Xj 0 + 20168400000 * Pj 0 ^ 2) * nfY1₃

/-- `4Δ`, from `1728 Δ = (1 + 240S₃)³ − (1 − 504S₅)²` (`rel_D`, cancelling `432`). -/
theorem nfD₃ : 4 * deltaZ =
    4 * Pj 0 + 5 * Xj 0 + 7 * Yj 0 + 2400 * Pj 0 * Xj 0 - 3528 * Pj 0 * Yj 0
    - 188 * Pj 0 ^ 2 + 3600 * Xj 0 ^ 2 - 5292 * Yj 0 ^ 2 + 864000 * Pj 0 * Xj 0 ^ 2 + 288000 * Pj 0 ^ 2 * Xj 0
    + 32000 * Pj 0 ^ 3 + 864000 * Xj 0 ^ 3 := by
  have h := rel_D
  rw [sZ3_eq_fX3, sZ5_eq_fY3] at h
  simp only [Pj, Xj, Yj, Function.iterate_zero, id_eq]
  exact cancel_ofNat 432 (by linear_combination h)

/-- `4900 θ²S₇`, from `θ²S₇ = θ²S₃ + 240 (θS₃)² + 240 S₃ θ²S₃` (`theta_theta_sZ7`). -/
theorem nfS72₃ : 4900 * theta (theta (sZ 7)) =
    4900 * Pj 0 + 6125 * Xj 0 + 8575 * Yj 0 + 8232000 * Pj 0 * Xj 0
    + 6791400 * Pj 0 * Yj 0 + 2415700 * Pj 0 ^ 2 + 11113200 * Xj 0 * Yj 0 + 7056000 * Xj 0 ^ 2 + 5186160 * Yj 0 ^ 2
    - 266716800 * Pj 0 * Xj 0 * Yj 0 + 931392000 * Pj 0 * Xj 0 ^ 2 + 183456000 * Pj 0 ^ 2 * Xj 0
    - 88905600 * Pj 0 ^ 2 * Yj 0 - 3136000 * Pj 0 ^ 3 + 1058400000 * Xj 0 ^ 3 + 1524096000 * Pj 0 ^ 2 * Xj 0 ^ 2
    + 1016064000 * Pj 0 ^ 3 * Xj 0 + 169344000 * Pj 0 ^ 4 := by
  rw [theta_theta_sZ7, sZ3_eq_fX3]
  simp only [theta_add, theta_ofNat_mul]
  have e1 : theta (sZ 1) = Pj 1 := rfl
  have e2 : theta (theta (sZ 1)) = Pj 2 := rfl
  have e3 : theta fX3 = Xj 1 := rfl
  have e4 : theta (theta fX3) = Xj 2 := rfl
  have e5 : sZ 1 = Pj 0 := rfl
  have e6 : fX3 = Xj 0 := rfl
  rw [e2, e4, e1, e3, e5, e6]
  linear_combination (1 + 240 * (Pj 0 + 3 * Xj 0)) * (nfP2₃ + 3 * nfX2₃) + 240 * (70 * (Pj 1 + 3 * Xj 1) + (70 * Pj 0
    + 175 * Xj 0 - 140 * Pj 0 ^ 2) + 3 * (49 * Yj 0 - 35 * Xj 0 - 560 * Pj 0 * Xj 0 - 140 * Pj 0 ^ 2)) * (nfP1₃
    + 3 * nfX1₃)

/-! ## 3. The congruence -/

/-- **`70⁵ (Δ − θ²S₇ − 9 θ⁴S₃ + 9 θ⁵P) ∈ 81 ℤ[[q]]`.** -/
theorem series_mod81 : ∃ Q : PowerSeries ℤ,
    1680700000 * (deltaZ - theta (theta (sZ 7)) - 9 * theta^[4] (sZ 3) + 9 * Pj 5) = 81 * Q := by
  obtain ⟨QP, hQP⟩ := theta_three_ff (sZ 1)
  change Pj 3 - 3 * Pj 2 + 2 * Pj 1 = 3 * QP at hQP
  have e : theta^[4] (sZ 3) = Pj 4 + 3 * Xj 4 := by
    rw [sZ3_eq_fX3]
    simp only [Pj, Xj, Function.iterate_succ_apply', Function.iterate_zero, id_eq, theta_add, theta_ofNat_mul]
  rw [e]
  refine ⟨1976503200000 * Pj 0 * Xj 0 * Yj 0 - 50421000000 * Pj 0 * Xj 0 - 70589400000 * Pj 0 * Yj 0
    - 20168400000 * Pj 0 ^ 2 - 85715700000 * Xj 0 * Yj 0 - 33614000000 * Xj 0 ^ 2 - 61177480000 * Yj 0 ^ 2
    - 1596665000000 * Pj 0 * Xj 0 ^ 2 + 23529800000 * Pj 0 * Yj 0 ^ 2 + 554631000000 * Pj 0 ^ 2 * Xj 0
    + 736146600000 * Pj 0 ^ 2 * Yj 0 + 282357600000 * Pj 0 ^ 3 - 126052500000 * Xj 0 ^ 2 * Yj 0
    - 2647102500000 * Xj 0 ^ 3 - 201684000000 * Pj 0 ^ 2 * Xj 0 * Yj 0 - 12706092000000 * Pj 0 ^ 2 * Xj 0 ^ 2
    - 9379146350000 * Pj 0 ^ 3 * Xj 0 - 562194150000 * Pj 0 ^ 3 * Yj 0 - 1895829600000 * Pj 0 ^ 4
    + 126052500000 * Pj 0 ^ 3 * Xj 0 ^ 2 + 6060604200000 * Pj 0 ^ 4 * Xj 0 + 3361400000 * Pj 0 ^ 4 * Yj 0
    + 2168103000000 * Pj 0 ^ 5 + 201684000000 * Pj 0 ^ 5 * Xj 0 - 658834400000 * Pj 0 ^ 6 - 26891200000 * Pj 0 ^ 7
    + 1680700000 * (Xj 0 + Yj 0 - Pj 0 ^ 3) * QP, ?_⟩
  linear_combination 420175000 * nfD₃ - 343000 * nfS72₃ - 630 * nfP4₃ - 1890 * nfX4₃ + 9 * nfP5₃ + 45378900000 * (Xj 0
    + Yj 0 - Pj 0 ^ 3) * hQP - 132300 * (Xj 0 + Yj 0 - Pj 0 ^ 3) * nfP3₃ + 27783000 * (Xj 0 + Yj 0 - Pj 0 ^ 3) * nfP2₃
    - 1296540000 * (Xj 0 + Yj 0 - Pj 0 ^ 3) * nfP1₃

/-- **`τ(n) ≡ n² σ₇(n) + 9 n⁴ σ₃(n) − 9 n⁵ σ₁(n) (mod 81)`** for every `n`. -/
theorem tauZ_mod81 (n : ℕ) :
    (81 : ℤ) ∣ tauZ n - (n : ℤ) ^ 2 * σ 7 n - 9 * (n : ℤ) ^ 4 * σ 3 n + 9 * (n : ℤ) ^ 5 * σ 1 n := by
  have h := dvd_of_series (m := 81) (c := 1680700000) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    series_mod81 n
  have e : PowerSeries.coeff n (deltaZ - theta (theta (sZ 7)) - 9 * theta^[4] (sZ 3) + 9 * Pj 5) =
      tauZ n - (n : ℤ) ^ 2 * σ 7 n - 9 * (n : ℤ) ^ 4 * σ 3 n + 9 * (n : ℤ) ^ 5 * σ 1 n := by
    rw [map_add, map_sub, map_sub, coeff_deltaZ, coeff_theta_theta, RH.RamanujanBlock.coeff_ofNat_mul,
      RH.RamanujanBlock.coeff_ofNat_mul, coeff_iterate_theta, Pj, coeff_iterate_theta, coeff_sZ, coeff_sZ, coeff_sZ]
    ring
  rwa [e] at h

/-- **`τ(p) ≡ p² (1 + p⁷) + 9 p⁴ (1 + p³) − 9 p⁵ (1 + p) (mod 81)`** at every prime. -/
theorem tau_mod81_prime {p : ℕ} (hp : p.Prime) :
    (81 : ℤ) ∣ RH.Rank16Holonomy.tau p -
      ((p : ℤ) ^ 2 * (1 + (p : ℤ) ^ 7) + 9 * (p : ℤ) ^ 4 * (1 + (p : ℤ) ^ 3) - 9 * (p : ℤ) ^ 5 * (1 + p)) := by
  rw [tau_eq_tauZ hp.pos]
  have h := tauZ_mod81 p
  rw [RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp] at h
  push_cast at h
  convert h using 1
  ring

set_option maxRecDepth 100000 in
attribute [local instance 2000] ZMod.decidableEq in
/-- The roots of `x²(1 + x⁷) + 9x⁴(1 + x³) − 9x⁵(1 + x)` in `ℤ/81` that are `−1` mod 27. -/
theorem zmod81_root : ∀ x : ZMod 81,
    x ^ 2 * (1 + x ^ 7) + 9 * x ^ 4 * (1 + x ^ 3) - 9 * x ^ 5 * (1 + x) = 0 → x.val % 3 = 0 ∨ x.val = 80 := by
  decide

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 81)`.** -/
theorem tau_zero_mod81 {p : ℕ} (hp : p.Prime) (h0 : RH.Rank16Holonomy.tau p = 0) : p % 81 = 80 := by
  have h := tau_mod81_prime hp
  rw [h0] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 81).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : (p : ZMod 81) ^ 2 * (1 + (p : ZMod 81) ^ 7) + 9 * (p : ZMod 81) ^ 4 * (1 + (p : ZMod 81) ^ 3) -
      9 * (p : ZMod 81) ^ 5 * (1 + (p : ZMod 81)) = 0 := by
    linear_combination -hz
  rcases zmod81_root _ hx with h1 | h1 <;> rw [ZMod.val_natCast] at h1
  · exfalso
    have h3 : 3 ∣ p := by omega
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h3).symm
    subst hp3
    rw [RH.Rank16Holonomy.tau_three_vendored] at h0
    norm_num at h0
  · exact h1

end RH.LehmerClasses
