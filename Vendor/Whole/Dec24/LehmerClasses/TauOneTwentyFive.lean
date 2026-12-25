import Vendor.Whole.Dec24.LehmerClasses.TauFortyNine

/-!
# `τ(n) ≡ 16 n σ₉(n) − 15 n⁵ σ₁(n) (mod 5³)` at every `n`

In the coordinates `P = S₁`, `A = S₃`, `W = (S₅ − S₁)/5` (`fW5`, integral since `d⁵ ≡ d (mod 5)`, `sZ5_eq_fW5`),
Ramanujan's equations (`rel_tP`, `rel_tA`, `rel_tB`) have no `5` in their denominators:

* `6 θP = P − 12P² + 5A`, `6 θA = 2A + 4P − 48PA + 21W`, `42 θW = 3P + 21W − 84P² − 504PW − 3A + 480A²`

(`nfP1`, `nfA1`, `nfW1`, each times `42`). Differentiating gives `42ʲ θʲX` as an integer polynomial in `P, A, W` for
`X = P, A, W`, `j ≤ 5` (`nfP2` … `nfW5`). Fermat on `n` gives `θ⁵f − θf ∈ 5 ℤ[[q]]` for every `f` (`theta_five_sub`).
One polynomial identity (`series_mod125`, checked by `linear_combination`) then reads, with `L = 2⁶·3⁵·7⁵·11`,

`L (Δ − 16 θS₉ + 15 θ⁵P) = 125 Q + 100 L ((1 + P)(θ⁵A − θA) + A (θ⁵P − θP))`,

so `Δ − 16 θS₉ + 15 θ⁵P ∈ 125 ℤ[[q]]`. On coefficients: **`τ(n) ≡ 16 n σ₉(n) − 15 n⁵ σ₁(n) (mod 125)`** for every `n`
(`tauZ_mod125`; a weight-12 form of Swinnerton-Dyer's `τ(n) ≡ n⁻³⁰ σ₇₁(n) (mod 5³)`, `5 ∤ n`, found by solving for the
divisor-sum combination on the coefficients). At a prime, `τ(p) ≡ 16p(1 + p⁹) − 15p⁵(1 + p) (mod 125)`
(`tau_mod125_prime`), whose only roots mod 125 are `0` and `−1` (`zmod125_root`): **`τ(p) = 0` forces
`p ≡ −1 (mod 125)`** (`tau_zero_mod125`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.LehmerClasses

open RH.RamanujanBlock (sZ tauZ)
open scoped ArithmeticFunction.sigma

/-! ## 1. The coordinate `W = (S₅ − S₁)/5` and its derivatives -/

theorem theta_pow_four (f : PowerSeries ℤ) : theta (f ^ 4) = 4 * f ^ 3 * theta f := by
  rw [show f ^ 4 = f ^ 3 * f by ring, theta_mul, theta_pow_three]; ring

theorem theta_pow_five (f : PowerSeries ℤ) : theta (f ^ 5) = 5 * f ^ 4 * theta f := by
  rw [show f ^ 5 = f ^ 4 * f by ring, theta_mul, theta_pow_four]; ring

theorem theta_pow_six (f : PowerSeries ℤ) : theta (f ^ 6) = 6 * f ^ 5 * theta f := by
  rw [show f ^ 6 = f ^ 5 * f by ring, theta_mul, theta_pow_five]; ring

/-- `W = (S₅ − S₁)/5`. -/
def fW5 : PowerSeries ℤ := PowerSeries.mk fun n => ((σ 5 n : ℤ) - σ 1 n) / 5

/-- **`S₅ = S₁ + 5W`** (`d⁵ ≡ d (mod 5)`, `dvd_sigma_sub`). -/
theorem sZ5_eq_fW5 : sZ 5 = sZ 1 + 5 * fW5 := by
  ext n
  have hd := dvd_sigma_sub 5 (k := 5) (j := 1) (by norm_num) (by norm_num) (by norm_num) n
  push_cast at hd
  rw [map_add, RH.RamanujanBlock.coeff_ofNat_mul, coeff_sZ, coeff_sZ, fW5, PowerSeries.coeff_mk,
    Int.mul_ediv_cancel' hd]
  ring

/-- `θʲ W`. -/
def Wj (j : ℕ) : PowerSeries ℤ := theta^[j] fW5

theorem theta_Wj (j : ℕ) : theta (Wj j) = Wj (j + 1) := (Function.iterate_succ_apply' theta j fW5).symm

/-- **Fermat on `n`**: `θ⁵f − θf ∈ 5 ℤ[[q]]` for every `f` (`n⁵ ≡ n (mod 5)`). -/
theorem theta_five_sub (f : PowerSeries ℤ) : ∃ Q : PowerSeries ℤ, theta^[5] f - theta f = 5 * Q := by
  have hd : ∀ n : ℕ, (5 : ℤ) ∣ (n : ℤ) ^ 5 - n := fun n => by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ 5 - n) 5).1 (by push_cast; rw [ZMod.pow_card, sub_self])
    exact_mod_cast h
  refine ⟨PowerSeries.mk fun n => ((n : ℤ) ^ 5 - n) / 5 * PowerSeries.coeff n f, ?_⟩
  ext n
  rw [map_sub, coeff_iterate_theta, coeff_theta, RH.RamanujanBlock.coeff_ofNat_mul, PowerSeries.coeff_mk,
    ← mul_assoc, Int.mul_ediv_cancel' (hd n)]
  ring

/-! ## 2. Ramanujan's equations in `P, A, W`, and their derivatives -/

/-- `42 θP = 7 (P − 12P² + 5A)` (`rel_tP`). -/
theorem nfP1 : 42 * Pj 1 = 35 * Aj 0 + 7 * Pj 0 - 84 * Pj 0 ^ 2 := by
  simp only [Pj, Aj, Function.iterate_one, Function.iterate_zero, id_eq]
  linear_combination 7 * rel_tP

/-- `42 θA = 7 (2A + 4P − 48PA + 21W)` (`rel_tA` with `S₅ = S₁ + 5W`, cancelling `5`). -/
theorem nfA1 : 42 * Aj 1 = 14 * Aj 0 + 28 * Pj 0 + 147 * Wj 0 - 336 * Pj 0 * Aj 0 := by
  have h := rel_tA
  rw [sZ5_eq_fW5] at h
  simp only [Pj, Aj, Wj, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 5 (by linear_combination 7 * h)

/-- `42 θW = 3P + 21W − 84P² − 504PW − 3A + 480A²` (`rel_tB − 7 rel_tP` with `S₅ = S₁ + 5W`, cancelling `5`). -/
theorem nfW1 : 42 * Wj 1 = 3 * Pj 0 - 3 * Aj 0 + 21 * Wj 0 + 480 * Aj 0 ^ 2 - 504 * Pj 0 * Wj 0 - 84 * Pj 0 ^ 2 := by
  have h := rel_tB
  rw [sZ5_eq_fW5] at h
  simp only [theta_add, theta_ofNat_mul] at h
  simp only [Pj, Aj, Wj, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 5 (by linear_combination h - 7 * rel_tP)

/-- `1764 θ^2P`. -/
theorem nfP2 : 1764 * Pj 2 =
    735 * Aj 0 + 1029 * Pj 0 + 5145 * Wj 0 - 17640 * Pj 0 * Aj 0 - 1764 * Pj 0 ^ 2
    + 14112 * Pj 0 ^ 3 := by
  have h := congrArg theta nfP1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (7 - 168 * Pj 0) * nfP1 + (35) * nfA1

/-- `1764 θ^2A`. -/
theorem nfA2 : 1764 * Aj 2 =
    735 * Aj 0 + 1029 * Pj 0 + 5145 * Wj 0 + 58800 * Aj 0 ^ 2 - 11760 * Pj 0 * Aj 0
    - 123480 * Pj 0 * Wj 0 - 24108 * Pj 0 ^ 2 + 141120 * Pj 0 ^ 2 * Aj 0 := by
  have h := congrArg theta nfA1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (28 - 336 * Aj 0) * nfP1 + (14 - 336 * Pj 0) * nfA1 + (147) * nfW1

/-- `1764 θ^2W`. -/
theorem nfW2 : 1764 * Wj 2 =
    123480 * Aj 0 * Wj 0 + 23520 * Aj 0 ^ 2 + 23520 * Pj 0 * Aj 0 - 24696 * Pj 0 * Wj 0
    - 4704 * Pj 0 ^ 2 - 564480 * Pj 0 * Aj 0 ^ 2 + 296352 * Pj 0 ^ 2 * Wj 0 + 56448 * Pj 0 ^ 3 := by
  have h := congrArg theta nfW1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (3 - 168 * Pj 0 - 504 * Wj 0) * nfP1 + (960 * Aj 0 - 3) * nfA1 + (21
    - 504 * Pj 0) * nfW1

/-- `74088 θ^3P`. -/
theorem nfP3 : 74088 * Pj 3 =
    30870 * Aj 0 + 43218 * Pj 0 + 216090 * Wj 0 + 1852200 * Aj 0 ^ 2
    - 740880 * Pj 0 * Aj 0 - 5186160 * Pj 0 * Wj 0 - 1037232 * Pj 0 ^ 2 + 8890560 * Pj 0 ^ 2 * Aj 0
    + 592704 * Pj 0 ^ 3 - 3556224 * Pj 0 ^ 4 := by
  have h := congrArg theta nfP2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (1029 - 17640 * Aj 0 - 3528 * Pj 0 + 42336 * Pj 0 ^ 2) * nfP1 + (735
    - 17640 * Pj 0) * nfA1 + (5145) * nfW1

/-- `74088 θ^3A`. -/
theorem nfA3 : 74088 * Aj 3 =
    30870 * Aj 0 + 43218 * Pj 0 + 216090 * Wj 0 + 12965400 * Aj 0 * Wj 0
    + 3704400 * Aj 0 ^ 2 + 1481760 * Pj 0 * Aj 0 - 7779240 * Pj 0 * Wj 0 - 1555848 * Pj 0 ^ 2
    - 88905600 * Pj 0 * Aj 0 ^ 2 + 8890560 * Pj 0 ^ 2 * Aj 0 + 93350880 * Pj 0 ^ 2 * Wj 0 + 18373824 * Pj 0 ^ 3
    - 71124480 * Pj 0 ^ 3 * Aj 0 := by
  have h := congrArg theta nfA2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (1029 - 11760 * Aj 0 - 48216 * Pj 0 - 123480 * Wj 0 + 282240 * Pj 0 * Aj 0) * nfP1
    + (735 + 117600 * Aj 0 - 11760 * Pj 0 + 141120 * Pj 0 ^ 2) * nfA1 + (5145 - 123480 * Pj 0) * nfW1

/-- `74088 θ^3W`. -/
theorem nfW3 : 74088 * Wj 3 =
    10372320 * Aj 0 * Wj 0 + 1111320 * Aj 0 ^ 2 + 1926288 * Pj 0 * Aj 0
    + 6223392 * Pj 0 * Wj 0 + 518616 * Pj 0 ^ 2 + 18151560 * Wj 0 ^ 2 + 39513600 * Aj 0 ^ 3
    - 248935680 * Pj 0 * Aj 0 * Wj 0 - 47416320 * Pj 0 * Aj 0 ^ 2 - 46823616 * Pj 0 ^ 2 * Aj 0
    + 24893568 * Pj 0 ^ 2 * Wj 0 + 4939200 * Pj 0 ^ 3 + 568995840 * Pj 0 ^ 2 * Aj 0 ^ 2 - 199148544 * Pj 0 ^ 3 * Wj 0
    - 39118464 * Pj 0 ^ 4 := by
  have h := congrArg theta nfW2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (23520 * Aj 0 - 9408 * Pj 0 - 24696 * Wj 0 - 564480 * Aj 0 ^ 2 + 592704 * Pj 0 * Wj 0
    + 169344 * Pj 0 ^ 2) * nfP1 + (47040 * Aj 0 + 23520 * Pj 0 + 123480 * Wj 0 - 1128960 * Pj 0 * Aj 0) * nfA1
    + (123480 * Aj 0 - 24696 * Pj 0 + 296352 * Pj 0 ^ 2) * nfW1

/-- `3111696 θ^4P`. -/
theorem nfP4 : 3111696 * Pj 4 =
    1296540 * Aj 0 + 1815156 * Pj 0 + 9075780 * Wj 0 + 363031200 * Aj 0 * Wj 0
    + 129654000 * Aj 0 ^ 2 + 20744640 * Pj 0 * Aj 0 - 363031200 * Pj 0 * Wj 0 - 72606240 * Pj 0 ^ 2
    - 3111696000 * Pj 0 * Aj 0 ^ 2 + 622339200 * Pj 0 ^ 2 * Aj 0 + 4356374400 * Pj 0 ^ 2 * Wj 0 + 871274880 * Pj 0 ^ 3
    - 4978713600 * Pj 0 ^ 3 * Aj 0 - 248935680 * Pj 0 ^ 4 + 1194891264 * Pj 0 ^ 5 := by
  have h := congrArg theta nfP3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (43218 - 740880 * Aj 0 - 2074464 * Pj 0 - 5186160 * Wj 0 + 17781120 * Pj 0 * Aj 0
    + 1778112 * Pj 0 ^ 2 - 14224896 * Pj 0 ^ 3) * nfP1 + (30870 + 3704400 * Aj 0 - 740880 * Pj 0
    + 8890560 * Pj 0 ^ 2) * nfA1 + (216090 - 5186160 * Pj 0) * nfW1

/-- `3111696 θ^4A`. -/
theorem nfA4 : 3111696 * Aj 4 =
    1296540 * Aj 0 + 1815156 * Pj 0 + 9075780 * Wj 0 + 1270609200 * Aj 0 * Wj 0
    + 220411800 * Aj 0 ^ 2 + 181515600 * Pj 0 * Aj 0 + 254121840 * Pj 0 * Wj 0 - 25412184 * Pj 0 ^ 2
    + 1905913800 * Wj 0 ^ 2 + 3111696000 * Aj 0 ^ 3 - 30494620800 * Pj 0 * Aj 0 * Wj 0 - 8712748800 * Pj 0 * Aj 0 ^ 2
    - 4792011840 * Pj 0 ^ 2 * Aj 0 + 9148386240 * Pj 0 ^ 2 * Wj 0 + 1829677248 * Pj 0 ^ 3
    + 104552985600 * Pj 0 ^ 2 * Aj 0 ^ 2 - 6970199040 * Pj 0 ^ 3 * Aj 0 - 73187089920 * Pj 0 ^ 3 * Wj 0
    - 14463163008 * Pj 0 ^ 4 + 41821194240 * Pj 0 ^ 4 * Aj 0 := by
  have h := congrArg theta nfA3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (43218 + 1481760 * Aj 0 - 3111696 * Pj 0 - 7779240 * Wj 0 - 88905600 * Aj 0 ^ 2
    + 17781120 * Pj 0 * Aj 0 + 186701760 * Pj 0 * Wj 0 + 55121472 * Pj 0 ^ 2 - 213373440 * Pj 0 ^ 2 * Aj 0) * nfP1
    + (30870 + 7408800 * Aj 0 + 1481760 * Pj 0 + 12965400 * Wj 0 - 177811200 * Pj 0 * Aj 0 + 8890560 * Pj 0 ^ 2
    - 71124480 * Pj 0 ^ 3) * nfA1 + (216090 + 12965400 * Aj 0 - 7779240 * Pj 0 + 93350880 * Pj 0 ^ 2) * nfW1

/-- `3111696 θ^4W`. -/
theorem nfW4 : 3111696 * Wj 4 =
    798668640 * Aj 0 * Wj 0 + 67420080 * Aj 0 ^ 2 + 151435872 * Pj 0 * Aj 0
    + 856753632 * Pj 0 * Wj 0 + 79866864 * Pj 0 ^ 2 + 2287096560 * Wj 0 ^ 2 + 26138246400 * Aj 0 ^ 2 * Wj 0
    + 4978713600 * Aj 0 ^ 3 - 31365895680 * Pj 0 * Aj 0 * Wj 0 + 1369146240 * Pj 0 * Aj 0 ^ 2
    - 54890317440 * Pj 0 * Wj 0 ^ 2 - 5949562752 * Pj 0 ^ 2 * Aj 0 - 19690812288 * Pj 0 ^ 2 * Wj 0
    - 1742549760 * Pj 0 ^ 3 - 119489126400 * Pj 0 * Aj 0 ^ 3 + 376390748160 * Pj 0 ^ 2 * Aj 0 * Wj 0
    + 71693475840 * Pj 0 ^ 2 * Aj 0 ^ 2 + 71494327296 * Pj 0 ^ 3 * Aj 0 - 25092716544 * Pj 0 ^ 3 * Wj 0
    - 5028500736 * Pj 0 ^ 4 - 573547806720 * Pj 0 ^ 3 * Aj 0 ^ 2 + 150556299264 * Pj 0 ^ 4 * Wj 0
    + 29872281600 * Pj 0 ^ 5 := by
  have h := congrArg theta nfW3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (1926288 * Aj 0 + 1037232 * Pj 0 + 6223392 * Wj 0 - 248935680 * Aj 0 * Wj 0
    - 47416320 * Aj 0 ^ 2 - 93647232 * Pj 0 * Aj 0 + 49787136 * Pj 0 * Wj 0 + 14817600 * Pj 0 ^ 2
    + 1137991680 * Pj 0 * Aj 0 ^ 2 - 597445632 * Pj 0 ^ 2 * Wj 0 - 156473856 * Pj 0 ^ 3) * nfP1 + (2222640 * Aj 0
    + 1926288 * Pj 0 + 10372320 * Wj 0 + 118540800 * Aj 0 ^ 2 - 94832640 * Pj 0 * Aj 0 - 248935680 * Pj 0 * Wj 0
    - 46823616 * Pj 0 ^ 2 + 1137991680 * Pj 0 ^ 2 * Aj 0) * nfA1 + (10372320 * Aj 0 + 6223392 * Pj 0 + 36303120 * Wj 0
    - 248935680 * Pj 0 * Aj 0 + 24893568 * Pj 0 ^ 2 - 199148544 * Pj 0 ^ 3) * nfW1

/-- `130691232 θ^5P`. -/
theorem nfP5 : 130691232 * Pj 5 =
    54454680 * Aj 0 + 76236552 * Pj 0 + 381182760 * Wj 0 + 38118276000 * Aj 0 * Wj 0
    + 7623655200 * Aj 0 ^ 2 + 4356374400 * Pj 0 * Aj 0 - 1524731040 * Pj 0 * Wj 0 - 2439569664 * Pj 0 ^ 2
    + 53365586400 * Wj 0 ^ 2 + 65345616000 * Aj 0 ^ 3 - 914838624000 * Pj 0 * Aj 0 * Wj 0
    - 326728080000 * Pj 0 * Aj 0 ^ 2 - 117622108800 * Pj 0 ^ 2 * Aj 0 + 457419312000 * Pj 0 ^ 2 * Wj 0
    + 91483862400 * Pj 0 ^ 3 + 3920736960000 * Pj 0 ^ 2 * Aj 0 ^ 2 - 522764928000 * Pj 0 ^ 3 * Aj 0
    - 3659354496000 * Pj 0 ^ 3 * Wj 0 - 731870899200 * Pj 0 ^ 4 + 3136589568000 * Pj 0 ^ 4 * Aj 0
    + 125463582720 * Pj 0 ^ 5 - 501854330880 * Pj 0 ^ 6 := by
  have h := congrArg theta nfP4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (1815156 + 20744640 * Aj 0 - 145212480 * Pj 0 - 363031200 * Wj 0 - 3111696000 * Aj 0 ^ 2
    + 1244678400 * Pj 0 * Aj 0 + 8712748800 * Pj 0 * Wj 0 + 2613824640 * Pj 0 ^ 2 - 14936140800 * Pj 0 ^ 2 * Aj 0
    - 995742720 * Pj 0 ^ 3 + 5974456320 * Pj 0 ^ 4) * nfP1 + (1296540 + 259308000 * Aj 0 + 20744640 * Pj 0
    + 363031200 * Wj 0 - 6223392000 * Pj 0 * Aj 0 + 622339200 * Pj 0 ^ 2 - 4978713600 * Pj 0 ^ 3) * nfA1 + (9075780
    + 363031200 * Aj 0 - 363031200 * Pj 0 + 4356374400 * Pj 0 ^ 2) * nfW1

/-- `130691232 θ^5A`. -/
theorem nfA5 : 130691232 * Aj 5 =
    54454680 * Aj 0 + 76236552 * Pj 0 + 381182760 * Wj 0
    + 106731172800 * Aj 0 * Wj 0 + 13069123200 * Aj 0 ^ 2 + 16989860160 * Pj 0 * Aj 0 + 76236552000 * Pj 0 * Wj 0
    + 4574193120 * Pj 0 ^ 2 + 266827932000 * Wj 0 ^ 2 + 2134623456000 * Aj 0 ^ 2 * Wj 0 + 435637440000 * Aj 0 ^ 3
    - 4269246912000 * Pj 0 * Aj 0 * Wj 0 - 313658956800 * Pj 0 * Aj 0 ^ 2 - 6403870368000 * Pj 0 * Wj 0 ^ 2
    - 731870899200 * Pj 0 ^ 2 * Aj 0 - 1707698764800 * Pj 0 ^ 2 * Wj 0 - 85384938240 * Pj 0 ^ 3
    - 10455298560000 * Pj 0 * Aj 0 ^ 3 + 51230962944000 * Pj 0 ^ 2 * Aj 0 * Wj 0
    + 14637417984000 * Pj 0 ^ 2 * Aj 0 ^ 2 + 8782450790400 * Pj 0 ^ 3 * Aj 0 - 10246192588800 * Pj 0 ^ 3 * Wj 0
    - 2049238517760 * Pj 0 ^ 4 - 117099343872000 * Pj 0 ^ 3 * Aj 0 ^ 2 + 5854967193600 * Pj 0 ^ 4 * Aj 0
    + 61477155532800 * Pj 0 ^ 4 * Wj 0 + 12178331762688 * Pj 0 ^ 5 - 28103842529280 * Pj 0 ^ 5 * Aj 0 := by
  have h := congrArg theta nfA4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (1815156 + 181515600 * Aj 0 - 50824368 * Pj 0 + 254121840 * Wj 0
    - 30494620800 * Aj 0 * Wj 0 - 8712748800 * Aj 0 ^ 2 - 9584023680 * Pj 0 * Aj 0 + 18296772480 * Pj 0 * Wj 0
    + 5489031744 * Pj 0 ^ 2 + 209105971200 * Pj 0 * Aj 0 ^ 2 - 20910597120 * Pj 0 ^ 2 * Aj 0
    - 219561269760 * Pj 0 ^ 2 * Wj 0 - 57852652032 * Pj 0 ^ 3 + 167284776960 * Pj 0 ^ 3 * Aj 0) * nfP1 + (1296540
    + 440823600 * Aj 0 + 181515600 * Pj 0 + 1270609200 * Wj 0 + 9335088000 * Aj 0 ^ 2 - 17425497600 * Pj 0 * Aj 0
    - 30494620800 * Pj 0 * Wj 0 - 4792011840 * Pj 0 ^ 2 + 209105971200 * Pj 0 ^ 2 * Aj 0 - 6970199040 * Pj 0 ^ 3
    + 41821194240 * Pj 0 ^ 4) * nfA1 + (9075780 + 1270609200 * Aj 0 + 254121840 * Pj 0 + 3811827600 * Wj 0
    - 30494620800 * Pj 0 * Aj 0 + 9148386240 * Pj 0 ^ 2 - 73187089920 * Pj 0 ^ 3) * nfW1

/-- `130691232 θ^5W`. -/
theorem nfW5 : 130691232 * Wj 5 =
    64038703680 * Aj 0 * Wj 0 + 4792011840 * Aj 0 ^ 2 + 12372103296 * Pj 0 * Aj 0
    + 82335476160 * Pj 0 * Wj 0 + 7928601408 * Pj 0 ^ 2 + 213462345600 * Wj 0 ^ 2 + 5763483331200 * Aj 0 * Wj 0 ^ 2
    + 4574193120000 * Aj 0 ^ 2 * Wj 0 + 561972297600 * Aj 0 ^ 3 - 1170993438720 * Pj 0 * Aj 0 * Wj 0
    + 588110544000 * Pj 0 * Aj 0 ^ 2 - 9605805552000 * Pj 0 * Wj 0 ^ 2 - 438599774592 * Pj 0 ^ 2 * Aj 0
    - 3659354496000 * Pj 0 ^ 2 * Wj 0 - 347638677120 * Pj 0 ^ 3 + 8364238848000 * Aj 0 ^ 4
    - 109780634880000 * Pj 0 * Aj 0 ^ 2 * Wj 0 - 20910597120000 * Pj 0 * Aj 0 ^ 3
    + 65868380928000 * Pj 0 ^ 2 * Aj 0 * Wj 0 - 13330505664000 * Pj 0 ^ 2 * Aj 0 ^ 2
    + 115269666624000 * Pj 0 ^ 2 * Wj 0 ^ 2 + 12650911257600 * Pj 0 ^ 3 * Aj 0 + 42448512153600 * Pj 0 ^ 3 * Wj 0
    + 3878915765760 * Pj 0 ^ 4 + 250927165440000 * Pj 0 ^ 2 * Aj 0 ^ 3 - 526947047424000 * Pj 0 ^ 3 * Aj 0 * Wj 0
    - 100370866176000 * Pj 0 ^ 3 * Aj 0 ^ 2 - 100998184089600 * Pj 0 ^ 4 * Aj 0 + 26347352371200 * Pj 0 ^ 4 * Wj 0
    + 5294563190784 * Pj 0 ^ 5 + 602225197056000 * Pj 0 ^ 4 * Aj 0 ^ 2 - 126467291381760 * Pj 0 ^ 5 * Wj 0
    - 25193087410176 * Pj 0 ^ 6 := by
  have h := congrArg theta nfW4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (151435872 * Aj 0 + 159733728 * Pj 0 + 856753632 * Wj 0 - 31365895680 * Aj 0 * Wj 0
    + 1369146240 * Aj 0 ^ 2 - 11899125504 * Pj 0 * Aj 0 - 39381624576 * Pj 0 * Wj 0 - 5227649280 * Pj 0 ^ 2
    - 54890317440 * Wj 0 ^ 2 - 119489126400 * Aj 0 ^ 3 + 752781496320 * Pj 0 * Aj 0 * Wj 0
    + 143386951680 * Pj 0 * Aj 0 ^ 2 + 214482981888 * Pj 0 ^ 2 * Aj 0 - 75278149632 * Pj 0 ^ 2 * Wj 0
    - 20114002944 * Pj 0 ^ 3 - 1720643420160 * Pj 0 ^ 2 * Aj 0 ^ 2 + 602225197056 * Pj 0 ^ 3 * Wj 0
    + 149361408000 * Pj 0 ^ 4) * nfP1 + (134840160 * Aj 0 + 151435872 * Pj 0 + 798668640 * Wj 0
    + 52276492800 * Aj 0 * Wj 0 + 14936140800 * Aj 0 ^ 2 + 2738292480 * Pj 0 * Aj 0 - 31365895680 * Pj 0 * Wj 0
    - 5949562752 * Pj 0 ^ 2 - 358467379200 * Pj 0 * Aj 0 ^ 2 + 143386951680 * Pj 0 ^ 2 * Aj 0
    + 376390748160 * Pj 0 ^ 2 * Wj 0 + 71494327296 * Pj 0 ^ 3 - 1147095613440 * Pj 0 ^ 3 * Aj 0) * nfA1
    + (798668640 * Aj 0 + 856753632 * Pj 0 + 4574193120 * Wj 0 + 26138246400 * Aj 0 ^ 2 - 31365895680 * Pj 0 * Aj 0
    - 109780634880 * Pj 0 * Wj 0 - 19690812288 * Pj 0 ^ 2 + 376390748160 * Pj 0 ^ 2 * Aj 0 - 25092716544 * Pj 0 ^ 3
    + 150556299264 * Pj 0 ^ 4) * nfW1

/-- `1728 Δ = (1 + 240A)³ − (1 − 504(P + 5W))²` (`rel_D`). -/
theorem nfD : 1728 * deltaZ = (1 + 240 * Aj 0) ^ 3 - (1 - 504 * (Pj 0 + 5 * Wj 0)) ^ 2 := by
  have h := rel_D
  rw [sZ5_eq_fW5] at h
  simpa only [Pj, Aj, Wj, Function.iterate_zero, id_eq] using h

/-- `462 θS₉`, from `11 S₉ = 21S₅ − 10S₃ + 5040 S₃S₅` (`sZ9_eq`). -/
theorem nfS91 : 462 * theta (sZ 9) =
    (21 + 5040 * Aj 0) * (35 * Aj 0 + 7 * Pj 0 - 84 * Pj 0 ^ 2) + (105
    + 25200 * Aj 0) * (3 * Pj 0 - 3 * Aj 0 + 21 * Wj 0 + 480 * Aj 0 ^ 2 - 504 * Pj 0 * Wj 0 - 84 * Pj 0 ^ 2)
    + (5040 * Pj 0 + 25200 * Wj 0 - 10) * (14 * Aj 0 + 28 * Pj 0 + 147 * Wj 0 - 336 * Pj 0 * Aj 0) := by
  have h0 : 11 * sZ 9 = 21 * (Pj 0 + 5 * Wj 0) - 10 * Aj 0 + 5040 * (Aj 0 * (Pj 0 + 5 * Wj 0)) := by
    have h := sZ9_eq
    rw [sZ5_eq_fW5] at h
    simpa only [Pj, Aj, Wj, Function.iterate_zero, id_eq] using h
  have h := congrArg theta h0
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_Pj, theta_Aj, theta_Wj, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 42 * h + (21 + 5040 * Aj 0) * nfP1 + (105 + 25200 * Aj 0) * nfW1 +
    (5040 * Pj 0 + 25200 * Wj 0 - 10) * nfA1

/-! ## 3. The congruence -/

/-- **`2⁶·3⁵·7⁵·11 (Δ − 16 θS₉ + 15 θ⁵P) ∈ 125 ℤ[[q]]`.** -/
theorem series_mod125 : ∃ Q : PowerSeries ℤ,
    2875207104 * (deltaZ - 16 * theta (sZ 9) + 15 * Pj 5) = 125 * Q := by
  obtain ⟨QA, hQA⟩ := theta_five_sub (sZ 3)
  obtain ⟨QP, hQP⟩ := theta_five_sub (sZ 1)
  change Aj 5 - Aj 1 = 5 * QA at hQA
  change Pj 5 - Pj 1 = 5 * QP at hQP
  refine ⟨261382464 * Pj 0 - 261382464 * Aj 0 + 1829677248 * Wj 0 - 2487141272448 * Aj 0 * Wj 0
    - 327076589952 * Aj 0 ^ 2 - 454282722432 * Pj 0 * Aj 0 - 2488361057280 * Pj 0 * Wj 0 - 194120043264 * Pj 0 ^ 2
    - 7590721009536 * Wj 0 ^ 2 - 939234320640 * Aj 0 * Wj 0 ^ 2 - 38240254483200 * Aj 0 ^ 2 * Wj 0
    - 17080472747520 * Aj 0 ^ 3 + 87734243826432 * Pj 0 * Aj 0 * Wj 0 + 4351146750720 * Pj 0 * Aj 0 ^ 2
    + 108011946873600 * Pj 0 * Wj 0 ^ 2 + 15663779792640 * Pj 0 ^ 2 * Aj 0 + 29921321928960 * Pj 0 ^ 2 * Wj 0
    + 1663786510848 * Pj 0 ^ 3 - 1150082841600 * Aj 0 ^ 4 - 21468213043200 * Pj 0 * Aj 0 ^ 2 * Wj 0
    + 182096449920000 * Pj 0 * Aj 0 ^ 3 - 834576782054400 * Pj 0 ^ 2 * Aj 0 * Wj 0
    - 239677264189440 * Pj 0 ^ 2 * Aj 0 ^ 2 + 112708118476800 * Pj 0 ^ 2 * Wj 0 ^ 2
    - 144680421473280 * Pj 0 ^ 3 * Aj 0 + 200727791953920 * Pj 0 ^ 3 * Wj 0 + 35637233651712 * Pj 0 ^ 4
    + 115008284160000 * Pj 0 ^ 2 * Aj 0 ^ 3 - 837260308684800 * Pj 0 ^ 3 * Aj 0 * Wj 0
    + 1812530558361600 * Pj 0 ^ 3 * Aj 0 ^ 2 - 236457032232960 * Pj 0 ^ 4 * Aj 0 - 901664947814400 * Pj 0 ^ 4 * Wj 0
    - 177940817252352 * Pj 0 ^ 5 + 2005744475750400 * Pj 0 ^ 4 * Aj 0 ^ 2 + 389372046852096 * Pj 0 ^ 5 * Aj 0
    - 1081997937377280 * Pj 0 ^ 5 * Wj 0 - 215663534456832 * Pj 0 ^ 6 + 503460264738816 * Pj 0 ^ 6 * Aj 0
    + 11500828416 * ((1 + Pj 0) * QA + Aj 0 * QP), ?_⟩
  linear_combination 287520710400 * (1 + Pj 0) * hQA + 287520710400 * Aj 0 * hQP + 1663893 * nfD -
    99574272 * nfS91 + (330 - 2200 * Aj 0) * nfP5 + 6845731200 * Aj 0 * nfP1 - 2200 * (1 + Pj 0) * nfA5 +
    6845731200 * (1 + Pj 0) * nfA1

/-- **`τ(n) ≡ 16 n σ₉(n) − 15 n⁵ σ₁(n) (mod 125)`** for every `n`. -/
theorem tauZ_mod125 (n : ℕ) : (125 : ℤ) ∣ tauZ n - 16 * n * σ 9 n + 15 * (n : ℤ) ^ 5 * σ 1 n := by
  have h := dvd_of_series (m := 125) (c := 2875207104) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    series_mod125 n
  have e : PowerSeries.coeff n (deltaZ - 16 * theta (sZ 9) + 15 * Pj 5) =
      tauZ n - 16 * n * σ 9 n + 15 * (n : ℤ) ^ 5 * σ 1 n := by
    rw [map_add, map_sub, coeff_deltaZ, RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul,
      coeff_theta, coeff_sZ, Pj, coeff_iterate_theta, coeff_sZ]
    ring
  rwa [e] at h

/-- **`τ(p) ≡ 16 p (1 + p⁹) − 15 p⁵ (1 + p) (mod 125)`** at every prime. -/
theorem tau_mod125_prime {p : ℕ} (hp : p.Prime) :
    (125 : ℤ) ∣ RH.Rank16Holonomy.tau p - (16 * p * (1 + (p : ℤ) ^ 9) - 15 * (p : ℤ) ^ 5 * (1 + p)) := by
  rw [tau_eq_tauZ hp.pos]
  have h := tauZ_mod125 p
  rw [RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp] at h
  push_cast at h
  convert h using 1
  ring

set_option maxRecDepth 100000 in
attribute [local instance 2000] ZMod.decidableEq in
/-- The roots of `16x(1 + x⁹) − 15x⁵(1 + x)` in `ℤ/125` are `0` and `−1`. -/
theorem zmod125_root : ∀ x : ZMod 125, 16 * x * (1 + x ^ 9) - 15 * x ^ 5 * (1 + x) = 0 →
    x.val = 0 ∨ x.val = 124 := by
  decide

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 125)`.** -/
theorem tau_zero_mod125 {p : ℕ} (hp : p.Prime) (h0 : RH.Rank16Holonomy.tau p = 0) : p % 125 = 124 := by
  have h := tau_mod125_prime hp
  rw [h0] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 125).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : 16 * (p : ZMod 125) * (1 + (p : ZMod 125) ^ 9) - 15 * (p : ZMod 125) ^ 5 * (1 + (p : ZMod 125)) = 0 := by
    linear_combination -hz
  rcases zmod125_root _ hx with h1 | h1 <;> rw [ZMod.val_natCast] at h1
  · exfalso
    have h5 : 5 ∣ p := by omega
    have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h5).symm
    omega
  · exact h1

end RH.LehmerClasses
