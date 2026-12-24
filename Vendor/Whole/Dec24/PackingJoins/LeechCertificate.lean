import Vendor.Whole.Dec24.PackingJoins.CodeCertificate

/-!
# The Delsarte certificate in dimension 24: the Leech kissing number from above

What the Lean states.

1. The normalized Gegenbauer polynomials of dimension 24. `Gegenbauer.normalized 24` satisfies
   `P_{i+2}(t) = ((2i + 24)/(i + 23)) t P_{i+1}(t) − ((i + 1)/(i + 23)) P_i(t)`
   (`gegenbauer_twentyFour_succ_succ`), and `P_2, …, P_10` are written out with rational coefficients
   (`gegenbauer_twentyFour_two` … `gegenbauer_twentyFour_ten`).
2. The certificate. `f(t) = (t + 1)(t + 1/2)² (t + 1/4)² t² (t − 1/4)² (t − 1/2)` has degree 10 and the
   Gegenbauer expansion `f = Σ_{k ≤ 10} a_k P_k` in dimension 24 with
   `a = (15/1490944, 45/186368, 3795/1949696, 10005/905216, 3983025/101384192, 56235/487424,
   2040905/8716288, 270135/661504, 16675/34816, 150075/330752, 310155/1323008)`
   (`leechCertificate_eq_gegenbauer`). Every `a_k` is `≥ 0` and `a₀ > 0` (`leechCertificateCoeff_nonneg`,
   `leechCertificateCoeff_zero_pos`), `f ≤ 0` on `[−1, 1/2]` (`leechCertificate_nonpos`) and
   `f 1 / a₀ = (2025/1024) / (15/1490944) = 196560` (`leechCertificate_ratio`).
3. The bound. Every spherical code of `ℝ²⁴` with inner products `≤ 1/2` has at most 196560 points
   (`sphericalCode_twentyFour_card_le`), so `SpherePacking.kissingNumber 24 ≤ 196560`
   (`kissingNumber_twentyFour_le`), with the same bound for MetricCodes' `MetricCodes.sphericalCodeNumber 24 (1/2)`
   (`sphericalCodeNumber_twentyFour_half_le`).

What it joins. The tree's dual-certificate step (`RH.Thesis.PackingMine.card_le_of_dualCertificate_vendored`) and
MetricCodes' Gegenbauer kernels, joined in `PackingJoins.CodeCertificate` as
`sphericalCode_card_le_of_gegenbauer`, give the Leech kissing number from above: this module supplies the
dimension-24 certificate, as `CodeCertificate` does for dimension 8. The eleven coefficients are the ones of
`SpherePacking.Dim24.Uniqueness.BS81.LP.f24GegenbauerCoeffNat` in Math Inc's
`Dim24/Uniqueness/BS81/LP/Gegenbauer24/F24Coefficients.lean`, which expands the same polynomial `f24` in its own
`Gegenbauer24` basis; here they are the coefficients in MetricCodes' `Gegenbauer.normalized 24`. Together with the
Leech lattice's 196560 shortest vectors, counted in `PackingJoins.LeechKissing`, this gives
`kissingNumber 24 = 196560`, the `q²` coefficient of the Leech theta series.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace
open SpherePacking

namespace RH.PackingJoins

/-! ## 1. The normalized Gegenbauer polynomials of dimension 24 -/

/-- The recursion of `Gegenbauer.normalized 24`:
`P_{i+2}(t) = ((2i + 24)/(i + 23)) t P_{i+1}(t) − ((i + 1)/(i + 23)) P_i(t)`. -/
theorem gegenbauer_twentyFour_succ_succ (i : ℕ) (t : ℝ) :
    (Gegenbauer.normalized 24 (i + 2)).eval t =
      (2 * (i : ℝ) + 24) / ((i : ℝ) + 23) * t * (Gegenbauer.normalized 24 (i + 1)).eval t -
        ((i : ℝ) + 1) / ((i : ℝ) + 23) * (Gegenbauer.normalized 24 i).eval t := by
  rw [Gegenbauer.normalized_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Gegenbauer.forwardCoefficient, Gegenbauer.backwardCoefficient,
    Gegenbauer.recurrenceDenominator]
  push_cast
  ring

/-- `P_2(t) = (24t² − 1)/23` in dimension 24. -/
theorem gegenbauer_twentyFour_two (t : ℝ) :
    (Gegenbauer.normalized 24 2).eval t = (24 * t ^ 2 - 1) / 23 := by
  have h := gegenbauer_twentyFour_succ_succ 0 t
  simp only [Nat.reduceAdd, Nat.cast_zero,
    Gegenbauer.normalized_one, Gegenbauer.normalized_zero, Polynomial.eval_X,
    Polynomial.eval_one] at h
  rw [h]
  ring

/-- `P_3(t) = (26t³ − 3t)/23` in dimension 24. -/
theorem gegenbauer_twentyFour_three (t : ℝ) :
    (Gegenbauer.normalized 24 3).eval t = (26 * t ^ 3 - 3 * t) / 23 := by
  have h := gegenbauer_twentyFour_succ_succ 1 t
  simp only [Nat.reduceAdd, Nat.cast_one,
    Gegenbauer.normalized_one, Polynomial.eval_X] at h
  rw [h, gegenbauer_twentyFour_two]
  ring

/-- `P_4(t) = (728t⁴ − 156t² + 3)/575` in dimension 24. -/
theorem gegenbauer_twentyFour_four (t : ℝ) :
    (Gegenbauer.normalized 24 4).eval t = (728 * t ^ 4 - 156 * t ^ 2 + 3) / 575 := by
  have h := gegenbauer_twentyFour_succ_succ 2 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_twentyFour_three, gegenbauer_twentyFour_two]
  ring

/-- `P_5(t) = (168t⁵ − 56t³ + 3t)/115` in dimension 24. -/
theorem gegenbauer_twentyFour_five (t : ℝ) :
    (Gegenbauer.normalized 24 5).eval t = (168 * t ^ 5 - 56 * t ^ 3 + 3 * t) / 115 := by
  have h := gegenbauer_twentyFour_succ_succ 3 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_twentyFour_four, gegenbauer_twentyFour_three]
  ring

/-- `P_6(t) = (1792t⁶ − 840t⁴ + 84t² − 1)/1035` in dimension 24. -/
theorem gegenbauer_twentyFour_six (t : ℝ) :
    (Gegenbauer.normalized 24 6).eval t =
      (1792 * t ^ 6 - 840 * t ^ 4 + 84 * t ^ 2 - 1) / 1035 := by
  have h := gegenbauer_twentyFour_succ_succ 4 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_twentyFour_five, gegenbauer_twentyFour_four]
  ring

/-- `P_7(t) = (2176t⁷ − 1344t⁵ + 210t³ − 7t)/1035` in dimension 24. -/
theorem gegenbauer_twentyFour_seven (t : ℝ) :
    (Gegenbauer.normalized 24 7).eval t =
      (2176 * t ^ 7 - 1344 * t ^ 5 + 210 * t ^ 3 - 7 * t) / 1035 := by
  have h := gegenbauer_twentyFour_succ_succ 5 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_twentyFour_six, gegenbauer_twentyFour_five]
  ring

/-- `P_8(t) = (78336t⁸ − 60928t⁶ + 13440t⁴ − 840t² + 7)/30015` in dimension 24. -/
theorem gegenbauer_twentyFour_eight (t : ℝ) :
    (Gegenbauer.normalized 24 8).eval t =
      (78336 * t ^ 8 - 60928 * t ^ 6 + 13440 * t ^ 4 - 840 * t ^ 2 + 7) / 30015 := by
  have h := gegenbauer_twentyFour_succ_succ 6 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_twentyFour_seven, gegenbauer_twentyFour_six]
  ring

/-- `P_9(t) = (165376t⁹ − 156672t⁷ + 45696t⁵ − 4480t³ + 105t)/50025` in dimension 24. -/
theorem gegenbauer_twentyFour_nine (t : ℝ) :
    (Gegenbauer.normalized 24 9).eval t =
      (165376 * t ^ 9 - 156672 * t ^ 7 + 45696 * t ^ 5 - 4480 * t ^ 3 + 105 * t) / 50025 := by
  have h := gegenbauer_twentyFour_succ_succ 7 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_twentyFour_eight, gegenbauer_twentyFour_seven]
  ring

/-- `P_10(t) = (1323008t¹⁰ − 1488384t⁸ + 548352t⁶ − 76160t⁴ + 3360t² − 21)/310155` in dimension 24. -/
theorem gegenbauer_twentyFour_ten (t : ℝ) :
    (Gegenbauer.normalized 24 10).eval t =
      (1323008 * t ^ 10 - 1488384 * t ^ 8 + 548352 * t ^ 6 - 76160 * t ^ 4 + 3360 * t ^ 2 - 21) /
        310155 := by
  have h := gegenbauer_twentyFour_succ_succ 8 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_twentyFour_nine, gegenbauer_twentyFour_eight]
  ring

/-! ## 2. The certificate -/

/-- The Odlyzko–Sloane / Levenshtein polynomial of dimension 24,
`f(t) = (t + 1)(t + 1/2)² (t + 1/4)² t² (t − 1/4)² (t − 1/2)`. -/
def leechCertificate (t : ℝ) : ℝ :=
  (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 * (t - 1 / 2)

/-- The coefficients of `leechCertificate` in MetricCodes' normalized Gegenbauer polynomials of dimension 24. -/
def leechCertificateCoeff : ℕ → ℝ
  | 0 => 15 / 1490944
  | 1 => 45 / 186368
  | 2 => 3795 / 1949696
  | 3 => 10005 / 905216
  | 4 => 3983025 / 101384192
  | 5 => 56235 / 487424
  | 6 => 2040905 / 8716288
  | 7 => 270135 / 661504
  | 8 => 16675 / 34816
  | 9 => 150075 / 330752
  | 10 => 310155 / 1323008
  | _ => 0

/-- `f(t) = Σ_{k ≤ 10} a_k P_k(t)` in dimension 24, with
`a = (15/1490944, 45/186368, 3795/1949696, 10005/905216, 3983025/101384192, 56235/487424, 2040905/8716288,
270135/661504, 16675/34816, 150075/330752, 310155/1323008)`. -/
theorem leechCertificate_eq_gegenbauer (t : ℝ) :
    leechCertificate t = ∑ k ∈ Finset.range (10 + 1),
      leechCertificateCoeff k * (Gegenbauer.normalized 24 k).eval t := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  rw [Gegenbauer.normalized_zero, Gegenbauer.normalized_one, gegenbauer_twentyFour_two,
    gegenbauer_twentyFour_three, gegenbauer_twentyFour_four, gegenbauer_twentyFour_five,
    gegenbauer_twentyFour_six, gegenbauer_twentyFour_seven, gegenbauer_twentyFour_eight,
    gegenbauer_twentyFour_nine, gegenbauer_twentyFour_ten]
  simp only [leechCertificateCoeff, Polynomial.eval_one, Polynomial.eval_X, leechCertificate]
  ring

/-- The eleven Gegenbauer coefficients of `leechCertificate` are nonnegative. -/
theorem leechCertificateCoeff_nonneg :
    ∀ k ∈ Finset.range (10 + 1), 0 ≤ leechCertificateCoeff k := by
  intro k hk
  simp only [Finset.mem_range] at hk
  interval_cases k <;> norm_num [leechCertificateCoeff]

/-- The constant coefficient `a₀ = 15/1490944` is positive. -/
theorem leechCertificateCoeff_zero_pos : 0 < leechCertificateCoeff 0 := by
  norm_num [leechCertificateCoeff]

/-- `f(t) ≤ 0` for `−1 ≤ t ≤ 1/2`. -/
theorem leechCertificate_nonpos {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1 / 2) :
    leechCertificate t ≤ 0 := by
  unfold leechCertificate
  have ha : 0 ≤ (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos ha (by linarith)

/-- `f(1) / a₀ = (2025/1024) / (15/1490944) = 196560`. -/
theorem leechCertificate_ratio : leechCertificate 1 / leechCertificateCoeff 0 = 196560 := by
  norm_num [leechCertificate, leechCertificateCoeff]

/-! ## 3. The kissing number of dimension 24 from above -/

/-- Every spherical code of `ℝ²⁴` with inner products `≤ 1/2` has at most 196560 points. -/
theorem sphericalCode_twentyFour_card_le (C : SphericalCode 24 ((1 : ℝ) / 2)) :
    (C.points.card : ℝ) ≤ 196560 := by
  have h := sphericalCode_card_le_of_gegenbauer (by norm_num) C leechCertificate 10
    leechCertificateCoeff (fun t _ => leechCertificate_eq_gegenbauer t) leechCertificateCoeff_nonneg
    leechCertificateCoeff_zero_pos (fun t h1 h2 => leechCertificate_nonpos h1 h2)
  rwa [leechCertificate_ratio] at h

/-- The kissing number of dimension 24 is at most 196560: `SpherePacking.kissingNumber 24 ≤ 196560`. -/
theorem kissingNumber_twentyFour_le : SpherePacking.kissingNumber 24 ≤ 196560 := by
  unfold SpherePacking.kissingNumber SpherePacking.sphericalCodeNumber
  apply iSup_le
  intro C
  have h := sphericalCode_twentyFour_card_le C
  have hnat : C.points.card ≤ 196560 := by exact_mod_cast h
  exact_mod_cast hnat

/-- The same bound for MetricCodes' own code number: `MetricCodes.sphericalCodeNumber 24 (1/2) ≤ 196560`. -/
theorem sphericalCodeNumber_twentyFour_half_le :
    MetricCodes.sphericalCodeNumber 24 ((1 : ℝ) / 2) ≤ 196560 := by
  rw [← SpherePacking.sphericalCodeNumber_eq_codes]
  exact kissingNumber_twentyFour_le

end RH.PackingJoins
