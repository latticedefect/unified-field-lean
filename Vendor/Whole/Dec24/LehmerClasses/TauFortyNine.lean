import Vendor.Whole.Dec24.LehmerClasses.TauCongruences

/-!
# `τ(p) ≡ p (1 + p⁹) (mod 49)` at every prime `p ≡ 3, 5, 6 (mod 7)`

Differentiating Ramanujan's equations (`rel_tP`, `rel_tA`, `rel_tB`, `rel_D`, `sZ9_eq`) up to four more times with `θ`
(`levelP0` … `levelS5`, on `θʲP`, `θʲS₃`, `θʲS₅`, `θʲΔ`, `θʲS₉`), and with `S₇ = S₃ + 120 S₃² = P + 7W` (Fermat
modulo 7), one polynomial identity (`cert49`, checked by `linear_combination` over any commutative ring) gives
`6 (θ⁴ − θ)(Δ − θS₉) = 49 Q` in `ℤ[[q]]` (`series_mod49`). On coefficients:
**`n (n³ − 1)(τ(n) − n σ₉(n)) ≡ 0 (mod 49)`** for every `n` (`tauZ_mod49`). At a prime `p ≡ 3, 5, 6 (mod 7)` the factor
`p (p³ − 1)` is a unit, so `τ(p) ≡ p (1 + p⁹) (mod 49)` (`tau_mod49_prime`), and `τ(p) = 0` forces
`p ≡ 19, 31, 48 (mod 49)` (`tau_zero_mod49`), the three roots of `x⁹ = −1` over `3, 5, 6 (mod 7)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.LehmerClasses

open RH.RamanujanBlock (sZ tauZ)
open scoped ArithmeticFunction.sigma

/-! ## 1. The derivatives `θʲ` of the divisor sums, of `Δ` and of `S₉` -/

/-- `θʲ P`. -/
def Pj (j : ℕ) : PowerSeries ℤ := theta^[j] (sZ 1)
/-- `θʲ S₃`. -/
def Aj (j : ℕ) : PowerSeries ℤ := theta^[j] (sZ 3)
/-- `θʲ S₅`. -/
def Bj (j : ℕ) : PowerSeries ℤ := theta^[j] (sZ 5)
/-- `θʲ Δ`. -/
def Dj (j : ℕ) : PowerSeries ℤ := theta^[j] deltaZ
/-- `θʲ S₉`. -/
def Sj (j : ℕ) : PowerSeries ℤ := theta^[j] (sZ 9)

theorem theta_Pj (j : ℕ) : theta (Pj j) = Pj (j + 1) := (Function.iterate_succ_apply' theta j (sZ 1)).symm
theorem theta_Aj (j : ℕ) : theta (Aj j) = Aj (j + 1) := (Function.iterate_succ_apply' theta j (sZ 3)).symm
theorem theta_Bj (j : ℕ) : theta (Bj j) = Bj (j + 1) := (Function.iterate_succ_apply' theta j (sZ 5)).symm
theorem theta_Dj (j : ℕ) : theta (Dj j) = Dj (j + 1) := (Function.iterate_succ_apply' theta j deltaZ).symm
theorem theta_Sj (j : ℕ) : theta (Sj j) = Sj (j + 1) := (Function.iterate_succ_apply' theta j (sZ 9)).symm

theorem coeff_iterate_theta (j n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (theta^[j] f) = (n : ℤ) ^ j * PowerSeries.coeff n f := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', coeff_theta, ih]; ring

/-! ## 2. Ramanujan's equations differentiated -/

theorem levelP0 : 6 * Pj 1 =
    -12 * Pj 0 ^ 2 + Pj 0 + 5 * Aj 0 := by
  simp only [Pj, Aj, Bj, Dj, Sj, Function.iterate_zero, Function.iterate_one, id_eq]
  linear_combination rel_tP

theorem levelP1 : 6 * Pj 2 =
    -24 * Pj 1 * Pj 0 + Pj 1 + 5 * Aj 1 := by
  have h := congrArg theta levelP0
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelP2 : 6 * Pj 3 =
    -24 * Pj 2 * Pj 0 + Pj 2 - 24 * Pj 1 ^ 2 + 5 * Aj 2 := by
  have h := congrArg theta levelP1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelP3 : 6 * Pj 4 =
    -24 * Pj 3 * Pj 0 + Pj 3 - 72 * Pj 2 * Pj 1 + 5 * Aj 3 := by
  have h := congrArg theta levelP2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelA0 : 30 * Aj 1 =
    -240 * Pj 0 * Aj 0 - Pj 0 + 10 * Aj 0 + 21 * Bj 0 := by
  simp only [Pj, Aj, Bj, Dj, Sj, Function.iterate_zero, Function.iterate_one, id_eq]
  linear_combination rel_tA

theorem levelA1 : 30 * Aj 2 =
    -240 * Pj 1 * Aj 0 - Pj 1 - 240 * Aj 1 * Pj 0 + 10 * Aj 1 + 21 * Bj 1 := by
  have h := congrArg theta levelA0
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelA2 : 30 * Aj 3 =
    -240 * Pj 2 * Aj 0 - Pj 2 - 480 * Pj 1 * Aj 1 - 240 * Aj 2 * Pj 0 + 10 * Aj 2 + 21 * Bj 2 := by
  have h := congrArg theta levelA1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelA3 : 30 * Aj 4 =
    -240 * Pj 3 * Aj 0 - Pj 3 - 720 * Pj 2 * Aj 1 - 720 * Pj 1 * Aj 2 - 240 * Aj 3 * Pj 0 + 10 * Aj 3 + 21 * Bj 3 := by
  have h := congrArg theta levelA2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelA4 : 30 * Aj 5 =
    -240 * Pj 4 * Aj 0 - Pj 4 - 960 * Pj 3 * Aj 1 - 1440 * Pj 2 * Aj 2 - 960 * Pj 1 * Aj 3 - 240 * Aj 4 * Pj 0 + 10 * Aj 4 + 21 * Bj 4 := by
  have h := congrArg theta levelA3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelB0 : 42 * Bj 1 =
    -504 * Pj 0 * Bj 0 + Pj 0 + 2400 * Aj 0 ^ 2 + 20 * Aj 0 + 21 * Bj 0 := by
  simp only [Pj, Aj, Bj, Dj, Sj, Function.iterate_zero, Function.iterate_one, id_eq]
  linear_combination rel_tB

theorem levelB1 : 42 * Bj 2 =
    -504 * Pj 1 * Bj 0 + Pj 1 + 4800 * Aj 1 * Aj 0 + 20 * Aj 1 - 504 * Bj 1 * Pj 0 + 21 * Bj 1 := by
  have h := congrArg theta levelB0
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelB2 : 42 * Bj 3 =
    -504 * Pj 2 * Bj 0 + Pj 2 - 1008 * Pj 1 * Bj 1 + 4800 * Aj 2 * Aj 0 + 20 * Aj 2 + 4800 * Aj 1 ^ 2 - 504 * Bj 2 * Pj 0 + 21 * Bj 2 := by
  have h := congrArg theta levelB1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelB3 : 42 * Bj 4 =
    -504 * Pj 3 * Bj 0 + Pj 3 - 1512 * Pj 2 * Bj 1 - 1512 * Pj 1 * Bj 2 + 4800 * Aj 3 * Aj 0 + 20 * Aj 3 + 14400 * Aj 2 * Aj 1 - 504 * Bj 3 * Pj 0
    + 21 * Bj 3 := by
  have h := congrArg theta levelB2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelB4 : 42 * Bj 5 =
    -504 * Pj 4 * Bj 0 + Pj 4 - 2016 * Pj 3 * Bj 1 - 3024 * Pj 2 * Bj 2 - 2016 * Pj 1 * Bj 3 + 4800 * Aj 4 * Aj 0 + 20 * Aj 4 + 19200 * Aj 3 * Aj 1
    + 14400 * Aj 2 ^ 2 - 504 * Bj 4 * Pj 0 + 21 * Bj 4 := by
  have h := congrArg theta levelB3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelD0 : 1728 * Dj 0 =
    13824000 * Aj 0 ^ 3 + 172800 * Aj 0 ^ 2 + 720 * Aj 0 - 254016 * Bj 0 ^ 2 + 1008 * Bj 0 := by
  simp only [Pj, Aj, Bj, Dj, Sj, Function.iterate_zero, Function.iterate_one, id_eq]
  linear_combination rel_D

theorem levelD1 : 1728 * Dj 1 =
    41472000 * Aj 1 * Aj 0 ^ 2 + 345600 * Aj 1 * Aj 0 + 720 * Aj 1 - 508032 * Bj 1 * Bj 0 + 1008 * Bj 1 := by
  have h := congrArg theta levelD0
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelD2 : 1728 * Dj 2 =
    41472000 * Aj 2 * Aj 0 ^ 2 + 345600 * Aj 2 * Aj 0 + 720 * Aj 2 + 82944000 * Aj 1 ^ 2 * Aj 0 + 345600 * Aj 1 ^ 2 - 508032 * Bj 2 * Bj 0
    + 1008 * Bj 2 - 508032 * Bj 1 ^ 2 := by
  have h := congrArg theta levelD1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelD3 : 1728 * Dj 3 =
    41472000 * Aj 3 * Aj 0 ^ 2 + 345600 * Aj 3 * Aj 0 + 720 * Aj 3 + 248832000 * Aj 2 * Aj 1 * Aj 0 + 1036800 * Aj 2 * Aj 1 + 82944000 * Aj 1 ^ 3
    - 508032 * Bj 3 * Bj 0 + 1008 * Bj 3 - 1524096 * Bj 2 * Bj 1 := by
  have h := congrArg theta levelD2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelD4 : 1728 * Dj 4 =
    41472000 * Aj 4 * Aj 0 ^ 2 + 345600 * Aj 4 * Aj 0 + 720 * Aj 4 + 331776000 * Aj 3 * Aj 1 * Aj 0 + 1382400 * Aj 3 * Aj 1 + 248832000 * Aj 2 ^ 2 * Aj 0
    + 1036800 * Aj 2 ^ 2 + 497664000 * Aj 2 * Aj 1 ^ 2 - 508032 * Bj 4 * Bj 0 + 1008 * Bj 4 - 2032128 * Bj 3 * Bj 1 - 1524096 * Bj 2 ^ 2 := by
  have h := congrArg theta levelD3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelS0 : 11 * Sj 0 =
    5040 * Aj 0 * Bj 0 - 10 * Aj 0 + 21 * Bj 0 := by
  simp only [Pj, Aj, Bj, Dj, Sj, Function.iterate_zero, Function.iterate_one, id_eq]
  linear_combination sZ9_eq

theorem levelS1 : 11 * Sj 1 =
    5040 * Aj 1 * Bj 0 - 10 * Aj 1 + 5040 * Bj 1 * Aj 0 + 21 * Bj 1 := by
  have h := congrArg theta levelS0
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelS2 : 11 * Sj 2 =
    5040 * Aj 2 * Bj 0 - 10 * Aj 2 + 10080 * Aj 1 * Bj 1 + 5040 * Bj 2 * Aj 0 + 21 * Bj 2 := by
  have h := congrArg theta levelS1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelS3 : 11 * Sj 3 =
    5040 * Aj 3 * Bj 0 - 10 * Aj 3 + 15120 * Aj 2 * Bj 1 + 15120 * Aj 1 * Bj 2 + 5040 * Bj 3 * Aj 0 + 21 * Bj 3 := by
  have h := congrArg theta levelS2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelS4 : 11 * Sj 4 =
    5040 * Aj 4 * Bj 0 - 10 * Aj 4 + 20160 * Aj 3 * Bj 1 + 30240 * Aj 2 * Bj 2 + 20160 * Aj 1 * Bj 3 + 5040 * Bj 4 * Aj 0 + 21 * Bj 4 := by
  have h := congrArg theta levelS3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelS5 : 11 * Sj 5 =
    5040 * Aj 5 * Bj 0 - 10 * Aj 5 + 25200 * Aj 4 * Bj 1 + 50400 * Aj 3 * Bj 2 + 50400 * Aj 2 * Bj 3 + 25200 * Aj 1 * Bj 4 + 5040 * Bj 5 * Aj 0
    + 21 * Bj 5 := by
  have h := congrArg theta levelS4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Sj, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

/-! ## 3. The certificate -/

set_option maxHeartbeats 4000000 in
/-- The certificate for `49`: `6 (θ⁴ − θ)(Δ − θS₉) = 49 Q` from Ramanujan's equations differentiated up to four times, `S₇ = S₃ + 120 S₃²` and `S₇ = P + 7W`. -/
theorem cert49 {R : Type*} [CommRing R] (A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 D1 D4 P0 P1 P2 P3 P4 S2 S5 W : R)
    (hP0 : 6 * P1 = -12 * P0 ^ 2 + P0 + 5 * A0)
    (hP1 : 6 * P2 = -24 * P1 * P0 + P1 + 5 * A1)
    (hP2 : 6 * P3 = -24 * P2 * P0 + P2 - 24 * P1 ^ 2 + 5 * A2)
    (hP3 : 6 * P4 = -24 * P3 * P0 + P3 - 72 * P2 * P1 + 5 * A3)
    (hA0 : 30 * A1 = -240 * P0 * A0 - P0 + 10 * A0 + 21 * B0)
    (hA1 : 30 * A2 = -240 * P1 * A0 - P1 - 240 * A1 * P0 + 10 * A1 + 21 * B1)
    (hA2 : 30 * A3 = -240 * P2 * A0 - P2 - 480 * P1 * A1 - 240 * A2 * P0 + 10 * A2 + 21 * B2)
    (hA3 : 30 * A4 = -240 * P3 * A0 - P3 - 720 * P2 * A1 - 720 * P1 * A2 - 240 * A3 * P0 + 10 * A3 + 21 * B3)
    (hA4 : 30 * A5 = -240 * P4 * A0 - P4 - 960 * P3 * A1 - 1440 * P2 * A2 - 960 * P1 * A3 - 240 * A4 * P0 + 10 * A4 + 21 * B4)
    (hB0 : 42 * B1 = -504 * P0 * B0 + P0 + 2400 * A0 ^ 2 + 20 * A0 + 21 * B0)
    (hB1 : 42 * B2 = -504 * P1 * B0 + P1 + 4800 * A1 * A0 + 20 * A1 - 504 * B1 * P0 + 21 * B1)
    (hB2 : 42 * B3 = -504 * P2 * B0 + P2 - 1008 * P1 * B1 + 4800 * A2 * A0 + 20 * A2 + 4800 * A1 ^ 2 - 504 * B2 * P0 + 21 * B2)
    (hB3 : 42 * B4 = -504 * P3 * B0 + P3 - 1512 * P2 * B1 - 1512 * P1 * B2 + 4800 * A3 * A0 + 20 * A3 + 14400 * A2 * A1 - 504 * B3 * P0
      + 21 * B3)
    (hB4 : 42 * B5 = -504 * P4 * B0 + P4 - 2016 * P3 * B1 - 3024 * P2 * B2 - 2016 * P1 * B3 + 4800 * A4 * A0 + 20 * A4 + 19200 * A3 * A1
      + 14400 * A2 ^ 2 - 504 * B4 * P0 + 21 * B4)
    (hD1 : 1728 * D1 = 41472000 * A1 * A0 ^ 2 + 345600 * A1 * A0 + 720 * A1 - 508032 * B1 * B0 + 1008 * B1)
    (hD4 : 1728 * D4 = 41472000 * A4 * A0 ^ 2 + 345600 * A4 * A0 + 720 * A4 + 331776000 * A3 * A1 * A0 + 1382400 * A3 * A1 + 248832000 * A2 ^ 2 * A0
      + 1036800 * A2 ^ 2 + 497664000 * A2 * A1 ^ 2 - 508032 * B4 * B0 + 1008 * B4 - 2032128 * B3 * B1 - 1524096 * B2 ^ 2)
    (hS2 : 11 * S2 = 5040 * A2 * B0 - 10 * A2 + 10080 * A1 * B1 + 5040 * B2 * A0 + 21 * B2)
    (hS5 : 11 * S5 = 5040 * A5 * B0 - 10 * A5 + 25200 * A4 * B1 + 50400 * A3 * B2 + 50400 * A2 * B3 + 25200 * A1 * B4 + 5040 * B5 * A0
      + 21 * B5)
    (hW : 1 * P0 = 120 * A0 ^ 2 + A0 - 7 * W)
    :
    19008 * (6 * (D4 - S5 - D1 + S2) - 49 * (10732343132160000000 * A0 ^ 11 * B0 - 1192482570240000000 * A0 ^ 11 + 491899060224000000 * A0 ^ 10 * B0 - 54655451136000000 * A0 ^ 10
      - 3130266746880000000 * A0 ^ 9 * B0 * W - 9316270080000000 * A0 ^ 9 * B0 + 279488102400000000 * A0 ^ 9 * W
      + 608145408000000 * A0 ^ 9 - 17607750451200000 * A0 ^ 8 * B0 ^ 2 - 117385003008000000 * A0 ^ 8 * B0 * W + 2569737830400000 * A0 ^ 8 * B0
      + 10480803840000000 * A0 ^ 8 * W - 5673369600000 * A0 ^ 8 - 586925015040000 * A0 ^ 7 * B0 ^ 2 + 365197787136000000 * A0 ^ 7 * B0 * W ^ 2
      + 2608555622400000 * A0 ^ 7 * B0 * W + 108948602880000 * A0 ^ 7 * B0 - 24636358656000000 * A0 ^ 7 * W ^ 2
      - 133274419200000 * A0 ^ 7 * W - 1887390720000 * A0 ^ 7 + 4108475105280000 * A0 ^ 6 * B0 ^ 2 * W + 17118646272000 * A0 ^ 6 * B0 ^ 2
      + 10651602124800000 * A0 ^ 6 * B0 * W ^ 2 - 445628252160000 * A0 ^ 6 * B0 * W - 1651481395200 * A0 ^ 6 * B0
      - 718560460800000 * A0 ^ 6 * W ^ 2 - 272609280000 * A0 ^ 6 * W - 2008627200 * A0 ^ 6 + 102711877632000 * A0 ^ 5 * B0 ^ 2 * W
      - 761873817600 * A0 ^ 5 * B0 ^ 2 - 21303204249600000 * A0 ^ 5 * B0 * W ^ 3 - 266290053120000 * A0 ^ 5 * B0 * W ^ 2
      - 14944849920000 * A0 ^ 5 * B0 * W - 32841262080 * A0 ^ 5 * B0 + 972170035200000 * A0 ^ 5 * W ^ 3 + 9246182400000 * A0 ^ 5 * W ^ 2
      + 187543296000 * A0 ^ 5 * W + 638349120 * A0 ^ 5 - 359491571712000 * A0 ^ 4 * B0 ^ 2 * W ^ 2 - 3423729254400 * A0 ^ 4 * B0 ^ 2 * W
      - 35487486720 * A0 ^ 4 * B0 ^ 2 - 443816755200000 * A0 ^ 4 * B0 * W ^ 3 + 25730804736000 * A0 ^ 4 * B0 * W ^ 2
      + 227380608000 * A0 ^ 4 * B0 * W + 1259616960 * A0 ^ 4 * B0 + 20253542400000 * A0 ^ 4 * W ^ 3 + 80494848000 * A0 ^ 4 * W ^ 2
      + 502761600 * A0 ^ 4 * W + 57600 * A0 ^ 4 - 5991526195200 * A0 ^ 3 * B0 ^ 2 * W ^ 2 + 86507688960 * A0 ^ 3 * B0 ^ 2 * W
      + 542142720 * A0 ^ 3 * B0 ^ 2 + 621343457280000 * A0 ^ 3 * B0 * W ^ 4 + 11835113472000 * A0 ^ 3 * B0 * W ^ 3
      + 632262758400 * A0 ^ 3 * B0 * W ^ 2 + 3505086720 * A0 ^ 3 * B0 * W + 6747840 * A0 ^ 3 * B0 - 14793891840000 * A0 ^ 3 * W ^ 4
      - 201067776000 * A0 ^ 3 * W ^ 3 - 4510665600 * A0 ^ 3 * W ^ 2 - 31221600 * A0 ^ 3 * W - 80100 * A0 ^ 3 + 148780800 * A0 ^ 2 * B0 ^ 3
      + 13980227788800 * A0 ^ 2 * B0 ^ 2 * W ^ 3 + 224682232320 * A0 ^ 2 * B0 ^ 2 * W ^ 2 + 3132017280 * A0 ^ 2 * B0 ^ 2 * W
      + 7078320 * A0 ^ 2 * B0 ^ 2 + 7766793216000 * A0 ^ 2 * B0 * W ^ 4 - 493129728000 * A0 ^ 2 * B0 * W ^ 3 - 7606085760 * A0 ^ 2 * B0 * W ^ 2
      - 67321440 * A0 ^ 2 * B0 * W - 191700 * A0 ^ 2 * B0 - 184923648000 * A0 ^ 2 * W ^ 4 - 2641766400 * A0 ^ 2 * W ^ 3
      - 31516800 * A0 ^ 2 * W ^ 2 - 160800 * A0 ^ 2 * W - 315 * A0 ^ 2 + 1239840 * A0 * B0 ^ 3 + 116501898240 * A0 * B0 ^ 2 * W ^ 3
      - 2453794560 * A0 * B0 ^ 2 * W ^ 2 - 36197280 * A0 * B0 ^ 2 * W - 155340 * A0 * B0 ^ 2 - 7249007001600 * A0 * B0 * W ^ 5
      - 194169830400 * A0 * B0 * W ^ 4 - 7653784320 * A0 * B0 * W ^ 3 - 86896320 * A0 * B0 * W ^ 2 - 474000 * A0 * B0 * W
      - 870 * A0 * B0 + 14382950400 * A0 * W ^ 5 - 321048000 * A0 * W ^ 4 - 1528800 * A0 * W ^ 3 - 8000 * A0 * W ^ 2
      + 10 * A0 * W - 8678880 * B0 ^ 3 * W - 51660 * B0 ^ 3 - 203878321920 * B0 ^ 2 * W ^ 4 - 4854245760 * B0 ^ 2 * W ^ 3
      - 62233920 * B0 ^ 2 * W ^ 2 - 330120 * B0 ^ 2 * W - 615 * B0 ^ 2 - 30204195840 * B0 * W ^ 5 - 89893440 * B0 * W ^ 4
      - 2140320 * B0 * W ^ 3 - 2800 * B0 * W ^ 2 - 10 * B0 * W + 59928960 * W ^ 5 - 10 * W ^ 2)) = 0 := by
  linear_combination (-1114767360 * P1 * A1 * B0 + 2211840 * P1 * A1 - 3065610240 * P1 * B1 * A0 - 12773376 * P1 * B1 + 35115171840 * P1 * P0 * A0 * B0
    - 69672960 * P1 * P0 * A0 + 146313216 * P1 * P0 * B0 - 290304 * P1 * P0 - 33177600000 * P1 * A0 ^ 3 - 414720000 * P1 * A0 ^ 2
    - 1463132160 * P1 * A0 * B0 + 1175040 * P1 * A0 - 13216960512 * P1 * B0 ^ 2 + 46351872 * P1 * B0 - 42336 * P1
    + 278691840 * A3 * B0 - 552960 * A3 + 1045094400 * A2 * B1 - 3344302080 * A2 * P0 * B0 + 6635520 * A2 * P0 + 12939264000 * A2 * A0 ^ 2
    + 107827200 * A2 * A0 + 139345920 * A2 * B0 - 51840 * A2 - 38486016000 * A1 ^ 2 * A0 - 160358400 * A1 ^ 2 + 1393459200 * A1 * B2
    - 9754214400 * A1 * B1 * P0 + 406425600 * A1 * B1 + 31213486080 * A1 * P0 ^ 2 * B0 - 61931520 * A1 * P0 ^ 2
    - 2254749696000 * A1 * P0 * A0 ^ 2 - 18789580800 * A1 * P0 * A0 - 2601123840 * A1 * P0 * B0 - 33984000 * A1 * P0
    + 93947904000 * A1 * A0 ^ 2 + 392607129600 * A1 * A0 * B0 + 3916800 * A1 * A0 + 1690053120 * A1 * B0 - 1722240 * A1
    + 1114767360 * B3 * A0 + 4644864 * B3 - 27172454400 * B2 * P0 * A0 - 113218560 * B2 * P0 + 1132185600 * B2 * A0
    + 1517999616 * B2 * B0 + 1705536 * B2 + 2731180032 * B1 ^ 2 + 451480780800 * B1 * P0 ^ 2 * A0 + 1881169920 * B1 * P0 ^ 2
    - 37623398400 * B1 * P0 * A0 - 84105713664 * B1 * P0 * B0 + 10112256 * B1 * P0 + 78962688000 * B1 * A0 ^ 2 + 1441843200 * B1 * A0
    + 3504404736 * B1 * B0 - 2316384 * B1 - 4334215495680 * P0 ^ 3 * A0 * B0 + 8599633920 * P0 ^ 3 * A0 - 18059231232 * P0 ^ 3 * B0
    + 35831808 * P0 ^ 3 + 17828315136000 * P0 ^ 2 * A0 ^ 3 + 222853939200 * P0 ^ 2 * A0 ^ 2 + 541776936960 * P0 ^ 2 * A0 * B0
    - 146396160 * P0 ^ 2 * A0 + 350712778752 * P0 ^ 2 * B0 ^ 2 + 865686528 * P0 ^ 2 * B0 - 1808640 * P0 ^ 2 - 1485692928000 * P0 * A0 ^ 3
    - 1181653401600 * P0 * A0 ^ 2 * B0 - 16226611200 * P0 * A0 ^ 2 - 32421150720 * P0 * A0 * B0 - 13052160 * P0 * A0
    - 29226064896 * P0 * B0 ^ 2 + 1403136 * P0 * B0 + 4800 * P0 - 646963200000 * A0 ^ 4 + 20169216000 * A0 ^ 3 + 49235558400 * A0 ^ 2 * B0
    + 221817600 * A0 ^ 2 - 9327467520 * A0 * B0 ^ 2 + 586656000 * A0 * B0 + 297600 * A0 + 570011904 * B0 ^ 2 - 826560 * B0
    + 1440) * hP0 + (-2090188800 * P1 * A0 * B0 + 4147200 * P1 * A0 - 8709120 * P1 * B0 + 17280 * P1 + 418037760 * A2 * B0
    - 829440 * A2 + 1045094400 * A1 * B1 - 2786918400 * A1 * P0 * B0 + 5529600 * A1 * P0 + 15593472000 * A1 * A0 ^ 2
    + 129945600 * A1 * A0 + 116121600 * A1 * B0 + 40320 * A1 + 1323786240 * B2 * A0 + 5515776 * B2 - 22156001280 * B1 * P0 * A0
    - 92316672 * B1 * P0 + 923166720 * B1 * A0 + 2883589632 * B1 * B0 - 1874880 * B1 + 194526904320 * P0 ^ 2 * A0 * B0
    - 385966080 * P0 ^ 2 * A0 + 810528768 * P0 ^ 2 * B0 - 1608192 * P0 ^ 2 - 465813504000 * P0 * A0 ^ 3 - 5822668800 * P0 * A0 ^ 2
    - 16210575360 * P0 * A0 * B0 + 7902720 * P0 * A0 - 14533779456 * P0 * B0 ^ 2 - 9870336 * P0 * B0 + 43104 * P0
    + 19408896000 * A0 ^ 3 + 28914278400 * A0 ^ 2 * B0 + 185241600 * A0 ^ 2 + 578672640 * A0 * B0 - 137280 * A0
    + 605574144 * B0 ^ 2 - 493920 * B0) * hP1 + (278691840 * A1 * B0 - 552960 * A1 + 766402560 * B1 * A0 + 3193344 * B1
    - 6688604160 * P0 * A0 * B0 + 13271040 * P0 * A0 - 27869184 * P0 * B0 + 55296 * P0 + 4313088000 * A0 ^ 3 + 53913600 * A0 ^ 2
    + 278691840 * A0 * B0 - 328320 * A0 + 505999872 * B0 ^ 2 - 846720 * B0) * hP2 + (174182400 * A0 * B0 - 345600 * A0
    + 725760 * B0 - 1440) * hP3 + (-8758886400 * A1 ^ 2 * P0 + 364953600 * A1 ^ 2 - 1660538880 * A1 * B1 - 472979865600 * A1 * P0 ^ 2 * A0
    - 1970749440 * A1 * P0 ^ 2 + 39414988800 * A1 * P0 * A0 + 39434895360 * A1 * P0 * B0 + 85985280 * A1 * P0 - 194254848000 * A1 * A0 ^ 2
    - 2439936000 * A1 * A0 - 1643120640 * A1 * B0 - 3533760 * A1 - 8709120 * B4 + 139345920 * B3 * P0 - 5806080 * B3
    - 1672151040 * B2 * P0 ^ 2 + 139345920 * B2 * P0 + 406425600 * B2 * A0 - 1209600 * B2 + 11705057280 * B1 * P0 ^ 3
    - 1463132160 * B1 * P0 ^ 2 + 139601387520 * B1 * P0 * A0 + 642636288 * B1 * P0 - 5816724480 * B1 * A0 - 2624493312 * B1 * B0
    - 16392096 * B1 - 37456183296 * P0 ^ 4 * B0 + 74317824 * P0 ^ 4 + 14267429683200 * P0 ^ 3 * A0 ^ 2 + 118895247360 * P0 ^ 3 * A0
    + 6242697216 * P0 ^ 3 * B0 + 235312128 * P0 ^ 3 - 1783428710400 * P0 ^ 2 * A0 ^ 2 - 1507026124800 * P0 ^ 2 * A0 * B0
    - 11871774720 * P0 ^ 2 * A0 - 6669444096 * P0 ^ 2 * B0 - 17729280 * P0 ^ 2 + 833421312000 * P0 * A0 ^ 3 + 84727296000 * P0 * A0 ^ 2
    + 125585510400 * P0 * A0 * B0 + 413475840 * P0 * A0 + 24507463680 * P0 * B0 ^ 2 + 422924544 * P0 * B0 + 414768 * P0
    - 34725888000 * A0 ^ 3 - 75362918400 * A0 ^ 2 * B0 - 1208793600 * A0 ^ 2 - 3244389120 * A0 * B0 - 3073440 * A0
    - 1021144320 * B0 ^ 2 - 7690032 * B0 + 720) * hA0 + (398131200 * P1 * A0 ^ 2 + 3317760 * P1 * A0 + 6912 * P1
    - 49766400 * A2 * A0 - 207360 * A2 + 1094860800 * A1 ^ 2 + 31983206400 * A1 * P0 * A0 + 133263360 * A1 * P0
    - 1332633600 * A1 * A0 - 2775306240 * A1 * B0 - 46080 * A1 - 17418240 * B3 + 139345920 * B2 * P0 - 5806080 * B2
    - 975421440 * B1 * P0 ^ 2 + 81285120 * B1 * P0 - 2334044160 * B1 * A0 - 11418624 * B1 + 3121348608 * P0 ^ 3 * B0
    - 6193152 * P0 ^ 3 - 397467648000 * P0 ^ 2 * A0 ^ 2 - 3312230400 * P0 ^ 2 * A0 - 390168576 * P0 ^ 2 * B0 - 6126336 * P0 ^ 2
    + 33122304000 * P0 * A0 ^ 2 + 29262643200 * P0 * A0 * B0 + 217958400 * P0 * A0 + 138184704 * P0 * B0 + 300864 * P0
    + 15482880000 * A0 ^ 3 - 496512000 * A0 ^ 2 - 1219276800 * A0 * B0 - 2524800 * A0 + 84333312 * B0 ^ 2 - 3898944 * B0
    - 3456) * hA1 + (-66355200 * A1 * A0 - 276480 * A1 - 17418240 * B2 + 69672960 * B1 * P0 - 2903040 * B1 - 222953472 * P0 ^ 2 * B0
    + 442368 * P0 ^ 2 + 11214028800 * P0 * A0 ^ 2 + 93450240 * P0 * A0 + 18579456 * P0 * B0 + 157824 * P0 - 467251200 * A0 ^ 2
    - 888330240 * A0 * B0 - 2131200 * A0 - 4088448 * B0) * hA2 + (-8709120 * B1 + 13934592 * P0 * B0 - 27648 * P0
    - 107827200 * A0 ^ 2 - 898560 * A0 - 580608 * B0 - 720) * hA3 + (-1741824 * B0 + 3456) * hA4 + (-6462167040 * B1 * P0 ^ 2
    + 538513920 * B1 * P0 - 841881600 * B1 * A0 - 14726880 * B1 - 676026777600 * P0 ^ 4 * A0 - 2816778240 * P0 ^ 4
    + 112671129600 * P0 ^ 3 * A0 + 147009945600 * P0 ^ 3 * B0 + 177776640 * P0 ^ 3 - 1323786240000 * P0 ^ 2 * A0 ^ 2
    - 18073497600 * P0 ^ 2 * A0 - 18376243200 * P0 ^ 2 * B0 - 15863040 * P0 ^ 2 + 110315520000 * P0 * A0 ^ 2 + 100241971200 * P0 * A0 * B0
    + 881176320 * P0 * A0 + 1183351680 * P0 * B0 + 237168 * P0 - 30965760000 * A0 ^ 3 - 2685312000 * A0 ^ 2 - 4176748800 * A0 * B0
    - 13063680 * A0 - 1270080000 * B0 ^ 2 - 19586448 * B0 - 720) * hB0 + (133249536 * P1 * B0 - 264384 * P1 - 1269043200 * A1 * A0
    - 5287680 * A1 - 11104128 * B2 + 432843264 * B1 * P0 - 18035136 * B1 + 40012185600 * P0 ^ 3 * A0 + 166717440 * P0 ^ 3
    - 5001523200 * P0 ^ 2 * A0 - 3168377856 * P0 ^ 2 * B0 - 14553216 * P0 ^ 2 - 895795200 * P0 * A0 ^ 2 + 200931840 * P0 * A0
    + 264031488 * P0 * B0 + 328896 * P0 + 37324800 * A0 ^ 2 - 60238080 * A0 * B0 - 1219680 * A0 - 5751648 * B0 + 5184) * hB1
    + (-16257024 * B1 - 1891123200 * P0 ^ 2 * A0 - 7879680 * P0 ^ 2 + 157593600 * P0 * A0 + 148925952 * P0 * B0
    + 361152 * P0 + 78796800 * A0 ^ 2 - 2626560 * A0 - 6205248 * B0) * hB2 + (64696320 * P0 * A0 + 269568 * P0 - 2695680 * A0
    - 6023808 * B0 + 720) * hB3 + (-1244160 * A0 - 5184) * hB4 + (-66) * hD1 + (66) * hD4 + (10368) * hS2 + (-10368) * hS5
    + (401717565849600 * P0 ^ 4 * A0 * B0 - 797058662400 * P0 ^ 4 * A0 + 1673823191040 * P0 ^ 4 * B0 - 3321077760 * P0 ^ 4
    + 48206107901952000 * P0 ^ 3 * A0 ^ 3 * B0 - 5356234211328000 * P0 ^ 3 * A0 ^ 3 + 602576348774400 * P0 ^ 3 * A0 ^ 2 * B0
    - 66952927641600 * P0 ^ 3 * A0 ^ 2 - 2812022960947200 * P0 ^ 3 * A0 * B0 * W - 82017336360960 * P0 ^ 3 * A0 * B0
    + 5579410636800 * P0 ^ 3 * A0 * W - 111256104960 * P0 ^ 3 * A0 - 79088145776640 * P0 ^ 3 * B0 ^ 2 - 11716762337280 * P0 ^ 3 * B0 * W
    - 34871316480 * P0 ^ 3 * B0 + 23247544320 * P0 ^ 3 * W + 5784732948234240000 * P0 ^ 2 * A0 ^ 5 * B0 - 642748105359360000 * P0 ^ 2 * A0 ^ 5
    + 120515269754880000 * P0 ^ 2 * A0 ^ 4 * B0 - 13390585528320000 * P0 ^ 2 * A0 ^ 4 - 674885510627328000 * P0 ^ 2 * A0 ^ 3 * B0 * W
    - 9239504014540800 * P0 ^ 2 * A0 ^ 3 * B0 + 38163168755712000 * P0 ^ 2 * A0 ^ 3 * W + 796460868403200 * P0 ^ 2 * A0 ^ 3
    - 9490577493196800 * P0 ^ 2 * A0 ^ 2 * B0 ^ 2 - 8436068882841600 * P0 ^ 2 * A0 ^ 2 * B0 * W + 1587621296701440 * P0 ^ 2 * A0 ^ 2 * B0
    + 477039609446400 * P0 ^ 2 * A0 ^ 2 * W + 7527222743040 * P0 ^ 2 * A0 ^ 2 - 79088145776640 * P0 ^ 2 * A0 * B0 ^ 2
    + 19684160726630400 * P0 ^ 2 * A0 * B0 * W ^ 2 + 562404592189440 * P0 ^ 2 * A0 * B0 * W + 20887918571520 * P0 ^ 2 * A0 * B0
    - 39055874457600 * P0 ^ 2 * A0 * W ^ 2 + 802040279040 * P0 ^ 2 * A0 * W + 4151347200 * P0 ^ 2 * A0 + 553617020436480 * P0 ^ 2 * B0 ^ 2 * W
    + 13181357629440 * P0 ^ 2 * B0 ^ 2 + 82017336360960 * P0 ^ 2 * B0 * W ^ 2 + 244099215360 * P0 ^ 2 * B0 * W + 5811886080 * P0 ^ 2 * B0
    - 162732810240 * P0 ^ 2 * W ^ 2 + 694167953788108800000 * P0 * A0 ^ 7 * B0 - 77129772643123200000 * P0 * A0 ^ 7
    + 20246565318819840000 * P0 * A0 ^ 6 * B0 - 2249618368757760000 * P0 * A0 ^ 6 - 121479391912919040000 * P0 * A0 ^ 5 * B0 * W
    - 988225211990016000 * P0 * A0 ^ 5 * B0 + 9078816988200960000 * P0 * A0 ^ 5 * W + 82184718680064000 * P0 * A0 ^ 5
    - 1138869299183616000 * P0 * A0 ^ 4 * B0 ^ 2 - 2530820664852480000 * P0 * A0 ^ 4 * B0 * W + 181275051589632000 * P0 * A0 ^ 4 * B0
    + 189142020587520000 * P0 * A0 ^ 4 * W - 1580475359232000 * P0 * A0 ^ 4 - 18981154986393600 * P0 * A0 ^ 3 * B0 ^ 2
    + 7086297861586944000 * P0 * A0 ^ 3 * B0 * W ^ 2 + 123729010281676800 * P0 * A0 ^ 3 * B0 * W + 4094171525283840 * P0 * A0 ^ 3 * B0
    - 271828886224896000 * P0 * A0 ^ 3 * W ^ 2 - 5001941635891200 * P0 * A0 ^ 3 * W - 101442447912960 * P0 * A0 ^ 3
    + 132868084904755200 * P0 * A0 ^ 2 * B0 ^ 2 * W + 1502674769756160 * P0 * A0 ^ 2 * B0 ^ 2 + 88578723269836800 * P0 * A0 ^ 2 * B0 * W ^ 2
    - 10521652578877440 * P0 * A0 ^ 2 * B0 * W - 187642553978880 * P0 * A0 ^ 2 * B0 - 3397861077811200 * P0 * A0 ^ 2 * W ^ 2
    - 51888518922240 * P0 * A0 ^ 2 * W - 607374028800 * P0 * A0 ^ 2 + 1107234040872960 * P0 * A0 * B0 ^ 2 * W - 73004442255360 * P0 * A0 * B0 ^ 2
    - 137789125086412800 * P0 * A0 * B0 * W ^ 3 - 3854814808965120 * P0 * A0 * B0 * W ^ 2 - 145971330785280 * P0 * A0 * B0 * W
    - 1663349022720 * P0 * A0 * B0 + 273391121203200 * P0 * A0 * W ^ 3 - 5777014763520 * P0 * A0 * W ^ 2 - 29059430400 * P0 * A0 * W
    - 152064000 * P0 * A0 - 3875319143055360 * P0 * B0 ^ 2 * W ^ 2 - 92269503406080 * P0 * B0 ^ 2 * W - 1182942351360 * P0 * B0 ^ 2
    - 574121354526720 * P0 * B0 * W ^ 3 - 1708694507520 * P0 * B0 * W ^ 2 - 40683202560 * P0 * B0 * W - 53222400 * P0 * B0
    + 1139129671680 * P0 * W ^ 3 - 190080 * P0 + 83300154454573056000000 * A0 ^ 9 * B0 - 9255572717174784000000 * A0 ^ 9
    + 3123755792046489600000 * A0 ^ 8 * B0 - 347083976894054400000 * A0 ^ 8 - 19436702706067046400000 * A0 ^ 7 * B0 * W
    - 98340460119982080000 * A0 ^ 7 * B0 + 1629366447085977600000 * A0 ^ 7 * W + 7612547872849920000 * A0 ^ 7 - 136664315902033920000 * A0 ^ 6 * B0 ^ 2
    - 566903828926955520000 * A0 ^ 6 * B0 * W + 20764780978765824000 * A0 ^ 6 * B0 + 47523188040007680000 * A0 ^ 6 * W
    - 107472324427776000 * A0 ^ 6 - 3416607897550848000 * A0 ^ 5 * B0 ^ 2 + 1700711486780866560000 * A0 ^ 5 * B0 * W ^ 2
    + 19234237052878848000 * A0 ^ 5 * B0 * W + 672575634623692800 * A0 ^ 5 * B0 - 96171185264394240000 * A0 ^ 5 * W ^ 2
    - 986384006479872000 * A0 ^ 5 * W - 13753569108787200 * A0 ^ 5 + 23916255282855936000 * A0 ^ 4 * B0 ^ 2 * W
    + 161339817384345600 * A0 ^ 4 * B0 ^ 2 + 35431489307934720000 * A0 ^ 4 * B0 * W ^ 2 - 2407794660311040000 * A0 ^ 4 * B0 * W
    - 18422934952181760 * A0 ^ 4 * B0 - 2003566359674880000 * A0 ^ 4 * W ^ 2 - 165236391936000 * A0 ^ 4 * W + 99022915031040 * A0 ^ 4
    + 398604254714265600 * A0 ^ 3 * B0 ^ 2 * W - 7257858300887040 * A0 ^ 3 * B0 ^ 2 - 66138780041478144000 * A0 ^ 3 * B0 * W ^ 3
    - 1240102125777715200 * A0 ^ 3 * B0 * W ^ 2 - 56697412950097920 * A0 ^ 3 * B0 * W - 101376281825280 * A0 ^ 3 * B0
    + 1935609138118656000 * A0 ^ 3 * W ^ 3 + 30922488601804800 * A0 ^ 3 * W ^ 2 + 654721484820480 * A0 ^ 3 * W + 4775691571200 * A0 ^ 3
    - 1395114891499929600 * A0 ^ 2 * B0 ^ 2 * W ^ 2 - 20483829756149760 * A0 ^ 2 * B0 ^ 2 * W - 214957524418560 * A0 ^ 2 * B0 ^ 2
    - 826734750518476800 * A0 ^ 2 * B0 * W ^ 3 + 69591709902274560 * A0 ^ 2 * B0 * W ^ 2 + 1162644562759680 * A0 ^ 2 * B0 * W
    + 10621445345280 * A0 ^ 2 * B0 + 24195114226483200 * A0 ^ 2 * W ^ 3 + 357442617692160 * A0 ^ 2 * W ^ 2 + 4222558771200 * A0 ^ 2 * W
    + 21570278400 * A0 ^ 2 - 11625957429166080 * A0 * B0 ^ 2 * W ^ 2 + 418761592381440 * A0 * B0 ^ 2 * W + 5999207639040 * A0 * B0 ^ 2
    + 964523875604889600 * A0 * B0 * W ^ 4 + 26409582308229120 * A0 * B0 * W ^ 3 + 1020090620989440 * A0 * B0 * W ^ 2
    + 11602759956480 * A0 * B0 * W + 63121766400 * A0 * B0 - 1913737848422400 * A0 * W ^ 4 + 41578233016320 * A0 * W ^ 3
    + 203416012800 * A0 * W ^ 2 + 1064448000 * A0 * W - 1140480 * A0 + 1154777057280 * B0 ^ 3 + 27127234001387520 * B0 ^ 2 * W ^ 3
    + 645886523842560 * B0 ^ 2 * W ^ 2 + 8280596459520 * B0 ^ 2 * W + 43924446720 * B0 ^ 2 + 4018849481687040 * B0 * W ^ 4
    + 11960861552640 * B0 * W ^ 3 + 284782417920 * B0 * W ^ 2 + 372556800 * B0 * W + 1330560 * B0 - 7973907701760 * W ^ 4
    + 1330560 * W) * hW

/-! ## 4. The congruence -/

/-- **`6 (θ⁴ − θ)(Δ − θS₉) ∈ 49 ℤ[[q]]`.** -/
theorem series_mod49 : ∃ Q : PowerSeries ℤ, 6 * (Dj 4 - Sj 5 - Dj 1 + Sj 2) = 49 * Q := by
  obtain ⟨W, hW⟩ := sZ_fermat 7 (k := 7) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hW
  have hW' : 1 * Pj 0 = 120 * Aj 0 ^ 2 + Aj 0 - 7 * W := by
    simp only [Pj, Aj, Function.iterate_zero, id_eq]
    linear_combination sZ7_eq - hW
  have h := cert49 (Aj 0) (Aj 1) (Aj 2) (Aj 3) (Aj 4) (Aj 5) (Bj 0) (Bj 1) (Bj 2) (Bj 3) (Bj 4) (Bj 5) (Dj 1) (Dj 4) (Pj 0) (Pj 1) (Pj 2) (Pj 3) (Pj 4) (Sj 2) (Sj 5) W levelP0 levelP1 levelP2 levelP3 levelA0 levelA1 levelA2 levelA3 levelA4 levelB0 levelB1 levelB2 levelB3 levelB4 levelD1 levelD4 levelS2 levelS5 hW'
  exact ⟨_, sub_eq_zero.1 (cancel_mul_eq_zero 19008 h)⟩

/-- **`n (n³ − 1)(τ(n) − n σ₉(n)) ≡ 0 (mod 49)`** for every `n`. -/
theorem tauZ_mod49 (n : ℕ) : (49 : ℤ) ∣ (n : ℤ) * ((n : ℤ) ^ 3 - 1) * (tauZ n - n * σ 9 n) := by
  have h := dvd_of_series (m := 49) (c := 6) (by norm_num [Int.isCoprime_iff_gcd_eq_one]) series_mod49 n
  have e : PowerSeries.coeff n (Dj 4 - Sj 5 - Dj 1 + Sj 2) =
      (n : ℤ) * ((n : ℤ) ^ 3 - 1) * (tauZ n - n * σ 9 n) := by
    simp only [Dj, Sj, map_add, map_sub, coeff_iterate_theta, coeff_deltaZ, coeff_sZ]
    ring
  rwa [e] at h

attribute [local instance 2000] ZMod.decidableEq in
theorem zmod49_root : ∀ x : ZMod 49, x * (x ^ 3 - 1) * (x * (1 + x ^ 9)) = 0 →
    x.val % 7 = 0 ∨ x.val % 7 = 1 ∨ x.val % 7 = 2 ∨ x.val % 7 = 4 ∨ x.val = 19 ∨ x.val = 31 ∨ x.val = 48 := by
  decide

/-- **`τ(p) = 0` forces `p ≡ 19, 31, 48 (mod 49)`**, given `p ≡ 3, 5, 6 (mod 7)` (`tau_zero_mod7` forces it). -/
theorem tau_zero_mod49_of_mod7 {p : ℕ} (hp : p.Prime) (h0 : RH.Rank16Holonomy.tau p = 0)
    (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48 := by
  have h := tauZ_mod49 p
  rw [← tau_eq_tauZ hp.pos, h0, RH.Rank24Ladder.sigma_prime hp] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : (p : ZMod 49) * ((p : ZMod 49) ^ 3 - 1) * ((p : ZMod 49) * (1 + (p : ZMod 49) ^ 9)) = 0 := by
    linear_combination -hz
  have hm : p % 49 % 7 = p % 7 := Nat.mod_mod_of_dvd p (by norm_num)
  rcases zmod49_root _ hx with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [ZMod.val_natCast] at h1 <;> omega

end RH.LehmerClasses
