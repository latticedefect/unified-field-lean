import Vendor.Whole.Dec24.LehmerClasses.TauTwoAdic
import Vendor.Whole.Dec24.LehmerClasses.TauOneTwentyFive

/-!
# `n⁴ (τ(n) − F(n)) ≡ 0 (mod 2¹¹)` at every `n`, with `F = −504 S₁₁ − 266 θS₉ − 199 θ²S₇ − 636 θ³S₅ − 967 θ⁴S₃ + 525 θ⁵P`

In the coordinates `P = S₁`, `Z = (X − P²)/2` with `X = (S₃ − S₁)/2`, and `Y = (S₅ − S₃)/8`, Ramanujan's equations have
no `2` in their denominators. `X` and `Y` are integral by Fermat on the divisors (`d³ ≡ d (mod 2)`, `d⁵ ≡ d³ (mod 8)`,
`sZ3_eq_fX2`, `sZ5_eq_fY8`); `Z` is integral because `θY` is: `70 θY = 465P² + 1930PX + 2000X² − 840PY − X − 14Y`
(`hY_PXY`) makes `X − P² = 2 (232P² + 965PX + 1000X² − 420PY − 7Y − 35 θY)` (`fZ`, `hXZ`). In `P, Z, Y`:

* `105 θP = 105P − 35P² + 350Z`, `105 θZ = −385P³ − 252P² − 1190PZ + 21Z + 147Y`,
  `105 θY = 3000P⁴ + 2895P³ + 12000P²Z + 696P² + 5790PZ + 12000Z² − 1260PY − 3Z − 21Y`

(`nfP1₂`, `nfZ1₂`, `nfY1₂`). Differentiating gives every `θʲ` needed as an integer polynomial in `P, Z, Y` over an odd
constant (`nf…₂`), and so `G = Δ − F` and `θ⁴G` (`nfG0₂` … `nfG4₂`). Fermat on `n` gives `θ²f − θf ∈ 2 ℤ[[q]]` and
`θ(θ − 1)(θ − 2)(θ − 3) f ∈ 8 ℤ[[q]]` (`theta_two_ff`, `theta_four_ff`). One polynomial identity (`series_mod2048`,
checked by `linear_combination`) reads

`L θ⁴G = 2¹¹ Q + 2¹⁰ (h₁ (θ²Z − θZ) + h₂ (θ²Y − θY)) + 2⁹ (h₃ (θ²P − θP)(θ²Z − θZ) + h₄ (θ²Z − θZ)²) + 2⁸ h₅ f₄(θ) Z`

with `L` odd, so `θ⁴(Δ − F) ∈ 2¹¹ ℤ[[q]]`. On coefficients: **`n⁴ (τ(n) − F(n)) ≡ 0 (mod 2048)`** (`tauZ_mod2048`), i.e.
`τ(n) ≡ F(n) (mod 2¹¹)` at every odd `n`: a weight-12 form of Kolberg's congruences (`τ(n) ≡ σ₁₁(n) (mod 2¹¹)` for
`n ≡ 1 (mod 8)`, `≡ 1217 σ₁₁(n) (mod 2¹³)`, `1537 σ₁₁(n) (mod 2¹²)`, `705 σ₁₁(n) (mod 2¹⁴)` on the other odd classes),
read mod `2¹¹` and found by solving for the divisor-sum combination on the coefficients. At an odd prime the only odd
root of `F ≡ 0 (mod 2048)` is `−1` (`zmod2048_root`): **`τ(p) = 0` forces `p ≡ −1 (mod 2048)`** (`tau_zero_mod2048`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.LehmerClasses

open RH.RamanujanBlock (sZ tauZ)
open scoped ArithmeticFunction.sigma

/-! ## 1. The coordinates `X = (S₃ − S₁)/2`, `Y = (S₅ − S₃)/8`, `Z = (X − P²)/2` -/

theorem dvd_sigma_of_pow {m : ℕ} [NeZero m] {k j : ℕ} (h : ∀ x : ZMod m, x ^ k = x ^ j) (n : ℕ) :
    (m : ℤ) ∣ (σ k n : ℤ) - σ j n := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun d _ => h _

/-- `X = (S₃ − S₁)/2`. -/
def fX2 : PowerSeries ℤ := PowerSeries.mk fun n => ((σ 3 n : ℤ) - σ 1 n) / 2

/-- `Y = (S₅ − S₃)/8`. -/
def fY8 : PowerSeries ℤ := PowerSeries.mk fun n => ((σ 5 n : ℤ) - σ 3 n) / 8

/-- **`S₃ = S₁ + 2X`** (`d³ ≡ d (mod 2)`). -/
theorem sZ3_eq_fX2 : sZ 3 = sZ 1 + 2 * fX2 := by
  ext n
  have hd := dvd_sigma_of_pow (m := 2) zmod2_cube n
  push_cast at hd
  rw [map_add, RH.RamanujanBlock.coeff_ofNat_mul, coeff_sZ, coeff_sZ, fX2, PowerSeries.coeff_mk,
    Int.mul_ediv_cancel' hd]
  ring

/-- **`S₅ = S₃ + 8Y`** (`d⁵ ≡ d³ (mod 8)`). -/
theorem sZ5_eq_fY8 : sZ 5 = sZ 3 + 8 * fY8 := by
  ext n
  have hd := dvd_sigma_of_pow (m := 8) zmod8_five n
  push_cast at hd
  rw [map_add, RH.RamanujanBlock.coeff_ofNat_mul, coeff_sZ, coeff_sZ, fY8, PowerSeries.coeff_mk,
    Int.mul_ediv_cancel' hd]
  ring

/-- `70 θY = 465P² + 1930PX + 2000X² − 840PY − X − 14Y` (`5 rel_tB − 7 rel_tA`, cancelling `24`). -/
theorem hY_PXY : 70 * theta fY8 = 465 * sZ 1 ^ 2 + 1930 * sZ 1 * fX2 + 2000 * fX2 ^ 2 - 840 * sZ 1 * fY8 - fX2 -
    14 * fY8 := by
  have hB := rel_tB
  have hA := rel_tA
  rw [sZ5_eq_fY8, sZ3_eq_fX2] at hB
  rw [sZ5_eq_fY8, sZ3_eq_fX2] at hA
  simp only [theta_add, theta_ofNat_mul] at hB hA
  exact cancel_ofNat 24 (by linear_combination 5 * hB - 7 * hA)

/-- `Z = (X − P²)/2`, written through `θY` (`hY_PXY`). -/
def fZ : PowerSeries ℤ :=
  232 * sZ 1 ^ 2 + 965 * sZ 1 * fX2 + 1000 * fX2 ^ 2 - 420 * sZ 1 * fY8 - 7 * fY8 - 35 * theta fY8

/-- **`X = P² + 2Z`.** -/
theorem hXZ : fX2 = sZ 1 ^ 2 + 2 * fZ := by
  unfold fZ
  linear_combination hY_PXY

theorem theta_pow_seven (f : PowerSeries ℤ) : theta (f ^ 7) = 7 * f ^ 6 * theta f := by
  rw [show f ^ 7 = f ^ 6 * f by ring, theta_mul, theta_pow_six]; ring

theorem theta_pow_eight (f : PowerSeries ℤ) : theta (f ^ 8) = 8 * f ^ 7 * theta f := by
  rw [show f ^ 8 = f ^ 7 * f by ring, theta_mul, theta_pow_seven]; ring

theorem theta_pow_nine (f : PowerSeries ℤ) : theta (f ^ 9) = 9 * f ^ 8 * theta f := by
  rw [show f ^ 9 = f ^ 8 * f by ring, theta_mul, theta_pow_eight]; ring

theorem theta_pow_ten (f : PowerSeries ℤ) : theta (f ^ 10) = 10 * f ^ 9 * theta f := by
  rw [show f ^ 10 = f ^ 9 * f by ring, theta_mul, theta_pow_nine]; ring

/-- `θʲ Z`. -/
def Zj (j : ℕ) : PowerSeries ℤ := theta^[j] fZ
/-- `θʲ Y`. -/
def Y8j (j : ℕ) : PowerSeries ℤ := theta^[j] fY8
/-- `θʲ S₇`. -/
def S7j (j : ℕ) : PowerSeries ℤ := theta^[j] (sZ 7)

theorem theta_Zj (j : ℕ) : theta (Zj j) = Zj (j + 1) := (Function.iterate_succ_apply' theta j fZ).symm
theorem theta_Y8j (j : ℕ) : theta (Y8j j) = Y8j (j + 1) := (Function.iterate_succ_apply' theta j fY8).symm
theorem theta_S7j (j : ℕ) : theta (S7j j) = S7j (j + 1) := (Function.iterate_succ_apply' theta j (sZ 7)).symm

theorem sZ3_coord : sZ 3 = Pj 0 + 2 * Pj 0 ^ 2 + 4 * Zj 0 := by
  rw [sZ3_eq_fX2, hXZ]
  simp only [Pj, Zj, Function.iterate_zero, id_eq]
  ring

theorem sZ5_coord : sZ 5 = Pj 0 + 2 * Pj 0 ^ 2 + 4 * Zj 0 + 8 * Y8j 0 := by
  rw [sZ5_eq_fY8, sZ3_coord]
  simp only [Y8j, Function.iterate_zero, id_eq]

/-- **Fermat on `n`**: `θ²f − θf ∈ 2 ℤ[[q]]` (`n(n − 1)` is even). -/
theorem theta_two_ff (f : PowerSeries ℤ) : ∃ Q : PowerSeries ℤ, theta^[2] f - theta f = 2 * Q := by
  have hz : ∀ x : ZMod 2, x ^ 2 - x = 0 := by decide
  have hd : ∀ n : ℕ, (2 : ℤ) ∣ (n : ℤ) ^ 2 - n := fun n => by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ 2 - n) 2).1 (by
      push_cast
      exact hz _)
    exact_mod_cast h
  refine ⟨PowerSeries.mk fun n => ((n : ℤ) ^ 2 - n) / 2 * PowerSeries.coeff n f, ?_⟩
  ext n
  have h2 := Int.ediv_mul_cancel (hd n)
  rw [map_sub, coeff_iterate_theta, coeff_theta, RH.RamanujanBlock.coeff_ofNat_mul, PowerSeries.coeff_mk]
  linear_combination (-(PowerSeries.coeff n f)) * h2

/-- **Fermat on `n`**: `θ(θ − 1)(θ − 2)(θ − 3) f ∈ 8 ℤ[[q]]` (`n(n − 1)(n − 2)(n − 3)` is divisible by `24`). -/
theorem theta_four_ff (f : PowerSeries ℤ) :
    ∃ Q : PowerSeries ℤ, theta^[4] f - 6 * theta^[3] f + 11 * theta^[2] f - 6 * theta f = 8 * Q := by
  have hz : ∀ x : ZMod 8, x ^ 4 - 6 * x ^ 3 + 11 * x ^ 2 - 6 * x = 0 := by decide
  have hd : ∀ n : ℕ, (8 : ℤ) ∣ (n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 11 * (n : ℤ) ^ 2 - 6 * n := fun n => by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 11 * (n : ℤ) ^ 2 - 6 * n) 8).1 (by
      push_cast
      exact hz _)
    exact_mod_cast h
  refine ⟨PowerSeries.mk fun n => ((n : ℤ) ^ 4 - 6 * (n : ℤ) ^ 3 + 11 * (n : ℤ) ^ 2 - 6 * n) / 8 *
    PowerSeries.coeff n f, ?_⟩
  ext n
  have h8 := Int.ediv_mul_cancel (hd n)
  rw [map_sub, map_add, map_sub, coeff_iterate_theta, RH.RamanujanBlock.coeff_ofNat_mul, coeff_iterate_theta,
    RH.RamanujanBlock.coeff_ofNat_mul, coeff_iterate_theta, RH.RamanujanBlock.coeff_ofNat_mul, coeff_theta,
    RH.RamanujanBlock.coeff_ofNat_mul, PowerSeries.coeff_mk]
  linear_combination (-(PowerSeries.coeff n f)) * h8

/-! ## 2. Ramanujan's equations in `P, Z, Y` -/

/-- `105 θP = 105P − 35P² + 350Z` (`rel_tP`, cancelling `2`). -/
theorem nfP1₂ : 105 * Pj 1 = 105 * Pj 0 + 350 * Zj 0 - 35 * Pj 0 ^ 2 := by
  have h := rel_tP
  rw [sZ3_eq_fX2, hXZ] at h
  simp only [Pj, Zj, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 2 (by linear_combination 35 * h)

/-- `105 θZ = −385P³ − 252P² − 1190PZ + 21Z + 147Y` (`7 rel_tA − (35 + 140P) rel_tP`, cancelling `8`). -/
theorem nfZ1₂ : 105 * Zj 1 = 147 * Y8j 0 + 21 * Zj 0 - 1190 * Pj 0 * Zj 0 - 252 * Pj 0 ^ 2 - 385 * Pj 0 ^ 3 := by
  have hA := rel_tA
  have hP := rel_tP
  rw [sZ5_eq_fY8, sZ3_eq_fX2, hXZ] at hA
  rw [sZ3_eq_fX2, hXZ] at hP
  simp only [theta_add, theta_ofNat_mul, theta_sq] at hA
  simp only [Pj, Zj, Y8j, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 8 (by linear_combination 7 * hA - (35 + 140 * sZ 1) * hP)

/-- `105 θY` (`3 hY_PXY` with `X = P² + 2Z`, cancelling `2`). -/
theorem nfY1₂ : 105 * Y8j 1 =
    5790 * Pj 0 * Zj 0 - 21 * Y8j 0 - 3 * Zj 0 - 1260 * Pj 0 * Y8j 0 + 696 * Pj 0 ^ 2
    + 12000 * Zj 0 ^ 2 + 12000 * Pj 0 ^ 2 * Zj 0 + 2895 * Pj 0 ^ 3 + 3000 * Pj 0 ^ 4 := by
  have h := hY_PXY
  rw [hXZ] at h
  simp only [Pj, Zj, Y8j, Function.iterate_one, Function.iterate_zero, id_eq]
  exact cancel_ofNat 2 (by linear_combination 3 * h)

/-! ## 3. The derivatives needed, as polynomials in `P, Z, Y` -/

theorem nfA0₂ : Aj 0 = Pj 0 + 4 * Zj 0 + 2 * Pj 0 ^ 2 := by
  simp only [Aj, Function.iterate_zero, id_eq]
  rw [sZ3_coord]
  ring

theorem nfB0₂ : Bj 0 = Pj 0 + 8 * Y8j 0 + 4 * Zj 0 + 2 * Pj 0 ^ 2 := by
  simp only [Bj, Function.iterate_zero, id_eq]
  rw [sZ5_coord]
  ring

theorem nfS70₂ : S7j 0 =
    Pj 0 + 4 * Zj 0 + 960 * Pj 0 * Zj 0 + 122 * Pj 0 ^ 2 + 1920 * Zj 0 ^ 2
    + 1920 * Pj 0 ^ 2 * Zj 0 + 480 * Pj 0 ^ 3 + 480 * Pj 0 ^ 4 := by
  simp only [S7j, Function.iterate_zero, id_eq]
  rw [sZ7_eq, sZ3_coord]
  ring

theorem nfS90₂ : 11 * Sj 0 =
    11 * Pj 0 + 168 * Y8j 0 + 44 * Zj 0 + 40320 * Pj 0 * Y8j 0 + 40320 * Pj 0 * Zj 0
    + 5062 * Pj 0 ^ 2 + 161280 * Zj 0 * Y8j 0 + 80640 * Zj 0 ^ 2 + 80640 * Pj 0 ^ 2 * Y8j 0 + 80640 * Pj 0 ^ 2 * Zj 0
    + 20160 * Pj 0 ^ 3 + 20160 * Pj 0 ^ 4 := by
  simp only [Sj, Function.iterate_zero, id_eq]
  rw [sZ9_eq, sZ5_coord, sZ3_coord]
  ring

theorem nfD0₂ : 3 * deltaZ =
    3 * Pj 0 + 14 * Y8j 0 + 12 * Zj 0 - 7056 * Pj 0 * Y8j 0 - 1128 * Pj 0 * Zj 0
    - 135 * Pj 0 ^ 2 - 28224 * Y8j 0 ^ 2 - 28224 * Zj 0 * Y8j 0 - 2256 * Zj 0 ^ 2 + 1152000 * Pj 0 * Zj 0 ^ 2
    - 14112 * Pj 0 ^ 2 * Y8j 0 + 285744 * Pj 0 ^ 2 * Zj 0 + 23436 * Pj 0 ^ 3 + 1536000 * Zj 0 ^ 3
    + 2304000 * Pj 0 ^ 2 * Zj 0 ^ 2 + 1152000 * Pj 0 ^ 3 * Zj 0 + 143436 * Pj 0 ^ 4 + 1152000 * Pj 0 ^ 4 * Zj 0
    + 288000 * Pj 0 ^ 5 + 192000 * Pj 0 ^ 6 := by
  have h := rel_D
  rw [sZ5_coord, sZ3_coord] at h
  exact cancel_ofNat 576 (by linear_combination h)

theorem nfS110₂ : 4095 * sZ 11 =
    4095 * Pj 0 - 126000 * Y8j 0 + 16380 * Zj 0 + 63504000 * Pj 0 * Y8j 0
    + 69854400 * Pj 0 * Zj 0 + 8739990 * Pj 0 ^ 2 + 254016000 * Y8j 0 ^ 2 + 254016000 * Zj 0 * Y8j 0
    + 139708800 * Zj 0 ^ 2 + 18289152000 * Pj 0 * Zj 0 ^ 2 + 127008000 * Pj 0 ^ 2 * Y8j 0
    + 4711996800 * Pj 0 ^ 2 * Zj 0 + 415951200 * Pj 0 ^ 3 + 24385536000 * Zj 0 ^ 3 + 36578304000 * Pj 0 ^ 2 * Zj 0 ^ 2
    + 18289152000 * Pj 0 ^ 3 * Zj 0 + 2321071200 * Pj 0 ^ 4 + 18289152000 * Pj 0 ^ 4 * Zj 0 + 4572288000 * Pj 0 ^ 5
    + 3048192000 * Pj 0 ^ 6 := by
  have h := sZ11_eq'
  have hD := rel_D
  rw [sZ5_coord] at h
  rw [sZ5_coord, sZ3_coord] at hD
  exact cancel_ofNat 16 (by linear_combination h + 441 * hD)

/-- `G = Δ − F = Δ + 504 S₁₁ + 266 θS₉ + 199 θ²S₇ + 636 θ³S₅ + 967 θ⁴S₃ − 525 θ⁵P`. -/
def fG2 : PowerSeries ℤ := deltaZ + 504 * sZ 11 + 266 * Sj 1 + 199 * S7j 2 + 636 * Bj 3 + 967 * Aj 4 - 525 * Pj 5

/-- `θʲ G`. -/
def G2j (j : ℕ) : PowerSeries ℤ := theta^[j] fG2

theorem theta_G2j (j : ℕ) : theta (G2j j) = G2j (j + 1) := (Function.iterate_succ_apply' theta j fG2).symm

/-- `11025 θ^2` of `P`. -/
theorem nfP2₂ : 11025 * Pj 2 =
    11025 * Pj 0 + 51450 * Y8j 0 + 44100 * Zj 0 - 441000 * Pj 0 * Zj 0
    - 99225 * Pj 0 ^ 2 - 132300 * Pj 0 ^ 3 := by
  have h := congrArg theta nfP1₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (105 - 70 * Pj 0) * nfP1₂ + (350) * nfZ1₂

/-- `1157625 θ^3` of `P`. -/
theorem nfP3₂ : 1157625 * Pj 3 =
    1157625 * Pj 0 + 5402250 * Y8j 0 + 4630500 * Zj 0 - 129654000 * Pj 0 * Y8j 0
    + 120393000 * Pj 0 * Zj 0 + 3472875 * Pj 0 ^ 2 + 463050000 * Zj 0 ^ 2 + 1018710000 * Pj 0 ^ 2 * Zj 0
    + 208372500 * Pj 0 ^ 3 + 338026500 * Pj 0 ^ 4 := by
  have h := congrArg theta nfP2₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (11025 - 198450 * Pj 0 - 441000 * Zj 0 - 396900 * Pj 0 ^ 2) * nfP1₂ + (44100
    - 441000 * Pj 0) * nfZ1₂ + (51450) * nfY1₂

/-- `121550625 θ^4` of `P`. -/
theorem nfP4₂ : 121550625 * Pj 4 =
    121550625 * Pj 0 + 567236250 * Y8j 0 + 486202500 * Zj 0
    + 43758225000 * Pj 0 * Zj 0 + 3281866875 * Pj 0 ^ 2 + 90757800000 * Zj 0 * Y8j 0 + 126412650000 * Zj 0 ^ 2
    - 1944810000000 * Pj 0 * Zj 0 ^ 2 + 317652300000 * Pj 0 ^ 2 * Y8j 0 - 612615150000 * Pj 0 ^ 2 * Zj 0
    - 41327212500 * Pj 0 ^ 3 - 2722734000000 * Pj 0 ^ 3 * Zj 0 - 542115787500 * Pj 0 ^ 4
    - 828489060000 * Pj 0 ^ 5 := by
  have h := congrArg theta nfP3₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (1157625 + 6945750 * Pj 0 - 129654000 * Y8j 0 + 120393000 * Zj 0
    + 2037420000 * Pj 0 * Zj 0 + 625117500 * Pj 0 ^ 2 + 1352106000 * Pj 0 ^ 3) * nfP1₂ + (4630500 + 120393000 * Pj 0
    + 926100000 * Zj 0 + 1018710000 * Pj 0 ^ 2) * nfZ1₂ + (5402250 - 129654000 * Pj 0) * nfY1₂

/-- `12762815625 θ^5` of `P`. -/
theorem nfP5₂ : 12762815625 * Pj 5 =
    12762815625 * Pj 0 + 59559806250 * Y8j 0 + 51051262500 * Zj 0
    + 5717741400000 * Pj 0 * Y8j 0 + 10516560075000 * Pj 0 * Zj 0 + 957211171875 * Pj 0 ^ 2
    + 13341396600000 * Y8j 0 ^ 2 + 37165319100000 * Zj 0 * Y8j 0 + 27159271650000 * Zj 0 ^ 2
    - 571774140000000 * Pj 0 * Zj 0 * Y8j 0 - 490092120000000 * Pj 0 * Zj 0 ^ 2 - 52889107950000 * Pj 0 ^ 2 * Y8j 0
    - 233202167100000 * Pj 0 ^ 2 * Zj 0 - 22819914337500 * Pj 0 ^ 3 + 408410100000000 * Zj 0 ^ 3
    + 6738766650000000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 857661210000000 * Pj 0 ^ 3 * Y8j 0 + 2082891510000000 * Pj 0 ^ 3 * Zj 0
    + 136970537287500 * Pj 0 ^ 4 + 7657689375000000 * Pj 0 ^ 4 * Zj 0 + 1482528663000000 * Pj 0 ^ 5
    + 2146195075500000 * Pj 0 ^ 6 := by
  have h := congrArg theta nfP4₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (121550625 + 6563733750 * Pj 0 + 43758225000 * Zj 0 + 635304600000 * Pj 0 * Y8j 0
    - 1225230300000 * Pj 0 * Zj 0 - 123981637500 * Pj 0 ^ 2 - 1944810000000 * Zj 0 ^ 2
    - 8168202000000 * Pj 0 ^ 2 * Zj 0 - 2168463150000 * Pj 0 ^ 3 - 4142445300000 * Pj 0 ^ 4) * nfP1₂ + (486202500
    + 43758225000 * Pj 0 + 90757800000 * Y8j 0 + 252825300000 * Zj 0 - 3889620000000 * Pj 0 * Zj 0
    - 612615150000 * Pj 0 ^ 2 - 2722734000000 * Pj 0 ^ 3) * nfZ1₂ + (567236250 + 90757800000 * Zj 0
    + 317652300000 * Pj 0 ^ 2) * nfY1₂

/-- `11025 θ^2` of `Z`. -/
theorem nfZ2₂ : 11025 * Zj 2 =
    499800 * Pj 0 * Zj 0 - 360150 * Pj 0 * Y8j 0 + 44100 * Pj 0 ^ 2
    + 1347500 * Zj 0 ^ 2 + 2817500 * Pj 0 ^ 2 * Zj 0 + 613725 * Pj 0 ^ 3 + 939575 * Pj 0 ^ 4 := by
  have h := congrArg theta nfZ1₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (-(504 * Pj 0) - 1190 * Zj 0 - 1155 * Pj 0 ^ 2) * nfP1₂ + (21 - 1190 * Pj 0) * nfZ1₂
    + (147) * nfY1₂

/-- `1157625 θ^3` of `Z`. -/
theorem nfZ3₂ : 1157625 * Zj 3 =
    43218000 * Pj 0 * Y8j 0 + 94925250 * Pj 0 * Zj 0 + 9261000 * Pj 0 ^ 2
    + 270112500 * Zj 0 * Y8j 0 + 231525000 * Zj 0 ^ 2 - 5556600000 * Pj 0 * Zj 0 ^ 2 + 880566750 * Pj 0 ^ 2 * Y8j 0
    - 2081409750 * Pj 0 ^ 2 * Zj 0 - 186377625 * Pj 0 ^ 3 - 7594020000 * Pj 0 ^ 3 * Zj 0 - 1614886875 * Pj 0 ^ 4
    - 2296728000 * Pj 0 ^ 5 := by
  have h := congrArg theta nfZ2₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (88200 * Pj 0 - 360150 * Y8j 0 + 499800 * Zj 0 + 5635000 * Pj 0 * Zj 0
    + 1841175 * Pj 0 ^ 2 + 3758300 * Pj 0 ^ 3) * nfP1₂ + (499800 * Pj 0 + 2695000 * Zj 0 + 2817500 * Pj 0 ^ 2) * nfZ1₂
    + (-(360150 * Pj 0)) * nfY1₂

/-- `121550625 θ^4` of `Z`. -/
theorem nfZ4₂ : 121550625 * Zj 4 =
    17584323750 * Pj 0 * Y8j 0 + 18313627500 * Pj 0 * Zj 0 + 1944810000 * Pj 0 ^ 2
    + 39706537500 * Y8j 0 ^ 2 + 83194650000 * Zj 0 * Y8j 0 + 42137550000 * Zj 0 ^ 2
    - 1679019300000 * Pj 0 * Zj 0 * Y8j 0 - 742269150000 * Pj 0 * Zj 0 ^ 2 - 263575777500 * Pj 0 ^ 2 * Y8j 0
    - 473885370000 * Pj 0 ^ 2 * Zj 0 - 53198656875 * Pj 0 ^ 3 + 1296540000000 * Zj 0 ^ 3
    + 19253619000000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 2391468030000 * Pj 0 ^ 3 * Y8j 0 + 6831469260000 * Pj 0 ^ 3 * Zj 0
    + 567276766875 * Pj 0 ^ 4 + 21470702400000 * Pj 0 ^ 4 * Zj 0 + 4414232497500 * Pj 0 ^ 5
    + 5967325350000 * Pj 0 ^ 6 := by
  have h := congrArg theta nfZ3₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (18522000 * Pj 0 + 43218000 * Y8j 0 + 94925250 * Zj 0 + 1761133500 * Pj 0 * Y8j 0
    - 4162819500 * Pj 0 * Zj 0 - 559132875 * Pj 0 ^ 2 - 5556600000 * Zj 0 ^ 2 - 22782060000 * Pj 0 ^ 2 * Zj 0
    - 6459547500 * Pj 0 ^ 3 - 11483640000 * Pj 0 ^ 4) * nfP1₂ + (94925250 * Pj 0 + 270112500 * Y8j 0
    + 463050000 * Zj 0 - 11113200000 * Pj 0 * Zj 0 - 2081409750 * Pj 0 ^ 2 - 7594020000 * Pj 0 ^ 3) * nfZ1₂
    + (43218000 * Pj 0 + 270112500 * Zj 0 + 880566750 * Pj 0 ^ 2) * nfY1₂

/-- `11025 θ^2` of `Y`. -/
theorem nfY2₂ : 11025 * Y8j 2 =
    771750 * Pj 0 * Y8j 0 + 1102500 * Pj 0 * Zj 0 + 132300 * Pj 0 ^ 2
    + 3087000 * Zj 0 * Y8j 0 + 2278500 * Zj 0 ^ 2 - 35280000 * Pj 0 * Zj 0 ^ 2 + 3395700 * Pj 0 ^ 2 * Y8j 0
    - 14876400 * Pj 0 ^ 2 * Zj 0 - 1532475 * Pj 0 ^ 3 - 35280000 * Pj 0 ^ 3 * Zj 0 - 8007825 * Pj 0 ^ 4
    - 8820000 * Pj 0 ^ 5 := by
  have h := congrArg theta nfY1₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (1392 * Pj 0 - 1260 * Y8j 0 + 5790 * Zj 0 + 24000 * Pj 0 * Zj 0 + 8685 * Pj 0 ^ 2
    + 12000 * Pj 0 ^ 3) * nfP1₂ + (5790 * Pj 0 - 3 + 24000 * Zj 0 + 12000 * Pj 0 ^ 2) * nfZ1₂ + (-(21)
    - 1260 * Pj 0) * nfY1₂

/-- `105 θ^1` of `A`. -/
theorem nfA1₂ : 105 * Aj 1 =
    105 * Pj 0 + 588 * Y8j 0 + 434 * Zj 0 - 3360 * Pj 0 * Zj 0 - 623 * Pj 0 ^ 2
    - 1680 * Pj 0 ^ 3 := by
  have h := congrArg theta nfA0₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (1 + 4 * Pj 0) * nfP1₂ + (4) * nfZ1₂

/-- `11025 θ^2` of `A`. -/
theorem nfA2₂ : 11025 * Aj 2 =
    11025 * Pj 0 + 51450 * Y8j 0 + 44100 * Zj 0 - 1234800 * Pj 0 * Y8j 0
    + 2028600 * Pj 0 * Zj 0 + 165375 * Pj 0 ^ 2 + 5880000 * Zj 0 ^ 2 + 9408000 * Pj 0 ^ 2 * Zj 0 + 1896300 * Pj 0 ^ 3
    + 3234000 * Pj 0 ^ 4 := by
  have h := congrArg theta nfA1₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (105 - 1246 * Pj 0 - 3360 * Zj 0 - 5040 * Pj 0 ^ 2) * nfP1₂ + (434
    - 3360 * Pj 0) * nfZ1₂ + (588) * nfY1₂

/-- `1157625 θ^3` of `A`. -/
theorem nfA3₂ : 1157625 * Aj 3 =
    1157625 * Pj 0 + 5402250 * Y8j 0 + 4630500 * Zj 0 + 129654000 * Pj 0 * Y8j 0
    + 620487000 * Pj 0 * Zj 0 + 59038875 * Pj 0 ^ 2 + 1296540000 * Zj 0 * Y8j 0 + 1574370000 * Zj 0 ^ 2
    - 22226400000 * Pj 0 * Zj 0 ^ 2 + 2982042000 * Pj 0 ^ 2 * Y8j 0 - 7816284000 * Pj 0 ^ 2 * Zj 0
    - 652900500 * Pj 0 ^ 3 - 26671680000 * Pj 0 ^ 3 * Zj 0 - 5413054500 * Pj 0 ^ 4 - 7779240000 * Pj 0 ^ 5 := by
  have h := congrArg theta nfA2₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (11025 + 330750 * Pj 0 - 1234800 * Y8j 0 + 2028600 * Zj 0 + 18816000 * Pj 0 * Zj 0
    + 5688900 * Pj 0 ^ 2 + 12936000 * Pj 0 ^ 3) * nfP1₂ + (44100 + 2028600 * Pj 0 + 11760000 * Zj 0
    + 9408000 * Pj 0 ^ 2) * nfZ1₂ + (51450 - 1234800 * Pj 0) * nfY1₂

/-- `121550625 θ^4` of `A`. -/
theorem nfA4₂ : 121550625 * Aj 4 =
    121550625 * Pj 0 + 567236250 * Y8j 0 + 486202500 * Zj 0
    + 95295690000 * Pj 0 * Y8j 0 + 144888345000 * Pj 0 * Zj 0 + 14950726875 * Pj 0 ^ 2 + 190591380000 * Y8j 0 ^ 2
    + 508243680000 * Zj 0 * Y8j 0 + 344231370000 * Zj 0 ^ 2 - 7623655200000 * Pj 0 * Zj 0 * Y8j 0
    - 3422865600000 * Pj 0 * Zj 0 ^ 2 - 1080017820000 * Pj 0 ^ 2 * Y8j 0 - 2335716810000 * Pj 0 ^ 2 * Zj 0
    - 262063147500 * Pj 0 ^ 3 + 7779240000000 * Zj 0 ^ 3 + 77014476000000 * Pj 0 ^ 2 * Zj 0 ^ 2
    - 8386020720000 * Pj 0 ^ 3 * Y8j 0 + 25873752240000 * Pj 0 ^ 3 * Zj 0 + 1992944047500 * Pj 0 ^ 4
    + 77714607600000 * Pj 0 ^ 4 * Zj 0 + 15426232920000 * Pj 0 ^ 5 + 20576089800000 * Pj 0 ^ 6 := by
  have h := congrArg theta nfA3₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (1157625 + 118077750 * Pj 0 + 129654000 * Y8j 0 + 620487000 * Zj 0
    + 5964084000 * Pj 0 * Y8j 0 - 15632568000 * Pj 0 * Zj 0 - 1958701500 * Pj 0 ^ 2 - 22226400000 * Zj 0 ^ 2
    - 80015040000 * Pj 0 ^ 2 * Zj 0 - 21652218000 * Pj 0 ^ 3 - 38896200000 * Pj 0 ^ 4) * nfP1₂ + (4630500
    + 620487000 * Pj 0 + 1296540000 * Y8j 0 + 3148740000 * Zj 0 - 44452800000 * Pj 0 * Zj 0 - 7816284000 * Pj 0 ^ 2
    - 26671680000 * Pj 0 ^ 3) * nfZ1₂ + (5402250 + 129654000 * Pj 0 + 1296540000 * Zj 0
    + 2982042000 * Pj 0 ^ 2) * nfY1₂

/-- `105 θ^1` of `B`. -/
theorem nfB1₂ : 105 * Bj 1 =
    105 * Pj 0 + 420 * Y8j 0 + 410 * Zj 0 - 10080 * Pj 0 * Y8j 0 + 42960 * Pj 0 * Zj 0
    + 4945 * Pj 0 ^ 2 + 96000 * Zj 0 ^ 2 + 96000 * Pj 0 ^ 2 * Zj 0 + 21480 * Pj 0 ^ 3 + 24000 * Pj 0 ^ 4 := by
  have h := congrArg theta nfB0₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (1 + 4 * Pj 0) * nfP1₂ + (4) * nfZ1₂ + (8) * nfY1₂

/-- `11025 θ^2` of `B`. -/
theorem nfB2₂ : 11025 * Bj 2 =
    11025 * Pj 0 + 51450 * Y8j 0 + 44100 * Zj 0 + 4939200 * Pj 0 * Y8j 0
    + 10848600 * Pj 0 * Zj 0 + 1223775 * Pj 0 ^ 2 + 24696000 * Zj 0 * Y8j 0 + 24108000 * Zj 0 ^ 2
    - 282240000 * Pj 0 * Zj 0 ^ 2 + 27165600 * Pj 0 ^ 2 * Y8j 0 - 109603200 * Pj 0 ^ 2 * Zj 0 - 10363500 * Pj 0 ^ 3
    - 282240000 * Pj 0 ^ 3 * Zj 0 - 60828600 * Pj 0 ^ 4 - 70560000 * Pj 0 ^ 5 := by
  have h := congrArg theta nfB1₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (105 + 9890 * Pj 0 - 10080 * Y8j 0 + 42960 * Zj 0 + 192000 * Pj 0 * Zj 0
    + 64440 * Pj 0 ^ 2 + 96000 * Pj 0 ^ 3) * nfP1₂ + (410 + 42960 * Pj 0 + 192000 * Zj 0 + 96000 * Pj 0 ^ 2) * nfZ1₂
    + (420 - 10080 * Pj 0) * nfY1₂

/-- `1157625 θ^3` of `B`. -/
theorem nfB3₂ : 1157625 * Bj 3 =
    1157625 * Pj 0 + 5402250 * Y8j 0 + 4630500 * Zj 0 + 1944810000 * Pj 0 * Y8j 0
    + 2454165000 * Pj 0 * Zj 0 + 281302875 * Pj 0 ^ 2 + 3630312000 * Y8j 0 ^ 2 + 8816472000 * Zj 0 * Y8j 0
    + 5352858000 * Zj 0 ^ 2 - 124467840000 * Pj 0 * Zj 0 * Y8j 0 + 26671680000 * Pj 0 * Zj 0 ^ 2
    - 23597028000 * Pj 0 ^ 2 * Y8j 0 - 15317694000 * Pj 0 ^ 2 * Zj 0 - 2514361500 * Pj 0 ^ 3 + 197568000000 * Zj 0 ^ 3
    + 1007596800000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 87127488000 * Pj 0 ^ 3 * Y8j 0 + 369847296000 * Pj 0 ^ 3 * Zj 0
    + 32344042500 * Pj 0 ^ 4 + 859420800000 * Pj 0 ^ 4 * Zj 0 + 178255728000 * Pj 0 ^ 5
    + 202507200000 * Pj 0 ^ 6 := by
  have h := congrArg theta nfB2₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (11025 + 2447550 * Pj 0 + 4939200 * Y8j 0 + 10848600 * Zj 0 + 54331200 * Pj 0 * Y8j 0
    - 219206400 * Pj 0 * Zj 0 - 31090500 * Pj 0 ^ 2 - 282240000 * Zj 0 ^ 2 - 846720000 * Pj 0 ^ 2 * Zj 0
    - 243314400 * Pj 0 ^ 3 - 352800000 * Pj 0 ^ 4) * nfP1₂ + (44100 + 10848600 * Pj 0 + 24696000 * Y8j 0
    + 48216000 * Zj 0 - 564480000 * Pj 0 * Zj 0 - 109603200 * Pj 0 ^ 2 - 282240000 * Pj 0 ^ 3) * nfZ1₂ + (51450
    + 4939200 * Pj 0 + 24696000 * Zj 0 + 27165600 * Pj 0 ^ 2) * nfY1₂

/-- `105 θ^1` of `S7`. -/
theorem nfS71₂ : 105 * S7j 1 =
    105 * Pj 0 + 588 * Y8j 0 + 434 * Zj 0 + 141120 * Pj 0 * Y8j 0
    + 201600 * Pj 0 * Zj 0 + 24577 * Pj 0 ^ 2 + 564480 * Zj 0 * Y8j 0 + 416640 * Zj 0 ^ 2 - 3225600 * Pj 0 * Zj 0 ^ 2
    + 282240 * Pj 0 ^ 2 * Y8j 0 - 1196160 * Pj 0 ^ 2 * Zj 0 - 100800 * Pj 0 ^ 3 - 3225600 * Pj 0 ^ 3 * Zj 0
    - 702240 * Pj 0 ^ 4 - 806400 * Pj 0 ^ 5 := by
  have h := congrArg theta nfS70₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (1 + 244 * Pj 0 + 960 * Zj 0 + 3840 * Pj 0 * Zj 0 + 1440 * Pj 0 ^ 2
    + 1920 * Pj 0 ^ 3) * nfP1₂ + (4 + 960 * Pj 0 + 3840 * Zj 0 + 1920 * Pj 0 ^ 2) * nfZ1₂

/-- `11025 θ^2` of `S7`. -/
theorem nfS72₂ : 11025 * S7j 2 =
    11025 * Pj 0 + 51450 * Y8j 0 + 44100 * Zj 0 + 40748400 * Pj 0 * Y8j 0
    + 45070200 * Pj 0 * Zj 0 + 5457375 * Pj 0 ^ 2 + 82978560 * Y8j 0 ^ 2 + 171884160 * Zj 0 * Y8j 0
    + 93421440 * Zj 0 ^ 2 - 2133734400 * Pj 0 * Zj 0 * Y8j 0 + 2658700800 * Pj 0 * Zj 0 ^ 2
    - 447491520 * Pj 0 ^ 2 * Y8j 0 + 377072640 * Pj 0 ^ 2 * Zj 0 + 15479100 * Pj 0 ^ 3 + 5644800000 * Zj 0 ^ 3
    + 14563584000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 1066867200 * Pj 0 ^ 3 * Y8j 0 + 5706892800 * Pj 0 ^ 3 * Zj 0
    + 546204960 * Pj 0 ^ 4 + 10329984000 * Pj 0 ^ 4 * Zj 0 + 2188771200 * Pj 0 ^ 5 + 2229696000 * Pj 0 ^ 6 := by
  have h := congrArg theta nfS71₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (105 + 49154 * Pj 0 + 141120 * Y8j 0 + 201600 * Zj 0 + 564480 * Pj 0 * Y8j 0
    - 2392320 * Pj 0 * Zj 0 - 302400 * Pj 0 ^ 2 - 3225600 * Zj 0 ^ 2 - 9676800 * Pj 0 ^ 2 * Zj 0 - 2808960 * Pj 0 ^ 3
    - 4032000 * Pj 0 ^ 4) * nfP1₂ + (434 + 201600 * Pj 0 + 564480 * Y8j 0 + 833280 * Zj 0 - 6451200 * Pj 0 * Zj 0
    - 1196160 * Pj 0 ^ 2 - 3225600 * Pj 0 ^ 3) * nfZ1₂ + (588 + 141120 * Pj 0 + 564480 * Zj 0
    + 282240 * Pj 0 ^ 2) * nfY1₂

/-- `1155 θ^1` of `S9`. -/
theorem nfS91₂ : 1155 * Sj 1 =
    1155 * Pj 0 + 2940 * Y8j 0 + 4270 * Zj 0 + 9102240 * Pj 0 * Y8j 0
    + 9423120 * Pj 0 * Zj 0 + 1168475 * Pj 0 ^ 2 + 23708160 * Y8j 0 ^ 2 + 37820160 * Zj 0 * Y8j 0
    + 19031040 * Zj 0 ^ 2 - 338688000 * Pj 0 * Zj 0 * Y8j 0 + 1282176000 * Pj 0 * Zj 0 ^ 2
    - 65761920 * Pj 0 ^ 2 * Y8j 0 + 297239040 * Pj 0 ^ 2 * Zj 0 + 24367560 * Pj 0 ^ 3 + 1935360000 * Zj 0 ^ 3
    + 2903040000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 169344000 * Pj 0 ^ 3 * Y8j 0 + 1282176000 * Pj 0 ^ 3 * Zj 0
    + 143861760 * Pj 0 ^ 4 + 1451520000 * Pj 0 ^ 4 * Zj 0 + 320544000 * Pj 0 ^ 5 + 241920000 * Pj 0 ^ 6 := by
  have h := congrArg theta nfS90₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (11 + 10124 * Pj 0 + 40320 * Y8j 0 + 40320 * Zj 0 + 161280 * Pj 0 * Y8j 0
    + 161280 * Pj 0 * Zj 0 + 60480 * Pj 0 ^ 2 + 80640 * Pj 0 ^ 3) * nfP1₂ + (44 + 40320 * Pj 0 + 161280 * Y8j 0
    + 161280 * Zj 0 + 80640 * Pj 0 ^ 2) * nfZ1₂ + (168 + 40320 * Pj 0 + 161280 * Zj 0 + 80640 * Pj 0 ^ 2) * nfY1₂

/-! ## 4. `G = Δ − F` and `θ⁴G` -/

theorem nfG0₂ : 1825082634375 * G2j 0 =
    3737769235200000 * Pj 0 - 16182280238512500 * Y8j 0
    + 14803964219362500 * Zj 0 + 22333007612074950000 * Pj 0 * Y8j 0 + 24910840703602350000 * Pj 0 * Zj 0
    + 3061335957008175000 * Pj 0 ^ 2 + 75145708526085540000 * Y8j 0 ^ 2 + 92029813885697940000 * Zj 0 * Y8j 0
    + 50783905853898210000 * Zj 0 ^ 2 - 405218528630697600000 * Pj 0 * Zj 0 * Y8j 0
    + 4749262043171083200000 * Pj 0 * Zj 0 ^ 2 - 49233487806204030000 * Pj 0 ^ 2 * Y8j 0
    + 1164201709284867960000 * Pj 0 ^ 2 * Zj 0 + 99586693870983900000 * Pj 0 ^ 3 + 6758368619477580000000 * Zj 0 ^ 3
    + 11540414814677406000000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 251059163584320000000 * Pj 0 ^ 3 * Y8j 0
    + 5425985630425197600000 * Pj 0 ^ 3 * Zj 0 + 651005739025989952500 * Pj 0 ^ 4
    + 6474532785120729000000 * Pj 0 ^ 4 * Zj 0 + 1525481071534980000000 * Pj 0 ^ 5
    + 1200638132916610500000 * Pj 0 ^ 6 := by
  simp only [G2j, Function.iterate_zero, id_eq, fG2]
  linear_combination 608360878125 * nfD0₂ + 224625555000 * nfS110₂ + 420322061250 * nfS91₂ + 32942534625 * nfS72₂
    + 1002701700 * nfB3₂ + 14519505 * nfA4₂ - 75075 * nfP5₂

/-- `191633676609375 θ^1` of `G`. -/
theorem nfG1₂ : 191633676609375 * G2j 1 =
    392465769696000000 * Pj 0 + 2516010625255050000 * Y8j 0
    + 1667649321642150000 * Zj 0 + 5558255895944367000000 * Pj 0 * Y8j 0 + 5103389955721365000000 * Pj 0 * Zj 0
    + 627756263019200700000 * Pj 0 ^ 2 + 10372262883102004500000 * Y8j 0 ^ 2 + 22296146734115793000000 * Zj 0 * Y8j 0
    + 10381441487605303500000 * Zj 0 ^ 2 - 248934309194448108000000 * Pj 0 * Y8j 0 ^ 2
    + 1963985914433842992000000 * Pj 0 * Zj 0 * Y8j 0 + 2194281390242261628000000 * Pj 0 * Zj 0 ^ 2
    + 214322590380981159000000 * Pj 0 ^ 2 * Y8j 0 + 510700132635976206000000 * Pj 0 ^ 2 * Zj 0
    + 40369209265550781000000 * Pj 0 ^ 3 + 4642111080794921580000000 * Zj 0 ^ 2 * Y8j 0
    + 3192376704765341940000000 * Zj 0 ^ 3 - 20911707944829147600000000 * Pj 0 * Zj 0 ^ 3
    + 5939734882024957860000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0 - 9805984433155864800000000 * Pj 0 ^ 2 * Zj 0 ^ 2
    + 1291066275595942692000000 * Pj 0 ^ 3 * Y8j 0 - 1197005034795547824000000 * Pj 0 ^ 3 * Zj 0
    - 9664694193087722250000 * Pj 0 ^ 4 - 34890918458867440200000000 * Pj 0 ^ 3 * Zj 0 ^ 2
    + 1901335462384675779000000 * Pj 0 ^ 4 * Y8j 0 - 13916544007371757983000000 * Pj 0 ^ 4 * Zj 0
    - 1356098380067020590000000 * Pj 0 ^ 5 - 19204273481291222940000000 * Pj 0 ^ 5 * Zj 0
    - 4105660635340500159000000 * Pj 0 ^ 6 - 3498006620936928870000000 * Pj 0 ^ 7 := by
  have h := congrArg theta nfG0₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (3737769235200000 + 6122671914016350000 * Pj 0 + 22333007612074950000 * Y8j 0
    + 24910840703602350000 * Zj 0 - 98466975612408060000 * Pj 0 * Y8j 0 + 2328403418569735920000 * Pj 0 * Zj 0
    + 298760081612951700000 * Pj 0 ^ 2 - 405218528630697600000 * Zj 0 * Y8j 0 + 4749262043171083200000 * Zj 0 ^ 2
    + 23080829629354812000000 * Pj 0 * Zj 0 ^ 2 - 753177490752960000000 * Pj 0 ^ 2 * Y8j 0
    + 16277956891275592800000 * Pj 0 ^ 2 * Zj 0 + 2604022956103959810000 * Pj 0 ^ 3
    + 25898131140482916000000 * Pj 0 ^ 3 * Zj 0 + 7627405357674900000000 * Pj 0 ^ 4
    + 7203828797499663000000 * Pj 0 ^ 5) * nfP1₂ + (14803964219362500 + 24910840703602350000 * Pj 0
    + 92029813885697940000 * Y8j 0 + 101567811707796420000 * Zj 0 - 405218528630697600000 * Pj 0 * Y8j 0
    + 9498524086342166400000 * Pj 0 * Zj 0 + 1164201709284867960000 * Pj 0 ^ 2 + 20275105858432740000000 * Zj 0 ^ 2
    + 23080829629354812000000 * Pj 0 ^ 2 * Zj 0 + 5425985630425197600000 * Pj 0 ^ 3
    + 6474532785120729000000 * Pj 0 ^ 4) * nfZ1₂ + (22333007612074950000 * Pj 0 - 16182280238512500
    + 150291417052171080000 * Y8j 0 + 92029813885697940000 * Zj 0 - 405218528630697600000 * Pj 0 * Zj 0
    - 49233487806204030000 * Pj 0 ^ 2 - 251059163584320000000 * Pj 0 ^ 3) * nfY1₂

/-- `20121536043984375 θ^2` of `G`. -/
theorem nfG2₂ : 20121536043984375 * G2j 2 =
    41208905818080000000 * Pj 0 + 192308227151040000000 * Y8j 0
    + 164835623272320000000 * Zj 0 + 1213921645362546120000000 * Pj 0 * Y8j 0
    + 1078364949673971960000000 * Pj 0 * Zj 0 + 133145974698216480000000 * Pj 0 ^ 2
    + 2841898528824737382000000 * Y8j 0 ^ 2 + 4935299783637875652000000 * Zj 0 * Y8j 0
    + 2185510714282613718000000 * Zj 0 ^ 2 + 246884965477107637680000000 * Pj 0 * Y8j 0 ^ 2
    + 1068341913556369452000000000 * Pj 0 * Zj 0 * Y8j 0 + 845243429068856497680000000 * Pj 0 * Zj 0 ^ 2
    + 117201508650526796496000000 * Pj 0 ^ 2 * Y8j 0 + 195963145283049672528000000 * Pj 0 ^ 2 * Zj 0
    + 15261491620743928560000000 * Pj 0 ^ 3 + 1277653649535650106720000000 * Zj 0 * Y8j 0 ^ 2
    + 2441651838744502303920000000 * Zj 0 ^ 2 * Y8j 0 + 1222745646552012863280000000 * Zj 0 ^ 3
    - 27935956541012452732800000000 * Pj 0 * Zj 0 ^ 2 * Y8j 0 + 28671513257056038969600000000 * Pj 0 * Zj 0 ^ 3
    + 1509168187649483721360000000 * Pj 0 ^ 2 * Y8j 0 ^ 2 - 10133849482112844568080000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0
    + 5983403687612041410720000000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 871404923531917494720000000 * Pj 0 ^ 3 * Y8j 0
    + 562117250161132585920000000 * Pj 0 ^ 3 * Zj 0 + 26308044664599189492000000 * Pj 0 ^ 4
    + 48386235188848857300000000000 * Zj 0 ^ 4 + 165733394313136818168000000000 * Pj 0 ^ 2 * Zj 0 ^ 3
    - 32113041235150219344000000000 * Pj 0 ^ 3 * Zj 0 * Y8j 0 + 91098101299565829268800000000 * Pj 0 ^ 3 * Zj 0 ^ 2
    - 6681448426045186013220000000 * Pj 0 ^ 4 * Y8j 0 + 16220496885778839113460000000 * Pj 0 ^ 4 * Zj 0
    + 930147920011023353640000000 * Pj 0 ^ 5 + 185268653829603982638000000000 * Pj 0 ^ 4 * Zj 0 ^ 2
    - 9265301633834653286880000000 * Pj 0 ^ 5 * Y8j 0 + 74126231652725952860160000000 * Pj 0 ^ 5 * Zj 0
    + 7322501165314114339560000000 * Pj 0 ^ 6 + 85144954488685955463600000000 * Pj 0 ^ 6 * Zj 0
    + 17866065217547841774480000000 * Pj 0 ^ 7 + 13954663299580695742050000000 * Pj 0 ^ 8 := by
  have h := congrArg theta nfG1₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (392465769696000000 + 1255512526038401400000 * Pj 0 + 5558255895944367000000 * Y8j 0
    + 5103389955721365000000 * Zj 0 + 428645180761962318000000 * Pj 0 * Y8j 0
    + 1021400265271952412000000 * Pj 0 * Zj 0 + 121107627796652343000000 * Pj 0 ^ 2
    - 248934309194448108000000 * Y8j 0 ^ 2 + 1963985914433842992000000 * Zj 0 * Y8j 0
    + 2194281390242261628000000 * Zj 0 ^ 2 + 11879469764049915720000000 * Pj 0 * Zj 0 * Y8j 0
    - 19611968866311729600000000 * Pj 0 * Zj 0 ^ 2 + 3873198826787828076000000 * Pj 0 ^ 2 * Y8j 0
    - 3591015104386643472000000 * Pj 0 ^ 2 * Zj 0 - 38658776772350889000000 * Pj 0 ^ 3
    - 20911707944829147600000000 * Zj 0 ^ 3 - 104672755376602320600000000 * Pj 0 ^ 2 * Zj 0 ^ 2
    + 7605341849538703116000000 * Pj 0 ^ 3 * Y8j 0 - 55666176029487031932000000 * Pj 0 ^ 3 * Zj 0
    - 6780491900335102950000000 * Pj 0 ^ 4 - 96021367406456114700000000 * Pj 0 ^ 4 * Zj 0
    - 24633963812043000954000000 * Pj 0 ^ 5 - 24486046346558502090000000 * Pj 0 ^ 6) * nfP1₂ + (1667649321642150000
    + 5103389955721365000000 * Pj 0 + 22296146734115793000000 * Y8j 0 + 20762882975210607000000 * Zj 0
    + 1963985914433842992000000 * Pj 0 * Y8j 0 + 4388562780484523256000000 * Pj 0 * Zj 0
    + 510700132635976206000000 * Pj 0 ^ 2 + 9284222161589843160000000 * Zj 0 * Y8j 0
    + 9577130114296025820000000 * Zj 0 ^ 2 - 62735123834487442800000000 * Pj 0 * Zj 0 ^ 2
    + 5939734882024957860000000 * Pj 0 ^ 2 * Y8j 0 - 19611968866311729600000000 * Pj 0 ^ 2 * Zj 0
    - 1197005034795547824000000 * Pj 0 ^ 3 - 69781836917734880400000000 * Pj 0 ^ 3 * Zj 0
    - 13916544007371757983000000 * Pj 0 ^ 4 - 19204273481291222940000000 * Pj 0 ^ 5) * nfZ1₂ + (2516010625255050000
    + 5558255895944367000000 * Pj 0 + 20744525766204009000000 * Y8j 0 + 22296146734115793000000 * Zj 0
    - 497868618388896216000000 * Pj 0 * Y8j 0 + 1963985914433842992000000 * Pj 0 * Zj 0
    + 214322590380981159000000 * Pj 0 ^ 2 + 4642111080794921580000000 * Zj 0 ^ 2
    + 5939734882024957860000000 * Pj 0 ^ 2 * Zj 0 + 1291066275595942692000000 * Pj 0 ^ 3
    + 1901335462384675779000000 * Pj 0 ^ 4) * nfY1₂

/-- `2112761284618359375 θ^3` of `G`. -/
theorem nfG3₂ : 2112761284618359375 * G2j 3 =
    4326935110898400000000 * Pj 0 + 20192363850859200000000 * Y8j 0
    + 17307740443593600000000 * Zj 0 + 260246757446317441800000000 * Pj 0 * Y8j 0
    + 226351711255094825400000000 * Pj 0 * Zj 0 + 28051520323954327200000000 * Pj 0 ^ 2
    + 606129329984128750800000000 * Y8j 0 ^ 2 + 1050361334703031150800000000 * Zj 0 * Y8j 0
    + 456720981760658815200000000 * Zj 0 ^ 2 + 165438429825205752415200000000 * Pj 0 * Y8j 0 ^ 2
    + 462054915826046378035200000000 * Pj 0 * Zj 0 * Y8j 0 + 296160890022208800388800000000 * Pj 0 * Zj 0 ^ 2
    + 52097866167460658945400000000 * Pj 0 ^ 2 * Y8j 0 + 68983836447651881956200000000 * Pj 0 ^ 2 * Zj 0
    + 5371684410762595926000000000 * Pj 0 ^ 3 + 187815086481740565687840000000 * Y8j 0 ^ 3
    + 777424651867622698299360000000 * Zj 0 * Y8j 0 ^ 2 + 1024964831282381325816480000000 * Zj 0 ^ 2 * Y8j 0
    + 424766817794297585486880000000 * Zj 0 ^ 3 - 11896848531480284394422400000000 * Pj 0 * Zj 0 * Y8j 0 ^ 2
    + 13863367924758576097473600000000 * Pj 0 * Zj 0 ^ 2 * Y8j 0 + 31681069828953296734382400000000 * Pj 0 * Zj 0 ^ 3
    - 2188895424822468727485120000000 * Pj 0 ^ 2 * Y8j 0 ^ 2
    - 472812722764649615668320000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0 + 8513514860866680814269120000000 * Pj 0 ^ 2 * Zj 0 ^ 2
    - 240443606456774515594800000000 * Pj 0 ^ 3 * Y8j 0 + 1004735238337596785619600000000 * Pj 0 ^ 3 * Zj 0
    + 44736169130773224904800000000 * Pj 0 ^ 4 + 49337209090544372197200000000000 * Zj 0 ^ 3 * Y8j 0
    + 43399295460766945299600000000000 * Zj 0 ^ 4 - 449536581971874220824000000000000 * Pj 0 * Zj 0 ^ 4
    + 208918097975849582167848000000000 * Pj 0 ^ 2 * Zj 0 ^ 2 * Y8j 0
    - 265291467442898405044536000000000 * Pj 0 ^ 2 * Zj 0 ^ 3 - 9121259322650470372977600000000 * Pj 0 ^ 3 * Y8j 0 ^ 2
    + 75849178287541170923611200000000 * Pj 0 ^ 3 * Zj 0 * Y8j 0
    - 51106805651529894802536000000000 * Pj 0 ^ 3 * Zj 0 ^ 2 + 6597678732105245089425120000000 * Pj 0 ^ 4 * Y8j 0
    - 3177892309869677962401840000000 * Pj 0 ^ 4 * Zj 0 + 3987479479311976447800000000 * Pj 0 ^ 5
    - 1138996215443151747601920000000000 * Pj 0 ^ 3 * Zj 0 ^ 3
    + 185700171659882836624668000000000 * Pj 0 ^ 4 * Zj 0 * Y8j 0
    - 630741524499918468520884000000000 * Pj 0 ^ 4 * Zj 0 ^ 2 + 37794283867185767238517200000000 * Pj 0 ^ 5 * Y8j 0
    - 113841544596975557809246800000000 * Pj 0 ^ 5 * Zj 0 - 6674981340583110778062840000000 * Pj 0 ^ 6
    - 1059842657706890384527200000000000 * Pj 0 ^ 5 * Zj 0 ^ 2 + 47230546155819299695422000000000 * Pj 0 ^ 6 * Y8j 0
    - 422694300976173545481162000000000 * Pj 0 ^ 6 * Zj 0 - 41736526888475578166607600000000 * Pj 0 ^ 7
    - 430309485805595953677120000000000 * Pj 0 ^ 7 * Zj 0 - 89517790032186668744592000000000 * Pj 0 ^ 8
    - 64484018103530647521900000000000 * Pj 0 ^ 9 := by
  have h := congrArg theta nfG2₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (41208905818080000000 + 266291949396432960000000 * Pj 0
    + 1213921645362546120000000 * Y8j 0 + 1078364949673971960000000 * Zj 0
    + 234403017301053592992000000 * Pj 0 * Y8j 0 + 391926290566099345056000000 * Pj 0 * Zj 0
    + 45784474862231785680000000 * Pj 0 ^ 2 + 246884965477107637680000000 * Y8j 0 ^ 2
    + 1068341913556369452000000000 * Zj 0 * Y8j 0 + 845243429068856497680000000 * Zj 0 ^ 2
    + 3018336375298967442720000000 * Pj 0 * Y8j 0 ^ 2 - 20267698964225689136160000000 * Pj 0 * Zj 0 * Y8j 0
    + 11966807375224082821440000000 * Pj 0 * Zj 0 ^ 2 - 2614214770595752484160000000 * Pj 0 ^ 2 * Y8j 0
    + 1686351750483397757760000000 * Pj 0 ^ 2 * Zj 0 + 105232178658396757968000000 * Pj 0 ^ 3
    - 27935956541012452732800000000 * Zj 0 ^ 2 * Y8j 0 + 28671513257056038969600000000 * Zj 0 ^ 3
    + 331466788626273636336000000000 * Pj 0 * Zj 0 ^ 3 - 96339123705450658032000000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0
    + 273294303898697487806400000000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 26725793704180744052880000000 * Pj 0 ^ 3 * Y8j 0
    + 64881987543115356453840000000 * Pj 0 ^ 3 * Zj 0 + 4650739600055116768200000000 * Pj 0 ^ 4
    + 741074615318415930552000000000 * Pj 0 ^ 3 * Zj 0 ^ 2 - 46326508169173266434400000000 * Pj 0 ^ 4 * Y8j 0
    + 370631158263629764300800000000 * Pj 0 ^ 4 * Zj 0 + 43935006991884686037360000000 * Pj 0 ^ 5
    + 510869726932115732781600000000 * Pj 0 ^ 5 * Zj 0 + 125062456522834892421360000000 * Pj 0 ^ 6
    + 111637306396645565936400000000 * Pj 0 ^ 7) * nfP1₂ + (164835623272320000000 + 1078364949673971960000000 * Pj 0
    + 4935299783637875652000000 * Y8j 0 + 4371021428565227436000000 * Zj 0
    + 1068341913556369452000000000 * Pj 0 * Y8j 0 + 1690486858137712995360000000 * Pj 0 * Zj 0
    + 195963145283049672528000000 * Pj 0 ^ 2 + 1277653649535650106720000000 * Y8j 0 ^ 2
    + 4883303677489004607840000000 * Zj 0 * Y8j 0 + 3668236939656038589840000000 * Zj 0 ^ 2
    - 55871913082024905465600000000 * Pj 0 * Zj 0 * Y8j 0 + 86014539771168116908800000000 * Pj 0 * Zj 0 ^ 2
    - 10133849482112844568080000000 * Pj 0 ^ 2 * Y8j 0 + 11966807375224082821440000000 * Pj 0 ^ 2 * Zj 0
    + 562117250161132585920000000 * Pj 0 ^ 3 + 193544940755395429200000000000 * Zj 0 ^ 3
    + 497200182939410454504000000000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 32113041235150219344000000000 * Pj 0 ^ 3 * Y8j 0
    + 182196202599131658537600000000 * Pj 0 ^ 3 * Zj 0 + 16220496885778839113460000000 * Pj 0 ^ 4
    + 370537307659207965276000000000 * Pj 0 ^ 4 * Zj 0 + 74126231652725952860160000000 * Pj 0 ^ 5
    + 85144954488685955463600000000 * Pj 0 ^ 6) * nfZ1₂ + (192308227151040000000 + 1213921645362546120000000 * Pj 0
    + 5683797057649474764000000 * Y8j 0 + 4935299783637875652000000 * Zj 0
    + 493769930954215275360000000 * Pj 0 * Y8j 0 + 1068341913556369452000000000 * Pj 0 * Zj 0
    + 117201508650526796496000000 * Pj 0 ^ 2 + 2555307299071300213440000000 * Zj 0 * Y8j 0
    + 2441651838744502303920000000 * Zj 0 ^ 2 - 27935956541012452732800000000 * Pj 0 * Zj 0 ^ 2
    + 3018336375298967442720000000 * Pj 0 ^ 2 * Y8j 0 - 10133849482112844568080000000 * Pj 0 ^ 2 * Zj 0
    - 871404923531917494720000000 * Pj 0 ^ 3 - 32113041235150219344000000000 * Pj 0 ^ 3 * Zj 0
    - 6681448426045186013220000000 * Pj 0 ^ 4 - 9265301633834653286880000000 * Pj 0 ^ 5) * nfY1₂

/-- `221839934884927734375 θ^4` of `G`. -/
theorem nfG4₂ : 221839934884927734375 * G2j 4 =
    454328186644332000000000 * Pj 0
    + 2120198204340216000000000 * Y8j 0 + 1817312746577328000000000 * Zj 0
    + 55108986801537521853000000000 * Pj 0 * Y8j 0 + 47471957148139623099000000000 * Pj 0 * Zj 0
    + 5900360159949939684000000000 * Pj 0 ^ 2 + 128945684342012171634000000000 * Y8j 0 ^ 2
    + 221725557763940023794000000000 * Zj 0 * Y8j 0 + 95496604535332076076000000000 * Zj 0 ^ 2
    + 76817247793856775521316000000000 * Pj 0 * Y8j 0 ^ 2 + 175508535937729268370096000000000 * Pj 0 * Zj 0 * Y8j 0
    + 98555728879838863576944000000000 * Pj 0 * Zj 0 ^ 2 + 20229142083554653472223000000000 * Pj 0 ^ 2 * Y8j 0
    + 23149895554044763252749000000000 * Pj 0 ^ 2 * Zj 0 + 1814259888327171411126000000000 * Pj 0 ^ 3
    + 102449073376190881011672000000000 * Y8j 0 ^ 3 + 341226857368286381379888000000000 * Zj 0 * Y8j 0 ^ 2
    + 380448204651744829183584000000000 * Zj 0 ^ 2 * Y8j 0 + 139946062551403057853904000000000 * Zj 0 ^ 3
    - 2458777761028581144280128000000000 * Pj 0 * Y8j 0 ^ 3
    + 1922370689617902789593328000000000 * Pj 0 * Zj 0 * Y8j 0 ^ 2
    + 24700776136905752301842424000000000 * Pj 0 * Zj 0 ^ 2 * Y8j 0
    + 21203077853608456725783864000000000 * Pj 0 * Zj 0 ^ 3 - 663686201516745555956808000000000 * Pj 0 ^ 2 * Y8j 0 ^ 2
    + 3512060778984736372486092000000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0
    + 6191896134936361124122848000000000 * Pj 0 ^ 2 * Zj 0 ^ 2 + 124673052969882502074990000000000 * Pj 0 ^ 3 * Y8j 0
    + 793807233710541623322750000000000 * Pj 0 ^ 3 * Zj 0 + 37767681770604456324654000000000 * Pj 0 ^ 4
    + 24355155336254628965679600000000000 * Zj 0 ^ 2 * Y8j 0 ^ 2
    + 51101318931222273861747600000000000 * Zj 0 ^ 3 * Y8j 0 + 26885481606955020055406400000000000 * Zj 0 ^ 4
    - 641907926279223477505632000000000000 * Pj 0 * Zj 0 ^ 3 * Y8j 0
    - 25224231864608942701536000000000000 * Pj 0 * Zj 0 ^ 4
    + 103159639379853108687594960000000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0 ^ 2
    - 248979431049376024201244040000000000 * Pj 0 ^ 2 * Zj 0 ^ 2 * Y8j 0
    - 163436794284191099280368760000000000 * Pj 0 ^ 2 * Zj 0 ^ 3
    + 18658835928533081459682504000000000 * Pj 0 ^ 3 * Y8j 0 ^ 2
    - 21862315338036183486291816000000000 * Pj 0 ^ 3 * Zj 0 * Y8j 0
    - 55683404950822415165382984000000000 * Pj 0 ^ 3 * Zj 0 ^ 2 + 349369684231280801928840000000000 * Pj 0 ^ 4 * Y8j 0
    - 6989524641700022814562170000000000 * Pj 0 ^ 4 * Zj 0 - 299666381311867331262501000000000 * Pj 0 ^ 5
    + 434708705396376489078000000000000000 * Zj 0 ^ 5 + 4058645569136555006249640000000000000 * Pj 0 ^ 2 * Zj 0 ^ 4
    - 1578822299175712763565993600000000000 * Pj 0 ^ 3 * Zj 0 ^ 2 * Y8j 0
    + 2467397759517713099184307200000000000 * Pj 0 ^ 3 * Zj 0 ^ 3
    + 57511853418915836295935580000000000 * Pj 0 ^ 4 * Y8j 0 ^ 2
    - 573443982782906937245483940000000000 * Pj 0 ^ 4 * Zj 0 * Y8j 0
    + 501068213123957774238303360000000000 * Pj 0 ^ 4 * Zj 0 ^ 2
    - 50232965149737422582491962000000000 * Pj 0 ^ 5 * Y8j 0 + 35264329945466858284202154000000000 * Pj 0 ^ 5 * Zj 0
    + 260263497206215034432901000000000 * Pj 0 ^ 6 + 7906803639903632941685208000000000000 * Pj 0 ^ 4 * Zj 0 ^ 3
    - 1144531289411598964135740480000000000 * Pj 0 ^ 5 * Zj 0 * Y8j 0
    + 4353706143723398776819464960000000000 * Pj 0 ^ 5 * Zj 0 ^ 2
    - 229551297910089995117948670000000000 * Pj 0 ^ 6 * Y8j 0 + 780482805449471689678323210000000000 * Pj 0 ^ 6 * Zj 0
    + 45320727277866224879500806000000000 * Pj 0 ^ 7 + 6391103286770209496782893600000000000 * Pj 0 ^ 6 * Zj 0 ^ 2
    - 258906519287434690081169760000000000 * Pj 0 ^ 7 * Y8j 0
    + 2527785711823107001669603200000000000 * Pj 0 ^ 7 * Zj 0 + 247458412092739802134970790000000000 * Pj 0 ^ 8
    + 2354315370388694356137694200000000000 * Pj 0 ^ 8 * Zj 0 + 485418163122666975010970160000000000 * Pj 0 ^ 9
    + 327673256205224495221355700000000000 * Pj 0 ^ 10 := by
  have h := congrArg theta nfG3₂
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_pow_four, theta_pow_five, theta_pow_six, theta_pow_seven, theta_pow_eight,
    theta_pow_nine, theta_pow_ten, theta_Pj, theta_Zj, theta_Y8j, theta_Aj, theta_Bj,
    theta_S7j, theta_Sj, theta_G2j, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at h
  linear_combination 105 * h + (4326935110898400000000 + 56103040647908654400000000 * Pj 0
    + 260246757446317441800000000 * Y8j 0 + 226351711255094825400000000 * Zj 0
    + 104195732334921317890800000000 * Pj 0 * Y8j 0 + 137967672895303763912400000000 * Pj 0 * Zj 0
    + 16115053232287787778000000000 * Pj 0 ^ 2 + 165438429825205752415200000000 * Y8j 0 ^ 2
    + 462054915826046378035200000000 * Zj 0 * Y8j 0 + 296160890022208800388800000000 * Zj 0 ^ 2
    - 4377790849644937454970240000000 * Pj 0 * Y8j 0 ^ 2 - 945625445529299231336640000000 * Pj 0 * Zj 0 * Y8j 0
    + 17027029721733361628538240000000 * Pj 0 * Zj 0 ^ 2 - 721330819370323546784400000000 * Pj 0 ^ 2 * Y8j 0
    + 3014205715012790356858800000000 * Pj 0 ^ 2 * Zj 0 + 178944676523092899619200000000 * Pj 0 ^ 3
    - 11896848531480284394422400000000 * Zj 0 * Y8j 0 ^ 2 + 13863367924758576097473600000000 * Zj 0 ^ 2 * Y8j 0
    + 31681069828953296734382400000000 * Zj 0 ^ 3 + 417836195951699164335696000000000 * Pj 0 * Zj 0 ^ 2 * Y8j 0
    - 530582934885796810089072000000000 * Pj 0 * Zj 0 ^ 3 - 27363777967951411118932800000000 * Pj 0 ^ 2 * Y8j 0 ^ 2
    + 227547534862623512770833600000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0
    - 153320416954589684407608000000000 * Pj 0 ^ 2 * Zj 0 ^ 2 + 26390714928420980357700480000000 * Pj 0 ^ 3 * Y8j 0
    - 12711569239478711849607360000000 * Pj 0 ^ 3 * Zj 0 + 19937397396559882239000000000 * Pj 0 ^ 4
    - 449536581971874220824000000000000 * Zj 0 ^ 4 - 3416988646329455242805760000000000 * Pj 0 ^ 2 * Zj 0 ^ 3
    + 742800686639531346498672000000000 * Pj 0 ^ 3 * Zj 0 * Y8j 0
    - 2522966097999673874083536000000000 * Pj 0 ^ 3 * Zj 0 ^ 2 + 188971419335928836192586000000000 * Pj 0 ^ 4 * Y8j 0
    - 569207722984877789046234000000000 * Pj 0 ^ 4 * Zj 0 - 40049888043498664668377040000000 * Pj 0 ^ 5
    - 5299213288534451922636000000000000 * Pj 0 ^ 4 * Zj 0 ^ 2 + 283383276934915798172532000000000 * Pj 0 ^ 5 * Y8j 0
    - 2536165805857041272886972000000000 * Pj 0 ^ 5 * Zj 0 - 292155688219329047166253200000000 * Pj 0 ^ 6
    - 3012166400639171675739840000000000 * Pj 0 ^ 6 * Zj 0 - 716142320257493349956736000000000 * Pj 0 ^ 7
    - 580356162931775827697100000000000 * Pj 0 ^ 8) * nfP1₂ + (17307740443593600000000
    + 226351711255094825400000000 * Pj 0 + 1050361334703031150800000000 * Y8j 0 + 913441963521317630400000000 * Zj 0
    + 462054915826046378035200000000 * Pj 0 * Y8j 0 + 592321780044417600777600000000 * Pj 0 * Zj 0
    + 68983836447651881956200000000 * Pj 0 ^ 2 + 777424651867622698299360000000 * Y8j 0 ^ 2
    + 2049929662564762651632960000000 * Zj 0 * Y8j 0 + 1274300453382892756460640000000 * Zj 0 ^ 2
    - 11896848531480284394422400000000 * Pj 0 * Y8j 0 ^ 2 + 27726735849517152194947200000000 * Pj 0 * Zj 0 * Y8j 0
    + 95043209486859890203147200000000 * Pj 0 * Zj 0 ^ 2 - 472812722764649615668320000000 * Pj 0 ^ 2 * Y8j 0
    + 17027029721733361628538240000000 * Pj 0 ^ 2 * Zj 0 + 1004735238337596785619600000000 * Pj 0 ^ 3
    + 148011627271633116591600000000000 * Zj 0 ^ 2 * Y8j 0 + 173597181843067781198400000000000 * Zj 0 ^ 3
    - 1798146327887496883296000000000000 * Pj 0 * Zj 0 ^ 3
    + 417836195951699164335696000000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0
    - 795874402328695215133608000000000 * Pj 0 ^ 2 * Zj 0 ^ 2 + 75849178287541170923611200000000 * Pj 0 ^ 3 * Y8j 0
    - 102213611303059789605072000000000 * Pj 0 ^ 3 * Zj 0 - 3177892309869677962401840000000 * Pj 0 ^ 4
    - 3416988646329455242805760000000000 * Pj 0 ^ 3 * Zj 0 ^ 2 + 185700171659882836624668000000000 * Pj 0 ^ 4 * Y8j 0
    - 1261483048999836937041768000000000 * Pj 0 ^ 4 * Zj 0 - 113841544596975557809246800000000 * Pj 0 ^ 5
    - 2119685315413780769054400000000000 * Pj 0 ^ 5 * Zj 0 - 422694300976173545481162000000000 * Pj 0 ^ 6
    - 430309485805595953677120000000000 * Pj 0 ^ 7) * nfZ1₂ + (20192363850859200000000
    + 260246757446317441800000000 * Pj 0 + 1212258659968257501600000000 * Y8j 0 + 1050361334703031150800000000 * Zj 0
    + 330876859650411504830400000000 * Pj 0 * Y8j 0 + 462054915826046378035200000000 * Pj 0 * Zj 0
    + 52097866167460658945400000000 * Pj 0 ^ 2 + 563445259445221697063520000000 * Y8j 0 ^ 2
    + 1554849303735245396598720000000 * Zj 0 * Y8j 0 + 1024964831282381325816480000000 * Zj 0 ^ 2
    - 23793697062960568788844800000000 * Pj 0 * Zj 0 * Y8j 0 + 13863367924758576097473600000000 * Pj 0 * Zj 0 ^ 2
    - 4377790849644937454970240000000 * Pj 0 ^ 2 * Y8j 0 - 472812722764649615668320000000 * Pj 0 ^ 2 * Zj 0
    - 240443606456774515594800000000 * Pj 0 ^ 3 + 49337209090544372197200000000000 * Zj 0 ^ 3
    + 208918097975849582167848000000000 * Pj 0 ^ 2 * Zj 0 ^ 2 - 18242518645300940745955200000000 * Pj 0 ^ 3 * Y8j 0
    + 75849178287541170923611200000000 * Pj 0 ^ 3 * Zj 0 + 6597678732105245089425120000000 * Pj 0 ^ 4
    + 185700171659882836624668000000000 * Pj 0 ^ 4 * Zj 0 + 37794283867185767238517200000000 * Pj 0 ^ 5
    + 47230546155819299695422000000000 * Pj 0 ^ 6) * nfY1₂

/-! ## 5. The congruence -/

/-- **`L θ⁴(Δ − F) ∈ 2¹¹ ℤ[[q]]`**, `L = 221839934884927734375` odd. -/
theorem series_mod2048 : ∃ Q : PowerSeries ℤ, 221839934884927734375 * G2j 4 = 2048 * Q := by
  obtain ⟨QZ, hQZ⟩ := theta_two_ff fZ
  obtain ⟨QY, hQY⟩ := theta_two_ff fY8
  obtain ⟨QP, hQP⟩ := theta_two_ff (sZ 1)
  obtain ⟨Q4, hQ4⟩ := theta_four_ff fZ
  change Zj 2 - Zj 1 = 2 * QZ at hQZ
  change Y8j 2 - Y8j 1 = 2 * QY at hQY
  change Pj 2 - Pj 1 = 2 * QP at hQP
  change Zj 4 - 6 * Zj 3 + 11 * Zj 2 - 6 * Zj 1 = 8 * Q4 at hQ4
  refine ⟨221839934884927734375 * Pj 0 + 1168356990393952734375 * Y8j 0 + 906374591101276171875 * Zj 0
    + 26903578945853641672265625 * Pj 0 * Y8j 0 + 23168457849434828790234375 * Pj 0 * Zj 0
    + 2879729547876662340234375 * Pj 0 ^ 2 + 62962358900447319985546875 * Y8j 0 ^ 2
    + 108233904157741746759375000 * Zj 0 * Y8j 0 + 46605461038966120306640625 * Zj 0 ^ 2
    + 37508431976023267580727656250 * Pj 0 * Y8j 0 ^ 2 + 85697508531459952073352656250 * Pj 0 * Zj 0 * Y8j 0
    + 48123214669851720627040312500 * Pj 0 * Zj 0 ^ 2 + 9877480774908954885021093750 * Pj 0 ^ 2 * Y8j 0
    + 11303774400686219123937890625 * Pj 0 ^ 2 * Zj 0 + 885878943185025052544531250 * Pj 0 ^ 3
    + 50023943004492331269707812500 * Y8j 0 ^ 3 + 166614666682767419629012500000 * Zj 0 * Y8j 0 ^ 2
    + 185765683519601362639571484375 * Zj 0 ^ 2 * Y8j 0 + 68333001019164106328619140625 * Zj 0 ^ 3
    - 1200575130034944464189451562500 * Pj 0 * Y8j 0 ^ 3 + 938658335785801778354942109375 * Pj 0 * Zj 0 * Y8j 0 ^ 2
    + 12060925850121692072284537031250 * Pj 0 * Zj 0 ^ 2 * Y8j 0 + 10353064081062917664913822734375 * Pj 0 * Zj 0 ^ 3
    - 324065179955657101279755937500 * Pj 0 ^ 2 * Y8j 0 ^ 2
    + 1714873812400516172144896406250 * Pj 0 ^ 2 * Zj 0 * Y8j 0
    + 3023386095178237413858123515625 * Pj 0 ^ 2 * Zj 0 ^ 2 + 60875626063979291416961484375 * Pj 0 ^ 3 * Y8j 0
    + 387601353386038441555452421875 * Pj 0 ^ 3 * Zj 0 + 18441304067755499568528515625 * Pj 0 ^ 4
    + 18116928015602431640625 * Y8j 0 ^ 4 - 70742290346638066406250 * Zj 0 * Y8j 0 ^ 3
    + 11892165672286846515582685546875 * Zj 0 ^ 2 * Y8j 0 ^ 2 + 24951815390257961687591484375000 * Zj 0 ^ 3 * Y8j 0
    + 13127675910810894465121933593750 * Zj 0 ^ 4 - 815261760702109423828125 * Pj 0 * Zj 0 * Y8j 0 ^ 3
    + 1611279787370153291015625 * Pj 0 * Zj 0 ^ 2 * Y8j 0 ^ 2
    - 313431603637518801731516923828125 * Pj 0 * Zj 0 ^ 3 * Y8j 0 - 12316525115335757706888544921875 * Pj 0 * Zj 0 ^ 4
    - 394899732976825248046875 * Pj 0 ^ 2 * Y8j 0 ^ 3 + 50370919082658797142251763281250 * Pj 0 ^ 2 * Zj 0 * Y8j 0 ^ 2
    - 121571994542349197886767462109375 * Pj 0 ^ 2 * Zj 0 ^ 2 * Y8j 0
    - 79803136599965721882908718750000 * Pj 0 ^ 2 * Zj 0 ^ 3 + 9110761114985588481780779296875 * Pj 0 ^ 3 * Y8j 0 ^ 2
    - 10674961436186086456380088125000 * Pj 0 ^ 3 * Zj 0 * Y8j 0
    - 27189174295480557134516460468750 * Pj 0 ^ 3 * Zj 0 ^ 2 + 170590694411667843995869687500 * Pj 0 ^ 4 * Y8j 0
    - 3412857292335153293535513984375 * Pj 0 ^ 4 * Zj 0 - 146321736528045538792050468750 * Pj 0 ^ 5
    + 591573159693140625000000 * Zj 0 ^ 3 * Y8j 0 ^ 2 + 212260108873678138171335937500000 * Zj 0 ^ 5
    - 591573159693140625000000 * Pj 0 * Zj 0 ^ 4 * Y8j 0 - 2248525759759576171875000 * Pj 0 * Zj 0 ^ 5
    + 9905892559061639765625000 * Pj 0 ^ 2 * Zj 0 ^ 2 * Y8j 0 ^ 2
    + 984804985011386601562500 * Pj 0 ^ 2 * Zj 0 ^ 3 * Y8j 0
    + 1981760510374837362213363632812500 * Pj 0 ^ 2 * Zj 0 ^ 4 - 1125320043026276753906250 * Pj 0 ^ 3 * Y8j 0 ^ 3
    + 5277776284503277242187500 * Pj 0 ^ 3 * Zj 0 * Y8j 0 ^ 2
    - 770909330313379465552355730468750 * Pj 0 ^ 3 * Zj 0 ^ 2 * Y8j 0
    + 1204784025183410002740518484375000 * Pj 0 ^ 3 * Zj 0 ^ 3
    + 28081961113104471325358074218750 * Pj 0 ^ 4 * Y8j 0 ^ 2
    - 280001954928666662708826575390625 * Pj 0 ^ 4 * Zj 0 * Y8j 0
    + 244662181844663615403057405468750 * Pj 0 ^ 4 * Zj 0 ^ 2 - 24527817230975482210905086718750 * Pj 0 ^ 5 * Y8j 0
    + 17218898260567715788863427265625 * Pj 0 ^ 5 * Zj 0 + 127080060336570320398090546875 * Pj 0 ^ 6
    - 8784861421443138281250000 * Pj 0 ^ 3 * Zj 0 ^ 3 * Y8j 0 - 15713935930811868750000000 * Pj 0 ^ 3 * Zj 0 ^ 4
    + 11242552113388291007812500 * Pj 0 ^ 4 * Zj 0 * Y8j 0 ^ 2
    + 6428066818401204539062500 * Pj 0 ^ 4 * Zj 0 ^ 2 * Y8j 0
    + 3860743936938354446154877828125000 * Pj 0 ^ 4 * Zj 0 ^ 3 + 1746140861436150867187500 * Pj 0 ^ 5 * Y8j 0 ^ 2
    - 558853172357239161935159189062500 * Pj 0 ^ 5 * Zj 0 * Y8j 0
    + 2125833041719714531279326423046875 * Pj 0 ^ 5 * Zj 0 ^ 2 - 112085598143092859559738917578125 * Pj 0 ^ 6 * Y8j 0
    + 381095101914597061484919989062500 * Pj 0 ^ 6 * Zj 0 + 22129258064632505797329850781250 * Pj 0 ^ 7
    - 9796451524518408750000000 * Pj 0 ^ 5 * Zj 0 ^ 2 * Y8j 0 - 19364736567860727011718750 * Pj 0 ^ 5 * Zj 0 ^ 3
    + 2811451441441650820312500 * Pj 0 ^ 6 * Y8j 0 ^ 2 + 7743380441215594957031250 * Pj 0 ^ 6 * Zj 0 * Y8j 0
    + 3120655889410362746209426816406250 * Pj 0 ^ 6 * Zj 0 ^ 2 - 126419198209307466527110921875000 * Pj 0 ^ 7 * Y8j 0
    + 1234270354459905332490912788671875 * Pj 0 ^ 7 * Zj 0 + 120829299768334635143964735937500 * Pj 0 ^ 8
    - 2722715467487679726562500 * Pj 0 ^ 7 * Zj 0 * Y8j 0 - 7582516362013112050781250 * Pj 0 ^ 7 * Zj 0 ^ 2
    + 2722715467487679726562500 * Pj 0 ^ 8 * Y8j 0 + 1149568048682200248750940306640625 * Pj 0 ^ 8 * Zj 0
    + 237020585518875345301428767578125 * Pj 0 ^ 9 + 159996706316411874760821673828125 * Pj 0 ^ 10
    - 815045398296480914062500 * Pj 0 ^ 9 * Zj 0 + 221839934884927734375 * ((1 + Pj 0 + Y8j 0 + Pj 0 * Y8j 0
    + Zj 0 * Y8j 0 + Zj 0 ^ 2 + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 4 + Pj 0 ^ 5 + Pj 0 ^ 5 * Zj 0 + Pj 0 ^ 6) * QZ + (1 + Pj 0
    + Y8j 0 + Zj 0 + Y8j 0 ^ 2 + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 2 * Y8j 0) * QY + (-(Zj 0)) * (QP * QZ) + (2 * Pj 0
    + 2 * Pj 0 * Zj 0 + 2 * Pj 0 ^ 2) * QZ ^ 2 + (Pj 0 + 2 * Y8j 0 + 2 * Zj 0 + 2 * Pj 0 * Y8j 0 + 4 * Pj 0 * Zj 0
    + Pj 0 ^ 2 - 2 * Y8j 0 ^ 2 + 4 * Zj 0 ^ 2 + 2 * Pj 0 * Zj 0 * Y8j 0 + 2 * Pj 0 * Zj 0 ^ 2 - 2 * Pj 0 ^ 2 * Y8j 0
    - 2 * Pj 0 ^ 2 * Zj 0) * Q4), ?_⟩
  linear_combination 1 * nfG4₂ + 227164093322166000000000 * (1 + Pj 0 + Y8j 0 + Pj 0 * Y8j 0 + Zj 0 * Y8j 0 + Zj 0 ^ 2
    + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 4 + Pj 0 ^ 5 + Pj 0 ^ 5 * Zj 0 + Pj 0 ^ 6) * hQZ - 20604452909040000000 * (1 + Pj 0
    + Y8j 0 + Pj 0 * Y8j 0 + Zj 0 * Y8j 0 + Zj 0 ^ 2 + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 4 + Pj 0 ^ 5 + Pj 0 ^ 5 * Zj 0
    + Pj 0 ^ 6) * nfZ2₂ + 2163467555449200000000 * (1 + Pj 0 + Y8j 0 + Pj 0 * Y8j 0 + Zj 0 * Y8j 0 + Zj 0 ^ 2
    + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 4 + Pj 0 ^ 5 + Pj 0 ^ 5 * Zj 0 + Pj 0 ^ 6) * nfZ1₂ + 227164093322166000000000 * (1
    + Pj 0 + Y8j 0 + Zj 0 + Y8j 0 ^ 2 + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 2 * Y8j 0) * hQY - 20604452909040000000 * (1 + Pj 0
    + Y8j 0 + Zj 0 + Y8j 0 ^ 2 + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 2 * Y8j 0) * nfY2₂ + 2163467555449200000000 * (1 + Pj 0
    + Y8j 0 + Zj 0 + Y8j 0 ^ 2 + Pj 0 * Y8j 0 ^ 2 + Pj 0 ^ 2 * Y8j 0) * nfY1₂
    + 113582046661083000000000 * (-(Zj 0)) * ((Zj 2 - Zj 1) * hQP + 2 * QP * hQZ)
    - 10302226454520000000 * (-(Zj 0)) * (Zj 2 - Zj 1) * nfP2₂ + 1081733777724600000000 * (-(Zj 0)) * (Zj 2
    - Zj 1) * nfP1₂ - (412089058180800000000 * Pj 0 * Zj 0 ^ 2 - 48077056787760000000 * Zj 0 * Y8j 0
    - 6868150969680000000 * Zj 0 ^ 2 + 89285962605840000000 * Pj 0 ^ 2 * Zj 0
    + 123626717454240000000 * Pj 0 ^ 3 * Zj 0) * nfZ2₂ + (43269351108984000000000 * Pj 0 * Zj 0 ^ 2
    - 5048090962714800000000 * Zj 0 * Y8j 0 - 721155851816400000000 * Zj 0 ^ 2
    + 9375026073613200000000 * Pj 0 ^ 2 * Zj 0 + 12980805332695200000000 * Pj 0 ^ 3 * Zj 0) * nfZ1₂
    + 113582046661083000000000 * (2 * Pj 0 + 2 * Pj 0 * Zj 0 + 2 * Pj 0 ^ 2) * ((Zj 2 - Zj 1) * hQZ + 2 * QZ * hQZ)
    - 10302226454520000000 * (2 * Pj 0 + 2 * Pj 0 * Zj 0 + 2 * Pj 0 ^ 2) * (Zj 2 - Zj 1) * nfZ2₂
    + 1081733777724600000000 * (2 * Pj 0 + 2 * Pj 0 * Zj 0 + 2 * Pj 0 ^ 2) * (Zj 2 - Zj 1) * nfZ1₂
    - (2514201131634192000000 * Pj 0 * Zj 0 ^ 2 - 28846234072656000000 * Pj 0 * Y8j 0
    - 4120890581808000000 * Pj 0 * Zj 0 - 28846234072656000000 * Pj 0 * Zj 0 * Y8j 0
    - 701925029101296000000 * Pj 0 ^ 2 * Y8j 0 + 1163464774263792000000 * Pj 0 ^ 2 * Zj 0
    + 131868498617856000000 * Pj 0 ^ 3 + 2518322022216000000000 * Pj 0 * Zj 0 ^ 3
    - 673078795028640000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0 + 3685907687061600000000 * Pj 0 ^ 2 * Zj 0 ^ 2
    - 673078795028640000000 * Pj 0 ^ 3 * Y8j 0 + 6565036573551456000000 * Pj 0 ^ 3 * Zj 0
    + 1354399371220896000000 * Pj 0 ^ 4 + 5265582410088000000000 * Pj 0 ^ 3 * Zj 0 ^ 2
    + 6488113282691040000000 * Pj 0 ^ 4 * Zj 0 + 2978488137184560000000 * Pj 0 ^ 5
    + 1755957264581520000000 * Pj 0 ^ 5 * Zj 0 + 1755957264581520000000 * Pj 0 ^ 6) * nfZ2₂
    + (263991118821590160000000 * Pj 0 * Zj 0 ^ 2 - 3028854577628880000000 * Pj 0 * Y8j 0
    - 432693511089840000000 * Pj 0 * Zj 0 - 3028854577628880000000 * Pj 0 * Zj 0 * Y8j 0
    - 73702128055636080000000 * Pj 0 ^ 2 * Y8j 0 + 122163801297698160000000 * Pj 0 ^ 2 * Zj 0
    + 13846192354874880000000 * Pj 0 ^ 3 + 264423812332680000000000 * Pj 0 * Zj 0 ^ 3
    - 70673273478007200000000 * Pj 0 ^ 2 * Zj 0 * Y8j 0 + 387020307141468000000000 * Pj 0 ^ 2 * Zj 0 ^ 2
    - 70673273478007200000000 * Pj 0 ^ 3 * Y8j 0 + 689328840222902880000000 * Pj 0 ^ 3 * Zj 0
    + 142211933978194080000000 * Pj 0 ^ 4 + 552886153059240000000000 * Pj 0 ^ 3 * Zj 0 ^ 2
    + 681251894682559200000000 * Pj 0 ^ 4 * Zj 0 + 312741254404378800000000 * Pj 0 ^ 5
    + 184375512781059600000000 * Pj 0 ^ 5 * Zj 0 + 184375512781059600000000 * Pj 0 ^ 6) * nfZ1₂
    + 56791023330541500000000 * (Pj 0 + 2 * Y8j 0 + 2 * Zj 0 + 2 * Pj 0 * Y8j 0 + 4 * Pj 0 * Zj 0 + Pj 0 ^ 2
    - 2 * Y8j 0 ^ 2 + 4 * Zj 0 ^ 2 + 2 * Pj 0 * Zj 0 * Y8j 0 + 2 * Pj 0 * Zj 0 ^ 2 - 2 * Pj 0 ^ 2 * Y8j 0
    - 2 * Pj 0 ^ 2 * Zj 0) * hQ4 - 467221154400000 * (Pj 0 + 2 * Y8j 0 + 2 * Zj 0 + 2 * Pj 0 * Y8j 0 + 4 * Pj 0 * Zj 0
    + Pj 0 ^ 2 - 2 * Y8j 0 ^ 2 + 4 * Zj 0 ^ 2 + 2 * Pj 0 * Zj 0 * Y8j 0 + 2 * Pj 0 * Zj 0 ^ 2 - 2 * Pj 0 ^ 2 * Y8j 0
    - 2 * Pj 0 ^ 2 * Zj 0) * nfZ4₂ + 294349327272000000 * (Pj 0 + 2 * Y8j 0 + 2 * Zj 0 + 2 * Pj 0 * Y8j 0
    + 4 * Pj 0 * Zj 0 + Pj 0 ^ 2 - 2 * Y8j 0 ^ 2 + 4 * Zj 0 ^ 2 + 2 * Pj 0 * Zj 0 * Y8j 0 + 2 * Pj 0 * Zj 0 ^ 2
    - 2 * Pj 0 ^ 2 * Y8j 0 - 2 * Pj 0 ^ 2 * Zj 0) * nfZ3₂ - 56662245499860000000 * (Pj 0 + 2 * Y8j 0 + 2 * Zj 0
    + 2 * Pj 0 * Y8j 0 + 4 * Pj 0 * Zj 0 + Pj 0 ^ 2 - 2 * Y8j 0 ^ 2 + 4 * Zj 0 ^ 2 + 2 * Pj 0 * Zj 0 * Y8j 0
    + 2 * Pj 0 * Zj 0 ^ 2 - 2 * Pj 0 ^ 2 * Y8j 0 - 2 * Pj 0 ^ 2 * Zj 0) * nfZ2₂ + 3245201333173800000000 * (Pj 0
    + 2 * Y8j 0 + 2 * Zj 0 + 2 * Pj 0 * Y8j 0 + 4 * Pj 0 * Zj 0 + Pj 0 ^ 2 - 2 * Y8j 0 ^ 2 + 4 * Zj 0 ^ 2
    + 2 * Pj 0 * Zj 0 * Y8j 0 + 2 * Pj 0 * Zj 0 ^ 2 - 2 * Pj 0 ^ 2 * Y8j 0 - 2 * Pj 0 ^ 2 * Zj 0) * nfZ1₂

/-- **`n⁴ (τ(n) − F(n)) ≡ 0 (mod 2048)`** for every `n`: `τ(n) ≡ F(n) (mod 2¹¹)` at every odd `n`. -/
theorem tauZ_mod2048 (n : ℕ) : (2048 : ℤ) ∣ (n : ℤ) ^ 4 * (tauZ n + 504 * σ 11 n + 266 * n * σ 9 n +
    199 * (n : ℤ) ^ 2 * σ 7 n + 636 * (n : ℤ) ^ 3 * σ 5 n + 967 * (n : ℤ) ^ 4 * σ 3 n - 525 * (n : ℤ) ^ 5 * σ 1 n) := by
  have h := dvd_of_series (m := 2048) (c := 221839934884927734375) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    series_mod2048 n
  have e : PowerSeries.coeff n (G2j 4) = (n : ℤ) ^ 4 * (tauZ n + 504 * σ 11 n + 266 * n * σ 9 n +
      199 * (n : ℤ) ^ 2 * σ 7 n + 636 * (n : ℤ) ^ 3 * σ 5 n + 967 * (n : ℤ) ^ 4 * σ 3 n -
      525 * (n : ℤ) ^ 5 * σ 1 n) := by
    rw [G2j, coeff_iterate_theta, fG2, map_sub, map_add, map_add, map_add, map_add, map_add, coeff_deltaZ,
      RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul,
      RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul]
    simp only [Sj, S7j, Bj, Aj, Pj, coeff_iterate_theta, coeff_sZ]
    ring
  rwa [e] at h

/-- **`τ(p) ≡ −504(1 + p¹¹) − 266p(1 + p⁹) − 199p²(1 + p⁷) − 636p³(1 + p⁵) − 967p⁴(1 + p³) + 525p⁵(1 + p)
(mod 2048)`** at every odd prime. -/
theorem tau_mod2048_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2048 : ℤ) ∣ RH.Rank16Holonomy.tau p + (504 * (1 + (p : ℤ) ^ 11) + 266 * p * (1 + (p : ℤ) ^ 9) +
      199 * (p : ℤ) ^ 2 * (1 + (p : ℤ) ^ 7) + 636 * (p : ℤ) ^ 3 * (1 + (p : ℤ) ^ 5) +
      967 * (p : ℤ) ^ 4 * (1 + (p : ℤ) ^ 3) - 525 * (p : ℤ) ^ 5 * (1 + p)) := by
  rw [tau_eq_tauZ hp.pos]
  have h := tauZ_mod2048 p
  rw [RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp,
    RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp] at h
  push_cast at h
  have h2 : IsCoprime (2 : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    exact_mod_cast this
  have hc : IsCoprime (2048 : ℤ) ((p : ℤ) ^ 4) := by
    have := (h2.pow_left (m := 11)).pow_right (n := 4)
    norm_num at this
    exact this
  have h' := hc.dvd_of_dvd_mul_left h
  have key : ∀ a b : ℤ, a = b → (2048 : ℤ) ∣ b → (2048 : ℤ) ∣ a := fun a b hab hb => hab ▸ hb
  exact key _ _ (by ring) h'

set_option maxRecDepth 100000 in
attribute [local instance 2000] ZMod.decidableEq in
/-- The odd roots of `F(x)` in `ℤ/2048`: only `−1`. -/
theorem zmod2048_root : ∀ x : ZMod 2048, x.val % 2 = 1 →
    504 * (1 + x ^ 11) + 266 * x * (1 + x ^ 9) + 199 * x ^ 2 * (1 + x ^ 7) + 636 * x ^ 3 * (1 + x ^ 5) +
      967 * x ^ 4 * (1 + x ^ 3) - 525 * x ^ 5 * (1 + x) = 0 → x.val = 2047 := by
  decide

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 2048)`.** -/
theorem tau_zero_mod2048 {p : ℕ} (hp : p.Prime) (h0 : RH.Rank16Holonomy.tau p = 0) : p % 2048 = 2047 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [RH.Rank16Holonomy.tau_two_vendored] at h0
    norm_num at h0
  have h := tau_mod2048_prime hp hp2
  rw [h0, zero_add] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2048).2 (by exact_mod_cast h)
  push_cast at hz
  have hp1 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hodd : (p : ZMod 2048).val % 2 = 1 := by
    rw [ZMod.val_natCast]
    omega
  have := zmod2048_root _ hodd (by linear_combination hz)
  rwa [ZMod.val_natCast] at this

end RH.LehmerClasses

