import Vendor.Whole.Dec24.LehmerClasses.TauFortyNine

/-!
# `τ(n) ≡ σ₁₁(n) (mod 2⁷)` at every odd `n`

With Ramanujan's `691` identity over `ℤ`, `65520 S₁₁ = 691 (E₆² − 1) + 762048 Δ` (`sZ11_eq`, from
`RH.RamanujanBlock.e12_sub_e6sq`), its derivatives (`levelE0` … `levelE7`), the derivatives of Ramanujan's equations
(`TauFortyNine` and `levelP4` … `levelD7` here), and the divisor-sum congruences `S₃ = P + 2W` (`d³ ≡ d mod 2`) and
`S₅ = S₃ + 8V` (`d⁵ ≡ d³ mod 8`, `sZ_cong`), one polynomial identity (`cert128`, `linear_combination` over any commutative
ring) gives `3 θ⁷(Δ − S₁₁) = 128 Q` in `ℤ[[q]]` (`series_mod128`). On coefficients:
**`n⁷ (τ(n) − σ₁₁(n)) ≡ 0 (mod 128)`** (`tauZ_mod128`), i.e. `τ(n) ≡ σ₁₁(n) (mod 2⁷)` at every odd `n`. At a prime,
`τ(p) = 0` forces `p ≡ −1 (mod 128)` (`tau_zero_mod128`; `x ↦ x¹¹` is a bijection of `(ℤ/128)ˣ`, and `τ(2) = −24`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.LehmerClasses

open RH.RamanujanBlock (e6Z sZ tauZ)
open scoped ArithmeticFunction.sigma

/-! ## 1. `S₁₁` through Ramanujan's 691 identity -/

/-- `θʲ S₁₁`. -/
def Ej (j : ℕ) : PowerSeries ℤ := theta^[j] (sZ 11)

theorem theta_Ej (j : ℕ) : theta (Ej j) = Ej (j + 1) := (Function.iterate_succ_apply' theta j (sZ 11)).symm

theorem tauZ_zero : tauZ 0 = 0 := by
  have h := congrArg (PowerSeries.coeff 0) deltaZ_spec
  rw [RH.RamanujanBlock.coeff_ofNat_mul, coeff_deltaZ] at h
  simp [sq, pow_succ, PowerSeries.coeff_mul, RH.RamanujanBlock.e4Z, RH.RamanujanBlock.e6Z] at h
  omega

/-- **Ramanujan's 691 identity in `ℤ[[q]]`**: `65520 S₁₁ = 691 (E₆² − 1) + 762048 Δ` (`E₁₂ − E₆² = (762048/691) Δ`,
`RH.RamanujanBlock.e12_sub_e6sq`). -/
theorem sZ11_eq : 65520 * sZ 11 = 691 * (e6Z ^ 2 - 1) + 762048 * deltaZ := by
  ext n
  rw [RH.RamanujanBlock.coeff_ofNat_mul, map_add, RH.RamanujanBlock.coeff_ofNat_mul,
    RH.RamanujanBlock.coeff_ofNat_mul, map_sub, coeff_sZ, coeff_deltaZ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tauZ_zero, sq, PowerSeries.coeff_mul, RH.RamanujanBlock.e6Z]
  · have h := congrArg (PowerSeries.coeff n) RH.RamanujanBlock.e12_sub_e6sq.2
    rw [RH.RamanujanBlock.qExp_E6, ← map_mul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul,
      RH.RamanujanBlock.qExp_E12_coeff hn.ne'] at h
    have ht := RH.RamanujanBlock.tau_eq_tauZ n
    unfold RH.LeechLock.tau at ht
    rw [ht] at h
    rw [PowerSeries.coeff_one, if_neg hn.ne', sq]
    have hC : ((65520 * (σ 11 n : ℤ) : ℤ) : ℂ) =
        ((691 * (PowerSeries.coeff n (e6Z * e6Z) - 0) + 762048 * tauZ n : ℤ) : ℂ) := by
      push_cast
      simp only [eq_intCast] at h
      linear_combination 691 * h
    exact_mod_cast hC

theorem sZ11_eq' : 65520 * sZ 11 = 691 * ((1 - 504 * sZ 5) ^ 2 - 1) + 762048 * deltaZ := by
  rw [sZ11_eq, e6Z_eq']

/-! ## 2. Congruences of divisor sums -/

/-- `S_k = S_j + m W` over `ℤ` whenever `x^k = x^j` for every `x : ℤ/m`. -/
theorem sZ_cong (m : ℕ) [NeZero m] {k j : ℕ} (h : ∀ x : ZMod m, x ^ k = x ^ j) :
    ∃ W : PowerSeries ℤ, sZ k = sZ j + (m : PowerSeries ℤ) * W := by
  have hd : ∀ n, (m : ℤ) ∣ (σ k n : ℤ) - σ j n := fun n => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun d _ => h _
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff n (sZ k - sZ j) / m, ?_⟩
  ext n
  rw [map_add, ← map_natCast PowerSeries.C m, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hdvd : (m : ℤ) ∣ PowerSeries.coeff n (sZ k - sZ j) := by
    rw [map_sub, coeff_sZ, coeff_sZ]
    exact hd n
  rw [Int.mul_ediv_cancel' hdvd, map_sub]
  ring

attribute [local instance 2000] ZMod.decidableEq in
theorem zmod2_cube : ∀ x : ZMod 2, x ^ 3 = x ^ 1 := by decide

attribute [local instance 2000] ZMod.decidableEq in
theorem zmod8_five : ∀ x : ZMod 8, x ^ 5 = x ^ 3 := by decide

/-! ## 3. Ramanujan's equations differentiated further -/

theorem levelP4 : 6 * Pj 5 =
    -24 * Pj 4 * Pj 0 + Pj 4 - 96 * Pj 3 * Pj 1 - 72 * Pj 2 ^ 2 + 5 * Aj 4 := by
  have h := congrArg theta levelP3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelP5 : 6 * Pj 6 =
    -24 * Pj 5 * Pj 0 + Pj 5 - 120 * Pj 4 * Pj 1 - 240 * Pj 3 * Pj 2 + 5 * Aj 5 := by
  have h := congrArg theta levelP4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelA5 : 30 * Aj 6 =
    -240 * Pj 5 * Aj 0 - Pj 5 - 1200 * Pj 4 * Aj 1 - 2400 * Pj 3 * Aj 2 - 2400 * Pj 2 * Aj 3 - 1200 * Pj 1 * Aj 4 - 240 * Aj 5 * Pj 0 + 10 * Aj 5
    + 21 * Bj 5 := by
  have h := congrArg theta levelA4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelA6 : 30 * Aj 7 =
    -240 * Pj 6 * Aj 0 - Pj 6 - 1440 * Pj 5 * Aj 1 - 3600 * Pj 4 * Aj 2 - 4800 * Pj 3 * Aj 3 - 3600 * Pj 2 * Aj 4 - 1440 * Pj 1 * Aj 5 - 240 * Aj 6 * Pj 0
    + 10 * Aj 6 + 21 * Bj 6 := by
  have h := congrArg theta levelA5
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelB5 : 42 * Bj 6 =
    -504 * Pj 5 * Bj 0 + Pj 5 - 2520 * Pj 4 * Bj 1 - 5040 * Pj 3 * Bj 2 - 5040 * Pj 2 * Bj 3 - 2520 * Pj 1 * Bj 4 + 4800 * Aj 5 * Aj 0 + 20 * Aj 5
    + 24000 * Aj 4 * Aj 1 + 48000 * Aj 3 * Aj 2 - 504 * Bj 5 * Pj 0 + 21 * Bj 5 := by
  have h := congrArg theta levelB4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelB6 : 42 * Bj 7 =
    -504 * Pj 6 * Bj 0 + Pj 6 - 3024 * Pj 5 * Bj 1 - 7560 * Pj 4 * Bj 2 - 10080 * Pj 3 * Bj 3 - 7560 * Pj 2 * Bj 4 - 3024 * Pj 1 * Bj 5 + 4800 * Aj 6 * Aj 0
    + 20 * Aj 6 + 28800 * Aj 5 * Aj 1 + 72000 * Aj 4 * Aj 2 + 48000 * Aj 3 ^ 2 - 504 * Bj 6 * Pj 0 + 21 * Bj 6 := by
  have h := congrArg theta levelB5
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelD5 : 1728 * Dj 5 =
    41472000 * Aj 5 * Aj 0 ^ 2 + 345600 * Aj 5 * Aj 0 + 720 * Aj 5 + 414720000 * Aj 4 * Aj 1 * Aj 0 + 1728000 * Aj 4 * Aj 1 + 829440000 * Aj 3 * Aj 2 * Aj 0
    + 3456000 * Aj 3 * Aj 2 + 829440000 * Aj 3 * Aj 1 ^ 2 + 1244160000 * Aj 2 ^ 2 * Aj 1 - 508032 * Bj 5 * Bj 0 + 1008 * Bj 5 - 2540160 * Bj 4 * Bj 1
    - 5080320 * Bj 3 * Bj 2 := by
  have h := congrArg theta levelD4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelD6 : 1728 * Dj 6 =
    41472000 * Aj 6 * Aj 0 ^ 2 + 345600 * Aj 6 * Aj 0 + 720 * Aj 6 + 497664000 * Aj 5 * Aj 1 * Aj 0 + 2073600 * Aj 5 * Aj 1 + 1244160000 * Aj 4 * Aj 2 * Aj 0
    + 5184000 * Aj 4 * Aj 2 + 1244160000 * Aj 4 * Aj 1 ^ 2 + 829440000 * Aj 3 ^ 2 * Aj 0 + 3456000 * Aj 3 ^ 2 + 4976640000 * Aj 3 * Aj 2 * Aj 1
    + 1244160000 * Aj 2 ^ 3 - 508032 * Bj 6 * Bj 0 + 1008 * Bj 6 - 3048192 * Bj 5 * Bj 1 - 7620480 * Bj 4 * Bj 2 - 5080320 * Bj 3 ^ 2 := by
  have h := congrArg theta levelD5
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelD7 : 1728 * Dj 7 =
    41472000 * Aj 7 * Aj 0 ^ 2 + 345600 * Aj 7 * Aj 0 + 720 * Aj 7 + 580608000 * Aj 6 * Aj 1 * Aj 0 + 2419200 * Aj 6 * Aj 1 + 1741824000 * Aj 5 * Aj 2 * Aj 0
    + 7257600 * Aj 5 * Aj 2 + 1741824000 * Aj 5 * Aj 1 ^ 2 + 2903040000 * Aj 4 * Aj 3 * Aj 0 + 12096000 * Aj 4 * Aj 3 + 8709120000 * Aj 4 * Aj 2 * Aj 1
    + 5806080000 * Aj 3 ^ 2 * Aj 1 + 8709120000 * Aj 3 * Aj 2 ^ 2 - 508032 * Bj 7 * Bj 0 + 1008 * Bj 7 - 3556224 * Bj 6 * Bj 1 - 10668672 * Bj 5 * Bj 2
    - 17781120 * Bj 4 * Bj 3 := by
  have h := congrArg theta levelD6
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelE0 : 65520 * Ej 0 =
    762048 * Dj 0 + 175525056 * Bj 0 ^ 2 - 696528 * Bj 0 := by
  simp only [Ej, Bj, Dj, Function.iterate_zero, id_eq]
  linear_combination sZ11_eq'

theorem levelE1 : 65520 * Ej 1 =
    762048 * Dj 1 + 351050112 * Bj 1 * Bj 0 - 696528 * Bj 1 := by
  have h := congrArg theta levelE0
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelE2 : 65520 * Ej 2 =
    762048 * Dj 2 + 351050112 * Bj 2 * Bj 0 - 696528 * Bj 2 + 351050112 * Bj 1 ^ 2 := by
  have h := congrArg theta levelE1
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelE3 : 65520 * Ej 3 =
    762048 * Dj 3 + 351050112 * Bj 3 * Bj 0 - 696528 * Bj 3 + 1053150336 * Bj 2 * Bj 1 := by
  have h := congrArg theta levelE2
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelE4 : 65520 * Ej 4 =
    762048 * Dj 4 + 351050112 * Bj 4 * Bj 0 - 696528 * Bj 4 + 1404200448 * Bj 3 * Bj 1 + 1053150336 * Bj 2 ^ 2 := by
  have h := congrArg theta levelE3
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelE5 : 65520 * Ej 5 =
    762048 * Dj 5 + 351050112 * Bj 5 * Bj 0 - 696528 * Bj 5 + 1755250560 * Bj 4 * Bj 1 + 3510501120 * Bj 3 * Bj 2 := by
  have h := congrArg theta levelE4
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelE6 : 65520 * Ej 6 =
    762048 * Dj 6 + 351050112 * Bj 6 * Bj 0 - 696528 * Bj 6 + 2106300672 * Bj 5 * Bj 1 + 5265751680 * Bj 4 * Bj 2 + 3510501120 * Bj 3 ^ 2 := by
  have h := congrArg theta levelE5
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

theorem levelE7 : 65520 * Ej 7 =
    762048 * Dj 7 + 351050112 * Bj 7 * Bj 0 - 696528 * Bj 7 + 2457350784 * Bj 6 * Bj 1 + 7372052352 * Bj 5 * Bj 2 + 12286753920 * Bj 4 * Bj 3 := by
  have h := congrArg theta levelE6
  simp only [theta_add, theta_sub, theta_neg, theta_mul, theta_ofNat_mul, theta_ofNat, theta_one, theta_sq,
    theta_pow_three, theta_Pj, theta_Aj, theta_Bj, theta_Dj, theta_Ej, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, zero_sub, neg_zero] at h
  linear_combination h

/-! ## 4. The certificate -/

set_option maxHeartbeats 0 in
/-- The certificate for `128`: `3 θ⁷(Δ − S₁₁) = 128 Q` from Ramanujan's equations, the 691 identity, their
derivatives, `S₃ = P + 2W` and `S₅ = S₃ + 8V`. -/
theorem cert128 {R : Type*} [CommRing R] (A0 A1 A2 A3 A4 A5 A6 A7 B0 B1 B2 B3 B4 B5 B6 B7 D7 E7 P0 P1 P2 P3 P4 P5 P6 V W : R)
    (hP0 : 6 * P1 = -12 * P0 ^ 2 + P0 + 5 * A0)
    (hP1 : 6 * P2 = -24 * P1 * P0 + P1 + 5 * A1)
    (hP2 : 6 * P3 = -24 * P2 * P0 + P2 - 24 * P1 ^ 2 + 5 * A2)
    (hP3 : 6 * P4 = -24 * P3 * P0 + P3 - 72 * P2 * P1 + 5 * A3)
    (hP4 : 6 * P5 = -24 * P4 * P0 + P4 - 96 * P3 * P1 - 72 * P2 ^ 2 + 5 * A4)
    (hP5 : 6 * P6 = -24 * P5 * P0 + P5 - 120 * P4 * P1 - 240 * P3 * P2 + 5 * A5)
    (hA0 : 30 * A1 = -240 * P0 * A0 - P0 + 10 * A0 + 21 * B0)
    (hA1 : 30 * A2 = -240 * P1 * A0 - P1 - 240 * A1 * P0 + 10 * A1 + 21 * B1)
    (hA2 : 30 * A3 = -240 * P2 * A0 - P2 - 480 * P1 * A1 - 240 * A2 * P0 + 10 * A2 + 21 * B2)
    (hA3 : 30 * A4 = -240 * P3 * A0 - P3 - 720 * P2 * A1 - 720 * P1 * A2 - 240 * A3 * P0 + 10 * A3 + 21 * B3)
    (hA4 : 30 * A5 = -240 * P4 * A0 - P4 - 960 * P3 * A1 - 1440 * P2 * A2 - 960 * P1 * A3 - 240 * A4 * P0 + 10 * A4 + 21 * B4)
    (hA5 : 30 * A6 = -240 * P5 * A0 - P5 - 1200 * P4 * A1 - 2400 * P3 * A2 - 2400 * P2 * A3 - 1200 * P1 * A4 - 240 * A5 * P0 + 10 * A5
      + 21 * B5)
    (hA6 : 30 * A7 = -240 * P6 * A0 - P6 - 1440 * P5 * A1 - 3600 * P4 * A2 - 4800 * P3 * A3 - 3600 * P2 * A4 - 1440 * P1 * A5 - 240 * A6 * P0
      + 10 * A6 + 21 * B6)
    (hB0 : 42 * B1 = -504 * P0 * B0 + P0 + 2400 * A0 ^ 2 + 20 * A0 + 21 * B0)
    (hB1 : 42 * B2 = -504 * P1 * B0 + P1 + 4800 * A1 * A0 + 20 * A1 - 504 * B1 * P0 + 21 * B1)
    (hB2 : 42 * B3 = -504 * P2 * B0 + P2 - 1008 * P1 * B1 + 4800 * A2 * A0 + 20 * A2 + 4800 * A1 ^ 2 - 504 * B2 * P0 + 21 * B2)
    (hB3 : 42 * B4 = -504 * P3 * B0 + P3 - 1512 * P2 * B1 - 1512 * P1 * B2 + 4800 * A3 * A0 + 20 * A3 + 14400 * A2 * A1 - 504 * B3 * P0
      + 21 * B3)
    (hB4 : 42 * B5 = -504 * P4 * B0 + P4 - 2016 * P3 * B1 - 3024 * P2 * B2 - 2016 * P1 * B3 + 4800 * A4 * A0 + 20 * A4 + 19200 * A3 * A1
      + 14400 * A2 ^ 2 - 504 * B4 * P0 + 21 * B4)
    (hB5 : 42 * B6 = -504 * P5 * B0 + P5 - 2520 * P4 * B1 - 5040 * P3 * B2 - 5040 * P2 * B3 - 2520 * P1 * B4 + 4800 * A5 * A0 + 20 * A5
      + 24000 * A4 * A1 + 48000 * A3 * A2 - 504 * B5 * P0 + 21 * B5)
    (hB6 : 42 * B7 = -504 * P6 * B0 + P6 - 3024 * P5 * B1 - 7560 * P4 * B2 - 10080 * P3 * B3 - 7560 * P2 * B4 - 3024 * P1 * B5 + 4800 * A6 * A0
      + 20 * A6 + 28800 * A5 * A1 + 72000 * A4 * A2 + 48000 * A3 ^ 2 - 504 * B6 * P0 + 21 * B6)
    (hD7 : 1728 * D7 = 41472000 * A7 * A0 ^ 2 + 345600 * A7 * A0 + 720 * A7 + 580608000 * A6 * A1 * A0 + 2419200 * A6 * A1 + 1741824000 * A5 * A2 * A0
      + 7257600 * A5 * A2 + 1741824000 * A5 * A1 ^ 2 + 2903040000 * A4 * A3 * A0 + 12096000 * A4 * A3 + 8709120000 * A4 * A2 * A1
      + 5806080000 * A3 ^ 2 * A1 + 8709120000 * A3 * A2 ^ 2 - 508032 * B7 * B0 + 1008 * B7 - 3556224 * B6 * B1 - 10668672 * B5 * B2
      - 17781120 * B4 * B3)
    (hE7 : 65520 * E7 = 762048 * D7 + 351050112 * B7 * B0 - 696528 * B7 + 2457350784 * B6 * B1 + 7372052352 * B5 * B2 + 12286753920 * B4 * B3)
    (hV : 1 * B0 = A0 + 8 * V)
    (hW : 1 * A0 = P0 + 2 * W)
    :
    7076160 * (3 * (D7 - E7) - 128 * (40922413056000 * P0 ^ 10 + 245534478336000 * P0 ^ 9 * W + 201909480917760 * P0 ^ 9 + 491068956672000 * P0 ^ 8 * W ^ 2
      + 1720889775037440 * P0 ^ 8 * W - 335154562928640 * P0 ^ 8 * V + 1183979190240 * P0 ^ 8 + 327379304448000 * P0 ^ 7 * W ^ 3
      + 5483705655536640 * P0 ^ 7 * W ^ 2 - 1357805665198080 * P0 ^ 7 * W * V + 178771266535680 * P0 ^ 7 * W + 34374826967040 * P0 ^ 7 * V ^ 2
      - 410963333114880 * P0 ^ 7 * V - 1931848766640 * P0 ^ 7 + 7745248711065600 * P0 ^ 6 * W ^ 3 - 1374993078681600 * P0 ^ 6 * W ^ 2 * V
      + 1468172560659840 * P0 ^ 6 * W ^ 2 - 2826613375810560 * P0 ^ 6 * W * V - 40408166433600 * P0 ^ 6 * W + 411065639147520 * P0 ^ 6 * V ^ 2
      + 30436044710400 * P0 ^ 6 * V + 105758634870 * P0 ^ 6 + 4092241305600000 * P0 ^ 5 * W ^ 4 + 4617872650298880 * P0 ^ 5 * W ^ 3
      - 6396582384783360 * P0 ^ 5 * W ^ 2 * V - 239554038777984 * P0 ^ 5 * W ^ 2 + 842183260692480 * P0 ^ 5 * W * V ^ 2
      + 28717303362048 * P0 ^ 5 * W * V + 2989531261080 * P0 ^ 5 * W + 238618590529536 * P0 ^ 5 * V ^ 2 - 2026854688320 * P0 ^ 5 * V
      + 9230899014 * P0 ^ 5 + 6479382067200000 * P0 ^ 4 * W ^ 4 - 4774281523200000 * P0 ^ 4 * W ^ 3 * V - 577179626728320 * P0 ^ 4 * W ^ 3
      - 722766544093440 * P0 ^ 4 * W ^ 2 * V + 19549468789200 * P0 ^ 4 * W ^ 2 + 1223170926243840 * P0 ^ 4 * W * V ^ 2
      + 6570989429760 * P0 ^ 4 * W * V - 12957460632 * P0 ^ 4 * W - 140363876782080 * P0 ^ 4 * V ^ 3 - 22705921244160 * P0 ^ 4 * V ^ 2
      + 227263329972 * P0 ^ 4 * V - 1012173345 * P0 ^ 4 + 3410201088000000 * P0 ^ 3 * W ^ 5 - 480641932512000 * P0 ^ 3 * W ^ 4
      - 2271762291456000 * P0 ^ 3 * W ^ 3 * V + 50445037399680 * P0 ^ 3 * W ^ 3 + 1503898679808000 * P0 ^ 3 * W ^ 2 * V ^ 2
      + 100222132308480 * P0 ^ 3 * W ^ 2 * V - 569127257568 * P0 ^ 3 * W ^ 2 - 64382590540800 * P0 ^ 3 * W * V ^ 2
      + 629509468896 * P0 ^ 3 * W * V - 9548602848 * P0 ^ 3 * W - 46787958927360 * P0 ^ 3 * V ^ 3 + 1524786161472 * P0 ^ 3 * V ^ 2
      - 13459126632 * P0 ^ 3 * V - 8781228 * P0 ^ 3 + 199597063680000 * P0 ^ 2 * W ^ 5 - 1909712609280000 * P0 ^ 2 * W ^ 4 * V
      + 47007636893280 * P0 ^ 2 * W ^ 4 + 244161705231360 * P0 ^ 2 * W ^ 3 * V - 2373838071840 * P0 ^ 2 * W ^ 3
      + 87629128957440 * P0 ^ 2 * W ^ 2 * V ^ 2 - 2860389745920 * P0 ^ 2 * W ^ 2 * V - 33159309984 * P0 ^ 2 * W ^ 2
      - 140363876782080 * P0 ^ 2 * W * V ^ 3 + 4398657903360 * P0 ^ 2 * W * V ^ 2 - 99550567872 * P0 ^ 2 * W * V
      - 54254556 * P0 ^ 2 * W + 3931761254400 * P0 ^ 2 * V ^ 3 - 67413810744 * P0 ^ 2 * V ^ 2 - 117597144 * P0 ^ 2 * V
      - 6219 * P0 ^ 2 + 367766784000000 * P0 * W ^ 6 - 10583742960000 * P0 * W ^ 5 + 144014129280000 * P0 * W ^ 4 * V
      - 3818935857888 * P0 * W ^ 4 + 253926247680000 * P0 * W ^ 3 * V ^ 2 - 11802817410048 * P0 * W ^ 3 * V - 50443552800 * P0 * W ^ 3
      - 5632247996928 * P0 * W ^ 2 * V ^ 2 - 238184714880 * P0 * W ^ 2 * V - 111643488 * P0 * W ^ 2 + 7195123095552 * P0 * W * V ^ 3
      - 351976494240 * P0 * W * V ^ 2 - 485015664 * P0 * W * V - 24876 * P0 * W + 3853126029312 * P0 * V ^ 4 - 158362606080 * P0 * V ^ 3
      - 530638248 * P0 * V ^ 2 - 58044 * P0 * V - 29532787200000 * W ^ 6 - 56836684800000 * W ^ 5 * V - 2192829350400 * W ^ 5
      - 10764213364800 * W ^ 4 * V - 28443914928 * W ^ 4 - 16846504819200 * W ^ 3 * V ^ 2 - 185840171328 * W ^ 3 * V
      - 76518576 * W ^ 3 - 8354992665600 * W ^ 2 * V ^ 3 - 437778992448 * W ^ 2 * V ^ 2 - 499642752 * W ^ 2 * V
      - 24876 * W ^ 2 - 439046673408 * W * V ^ 3 - 1095406368 * W * V ^ 2 - 116088 * W * V - 160546917888 * V ^ 4
      - 807740304 * V ^ 3 - 135436 * V ^ 2)) = 0 := by
  linear_combination (9243650949120000 * P1 ^ 2 * A1 * A0 ^ 2 + 77030424576000 * P1 ^ 2 * A1 * A0 + 160480051200 * P1 ^ 2 * A1 + 78859897159680 * P1 ^ 2 * B1 * B0
    - 156468049920 * P1 ^ 2 * B1 - 795878346719232000 * P1 ^ 2 * P0 * A0 ^ 3 - 9948479333990400 * P1 ^ 2 * P0 * A0 ^ 2
    - 41451997224960 * P1 ^ 2 * P0 * A0 - 279042713026560 * P1 ^ 2 * P0 * B0 ^ 2 + 1107312353280 * P1 ^ 2 * P0 * B0
    - 58670742528 * P1 ^ 2 * P0 + 33161597779968000 * P1 ^ 2 * A0 ^ 3 + 947474222284800 * P1 ^ 2 * A0 ^ 2 * B0 + 412640063078400 * P1 ^ 2 * A0 ^ 2
    + 7895618519040 * P1 ^ 2 * A0 * B0 + 1711500641280 * P1 ^ 2 * A0 + 11626779709440 * P1 ^ 2 * B0 ^ 2 - 29688809472 * P1 ^ 2 * B0
    + 2411976960 * P1 ^ 2 - 2599776829440000 * P1 * A3 * A0 ^ 2 - 21664806912000 * P1 * A3 * A0 - 45135014400 * P1 * A3
    - 14963159973888000 * P1 * A2 * A1 * A0 - 62346499891200 * P1 * A2 * A1 + 38361151438848000 * P1 * A2 * P0 * A0 ^ 2
    + 319676261990400 * P1 * A2 * P0 * A0 + 665992212480 * P1 * A2 * P0 - 1598381309952000 * P1 * A2 * A0 ^ 2 - 722160230400000 * P1 * A2 * A0 * B0
    - 11886986649600 * P1 * A2 * A0 - 3009000960000 * P1 * A2 * B0 - 21779435520 * P1 * A2 - 37205695070208000 * P1 * A1 ^ 3
    + 333233616715776000 * P1 * A1 ^ 2 * P0 * A0 + 1388473402982400 * P1 * A1 ^ 2 * P0 - 13884734029824000 * P1 * A1 ^ 2 * A0
    - 3004186558464000 * P1 * A1 ^ 2 * B0 - 51892370841600 * P1 * A1 ^ 2 - 1819843780608000 * P1 * A1 * B1 * A0
    - 7582682419200 * P1 * A1 * B1 - 5508291600580608000 * P1 * A1 * P0 ^ 2 * A0 ^ 2 - 45902430004838400 * P1 * A1 * P0 ^ 2 * A0
    - 95630062510080 * P1 * A1 * P0 ^ 2 + 459024300048384000 * P1 * A1 * P0 * A0 ^ 2 + 19758303903744000 * P1 * A1 * P0 * A0 * B0
    + 3785999516467200 * P1 * A1 * P0 * A0 + 82326266265600 * P1 * A1 * P0 * B0 + 7805826109440 * P1 * A1 * P0 + 796783454208000000 * P1 * A1 * A0 ^ 3
    + 396786926592000 * P1 * A1 * A0 ^ 2 - 823262662656000 * P1 * A1 * A0 * B0 - 36559122854400 * P1 * A1 * A0 + 41704753305600 * P1 * A1 * B0 ^ 2
    - 3595756147200 * P1 * A1 * B0 - 101416466880 * P1 * A1 - 20852376652800 * P1 * B3 * B0 + 41373763200 * P1 * B3
    - 58386654627840 * P1 * B2 * B1 + 359419146670080 * P1 * B2 * P0 * B0 - 713133227520 * P1 * B2 * P0 - 13042213761024000 * P1 * B2 * A0 ^ 2
    - 108685114675200 * P1 * B2 * A0 - 14975797777920 * P1 * B2 * B0 - 196713437760 * P1 * B2 + 2250540142018560 * P1 * B1 ^ 2 * P0
    - 93772505917440 * P1 * B1 ^ 2 - 10679449919201280 * P1 * B1 * P0 ^ 2 * B0 + 21189384760320 * P1 * B1 * P0 ^ 2
    + 276454490760806400 * P1 * B1 * P0 * A0 ^ 2 + 2303787423006720 * P1 * B1 * P0 * A0 + 889954159933440 * P1 * B1 * P0 * B0
    + 3033775067904 * P1 * B1 * P0 - 11518937115033600 * P1 * B1 * A0 ^ 2 - 2092062079457280 * P1 * B1 * A0 * B0
    - 91840225800960 * P1 * B1 * A0 - 27257636996352 * P1 * B1 * B0 - 145898934048 * P1 * B1 + 11103473520082944000 * P1 * P0 ^ 3 * A0 ^ 3
    + 138793419001036800 * P1 * P0 ^ 3 * A0 ^ 2 + 578305912504320 * P1 * P0 ^ 3 * A0 + 220152568286085120 * P1 * P0 ^ 3 * B0 ^ 2
    - 873621302722560 * P1 * P0 ^ 3 * B0 + 1669890456576 * P1 * P0 ^ 3 - 1387934190010368000 * P1 * P0 ^ 2 * A0 ^ 3
    - 616678618506854400 * P1 * P0 ^ 2 * A0 ^ 2 * B0 - 16125608687616000 * P1 * P0 ^ 2 * A0 ^ 2 - 5138988487557120 * P1 * P0 ^ 2 * A0 * B0
    - 62091833333760 * P1 * P0 ^ 2 * A0 - 27519071035760640 * P1 * P0 ^ 2 * B0 ^ 2 + 98496436824576 * P1 * P0 ^ 2 * B0
    - 187493795136 * P1 * P0 ^ 2 + 1650761998663680000 * P1 * P0 * A0 ^ 4 + 85343291228160000 * P1 * P0 * A0 ^ 3
    + 51389884875571200 * P1 * P0 * A0 ^ 2 * B0 + 792872708198400 * P1 * P0 * A0 ^ 2 + 302561160817950720 * P1 * P0 * A0 * B0 ^ 2
    - 772390486425600 * P1 * P0 * A0 * B0 + 3831071166720 * P1 * P0 * A0 + 2407299463231488 * P1 * P0 * B0 ^ 2 - 8660590146432 * P1 * P0 * B0
    + 12387650976 * P1 * P0 - 68781749944320000 * P1 * A0 ^ 4 - 124466722910208000 * P1 * A0 ^ 3 * B0 - 1702607371776000 * P1 * A0 ^ 3
    - 2626456637952000 * P1 * A0 ^ 2 * B0 - 11993575334400 * P1 * A0 ^ 2 - 12606715034081280 * P1 * A0 * B0 ^ 2
    + 34622150129280 * P1 * A0 * B0 - 80800730640 * P1 * A0 - 11648668386023424 * P1 * B0 ^ 3 + 883944182016 * P1 * B0 ^ 2
    + 106475449248 * P1 * B0 - 202585998 * P1 + 43329613824000 * A5 * A0 ^ 2 + 361080115200 * A5 * A0 + 752250240 * A5
    + 505512161280000 * A4 * A1 * A0 + 2106300672000 * A4 * A1 - 722160230400000 * A4 * P0 * A0 ^ 2 - 6018001920000 * A4 * P0 * A0
    - 12537504000 * A4 * P0 + 30090009600000 * A4 * A0 ^ 2 + 36108011520000 * A4 * A0 * B0 + 179107200000 * A4 * A0
    + 150450048000 * A4 * B0 + 223884000 * A4 + 2729765670912000 * A3 * A2 * A0 + 11374023628800 * A3 * A2 + 1213229187072000 * A3 * A1 ^ 2
    - 13345521057792000 * A3 * A1 * P0 * A0 - 55606337740800 * A3 * A1 * P0 + 556063377408000 * A3 * A1 * A0 + 173318455296000 * A3 * A1 * B0
    + 1973044915200 * A3 * A1 + 202204864512000 * A3 * B1 * A0 + 842520268800 * A3 * B1 + 22531399188480000 * A3 * P0 ^ 2 * A0 ^ 2
    + 187761659904000 * A3 * P0 ^ 2 * A0 + 391170124800 * A3 * P0 ^ 2 - 1877616599040000 * A3 * P0 * A0 ^ 2 - 866592276480000 * A3 * P0 * A0 * B0
    - 13927375872000 * A3 * P0 * A0 - 3610801152000 * A3 * P0 * B0 - 25433222400 * A3 * P0 - 1323960422400000 * A3 * A0 ^ 3
    + 22567507200000 * A3 * A0 ^ 2 + 36108011520000 * A3 * A0 * B0 + 185375952000 * A3 * A0 - 4107286310400 * A3 * B0 ^ 2
    + 166748803200 * A3 * B0 + 268660800 * A3 + 7582682419200000 * A2 ^ 2 * A1 - 20624896180224000 * A2 ^ 2 * P0 * A0
    - 85937067417600 * A2 ^ 2 * P0 + 859370674176000 * A2 ^ 2 * A0 + 324972103680000 * A2 ^ 2 * B0 + 2935925222400 * A2 ^ 2
    - 89374550114304000 * A2 * A1 ^ 2 * P0 + 3723939588096000 * A2 * A1 ^ 2 + 1769292564480000 * A2 * A1 * B1 + 550806050930688000 * A2 * A1 * P0 ^ 2 * A0
    + 2295025212211200 * A2 * A1 * P0 ^ 2 - 45900504244224000 * A2 * A1 * P0 * A0 - 10456880136192000 * A2 * A1 * P0 * B0
    - 170504322969600 * A2 * A1 * P0 - 64007468421120000 * A2 * A1 * A0 ^ 2 + 422864934912000 * A2 * A1 * A0 + 435703339008000 * A2 * A1 * B0
    + 2008687248000 * A2 * A1 + 454960945152000 * A2 * B2 * A0 + 1895670604800 * A2 * B2 - 24466788605952000 * A2 * B1 * P0 * A0
    - 101944952524800 * A2 * B1 * P0 + 1019449525248000 * A2 * B1 * A0 - 41072863104000 * A2 * B1 * B0 + 4329200131200 * A2 * B1
    - 752433187258368000 * A2 * P0 ^ 3 * A0 ^ 2 - 6270276560486400 * A2 * P0 ^ 3 * A0 - 13063076167680 * A2 * P0 ^ 3
    + 94054148407296000 * A2 * P0 ^ 2 * A0 ^ 2 + 67189787836416000 * A2 * P0 ^ 2 * A0 * B0 + 650471498956800 * A2 * P0 ^ 2 * A0
    + 279957449318400 * A2 * P0 ^ 2 * B0 + 1077413391360 * A2 * P0 ^ 2 - 111597827604480000 * A2 * P0 * A0 ^ 3 - 5313895695360000 * A2 * P0 * A0 ^ 2
    - 5599148986368000 * A2 * P0 * A0 * B0 - 27360654681600 * A2 * P0 * A0 + 99838651852800 * A2 * P0 * B0 ^ 2 - 23725972569600 * A2 * P0 * B0
    - 29427312960 * A2 * P0 + 4649909483520000 * A2 * A0 ^ 3 + 15601068177408000 * A2 * A0 ^ 2 * B0 + 81598852224000 * A2 * A0 ^ 2
    + 246657838694400 * A2 * A0 * B0 + 206361345600 * A2 * A0 - 4159943827200 * A2 * B0 ^ 2 + 773396830080 * A2 * B0
    - 236819520 * A2 + 200587225595904000 * A1 ^ 3 * P0 ^ 2 - 16715602132992000 * A1 ^ 3 * P0 - 177266264555520000 * A1 ^ 3 * A0
    - 390367724544000 * A1 ^ 3 + 4044097290240000 * A1 ^ 2 * B2 - 30128524812288000 * A1 ^ 2 * B1 * P0 + 1255355200512000 * A1 ^ 2 * B1
    - 10398182952665088000 * A1 ^ 2 * P0 ^ 3 * A0 - 43325762302771200 * A1 ^ 2 * P0 ^ 3 + 1299772869083136000 * A1 ^ 2 * P0 ^ 2 * A0
    + 89201231659008000 * A1 ^ 2 * P0 ^ 2 * B0 + 5238733717094400 * A1 ^ 2 * P0 ^ 2 + 2427613830512640000 * A1 ^ 2 * P0 * A0 ^ 2
    - 33927087624192000 * A1 ^ 2 * P0 * A0 - 7433435971584000 * A1 ^ 2 * P0 * B0 - 168760057651200 * A1 ^ 2 * P0
    - 101150576271360000 * A1 ^ 2 * A0 ^ 2 + 31837637357568000 * A1 ^ 2 * A0 * B0 - 153908011008000 * A1 ^ 2 * A0
    + 287520071731200 * A1 ^ 2 * B0 + 807534662400 * A1 ^ 2 + 3033072967680000 * A1 * B3 * A0 + 12637804032000 * A1 * B3
    - 81690765262848000 * A1 * B2 * P0 * A0 - 340378188595200 * A1 * B2 * P0 + 3403781885952000 * A1 * B2 * A0 + 122586699110400 * A1 * B2 * B0
    + 13939196947200 * A1 * B2 - 77406549696000 * A1 * B1 ^ 2 + 1091906268364800000 * A1 * B1 * P0 ^ 2 * A0 + 4549609451520000 * A1 * B1 * P0 ^ 2
    - 90992189030400000 * A1 * B1 * P0 * A0 + 2420139472128000 * A1 * B1 * P0 * B0 - 383935984992000 * A1 * B1 * P0
    - 70813828592640000 * A1 * B1 * A0 ^ 2 + 1305555366528000 * A1 * B1 * A0 - 100839144672000 * A1 * B1 * B0 + 6869298441600 * A1 * B1
    + 43003312945496064000 * A1 * P0 ^ 4 * A0 ^ 2 + 358360941212467200 * A1 * P0 ^ 4 * A0 + 746585294192640 * A1 * P0 ^ 4
    - 7167218824249344000 * A1 * P0 ^ 3 * A0 ^ 2 - 5214574591672320000 * A1 * P0 ^ 3 * A0 * B0 - 49380445377331200 * A1 * P0 ^ 3 * A0
    - 21727394131968000 * A1 * P0 ^ 3 * B0 - 81320973373440 * A1 * P0 ^ 3 + 20784156583034880000 * A1 * P0 ^ 2 * A0 ^ 3
    + 707753133803520000 * A1 * P0 ^ 2 * A0 ^ 2 + 651821823959040000 * A1 * P0 ^ 2 * A0 * B0 + 3522137356569600 * A1 * P0 ^ 2 * A0
    - 4971712106188800 * A1 * P0 ^ 2 * B0 ^ 2 + 2735653282790400 * A1 * P0 ^ 2 * B0 + 3872102636160 * A1 * P0 ^ 2
    - 1732013048586240000 * A1 * P0 * A0 ^ 3 - 8251990149537792000 * A1 * P0 * A0 ^ 2 * B0 - 17720255015424000 * A1 * P0 * A0 ^ 2
    - 95925827244441600 * A1 * P0 * A0 * B0 - 3572392608000 * A1 * P0 * A0 + 414309342182400 * A1 * P0 * B0 ^ 2
    - 258071313669120 * A1 * P0 * B0 + 169099087680 * A1 * P0 + 375764039884800000 * A1 * A0 ^ 4 + 42346339176960000 * A1 * A0 ^ 3
    + 343832922897408000 * A1 * A0 ^ 2 * B0 - 62405525664000 * A1 * A0 ^ 2 + 274297849502745600 * A1 * A0 * B0 ^ 2
    + 2154002531385600 * A1 * A0 * B0 - 2285447673600 * A1 * A0 + 1134276261632640 * A1 * B0 ^ 2 + 3039940733760 * A1 * B0
    - 5523259740 * A1 + 568701181440 * B5 * B0 - 1128375360 * B5 + 3317423558400 * B4 * B1 - 11374023628800 * B4 * P0 * B0
    + 22567507200 * B4 * P0 + 250228519833600 * B4 * A0 ^ 2 + 2085237665280 * B4 * A0 + 473917651200 * B4 * B0 + 3403932336 * B4
    + 17914087215360 * B3 * B2 - 98195737328640 * B3 * B1 * P0 + 4091489055360 * B3 * B1 + 279800981268480 * B3 * P0 ^ 2 * B0
    - 555160677120 * B3 * P0 ^ 2 - 13284859598438400 * B3 * P0 * A0 ^ 2 - 110707163320320 * B3 * P0 * A0 - 23316748439040 * B3 * P0 * B0
    - 184376533824 * B3 * P0 + 553535816601600 * B3 * A0 ^ 2 + 328519715811840 * B3 * A0 * B0 + 3960973638720 * B3 * A0
    + 1854597741696 * B3 * B0 + 5930239392 * B3 - 119427248102400 * B2 ^ 2 * P0 + 4976135337600 * B2 ^ 2 + 4697471758694400 * B2 * B1 * P0 ^ 2
    - 391455979891200 * B2 * B1 * P0 + 4293630730851840 * B2 * B1 * A0 + 26045460959616 * B2 * B1 - 10646086116556800 * B2 * P0 ^ 3 * B0
    + 21123186739200 * B2 * P0 ^ 3 + 537278545494835200 * B2 * P0 ^ 2 * A0 ^ 2 + 4477321212456960 * B2 * P0 ^ 2 * A0
    + 1330760764569600 * B2 * P0 ^ 2 * B0 + 6687354183552 * B2 * P0 ^ 2 - 44773212124569600 * B2 * P0 * A0 ^ 2 - 27267325979443200 * B2 * P0 * A0 * B0
    - 319008263777280 * B2 * P0 * A0 - 169062223438080 * B2 * P0 * B0 - 441871790976 * B2 * P0 + 11197094372352000 * B2 * A0 ^ 3
    + 1072738932249600 * B2 * A0 ^ 2 + 1136138582476800 * B2 * A0 * B0 + 6102065884320 * B2 * A0 + 531849344882688 * B2 * B0 ^ 2
    + 3393513670176 * B2 * B0 + 8177064588 * B2 - 16242105741926400 * B1 ^ 2 * P0 ^ 3 + 2030263217740800 * B1 ^ 2 * P0 ^ 2
    - 78427431505704960 * B1 ^ 2 * P0 * A0 - 411375265346304 * B1 ^ 2 * P0 + 3267809646071040 * B1 ^ 2 * A0 + 4244311700616960 * B1 ^ 2 * B0
    + 6369540994656 * B1 ^ 2 + 658965432958156800 * B1 * P0 ^ 4 * B0 - 1307471097139200 * B1 * P0 ^ 4 - 12071226001637376000 * B1 * P0 ^ 3 * A0 ^ 2
    - 100593550013644800 * B1 * P0 ^ 3 * A0 - 109827572159692800 * B1 * P0 ^ 3 * B0 + 8341953661440 * B1 * P0 ^ 3
    + 1508903250204672000 * B1 * P0 ^ 2 * A0 ^ 2 + 2913031016789483520 * B1 * P0 ^ 2 * A0 * B0 + 6794370305694720 * B1 * P0 ^ 2 * A0
    + 19001852496603648 * B1 * P0 ^ 2 * B0 - 11505851304192 * B1 * P0 ^ 2 - 1273654740750336000 * B1 * P0 * A0 ^ 3
    - 78791653017907200 * B1 * P0 * A0 ^ 2 - 242752584732456960 * B1 * P0 * A0 * B0 - 108608970234240 * B1 * P0 * A0
    - 122130550211668992 * B1 * P0 * B0 ^ 2 - 717496930862208 * B1 * P0 * B0 + 720760209120 * B1 * P0 + 53068947531264000 * B1 * A0 ^ 3
    + 78868322362368000 * B1 * A0 ^ 2 * B0 + 1380084976972800 * B1 * A0 ^ 2 + 5714581534945920 * B1 * A0 * B0 - 1297715247360 * B1 * A0
    + 5088772925486208 * B1 * B0 ^ 2 + 4234147044624 * B1 * B0 - 9435603618 * B1 - 40997440689537024000 * P0 ^ 5 * A0 ^ 3
    - 512468008619212800 * P0 ^ 5 * A0 ^ 2 - 2135283369246720 * P0 ^ 5 * A0 - 930304140646809600 * P0 ^ 5 * B0 ^ 2
    + 3691683097804800 * P0 ^ 5 * B0 - 6628055371776 * P0 ^ 5 + 8541133476986880000 * P0 ^ 4 * A0 ^ 3 + 179496079661806387200 * P0 ^ 4 * A0 ^ 2 * B0
    - 249378846739660800 * P0 ^ 4 * A0 ^ 2 + 1495800663848386560 * P0 ^ 4 * A0 * B0 - 2523007758090240 * P0 ^ 4 * A0
    + 193813362634752000 * P0 ^ 4 * B0 ^ 2 + 2347150737641472 * P0 ^ 4 * B0 - 4802193589248 * P0 ^ 4 - 365230514476154880000 * P0 ^ 3 * A0 ^ 4
    - 6798936364351488000 * P0 ^ 3 * A0 ^ 3 - 29916013276967731200 * P0 ^ 3 * A0 ^ 2 * B0 + 12415309903872000 * P0 ^ 3 * A0 ^ 2
    - 22270156280812339200 * P0 ^ 3 * A0 * B0 ^ 2 - 160926474606428160 * P0 ^ 3 * A0 * B0 + 264219801154560 * P0 ^ 3 * A0
    - 108943431389614080 * P0 ^ 3 * B0 ^ 2 - 87060026575872 * P0 ^ 3 * B0 + 440051464800 * P0 ^ 3 + 45653814309519360000 * P0 ^ 2 * A0 ^ 4
    + 32469306096697344000 * P0 ^ 2 * A0 ^ 3 * B0 + 726130392238080000 * P0 ^ 2 * A0 ^ 3 + 2275617156019200000 * P0 ^ 2 * A0 ^ 2 * B0
    + 611201170713600 * P0 ^ 2 * A0 ^ 2 + 2783769535101542400 * P0 ^ 2 * A0 * B0 ^ 2 + 6225662103252480 * P0 ^ 2 * A0 * B0
    - 8556900212160 * P0 ^ 2 * A0 + 697474237277712384 * P0 ^ 2 * B0 ^ 3 + 8120370429545472 * P0 ^ 2 * B0 ^ 2 - 5651342615520 * P0 ^ 2 * B0
    - 10297221192 * P0 ^ 2 + 34969886996889600000 * P0 * A0 ^ 5 - 1173702950461440000 * P0 * A0 ^ 4 - 2705775508058112000 * P0 * A0 ^ 3 * B0
    - 20882122776576000 * P0 * A0 ^ 3 - 368457704113766400 * P0 * A0 ^ 2 * B0 ^ 2 - 84297583154534400 * P0 * A0 ^ 2 * B0
    - 11869195334400 * P0 * A0 ^ 2 - 119060878163512320 * P0 * A0 * B0 ^ 2 - 101274697560960 * P0 * A0 * B0 + 139760084520 * P0 * A0
    - 58122853106476032 * P0 * B0 ^ 3 - 157740857326080 * P0 * B0 ^ 2 + 214979536296 * P0 * B0 + 74312904 * P0 - 1457078624870400000 * A0 ^ 5
    - 2429419231088640000 * A0 ^ 4 * B0 + 884502996480000 * A0 ^ 4 + 15880002566400000 * A0 ^ 3 * B0 + 161009611488000 * A0 ^ 3
    + 15352404338073600 * A0 ^ 2 * B0 ^ 2 + 931658160988800 * A0 ^ 2 * B0 - 146542028400 * A0 ^ 2 - 8978275118453760 * A0 * B0 ^ 3
    + 1792356556838400 * A0 * B0 ^ 2 - 265027162680 * A0 * B0 - 743129040 * A0 + 1173483293391360 * B0 ^ 3 + 110756310336 * B0 ^ 2
    - 1560570984 * B0) * hP0 + (-9821379133440000 * P2 * A1 * A0 ^ 2 - 81844826112000 * P2 * A1 * A0 - 170510054400 * P2 * A1
    - 14786230717440 * P2 * B1 * B0 + 29337759360 * P2 * B1 + 34548145422336000 * P2 * P0 * A0 ^ 3 + 431851817779200 * P2 * P0 * A0 ^ 2
    + 1799382574080 * P2 * P0 * A0 + 511072795054080 * P2 * P0 * B0 ^ 2 - 2028066647040 * P2 * P0 * B0 + 4511113344 * P2 * P0
    - 1439506059264000 * P2 * A0 ^ 3 - 755379600998400 * P2 * A0 ^ 2 * B0 - 16495056691200 * P2 * A0 ^ 2 - 6294830008320 * P2 * A0 * B0
    - 62484531840 * P2 * A0 - 21294699793920 * P2 * B0 ^ 2 + 71388547776 * P2 * B0 - 161942760 * P2 + 2888640921600000 * P1 ^ 2 * A0 ^ 3
    + 36108011520000 * P1 ^ 2 * A0 ^ 2 + 150450048000 * P1 ^ 2 * A0 + 37913412096000 * P1 ^ 2 * B0 ^ 2 - 150450048000 * P1 ^ 2 * B0
    + 358214400 * P1 ^ 2 - 4939575975936000 * P1 * A2 * A0 ^ 2 - 41163133132800 * P1 * A2 * A0 - 85756527360 * P1 * A2
    - 42058611818496000 * P1 * A1 ^ 2 * A0 - 175244215910400 * P1 * A1 ^ 2 + 198045221584896000 * P1 * A1 * P0 * A0 ^ 2
    + 1650376846540800 * P1 * A1 * P0 * A0 + 3438285096960 * P1 * A1 * P0 - 8251884232704000 * P1 * A1 * A0 ^ 2
    - 3264164241408000 * P1 * A1 * A0 * B0 - 62289185587200 * P1 * A1 * A0 - 13600684339200 * P1 * A1 * B0 - 116276394240 * P1 * A1
    - 40946485063680 * P1 * B2 * B0 + 81243025920 * P1 * B2 - 39809082700800 * P1 * B1 ^ 2 + 2271771652792320 * P1 * B1 * P0 * B0
    - 4507483438080 * P1 * B1 * P0 - 1061575538688000 * P1 * B1 * A0 ^ 2 - 8846462822400 * P1 * B1 * A0 - 94657152199680 * P1 * B1 * B0
    + 169381679040 * P1 * B1 - 164074804346880000 * P1 * P0 ^ 2 * A0 ^ 3 - 2050935054336000 * P1 * P0 ^ 2 * A0 ^ 2
    - 8545562726400 * P1 * P0 ^ 2 * A0 - 2572045876592640 * P1 * P0 ^ 2 * B0 ^ 2 + 10206531256320 * P1 * P0 ^ 2 * B0
    - 21994364160 * P1 * P0 ^ 2 + 13672900362240000 * P1 * P0 * A0 ^ 3 + 18423751797964800 * P1 * P0 * A0 ^ 2 * B0
    + 134356191436800 * P1 * P0 * A0 ^ 2 + 153531264983040 * P1 * P0 * A0 * B0 + 407504701440 * P1 * P0 * A0 + 214337156382720 * P1 * P0 * B0 ^ 2
    - 530687469312 * P1 * P0 * B0 + 1198227168 * P1 * P0 - 2888640921600000 * P1 * A0 ^ 4 - 332996106240000 * P1 * A0 ^ 3
    - 767656324915200 * P1 * A0 ^ 2 * B0 - 2338423603200 * P1 * A0 ^ 2 - 906888817336320 * P1 * A0 * B0 ^ 2 - 2798370892800 * P1 * A0 * B0
    - 6549353280 * P1 * A0 - 8244060830208 * P1 * B0 ^ 2 + 19387160352 * P1 * B0 - 27487980 * P1 + 108324034560000 * A4 * A0 ^ 2
    + 902700288000 * A4 * A0 + 1880625600 * A4 + 2527560806400000 * A3 * A1 * A0 + 10531503360000 * A3 * A1 - 3177505013760000 * A3 * P0 * A0 ^ 2
    - 26479208448000 * A3 * P0 * A0 - 55165017600 * A3 * P0 + 132396042240000 * A3 * A0 ^ 2 + 72216023040000 * A3 * A0 * B0
    + 960014592000 * A3 * A0 + 300900096000 * A3 * B0 + 1701518400 * A3 + 3336380264448000 * A2 ^ 2 * A0 + 13901584435200 * A2 ^ 2
    + 6369453232128000 * A2 * A1 ^ 2 - 55404132876288000 * A2 * A1 * P0 * A0 - 230850553651200 * A2 * A1 * P0 + 2308505536512000 * A2 * A1 * A0
    + 584949786624000 * A2 * A1 * B0 + 8458158412800 * A2 * A1 + 808819458048000 * A2 * B1 * A0 + 3370081075200 * A2 * B1
    + 153329060118528000 * A2 * P0 ^ 2 * A0 ^ 2 + 1277742167654400 * A2 * P0 ^ 2 * A0 + 2661962849280 * A2 * P0 ^ 2
    - 12777421676544000 * A2 * P0 * A0 ^ 2 - 13576612331520000 * A2 * P0 * A0 * B0 - 79540791091200 * A2 * P0 * A0
    - 56569218048000 * A2 * P0 * B0 - 109589725440 * A2 * P0 - 18294725836800000 * A2 * A0 ^ 3 + 37512211968000 * A2 * A0 ^ 2
    + 565692180480000 * A2 * A0 * B0 + 143046950400 * A2 * A0 - 6950792217600 * A2 * B0 ^ 2 + 2384633260800 * A2 * B0
    - 1405991520 * A2 - 12132291870720000 * A1 ^ 3 * P0 + 505512161280000 * A1 ^ 3 + 758268241920000 * A1 ^ 2 * B1
    + 118087640875008000 * A1 ^ 2 * P0 ^ 2 * A0 + 492031836979200 * A1 ^ 2 * P0 ^ 2 - 9840636739584000 * A1 ^ 2 * P0 * A0
    - 12132291870720000 * A1 ^ 2 * P0 * B0 - 16930645401600 * A1 ^ 2 * P0 - 45014654361600000 * A1 ^ 2 * A0 ^ 2
    - 170108854272000 * A1 ^ 2 * A0 + 505512161280000 * A1 ^ 2 * B0 - 930282796800 * A1 ^ 2 + 2477009590272000 * A1 * B2 * A0
    + 10320873292800 * A1 * B2 - 9301423767552000 * A1 * B1 * P0 * A0 - 38755932364800 * A1 * B1 * P0 + 387559323648000 * A1 * B1 * A0
    - 36965576793600 * A1 * B1 * B0 + 1688174913600 * A1 * B1 - 495921873420288000 * A1 * P0 ^ 3 * A0 ^ 2 - 4132682278502400 * A1 * P0 ^ 3 * A0
    - 8609754746880 * A1 * P0 ^ 3 + 61990234177536000 * A1 * P0 ^ 2 * A0 ^ 2 + 35472510517248000 * A1 * P0 ^ 2 * A0 * B0
    + 446203319500800 * A1 * P0 ^ 2 * A0 + 147802127155200 * A1 * P0 ^ 2 * B0 + 782961154560 * A1 * P0 ^ 2 - 351162448035840000 * A1 * P0 * A0 ^ 3
    - 6972457024512000 * A1 * P0 * A0 ^ 2 - 2956042543104000 * A1 * P0 * A0 * B0 - 33948933926400 * A1 * P0 * A0
    + 481500333619200 * A1 * P0 * B0 ^ 2 - 14227559539200 * A1 * P0 * B0 - 43911115200 * A1 * P0 + 14631768668160000 * A1 * A0 ^ 3
    + 36828968150016000 * A1 * A0 ^ 2 * B0 + 145697736960000 * A1 * A0 ^ 2 + 368492287564800 * A1 * A0 * B0 + 329885611200 * A1 * A0
    - 20062513900800 * A1 * B0 ^ 2 + 975605873760 * A1 * B0 - 175500180 * A1 + 1421752953600 * B4 * B0 - 2820938400 * B4
    + 16587117792000 * B3 * B1 - 32226400281600 * B3 * P0 * B0 + 63941270400 * B3 * P0 + 682441417728000 * B3 * A0 ^ 2
    + 5687011814400 * B3 * A0 + 1342766678400 * B3 * B0 + 9183721680 * B3 + 11942724810240 * B2 ^ 2 - 177813902730240 * B2 * B1 * P0
    + 7408912613760 * B2 * B1 + 2031400620103680 * B2 * P0 ^ 2 * B0 - 4030556785920 * B2 * P0 ^ 2 - 15610215540326400 * B2 * P0 * A0 ^ 2
    - 130085129502720 * B2 * P0 * A0 - 169283385008640 * B2 * P0 * B0 + 64869045696 * B2 * P0 + 650425647513600 * B2 * A0 ^ 2
    + 1152630916738560 * B2 * A0 * B0 + 3133247624640 * B2 * A0 + 8329366007424 * B2 * B0 - 5234407920 * B2 + 705947733227520 * B1 ^ 2 * P0 ^ 2
    - 58828977768960 * B1 ^ 2 * P0 + 706390056368640 * B1 ^ 2 * A0 + 4168895605056 * B1 ^ 2 - 7694906119004160 * B1 * P0 ^ 3 * B0
    + 15267670871040 * B1 * P0 ^ 3 + 246507950326579200 * B1 * P0 ^ 2 * A0 ^ 2 + 2054232919388160 * B1 * P0 ^ 2 * A0
    + 961863264875520 * B1 * P0 ^ 2 * B0 + 2371193056512 * B1 * P0 ^ 2 - 20542329193881600 * B1 * P0 * A0 ^ 2 - 49366042865879040 * B1 * P0 * A0 * B0
    - 73237578865920 * B1 * P0 * A0 - 245769481310976 * B1 * P0 * B0 + 131000200128 * B1 * P0 + 9815361131520000 * B1 * A0 ^ 3
    + 550657205683200 * B1 * A0 ^ 2 + 2056918452744960 * B1 * A0 * B0 - 3594084480 * B1 * A0 + 1973601623363328 * B1 * B0 ^ 2
    + 1295374913280 * B1 * B0 - 2199809556 * B1 + 634114455109632000 * P0 ^ 4 * A0 ^ 3 + 7926430688870400 * P0 ^ 4 * A0 ^ 2
    + 33026794536960 * P0 ^ 4 * A0 + 16857819554365440 * P0 ^ 4 * B0 ^ 2 - 66896109342720 * P0 ^ 4 * B0 + 112235735808 * P0 ^ 4
    - 105685742518272000 * P0 ^ 3 * A0 ^ 3 - 4428217205430681600 * P0 ^ 3 * A0 ^ 2 * B0 + 7465073467392000 * P0 ^ 3 * A0 ^ 2
    - 36901810045255680 * P0 ^ 3 * A0 * B0 + 67713411317760 * P0 ^ 3 * A0 - 2809636592394240 * P0 ^ 3 * B0 ^ 2 - 65729419370496 * P0 ^ 3 * B0
    + 133831287936 * P0 ^ 3 + 5784599733534720000 * P0 ^ 2 * A0 ^ 4 + 103015354466304000 * P0 ^ 2 * A0 ^ 3 + 553527150678835200 * P0 ^ 2 * A0 ^ 2 * B0
    - 413138697523200 * P0 ^ 2 * A0 ^ 2 + 521915019889213440 * P0 ^ 2 * A0 * B0 ^ 2 + 2541634906890240 * P0 ^ 2 * A0 * B0
    - 5079766763520 * P0 ^ 2 * A0 + 2350248203229696 * P0 ^ 2 * B0 ^ 2 + 283464607104 * P0 ^ 2 * B0 - 7593448752 * P0 ^ 2
    - 482049977794560000 * P0 * A0 ^ 4 - 188512706543616000 * P0 * A0 ^ 3 * B0 - 7843615340544000 * P0 * A0 ^ 3
    - 25420040110080000 * P0 * A0 ^ 2 * B0 - 2070479232000 * P0 * A0 ^ 2 - 43492918324101120 * P0 * A0 * B0 ^ 2
    - 29424351720960 * P0 * A0 * B0 + 80564408640 * P0 * A0 - 15462378508760064 * P0 * B0 ^ 3 - 94060367009280 * P0 * B0 ^ 2
    + 141823548720 * P0 * B0 + 51107742 * P0 - 164171092377600000 * A0 ^ 5 + 6622476779520000 * A0 ^ 4 + 7854696105984000 * A0 ^ 3 * B0
    + 125203097088000 * A0 ^ 3 - 12115230835276800 * A0 ^ 2 * B0 ^ 2 + 466588226361600 * A0 ^ 2 * B0 + 73172754000 * A0 ^ 2
    + 805142208124800 * A0 * B0 ^ 2 - 116508238560 * A0 * B0 - 180475380 * A0 + 644265771198336 * B0 ^ 3 - 219011388624 * B0 ^ 2
    - 610419726 * B0) * hP1 + (-288864092160000 * P2 * A0 ^ 3 - 3610801152000 * P2 * A0 ^ 2 - 15045004800 * P2 * A0
    - 3791341209600 * P2 * B0 ^ 2 + 15045004800 * P2 * B0 - 35821440 * P2 - 2310912737280000 * P1 * A1 * A0 ^ 2
    - 19257606144000 * P1 * A1 * A0 - 40120012800 * P1 * A1 - 19714974289920 * P1 * B1 * B0 + 39117012480 * P1 * B1
    + 1964275826688000 * P1 * P0 * A0 ^ 3 + 24553447833600 * P1 * P0 * A0 ^ 2 + 102306032640 * P1 * P0 * A0 + 31847266160640 * P1 * P0 * B0 ^ 2
    - 126378040320 * P1 * P0 * B0 + 267466752 * P1 * P0 - 81844826112000 * P1 * A0 ^ 3 - 236868555571200 * P1 * A0 ^ 2 * B0
    - 553083033600 * P1 * A0 ^ 2 - 1973904629760 * P1 * A0 * B0 - 346273920 * P1 * A0 - 1326969423360 * P1 * B0 ^ 2
    + 1153450368 * P1 * B0 - 2985120 * P1 + 649944207360000 * A3 * A0 ^ 2 + 5416201728000 * A3 * A0 + 11283753600 * A3
    + 3740789993472000 * A2 * A1 * A0 + 15586624972800 * A2 * A1 - 4650711883776000 * A2 * P0 * A0 ^ 2 - 38755932364800 * A2 * P0 * A0
    - 80741525760 * A2 * P0 + 193779661824000 * A2 * A0 ^ 2 + 180540057600000 * A2 * A0 * B0 + 1256616115200 * A2 * A0
    + 752250240000 * A2 * B0 + 1871670240 * A2 + 1213229187072000 * A1 ^ 3 - 8897014038528000 * A1 ^ 2 * P0 * A0
    - 37070891827200 * A1 ^ 2 * P0 + 370708918272000 * A1 ^ 2 * A0 + 173318455296000 * A1 ^ 2 * B0 + 1200734668800 * A1 ^ 2
    + 454960945152000 * A1 * B1 * A0 + 1895670604800 * A1 * B1 + 25882222657536000 * A1 * P0 ^ 2 * A0 ^ 2 + 215685188812800 * A1 * P0 ^ 2 * A0
    + 449344143360 * A1 * P0 ^ 2 - 2156851888128000 * A1 * P0 * A0 ^ 2 - 1675411734528000 * A1 * P0 * A0 * B0 - 14649536102400 * A1 * P0 * A0
    - 6980882227200 * A1 * P0 * B0 - 23594388480 * A1 * P0 - 1203600384000000 * A1 * A0 ^ 3 + 29889409536000 * A1 * A0 ^ 2
    + 69808822272000 * A1 * A0 * B0 + 173256364800 * A1 * A0 - 2527560806400 * A1 * B0 ^ 2 + 300900096000 * A1 * B0
    + 105971760 * A1 + 5213094163200 * B3 * B0 - 10343440800 * B3 + 14596663656960 * B2 * B1 - 48908301603840 * B2 * P0 * B0
    + 97040280960 * B2 * P0 + 227480472576000 * B2 * A0 ^ 2 + 1895670604800 * B2 * A0 + 2037845900160 * B2 * B0
    - 94031280 * B2 - 45116960394240 * B1 ^ 2 * P0 + 1879873349760 * B1 ^ 2 + 358660878428160 * B1 * P0 ^ 2 * B0
    - 711628727040 * B1 * P0 ^ 2 - 5368539152793600 * B1 * P0 * A0 ^ 2 - 44737826273280 * B1 * P0 * A0 - 29888406535680 * B1 * P0 * B0
    - 33901410816 * B1 * P0 + 223689131366400 * B1 * A0 ^ 2 + 539444665105920 * B1 * A0 * B0 + 793749378240 * B1 * A0
    + 2870361240768 * B1 * B0 - 1811669328 * B1 - 26806587752448000 * P0 ^ 3 * A0 ^ 3 - 335082346905600 * P0 ^ 3 * A0 ^ 2
    - 1396176445440 * P0 ^ 3 * A0 - 734003658178560 * P0 ^ 3 * B0 ^ 2 + 2912712929280 * P0 ^ 3 * B0 - 4828730112 * P0 ^ 3
    + 3350823469056000 * P0 ^ 2 * A0 ^ 3 + 75419525822054400 * P0 ^ 2 * A0 ^ 2 * B0 - 107756622950400 * P0 ^ 2 * A0 ^ 2
    + 628496048517120 * P0 ^ 2 * A0 * B0 - 1072493913600 * P0 ^ 2 * A0 + 91750457272320 * P0 ^ 2 * B0 ^ 2 + 945277651584 * P0 ^ 2 * B0
    - 1994358672 * P0 ^ 2 - 73756631531520000 * P0 * A0 ^ 4 - 1368894836736000 * P0 * A0 ^ 3 - 6284960485171200 * P0 * A0 ^ 2 * B0
    + 3041956684800 * P0 * A0 ^ 2 - 7434567355944960 * P0 * A0 * B0 ^ 2 - 22872419297280 * P0 * A0 * B0 + 46036520640 * P0 * A0
    - 34800299702784 * P0 * B0 ^ 2 + 28982530080 * P0 * B0 + 47164896 * P0 + 3073192980480000 * A0 ^ 4 + 3217223826432000 * A0 ^ 3 * B0
    + 46775636352000 * A0 ^ 3 + 171151974604800 * A0 ^ 2 * B0 + 4776192000 * A0 ^ 2 + 309773639831040 * A0 * B0 ^ 2
    + 29442238560 * A0 * B0 - 287690940 * A0 + 177283114960896 * B0 ^ 3 + 288563192064 * B0 ^ 2 - 732921588 * B0) * hP2
    + (-144432046080000 * P1 * A0 ^ 3 - 1805400576000 * P1 * A0 ^ 2 - 7522502400 * P1 * A0 - 1895670604800 * P1 * B0 ^ 2
    + 7522502400 * P1 * B0 - 17910720 * P1 + 411631331328000 * A2 * A0 ^ 2 + 3430261094400 * A2 * A0 + 7146377280 * A2
    + 808819458048000 * A1 ^ 2 * A0 + 3370081075200 * A1 ^ 2 - 1675411734528000 * A1 * P0 * A0 ^ 2 - 13961764454400 * A1 * P0 * A0
    - 29087009280 * A1 * P0 + 69808822272000 * A1 * A0 ^ 2 + 79437625344000 * A1 * A0 * B0 + 424125849600 * A1 * A0
    + 330990105600 * A1 * B0 + 555232320 * A1 + 3412207088640 * B2 * B0 - 6770252160 * B2 + 3317423558400 * B1 ^ 2
    - 18577571927040 * B1 * P0 * B0 + 36860261760 * B1 * P0 + 88464628224000 * B1 * A0 ^ 2 + 737205235200 * B1 * A0
    + 774065496960 * B1 * B0 + 1502093279232000 * P0 ^ 2 * A0 ^ 3 + 18776165990400 * P0 ^ 2 * A0 ^ 2 + 78234024960 * P0 ^ 2 * A0
    + 33363802644480 * P0 ^ 2 * B0 ^ 2 - 132396042240 * P0 ^ 2 * B0 + 240003648 * P0 ^ 2 - 125174439936000 * P0 * A0 ^ 3
    - 1204563264307200 * P0 * A0 ^ 2 * B0 + 825325977600 * P0 * A0 ^ 2 - 10038027202560 * P0 * A0 * B0 + 13397218560 * P0 * A0
    - 2780316887040 * P0 * B0 ^ 2 - 9879553152 * P0 * B0 + 21492864 * P0 + 240720076800000 * A0 ^ 4 + 6619802112000 * A0 ^ 3
    + 50190136012800 * A0 ^ 2 * B0 - 41911084800 * A0 ^ 2 + 75574068111360 * A0 * B0 ^ 2 + 118354037760 * A0 * B0
    - 326870640 * A0 + 372815218944 * B0 ^ 2 - 608068944 * B0) * hP3 + (144432046080000 * A1 * A0 ^ 2 + 1203600384000 * A1 * A0
    + 2507500800 * A1 + 1232185893120 * B1 * B0 - 2444813280 * B1 - 86659227648000 * P0 * A0 ^ 3 - 1083240345600 * P0 * A0 ^ 2
    - 4513501440 * P0 * A0 - 1516536483840 * P0 * B0 ^ 2 + 6018001920 * P0 * B0 - 12238992 * P0 + 3610801152000 * A0 ^ 3
    + 14804284723200 * A0 ^ 2 * B0 + 15761433600 * A0 ^ 2 + 123369039360 * A0 * B0 - 56717280 * A0 + 63189020160 * B0 ^ 2
    + 6268752 * B0) * hP4 + (7221602304000 * A0 ^ 3 + 90270028800 * A0 ^ 2 + 376125120 * A0 + 94783530240 * B0 ^ 2
    - 376125120 * B0 + 895536) * hP5 + (-3466369105920000 * A1 ^ 3 * P0 + 144432046080000 * A1 ^ 3 + 1011024322560000 * A1 ^ 2 * B1
    - 1036583017434316800 * A1 ^ 2 * P0 ^ 4 + 172763836239052800 * A1 ^ 2 * P0 ^ 3 + 422897030922240000 * A1 ^ 2 * P0 ^ 2 * A0
    - 9035668802764800 * A1 ^ 2 * P0 ^ 2 - 35241419243520000 * A1 ^ 2 * P0 * A0 - 5459531341824000 * A1 ^ 2 * P0 * B0
    + 163930372300800 * A1 ^ 2 * P0 - 37046819819520000 * A1 ^ 2 * A0 ^ 2 + 425472735744000 * A1 ^ 2 * A0 + 227480472576000 * A1 ^ 2 * B0
    - 1159719120000 * A1 ^ 2 - 5307877693440 * A1 * B4 + 406431777669120 * A1 * B3 * P0 - 16934657402880 * A1 * B3
    - 13933937213521920 * A1 * B2 * P0 ^ 2 + 1161161434460160 * A1 * B2 * P0 + 442323141120000 * A1 * B2 * A0 - 22347850129920 * A1 * B2
    + 201201928384020480 * A1 * B1 * P0 ^ 3 - 25150241048002560 * A1 * B1 * P0 ^ 2 + 4428286532812800 * A1 * B1 * P0 * A0
    + 1066377904220160 * A1 * B1 * P0 - 184511938867200 * A1 * B1 * A0 - 1956174091603200 * A1 * B1 * B0 - 11442039588000 * A1 * B1
    + 16492152277381939200 * A1 * P0 ^ 5 * A0 + 68717301155758080 * A1 * P0 ^ 5 - 3435865057787904000 * A1 * P0 ^ 4 * A0
    - 924335053046415360 * A1 * P0 ^ 4 * B0 - 12482106286325760 * A1 * P0 ^ 4 + 7804876678889472000 * A1 * P0 ^ 3 * A0 ^ 2
    + 351362727139737600 * A1 * P0 ^ 3 * A0 + 154055842174402560 * A1 * P0 ^ 3 * B0 + 1022843678330880 * A1 * P0 ^ 3
    - 975609584861184000 * A1 * P0 ^ 2 * A0 ^ 2 - 939143381866905600 * A1 * P0 ^ 2 * A0 * B0 - 18196787154124800 * A1 * P0 ^ 2 * A0
    - 13541587560345600 * A1 * P0 ^ 2 * B0 - 39778132976640 * A1 * P0 ^ 2 + 4778823108648960000 * A1 * P0 * A0 ^ 3
    + 100385688227328000 * A1 * P0 * A0 ^ 2 + 78261948488908800 * A1 * P0 * A0 * B0 + 680912200454400 * A1 * P0 * A0
    + 32477007935554560 * A1 * P0 * B0 ^ 2 + 464672495750400 * A1 * P0 * B0 + 1037200839840 * A1 * P0 - 199117629527040000 * A1 * A0 ^ 3
    - 165040693655040000 * A1 * A0 ^ 2 * B0 - 2726097555456000 * A1 * A0 ^ 2 - 3005796373977600 * A1 * A0 * B0 - 11182931172000 * A1 * A0
    - 1353208663981440 * A1 * B0 ^ 2 - 7075007538480 * A1 * B0 - 13470664950 * A1 - 1769292564480 * B5 * A0 - 7372052352 * B5
    + 99080383610880 * B4 * P0 * A0 + 412834931712 * B4 * P0 - 4128349317120 * B4 * A0 - 4236823801728 * B4 * B0
    - 8795059056 * B4 - 33505977939840 * B3 * B1 - 6029749059747840 * B3 * P0 ^ 2 * A0 - 25123954415616 * B3 * P0 ^ 2
    + 502479088312320 * B3 * P0 * A0 + 300994578630144 * B3 * P0 * B0 + 1496451402432 * B3 * P0 + 657165809664000 * B3 * A0 ^ 2
    - 4991932592640 * B3 * A0 - 12541440776256 * B3 * B0 - 7325036712 * B3 - 21010349203200 * B2 ^ 2 + 1051402106442240 * B2 * B1 * P0
    - 43808421101760 * B2 * B1 + 199600465857085440 * B2 * P0 ^ 3 * A0 + 831668607737856 * B2 * P0 ^ 3 - 24950058232135680 * B2 * P0 ^ 2 * A0
    - 10070333040466944 * B2 * P0 ^ 2 * B0 - 83977756442496 * B2 * P0 ^ 2 - 11080826575257600 * B2 * P0 * A0 ^ 2
    + 947245538211840 * B2 * P0 * A0 + 839194420038912 * B2 * P0 * B0 + 2474163576864 * B2 * P0 + 461701107302400 * B2 * A0 ^ 2
    + 153644102519040 * B2 * A0 * B0 - 10896031288800 * B2 * A0 - 16843033323648 * B2 * B0 - 18726851808 * B2 - 10251281118597120 * B1 ^ 2 * P0 ^ 2
    + 854273426549760 * B1 ^ 2 * P0 - 1907444825556480 * B1 ^ 2 * A0 - 25745049826272 * B1 ^ 2 - 3841520368777297920 * B1 * P0 ^ 4 * A0
    - 16006334869905408 * B1 * P0 ^ 4 + 640253394796216320 * B1 * P0 ^ 3 * A0 + 153813802951581696 * B1 * P0 ^ 3 * B0
    + 2362536361350144 * B1 * P0 ^ 3 - 3657744455616921600 * B1 * P0 ^ 2 * A0 ^ 2 - 70497040971571200 * B1 * P0 ^ 2 * A0
    - 19226725368947712 * B1 * P0 ^ 2 * B0 - 192086898183936 * B1 * P0 ^ 2 + 304812037968076800 * B1 * P0 * A0 ^ 2
    + 226091830668963840 * B1 * P0 * A0 * B0 + 3203056446912000 * B1 * P0 * A0 + 1743162851493504 * B1 * P0 * B0
    + 6464681843760 * B1 * P0 - 19883478343680000 * B1 * A0 ^ 3 - 6598794270297600 * B1 * A0 ^ 2 - 9420492944540160 * B1 * A0 * B0
    - 46841556756960 * B1 * A0 - 1750626527924736 * B1 * B0 ^ 2 - 43431700450320 * B1 * B0 - 66864337218 * B1 - 152389350563040460800 * P0 ^ 6 * A0 ^ 2
    - 1269911254692003840 * P0 ^ 6 * A0 - 2645648447275008 * P0 ^ 6 + 38097337640760115200 * P0 ^ 5 * A0 ^ 2 + 22401257826767339520 * P0 ^ 5 * A0 * B0
    + 273030873540526080 * P0 ^ 5 * A0 + 93338574278197248 * P0 ^ 5 * B0 + 476216527933440 * P0 ^ 5 - 433456284492693504000 * P0 ^ 4 * A0 ^ 3
    - 9386676227071180800 * P0 ^ 4 * A0 ^ 2 - 4666928713909862400 * P0 ^ 4 * A0 * B0 - 46386674547333120 * P0 ^ 4 * A0
    - 640282916706435072 * P0 ^ 4 * B0 ^ 2 - 16904731082932224 * P0 ^ 4 * B0 - 64190666429568 * P0 ^ 4 + 72242714082115584000 * P0 ^ 3 * A0 ^ 3
    + 60613554132556185600 * P0 ^ 3 * A0 ^ 2 * B0 + 1003239641607782400 * P0 ^ 3 * A0 ^ 2 + 894023677263790080 * P0 ^ 3 * A0 * B0
    + 3826040722099200 * P0 ^ 3 * A0 + 106713819451072512 * P0 ^ 3 * B0 ^ 2 + 2249312469626880 * P0 ^ 3 * B0 + 4170478912704 * P0 ^ 3
    - 9374795246960640000 * P0 ^ 2 * A0 ^ 4 - 4671416217581568000 * P0 ^ 2 * A0 ^ 3 - 7576694266569523200 * P0 ^ 2 * A0 ^ 2 * B0
    - 49272747501542400 * P0 ^ 2 * A0 ^ 2 - 2342997305292349440 * P0 ^ 2 * A0 * B0 ^ 2 - 70046124123709440 * P0 ^ 2 * A0 * B0
    - 147087722266560 * P0 ^ 2 * A0 - 16432102487743488 * P0 ^ 2 * B0 ^ 2 - 133852298404608 * P0 ^ 2 * B0 - 118787626440 * P0 ^ 2
    + 781232937246720000 * P0 * A0 ^ 4 + 1878382088884224000 * P0 * A0 ^ 3 * B0 + 134714978979840000 * P0 * A0 ^ 3
    + 339175370551449600 * P0 * A0 ^ 2 * B0 + 1091007150220800 * P0 * A0 ^ 2 + 195249775441029120 * P0 * A0 * B0 ^ 2
    + 2291424441062400 * P0 * A0 * B0 + 2400190213680 * P0 * A0 + 19920464983480320 * P0 * B0 ^ 3 + 880233582332160 * P0 * B0 ^ 2
    + 3295098442944 * P0 * B0 + 1142985864 * P0 + 576885664051200000 * A0 ^ 5 - 4257234858240000 * A0 ^ 4 - 78265920370176000 * A0 ^ 3 * B0
    - 1322290844784000 * A0 ^ 3 - 75471070008499200 * A0 ^ 2 * B0 ^ 2 - 5063496665472000 * A0 ^ 2 * B0 - 8062673545800 * A0 ^ 2
    - 4696629238425600 * A0 * B0 ^ 2 - 24791075326080 * A0 * B0 - 10852486680 * A0 - 830019374311680 * B0 ^ 3 - 15248300427360 * B0 ^ 2
    - 23194382400 * B0) * hA0 + (19411666993152000 * P1 ^ 2 * P0 * A0 ^ 2 + 161763891609600 * P1 ^ 2 * P0 * A0 + 337008107520 * P1 ^ 2 * P0
    - 808819458048000 * P1 ^ 2 * A0 ^ 2 - 6740162150400 * P1 ^ 2 * A0 - 14042004480 * P1 ^ 2 - 2426458374144000 * P1 * A2 * P0 * A0
    - 10110243225600 * P1 * A2 * P0 + 101102432256000 * P1 * A2 * A0 + 421260134400 * P1 * A2 + 95440696049664000 * P1 * A1 * P0 ^ 2 * A0
    + 397669566873600 * P1 * A1 * P0 ^ 2 - 7953391337472000 * P1 * A1 * P0 * A0 - 33139130572800 * P1 * A1 * P0
    - 19546470236160000 * P1 * A1 * A0 ^ 2 + 2808400896000 * P1 * A1 * A0 + 351050112000 * P1 * A1 + 303307296768000 * P1 * B2 * A0
    + 1263780403200 * P1 * B2 - 4569829937971200 * P1 * B1 * P0 * A0 - 19040958074880 * P1 * B1 * P0 + 190409580748800 * P1 * B1 * A0
    + 793373253120 * P1 * B1 - 218704781456179200 * P1 * P0 ^ 3 * A0 ^ 2 - 1822539845468160 * P1 * P0 ^ 3 * A0 - 3796958011392 * P1 * P0 ^ 3
    + 27338097682022400 * P1 * P0 ^ 2 * A0 ^ 2 + 5985263989555200 * P1 * P0 ^ 2 * A0 * B0 + 215941956894720 * P1 * P0 ^ 2 * A0
    + 24938599956480 * P1 * P0 ^ 2 * B0 + 425138402304 * P1 * P0 ^ 2 - 50185321611264000 * P1 * P0 * A0 ^ 3 - 1766403923558400 * P1 * P0 * A0 ^ 2
    - 498771999129600 * P1 * P0 * A0 * B0 - 11116586880000 * P1 * P0 * A0 - 2078216663040 * P1 * P0 * B0 - 19282681152 * P1 * P0
    + 2091055067136000 * P1 * A0 ^ 3 + 2809684736409600 * P1 * A0 ^ 2 * B0 + 36384075417600 * P1 * A0 ^ 2 + 33805122785280 * P1 * A0 * B0
    + 173674281600 * P1 * A0 + 92075429376 * P1 * B0 + 243237528 * P1 + 303307296768000 * A2 ^ 2 * P0 - 12637804032000 * A2 ^ 2
    - 9503628632064000 * A2 * A1 * P0 ^ 2 + 791969052672000 * A2 * A1 * P0 + 2443308779520000 * A2 * A1 * A0 - 6318902016000 * A2 * A1
    - 37913412096000 * A2 * B2 + 358913634508800 * A2 * B1 * P0 - 14954734771200 * A2 * B1 + 27338097682022400 * A2 * P0 ^ 3 * A0
    + 113908740341760 * A2 * P0 ^ 3 - 3417262210252800 * A2 * P0 ^ 2 * A0 - 748157998694400 * A2 * P0 ^ 2 * B0 - 12754152069120 * A2 * P0 ^ 2
    + 6273165201408000 * A2 * P0 * A0 ^ 2 + 194662302105600 * A2 * P0 * A0 + 62346499891200 * A2 * P0 * B0 + 578480434560 * A2 * P0
    - 261381883392000 * A2 * A0 ^ 2 - 351210592051200 * A2 * A0 * B0 - 3458918246400 * A2 * A0 - 2762262881280 * A2 * B0
    - 7297125840 * A2 + 1263780403200000 * A1 ^ 3 + 119543515899494400 * A1 ^ 2 * P0 ^ 3 - 14942939487436800 * A1 ^ 2 * P0 ^ 2
    - 33893386813440000 * A1 ^ 2 * P0 * A0 + 481400033587200 * A1 ^ 2 * P0 + 1412224450560000 * A1 ^ 2 * A0 + 126378040320000 * A1 ^ 2 * B0
    - 3014015961600 * A1 ^ 2 - 45496094515200 * A1 * B3 + 1056520417075200 * A1 * B2 * P0 - 44021684044800 * A1 * B2
    - 12122181627494400 * A1 * B1 * P0 ^ 2 + 1010181802291200 * A1 * B1 * P0 + 828197424230400 * A1 * B1 * A0 - 17594631613440 * A1 * B1
    - 505026869605171200 * A1 * P0 ^ 4 * A0 - 2104278623354880 * A1 * P0 ^ 4 + 84171144934195200 * A1 * P0 ^ 3 * A0
    + 17066090564812800 * A1 * P0 ^ 3 * B0 + 316851813089280 * A1 * P0 ^ 3 - 317837160603648000 * A1 * P0 ^ 2 * A0 ^ 2
    - 7909339563417600 * A1 * P0 ^ 2 * A0 - 2133261320601600 * A1 * P0 ^ 2 * B0 - 23204913903360 * A1 * P0 ^ 2 + 26486430050304000 * A1 * P0 * A0 ^ 2
    + 43578999823564800 * A1 * P0 * A0 * B0 + 280384440883200 * A1 * P0 * A0 + 270465054289920 * A1 * P0 * B0 + 532073759040 * A1 * P0
    - 1063180339200000 * A1 * A0 ^ 3 - 565090380288000 * A1 * A0 ^ 2 - 1815791659315200 * A1 * A0 * B0 - 2573143588800 * A1 * A0
    - 1014626096709120 * A1 * B0 ^ 2 - 4774030773120 * A1 * B0 - 2532625560 * A1 - 5307877693440 * B4 * A0 - 22116157056 * B4
    + 163785940254720 * B3 * P0 * A0 + 682441417728 * B3 * P0 - 6824414177280 * B3 * A0 - 1026821577600 * B3 * B0
    - 26397714672 * B3 - 32953074013440 * B2 * B1 - 6209711389163520 * B2 * P0 ^ 2 * A0 - 25873797454848 * B2 * P0 ^ 2
    + 517475949096960 * B2 * P0 * A0 + 37850223075840 * B2 * P0 * B0 + 2081050138944 * B2 * P0 - 720354829824000 * B2 * A0 ^ 2
    - 16783705854720 * B2 * A0 - 1577092628160 * B2 * B0 - 54296795448 * B2 + 239296819345920 * B1 ^ 2 * P0 - 9970700806080 * B1 ^ 2
    + 42349786823393280 * B1 * P0 ^ 3 * A0 + 176457445097472 * B1 * P0 ^ 3 - 5293723352924160 * B1 * P0 ^ 2 * A0
    - 409591228677120 * B1 * P0 ^ 2 * B0 - 21244499627904 * B1 * P0 ^ 2 + 52170540084633600 * B1 * P0 * A0 ^ 2 + 655326307077120 * B1 * P0 * A0
    + 34132602389760 * B1 * P0 * B0 + 1757064318912 * B1 * P0 - 2173772503526400 * B1 * A0 ^ 2 - 2908980263589120 * B1 * A0 * B0
    - 15406481936160 * B1 * A0 - 12831846981408 * B1 * B0 - 25043664240 * B1 + 406350895723315200 * P0 ^ 5 * A0 ^ 2
    + 3386257464360960 * P0 ^ 5 * A0 + 7054703050752 * P0 ^ 5 - 84656436609024000 * P0 ^ 4 * A0 ^ 2 - 71418758145638400 * P0 ^ 4 * A0 * B0
    - 563766419865600 * P0 ^ 4 * A0 - 297578158940160 * P0 ^ 4 * B0 - 879296947200 * P0 ^ 4 + 8701087153618944000 * P0 ^ 3 * A0 ^ 3
    + 115818292470988800 * P0 ^ 3 * A0 ^ 2 + 11903126357606400 * P0 ^ 3 * A0 * B0 + 488353500472320 * P0 ^ 3 * A0
    - 244162373898240 * P0 ^ 3 * B0 ^ 2 + 50565258132480 * P0 ^ 3 * B0 + 652529719296 * P0 ^ 3 - 1087635894202368000 * P0 ^ 2 * A0 ^ 3
    - 1035630247370342400 * P0 ^ 2 * A0 ^ 2 * B0 - 11834572718592000 * P0 ^ 2 * A0 ^ 2 - 9374197458769920 * P0 ^ 2 * A0 * B0
    - 40497654360960 * P0 ^ 2 * A0 + 30520296737280 * P0 ^ 2 * B0 ^ 2 - 21200576572224 * P0 ^ 2 * B0 - 41836108536 * P0 ^ 2
    - 823439190712320000 * P0 * A0 ^ 4 + 31594175746560000 * P0 * A0 ^ 3 + 86302520614195200 * P0 * A0 ^ 2 * B0
    + 315590826758400 * P0 * A0 ^ 2 + 29485134209018880 * P0 * A0 * B0 ^ 2 + 622848320881920 * P0 * A0 * B0 + 821203526880 * P0 * A0
    + 121583046840192 * P0 * B0 ^ 2 + 1101940032816 * P0 * B0 + 471317280 * P0 + 34309966279680000 * A0 ^ 4 + 51033659281920000 * A0 ^ 3 * B0
    - 158843409408000 * A0 ^ 3 - 1160048438438400 * A0 ^ 2 * B0 - 2043130557600 * A0 ^ 2 - 1228547258709120 * A0 * B0 ^ 2
    - 7665147851760 * A0 * B0 - 3234729930 * A0 + 29547185826816 * B0 ^ 3 - 5277160808640 * B0 ^ 2 - 7827842862 * B0) * hA1
    + (202204864512000 * P2 * A1 * A0 + 842520268800 * P2 * A1 - 808819458048000 * P2 * P0 * A0 ^ 2 - 6740162150400 * P2 * P0 * A0
    - 14042004480 * P2 * P0 + 33700810752000 * P2 * A0 ^ 2 + 14443204608000 * P2 * A0 * B0 + 252182937600 * P2 * A0
    + 60180019200 * P2 * B0 + 465678720 * P2 + 404409729024000 * P1 * A1 ^ 2 - 1617638916096000 * P1 * A1 * P0 * A0
    - 6740162150400 * P1 * A1 * P0 + 67401621504000 * P1 * A1 * A0 + 28886409216000 * P1 * A1 * B0 + 223525785600 * P1 * A1
    - 25275608064000 * A3 * A1 + 101102432256000 * A3 * P0 * A0 + 421260134400 * A3 * P0 - 4212601344000 * A3 * A0
    - 1805400576000 * A3 * B0 - 13970361600 * A3 - 37913412096000 * A2 ^ 2 + 505512161280000 * A2 * A1 * P0 - 21063006720000 * A2 * A1
    - 12637804032000 * A2 * B1 - 2386017401241600 * A2 * P0 ^ 2 * A0 - 9941739171840 * A2 * P0 ^ 2 + 198834783436800 * A2 * P0 * A0
    + 57772818432000 * A2 * P0 * B0 + 713849656320 * A2 * P0 + 487458155520000 * A2 * A0 ^ 2 - 80240025600 * A2 * A0
    - 2407200768000 * A2 * B0 - 4020956640 * A2 - 970583349657600 * A1 ^ 2 * P0 ^ 2 + 80881945804800 * A1 ^ 2 * P0
    + 758268241920000 * A1 ^ 2 * A0 + 1474410470400 * A1 ^ 2 - 32858290483200 * A1 * B2 + 111212675481600 * A1 * B1 * P0
    - 4633861478400 * A1 * B1 + 8249958472089600 * A1 * P0 ^ 3 * A0 + 34374826967040 * A1 * P0 ^ 3 - 1031244809011200 * A1 * P0 ^ 2 * A0
    - 433296138240000 * A1 * P0 ^ 2 * B0 - 3437138810880 * A1 * P0 ^ 2 + 4159642927104000 * A1 * P0 * A0 ^ 2 + 77632224768000 * A1 * P0 * A0
    + 36108011520000 * A1 * P0 * B0 + 179608700160 * A1 * P0 - 173318455296000 * A1 * A0 ^ 2 - 526454807961600 * A1 * A0 * B0
    - 996552460800 * A1 * A0 - 2945811939840 * A1 * B0 + 349259040 * A1 - 15165364838400 * B3 * A0 - 63189020160 * B3
    + 146598526771200 * B2 * P0 * A0 + 610827194880 * B2 * P0 - 6108271948800 * B2 * A0 - 695079221760 * B2 * B0
    - 24072007680 * B2 + 552903926400 * B1 ^ 2 - 616724836761600 * B1 * P0 ^ 2 * A0 - 2569686819840 * B1 * P0 ^ 2
    + 51393736396800 * B1 * P0 * A0 - 4739176512000 * B1 * P0 * B0 + 223543696320 * B1 * P0 - 414098712115200 * B1 * A0 ^ 2
    - 4521525442560 * B1 * A0 + 197465688000 * B1 * B0 - 12042272592 * B1 - 13172202602496000 * P0 ^ 4 * A0 ^ 2
    - 109768355020800 * P0 ^ 4 * A0 - 228684072960 * P0 ^ 4 + 2195367100416000 * P0 ^ 3 * A0 ^ 2 + 2253139918848000 * P0 ^ 3 * A0 * B0
    + 13824210124800 * P0 ^ 3 * A0 + 9388082995200 * P0 ^ 3 * B0 + 19486863360 * P0 ^ 3 - 137239330185216000 * P0 ^ 2 * A0 ^ 3
    - 1852702071091200 * P0 ^ 2 * A0 ^ 2 - 281642489856000 * P0 ^ 2 * A0 * B0 - 7732487681280 * P0 ^ 2 * A0 + 10236621265920 * P0 ^ 2 * B0 ^ 2
    - 1214131887360 * P0 ^ 2 * B0 - 9941046624 * P0 ^ 2 + 11436610848768000 * P0 * A0 ^ 3 + 14362322662195200 * P0 * A0 ^ 2 * B0
    + 118272364876800 * P0 * A0 ^ 2 + 131421125928960 * P0 * A0 * B0 + 366662289600 * P0 * A0 - 853051772160 * P0 * B0 ^ 2
    + 301627271232 * P0 * B0 + 298362744 * P0 + 4104277309440000 * A0 ^ 4 - 169858104192000 * A0 ^ 3 - 598430110924800 * A0 ^ 2 * B0
    - 1403095953600 * A0 ^ 2 - 325770993434880 * A0 * B0 ^ 2 - 3857163105600 * A0 * B0 - 2617203960 * A0 - 1339607227392 * B0 ^ 2
    - 5752624752 * B0) * hA2 + (-12637804032000 * A3 * A0 - 52657516800 * A3 - 37913412096000 * A2 * A1 + 60661459353600 * A2 * P0 * A0
    + 252756080640 * A2 * P0 - 2527560806400 * A2 * A0 - 2708100864000 * A2 * B0 - 5158287360 * A2 + 60661459353600 * A1 ^ 2 * P0
    - 2527560806400 * A1 ^ 2 - 6318902016000 * A1 * B1 - 363968756121600 * A1 * P0 ^ 2 * A0 - 1516536483840 * A1 * P0 ^ 2
    + 30330729676800 * A1 * P0 * A0 + 19498326220800 * A1 * P0 * B0 + 87690885120 * A1 * P0 + 54162017280000 * A1 * A0 ^ 2
    - 180540057600 * A1 * A0 - 812430259200 * A1 * B0 - 80598240 * A1 - 3791341209600 * B2 * A0 - 15797255040 * B2
    + 25275608064000 * B1 * P0 * A0 + 105315033600 * B1 * P0 - 1053150336000 * B1 * A0 + 205364315520 * B1 * B0
    - 4795595280 * B1 + 519955365888000 * P0 ^ 3 * A0 ^ 2 + 4332961382400 * P0 ^ 3 * A0 + 9027002880 * P0 ^ 3 - 64994420736000 * P0 ^ 2 * A0 ^ 2
    - 95325150412800 * P0 ^ 2 * A0 * B0 - 352482969600 * P0 ^ 2 * A0 - 397188126720 * P0 ^ 2 * B0 - 340303680 * P0 ^ 2
    + 1819843780608000 * P0 * A0 ^ 3 + 25456148121600 * P0 * A0 ^ 2 + 7943762534400 * P0 * A0 * B0 + 101589603840 * P0 * A0
    - 379134120960 * P0 * B0 ^ 2 + 34603511040 * P0 * B0 + 111494232 * P0 - 75826824192000 * A0 ^ 3 - 136668823603200 * A0 ^ 2 * B0
    - 714279513600 * A0 ^ 2 - 1304401916160 * A0 * B0 - 1674652320 * A0 + 15797255040 * B0 ^ 2 - 3124972872 * B0) * hA3
    + (-7582682419200 * A2 * A0 - 31594510080 * A2 - 7582682419200 * A1 ^ 2 + 20220486451200 * A1 * P0 * A0 + 84252026880 * A1 * P0
    - 842520268800 * A1 * A0 - 1083240345600 * A1 * B0 - 1361214720 * A1 - 1263780403200 * B1 * A0 - 5265751680 * B1
    - 28886409216000 * P0 ^ 2 * A0 ^ 2 - 240720076800 * P0 ^ 2 * A0 - 501500160 * P0 ^ 2 + 2407200768000 * P0 * A0 ^ 2
    + 3610801152000 * P0 * A0 * B0 + 12895718400 * P0 * A0 + 15045004800 * P0 * B0 + 11940480 * P0 - 6018001920000 * A0 ^ 3
    - 125375040000 * A0 ^ 2 - 150450048000 * A0 * B0 - 432842400 * A0 + 15797255040 * B0 ^ 2 - 689562720 * B0) * hA4
    + (-2527560806400 * A1 * A0 - 10531503360 * A1 + 1444320460800 * P0 * A0 ^ 2 + 12036003840 * P0 * A0 + 25075008 * P0
    - 60180019200 * A0 ^ 2 - 180540057600 * A0 * B0 - 143285760 * A0 - 752250240 * B0 + 447768) * hA5 + (-180540057600 * A0 ^ 2
    - 1504500480 * A0 - 3134376) * hA6 + (314049430195200 * B1 ^ 2 * P0 - 13085392924800 * B1 ^ 2 + 57871032223334400 * B1 * P0 ^ 5
    - 12056465046528000 * B1 * P0 ^ 4 + 304277880117657600 * B1 * P0 ^ 3 * A0 + 2272529921034240 * B1 * P0 ^ 3 - 38034735014707200 * B1 * P0 ^ 2 * A0
    - 20853134921041920 * B1 * P0 ^ 2 * B0 - 158965520716800 * B1 * P0 ^ 2 + 46267000561152000 * B1 * P0 * A0 ^ 2
    + 1970338963622400 * B1 * P0 * A0 + 1737761243420160 * B1 * P0 * B0 + 4830700291200 * B1 * P0 - 1927791690048000 * B1 * A0 ^ 2
    - 1902937342118400 * B1 * A0 * B0 - 34300103443200 * B1 * A0 - 44132264830080 * B1 * B0 - 44884264320 * B1 - 943095042647654400 * P0 ^ 6 * B0
    + 1871220322713600 * P0 ^ 6 + 51438144436568064000 * P0 ^ 5 * A0 ^ 2 + 428651203638067200 * P0 ^ 5 * A0 + 235773760661913600 * P0 ^ 5 * B0
    + 425218260234240 * P0 ^ 5 - 10716280090951680000 * P0 ^ 4 * A0 ^ 2 - 10064958001872076800 * P0 ^ 4 * A0 * B0
    - 69332179325644800 * P0 ^ 4 * A0 - 66497091743416320 * P0 ^ 4 * B0 - 54107855262720 * P0 ^ 4 + 40216814366883840000 * P0 ^ 3 * A0 ^ 3
    + 1395733520498688000 * P0 ^ 3 * A0 ^ 2 + 1677493000312012800 * P0 ^ 3 * A0 * B0 + 6208127794944000 * P0 ^ 3 * A0
    + 449392223183339520 * P0 ^ 3 * B0 ^ 2 + 6570683180328960 * P0 ^ 3 * B0 + 3606860793600 * P0 ^ 3 - 5027101795860480000 * P0 ^ 2 * A0 ^ 3
    - 4988289294277632000 * P0 ^ 2 * A0 ^ 2 * B0 - 90150678926208000 * P0 ^ 2 * A0 ^ 2 - 146412389971814400 * P0 ^ 2 * A0 * B0
    - 281404993708800 * P0 ^ 2 * A0 - 56174027897917440 * P0 ^ 2 * B0 ^ 2 - 343175054987520 * P0 ^ 2 * B0 - 107598650400 * P0 ^ 2
    + 2153481807052800000 * P0 * A0 ^ 4 + 245353938278400000 * P0 * A0 ^ 3 + 415690774523136000 * P0 * A0 ^ 2 * B0
    + 2793013796448000 * P0 * A0 ^ 2 + 146360936055398400 * P0 * A0 * B0 ^ 2 + 5795606659046400 * P0 * A0 * B0 + 5917164566400 * P0 * A0
    + 2950421729310720 * P0 * B0 ^ 2 + 8354115040320 * P0 * B0 + 1068672960 * P0 - 89728408627200000 * A0 ^ 4 - 83775100227840000 * A0 ^ 3 * B0
    - 4238455468320000 * A0 ^ 3 - 9707413222080000 * A0 ^ 2 * B0 - 32910948000000 * A0 ^ 2 - 6098372335641600 * A0 * B0 ^ 2
    - 82668540124800 * A0 * B0 - 43284240000 * A0 - 860539671048960 * B0 ^ 3 - 52795742781600 * B0 ^ 2 - 68078646720 * B0) * hB0
    + (-2456789103820800 * P1 * P0 ^ 3 * B0 + 4874581555200 * P1 * P0 ^ 3 + 307098637977600 * P1 * P0 ^ 2 * B0 - 609322694400 * P1 * P0 ^ 2
    - 3207474663321600 * P1 * P0 * A0 * B0 + 6364037030400 * P1 * P0 * A0 - 26160254346240 * P1 * P0 * B0 + 51905266560 * P1 * P0
    + 133644777638400 * P1 * A0 * B0 - 265168209600 * P1 * A0 + 130232570549760 * P1 * B0 ^ 2 + 217776444480 * P1 * B0
    - 944790480 * P1 + 23397991464960000 * A1 * P0 ^ 3 * A0 + 97491631104000 * A1 * P0 ^ 3 - 2924748933120000 * A1 * P0 ^ 2 * A0
    - 12186453888000 * A1 * P0 ^ 2 + 30547377745920000 * A1 * P0 * A0 ^ 2 + 376426020096000 * A1 * P0 * A0 + 1038105331200 * A1 * P0
    - 1272807406080000 * A1 * A0 ^ 2 - 1240310195712000 * A1 * A0 * B0 - 9838358496000 * A1 * A0 - 5167959148800 * A1 * B0
    - 18895809600 * A1 + 204732425318400 * B2 * P0 ^ 3 - 25591553164800 * B2 * P0 ^ 2 + 267289555276800 * B2 * P0 * A0
    + 2180021195520 * B2 * P0 - 11137064803200 * B2 * A0 - 10852714212480 * B2 * B0 - 39681200160 * B2 - 16200085043520 * B1 ^ 2
    - 4435869215232000 * B1 * P0 ^ 4 + 739311535872000 * B1 * P0 ^ 3 - 17004165325056000 * B1 * P0 ^ 2 * A0 - 117057659846400 * B1 * P0 ^ 2
    + 1417013777088000 * B1 * P0 * A0 + 878453758264320 * B1 * P0 * B0 + 5444787237120 * B1 * P0 - 56080255392000 * B1 * A0 ^ 2
    - 29988455817600 * B1 * A0 - 36602239927680 * B1 * B0 - 64724864400 * B1 + 5030568164966400 * P0 ^ 5 * B0 - 9981286041600 * P0 ^ 5
    - 1877298848538624000 * P0 ^ 4 * A0 ^ 2 - 15644157071155200 * P0 ^ 4 * A0 - 1048035034368000 * P0 ^ 4 * B0 - 30512559306240 * P0 ^ 4
    + 312883141423104000 * P0 ^ 3 * A0 ^ 2 + 235364295811276800 * P0 ^ 3 * A0 * B0 + 2140366861440000 * P0 ^ 3 * A0
    + 1068020818744320 * P0 ^ 3 * B0 + 3312910056960 * P0 ^ 3 + 112440347873280000 * P0 ^ 2 * A0 ^ 3 - 18149691990528000 * P0 ^ 2 * A0 ^ 2
    - 29420536976409600 * P0 ^ 2 * A0 * B0 - 98729620070400 * P0 ^ 2 * A0 - 7289611743697920 * P0 ^ 2 * B0 ^ 2 - 97297550542080 * P0 ^ 2 * B0
    - 109618084080 * P0 ^ 2 - 9370028989440000 * P0 * A0 ^ 3 - 6075624288384000 * P0 * A0 ^ 2 * B0 + 438129346032000 * P0 * A0 ^ 2
    + 1175225504947200 * P0 * A0 * B0 + 1706846839200 * P0 * A0 + 607467645308160 * P0 * B0 ^ 2 + 2667479351040 * P0 * B0
    + 1068672960 * P0 + 3385126080000000 * A0 ^ 4 + 251627705280000 * A0 ^ 3 + 253151012016000 * A0 ^ 2 * B0 - 3367887012000 * A0 ^ 2
    - 22748047257600 * A0 * B0 ^ 2 - 14825911917600 * A0 * B0 - 6500098800 * A0 - 12750359474160 * B0 ^ 2 - 16580849040 * B0) * hB1
    + (-5687011814400 * P2 * P0 * B0 + 11283753600 * P2 * P0 + 236958825600 * P2 * B0 - 470156400 * P2 - 11374023628800 * P1 * B1 * P0
    + 473917651200 * P1 * B1 + 54162017280000 * A2 * P0 * A0 + 225675072000 * A2 * P0 - 2256750720000 * A2 * A0
    - 9403128000 * A2 + 54162017280000 * A1 ^ 2 * P0 - 2256750720000 * A1 ^ 2 + 473917651200 * B3 * P0 - 19746568800 * B3
    - 14217529536000 * B2 * P0 ^ 2 + 1184794128000 * B2 * P0 - 7345723593600 * B2 * A0 - 55290392640 * B2 + 53078776934400 * B1 * P0 ^ 3
    - 6634847116800 * B1 * P0 ^ 2 + 308994308582400 * B1 * P0 * A0 + 1563928248960 * B1 * P0 - 12874762857600 * B1 * A0
    - 17163717600960 * B1 * B0 - 23429460600 * B1 - 165735772876800 * P0 ^ 4 * B0 + 328840819200 * P0 ^ 4 + 48052541730816000 * P0 ^ 3 * A0 ^ 2
    + 400437847756800 * P0 ^ 3 * A0 + 27622628812800 * P0 ^ 3 * B0 + 779438712960 * P0 ^ 3 - 6006567716352000 * P0 ^ 2 * A0 ^ 2
    - 5864121610905600 * P0 ^ 2 * A0 * B0 - 38419569043200 * P0 ^ 2 * A0 - 26160254346240 * P0 ^ 2 * B0 - 52375422960 * P0 ^ 2
    - 4748203514880000 * P0 * A0 ^ 3 + 190921110912000 * P0 * A0 ^ 2 + 488676800908800 * P0 * A0 * B0 + 868714696800 * P0 * A0
    + 175633881534720 * P0 * B0 ^ 2 + 1387149442560 * P0 * B0 + 557844300 * P0 + 197841813120000 * A0 ^ 3 + 299357983008000 * A0 ^ 2 * B0
    - 1596964572000 * A0 ^ 2 - 7686116827200 * A0 * B0 - 3412365300 * A0 - 7318078397280 * B0 ^ 2 - 8682221520 * B0) * hB2
    + (-39493137600 * B3 + 284350590720 * B2 * P0 - 11847941280 * B2 - 2085237665280 * B1 * P0 ^ 2 + 173769805440 * B1 * P0
    - 2890897672320 * B1 * A0 - 15665611248 * B1 + 7149386280960 * P0 ^ 3 * B0 - 14185290240 * P0 ^ 3 - 795098413670400 * P0 ^ 2 * A0 ^ 2
    - 6625820113920 * P0 ^ 2 * A0 - 893673285120 * P0 ^ 2 * B0 - 12030630624 * P0 ^ 2 + 66258201139200 * P0 * A0 ^ 2
    + 85088529146880 * P0 * A0 * B0 + 383325229440 * P0 * A0 + 391771924992 * P0 * B0 + 372990744 * P0 + 26780108544000 * A0 ^ 3
    - 1045627833600 * A0 ^ 2 - 3545355381120 * A0 * B0 - 3073927320 * A0 - 2110513273344 * B0 ^ 2 - 6914433456 * B0) * hB3
    + (-23695882560 * B2 + 94783530240 * B1 * P0 - 3949313760 * B1 - 324972103680 * P0 ^ 2 * B0 + 644785920 * P0 ^ 2
    + 11915643801600 * P0 * A0 ^ 2 + 99297031680 * P0 * A0 + 27081008640 * P0 * B0 + 153136656 * P0 - 496485158400 * A0 ^ 2
    - 907213789440 * A0 * B0 - 2337348960 * A0 - 4344245136 * B0) * hB4 + (-7898627520 * B1 + 13540504320 * P0 * B0
    - 26866080 * P0 - 90270028800 * A0 ^ 2 - 752250240 * A0 - 564187680 * B0 - 447768) * hB5 + (-1128375360 * B0
    + 2238840) * hB6 + (-130599) * hD7 + (-324) * hE7 + (-38918684094574362624000 * P0 ^ 8 + 486483551182179532800 * P0 ^ 7 * A0
    + 486483551182179532800 * P0 ^ 7 * B0 - 155674736378297450496000 * P0 ^ 7 * W + 3891868409457436262400 * P0 ^ 7 * V
    - 58163741720507488665600 * P0 ^ 7 + 5817532466220230246400 * P0 ^ 6 * A0 + 5817532466220230246400 * P0 ^ 6 * B0
    - 155674736378297450496000 * P0 ^ 6 * W ^ 2 - 367132919958818154086400 * P0 ^ 6 * W + 46540259729761841971200 * P0 ^ 6 * V
    - 4053016085786533232640 * P0 ^ 6 + 11918847003963398553600 * P0 ^ 5 * A0 * W + 4121934588870675333120 * P0 ^ 5 * A0
    + 11918847003963398553600 * P0 ^ 5 * B0 * W + 4121934588870675333120 * P0 ^ 5 * B0 - 771887234542391525376000 * P0 ^ 5 * W ^ 2
    + 95350776031707188428800 * P0 ^ 5 * W * V - 47857819347546911539200 * P0 ^ 5 * W + 32975476710965402664960 * P0 ^ 5 * V
    + 164896044960890880000 * P0 ^ 5 - 248309312582570803200 * P0 ^ 4 * A0 ^ 2 - 248309312582570803200 * P0 ^ 4 * A0 * B0
    + 18800562238394646528000 * P0 ^ 4 * A0 * W - 3972949001321132851200 * P0 ^ 4 * A0 * V - 73032150759579648000 * P0 ^ 4 * A0
    - 248309312582570803200 * P0 ^ 4 * B0 ^ 2 + 18800562238394646528000 * P0 ^ 4 * B0 * W - 1986474500660566425600 * P0 ^ 4 * B0 * V
    - 73032150759579648000 * P0 ^ 4 * B0 - 540537279091310592000000 * P0 ^ 4 * W ^ 3 - 196620435269464227840000 * P0 ^ 4 * W ^ 2
    + 150404497907157172224000 * P0 ^ 4 * W * V + 2113484673828003840000 * P0 ^ 4 * W - 15891796005284531404800 * P0 ^ 4 * V ^ 2
    - 584257206076637184000 * P0 ^ 4 * V + 30065335792128000 * P0 ^ 4 - 82769770860856934400 * P0 ^ 3 * A0 ^ 2 - 82769770860856934400 * P0 ^ 3 * A0 * B0
    + 21283655364220354560000 * P0 ^ 3 * A0 * W ^ 2 + 330383539150479360000 * P0 ^ 3 * A0 * W - 1324316333773710950400 * P0 ^ 3 * A0 * V
    + 5825183453442662400 * P0 ^ 3 * A0 - 82769770860856934400 * P0 ^ 3 * B0 ^ 2 + 21283655364220354560000 * P0 ^ 3 * B0 * W ^ 2
    + 330383539150479360000 * P0 ^ 3 * B0 * W - 662158166886855475200 * P0 ^ 3 * B0 * V + 5825183453442662400 * P0 ^ 3 * B0
    - 342340276757830041600000 * P0 ^ 3 * W ^ 3 + 170269242913762836480000 * P0 ^ 3 * W ^ 2 * V + 8538397645170032640000 * P0 ^ 3 * W ^ 2
    + 2643068313203834880000 * P0 ^ 3 * W * V - 38345624993894400000 * P0 ^ 3 * W - 5297265335094843801600 * P0 ^ 3 * V ^ 2
    + 46601467627541299200 * P0 ^ 3 * V - 314141686164633600 * P0 ^ 3 - 248309312582570803200 * P0 ^ 2 * A0 ^ 2 * W
    + 3547275894036725760 * P0 ^ 2 * A0 ^ 2 - 248309312582570803200 * P0 ^ 2 * A0 * B0 * W + 3547275894036725760 * P0 ^ 2 * A0 * B0
    + 2730011349822382080000 * P0 ^ 2 * A0 * W ^ 2 - 3972949001321132851200 * P0 ^ 2 * A0 * W * V + 2782177171793510400 * P0 ^ 2 * A0 * W
    + 56756414304587612160 * P0 ^ 2 * A0 * V - 326622907804677120 * P0 ^ 2 * A0 - 248309312582570803200 * P0 ^ 2 * B0 ^ 2 * W
    + 3547275894036725760 * P0 ^ 2 * B0 ^ 2 + 2730011349822382080000 * P0 ^ 2 * B0 * W ^ 2 - 1986474500660566425600 * P0 ^ 2 * B0 * W * V
    + 2782177171793510400 * P0 ^ 2 * B0 * W + 28378207152293806080 * P0 ^ 2 * B0 * V - 326622907804677120 * P0 ^ 2 * B0
    - 216214911636524236800000 * P0 ^ 2 * W ^ 4 + 12516011998007132160000 * P0 ^ 2 * W ^ 3 + 21840090798579056640000 * P0 ^ 2 * W ^ 2 * V
    - 262467424219133952000 * P0 ^ 2 * W ^ 2 - 15891796005284531404800 * P0 ^ 2 * W * V ^ 2 + 22257417374348083200 * P0 ^ 2 * W * V
    - 2331985733883187200 * P0 ^ 2 * W + 227025657218350448640 * P0 ^ 2 * V ^ 2 - 2612983262437416960 * P0 ^ 2 * V
    - 2581429446086400 * P0 ^ 2 + 852041758861762560 * P0 * A0 ^ 3 + 852041758861762560 * P0 * A0 ^ 2 * B0 + 5912126490061209600 * P0 * A0 ^ 2 * W
    + 20449002212682301440 * P0 * A0 ^ 2 * V - 138142824849469440 * P0 * A0 ^ 2 + 852041758861762560 * P0 * A0 * B0 ^ 2
    + 5912126490061209600 * P0 * A0 * B0 * W + 13632668141788200960 * P0 * A0 * B0 * V - 138142824849469440 * P0 * A0 * B0
    + 3593645513566617600000 * P0 * A0 * W ^ 3 - 91290188449474560000 * P0 * A0 * W ^ 2 + 94594023840979353600 * P0 * A0 * W * V
    - 1822353648488755200 * P0 * A0 * W + 163592017701458411520 * P0 * A0 * V ^ 2 - 2210285197591511040 * P0 * A0 * V
    - 3222987567770880 * P0 * A0 + 852041758861762560 * P0 * B0 ^ 3 + 5912126490061209600 * P0 * B0 ^ 2 * W + 6816334070894100480 * P0 * B0 ^ 2 * V
    - 138142824849469440 * P0 * B0 ^ 2 + 3593645513566617600000 * P0 * B0 * W ^ 3 - 91290188449474560000 * P0 * B0 * W ^ 2
    + 47297011920489676800 * P0 * B0 * W * V - 1822353648488755200 * P0 * B0 * W + 54530672567152803840 * P0 * B0 * V ^ 2
    - 1105142598795755520 * P0 * B0 * V - 3222987567770880 * P0 * B0 + 1930490282468966400000 * P0 * W ^ 4 + 28749164108532940800000 * P0 * W ^ 3 * V
    - 592513837309255680000 * P0 * W ^ 3 - 730321507595796480000 * P0 * W ^ 2 * V - 5628625159772160000 * P0 * W ^ 2
    + 378376095363917414400 * P0 * W * V ^ 2 - 14578829187910041600 * P0 * W * V - 11015741884492800 * P0 * W + 436245380537222430720 * P0 * V ^ 3
    - 8841140790366044160 * P0 * V ^ 2 - 25783900542167040 * P0 * V - 2738190873600 * P0 - 35501739952573440 * A0 ^ 3
    - 35501739952573440 * A0 ^ 2 * B0 - 14780316225153024000 * A0 ^ 2 * W ^ 2 - 492677207505100800 * A0 ^ 2 * W
    - 852041758861762560 * A0 ^ 2 * V - 1428924907388160 * A0 ^ 2 - 35501739952573440 * A0 * B0 ^ 2 - 14780316225153024000 * A0 * B0 * W ^ 2
    - 492677207505100800 * A0 * B0 * W - 568027839241175040 * A0 * B0 * V - 1428924907388160 * A0 * B0 - 149735229731942400000 * A0 * W ^ 3
    - 236485059602448384000 * A0 * W ^ 2 * V - 2387483386509312000 * A0 * W ^ 2 - 7882835320081612800 * A0 * W * V
    - 6928992005644800 * A0 * W - 6816334070894100480 * A0 * V ^ 2 - 22862798518210560 * A0 * V - 1916733611520 * A0
    - 35501739952573440 * B0 ^ 3 - 14780316225153024000 * B0 ^ 2 * W ^ 2 - 492677207505100800 * B0 ^ 2 * W - 284013919620587520 * B0 ^ 2 * V
    - 1428924907388160 * B0 ^ 2 - 149735229731942400000 * B0 * W ^ 3 - 118242529801224192000 * B0 * W ^ 2 * V - 2387483386509312000 * B0 * W ^ 2
    - 3941417660040806400 * B0 * W * V - 6928992005644800 * B0 * W - 2272111356964700160 * B0 * V ^ 2 - 11431399259105280 * B0 * V
    - 1916733611520 * B0 - 6434967608229888000000 * W ^ 5 - 442404023065804800000 * W ^ 4 - 1197881837855539200000 * W ^ 3 * V
    - 4442440873328640000 * W ^ 3 - 945940238409793536000 * W ^ 2 * V ^ 2 - 19099867092074496000 * W ^ 2 * V - 11705765984640000 * W ^ 2
    - 31531341280326451200 * W * V ^ 2 - 55431936045158400 * W * V - 5476381747200 * W - 18176890855717601280 * V ^ 3
    - 91451194072842240 * V ^ 2 - 15333868892160 * V) * hV + (37065413423404154880000 * P0 ^ 9 + 37065413423404154880000 * P0 ^ 8 * A0
    + 148261653693616619520000 * P0 ^ 8 * W + 182879205438850125004800 * P0 ^ 8 + 37065413423404154880000 * P0 ^ 7 * A0 ^ 2
    + 74130826846808309760000 * P0 ^ 7 * A0 * W + 221797889533424487628800 * P0 ^ 7 * A0 - 38918684094574362624000 * P0 ^ 7 * B0
    + 148261653693616619520000 * P0 ^ 7 * W ^ 2 + 1192934887110002973081600 * P0 ^ 7 * W + 7783736818914872524800 * P0 ^ 7 * V
    + 1072387351911510835200 * P0 ^ 7 + 220848088314449756160000 * P0 ^ 6 * A0 ^ 2 - 38918684094574362624000 * P0 ^ 6 * A0 * B0
    + 905013844421451448320000 * P0 ^ 6 * A0 * W + 59234198582136530534400 * P0 ^ 6 * A0 - 77837368189148725248000 * P0 ^ 6 * B0 * W
    - 58161811230225019699200 * P0 ^ 6 * B0 + 2580988288049709318144000 * P0 ^ 6 * W ^ 2 + 159777028228544004096000 * P0 ^ 6 * W
    + 93080519459523683942400 * P0 ^ 6 * V - 1749773680379489157120 * P0 ^ 6 + 231658833896275968000000 * P0 ^ 5 * A0 ^ 3
    + 463317667792551936000000 * P0 ^ 5 * A0 ^ 2 * W + 53474580824390369280000 * P0 ^ 5 * A0 ^ 2 - 57837488862770233344000 * P0 ^ 5 * A0 * B0
    + 926635335585103872000000 * P0 ^ 5 * A0 * W ^ 2 + 408441551023089097113600 * P0 ^ 5 * A0 * W + 2303161968311941201920 * P0 ^ 5 * A0
    + 5959423501981699276800 * P0 ^ 5 * B0 ^ 2 - 250809297498368114688000 * P0 ^ 5 * B0 * W - 4052903473853389209600 * P0 ^ 5 * B0
    + 1853270671170207744000000 * P0 ^ 5 * W ^ 3 + 1010241008738269868851200 * P0 ^ 5 * W ^ 2 + 190701552063414376857600 * P0 ^ 5 * W * V
    - 33100087966061242613760 * P0 ^ 5 * W + 59991529919949106053120 * P0 ^ 5 * V + 95790722780377497600 * P0 ^ 5
    + 48262257061724160000000 * P0 ^ 4 * A0 ^ 3 - 67567159886413824000000 * P0 ^ 4 * A0 ^ 2 * B0 + 289573542370344960000000 * P0 ^ 4 * A0 ^ 2 * W
    - 1840490636236510003200 * P0 ^ 4 * A0 ^ 2 - 135134319772827648000000 * P0 ^ 4 * A0 * B0 * W - 4110335559756840960000 * P0 ^ 4 * A0 * B0
    + 965245141234483200000000 * P0 ^ 4 * A0 * W ^ 2 + 10151407444861786521600 * P0 ^ 4 * A0 * W - 5959423501981699276800 * P0 ^ 4 * A0 * V
    - 69105322180513382400 * P0 ^ 4 * A0 + 4079367278142234624000 * P0 ^ 4 * B0 ^ 2 - 270268639545655296000000 * P0 ^ 4 * B0 * W ^ 2
    - 39752012399840133120000 * P0 ^ 4 * B0 * W + 164896044960890880000 * P0 ^ 4 * B0 + 2162149116365242368000000 * P0 ^ 4 * W ^ 3
    - 150775530568897580236800 * P0 ^ 4 * W ^ 2 + 288890148810350945894400 * P0 ^ 4 * W * V + 2516181950074938163200 * P0 ^ 4 * W
    - 47675388015853594214400 * P0 ^ 4 * V ^ 2 - 3154988912813840793600 * P0 ^ 4 * V + 8360872750963998720 * P0 ^ 4
    + 96524514123448320000000 * P0 ^ 3 * A0 ^ 4 + 193049028246896640000000 * P0 ^ 3 * A0 ^ 3 * W - 828028920176640000000 * P0 ^ 3 * A0 ^ 3
    - 2252238662880460800000 * P0 ^ 3 * A0 ^ 2 * B0 + 386098056493793280000000 * P0 ^ 3 * A0 ^ 2 * W ^ 2 - 4968173521059840000000 * P0 ^ 3 * A0 ^ 2 * W
    + 6440487801031065600 * P0 ^ 3 * A0 ^ 2 + 5320913841055088640000 * P0 ^ 3 * A0 * B0 ^ 2 - 31531341280326451200000 * P0 ^ 3 * A0 * B0 * W
    + 171934290782392320000 * P0 ^ 3 * A0 * B0 + 772196112987586560000000 * P0 ^ 3 * A0 * W ^ 3 + 25542089810843074560000 * P0 ^ 3 * A0 * W ^ 2
    + 540907920607961088000 * P0 ^ 3 * A0 * W - 1986474500660566425600 * P0 ^ 3 * A0 * V + 8330807415171870720 * P0 ^ 3 * A0
    + 10641827682110177280000 * P0 ^ 3 * B0 ^ 2 * W - 68105378684528640000 * P0 ^ 3 * B0 ^ 2 - 117116410469783961600000 * P0 ^ 3 * B0 * W ^ 2
    + 1783692583906222080000 * P0 ^ 3 * B0 * W + 30065335792128000 * P0 ^ 3 * B0 + 1544392225975173120000000 * P0 ^ 3 * W ^ 4
    - 221228508458348052480000 * P0 ^ 3 * W ^ 3 + 340538485827525672960000 * P0 ^ 3 * W ^ 2 * V + 12674537740475464089600 * P0 ^ 3 * W ^ 2
    - 4646235876895162368000 * P0 ^ 3 * W * V - 28457945774021836800 * P0 ^ 3 * W - 15891796005284531404800 * P0 ^ 3 * V ^ 2
    + 205602892995540418560 * P0 ^ 3 * V - 916774468730265600 * P0 ^ 3 - 6860811052892160000000 * P0 ^ 2 * A0 ^ 4
    - 13513431977282764800000 * P0 ^ 2 * A0 ^ 3 * B0 - 3312115680706560000000 * P0 ^ 2 * A0 ^ 3 * W + 23855118890803200000 * P0 ^ 2 * A0 ^ 3
    - 27026863954565529600000 * P0 ^ 2 * A0 ^ 2 * B0 * W - 4021854755143680000 * P0 ^ 2 * A0 ^ 2 * B0 + 14194781488742400000000 * P0 ^ 2 * A0 ^ 2 * W ^ 2
    + 197643405855419596800 * P0 ^ 2 * A0 ^ 2 * W + 2338046680264888320 * P0 ^ 2 * A0 ^ 2 - 215908540936058880000 * P0 ^ 2 * A0 * B0 ^ 2
    - 54053727909131059200000 * P0 ^ 2 * A0 * B0 * W ^ 2 + 1439824002341437440000 * P0 ^ 2 * A0 * B0 * W - 439151052307968000 * P0 ^ 2 * A0 * B0
    + 70027588677795840000000 * P0 ^ 2 * A0 * W ^ 3 + 3054324254089509273600 * P0 ^ 2 * A0 * W ^ 2 - 5959423501981699276800 * P0 ^ 2 * A0 * W * V
    - 6773935610471178240 * P0 ^ 2 * A0 * W + 112399957740457820160 * P0 ^ 2 * A0 * V - 602632782565632000 * P0 ^ 2 * A0
    - 124154656291285401600 * P0 ^ 2 * B0 ^ 3 + 466594296519536640000 * P0 ^ 2 * B0 ^ 2 * W + 5496731981772595200 * P0 ^ 2 * B0 ^ 2
    - 108107455818262118400000 * P0 ^ 2 * B0 * W ^ 3 + 4971012477357588480000 * P0 ^ 2 * B0 * W ^ 2 - 38405755665478656000 * P0 ^ 2 * B0 * W
    - 314141686164633600 * P0 ^ 2 * B0 + 7116317119689523200000 * P0 ^ 2 * W ^ 4 + 20341440467352384307200 * P0 ^ 2 * W ^ 3
    + 31761334593194714726400 * P0 ^ 2 * W ^ 2 * V - 458570256920740823040 * P0 ^ 2 * W ^ 2 - 47675388015853594214400 * P0 ^ 2 * W * V ^ 2
    + 465736458558233640960 * P0 ^ 2 * W * V - 6815083578239139840 * P0 ^ 2 * W + 1008261007057968168960 * P0 ^ 2 * V ^ 2
    - 9677449999744450560 * P0 ^ 2 * V - 7953583913533440 * P0 ^ 2 + 5204753212538880000000 * P0 * A0 ^ 5 + 10409506425077760000000 * P0 * A0 ^ 4 * W
    + 415985957517312000000 * P0 * A0 ^ 4 + 925026593683046400000 * P0 * A0 ^ 3 * B0 + 20819012850155520000000 * P0 * A0 ^ 3 * W ^ 2
    + 398242480656384000000 * P0 * A0 ^ 3 * W + 1932844813684162560 * P0 * A0 ^ 3 + 449205689195827200000 * P0 * A0 ^ 2 * B0 ^ 2
    + 1447867711851724800000 * P0 * A0 ^ 2 * B0 * W + 8886524661181440000 * P0 * A0 ^ 2 * B0 + 41638025700311040000000 * P0 * A0 ^ 2 * W ^ 3
    - 70973907443712000000 * P0 * A0 ^ 2 * W ^ 2 - 14232206142794465280 * P0 * A0 ^ 2 * W + 27265336283576401920 * P0 * A0 ^ 2 * V
    - 269725726706042880 * P0 * A0 ^ 2 + 898411378391654400000 * P0 * A0 * B0 ^ 2 * W + 14611260320616960000 * P0 * A0 * B0 ^ 2
    + 2091364472674713600000 * P0 * A0 * B0 * W ^ 2 - 37527453560862720000 * P0 * A0 * B0 * W - 296546071610880000 * P0 * A0 * B0
    + 83276051400622080000000 * P0 * A0 * W ^ 4 + 1716779961166233600000 * P0 * A0 * W ^ 3 - 182554961480664514560 * P0 * A0 * W ^ 2
    + 196421708328621834240 * P0 * A0 * W * V - 3277832279224688640 * P0 * A0 * W + 327184035402916823040 * P0 * A0 * V ^ 2
    - 4451483474869616640 * P0 * A0 * V - 5372154467447040 * P0 * A0 + 6651142301318860800 * P0 * B0 ^ 3 + 1796822756783308800000 * P0 * B0 ^ 2 * W ^ 2
    - 8211286791751680000 * P0 * B0 ^ 2 * W - 314305977617049600 * P0 * B0 ^ 2 + 2573987043291955200000 * P0 * B0 * W ^ 3
    - 185655912888176640000 * P0 * B0 * W ^ 2 - 1703702361553920000 * P0 * B0 * W - 2581429446086400 * P0 * B0 + 166552102801244160000000 * P0 * W ^ 5
    + 1894214729775513600000 * P0 * W ^ 4 + 57498328217065881600000 * P0 * W ^ 3 * V - 1232959711493729157120 * P0 * W ^ 3
    - 1422527187938021867520 * P0 * W ^ 2 * V - 16403827459378544640 * P0 * W ^ 2 + 1789496356897585889280 * P0 * W * V ^ 2
    - 52156989662646435840 * P0 * W * V - 33233813803008000 * P0 * W + 1744981522148889722880 * P0 * V ^ 3 - 40156090512886333440 * P0 * V ^ 2
    - 85861998861649920 * P0 * V - 5632849797120 * P0 - 216864717189120000000 * A0 ^ 5 - 201092737757184000000 * A0 ^ 4 * B0
    - 433729434378240000000 * A0 ^ 4 * W - 12005011130112000000 * A0 ^ 4 - 402185475514368000000 * A0 ^ 3 * B0 * W
    - 27650251441612800000 * A0 ^ 3 * B0 - 867458868756480000000 * A0 ^ 3 * W ^ 2 - 24010022260224000000 * A0 ^ 3 * W
    - 211674984909373440 * A0 ^ 3 - 18716903716492800000 * A0 ^ 2 * B0 ^ 2 - 804370951028736000000 * A0 ^ 2 * B0 * W ^ 2
    - 55300502883225600000 * A0 ^ 2 * B0 * W - 555305109166080000 * A0 ^ 2 * B0 - 1734917737512960000000 * A0 ^ 2 * W ^ 3
    - 62800360745601024000 * A0 ^ 2 * W ^ 2 - 916027177323847680 * A0 ^ 2 * W - 1136055678482350080 * A0 ^ 2 * V
    - 2272385488988160 * A0 ^ 2 - 3695079056288256000 * A0 * B0 ^ 3 - 37433807432985600000 * A0 * B0 ^ 2 * W - 596870846627328000 * A0 * B0 ^ 2
    - 1608741902057472000000 * A0 * B0 * W ^ 3 - 110601005766451200000 * A0 * B0 * W ^ 2 - 1110610218332160000 * A0 * B0 * W
    - 2926441496160000 * A0 * B0 - 3469835475025920000000 * A0 * W ^ 4 - 275335951223144448000 * A0 * W ^ 3 - 354727589403672576000 * A0 * W ^ 2 * V
    - 4219537741157007360 * A0 * W ^ 2 - 14096364337087119360 * A0 * W * V - 11473762983621120 * A0 * W - 13632668141788200960 * A0 * V ^ 2
    - 34294197777315840 * A0 * V - 2894658923520 * A0 - 7390158112576512000 * B0 ^ 3 * W - 246338603752550400 * B0 ^ 3
    - 74867614865971200000 * B0 ^ 2 * W ^ 2 - 1193741693254656000 * B0 ^ 2 * W - 3464496002822400 * B0 ^ 2 - 3217483804114944000000 * B0 * W ^ 4
    - 221202011532902400000 * B0 * W ^ 3 - 2221220436664320000 * B0 * W ^ 2 - 5852882992320000 * B0 * W - 2738190873600 * B0
    - 13374638558281728000000 * W ^ 5 - 993075925512093696000 * W ^ 4 - 3105218854518423552000 * W ^ 3 * V - 12881516355642654720 * W ^ 3
    - 2837820715229380608000 * W ^ 2 * V ^ 2 - 66392462858323230720 * W ^ 2 * V - 34653291951882240 * W ^ 2 - 121859360124555755520 * W * V ^ 2
    - 179452267644948480 * W * V - 11265699594240 * W - 72707563422870405120 * V ^ 3 - 274353582218526720 * V ^ 2
    - 30667737784320 * V) * hW

/-! ## 5. The congruence -/

/-- **`3 θ⁷(Δ − S₁₁) ∈ 128 ℤ[[q]]`.** -/
theorem series_mod128 : ∃ Q : PowerSeries ℤ, 3 * (Dj 7 - Ej 7) = 128 * Q := by
  obtain ⟨W, hW⟩ := sZ_cong 2 (k := 3) (j := 1) zmod2_cube
  obtain ⟨V, hV⟩ := sZ_cong 8 (k := 5) (j := 3) zmod8_five
  push_cast at hW hV
  have hW' : 1 * Aj 0 = Pj 0 + 2 * W := by
    simp only [Pj, Aj, Function.iterate_zero, id_eq]
    linear_combination hW
  have hV' : 1 * Bj 0 = Aj 0 + 8 * V := by
    simp only [Aj, Bj, Function.iterate_zero, id_eq]
    linear_combination hV
  have h := cert128 (Aj 0) (Aj 1) (Aj 2) (Aj 3) (Aj 4) (Aj 5) (Aj 6) (Aj 7) (Bj 0) (Bj 1) (Bj 2) (Bj 3) (Bj 4) (Bj 5) (Bj 6) (Bj 7) (Dj 7) (Ej 7) (Pj 0) (Pj 1) (Pj 2) (Pj 3) (Pj 4) (Pj 5) (Pj 6) V W levelP0 levelP1 levelP2 levelP3 levelP4 levelP5 levelA0 levelA1 levelA2 levelA3 levelA4 levelA5 levelA6 levelB0 levelB1 levelB2 levelB3 levelB4 levelB5 levelB6 levelD7 levelE7 hV' hW'
  exact ⟨_, sub_eq_zero.1 (cancel_mul_eq_zero 7076160 h)⟩

/-- **`n⁷ (τ(n) − σ₁₁(n)) ≡ 0 (mod 128)`** for every `n`: `τ(n) ≡ σ₁₁(n) (mod 2⁷)` at every odd `n`. -/
theorem tauZ_mod128 (n : ℕ) : (128 : ℤ) ∣ (n : ℤ) ^ 7 * (tauZ n - σ 11 n) := by
  have h := dvd_of_series (m := 128) (c := 3) (by norm_num [Int.isCoprime_iff_gcd_eq_one]) series_mod128 n
  have e : PowerSeries.coeff n (Dj 7 - Ej 7) = (n : ℤ) ^ 7 * (tauZ n - σ 11 n) := by
    simp only [Dj, Ej, map_sub, coeff_iterate_theta, coeff_deltaZ, coeff_sZ]
    ring
  rwa [e] at h

set_option maxRecDepth 100000 in
attribute [local instance 2000] ZMod.decidableEq in
theorem zmod128_root : ∀ x : ZMod 128, x ^ 7 * (1 + x ^ 11) = 0 → x.val % 2 = 0 ∨ x.val = 127 := by
  decide

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 128)`.** -/
theorem tau_zero_mod128 {p : ℕ} (hp : p.Prime) (h0 : RH.Rank16Holonomy.tau p = 0) : p % 128 = 127 := by
  have h := tauZ_mod128 p
  rw [← tau_eq_tauZ hp.pos, h0, RH.Rank24Ladder.sigma_prime hp] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : (p : ZMod 128) ^ 7 * (1 + (p : ZMod 128) ^ 11) = 0 := by linear_combination -hz
  have hm : p % 128 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
  rcases zmod128_root _ hx with h1 | h1 <;> rw [ZMod.val_natCast] at h1
  · exfalso
    have h2 : 2 ∣ p := by omega
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h2).symm
    subst hp2
    rw [RH.Rank16Holonomy.tau_two_vendored] at h0
    norm_num at h0
  · exact h1

end RH.LehmerClasses
