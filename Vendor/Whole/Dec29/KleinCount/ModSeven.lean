import Vendor.Whole.Dec29.KleinCount.Inert

/-!
# `a_p(E) ≡ 2 (mod 7)` at every prime `p ≡ 1 (mod 7)`: the 7-torsion point of `cm7` is defined over `ℚ(ζ₇)`

Tom, 2026-12-29: "Build A, B, C", "Klein Jacobi side, E mod 7, uniqueness; Deuring for E stays named".

The kernel of the tree's Vélu 7-isogeny of `E = cm7` is `⟨Q⟩`, `Q = (t, y)` with `h(t) = t³ + 7t² − 21t − 91 = 0`. In closed form, with
`ζ` a primitive 7th root of unity, `c = ζ + ζ⁶` and `√−7 = 2(ζ + ζ² + ζ⁴) + 1`,
`Q = (−9 + 4c², 4 √−7 (c² − 2))`.
Both equations hold modulo the 7th cyclotomic polynomial (`kernel_t`, `kernel_y`, each one `linear_combination`). So when
`p ≡ 1 (mod 7)`, which puts a primitive 7th root of unity in `𝔽_p`, `Q` is a point of `E(𝔽_p)` of order 7. The tree's identities for
`2Q`, `3Q`, `6Q = −Q`, copied from `RH.OggShtuka.cm7_supersingular`, give `7Q = 0` (`addOrderOf_seven`).

* `seven_dvd_card`: `7 ∣ #E(𝔽_p)` for every prime `p ≡ 1 (mod 7)`.
* `aE_mod_seven_of_one`: so `a_p(E) = p + 1 − #E(𝔽_p) ≡ 2 (mod 7)`. This is proved, where `aE_mod_seven` derived it from the named
  `KleinTraceIsThreeE`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra WeierstrassCurve RH.OggShtuka RH.RHCurves
open scoped Quaternion

namespace RH.KleinCount

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **A root `t` of `h` and `y² = t³ − 35t − 98` give a point of order 7 on `cm7`**, over any field with `2, 7 ≠ 0`: the tree's
identities for `2Q`, `3Q` and `6Q = −Q`. -/
theorem addOrderOf_seven {κ : Type} [Field κ] [DecidableEq κ] {t y : κ}
    (ht : t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0) (hy : y ^ 2 = t ^ 3 - 35 * t - 98)
    (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) :
    ∃ Q : (cm7 κ).toAffine.Point, addOrderOf Q = 7 := by
  have hΔ : (cm7 κ).Δ ≠ 0 := by
    rw [cm7_Δ]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7))
  have hy0 : y ≠ 0 := seven_y_ne ht hy h2 h7
  have h4 : (4 : κ) ≠ 0 := by rw [show (4 : κ) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  have h8 : (8 : κ) ≠ 0 := by rw [show (8 : κ) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
  have h16 : (16 : κ) ≠ 0 := by rw [show (16 : κ) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  obtain ⟨X2, hX2⟩ : ∃ X2 : κ, 4 * X2 = -t ^ 2 - 6 * t + 7 := ⟨(-t ^ 2 - 6 * t + 7) / 4, by field_simp⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : κ, 16 * Y2 = y * (t ^ 2 + 2 * t - 47) :=
    ⟨y * (t ^ 2 + 2 * t - 47) / 16, by field_simp⟩
  obtain ⟨X3, hX3⟩ : ∃ X3 : κ, 4 * X3 = t ^ 2 + 2 * t - 35 := ⟨(t ^ 2 + 2 * t - 35) / 4, by field_simp⟩
  obtain ⟨Y3, hY3⟩ : ∃ Y3 : κ, 8 * Y3 = y * (t ^ 2 + 4 * t - 29) :=
    ⟨y * (t ^ 2 + 4 * t - 29) / 8, by field_simp⟩
  have hX2t : X2 ≠ t := seven_X2_ne ht hX2 h2 h7
  have hX3t : X3 ≠ t := seven_X3_ne ht hX3 h2 h7
  have hX3X2 : X3 ≠ X2 := seven_X3_ne_X2 ht hX2 hX3 h2 h7
  have hY30 : Y3 ≠ 0 := seven_Y3_ne ht hy hY3 h2 h7
  have hns : ∀ {a b : κ}, b ^ 2 = a ^ 3 - 35 * a - 98 → (cm7 κ).toAffine.Nonsingular a b := fun {a b} hab =>
    ((cm7 κ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [cm7]
      linear_combination hab)
  have hQn := hns hy
  have hP2n := hns (seven_eq2 ht hy hX2 hY2 h2)
  have hP3n := hns (seven_eq3 ht hy hX3 hY3 h2)
  have ha1 : (cm7 κ).toAffine.a₁ = 0 := rfl
  have ha2 : (cm7 κ).toAffine.a₂ = 0 := rfl
  have ha3 : (cm7 κ).toAffine.a₃ = 0 := rfl
  have ha1' : (cm7 κ).a₁ = 0 := rfl
  have ha3' : (cm7 κ).a₃ = 0 := rfl
  set Q : (cm7 κ).toAffine.Point := .some t y hQn with hQdef
  set P2 : (cm7 κ).toAffine.Point := .some X2 Y2 hP2n with hP2def
  set P3 : (cm7 κ).toAffine.Point := .some X3 Y3 hP3n with hP3def
  have hyne : y ≠ (cm7 κ).toAffine.negY t y := by
    simp only [WeierstrassCurve.Affine.negY, cm7]
    intro h
    exact hy0 (cancel_left h2 (by linear_combination h))
  have h2Q : (2 : ℕ) • Q = P2 := by
    rw [two_nsmul, hQdef, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
    set l1 := (cm7 κ).toAffine.slope t t y y with hl1def
    have hl1 : l1 * (2 * y) = 3 * t ^ 2 - 35 := by
      have h2y : y - (cm7 κ).toAffine.negY t y ≠ 0 := sub_ne_zero.mpr hyne
      rw [hl1def, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, div_mul_eq_mul_div, div_eq_iff h2y]
      simp only [WeierstrassCurve.Affine.negY, cm7]
      ring
    have hx := seven_dbl_x ht hy hX2 hl1 h2 hy0
    have hyy := seven_dbl_y ht hy hX2 hY2 hl1 h2 hy0
    refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
    · simp only [WeierstrassCurve.Affine.addX, ha1, ha2]
      linear_combination hx
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, ha1, ha2, ha3]
      linear_combination hyy - l1 * hx
  have h3Q : (3 : ℕ) • Q = P3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, h2Q, hP2def, hQdef,
      WeierstrassCurve.Affine.Point.add_of_X_ne hX2t]
    set l2 := (cm7 κ).toAffine.slope X2 t Y2 y with hl2def
    have hl2 : l2 * (X2 - t) = Y2 - y := by
      rw [hl2def, WeierstrassCurve.Affine.slope_of_X_ne hX2t, div_mul_cancel₀ _ (sub_ne_zero.mpr hX2t)]
    have hx := seven_add_x ht hy hX2 hY2 hX3 hl2 h2 hX2t
    have hyy := seven_add_y ht hX2 hY2 hX3 hY3 hl2 h2 hX2t
    refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
    · simp only [WeierstrassCurve.Affine.addX, ha1, ha2]
      linear_combination hx
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, ha1, ha2, ha3]
      linear_combination hyy - l2 * hx
  have hY3ne : Y3 ≠ (cm7 κ).toAffine.negY X3 Y3 := by
    simp only [WeierstrassCurve.Affine.negY, cm7]
    intro h
    exact hY30 (cancel_left h2 (by linear_combination h))
  have h6Q : (6 : ℕ) • Q = -Q := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, add_nsmul, h3Q, hP3def, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hY3ne,
      hQdef, WeierstrassCurve.Affine.Point.neg_some]
    set l3 := (cm7 κ).toAffine.slope X3 X3 Y3 Y3 with hl3def
    have hl3 : l3 * (2 * Y3) = 3 * X3 ^ 2 - 35 := by
      have h2y : Y3 - (cm7 κ).toAffine.negY X3 Y3 ≠ 0 := sub_ne_zero.mpr hY3ne
      rw [hl3def, WeierstrassCurve.Affine.slope_of_Y_ne rfl hY3ne, div_mul_eq_mul_div, div_eq_iff h2y]
      simp only [WeierstrassCurve.Affine.negY, cm7]
      ring
    have hx := seven_dbl3_x ht hy hX3 hY3 hl3 h2 hY30
    have hyy := seven_dbl3_y ht hy hX3 hY3 hl3 h2 hY30
    refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
    · simp only [WeierstrassCurve.Affine.addX, ha1, ha2]
      linear_combination hx
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, ha1, ha2, ha3]
      linear_combination hyy - l3 * hx
  have h7Q : (7 : ℕ) • Q = 0 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, succ_nsmul, h6Q, neg_add_cancel]
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord : addOrderOf Q = 7 := addOrderOf_eq_prime h7Q (WeierstrassCurve.Affine.Point.some_ne_zero hQn)
  exact ⟨Q, hord⟩

/-- `Φ₇(ζ) = 0` from `ζ⁷ = 1`, `ζ ≠ 1`. -/
theorem cyclo_seven {κ : Type} [Field κ] {z : κ} (h7 : z ^ 7 = 1) (h1 : z ≠ 1) :
    z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
  have : (z - 1) * (z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1) = 0 := by linear_combination h7
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)

/-- **The `x`-coordinate of the kernel point**: `t = −9 + 4c²`, `c = ζ + ζ⁶`, is a root of `h = x³ + 7x² − 21x − 91`. -/
theorem kernel_t {κ : Type} [Field κ] {z : κ} (hΦ : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    (-9 + 4 * (z + z ^ 6) ^ 2) ^ 3 + 7 * (-9 + 4 * (z + z ^ 6) ^ 2) ^ 2 - 21 * (-9 + 4 * (z + z ^ 6) ^ 2) - 91 = 0 := by
  linear_combination ((-64) * 1 + (64) * z + (384) * z ^ 2 + (-384) * z ^ 3 + (-320) * z ^ 4 + (320) * z ^ 5 + (64) * z ^ 6 + (640) * z ^ 7 + (-704) * z ^ 8 + (-896) * z ^ 9 + (896) * z ^ 10 + (64) * z ^ 11 + (320) * z ^ 12 + (-320) * z ^ 13 + (-1280) * z ^ 14 + (1216) * z ^ 15 + (64) * z ^ 16 + (-64) * z ^ 17 + (64) * z ^ 18 + (-960) * z ^ 19 + (960) * z ^ 20 + (-64) * z ^ 22 + (64) * z ^ 23 + (-384) * z ^ 24 + (384) * z ^ 25 + (-64) * z ^ 29 + (64) * z ^ 30) * hΦ

/-- **The `y`-coordinate of the kernel point**: `y = 4 √−7 (c² − 2)`, `√−7 = 2(ζ + ζ² + ζ⁴) + 1`, satisfies `y² = t³ − 35t − 98`. -/
theorem kernel_y {κ : Type} [Field κ] {z : κ} (hΦ : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    (4 * (2 * (z + z ^ 2 + z ^ 4) + 1) * ((z + z ^ 6) ^ 2 - 2)) ^ 2 = (-9 + 4 * (z + z ^ 6) ^ 2) ^ 3 - 35 * (-9 + 4 * (z + z ^ 6) ^ 2) - 98 := by
  linear_combination ((576) * 1 + (-320) * z + (-640) * z ^ 2 + (640) * z ^ 3 + (192) * z ^ 4 + (-384) * z ^ 5 + (-1664) * z ^ 7 + (1216) * z ^ 8 + (896) * z ^ 9 + (-1152) * z ^ 10 + (192) * z ^ 11 + (-832) * z ^ 12 + (576) * z ^ 13 + (1792) * z ^ 14 + (-1600) * z ^ 15 + (320) * z ^ 16 + (64) * z ^ 17 + (-64) * z ^ 18 + (1472) * z ^ 19 + (-1216) * z ^ 20 + (256) * z ^ 21 + (64) * z ^ 22 + (-64) * z ^ 23 + (512) * z ^ 24 + (-448) * z ^ 25 + (64) * z ^ 26 + (64) * z ^ 29 + (-64) * z ^ 30) * hΦ

/-- **`7 ∣ #E(𝔽_p)` for every prime `p ≡ 1 (mod 7)`**: a primitive 7th root of unity is in `𝔽_p`, so the kernel point is in `E(𝔽_p)`. -/
theorem seven_dvd_card {p : ℕ} [hp : Fact p.Prime] (h : p % 7 = 1) :
    7 ∣ Nat.card (cm7 (ZMod p)).toAffine.Point := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2p := hp.out.two_le
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card 7 (G := (ZMod p)ˣ) (by rw [ZMod.card_units]; omega)
  have hz7 : (ζ : ZMod p) ^ 7 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hζ, pow_orderOf_eq_one, Units.val_one]
  have hz1 : (ζ : ZMod p) ≠ 1 := by
    intro e
    have : ζ = 1 := Units.ext e
    rw [this, orderOf_one] at hζ
    norm_num at hζ
  have hΦ := cyclo_seven hz7 hz1
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_charP (p := p) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := seven_ne_zero_of_charP (p := p) (by omega)
  obtain ⟨Q, hQ⟩ := addOrderOf_seven (kernel_t hΦ) (kernel_y hΦ) h2 h7
  rw [← hQ]
  exact addOrderOf_dvd_natCard Q

/-- **`a_p(E) ≡ 2 (mod 7)` for every prime `p ≡ 1 (mod 7)`**, with no hypothesis. -/
theorem aE_mod_seven_of_one {p : ℕ} [Fact p.Prime] (h : p % 7 = 1) : aE p % 7 = 2 := by
  have h7 := seven_dvd_card h
  rw [aE, cm7Count_eq_natCard (by omega) (by omega)]
  obtain ⟨m, hm⟩ := h7
  rw [hm]
  push_cast
  omega

end RH.KleinCount
