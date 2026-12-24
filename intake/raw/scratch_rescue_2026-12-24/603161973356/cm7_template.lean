import Vendor.Whole.Dec23.DeuringBridge.CMReduction
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed

/-!
# Deuring's reduction criterion for `j = −3375` and the CM epoch `j = 16581375`, at the primes inert in `ℚ(√−7)`

* `noTorsion_of_frobenius_anticomm`: over a field of characteristic `p ≠ 2`, if Frobenius `π` (injective on points)
  anticommutes with an endomorphism `α`, `π α = −α π`, and the kernel of `α` is killed by `m` with `p ∤ m`, no nonzero
  point has order `p`.
* `frobenius_sqrt_of_not_isSquare`: `uᵖ = −u` for `u² = d` when `d` is not a square mod `p`.
* `cm7`, `cm28`: `y² = x³ − 35x − 98` (`j = −3375`, discriminant `−7`) and `y² = x³ − 595x + 5586` (`j = 16581375`,
  discriminant `−28`).
* `seven_*`: for `t` a root of `h = x³ + 7x² − 21x − 91` and `y² = t³ − 35t − 98`, the points `Q = (t, y)`,
  `2Q = ((−t² − 6t + 7)/4, y(t² + 2t − 47)/16)`, `3Q = ((t² + 2t − 35)/4, y(t² + 4t − 29)/8)`, `6Q = −Q`; the Vélu sums over
  `{Q, 2Q, 3Q}` are `336` and `−4816`; Vélu's maps are `N(x)/h(x)²` and `y M(x)/h(x)³` with integer `N`, `M`.
* `cm7_supersingular`: at every prime `p` with `−7` not a square mod `p` (`p` inert in `ℚ(√−7)`), over any algebraically
  closed `κ`: Vélu's 7-isogeny with kernel `⟨Q⟩` lands on `y² = x³ − 1715x + 33614`, the twist of `cm7` by `−7`, and
  `x ↦ u⁻²x`, `y ↦ u⁻³y`, `u² = −7`, carries it back; `uᵖ = −u` makes Frobenius anticommute with this endomorphism, whose
  kernel is `⟨Q⟩`, of order 7.
* `cm28_supersingular`: the 2-isogeny at `(14, 0)` lands on `y² = x³ − 560x + 6272`, which `u² = −4` carries to `cm7`.
* `cm28Epoch_supersingular`, `cm28Epoch_end`: every curve with `j = 16581375` at those primes is supersingular, and with the
  FLT inputs its endomorphism ring is a maximal order of a definite algebra ramified exactly at `p`.

Why it is here: it is the inert direction of Deuring's criterion for the fourth of BKL's other CM epochs, `j = 16581375`,
the input that puts it in Hartnoll–Yang's quaternion model at its inert primes through `deuringEnd_every_prime`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra WeierstrassCurve
open scoped Quaternion

namespace RH.OggShtuka

/-! ## 1. The mechanism, kernel form -/

/-- **Deuring's mechanism, anticommuting form.** Over a field of characteristic `p ≠ 2`, if `π` is injective on points,
`π α = −α π`, and `m` kills the kernel of `α` with `p ∤ m`, then no nonzero point has order `p`. -/
theorem noTorsion_of_frobenius_anticomm {κ : Type} [Field κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    (hp2 : p ≠ 2) (W : WeierstrassCurve κ) [W.IsElliptic]
    (π α : W.toAffine.Point →+ W.toAffine.Point) (hπ : Function.Injective π)
    (hconj : ∀ P, π (α P) = -(α (π P))) (m : ℕ) (hm : ¬ p ∣ m) (hker : ∀ P, α P = 0 → m • P = 0) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  obtain ⟨T, hT, hgen⟩ := WeierstrassCurve.exists_forall_mem_zmultiples_of_char_nsmul_eq_zero p W
  suffices hT0 : T = 0 by
    intro P hP
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen P hP)
    rw [← hk, hT0, zsmul_zero]
  by_contra hT0
  have hord : addOrderOf T = p := addOrderOf_eq_prime hT hT0
  have hdvd : ∀ k : ℤ, k • T = 0 ↔ (p : ℤ) ∣ k := fun k => by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hord]
  have scal : ∀ f : W.toAffine.Point →+ W.toAffine.Point, ∃ a : ℤ, f T = a • T := by
    intro f
    have h0 : p • f T = 0 := by rw [← map_nsmul, hT, map_zero]
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen _ h0)
    exact ⟨a, ha.symm⟩
  obtain ⟨c, hc⟩ := scal π
  obtain ⟨a, ha⟩ := scal α
  have e1 : π (α T) = (a * c) • T := by rw [ha, map_zsmul, hc, smul_smul]
  have e2 : α (π T) = (c * a) • T := by rw [hc, map_zsmul, ha, smul_smul]
  have h3 : (2 * c * a) • T = 0 := by
    have := hconj T
    rw [e1, e2] at this
    rw [show 2 * c * a = a * c + c * a by ring, add_smul, this, neg_add_cancel]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hc0 : ¬ (p : ℤ) ∣ c := by
    intro h
    apply hT0
    apply hπ
    rw [hc, (hdvd c).2 h, map_zero]
  have h20 : ¬ (p : ℤ) ∣ 2 := not_dvd_two_int hp2
  have ha0 : (p : ℤ) ∣ a := by
    rcases hpZ.dvd_or_dvd ((hdvd _).1 h3) with h | h
    · rcases hpZ.dvd_or_dvd h with h' | h'
      · exact absurd h' h20
      · exact absurd h' hc0
    · exact h
  have hαT : α T = 0 := by rw [ha, (hdvd _).2 ha0]
  apply hm
  have h7 : ((m : ℤ)) • T = 0 := by rw [natCast_zsmul]; exact hker T hαT
  exact_mod_cast (hdvd _).1 h7

/-- `uᵖ = −u` for `u² = d` when `d` is not a square mod `p`. -/
theorem frobenius_sqrt_of_not_isSquare {κ : Type} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p] {d : ℤ}
    (hd : ¬ IsSquare (d : ZMod p)) {u : κ} (hu : u ^ 2 = d) : frobenius κ p u = -u := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hd
    exact ⟨(d : ZMod 2), by generalize (d : ZMod 2) = z; revert z; decide⟩
  have hne : (d : ZMod p) ≠ 0 := fun h0 => hd ⟨0, by rw [h0]; ring⟩
  have hz : (d : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hne with h | h
    · exact absurd ((ZMod.euler_criterion p hne).2 h) hd
    · exact h
  have hpow : (d : κ) ^ (p / 2) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) κ) hz
    rw [map_pow, map_neg, map_one, map_intCast] at this
    exact this
  have hodd : p = 2 * (p / 2) + 1 := by
    have := (hp.out.eq_two_or_odd).resolve_left hp2
    omega
  rw [frobenius_def, hodd, pow_succ, pow_mul, hu, hpow, neg_one_mul]

/-! ## 2. The two curves -/

/-- `y² = x³ − 35x − 98`, `j = −3375`, discriminant `−7`. -/
def cm7 (κ : Type) [Field κ] : WeierstrassCurve κ := ⟨0, 0, 0, -35, -98⟩

/-- `y² = x³ − 595x + 5586`, `j = 16581375`, discriminant `−28`. -/
def cm28 (κ : Type) [Field κ] : WeierstrassCurve κ := ⟨0, 0, 0, -595, 5586⟩

section Curves

variable {κ : Type} [Field κ]

theorem cm7_Δ : (cm7 κ).Δ = -(2 ^ 12 * 7 ^ 3) := by
  simp [cm7, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem cm28_Δ : (cm28 κ).Δ = 2 ^ 12 * 7 ^ 3 := by
  simp [cm28, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem seven_ne_zero_of_charP {p : ℕ} [hp : Fact p.Prime] [CharP κ p] (hp7 : p ≠ 7) : (7 : κ) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff κ p 7).1 (by exact_mod_cast h)
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 this with h1 | h1
  · exact hp.out.one_lt.ne' h1
  · exact hp7 h1

theorem cm7_isElliptic {p : ℕ} [Fact p.Prime] [CharP κ p] (hp2 : p ≠ 2) (hp7 : p ≠ 7) : (cm7 κ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, cm7_Δ]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (two_ne_zero_of_charP hp2))
    (pow_ne_zero _ (seven_ne_zero_of_charP hp7))))

theorem cm28_isElliptic {p : ℕ} [Fact p.Prime] [CharP κ p] (hp2 : p ≠ 2) (hp7 : p ≠ 7) : (cm28 κ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, cm28_Δ]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (two_ne_zero_of_charP hp2))
    (pow_ne_zero _ (seven_ne_zero_of_charP hp7)))

theorem cm7_j [(cm7 κ).IsElliptic] (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) : (cm7 κ).j = -3375 := by
  have hc : (cm7 κ).c₄ = 1680 := by
    simp [cm7, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', cm7_Δ, hc]
  have : (2 : κ) ^ 12 * 7 ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7)
  field_simp
  norm_num

theorem cm28_j [(cm28 κ).IsElliptic] (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) : (cm28 κ).j = 16581375 := by
  have hc : (cm28 κ).c₄ = 28560 := by
    simp [cm28, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', cm28_Δ, hc]
  have : (2 : κ) ^ 12 * 7 ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7)
  field_simp
  norm_num

end Curves

/-! ## 3. The kernel of the 7-isogeny, explicitly -/

section Seven

variable {κ : Type} [Field κ] {t y X2 Y2 X3 Y3 : κ}

theorem cancel_left {a b : κ} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := (mul_eq_zero.1 h).resolve_left ha

/-- `y ≠ 0`: `h` and `x³ − 35x − 98` have resultant `−2¹² 7³`. -/
theorem seven_y_ne (ht : t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0) (hy : y ^ 2 = t ^ 3 - 35 * t - 98)
    (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) : y ≠ 0 := by
  rintro rfl
  have hf : t ^ 3 - 35 * t - 98 = 0 := by linear_combination -hy
  have : (2 : κ) ^ 7 * 7 = 0 := by linear_combination (-t ^ 2 + 3 * t + 30) * ht + (t ^ 2 + 4 * t - 37) * hf
  exact mul_ne_zero (pow_ne_zero _ h2) h7 this

theorem seven_X2_ne (ht : t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0) (hX2 : 4 * X2 = -t ^ 2 - 6 * t + 7)
    (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) : X2 ≠ t := by
  rintro rfl
  have hg : X2 ^ 2 + 10 * X2 - 7 = 0 := by linear_combination hX2
  have : (2 : κ) ^ 8 * 7 = 0 := by linear_combination (-X2 - 17) * ht + (X2 ^ 2 + 14 * X2 - 35) * hg
  exact mul_ne_zero (pow_ne_zero _ h2) h7 this

theorem seven_X3_ne (ht : t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0) (hX3 : 4 * X3 = t ^ 2 + 2 * t - 35)
    (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) : X3 ≠ t := by
  rintro rfl
  have hg : X3 ^ 2 - 2 * X3 - 35 = 0 := by linear_combination -hX3
  have : (2 : κ) ^ 7 * 7 = 0 := by linear_combination (-X3 + 9) * ht + (X3 ^ 2 - 49) * hg
  exact mul_ne_zero (pow_ne_zero _ h2) h7 this

theorem seven_X3_ne_X2 (ht : t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0) (hX2 : 4 * X2 = -t ^ 2 - 6 * t + 7)
    (hX3 : 4 * X3 = t ^ 2 + 2 * t - 35) (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) : X3 ≠ X2 := by
  intro he
  have hg : 2 * t ^ 2 + 8 * t - 42 = 0 := by linear_combination hX3 - hX2 + 4 * he
  have : (2 : κ) ^ 8 * 7 = 0 := by linear_combination (-6 * t - 10) * ht + (3 * t ^ 2 + 14 * t - 21) * hg
  exact mul_ne_zero (pow_ne_zero _ h2) h7 this

theorem seven_Y3_ne (ht : t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0) (hy : y ^ 2 = t ^ 3 - 35 * t - 98)
    (hY3 : 8 * Y3 = y * (t ^ 2 + 4 * t - 29)) (h2 : (2 : κ) ≠ 0) (h7 : (7 : κ) ≠ 0) : Y3 ≠ 0 := by
  intro h0
  have hy0 := seven_y_ne ht hy h2 h7
  have hg : t ^ 2 + 4 * t - 29 = 0 := by
    have : y * (t ^ 2 + 4 * t - 29) = 0 := by rw [← hY3, h0, mul_zero]
    exact cancel_left hy0 this
  have : (2 : κ) ^ 7 = 0 := by linear_combination (-t - 3) * ht + (t ^ 2 + 6 * t + 5) * hg
  exact pow_ne_zero _ h2 this

variable (ht : t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0) (hy : y ^ 2 = t ^ 3 - 35 * t - 98)
  (hX2 : 4 * X2 = -t ^ 2 - 6 * t + 7) (hY2 : 16 * Y2 = y * (t ^ 2 + 2 * t - 47))
  (hX3 : 4 * X3 = t ^ 2 + 2 * t - 35) (hY3 : 8 * Y3 = y * (t ^ 2 + 4 * t - 29))
include ht hy hX2 hY2 hX3 hY3

theorem seven_eq2 (h2 : (2 : κ) ≠ 0) : Y2 ^ 2 = X2 ^ 3 - 35 * X2 - 98 := by
  have hG : (2 : κ) ^ 14 * (Y2 ^ 2 - (X2 ^ 3 - 35 * X2 - 98)) = 0 := by
    linear_combination {I2}
  linear_combination cancel_left (pow_ne_zero _ h2) hG

theorem seven_eq3 (h2 : (2 : κ) ≠ 0) : Y3 ^ 2 = X3 ^ 3 - 35 * X3 - 98 := by
  have hG : (2 : κ) ^ 12 * (Y3 ^ 2 - (X3 ^ 3 - 35 * X3 - 98)) = 0 := by
    linear_combination {I3}
  linear_combination cancel_left (pow_ne_zero _ h2) hG

theorem seven_dbl_x {l1 : κ} (hl1 : l1 * (2 * y) = 3 * t ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hy0 : y ≠ 0) :
    l1 ^ 2 - t - t = X2 := by
  have hG : (16 * y ^ 2) * (l1 ^ 2 - t - t - X2) = 0 := by
    linear_combination {I4x}
  linear_combination cancel_left (mul_ne_zero (by norm_num [show (16 : κ) = 2 ^ 4 by norm_num, h2])
    (pow_ne_zero _ hy0)) hG

theorem seven_dbl_y {l1 : κ} (hl1 : l1 * (2 * y) = 3 * t ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hy0 : y ≠ 0) :
    -(l1 * (X2 - t) + y) = Y2 := by
  have hG : (128 * y) * (-(l1 * (X2 - t) + y) - Y2) = 0 := by
    linear_combination {I4y}
  linear_combination cancel_left (mul_ne_zero (by norm_num [show (128 : κ) = 2 ^ 7 by norm_num, h2]) hy0) hG

theorem seven_add_x {l2 : κ} (hl2 : l2 * (X2 - t) = Y2 - y) (h2 : (2 : κ) ≠ 0) (hX2t : X2 ≠ t) :
    l2 ^ 2 - X2 - t = X3 := by
  have hG : (65536 * (X2 - t) ^ 2) * (l2 ^ 2 - X2 - t - X3) = 0 := by
    linear_combination {I6x}
  linear_combination cancel_left (mul_ne_zero (by norm_num [show (65536 : κ) = 2 ^ 16 by norm_num, h2])
    (pow_ne_zero _ (sub_ne_zero.mpr hX2t))) hG

theorem seven_add_y {l2 : κ} (hl2 : l2 * (X2 - t) = Y2 - y) (h2 : (2 : κ) ≠ 0) (hX2t : X2 ≠ t) :
    -(l2 * (X3 - X2) + Y2) = Y3 := by
  have hG : (2048 * (X2 - t)) * (-(l2 * (X3 - X2) + Y2) - Y3) = 0 := by
    linear_combination {I6y}
  linear_combination cancel_left (mul_ne_zero (by norm_num [show (2048 : κ) = 2 ^ 11 by norm_num, h2])
    (sub_ne_zero.mpr hX2t)) hG

theorem seven_dbl3_x {l3 : κ} (hl3 : l3 * (2 * Y3) = 3 * X3 ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hY30 : Y3 ≠ 0) :
    l3 ^ 2 - X3 - X3 = t := by
  have hG : (65536 * Y3 ^ 2) * (l3 ^ 2 - X3 - X3 - t) = 0 := by
    linear_combination {I8x}
  linear_combination cancel_left (mul_ne_zero (by norm_num [show (65536 : κ) = 2 ^ 16 by norm_num, h2])
    (pow_ne_zero _ hY30)) hG

theorem seven_dbl3_y {l3 : κ} (hl3 : l3 * (2 * Y3) = 3 * X3 ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hY30 : Y3 ≠ 0) :
    -(l3 * (t - X3) + Y3) = -y := by
  have hG : (8192 * Y3) * (-(l3 * (t - X3) + Y3) + y) = 0 := by
    linear_combination {I8y}
  linear_combination cancel_left (mul_ne_zero (by norm_num [show (8192 : κ) = 2 ^ 13 by norm_num, h2]) hY30) hG

theorem seven_tsum (h2 : (2 : κ) ≠ 0) :
    (6 * t ^ 2 - 70) + ((6 * X2 ^ 2 - 70) + (6 * X3 ^ 2 - 70)) = 336 := by
  have hG : (2 : κ) ^ 8 * (6 * (t ^ 2 + X2 ^ 2 + X3 ^ 2) - 210 - 336) = 0 := by
    linear_combination {I10}
  linear_combination cancel_left (pow_ne_zero _ h2) hG

theorem seven_wsum (h2 : (2 : κ) ≠ 0) :
    (4 * y ^ 2 + t * (6 * t ^ 2 - 70)) + ((4 * Y2 ^ 2 + X2 * (6 * X2 ^ 2 - 70)) +
      (4 * Y3 ^ 2 + X3 * (6 * X3 ^ 2 - 70))) = -4816 := by
  have hG : (2 : κ) ^ 26 * ((4 * y ^ 2 + t * (6 * t ^ 2 - 70)) + (4 * Y2 ^ 2 + X2 * (6 * X2 ^ 2 - 70)) +
      (4 * Y3 ^ 2 + X3 * (6 * X3 ^ 2 - 70)) + 4816) = 0 := by
    linear_combination {I11}
  linear_combination cancel_left (pow_ne_zero _ h2) hG

theorem seven_factor (h2 : (2 : κ) ≠ 0) (x : κ) :
    (x - t) * (x - X2) * (x - X3) = x ^ 3 + 7 * x ^ 2 - 21 * x - 91 := by
  have hG : (2 : κ) ^ 4 * ((x - t) * (x - X2) * (x - X3) - (x ^ 3 + 7 * x ^ 2 - 21 * x - 91)) = 0 := by
    linear_combination {I12}
  linear_combination cancel_left (pow_ne_zero _ h2) hG

theorem seven_veluX_num (h2 : (2 : κ) ≠ 0) (x : κ) :
    x * ((x - t) * (x - X2) * (x - X3)) ^ 2 + ((6 * t ^ 2 - 70) * (x - t) + 4 * y ^ 2) * ((x - X2) * (x - X3)) ^ 2
      + ((6 * X2 ^ 2 - 70) * (x - X2) + 4 * Y2 ^ 2) * ((x - t) * (x - X3)) ^ 2
      + ((6 * X3 ^ 2 - 70) * (x - X3) + 4 * Y3 ^ 2) * ((x - t) * (x - X2)) ^ 2
      = x ^ 7 + 14 * x ^ 6 + 343 * x ^ 5 - 588 * x ^ 4 - 24353 * x ^ 3 - 120050 * x ^ 2 - 285719 * x - 422576 := by
  have hG : (2 : κ) ^ 26 * (x * ((x - t) * (x - X2) * (x - X3)) ^ 2
      + ((6 * t ^ 2 - 70) * (x - t) + 4 * y ^ 2) * ((x - X2) * (x - X3)) ^ 2
      + ((6 * X2 ^ 2 - 70) * (x - X2) + 4 * Y2 ^ 2) * ((x - t) * (x - X3)) ^ 2
      + ((6 * X3 ^ 2 - 70) * (x - X3) + 4 * Y3 ^ 2) * ((x - t) * (x - X2)) ^ 2
      - (x ^ 7 + 14 * x ^ 6 + 343 * x ^ 5 - 588 * x ^ 4 - 24353 * x ^ 3 - 120050 * x ^ 2 - 285719 * x
        - 422576)) = 0 := by
    linear_combination {I13}
  linear_combination cancel_left (pow_ne_zero _ h2) hG

theorem seven_veluY_num (h2 : (2 : κ) ≠ 0) (x w : κ) :
    w * ((x - t) * (x - X2) * (x - X3)) ^ 3 - w * (8 * y ^ 2 + (6 * t ^ 2 - 70) * (x - t)) * ((x - X2) * (x - X3)) ^ 3
      - w * (8 * Y2 ^ 2 + (6 * X2 ^ 2 - 70) * (x - X2)) * ((x - t) * (x - X3)) ^ 3
      - w * (8 * Y3 ^ 2 + (6 * X3 ^ 2 - 70) * (x - X3)) * ((x - t) * (x - X2)) ^ 3
      = w * (x ^ 9 + 21 * x ^ 8 - 252 * x ^ 7 + 1764 * x ^ 6 + 43806 * x ^ 5 + 519302 * x ^ 4 + 3834740 * x ^ 3
        + 15183924 * x ^ 2 + 27681129 * x + 8252237) := by
  have hG : (2 : κ) ^ 26 * (w * ((x - t) * (x - X2) * (x - X3)) ^ 3
      - w * (8 * y ^ 2 + (6 * t ^ 2 - 70) * (x - t)) * ((x - X2) * (x - X3)) ^ 3
      - w * (8 * Y2 ^ 2 + (6 * X2 ^ 2 - 70) * (x - X2)) * ((x - t) * (x - X3)) ^ 3
      - w * (8 * Y3 ^ 2 + (6 * X3 ^ 2 - 70) * (x - X3)) * ((x - t) * (x - X2)) ^ 3
      - w * (x ^ 9 + 21 * x ^ 8 - 252 * x ^ 7 + 1764 * x ^ 6 + 43806 * x ^ 5 + 519302 * x ^ 4 + 3834740 * x ^ 3
        + 15183924 * x ^ 2 + 27681129 * x + 8252237)) = 0 := by
    linear_combination {I14}
  linear_combination cancel_left (pow_ne_zero _ h2) hG

end Seven

end RH.OggShtuka
