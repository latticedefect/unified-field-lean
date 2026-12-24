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
    exact ⟨(d : ZMod 2), by generalize (d : ZMod 2) = z; fin_cases z <;> rfl⟩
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
  have hg : 2 * t ^ 2 + 8 * t - 42 = 0 := by linear_combination hX2 - hX3 + 4 * he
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

omit hX3 hY3 in
theorem seven_eq2 (h2 : (2 : κ) ≠ 0) : Y2 ^ 2 = X2 ^ 3 - 35 * X2 - 98 := by
  have hG : (2 : κ) ^ 14 * (Y2 ^ 2 - (X2 ^ 3 - 35 * X2 - 98)) = 0 := by
    linear_combination (64*t ^ 2*y + 128*t*y - 3008*y + 1024*Y2) * hY2 + (-256*t ^ 4 - 3072*t ^ 3 + 1024*t ^ 2*X2 - 5632*t ^ 2 + 6144*t*X2 - 4096*X2 ^ 2 + 21504*t - 7168*X2 + 130816) * hX2 + (64*t ^ 4 + 256*t ^ 3 - 5760*t ^ 2 - 12032*t + 141376) * hy + (64*t ^ 4 + 64*t ^ 3 - 2496*t ^ 2 + 19648*t + 124544) * ht
  linear_combination cancel_left (pow_ne_zero _ h2) hG

omit hX2 hY2 in
theorem seven_eq3 (h2 : (2 : κ) ≠ 0) : Y3 ^ 2 = X3 ^ 3 - 35 * X3 - 98 := by
  have hG : (2 : κ) ^ 12 * (Y3 ^ 2 - (X3 ^ 3 - 35 * X3 - 98)) = 0 := by
    linear_combination (64*t ^ 2*y + 256*t*y - 1856*y + 512*Y3) * hY3 + (-64*t ^ 4 - 256*t ^ 3 - 256*t ^ 2*X3 + 4224*t ^ 2 - 512*t*X3 - 1024*X3 ^ 2 + 8960*t + 8960*X3 - 42560) * hX3 + (64*t ^ 4 + 512*t ^ 3 - 2688*t ^ 2 - 14848*t + 53824) * hy + (64*t ^ 4 - 3968*t ^ 2 + 512*t + 37184) * ht
  linear_combination cancel_left (pow_ne_zero _ h2) hG

omit hY2 hX3 hY3 in
theorem seven_dbl_x {l1 : κ} (hl1 : l1 * (2 * y) = 3 * t ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hy0 : y ≠ 0) :
    l1 ^ 2 - t - t = X2 := by
  have hG : ((2 : κ) ^ 4 * y ^ 2) * (l1 ^ 2 - t - t - X2) = 0 := by
    linear_combination (12*t ^ 2 + 8*y*l1 - 140) * hl1 + (-4*y ^ 2) * hX2 + (4*t ^ 2 - 8*t - 28) * hy + (4*t ^ 2 - 84) * ht
  linear_combination cancel_left (mul_ne_zero (pow_ne_zero _ h2)
    (pow_ne_zero _ hy0)) hG

omit hX3 hY3 in
theorem seven_dbl_y {l1 : κ} (hl1 : l1 * (2 * y) = 3 * t ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hy0 : y ≠ 0) :
    -(l1 * (X2 - t) + y) = Y2 := by
  have hG : ((2 : κ) ^ 7 * y) * (-(l1 * (X2 - t) + y) - Y2) = 0 := by
    linear_combination (64*t - 64*X2) * hl1 + (-8*y) * hY2 + (-48*t ^ 2 + 560) * hX2 + (-8*t ^ 2 - 16*t + 248) * hy + (-8*t ^ 2 + 88*t + 224) * ht
  linear_combination cancel_left (mul_ne_zero (pow_ne_zero _ h2) hy0) hG

omit hY3 in
theorem seven_add_x {l2 : κ} (hl2 : l2 * (X2 - t) = Y2 - y) (h2 : (2 : κ) ≠ 0) (hX2t : X2 ≠ t) :
    l2 ^ 2 - X2 - t = X3 := by
  have hG : ((2 : κ) ^ 16 * (X2 - t) ^ 2) * (l2 ^ 2 - X2 - t - X3) = 0 := by
    linear_combination (-65536*t*l2 + 65536*X2*l2 - 65536*y + 65536*Y2) * hl2 + (256*t ^ 2*y + 512*t*y - 20224*y + 4096*Y2) * hY2 + (-1024*t ^ 4 - 16384*t ^ 3 + 4096*t ^ 2*X2 + 4096*t ^ 2*X3 - 30720*t ^ 2 + 40960*t*X2 - 16384*X2 ^ 2 + 57344*t*X3 - 16384*X2*X3 + 114688*t - 28672*X2 - 28672*X3 - 50176) * hX2 + (-1024*t ^ 4 - 20480*t ^ 3 - 88064*t ^ 2 + 143360*t - 50176) * hX3 + (256*t ^ 4 + 1024*t ^ 3 - 31232*t ^ 2 - 64512*t + 1016064) * hy + (256*t ^ 4 - 768*t ^ 3 - 29440*t ^ 2 + 116480*t + 1078784) * ht
  linear_combination cancel_left (mul_ne_zero (pow_ne_zero _ h2)
    (pow_ne_zero _ (sub_ne_zero.mpr hX2t))) hG

omit hy in
theorem seven_add_y {l2 : κ} (hl2 : l2 * (X2 - t) = Y2 - y) (h2 : (2 : κ) ≠ 0) (hX2t : X2 ≠ t) :
    -(l2 * (X3 - X2) + Y2) = Y3 := by
  have hG : ((2 : κ) ^ 11 * (X2 - t)) * (-(l2 * (X3 - X2) + Y2) - Y3) = 0 := by
    linear_combination (2048*X2 - 2048*X3) * hl2 + (128*t - 128*X3) * hY2 + (256*t - 256*X2) * hY3 + (-64*t ^ 2*y - 256*t*y + 1344*y) * hX2 + (-32*t ^ 2*y - 64*t*y + 2016*y) * hX3 + (32*t*y + 672*y) * ht
  linear_combination cancel_left (mul_ne_zero (pow_ne_zero _ h2)
    (sub_ne_zero.mpr hX2t)) hG

omit hX2 hY2 in
theorem seven_dbl3_x {l3 : κ} (hl3 : l3 * (2 * Y3) = 3 * X3 ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hY30 : Y3 ≠ 0) :
    l3 ^ 2 - X3 - X3 = t := by
  have hG : ((2 : κ) ^ 16 * Y3 ^ 2) * (l3 ^ 2 - X3 - X3 - t) = 0 := by
    linear_combination (49152*X3 ^ 2 + 32768*Y3*l3 - 573440) * hl3 + (-1024*t ^ 3*y - 2048*t ^ 2*y*X3 - 4096*t ^ 2*y - 8192*t*y*X3 + 29696*t*y + 59392*y*X3 - 8192*t*Y3 - 16384*X3*Y3) * hY3 + (576*t ^ 6 - 512*t ^ 4*y ^ 2 + 3456*t ^ 5 - 4096*t ^ 3*y ^ 2 + 2304*t ^ 4*X3 - 53568*t ^ 4 + 21504*t ^ 2*y ^ 2 + 9216*t ^ 3*X3 + 9216*t ^ 2*X3 ^ 2 - 237312*t ^ 3 + 118784*t*y ^ 2 - 152064*t ^ 2*X3 + 18432*t*X3 ^ 2 + 36864*X3 ^ 3 + 1659840*t ^ 2 - 430592*y ^ 2 - 322560*t*X3 - 322560*X3 ^ 2 + 3803520*t + 1962240*X3 - 17169600) * hX3 + (-512*t ^ 6 - 6144*t ^ 5 + 23040*t ^ 4 + 348160*t ^ 3 - 708096*t ^ 2 - 5879808*t + 15070720) * hy + (-512*t ^ 6 - 1984*t ^ 5 + 48704*t ^ 4 + 117376*t ^ 3 - 1357184*t ^ 2 - 865984*t + 9405760) * ht
  linear_combination cancel_left (mul_ne_zero (pow_ne_zero _ h2)
    (pow_ne_zero _ hY30)) hG

omit hX2 hY2 in
theorem seven_dbl3_y {l3 : κ} (hl3 : l3 * (2 * Y3) = 3 * X3 ^ 2 - 35) (h2 : (2 : κ) ≠ 0) (hY30 : Y3 ≠ 0) :
    -(l3 * (t - X3) + Y3) = -y := by
  have hG : ((2 : κ) ^ 13 * Y3) * (-(l3 * (t - X3) + Y3) + y) = 0 := by
    linear_combination (-4096*t + 4096*X3) * hl3 + (-128*t ^ 2*y - 512*t*y + 4736*y - 1024*Y3) * hY3 + (192*t ^ 4 + 768*t ^ 2*X3 - 14208*t ^ 2 - 1536*t*X3 + 3072*X3 ^ 2 - 26880*X3 + 199360) * hX3 + (-128*t ^ 4 - 1024*t ^ 3 + 6400*t ^ 2 + 33792*t - 137344) * hy + (-128*t ^ 4 + 64*t ^ 3 + 8128*t ^ 2 - 5952*t - 71232) * ht
  linear_combination cancel_left (mul_ne_zero (pow_ne_zero _ h2) hY30) hG

omit hy hY2 hY3 in
theorem seven_tsum (h2 : (2 : κ) ≠ 0) :
    (6 * t ^ 2 - 70) + ((6 * X2 ^ 2 - 70) + (6 * X3 ^ 2 - 70)) = 336 := by
  have hG : (2 : κ) ^ 8 * (6 * (t ^ 2 + X2 ^ 2 + X3 ^ 2) - 210 - 336) = 0 := by
    linear_combination (-96*t ^ 2 - 576*t + 384*X2 + 672) * hX2 + (96*t ^ 2 + 192*t + 384*X3 - 3360) * hX3 + (192*t + 192) * ht
  linear_combination cancel_left (pow_ne_zero _ h2) hG

theorem seven_wsum (h2 : (2 : κ) ≠ 0) :
    (4 * y ^ 2 + t * (6 * t ^ 2 - 70)) + ((4 * Y2 ^ 2 + X2 * (6 * X2 ^ 2 - 70)) +
      (4 * Y3 ^ 2 + X3 * (6 * X3 ^ 2 - 70))) = -4816 := by
  have hG : (2 : κ) ^ 26 * ((4 * y ^ 2 + t * (6 * t ^ 2 - 70)) + (4 * Y2 ^ 2 + X2 * (6 * X2 ^ 2 - 70)) +
      (4 * Y3 ^ 2 + X3 * (6 * X3 ^ 2 - 70)) + 4816) = 0 := by
    linear_combination (1048576*t ^ 2*y + 2097152*t*y - 49283072*y + 16777216*Y2) * hY2 + (4194304*t ^ 2*y + 16777216*t*y - 121634816*y + 33554432*Y3) * hY3 + (6291456*t ^ 4 + 75497472*t ^ 3 - 25165824*t ^ 2*X2 + 138412032*t ^ 2 - 150994944*t*X2 + 100663296*X2 ^ 2 - 528482304*t + 176160768*X2 - 866123776) * hX2 + (6291456*t ^ 4 + 25165824*t ^ 3 + 25165824*t ^ 2*X3 - 415236096*t ^ 2 + 50331648*t*X3 + 100663296*X3 ^ 2 - 880803840*t - 880803840*X3 + 6532628480) * hX3 + (5242880*t ^ 4 + 37748736*t ^ 3 - 270532608*t ^ 2 - 1170210816*t + 6112149504) * hy + (5242880*t ^ 4 + 1048576*t ^ 3 - 426770432*t ^ 2 - 651165696*t + 5609881600) * ht
  linear_combination cancel_left (pow_ne_zero _ h2) hG

omit hy hY2 hY3 in
theorem seven_factor (h2 : (2 : κ) ≠ 0) (x : κ) :
    (x - t) * (x - X2) * (x - X3) = x ^ 3 + 7 * x ^ 2 - 21 * x - 91 := by
  have hG : (2 : κ) ^ 4 * ((x - t) * (x - X2) * (x - X3) - (x ^ 3 + 7 * x ^ 2 - 21 * x - 91)) = 0 := by
    linear_combination (-4*t*X3 + 4*t*x + 4*X3*x - 4*x ^ 2) * hX2 + (t ^ 3 - t ^ 2*x + 6*t ^ 2 - 2*t*x - 4*x ^ 2 - 7*t + 7*x) * hX3 + (t ^ 2 - t*x + t - x - 16) * ht
  linear_combination cancel_left (pow_ne_zero _ h2) hG

set_option maxHeartbeats 4000000 in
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
    linear_combination (1048576*t ^ 4*y*X3 ^ 2 - 2097152*t ^ 4*y*X3*x - 2097152*t ^ 3*y*X3 ^ 2*x + 1048576*t ^ 4*y*x ^ 2 + 4194304*t ^ 3*y*X3*x ^ 2 + 1048576*t ^ 2*y*X3 ^ 2*x ^ 2 - 2097152*t ^ 3*y*x ^ 3 - 2097152*t ^ 2*y*X3*x ^ 3 + 1048576*t ^ 2*y*x ^ 4 + 2097152*t ^ 3*y*X3 ^ 2 - 4194304*t ^ 3*y*X3*x - 4194304*t ^ 2*y*X3 ^ 2*x + 2097152*t ^ 3*y*x ^ 2 + 8388608*t ^ 2*y*X3*x ^ 2 + 2097152*t*y*X3 ^ 2*x ^ 2 - 4194304*t ^ 2*y*x ^ 3 - 4194304*t*y*X3*x ^ 3 + 2097152*t*y*x ^ 4 - 49283072*t ^ 2*y*X3 ^ 2 + 16777216*t ^ 2*Y2*X3 ^ 2 + 98566144*t ^ 2*y*X3*x - 33554432*t ^ 2*Y2*X3*x + 98566144*t*y*X3 ^ 2*x - 33554432*t*Y2*X3 ^ 2*x - 49283072*t ^ 2*y*x ^ 2 + 16777216*t ^ 2*Y2*x ^ 2 - 197132288*t*y*X3*x ^ 2 + 67108864*t*Y2*X3*x ^ 2 - 49283072*y*X3 ^ 2*x ^ 2 + 16777216*Y2*X3 ^ 2*x ^ 2 + 98566144*t*y*x ^ 3 - 33554432*t*Y2*x ^ 3 + 98566144*y*X3*x ^ 3 - 33554432*Y2*X3*x ^ 3 - 49283072*y*x ^ 4 + 16777216*Y2*x ^ 4) * hY2 + (4194304*t ^ 4*y*X2 ^ 2 - 8388608*t ^ 4*y*X2*x - 8388608*t ^ 3*y*X2 ^ 2*x + 4194304*t ^ 4*y*x ^ 2 + 16777216*t ^ 3*y*X2*x ^ 2 + 4194304*t ^ 2*y*X2 ^ 2*x ^ 2 - 8388608*t ^ 3*y*x ^ 3 - 8388608*t ^ 2*y*X2*x ^ 3 + 4194304*t ^ 2*y*x ^ 4 + 16777216*t ^ 3*y*X2 ^ 2 - 33554432*t ^ 3*y*X2*x - 33554432*t ^ 2*y*X2 ^ 2*x + 16777216*t ^ 3*y*x ^ 2 + 67108864*t ^ 2*y*X2*x ^ 2 + 16777216*t*y*X2 ^ 2*x ^ 2 - 33554432*t ^ 2*y*x ^ 3 - 33554432*t*y*X2*x ^ 3 + 16777216*t*y*x ^ 4 - 121634816*t ^ 2*y*X2 ^ 2 + 33554432*t ^ 2*X2 ^ 2*Y3 + 243269632*t ^ 2*y*X2*x + 243269632*t*y*X2 ^ 2*x - 67108864*t ^ 2*X2*Y3*x - 67108864*t*X2 ^ 2*Y3*x - 121634816*t ^ 2*y*x ^ 2 - 486539264*t*y*X2*x ^ 2 - 121634816*y*X2 ^ 2*x ^ 2 + 33554432*t ^ 2*Y3*x ^ 2 + 134217728*t*X2*Y3*x ^ 2 + 33554432*X2 ^ 2*Y3*x ^ 2 + 243269632*t*y*x ^ 3 + 243269632*y*X2*x ^ 3 - 67108864*t*Y3*x ^ 3 - 67108864*X2*Y3*x ^ 3 - 121634816*y*x ^ 4 + 33554432*Y3*x ^ 4) * hY3 + (-262144*t ^ 8*y ^ 2 + 524288*t ^ 7*y ^ 2*x - 262144*t ^ 6*y ^ 2*x ^ 2 - 3670016*t ^ 7*y ^ 2 + 1048576*t ^ 6*y ^ 2*X2 + 5242880*t ^ 6*y ^ 2*x - 2097152*t ^ 5*y ^ 2*X2*x + 524288*t ^ 5*y ^ 2*x ^ 2 + 1048576*t ^ 4*y ^ 2*X2*x ^ 2 - 2097152*t ^ 4*y ^ 2*x ^ 3 + 262144*t ^ 6*y ^ 2 + 8388608*t ^ 5*y ^ 2*X2 - 6291456*t ^ 6*X3 ^ 2 - 17301504*t ^ 5*y ^ 2*x - 16777216*t ^ 4*y ^ 2*X2*x + 12582912*t ^ 6*X3*x + 12582912*t ^ 5*X3 ^ 2*x - 6291456*t ^ 6*x ^ 2 + 33816576*t ^ 4*y ^ 2*x ^ 2 + 8388608*t ^ 3*y ^ 2*X2*x ^ 2 - 25165824*t ^ 5*X3*x ^ 2 - 6291456*t ^ 4*X3 ^ 2*x ^ 2 + 12582912*t ^ 5*x ^ 3 - 16777216*t ^ 3*y ^ 2*x ^ 3 + 12582912*t ^ 4*X3*x ^ 3 - 6291456*t ^ 4*x ^ 4 + 141557760*t ^ 5*y ^ 2 - 44040192*t ^ 4*y ^ 2*X2 - 50331648*t ^ 5*X3 ^ 2 + 25165824*t ^ 4*X2*X3 ^ 2 + 25165824*t ^ 4*X3 ^ 3 - 195035136*t ^ 4*y ^ 2*x + 88080384*t ^ 3*y ^ 2*X2*x + 100663296*t ^ 5*X3*x - 50331648*t ^ 4*X2*X3*x + 71303168*t ^ 4*X3 ^ 2*x - 50331648*t ^ 3*X2*X3 ^ 2*x - 50331648*t ^ 3*X3 ^ 3*x - 50331648*t ^ 5*x ^ 2 - 34603008*t ^ 3*y ^ 2*x ^ 2 + 25165824*t ^ 4*X2*x ^ 2 - 44040192*t ^ 2*y ^ 2*X2*x ^ 2 - 192937984*t ^ 4*X3*x ^ 2 + 100663296*t ^ 3*X2*X3*x ^ 2 + 33554432*t ^ 3*X3 ^ 2*x ^ 2 + 25165824*t ^ 2*X2*X3 ^ 2*x ^ 2 + 25165824*t ^ 2*X3 ^ 3*x ^ 2 + 96468992*t ^ 4*x ^ 3 + 88080384*t ^ 2*y ^ 2*x ^ 3 - 50331648*t ^ 3*X2*x ^ 3 + 33554432*t ^ 3*X3*x ^ 3 - 50331648*t ^ 2*X2*X3*x ^ 3 - 54525952*t ^ 2*X3 ^ 2*x ^ 3 - 16777216*t ^ 3*x ^ 4 + 25165824*t ^ 2*X2*x ^ 4 + 58720256*t ^ 2*X3*x ^ 4 - 29360128*t ^ 2*x ^ 5 + 67371008*t ^ 4*y ^ 2 - 243269632*t ^ 3*y ^ 2*X2 + 12582912*t ^ 4*X3 ^ 2 - 16777216*t ^ 2*y ^ 2*X3 ^ 2 + 50331648*t ^ 3*X2*X3 ^ 2 - 100663296*t ^ 2*X2 ^ 2*X3 ^ 2 + 150994944*t ^ 3*X3 ^ 3 - 100663296*t ^ 2*X2*X3 ^ 3 + 351797248*t ^ 3*y ^ 2*x + 486539264*t ^ 2*y ^ 2*X2*x - 25165824*t ^ 4*X3*x + 33554432*t ^ 2*y ^ 2*X3*x - 100663296*t ^ 3*X2*X3*x + 201326592*t ^ 2*X2 ^ 2*X3*x + 16777216*t ^ 2*X2*X3 ^ 2*x + 201326592*t*X2 ^ 2*X3 ^ 2*x - 100663296*t ^ 2*X3 ^ 3*x + 201326592*t*X2*X3 ^ 3*x + 12582912*t ^ 4*x ^ 2 - 922484736*t ^ 2*y ^ 2*x ^ 2 + 50331648*t ^ 3*X2*x ^ 2 - 243269632*t*y ^ 2*X2*x ^ 2 - 100663296*t ^ 2*X2 ^ 2*x ^ 2 - 301989888*t ^ 3*X3*x ^ 2 + 167772160*t ^ 2*X2*X3*x ^ 2 - 402653184*t*X2 ^ 2*X3*x ^ 2 + 79691776*t ^ 2*X3 ^ 2*x ^ 2 - 285212672*t*X2*X3 ^ 2*x ^ 2 - 100663296*X2 ^ 2*X3 ^ 2*x ^ 2 - 251658240*t*X3 ^ 3*x ^ 2 - 100663296*X2*X3 ^ 3*x ^ 2 + 150994944*t ^ 3*x ^ 3 + 486539264*t*y ^ 2*x ^ 3 - 83886080*t ^ 2*X2*x ^ 3 + 201326592*t*X2 ^ 2*x ^ 3 + 41943040*t ^ 2*X3*x ^ 3 + 167772160*t*X2*X3*x ^ 3 + 201326592*X2 ^ 2*X3*x ^ 3 + 142606336*t*X3 ^ 2*x ^ 3 + 218103808*X2*X3 ^ 2*x ^ 3 + 201326592*X3 ^ 3*x ^ 3 - 20971520*t ^ 2*x ^ 4 - 83886080*t*X2*x ^ 4 - 100663296*X2 ^ 2*x ^ 4 + 218103808*t*X3*x ^ 4 - 234881024*X2*X3*x ^ 4 - 234881024*X3 ^ 2*x ^ 4 - 109051904*t*x ^ 5 + 117440512*X2*x ^ 5 + 67108864*X3*x ^ 5 - 33554432*x ^ 6 - 1748500480*t ^ 3*y ^ 2 + 881852416*t ^ 2*y ^ 2*X2 - 293601280*t ^ 4*X3 + 58720256*t ^ 3*X3 ^ 2 - 100663296*t*y ^ 2*X3 ^ 2 - 176160768*t ^ 2*X2*X3 ^ 2 + 67108864*y ^ 2*X2*X3 ^ 2 - 176160768*t ^ 2*X3 ^ 3 + 293601280*t ^ 4*x + 1733296128*t ^ 2*y ^ 2*x - 1763704832*t*y ^ 2*X2*x + 469762048*t ^ 3*X3*x + 201326592*t*y ^ 2*X3*x + 352321536*t ^ 2*X2*X3*x - 134217728*y ^ 2*X2*X3*x - 205520896*t ^ 2*X3 ^ 2*x - 134217728*y ^ 2*X3 ^ 2*x + 352321536*t*X2*X3 ^ 2*x + 352321536*t*X3 ^ 3*x - 528482304*t ^ 3*x ^ 2 + 1678245888*t*y ^ 2*x ^ 2 - 176160768*t ^ 2*X2*x ^ 2 + 948961280*y ^ 2*X2*x ^ 2 + 469762048*t ^ 2*X3*x ^ 2 + 268435456*y ^ 2*X3*x ^ 2 - 704643072*t*X2*X3*x ^ 2 - 234881024*t*X3 ^ 2*x ^ 2 - 176160768*X2*X3 ^ 2*x ^ 2 - 176160768*X3 ^ 3*x ^ 2 - 88080384*t ^ 2*x ^ 3 - 1897922560*y ^ 2*x ^ 3 + 352321536*t*X2*x ^ 3 - 234881024*t*X3*x ^ 3 + 352321536*X2*X3*x ^ 3 + 381681664*X3 ^ 2*x ^ 3 + 117440512*t*x ^ 4 - 176160768*X2*x ^ 4 - 411041792*X3*x ^ 4 + 205520896*x ^ 5 + 1543241728*t ^ 2*y ^ 2 - 1761607680*t ^ 3*X3 + 1174405120*t ^ 2*X2*X3 - 895483904*t ^ 2*X3 ^ 2 + 117440512*y ^ 2*X3 ^ 2 + 1174405120*t*X2*X3 ^ 2 + 1761607680*t ^ 3*x - 3086483456*t*y ^ 2*x - 1174405120*t ^ 2*X2*x + 2965372928*t ^ 2*X3*x - 234881024*y ^ 2*X3*x - 4697620480*t*X2*X3*x - 2319450112*t*X3 ^ 2*x - 1174405120*X2*X3 ^ 2*x - 2069889024*t ^ 2*x ^ 2 + 1660682240*y ^ 2*x ^ 2 + 3523215360*t*X2*x ^ 2 + 7574913024*t*X3*x ^ 2 + 3523215360*X2*X3*x ^ 2 + 3214934016*X3 ^ 2*x ^ 2 - 5255462912*t*x ^ 3 - 2348810240*X2*x ^ 3 - 8778678272*X3*x ^ 3 + 5563744256*x ^ 4 + 2055208960*t ^ 2*X3 + 2055208960*t*X3 ^ 2 - 2055208960*t ^ 2*x - 8220835840*t*X3*x - 2055208960*X3 ^ 2*x + 6165626880*t*x ^ 2 + 6165626880*X3*x ^ 2 - 4110417920*x ^ 3) * hX2 + (65536*t ^ 8*y ^ 2 - 131072*t ^ 7*y ^ 2*x + 65536*t ^ 6*y ^ 2*x ^ 2 + 393216*t ^ 7*y ^ 2 + 262144*t ^ 6*y ^ 2*X3 - 4456448*t ^ 8*x - 1310720*t ^ 6*y ^ 2*x - 524288*t ^ 5*y ^ 2*X3*x + 7340032*t ^ 7*x ^ 2 + 1441792*t ^ 5*y ^ 2*x ^ 2 + 262144*t ^ 4*y ^ 2*X3*x ^ 2 - 2883584*t ^ 6*x ^ 3 - 524288*t ^ 4*y ^ 2*x ^ 3 + 11010048*t ^ 8 - 6619136*t ^ 6*y ^ 2 + 1048576*t ^ 5*y ^ 2*X3 - 6291456*t ^ 6*X3 ^ 2 - 84410368*t ^ 7*x + 13238272*t ^ 5*y ^ 2*x - 5242880*t ^ 6*X3*x - 2097152*t ^ 4*y ^ 2*X3*x + 12582912*t ^ 5*X3 ^ 2*x + 107479040*t ^ 6*x ^ 2 - 3473408*t ^ 4*y ^ 2*x ^ 2 + 4194304*t ^ 5*X3*x ^ 2 + 1048576*t ^ 3*y ^ 2*X3*x ^ 2 - 6291456*t ^ 4*X3 ^ 2*x ^ 2 - 27787264*t ^ 5*x ^ 3 - 2097152*t ^ 3*y ^ 2*x ^ 3 + 1048576*t ^ 4*X3*x ^ 3 - 6291456*t ^ 4*x ^ 4 + 172490752*t ^ 7 - 18612224*t ^ 5*y ^ 2 + 44040192*t ^ 6*X3 - 19398656*t ^ 4*y ^ 2*X3 - 75497472*t ^ 5*X3 ^ 2 - 375652352*t ^ 6*x + 113770496*t ^ 4*y ^ 2*x - 150994944*t ^ 5*X3*x + 47185920*t ^ 3*y ^ 2*X3*x + 100663296*t ^ 4*X3 ^ 2*x + 276824064*t ^ 5*x ^ 2 - 127664128*t ^ 3*y ^ 2*x ^ 2 + 77594624*t ^ 4*X3*x ^ 2 - 23592960*t ^ 2*y ^ 2*X3*x ^ 2 + 25165824*t ^ 3*X3 ^ 2*x ^ 2 + 22806528*t ^ 4*x ^ 3 + 47185920*t ^ 2*y ^ 2*x ^ 3 - 4194304*t ^ 3*X3*x ^ 3 - 50331648*t ^ 2*X3 ^ 2*x ^ 3 - 109051904*t ^ 3*x ^ 4 + 33554432*t ^ 2*X3*x ^ 4 + 12582912*t ^ 2*x ^ 5 + 378011648*t ^ 6 + 338100224*t ^ 4*y ^ 2 + 601882624*t ^ 5*X3 + 1048576*t ^ 3*y ^ 2*X3 - 138412032*t ^ 4*X3 ^ 2 + 1198522368*t ^ 5*x - 588120064*t ^ 3*y ^ 2*x - 893386752*t ^ 4*X3*x + 132120576*t ^ 2*y ^ 2*X3*x - 25165824*t ^ 3*X3 ^ 2*x - 1690828800*t ^ 4*x ^ 2 + 79101952*t ^ 2*y ^ 2*x ^ 2 - 184549376*t ^ 3*X3*x ^ 2 - 49283072*t*y ^ 2*X3*x ^ 2 + 364904448*t ^ 2*X3 ^ 2*x ^ 2 + 621805568*t ^ 3*x ^ 3 + 98566144*t*y ^ 2*x ^ 3 + 291504128*t ^ 2*X3*x ^ 3 - 100663296*t*X3 ^ 2*x ^ 3 - 499122176*t ^ 2*x ^ 4 + 67108864*t*X3*x ^ 4 - 100663296*X3 ^ 2*x ^ 4 + 25165824*t*x ^ 5 + 117440512*X3*x ^ 5 - 33554432*x ^ 6 - 4569169920*t ^ 5 + 238419968*t ^ 3*y ^ 2 + 1556086784*t ^ 4*X3 + 671350784*t ^ 2*y ^ 2*X3 + 528482304*t ^ 3*X3 ^ 2 + 9015394304*t ^ 4*x - 3035889664*t ^ 2*y ^ 2*x + 910163968*t ^ 3*X3*x - 956825600*t*y ^ 2*X3*x - 704643072*t ^ 2*X3 ^ 2*x - 3427794944*t ^ 3*x ^ 2 + 2667970560*t*y ^ 2*x ^ 2 - 3670016000*t ^ 2*X3*x ^ 2 + 646184960*y ^ 2*X3*x ^ 2 - 176160768*t*X3 ^ 2*x ^ 2 - 754188288*t ^ 2*x ^ 3 - 1292369920*y ^ 2*x ^ 3 + 734003200*t*X3*x ^ 3 + 352321536*X3 ^ 2*x ^ 3 + 645922816*t*x ^ 4 + 469762048*X3*x ^ 4 - 910163968*x ^ 5 - 14412152832*t ^ 4 - 5999099904*t ^ 2*y ^ 2 - 3846176768*t ^ 3*X3 - 352321536*t*y ^ 2*X3 - 308281344*t ^ 2*X3 ^ 2 - 6661079040*t ^ 3*x + 8959426560*t*y ^ 2*x + 8932818944*t ^ 2*X3*x - 234881024*y ^ 2*X3*x + 616562688*t*X3 ^ 2*x + 25473581056*t ^ 2*x ^ 2 - 5184356352*y ^ 2*x ^ 2 - 322961408*t*X3*x ^ 2 - 308281344*X3 ^ 2*x ^ 2 - 5442633728*t*x ^ 3 - 4763680768*X3*x ^ 3 + 1042284544*x ^ 4 + 27411349504*t ^ 3 + 3185573888*t*y ^ 2 - 1952448512*t ^ 2*X3 + 205520896*y ^ 2*X3 - 64726237184*t ^ 2*x + 1644167168*y ^ 2*x - 6371147776*t*X3*x + 10995367936*t*x ^ 2 + 8323596288*X3*x ^ 2 + 26319519744*x ^ 3 + 22478848000*t ^ 2 - 1798307840*y ^ 2 + 3596615680*t*X3 + 39562772480*t*x - 3596615680*X3*x - 62041620480*x ^ 2 - 31470387200*t + 31470387200*x) * hX3 + (327680*t ^ 10 - 655360*t ^ 9*x + 327680*t ^ 8*x ^ 2 + 5767168*t ^ 9 - 9961472*t ^ 8*x + 2621440*t ^ 7*x ^ 2 + 1572864*t ^ 6*x ^ 3 + 11796480*t ^ 8 + 4718592*t ^ 7*x - 36438016*t ^ 6*x ^ 2 + 15728640*t ^ 5*x ^ 3 + 5242880*t ^ 4*x ^ 4 - 214433792*t ^ 7 + 521666560*t ^ 6*x - 311951360*t ^ 5*x ^ 2 - 16252928*t ^ 4*x ^ 3 + 37748736*t ^ 3*x ^ 4 - 382337024*t ^ 6 - 126615552*t ^ 5*x + 1041629184*t ^ 4*x ^ 2 - 325058560*t ^ 3*x ^ 3 - 270532608*t ^ 2*x ^ 4 + 3901227008*t ^ 5 - 13403422720*t ^ 4*x + 9738649600*t ^ 3*x ^ 2 - 811073536*t ^ 2*x ^ 3 - 1170210816*t*x ^ 4 - 7936409600*t ^ 4 + 18621136896*t ^ 3*x - 14960820224*t ^ 2*x ^ 2 - 2928672768*t*x ^ 3 + 6112149504*x ^ 4 - 38656278528*t ^ 3 + 156471132160*t ^ 2*x - 101964054528*t*x ^ 2 + 31947489280*x ^ 3 + 225344028672*t ^ 2 - 331896979456*t*x + 193077248000*x ^ 2 - 115091701760*t - 57545850880*x + 62940774400) * hy + (327680*t ^ 10 - 655360*t ^ 9*x + 327680*t ^ 8*x ^ 2 + 3473408*t ^ 9 - 5373952*t ^ 8*x + 327680*t ^ 7*x ^ 2 + 1572864*t ^ 6*x ^ 3 - 17104896*t ^ 8 + 47054848*t ^ 7*x - 35979264*t ^ 6*x ^ 2 + 1835008*t ^ 5*x ^ 3 + 5242880*t ^ 4*x ^ 4 - 214892544*t ^ 7 + 339345408*t ^ 6*x - 18808832*t ^ 5*x ^ 2 - 97255424*t ^ 4*x ^ 3 + 1048576*t ^ 3*x ^ 4 + 295239680*t ^ 6 - 1580335104*t ^ 5*x + 1788936192*t ^ 4*x ^ 2 - 271056896*t ^ 3*x ^ 3 - 418381824*t ^ 2*x ^ 4 + 41943040*t*x ^ 5 + 2452029440*t ^ 5 - 6252003328*t ^ 4*x + 3382640640*t ^ 3*x ^ 2 - 763363328*t ^ 2*x ^ 3 + 3145728*t*x ^ 4 + 41943040*x ^ 5 - 13909819392*t ^ 4 + 37653446656*t ^ 3*x - 25066668032*t ^ 2*x ^ 2 + 390856704*t*x ^ 3 + 6121586688*x ^ 4 + 1217069056*t ^ 3 + 65220771840*t ^ 2*x - 52475265024*t*x ^ 2 + 26884702208*x ^ 3 + 201815097344*t ^ 2 - 304903094272*t*x + 95535104000*x ^ 2 - 55567712256*t - 260574806016*x - 243850543104) * ht
  linear_combination cancel_left (pow_ne_zero _ h2) hG

set_option maxHeartbeats 8000000 in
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
    linear_combination (-2097152*t ^ 5*y*X3 ^ 3*w + 6291456*t ^ 5*y*X3 ^ 2*x*w + 6291456*t ^ 4*y*X3 ^ 3*x*w - 6291456*t ^ 5*y*X3*x ^ 2*w - 18874368*t ^ 4*y*X3 ^ 2*x ^ 2*w - 6291456*t ^ 3*y*X3 ^ 3*x ^ 2*w + 2097152*t ^ 5*y*x ^ 3*w + 18874368*t ^ 4*y*X3*x ^ 3*w + 18874368*t ^ 3*y*X3 ^ 2*x ^ 3*w + 2097152*t ^ 2*y*X3 ^ 3*x ^ 3*w - 6291456*t ^ 4*y*x ^ 4*w - 18874368*t ^ 3*y*X3*x ^ 4*w - 6291456*t ^ 2*y*X3 ^ 2*x ^ 4*w + 6291456*t ^ 3*y*x ^ 5*w + 6291456*t ^ 2*y*X3*x ^ 5*w - 2097152*t ^ 2*y*x ^ 6*w - 4194304*t ^ 4*y*X3 ^ 3*w + 12582912*t ^ 4*y*X3 ^ 2*x*w + 12582912*t ^ 3*y*X3 ^ 3*x*w - 12582912*t ^ 4*y*X3*x ^ 2*w - 37748736*t ^ 3*y*X3 ^ 2*x ^ 2*w - 12582912*t ^ 2*y*X3 ^ 3*x ^ 2*w + 4194304*t ^ 4*y*x ^ 3*w + 37748736*t ^ 3*y*X3*x ^ 3*w + 37748736*t ^ 2*y*X3 ^ 2*x ^ 3*w + 4194304*t*y*X3 ^ 3*x ^ 3*w - 12582912*t ^ 3*y*x ^ 4*w - 37748736*t ^ 2*y*X3*x ^ 4*w - 12582912*t*y*X3 ^ 2*x ^ 4*w + 12582912*t ^ 2*y*x ^ 5*w + 12582912*t*y*X3*x ^ 5*w - 4194304*t*y*x ^ 6*w + 98566144*t ^ 3*y*X3 ^ 3*w - 33554432*t ^ 3*Y2*X3 ^ 3*w - 295698432*t ^ 3*y*X3 ^ 2*x*w + 100663296*t ^ 3*Y2*X3 ^ 2*x*w - 295698432*t ^ 2*y*X3 ^ 3*x*w + 100663296*t ^ 2*Y2*X3 ^ 3*x*w + 295698432*t ^ 3*y*X3*x ^ 2*w - 100663296*t ^ 3*Y2*X3*x ^ 2*w + 887095296*t ^ 2*y*X3 ^ 2*x ^ 2*w - 301989888*t ^ 2*Y2*X3 ^ 2*x ^ 2*w + 295698432*t*y*X3 ^ 3*x ^ 2*w - 100663296*t*Y2*X3 ^ 3*x ^ 2*w - 98566144*t ^ 3*y*x ^ 3*w + 33554432*t ^ 3*Y2*x ^ 3*w - 887095296*t ^ 2*y*X3*x ^ 3*w + 301989888*t ^ 2*Y2*X3*x ^ 3*w - 887095296*t*y*X3 ^ 2*x ^ 3*w + 301989888*t*Y2*X3 ^ 2*x ^ 3*w - 98566144*y*X3 ^ 3*x ^ 3*w + 33554432*Y2*X3 ^ 3*x ^ 3*w + 295698432*t ^ 2*y*x ^ 4*w - 100663296*t ^ 2*Y2*x ^ 4*w + 887095296*t*y*X3*x ^ 4*w - 301989888*t*Y2*X3*x ^ 4*w + 295698432*y*X3 ^ 2*x ^ 4*w - 100663296*Y2*X3 ^ 2*x ^ 4*w - 295698432*t*y*x ^ 5*w + 100663296*t*Y2*x ^ 5*w - 295698432*y*X3*x ^ 5*w + 100663296*Y2*X3*x ^ 5*w + 98566144*y*x ^ 6*w - 33554432*Y2*x ^ 6*w) * hY2 + (-8388608*t ^ 5*y*X2 ^ 3*w + 25165824*t ^ 5*y*X2 ^ 2*x*w + 25165824*t ^ 4*y*X2 ^ 3*x*w - 25165824*t ^ 5*y*X2*x ^ 2*w - 75497472*t ^ 4*y*X2 ^ 2*x ^ 2*w - 25165824*t ^ 3*y*X2 ^ 3*x ^ 2*w + 8388608*t ^ 5*y*x ^ 3*w + 75497472*t ^ 4*y*X2*x ^ 3*w + 75497472*t ^ 3*y*X2 ^ 2*x ^ 3*w + 8388608*t ^ 2*y*X2 ^ 3*x ^ 3*w - 25165824*t ^ 4*y*x ^ 4*w - 75497472*t ^ 3*y*X2*x ^ 4*w - 25165824*t ^ 2*y*X2 ^ 2*x ^ 4*w + 25165824*t ^ 3*y*x ^ 5*w + 25165824*t ^ 2*y*X2*x ^ 5*w - 8388608*t ^ 2*y*x ^ 6*w - 33554432*t ^ 4*y*X2 ^ 3*w + 100663296*t ^ 4*y*X2 ^ 2*x*w + 100663296*t ^ 3*y*X2 ^ 3*x*w - 100663296*t ^ 4*y*X2*x ^ 2*w - 301989888*t ^ 3*y*X2 ^ 2*x ^ 2*w - 100663296*t ^ 2*y*X2 ^ 3*x ^ 2*w + 33554432*t ^ 4*y*x ^ 3*w + 301989888*t ^ 3*y*X2*x ^ 3*w + 301989888*t ^ 2*y*X2 ^ 2*x ^ 3*w + 33554432*t*y*X2 ^ 3*x ^ 3*w - 100663296*t ^ 3*y*x ^ 4*w - 301989888*t ^ 2*y*X2*x ^ 4*w - 100663296*t*y*X2 ^ 2*x ^ 4*w + 100663296*t ^ 2*y*x ^ 5*w + 100663296*t*y*X2*x ^ 5*w - 33554432*t*y*x ^ 6*w + 243269632*t ^ 3*y*X2 ^ 3*w - 67108864*t ^ 3*X2 ^ 3*Y3*w - 729808896*t ^ 3*y*X2 ^ 2*x*w - 729808896*t ^ 2*y*X2 ^ 3*x*w + 201326592*t ^ 3*X2 ^ 2*Y3*x*w + 201326592*t ^ 2*X2 ^ 3*Y3*x*w + 729808896*t ^ 3*y*X2*x ^ 2*w + 2189426688*t ^ 2*y*X2 ^ 2*x ^ 2*w + 729808896*t*y*X2 ^ 3*x ^ 2*w - 201326592*t ^ 3*X2*Y3*x ^ 2*w - 603979776*t ^ 2*X2 ^ 2*Y3*x ^ 2*w - 201326592*t*X2 ^ 3*Y3*x ^ 2*w - 243269632*t ^ 3*y*x ^ 3*w - 2189426688*t ^ 2*y*X2*x ^ 3*w - 2189426688*t*y*X2 ^ 2*x ^ 3*w - 243269632*y*X2 ^ 3*x ^ 3*w + 67108864*t ^ 3*Y3*x ^ 3*w + 603979776*t ^ 2*X2*Y3*x ^ 3*w + 603979776*t*X2 ^ 2*Y3*x ^ 3*w + 67108864*X2 ^ 3*Y3*x ^ 3*w + 729808896*t ^ 2*y*x ^ 4*w + 2189426688*t*y*X2*x ^ 4*w + 729808896*y*X2 ^ 2*x ^ 4*w - 201326592*t ^ 2*Y3*x ^ 4*w - 603979776*t*X2*Y3*x ^ 4*w - 201326592*X2 ^ 2*Y3*x ^ 4*w - 729808896*t*y*x ^ 5*w - 729808896*y*X2*x ^ 5*w + 201326592*t*Y3*x ^ 5*w + 201326592*X2*Y3*x ^ 5*w + 243269632*y*x ^ 6*w - 67108864*Y3*x ^ 6*w) * hY3 + (-131072*t ^ 11*y ^ 2*w + 393216*t ^ 10*y ^ 2*x*w - 393216*t ^ 9*y ^ 2*x ^ 2*w + 131072*t ^ 8*y ^ 2*x ^ 3*w - 2621440*t ^ 10*y ^ 2*w + 524288*t ^ 9*y ^ 2*X2*w + 6291456*t ^ 9*y ^ 2*x*w - 1572864*t ^ 8*y ^ 2*X2*x*w - 3145728*t ^ 8*y ^ 2*x ^ 2*w + 1572864*t ^ 7*y ^ 2*X2*x ^ 2*w - 2097152*t ^ 7*y ^ 2*x ^ 3*w - 524288*t ^ 6*y ^ 2*X2*x ^ 3*w + 1572864*t ^ 6*y ^ 2*x ^ 4*w - 9961472*t ^ 9*y ^ 2*w + 7340032*t ^ 8*y ^ 2*X2*w - 2097152*t ^ 7*y ^ 2*X2 ^ 2*w + 7864320*t ^ 8*y ^ 2*x*w - 15728640*t ^ 7*y ^ 2*X2*x*w + 6291456*t ^ 6*y ^ 2*X2 ^ 2*x*w + 29884416*t ^ 7*y ^ 2*x ^ 2*w + 3145728*t ^ 6*y ^ 2*X2*x ^ 2*w - 6291456*t ^ 5*y ^ 2*X2 ^ 2*x ^ 2*w - 37224448*t ^ 6*y ^ 2*x ^ 3*w + 11534336*t ^ 5*y ^ 2*X2*x ^ 3*w + 2097152*t ^ 4*y ^ 2*X2 ^ 2*x ^ 3*w + 3145728*t ^ 5*y ^ 2*x ^ 4*w - 6291456*t ^ 4*y ^ 2*X2*x ^ 4*w + 6291456*t ^ 4*y ^ 2*x ^ 5*w + 84410368*t ^ 8*y ^ 2*w - 524288*t ^ 7*y ^ 2*X2*w - 16777216*t ^ 6*y ^ 2*X2 ^ 2*w + 17825792*t ^ 7*X3 ^ 3*w - 251658240*t ^ 7*y ^ 2*x*w + 51904512*t ^ 6*y ^ 2*X2*x*w + 50331648*t ^ 5*y ^ 2*X2 ^ 2*x*w - 40894464*t ^ 7*X3 ^ 2*x*w - 40894464*t ^ 6*X3 ^ 3*x*w + 198180864*t ^ 6*y ^ 2*x ^ 2*w - 152567808*t ^ 5*y ^ 2*X2*x ^ 2*w - 50331648*t ^ 4*y ^ 2*X2 ^ 2*x ^ 2*w + 34603008*t ^ 7*X3*x ^ 2*w + 84934656*t ^ 6*X3 ^ 2*x ^ 2*w + 34603008*t ^ 5*X3 ^ 3*x ^ 2*w - 11534336*t ^ 7*x ^ 3*w + 71303168*t ^ 5*y ^ 2*x ^ 3*w + 151519232*t ^ 4*y ^ 2*X2*x ^ 3*w + 16777216*t ^ 3*y ^ 2*X2 ^ 2*x ^ 3*w - 66060288*t ^ 6*X3*x ^ 3*w - 66060288*t ^ 5*X3 ^ 2*x ^ 3*w - 11534336*t ^ 4*X3 ^ 3*x ^ 3*w + 22020096*t ^ 6*x ^ 4*w - 152567808*t ^ 4*y ^ 2*x ^ 4*w - 50331648*t ^ 3*y ^ 2*X2*x ^ 4*w + 47185920*t ^ 5*X3*x ^ 4*w + 22020096*t ^ 4*X3 ^ 2*x ^ 4*w - 15728640*t ^ 5*x ^ 5*w + 50331648*t ^ 3*y ^ 2*x ^ 5*w - 15728640*t ^ 4*X3*x ^ 5*w + 5242880*t ^ 4*x ^ 6*w + 457441280*t ^ 7*y ^ 2*w - 283115520*t ^ 6*y ^ 2*X2*w + 88080384*t ^ 5*y ^ 2*X2 ^ 2*w + 213909504*t ^ 6*X3 ^ 3*w - 8388608*t ^ 4*y ^ 2*X3 ^ 3*w - 71303168*t ^ 5*X2*X3 ^ 3*w - 522977280*t ^ 6*y ^ 2*x*w + 585105408*t ^ 5*y ^ 2*X2*x*w - 264241152*t ^ 4*y ^ 2*X2 ^ 2*x*w - 490733568*t ^ 6*X3 ^ 2*x*w + 25165824*t ^ 4*y ^ 2*X3 ^ 2*x*w + 163577856*t ^ 5*X2*X3 ^ 2*x*w - 327155712*t ^ 5*X3 ^ 3*x*w + 163577856*t ^ 4*X2*X3 ^ 3*x*w - 911474688*t ^ 5*y ^ 2*x ^ 2*w - 56623104*t ^ 4*y ^ 2*X2*x ^ 2*w + 264241152*t ^ 3*y ^ 2*X2 ^ 2*x ^ 2*w + 415236096*t ^ 6*X3*x ^ 2*w - 25165824*t ^ 4*y ^ 2*X3*x ^ 2*w - 138412032*t ^ 5*X2*X3*x ^ 2*w + 679477248*t ^ 5*X3 ^ 2*x ^ 2*w - 339738624*t ^ 4*X2*X3 ^ 2*x ^ 2*w + 75497472*t ^ 4*X3 ^ 3*x ^ 2*w - 138412032*t ^ 3*X2*X3 ^ 3*x ^ 2*w - 138412032*t ^ 6*x ^ 3*w + 1306263552*t ^ 4*y ^ 2*x ^ 3*w + 46137344*t ^ 5*X2*x ^ 3*w - 509607936*t ^ 3*y ^ 2*X2*x ^ 3*w - 88080384*t ^ 2*y ^ 2*X2 ^ 2*x ^ 3*w - 528482304*t ^ 5*X3*x ^ 3*w + 264241152*t ^ 4*X2*X3*x ^ 3*w - 226492416*t ^ 4*X3 ^ 2*x ^ 3*w + 264241152*t ^ 3*X2*X3 ^ 2*x ^ 3*w + 125829120*t ^ 3*X3 ^ 3*x ^ 3*w + 46137344*t ^ 2*X2*X3 ^ 3*x ^ 3*w + 176160768*t ^ 5*x ^ 4*w - 56623104*t ^ 3*y ^ 2*x ^ 4*w - 88080384*t ^ 4*X2*x ^ 4*w + 264241152*t ^ 2*y ^ 2*X2*x ^ 4*w + 226492416*t ^ 4*X3*x ^ 4*w - 188743680*t ^ 3*X2*X3*x ^ 4*w - 75497472*t ^ 3*X3 ^ 2*x ^ 4*w - 88080384*t ^ 2*X2*X3 ^ 2*x ^ 4*w - 88080384*t ^ 2*X3 ^ 3*x ^ 4*w - 75497472*t ^ 4*x ^ 5*w - 264241152*t ^ 2*y ^ 2*x ^ 5*w + 62914560*t ^ 3*X2*x ^ 5*w - 75497472*t ^ 3*X3*x ^ 5*w + 62914560*t ^ 2*X2*X3*x ^ 5*w + 113246208*t ^ 2*X3 ^ 2*x ^ 5*w + 25165824*t ^ 3*x ^ 6*w - 20971520*t ^ 2*X2*x ^ 6*w - 37748736*t ^ 2*X3*x ^ 6*w + 12582912*t ^ 2*x ^ 7*w - 1167589376*t ^ 6*y ^ 2*w - 134742016*t ^ 5*y ^ 2*X2*w + 486539264*t ^ 4*y ^ 2*X2 ^ 2*w - 73400320*t ^ 7*X3*w + 318767104*t ^ 5*X3 ^ 3*w - 100663296*t ^ 3*y ^ 2*X3 ^ 3*w - 427819008*t ^ 4*X2*X3 ^ 3*w + 33554432*t ^ 2*y ^ 2*X2*X3 ^ 3*w + 285212672*t ^ 3*X2 ^ 2*X3 ^ 3*w + 73400320*t ^ 7*x*w + 3906994176*t ^ 5*y ^ 2*x*w - 1055391744*t ^ 4*y ^ 2*X2*x*w - 1459617792*t ^ 3*y ^ 2*X2 ^ 2*x*w + 220200960*t ^ 6*X3*x*w - 679477248*t ^ 5*X3 ^ 2*x*w + 301989888*t ^ 3*y ^ 2*X3 ^ 2*x*w + 981467136*t ^ 4*X2*X3 ^ 2*x*w - 100663296*t ^ 2*y ^ 2*X2*X3 ^ 2*x*w - 654311424*t ^ 3*X2 ^ 2*X3 ^ 2*x*w + 155189248*t ^ 4*X3 ^ 3*x*w - 100663296*t ^ 2*y ^ 2*X3 ^ 3*x*w + 327155712*t ^ 3*X2*X3 ^ 3*x*w - 654311424*t ^ 2*X2 ^ 2*X3 ^ 3*x*w - 220200960*t ^ 6*x ^ 2*w - 3255828480*t ^ 4*y ^ 2*x ^ 2*w + 3974627328*t ^ 3*y ^ 2*X2*x ^ 2*w + 1459617792*t ^ 2*y ^ 2*X2 ^ 2*x ^ 2*w + 320864256*t ^ 5*X3*x ^ 2*w - 301989888*t ^ 3*y ^ 2*X3*x ^ 2*w - 830472192*t ^ 4*X2*X3*x ^ 2*w + 100663296*t ^ 2*y ^ 2*X2*X3*x ^ 2*w + 553648128*t ^ 3*X2 ^ 2*X3*x ^ 2*w - 390070272*t ^ 4*X3 ^ 2*x ^ 2*w + 301989888*t ^ 2*y ^ 2*X3 ^ 2*x ^ 2*w - 679477248*t ^ 3*X2*X3 ^ 2*x ^ 2*w + 1358954496*t ^ 2*X2 ^ 2*X3 ^ 2*x ^ 2*w - 723517440*t ^ 3*X3 ^ 3*x ^ 2*w + 528482304*t ^ 2*X2*X3 ^ 3*x ^ 2*w + 553648128*t*X2 ^ 2*X3 ^ 3*x ^ 2*w + 39845888*t ^ 5*x ^ 3*w - 1897922560*t ^ 3*y ^ 2*x ^ 3*w + 276824064*t ^ 4*X2*x ^ 3*w - 4277665792*t ^ 2*y ^ 2*X2*x ^ 3*w - 184549376*t ^ 3*X2 ^ 2*x ^ 3*w - 486539264*t*y ^ 2*X2 ^ 2*x ^ 3*w + 425721856*t ^ 4*X3*x ^ 3*w - 301989888*t ^ 2*y ^ 2*X3*x ^ 3*w + 528482304*t ^ 3*X2*X3*x ^ 3*w - 1056964608*t ^ 2*X2 ^ 2*X3*x ^ 3*w + 887095296*t ^ 3*X3 ^ 2*x ^ 3*w - 679477248*t ^ 2*X2*X3 ^ 2*x ^ 3*w - 1056964608*t*X2 ^ 2*X3 ^ 2*x ^ 3*w + 274726912*t ^ 2*X3 ^ 3*x ^ 3*w - 780140544*t*X2*X3 ^ 3*x ^ 3*w - 184549376*X2 ^ 2*X3 ^ 3*x ^ 3*w - 190840832*t ^ 4*x ^ 4*w + 4075290624*t ^ 2*y ^ 2*x ^ 4*w - 176160768*t ^ 3*X2*x ^ 4*w + 1459617792*t*y ^ 2*X2*x ^ 4*w + 352321536*t ^ 2*X2 ^ 2*x ^ 4*w - 245366784*t ^ 3*X3*x ^ 4*w + 226492416*t ^ 2*X2*X3*x ^ 4*w + 754974720*t*X2 ^ 2*X3*x ^ 4*w - 195035136*t ^ 2*X3 ^ 2*x ^ 4*w + 830472192*t*X2*X3 ^ 2*x ^ 4*w + 352321536*X2 ^ 2*X3 ^ 2*x ^ 4*w + 226492416*t*X3 ^ 3*x ^ 4*w + 352321536*X2*X3 ^ 3*x ^ 4*w + 81788928*t ^ 3*x ^ 5*w - 1459617792*t*y ^ 2*x ^ 5*w - 75497472*t ^ 2*X2*x ^ 5*w - 251658240*t*X2 ^ 2*x ^ 5*w - 119537664*t ^ 2*X3*x ^ 5*w - 75497472*t*X2*X3*x ^ 5*w - 251658240*X2 ^ 2*X3*x ^ 5*w + 226492416*t*X3 ^ 2*x ^ 5*w - 452984832*X2*X3 ^ 2*x ^ 5*w - 251658240*X3 ^ 3*x ^ 5*w + 39845888*t ^ 2*x ^ 6*w + 25165824*t*X2*x ^ 6*w + 83886080*X2 ^ 2*x ^ 6*w - 679477248*t*X3*x ^ 6*w + 150994944*X2*X3*x ^ 6*w + 150994944*X3 ^ 2*x ^ 6*w + 226492416*t*x ^ 7*w - 50331648*X2*x ^ 7*w + 150994944*X3*x ^ 7*w - 50331648*x ^ 8*w - 4709679104*t ^ 5*y ^ 2*w + 3497000960*t ^ 4*y ^ 2*X2*w - 1763704832*t ^ 3*y ^ 2*X2 ^ 2*w - 880803840*t ^ 6*X3*w + 293601280*t ^ 5*X2*X3*w - 2378170368*t ^ 4*X3 ^ 3*w - 184549376*t ^ 2*y ^ 2*X3 ^ 3*w + 792723456*t ^ 3*X2*X3 ^ 3*w + 201326592*t*y ^ 2*X2*X3 ^ 3*w - 134217728*y ^ 2*X2 ^ 2*X3 ^ 3*w + 880803840*t ^ 6*x*w + 3638034432*t ^ 4*y ^ 2*x*w - 293601280*t ^ 5*X2*x*w - 5199888384*t ^ 3*y ^ 2*X2*x*w + 5291114496*t ^ 2*y ^ 2*X2 ^ 2*x*w + 1761607680*t ^ 5*X3*x*w - 880803840*t ^ 4*X2*X3*x*w + 6077546496*t ^ 4*X3 ^ 2*x*w + 553648128*t ^ 2*y ^ 2*X3 ^ 2*x*w - 2025848832*t ^ 3*X2*X3 ^ 2*x*w - 603979776*t*y ^ 2*X2*X3 ^ 2*x*w + 402653184*y ^ 2*X2 ^ 2*X3 ^ 2*x*w + 2290089984*t ^ 3*X3 ^ 3*x*w - 603979776*t*y ^ 2*X3 ^ 3*x*w - 1438646272*t ^ 2*X2*X3 ^ 3*x*w + 402653184*y ^ 2*X2*X3 ^ 3*x*w - 1761607680*t ^ 5*x ^ 2*w + 12052856832*t ^ 3*y ^ 2*x ^ 2*w + 880803840*t ^ 4*X2*x ^ 2*w - 5382340608*t ^ 2*y ^ 2*X2*x ^ 2*w - 5291114496*t*y ^ 2*X2 ^ 2*x ^ 2*w - 5549064192*t ^ 4*X3*x ^ 2*w - 553648128*t ^ 2*y ^ 2*X3*x ^ 2*w + 2730491904*t ^ 3*X2*X3*x ^ 2*w + 603979776*t*y ^ 2*X2*X3*x ^ 2*w - 402653184*y ^ 2*X2 ^ 2*X3*x ^ 2*w - 4756340736*t ^ 3*X3 ^ 2*x ^ 2*w + 1811939328*t*y ^ 2*X3 ^ 2*x ^ 2*w + 3258974208*t ^ 2*X2*X3 ^ 2*x ^ 2*w - 1207959552*y ^ 2*X2*X3 ^ 2*x ^ 2*w + 352321536*t ^ 2*X3 ^ 3*x ^ 2*w - 402653184*y ^ 2*X3 ^ 3*x ^ 2*w + 968884224*t*X2*X3 ^ 3*x ^ 2*w + 1849688064*t ^ 4*x ^ 3*w - 10705436672*t ^ 2*y ^ 2*x ^ 3*w - 1497366528*t ^ 3*X2*x ^ 3*w + 12175015936*t*y ^ 2*X2*x ^ 3*w + 1897922560*y ^ 2*X2 ^ 2*x ^ 3*w + 1937768448*t ^ 3*X3*x ^ 3*w - 1811939328*t*y ^ 2*X3*x ^ 3*w - 3024093184*t ^ 2*X2*X3*x ^ 3*w + 1207959552*y ^ 2*X2*X3*x ^ 3*w - 1056964608*t ^ 2*X3 ^ 2*x ^ 3*w + 1207959552*y ^ 2*X3 ^ 2*x ^ 3*w - 1849688064*t*X2*X3 ^ 2*x ^ 3*w - 880803840*t*X3 ^ 3*x ^ 3*w - 322961408*X2*X3 ^ 3*x ^ 3*w + 528482304*t ^ 3*x ^ 4*w - 4778360832*t*y ^ 2*x ^ 4*w + 1203765248*t ^ 2*X2*x ^ 4*w - 5693767680*y ^ 2*X2*x ^ 4*w + 1937768448*t ^ 2*X3*x ^ 4*w - 1207959552*y ^ 2*X3*x ^ 4*w + 1321205760*t*X2*X3*x ^ 4*w + 528482304*t*X3 ^ 2*x ^ 4*w + 616562688*X2*X3 ^ 2*x ^ 4*w + 616562688*X3 ^ 3*x ^ 4*w - 1233125376*t ^ 2*x ^ 5*w + 5693767680*y ^ 2*x ^ 5*w - 440401920*t*X2*x ^ 5*w + 528482304*t*X3*x ^ 5*w - 440401920*X2*X3*x ^ 5*w - 792723456*X3 ^ 2*x ^ 5*w - 176160768*t*x ^ 6*w + 146800640*X2*x ^ 6*w + 264241152*X3*x ^ 6*w - 88080384*x ^ 7*w + 10749476864*t ^ 4*y ^ 2*w - 3086483456*t ^ 3*y ^ 2*X2*w - 1614807040*t ^ 5*X3*w + 1761607680*t ^ 4*X2*X3*w - 1174405120*t ^ 3*X2 ^ 2*X3*w - 1915748352*t ^ 3*X3 ^ 3*w + 704643072*t*y ^ 2*X3 ^ 3*w + 1761607680*t ^ 2*X2*X3 ^ 3*w - 234881024*y ^ 2*X2*X3 ^ 3*w - 1174405120*t*X2 ^ 2*X3 ^ 3*w + 1614807040*t ^ 5*x*w - 22988980224*t ^ 3*y ^ 2*x*w - 1761607680*t ^ 4*X2*x*w + 9259450368*t ^ 2*y ^ 2*X2*x*w + 1174405120*t ^ 3*X2 ^ 2*x*w - 440401920*t ^ 4*X3*x*w - 1761607680*t ^ 3*X2*X3*x*w + 3523215360*t ^ 2*X2 ^ 2*X3*x*w + 6363807744*t ^ 3*X3 ^ 2*x*w - 2113929216*t*y ^ 2*X3 ^ 2*x*w - 5284823040*t ^ 2*X2*X3 ^ 2*x*w + 704643072*y ^ 2*X2*X3 ^ 2*x*w + 3523215360*t*X2 ^ 2*X3 ^ 2*x*w - 2150629376*t ^ 2*X3 ^ 3*x*w + 704643072*y ^ 2*X3 ^ 3*x*w + 1761607680*t*X2*X3 ^ 3*x*w + 1174405120*X2 ^ 2*X3 ^ 3*x*w + 440401920*t ^ 4*x ^ 2*w + 4470079488*t ^ 2*y ^ 2*x ^ 2*w + 1761607680*t ^ 3*X2*x ^ 2*w - 9259450368*t*y ^ 2*X2*x ^ 2*w - 3523215360*t ^ 2*X2 ^ 2*x ^ 2*w + 814743552*t ^ 3*X3*x ^ 2*w + 2113929216*t*y ^ 2*X3*x ^ 2*w - 704643072*y ^ 2*X2*X3*x ^ 2*w - 7046430720*t*X2 ^ 2*X3*x ^ 2*w + 4602200064*t ^ 2*X3 ^ 2*x ^ 2*w - 2113929216*y ^ 2*X3 ^ 2*x ^ 2*w - 5284823040*t*X2*X3 ^ 2*x ^ 2*w - 3523215360*X2 ^ 2*X3 ^ 2*x ^ 2*w - 66060288*t*X3 ^ 3*x ^ 2*w - 3523215360*X2*X3 ^ 3*x ^ 2*w - 5262802944*t ^ 3*x ^ 3*w + 16324231168*t*y ^ 2*x ^ 3*w + 3523215360*t ^ 2*X2*x ^ 3*w + 3321364480*y ^ 2*X2*x ^ 3*w + 4697620480*t*X2 ^ 2*x ^ 3*w - 7347372032*t ^ 2*X3*x ^ 3*w + 2113929216*y ^ 2*X3*x ^ 3*w + 14092861440*t*X2*X3*x ^ 3*w + 4697620480*X2 ^ 2*X3*x ^ 3*w + 2047868928*t*X3 ^ 2*x ^ 3*w + 10569646080*X2*X3 ^ 2*x ^ 3*w + 4132438016*X3 ^ 3*x ^ 3*w + 4895801344*t ^ 2*x ^ 4*w - 9964093440*y ^ 2*x ^ 4*w - 10569646080*t*X2*x ^ 4*w - 2348810240*X2 ^ 2*x ^ 4*w - 8257536000*t*X3*x ^ 4*w - 14092861440*X2*X3*x ^ 4*w - 13013876736*X3 ^ 2*x ^ 4*w + 6275727360*t*x ^ 5*w + 7046430720*X2*x ^ 5*w + 16845373440*X3*x ^ 5*w - 7963934720*x ^ 6*w - 5401346048*t ^ 3*y ^ 2*w + 6165626880*t ^ 4*X3*w - 2055208960*t ^ 3*X2*X3*w + 6165626880*t ^ 2*X3 ^ 3*w - 411041792*y ^ 2*X3 ^ 3*w - 2055208960*t*X2*X3 ^ 3*w - 6165626880*t ^ 4*x*w + 16204038144*t ^ 2*y ^ 2*x*w + 2055208960*t ^ 3*X2*x*w - 12331253760*t ^ 3*X3*x*w + 6165626880*t ^ 2*X2*X3*x*w - 18496880640*t ^ 2*X3 ^ 2*x*w + 1233125376*y ^ 2*X3 ^ 2*x*w + 6165626880*t*X2*X3 ^ 2*x*w + 2055208960*X2*X3 ^ 3*x*w + 12331253760*t ^ 3*x ^ 2*w - 16204038144*t*y ^ 2*x ^ 2*w - 6165626880*t ^ 2*X2*x ^ 2*w + 18496880640*t ^ 2*X3*x ^ 2*w - 1233125376*y ^ 2*X3*x ^ 2*w - 12331253760*t*X2*X3*x ^ 2*w - 6165626880*X2*X3 ^ 2*x ^ 2*w - 6165626880*X3 ^ 3*x ^ 2*w - 6165626880*t ^ 2*x ^ 3*w + 5812387840*y ^ 2*x ^ 3*w + 8220835840*t*X2*x ^ 3*w + 12331253760*t*X3*x ^ 3*w + 8220835840*X2*X3*x ^ 3*w + 18496880640*X3 ^ 2*x ^ 3*w - 12331253760*t*x ^ 4*w - 4110417920*X2*x ^ 4*w - 24662507520*X3*x ^ 4*w + 12331253760*x ^ 5*w - 3596615680*t ^ 3*X3*w - 3596615680*t*X3 ^ 3*w + 3596615680*t ^ 3*x*w + 10789847040*t ^ 2*X3*x*w + 10789847040*t*X3 ^ 2*x*w + 3596615680*X3 ^ 3*x*w - 10789847040*t ^ 2*x ^ 2*w - 21579694080*t*X3*x ^ 2*w - 10789847040*X3 ^ 2*x ^ 2*w + 14386462720*t*x ^ 3*w + 14386462720*X3*x ^ 3*w - 7193231360*x ^ 4*w) * hX2 + (-278528*t ^ 13*w - 32768*t ^ 11*y ^ 2*w + 638976*t ^ 12*x*w + 98304*t ^ 10*y ^ 2*x*w - 540672*t ^ 11*x ^ 2*w - 98304*t ^ 9*y ^ 2*x ^ 2*w + 180224*t ^ 10*x ^ 3*w + 32768*t ^ 8*y ^ 2*x ^ 3*w - 6127616*t ^ 12*w - 131072*t ^ 10*y ^ 2*w - 1114112*t ^ 11*X3*w - 131072*t ^ 9*y ^ 2*X3*w + 14057472*t ^ 11*x*w + 1179648*t ^ 9*y ^ 2*x*w + 2555904*t ^ 10*X3*x*w + 393216*t ^ 8*y ^ 2*X3*x*w - 11894784*t ^ 10*x ^ 2*w - 1966080*t ^ 8*y ^ 2*x ^ 2*w - 2162688*t ^ 9*X3*x ^ 2*w - 393216*t ^ 7*y ^ 2*X3*x ^ 2*w + 3964928*t ^ 9*x ^ 3*w + 1441792*t ^ 7*y ^ 2*x ^ 3*w + 720896*t ^ 8*X3*x ^ 3*w + 131072*t ^ 6*y ^ 2*X3*x ^ 3*w - 393216*t ^ 6*y ^ 2*x ^ 4*w - 24756224*t ^ 11*w + 7471104*t ^ 9*y ^ 2*w - 22282240*t ^ 10*X3*w - 262144*t ^ 8*y ^ 2*X3*w - 4456448*t ^ 9*X3 ^ 2*w - 524288*t ^ 7*y ^ 2*X3 ^ 2*w + 68501504*t ^ 10*x*w - 11403264*t ^ 8*y ^ 2*x*w + 51118080*t ^ 9*X3*x*w + 3932160*t ^ 7*y ^ 2*X3*x*w + 10223616*t ^ 8*X3 ^ 2*x*w + 1572864*t ^ 6*y ^ 2*X3 ^ 2*x*w - 67584000*t ^ 9*x ^ 2*w + 5111808*t ^ 7*y ^ 2*x ^ 2*w - 43253760*t ^ 8*X3*x ^ 2*w - 7077888*t ^ 6*y ^ 2*X3*x ^ 2*w - 8650752*t ^ 7*X3 ^ 2*x ^ 2*w - 1572864*t ^ 5*y ^ 2*X3 ^ 2*x ^ 2*w + 30916608*t ^ 8*x ^ 3*w + 7208960*t ^ 6*y ^ 2*x ^ 3*w + 14417920*t ^ 7*X3*x ^ 3*w + 5505024*t ^ 5*y ^ 2*X3*x ^ 3*w + 2883584*t ^ 6*X3 ^ 2*x ^ 3*w + 524288*t ^ 4*y ^ 2*X3 ^ 2*x ^ 3*w - 7864320*t ^ 7*x ^ 4*w - 7077888*t ^ 5*y ^ 2*x ^ 4*w - 1572864*t ^ 4*y ^ 2*X3*x ^ 4*w + 786432*t ^ 6*x ^ 5*w + 1572864*t ^ 4*y ^ 2*x ^ 5*w + 308215808*t ^ 10*w + 43384832*t ^ 8*y ^ 2*w - 93454336*t ^ 9*X3*w + 25821184*t ^ 7*y ^ 2*X3*w - 80216064*t ^ 8*X3 ^ 2*w - 459735040*t ^ 9*x*w - 145883136*t ^ 7*y ^ 2*x*w + 261226496*t ^ 8*X3*x*w - 39714816*t ^ 6*y ^ 2*X3*x*w + 143130624*t ^ 7*X3 ^ 2*x*w + 6291456*t ^ 5*y ^ 2*X3 ^ 2*x*w + 158466048*t ^ 8*x ^ 2*w + 219021312*t ^ 6*y ^ 2*x ^ 2*w - 224919552*t ^ 7*X3*x ^ 2*w + 27131904*t ^ 5*y ^ 2*X3*x ^ 2*w - 70778880*t ^ 6*X3 ^ 2*x ^ 2*w - 6291456*t ^ 4*y ^ 2*X3 ^ 2*x ^ 2*w + 119144448*t ^ 7*x ^ 3*w - 150339584*t ^ 5*y ^ 2*x ^ 3*w + 54001664*t ^ 6*X3*x ^ 3*w + 3538944*t ^ 4*y ^ 2*X3*x ^ 3*w - 14155776*t ^ 5*X3 ^ 2*x ^ 3*w + 2097152*t ^ 3*y ^ 2*X3 ^ 2*x ^ 3*w - 126615552*t ^ 6*x ^ 4*w + 27131904*t ^ 4*y ^ 2*x ^ 4*w + 15728640*t ^ 5*X3*x ^ 4*w - 6291456*t ^ 3*y ^ 2*X3*x ^ 4*w + 22020096*t ^ 4*X3 ^ 2*x ^ 4*w - 4718592*t ^ 5*x ^ 5*w + 6291456*t ^ 3*y ^ 2*x ^ 5*w - 12582912*t ^ 4*X3*x ^ 5*w + 5242880*t ^ 4*x ^ 6*w + 2313093120*t ^ 9*w - 397344768*t ^ 7*y ^ 2*w + 639893504*t ^ 8*X3*w + 112721920*t ^ 6*y ^ 2*X3*w - 369360896*t ^ 7*X3 ^ 2*w + 84934656*t ^ 5*y ^ 2*X3 ^ 2*w - 4135059456*t ^ 8*x*w + 460652544*t ^ 6*y ^ 2*x*w - 572260352*t ^ 7*X3*x*w - 366477312*t ^ 5*y ^ 2*X3*x*w + 380370944*t ^ 6*X3 ^ 2*x*w - 116391936*t ^ 4*y ^ 2*X3 ^ 2*x*w + 1912307712*t ^ 7*x ^ 2*w - 139788288*t ^ 5*y ^ 2*x ^ 2*w + 192675840*t ^ 6*X3*x ^ 2*w + 574095360*t ^ 4*y ^ 2*X3*x ^ 2*w + 128188416*t ^ 5*X3 ^ 2*x ^ 2*w + 141557760*t ^ 3*y ^ 2*X3 ^ 2*x ^ 2*w + 342458368*t ^ 6*x ^ 3*w - 751370240*t ^ 4*y ^ 2*x ^ 3*w - 51642368*t ^ 5*X3*x ^ 3*w - 491257856*t ^ 3*y ^ 2*X3*x ^ 3*w - 277610496*t ^ 4*X3 ^ 2*x ^ 3*w - 47185920*t ^ 2*y ^ 2*X3 ^ 2*x ^ 3*w - 487587840*t ^ 5*x ^ 4*w + 624427008*t ^ 3*y ^ 2*x ^ 4*w - 28311552*t ^ 4*X3*x ^ 4*w + 141557760*t ^ 2*y ^ 2*X3*x ^ 4*w + 75497472*t ^ 3*X3 ^ 2*x ^ 4*w - 104595456*t ^ 4*x ^ 5*w - 141557760*t ^ 2*y ^ 2*x ^ 5*w - 163577856*t ^ 3*X3*x ^ 5*w + 62914560*t ^ 2*X3 ^ 2*x ^ 5*w + 209715200*t ^ 3*x ^ 6*w - 16777216*t ^ 2*X3*x ^ 6*w - 50331648*t ^ 2*x ^ 7*w - 3629449216*t ^ 8*w - 2290614272*t ^ 6*y ^ 2*w + 4628283392*t ^ 7*X3*w - 911081472*t ^ 5*y ^ 2*X3*w + 490733568*t ^ 6*X3 ^ 2*w + 281018368*t ^ 4*y ^ 2*X3 ^ 2*w + 1457455104*t ^ 7*x*w + 5082316800*t ^ 5*y ^ 2*x*w - 6032588800*t ^ 6*X3*x*w + 1185546240*t ^ 4*y ^ 2*X3*x*w - 1377828864*t ^ 5*X3 ^ 2*x*w + 6291456*t ^ 3*y ^ 2*X3 ^ 2*x*w - 518848512*t ^ 6*x ^ 2*w - 9359720448*t ^ 4*y ^ 2*x ^ 2*w + 1961754624*t ^ 5*X3*x ^ 2*w - 1776943104*t ^ 3*y ^ 2*X3*x ^ 2*w + 1129316352*t ^ 4*X3 ^ 2*x ^ 2*w + 396361728*t ^ 2*y ^ 2*X3 ^ 2*x ^ 2*w - 151584768*t ^ 5*x ^ 3*w + 6596198400*t ^ 3*y ^ 2*x ^ 3*w + 1080426496*t ^ 4*X3*x ^ 3*w - 502398976*t ^ 2*y ^ 2*X3*x ^ 3*w - 156237824*t ^ 3*X3 ^ 2*x ^ 3*w - 98566144*t*y ^ 2*X3 ^ 2*x ^ 3*w + 1279000576*t ^ 4*x ^ 4*w - 870973440*t ^ 2*y ^ 2*x ^ 4*w - 559939584*t ^ 3*X3*x ^ 4*w + 295698432*t*y ^ 2*X3*x ^ 4*w - 295698432*t ^ 2*X3 ^ 2*x ^ 4*w + 663748608*t ^ 3*x ^ 5*w - 295698432*t*y ^ 2*x ^ 5*w - 994050048*t ^ 2*X3*x ^ 5*w + 125829120*t*X3 ^ 2*x ^ 5*w + 1050673152*t ^ 2*x ^ 6*w - 33554432*t*X3*x ^ 6*w + 83886080*X3 ^ 2*x ^ 6*w - 100663296*t*x ^ 7*w - 50331648*X3*x ^ 7*w - 50331648*x ^ 8*w - 51407060992*t ^ 7*w + 8929017856*t ^ 5*y ^ 2*w - 2699296768*t ^ 6*X3*w - 3395026944*t ^ 4*y ^ 2*X3*w + 4604035072*t ^ 5*X3 ^ 2*w - 1233649664*t ^ 3*y ^ 2*X3 ^ 2*w + 59044823040*t ^ 6*x*w - 15848570880*t ^ 4*y ^ 2*x*w + 948699136*t ^ 5*X3*x*w + 5131468800*t ^ 3*y ^ 2*X3*x*w - 2625896448*t ^ 4*X3 ^ 2*x*w + 4028104704*t ^ 2*y ^ 2*X3 ^ 2*x*w - 11762171904*t ^ 5*x ^ 2*w + 11041898496*t ^ 3*y ^ 2*x ^ 2*w - 5785780224*t ^ 4*X3*x ^ 2*w - 17163878400*t ^ 2*y ^ 2*X3*x ^ 2*w - 1778122752*t ^ 3*X3 ^ 2*x ^ 2*w - 2870476800*t*y ^ 2*X3 ^ 2*x ^ 2*w - 9324363776*t ^ 4*x ^ 3*w + 19241762816*t ^ 2*y ^ 2*x ^ 3*w + 3616800768*t ^ 3*X3*x ^ 3*w + 10120069120*t*y ^ 2*X3*x ^ 3*w + 768868352*t ^ 2*X3 ^ 2*x ^ 3*w + 1292369920*y ^ 2*X3 ^ 2*x ^ 3*w + 8275886080*t ^ 3*x ^ 4*w - 13137346560*t*y ^ 2*x ^ 4*w + 4125097984*t ^ 2*X3*x ^ 4*w - 3877109760*y ^ 2*X3*x ^ 4*w - 528482304*t*X3 ^ 2*x ^ 4*w + 5994971136*t ^ 2*x ^ 5*w + 3877109760*y ^ 2*x ^ 5*w + 264241152*t*X3*x ^ 5*w - 440401920*X3 ^ 2*x ^ 5*w - 1526726656*t*x ^ 6*w - 469762048*X3*x ^ 6*w + 704643072*x ^ 7*w + 6383992832*t ^ 6*w + 37995675648*t ^ 4*y ^ 2*w - 44625559552*t ^ 5*X3*w + 10618273792*t ^ 3*y ^ 2*X3*w - 2829582336*t ^ 4*X3 ^ 2*w - 1277165568*t ^ 2*y ^ 2*X3 ^ 2*w + 4123262976*t ^ 5*x*w - 57590808576*t ^ 3*y ^ 2*x*w + 31729123328*t ^ 4*X3*x*w - 32163102720*t ^ 2*y ^ 2*X3*x*w + 8408006656*t ^ 3*X3 ^ 2*x*w - 2113929216*t*y ^ 2*X3 ^ 2*x*w + 40222457856*t ^ 4*x ^ 2*w + 162522071040*t ^ 2*y ^ 2*x ^ 2*w - 1541406720*t ^ 3*X3*x ^ 2*w + 31106138112*t*y ^ 2*X3*x ^ 2*w - 1266155520*t ^ 2*X3 ^ 2*x ^ 2*w - 704643072*y ^ 2*X3 ^ 2*x ^ 2*w - 16809590784*t ^ 3*x ^ 3*w - 99489546240*t*y ^ 2*x ^ 3*w - 5416943616*t ^ 2*X3*x ^ 3*w - 9194307584*y ^ 2*X3*x ^ 3*w - 3042443264*t*X3 ^ 2*x ^ 3*w - 25989218304*t ^ 2*x ^ 4*w + 31810781184*y ^ 2*x ^ 4*w + 10342105088*t*X3*x ^ 4*w - 1269825536*X3 ^ 2*x ^ 4*w - 4282908672*t*x ^ 5*w + 9512681472*X3*x ^ 5*w - 3647995904*x ^ 6*w + 418003009536*t ^ 5*w - 91085897728*t ^ 3*y ^ 2*w + 22954115072*t ^ 4*X3*w + 11920211968*t ^ 2*y ^ 2*X3*w - 11701846016*t ^ 3*X3 ^ 2*w + 1849688064*t*y ^ 2*X3 ^ 2*w - 285353721856*t ^ 4*x*w + 286051368960*t ^ 2*y ^ 2*x*w - 41065644032*t ^ 3*X3*x*w + 13564379136*t*y ^ 2*X3*x*w - 4662755328*t ^ 2*X3 ^ 2*x*w + 1233125376*y ^ 2*X3 ^ 2*x*w - 12868337664*t ^ 3*x ^ 2*w - 265396518912*t*y ^ 2*x ^ 2*w + 23699128320*t ^ 2*X3*x ^ 2*w + 2466250752*y ^ 2*X3*x ^ 2*w + 9132834816*t*X3 ^ 2*x ^ 2*w + 7757611008*t ^ 2*x ^ 3*w + 84149567488*y ^ 2*x ^ 3*w + 6075711488*t*X3*x ^ 3*w + 7231766528*X3 ^ 2*x ^ 3*w - 73782001664*t*x ^ 4*w - 11663310848*X3*x ^ 4*w - 53756559360*x ^ 5*w - 166399672320*t ^ 4*w - 111000551424*t ^ 2*y ^ 2*w + 108910018560*t ^ 3*X3*w - 16544432128*t*y ^ 2*X3*w + 16184770560*t ^ 2*X3 ^ 2*w - 719323136*y ^ 2*X3 ^ 2*w + 334429061120*t ^ 3*x*w - 123004256256*t*y ^ 2*x*w - 8879144960*t ^ 2*X3*x*w - 8631877632*y ^ 2*X3*x*w - 5394923520*t*X3 ^ 2*x*w - 158307287040*t ^ 2*x ^ 2*w - 23737663488*y ^ 2*x ^ 2*w - 69122457600*t*X3*x ^ 2*w - 10789847040*X3 ^ 2*x ^ 2*w - 68616683520*t*x ^ 3*w - 30908416000*X3*x ^ 3*w + 58894581760*x ^ 4*w - 1017870336000*t ^ 3*w + 147910819840*t*y ^ 2*w - 144763781120*t ^ 2*X3*w + 6294077440*y ^ 2*X3*w - 6294077440*t*X3 ^ 2*w + 117423882240*t ^ 2*x*w + 75528929280*y ^ 2*x*w + 69234851840*t*X3*x*w + 6294077440*X3 ^ 2*x*w + 604821504000*t*x ^ 2*w + 75528929280*X3*x ^ 2*w + 295624949760*x ^ 3*w + 1294219673600*t ^ 2*w - 55073177600*y ^ 2*w + 55073177600*t*X3*w - 633341542400*t*x*w - 55073177600*X3*x*w - 660878131200*x ^ 2*w - 481890304000*t*w + 481890304000*x*w) * hX3 + (98304*t ^ 13*w - 294912*t ^ 12*x*w + 294912*t ^ 11*x ^ 2*w - 98304*t ^ 10*x ^ 3*w + 3211264*t ^ 12*w - 7274496*t ^ 11*x*w + 3342336*t ^ 10*x ^ 2*w + 2818048*t ^ 9*x ^ 3*w - 1966080*t ^ 8*x ^ 4*w + 33128448*t ^ 11*w - 55345152*t ^ 10*x*w - 9142272*t ^ 9*x ^ 2*w + 59670528*t ^ 8*x ^ 3*w - 20447232*t ^ 7*x ^ 4*w - 4718592*t ^ 6*x ^ 5*w + 19922944*t ^ 10*w + 38535168*t ^ 9*x*w - 101449728*t ^ 8*x ^ 2*w - 38535168*t ^ 7*x ^ 3*w + 139984896*t ^ 6*x ^ 4*w - 47185920*t ^ 5*x ^ 5*w - 10485760*t ^ 4*x ^ 6*w - 1605697536*t ^ 9*w + 2655977472*t ^ 8*x*w + 50921472*t ^ 7*x ^ 2*w - 3223519232*t ^ 6*x ^ 3*w + 1693974528*t ^ 5*x ^ 4*w + 48758784*t ^ 4*x ^ 5*w - 75497472*t ^ 3*x ^ 6*w - 5589958656*t ^ 8*w + 8578793472*t ^ 7*x*w - 7193100288*t ^ 6*x ^ 2*w + 4373741568*t ^ 5*x ^ 3*w - 3752067072*t ^ 4*x ^ 4*w + 975175680*t ^ 3*x ^ 5*w + 541065216*t ^ 2*x ^ 6*w + 33172160512*t ^ 7*w - 52547616768*t ^ 6*x*w - 1683161088*t ^ 5*x ^ 2*w + 87628513280*t ^ 4*x ^ 3*w - 49782718464*t ^ 3*x ^ 4*w + 2433220608*t ^ 2*x ^ 5*w + 2340421632*t*x ^ 6*w + 145360683008*t ^ 6*w - 238659305472*t ^ 5*x*w + 412618063872*t ^ 4*x ^ 2*w - 245562605568*t ^ 3*x ^ 3*w + 68119166976*t ^ 2*x ^ 4*w + 8786018304*t*x ^ 5*w - 12224299008*x ^ 6*w - 419673440256*t ^ 5*w + 872765816832*t ^ 4*x*w - 253065265152*t ^ 3*x ^ 2*w - 966987055104*t ^ 2*x ^ 3*w + 549764726784*t*x ^ 4*w - 95842467840*x ^ 5*w - 1515366580224*t ^ 4*w + 2206629691392*t ^ 3*x*w - 6114288402432*t ^ 2*x ^ 2*w + 3729828544512*t*x ^ 3*w - 1183125995520*x ^ 4*w + 3076106715136*t ^ 3*w - 10068849229824*t ^ 2*x*w + 9127974567936*t*x ^ 2*w - 2904548147200*x ^ 3*w + 4125767761920*t ^ 2*w + 4456206827520*t*x*w + 830818222080*x ^ 2*w - 5287025049600*t*w - 2643512524800*x*w + 1927561216000*w) * hy + (98304*t ^ 13*w - 294912*t ^ 12*x*w + 294912*t ^ 11*x ^ 2*w - 98304*t ^ 10*x ^ 3*w + 2244608*t ^ 12*w - 4571136*t ^ 11*x*w + 737280*t ^ 10*x ^ 2*w + 3686400*t ^ 9*x ^ 3*w - 1966080*t ^ 8*x ^ 4*w + 9355264*t ^ 11*w - 3883008*t ^ 10*x*w - 31408128*t ^ 9*x ^ 2*w + 39567360*t ^ 8*x ^ 3*w - 6684672*t ^ 7*x ^ 4*w - 4718592*t ^ 6*x ^ 5*w - 138772480*t ^ 10*w + 300646400*t ^ 9*x*w - 57606144*t ^ 8*x ^ 2*w - 303497216*t ^ 7*x ^ 3*w + 206438400*t ^ 6*x ^ 4*w - 13369344*t ^ 5*x ^ 5*w - 10485760*t ^ 4*x ^ 6*w - 1234599936*t ^ 9*w + 1889173504*t ^ 8*x*w + 293732352*t ^ 7*x ^ 2*w - 2243559424*t ^ 6*x ^ 3*w + 673579008*t ^ 5*x ^ 4*w + 220987392*t ^ 4*x ^ 5*w - 2097152*t ^ 3*x ^ 6*w + 841449472*t ^ 8*w - 2062188544*t ^ 7*x*w - 4275732480*t ^ 6*x ^ 2*w + 12513148928*t ^ 5*x ^ 3*w - 8409710592*t ^ 4*x ^ 4*w + 860356608*t ^ 3*x ^ 5*w + 866123776*t ^ 2*x ^ 6*w - 62914560*t*x ^ 7*w + 33183268864*t ^ 7*w - 58611826688*t ^ 6*x*w + 35312664576*t ^ 5*x ^ 2*w + 38976258048*t ^ 4*x ^ 3*w - 26967932928*t ^ 3*x ^ 4*w + 3633315840*t ^ 2*x ^ 5*w + 81788928*t*x ^ 6*w - 62914560*x ^ 7*w + 31782338560*t ^ 6*w - 54945644544*t ^ 5*x*w + 272489054208*t ^ 4*x ^ 2*w - 321631485952*t ^ 3*x ^ 3*w + 136648458240*t ^ 2*x ^ 4*w - 6182141952*t*x ^ 5*w - 12654215168*x ^ 6*w - 451338338304*t ^ 5*w + 902138789888*t ^ 4*x*w - 1000734228480*t ^ 3*x ^ 2*w - 289702576128*t ^ 2*x ^ 3*w + 308107935744*t*x ^ 4*w - 92533948416*x ^ 5*w - 777369141248*t ^ 4*w + 565831942144*t ^ 3*x*w - 3998160961536*t ^ 2*x ^ 2*w + 2908603170816*t*x ^ 3*w - 867966124032*x ^ 4*w + 2821168480256*t ^ 3*w - 7578895335424*t ^ 2*x*w + 7664955604992*t*x ^ 2*w - 186305495040*x ^ 3*w + 5166100086784*t ^ 2*w - 568591220736*t*x*w + 11838080679936*x ^ 2*w - 7021122060288*t*w + 17752209391616*x*w + 8161530216448*w) * ht
  linear_combination cancel_left (pow_ne_zero _ h2) hG

end Seven

/-! ## 4. Fractions -/

theorem frac3_x {K : Type*} [Field K] {x a₁ b₁ a₂ b₂ a₃ b₃ d₁ d₂ d₃ N : K} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (h₃ : d₃ ≠ 0)
    (hN : x * (d₁ * d₂ * d₃) ^ 2 + (a₁ * d₁ + b₁) * (d₂ * d₃) ^ 2 + (a₂ * d₂ + b₂) * (d₁ * d₃) ^ 2
      + (a₃ * d₃ + b₃) * (d₁ * d₂) ^ 2 = N) :
    x + ((a₁ / d₁ + b₁ / d₁ ^ 2) + ((a₂ / d₂ + b₂ / d₂ ^ 2) + (a₃ / d₃ + b₃ / d₃ ^ 2))) =
      N / (d₁ * d₂ * d₃) ^ 2 := by
  rw [← hN]
  field_simp
  ring

theorem frac3_y {K : Type*} [Field K] {w A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ d₁ d₂ d₃ M : K} (h₁ : d₁ ≠ 0)
    (h₂ : d₂ ≠ 0) (h₃ : d₃ ≠ 0)
    (hM : w * (d₁ * d₂ * d₃) ^ 3 - (A₁ + (B₁ + C₁) * d₁) * (d₂ * d₃) ^ 3 - (A₂ + (B₂ + C₂) * d₂) * (d₁ * d₃) ^ 3
      - (A₃ + (B₃ + C₃) * d₃) * (d₁ * d₂) ^ 3 = M) :
    w - ((A₁ / d₁ ^ 3 + B₁ / d₁ ^ 2 + C₁ / d₁ ^ 2) + ((A₂ / d₂ ^ 3 + B₂ / d₂ ^ 2 + C₂ / d₂ ^ 2) +
      (A₃ / d₃ ^ 3 + B₃ / d₃ ^ 2 + C₃ / d₃ ^ 2))) = M / (d₁ * d₂ * d₃) ^ 3 := by
  rw [← hM]
  field_simp
  ring

/-! ## 5. `j = −3375` at the primes inert in `ℚ(√−7)` -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`y² = x³ − 35x − 98` is supersingular at the primes inert in `ℚ(√−7)`**: if `−7` is not a square mod `p`, no
nonzero point over an algebraically closed field of characteristic `p` has order `p`. The kernel of Vélu's 7-isogeny is
`⟨Q⟩`, `Q = (t, y)`, `h(t) = 0`; the isogeny lands on the twist by `−7` and `u² = −7` carries it back to an endomorphism
`α` with `π α = −α π`. -/
theorem cm7_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] (hp7 : ¬ IsSquare (-7 : ZMod p)) :
    ∀ P : (cm7 κ).toAffine.Point, p • P = 0 → P = 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp7 ⟨1, rfl⟩
  have hp7' : p ≠ 7 := by
    rintro rfl
    exact hp7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have h7 : (7 : κ) ≠ 0 := seven_ne_zero_of_charP hp7'
  have : (cm7 κ).IsElliptic := cm7_isElliptic hp2 hp7'
  have hΔ : (cm7 κ).Δ ≠ 0 := by
    rw [cm7_Δ]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7))
  -- the point `Q = (t, y)` and its multiples
  obtain ⟨t, ht⟩ : ∃ t : κ, t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0 := by
    have hdeg : (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 - 21 * Polynomial.X - 91 : Polynomial κ).natDegree = 3 := by
      compute_degree!
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 - 21 * Polynomial.X - 91 : Polynomial κ)
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; norm_num)))
    exact ⟨t, by simpa using ht⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 3 - 35 * t - 98) two_pos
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
  -- Vélu's 7-isogeny
  obtain ⟨φ, hker, hφ⟩ := WeierstrassCurve.exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed (cm7 κ)
    (by norm_num : Nat.Prime 7) (by norm_num) (by exact_mod_cast h7) Q hord
  have hS : (cm7 κ).oddOrderSummingSet Q (7 / 2) = {(t, y), (X2, Y2), (X3, Y3)} := by
    rw [WeierstrassCurve.oddOrderSummingSet, show Finset.Icc 1 (7 / 2) = {1, 2, 3} by decide,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton, one_nsmul, h2Q, h3Q]
    rfl
  have hTt : ∀ a b : κ, (cm7 κ).veluT a b = 6 * a ^ 2 - 70 := fun a b => by
    rw [WeierstrassCurve.veluT_eq]
    simp [cm7, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hUu : ∀ a b : κ, (cm7 κ).veluU a b = 4 * b ^ 2 := fun a b => by
    simp [WeierstrassCurve.veluU, WeierstrassCurve.veluGy, cm7]
    ring
  have hGx : ∀ a b : κ, (cm7 κ).veluGx a b = 3 * a ^ 2 - 35 := fun a b => by
    simp [WeierstrassCurve.veluGx, cm7]
    ring
  have hGy : ∀ a b : κ, (cm7 κ).veluGy a b = -(2 * b) := fun a b => by
    simp [WeierstrassCurve.veluGy, cm7]
  have hnot1 : (t, y) ∉ ({(X2, Y2), (X3, Y3)} : Finset (κ × κ)) := by
    simp [hX2t.symm, hX3t.symm]
  have hnot2 : (X2, Y2) ∉ ({(X3, Y3)} : Finset (κ × κ)) := by
    simp [hX3X2.symm]
  have hTS : (cm7 κ).veluTSum ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = 336 := by
    rw [WeierstrassCurve.veluTSum, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [hTt]
    exact seven_tsum ht hX2 hX3 h2
  have hWS : (cm7 κ).veluWSum ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = -4816 := by
    rw [WeierstrassCurve.veluWSum, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [WeierstrassCurve.veluW, hTt, hUu]
    exact seven_wsum ht hy hX2 hY2 hX3 hY3 h2
  have hVq : (cm7 κ).veluQuotient ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = ⟨0, 0, 0, -1715, 33614⟩ := by
    ext <;> simp only [WeierstrassCurve.veluQuotient, hTS, hWS] <;> simp [cm7, WeierstrassCurve.b₂] <;> norm_num
  -- the twist by `−7`
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-7 : κ) two_pos
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h7
    linear_combination hu
  have hfu : frobenius κ p u = -u :=
    frobenius_sqrt_of_not_isSquare (d := -7) (by simpa using hp7) (by simpa using hu)
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 u hu0, 0, 0, 0⟩ with hCdef
  have hC : C • (cm7 κ).veluQuotient ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = cm7 κ := by
    rw [hVq]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [cm7, hCdef]
      field_simp
      linear_combination (-35 * (u ^ 2 - 7)) * hu
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [cm7, hCdef]
      field_simp
      linear_combination (98 * (u ^ 4 - 7 * u ^ 2 + 49)) * hu
  obtain ⟨e, he⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm7 κ).veluQuotient ((cm7 κ).oddOrderSummingSet Q (7 / 2))) C
  let μ := e.trans (pointAddEquivOfEq hC)
  -- the closed forms of Vélu's maps
  have hfac := seven_factor ht hX2 hX3 h2
  have hroot : ∀ z : κ, z ^ 3 + 7 * z ^ 2 - 21 * z - 91 ≠ 0 → z - t ≠ 0 ∧ z - X2 ≠ 0 ∧ z - X3 ≠ 0 := by
    intro z hz
    rw [← hfac z] at hz
    refine ⟨fun h => hz ?_, fun h => hz ?_, fun h => hz ?_⟩ <;> rw [h] <;> ring
  have hVX : ∀ x : κ, x ^ 3 + 7 * x ^ 2 - 21 * x - 91 ≠ 0 → (cm7 κ).veluX ((cm7 κ).oddOrderSummingSet Q (7 / 2)) x =
      (x ^ 7 + 14 * x ^ 6 + 343 * x ^ 5 - 588 * x ^ 4 - 24353 * x ^ 3 - 120050 * x ^ 2 - 285719 * x - 422576) /
        (x ^ 3 + 7 * x ^ 2 - 21 * x - 91) ^ 2 := by
    intro x hx
    obtain ⟨d1, d2, d3⟩ := hroot x hx
    rw [WeierstrassCurve.veluX, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [hTt, hUu]
    rw [frac3_x d1 d2 d3 (seven_veluX_num ht hy hX2 hY2 hX3 hY3 h2 x), hfac x]
  have hVY : ∀ x w : κ, x ^ 3 + 7 * x ^ 2 - 21 * x - 91 ≠ 0 → (cm7 κ).veluY ((cm7 κ).oddOrderSummingSet Q (7 / 2)) x w =
      w * (x ^ 9 + 21 * x ^ 8 - 252 * x ^ 7 + 1764 * x ^ 6 + 43806 * x ^ 5 + 519302 * x ^ 4 + 3834740 * x ^ 3
        + 15183924 * x ^ 2 + 27681129 * x + 8252237) / (x ^ 3 + 7 * x ^ 2 - 21 * x - 91) ^ 3 := by
    intro x w hx
    obtain ⟨d1, d2, d3⟩ := hroot x hx
    rw [WeierstrassCurve.veluY, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [hTt, hUu, hGx, hGy, ha1', ha3']
    rw [frac3_y (M := w * (x ^ 9 + 21 * x ^ 8 - 252 * x ^ 7 + 1764 * x ^ 6 + 43806 * x ^ 5 + 519302 * x ^ 4
      + 3834740 * x ^ 3 + 15183924 * x ^ 2 + 27681129 * x + 8252237)) d1 d2 d3, hfac x]
    linear_combination seven_veluY_num ht hy hX2 hY2 hX3 hY3 h2 x w
  -- the kernel `⟨Q⟩` is the set of points with `h(x) = 0`
  have hQK : Q ∈ AddSubgroup.zmultiples Q := AddSubgroup.mem_zmultiples Q
  have hP2K : P2 ∈ AddSubgroup.zmultiples Q := h2Q ▸ AddSubgroup.nsmul_mem _ hQK 2
  have hP3K : P3 ∈ AddSubgroup.zmultiples Q := h3Q ▸ AddSubgroup.nsmul_mem _ hQK 3
  have hpt : ∀ {a b : κ} (hab : (cm7 κ).toAffine.Nonsingular a b) (R : (cm7 κ).toAffine.Point) (c d : κ)
      (hcd : (cm7 κ).toAffine.Nonsingular c d), R = .some c d hcd → R ∈ AddSubgroup.zmultiples Q → a = c →
      (Affine.Point.some a b hab : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q := by
    intro a b hab R c d hcd hR hRK hac
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hab.1 hcd.1 hac with hb | hb
    · rw [WeierstrassCurve.Affine.Point.some_congr hac hb hab hcd, ← hR]
      exact hRK
    · have : (Affine.Point.some a b hab : (cm7 κ).toAffine.Point) = -R := by
        rw [hR, WeierstrassCurve.Affine.Point.neg_some]
        exact WeierstrassCurve.Affine.Point.some_congr hac hb _ _
      rw [this]
      exact (AddSubgroup.zmultiples Q).neg_mem hRK
  have hxK : ∀ (x w : κ) (h : (cm7 κ).toAffine.Nonsingular x w), x ^ 3 + 7 * x ^ 2 - 21 * x - 91 = 0 →
      (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q := by
    intro x w h hx
    rw [← hfac x] at hx
    rcases mul_eq_zero.1 hx with hx | hx3
    · rcases mul_eq_zero.1 hx with hx1 | hx2
      · exact hpt h Q t y hQn hQdef hQK (sub_eq_zero.1 hx1)
      · exact hpt h P2 X2 Y2 hP2n hP2def hP2K (sub_eq_zero.1 hx2)
    · exact hpt h P3 X3 Y3 hP3n hP3def hP3K (sub_eq_zero.1 hx3)
  have hroot2 : X2 ^ 3 + 7 * X2 ^ 2 - 21 * X2 - 91 = 0 := by rw [← hfac X2]; ring
  have hroot3 : X3 ^ 3 + 7 * X3 ^ 2 - 21 * X3 - 91 = 0 := by rw [← hfac X3]; ring
  have hKx : ∀ (x w : κ) (h : (cm7 κ).toAffine.Nonsingular x w),
      (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q → x ^ 3 + 7 * x ^ 2 - 21 * x - 91 = 0 := by
    intro x w h hm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hm
    have hk7 : (k % 7) • Q = k • Q := by
      have := mod_addOrderOf_zsmul Q k
      rwa [hord] at this
    obtain ⟨n, hn, hkn⟩ : ∃ n : ℕ, n < 7 ∧ (k % 7 : ℤ) = n := ⟨(k % 7).toNat, by omega, by omega⟩
    have hP : n • Q = Affine.Point.some x w h := by rw [← natCast_zsmul, ← hkn, hk7, hk]
    have h4Q : (4 : ℕ) • Q = -P3 := by
      rw [← h3Q, eq_neg_iff_add_eq_zero, ← add_nsmul]
      exact h7Q
    have h5Q : (5 : ℕ) • Q = -P2 := by
      rw [← h2Q, eq_neg_iff_add_eq_zero, ← add_nsmul]
      exact h7Q
    interval_cases n
    · rw [zero_nsmul] at hP
      exact absurd hP.symm (WeierstrassCurve.Affine.Point.some_ne_zero h)
    · rw [one_nsmul, hQdef] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact ht
    · rw [h2Q, hP2def] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot2
    · rw [h3Q, hP3def] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot3
    · rw [h4Q, hP3def, WeierstrassCurve.Affine.Point.neg_some] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot3
    · rw [h5Q, hP2def, WeierstrassCurve.Affine.Point.neg_some] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot2
    · rw [h6Q, hQdef, WeierstrassCurve.Affine.Point.neg_some] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact ht
  -- Frobenius preserves the kernel
  have hF : (cm7 κ).map (frobenius κ p) = cm7 κ := by
    ext <;> simp only [cm7, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]
  let π := frobPt p (cm7 κ) hF
  have hfrobh : ∀ z : κ, frobenius κ p (z ^ 3 + 7 * z ^ 2 - 21 * z - 91) =
      (z ^ p) ^ 3 + 7 * (z ^ p) ^ 2 - 21 * z ^ p - 91 := fun z => by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, frobenius_def]
  have hπK : ∀ R ∈ AddSubgroup.zmultiples Q, π R ∈ AddSubgroup.zmultiples Q := by
    have hπQ : π Q ∈ AddSubgroup.zmultiples Q := by
      obtain ⟨hF', eF'⟩ := frobPt_some p (cm7 κ) hF t y hQn
      rw [hQdef, eF']
      exact hxK _ _ hF' (by rw [← hfrobh, ht, map_zero])
    intro R hR
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hR
    rw [map_zsmul]
    exact (AddSubgroup.zmultiples Q).zsmul_mem hπQ k
  have hπKinv : ∀ (x w : κ) (h : (cm7 κ).toAffine.Nonsingular x w),
      π (.some x w h) ∈ AddSubgroup.zmultiples Q → (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q := by
    intro x w h hm
    obtain ⟨hF', eF'⟩ := frobPt_some p (cm7 κ) hF x w h
    rw [eF'] at hm
    apply hxK
    have h0 := hKx _ _ hF' hm
    rw [← hfrobh] at h0
    exact (frobenius κ p).injective (h0.trans (map_zero _).symm)
  -- the endomorphism and the mechanism
  let α : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point := μ.toAddMonoidHom.comp φ
  have hp7n : ¬ p ∣ 7 := fun h => hp7' ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1 h)
  refine noTorsion_of_frobenius_anticomm hp2 (cm7 κ) π α (frobPt_injective p _ hF) (fun P => ?_) 7 hp7n
    (fun P hP => ?_)
  · show π (μ (φ P)) = -(μ (φ (π P)))
    rcases P with _ | ⟨x, w, h⟩
    · show π (μ (φ 0)) = -(μ (φ (π 0)))
      simp only [map_zero, neg_zero]
    obtain ⟨hFp, eF⟩ := frobPt_some p (cm7 κ) hF x w h
    by_cases hPK : (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q
    · have l1 : φ (.some x w h) = 0 := by rw [← AddMonoidHom.mem_ker, hker]; exact hPK
      have r1 : φ (π (.some x w h)) = 0 := by rw [← AddMonoidHom.mem_ker, hker]; exact hπK _ hPK
      rw [l1, r1]
      simp only [map_zero, neg_zero]
    · have hx : x ^ 3 + 7 * x ^ 2 - 21 * x - 91 ≠ 0 := fun h0 => hPK (hxK x w h h0)
      have hxp : (x ^ p) ^ 3 + 7 * (x ^ p) ^ 2 - 21 * x ^ p - 91 ≠ 0 := by
        rw [← hfrobh]
        exact fun h0 => hx ((frobenius κ p).injective (h0.trans (map_zero _).symm))
      have hπPK : (Affine.Point.some (x ^ p) (w ^ p) hFp : (cm7 κ).toAffine.Point) ∉ AddSubgroup.zmultiples Q := by
        rw [← eF]
        exact fun hm => hPK (hπKinv x w h hm)
      obtain ⟨h₁, l1⟩ := hφ x w h hPK
      obtain ⟨h₂, r1⟩ := hφ _ _ hFp hπPK
      rw [l1, eF, r1]
      obtain ⟨hl2, l2⟩ := he _ _ h₁
      obtain ⟨hr2, r2⟩ := he _ _ h₂
      show π (pointAddEquivOfEq hC (e _)) = -(pointAddEquivOfEq hC (e _))
      rw [l2, r2, pointAddEquivOfEq_some, pointAddEquivOfEq_some]
      obtain ⟨hl3, l3⟩ := frobPt_some p (cm7 κ) hF _ _ (hC ▸ hl2)
      rw [l3, WeierstrassCurve.Affine.Point.neg_some]
      refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
      · rw [hVX x hx, hVX (x ^ p) hxp]
        simp only [hCdef, Units.val_inv_eq_inv_val, Units.val_mk0, sub_zero]
        simp only [← frobenius_def, map_mul, map_add, map_sub, map_div₀, map_pow, map_inv₀, map_ofNat, hfu,
          inv_neg]
        ring
      · rw [hVY x w hx, hVY (x ^ p) (w ^ p) hxp]
        simp only [hCdef, Units.val_inv_eq_inv_val, Units.val_mk0, WeierstrassCurve.Affine.negY, cm7, zero_mul,
          sub_zero, add_zero, mul_zero]
        simp only [← frobenius_def, map_mul, map_add, map_sub, map_div₀, map_pow, map_inv₀, map_ofNat, hfu,
          inv_neg]
        ring
  · have h0 : φ P = 0 := (AddEquiv.map_eq_zero_iff μ).1 hP
    have hPK : P ∈ AddSubgroup.zmultiples Q := by rw [← hker]; exact h0
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hPK
    rw [← hk, smul_comm, h7Q, zsmul_zero]

/-! ## 6. `j = 16581375` -/

/-- **`y² = x³ − 595x + 5586` is supersingular at the primes inert in `ℚ(√−7)`**: its 2-isogeny with kernel `(14, 0)`
lands on `y² = x³ − 560x + 6272`, which `u² = −4` carries to `y² = x³ − 35x − 98`. -/
theorem cm28_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] (hp7 : ¬ IsSquare (-7 : ZMod p)) :
    ∀ P : (cm28 κ).toAffine.Point, p • P = 0 → P = 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp7 ⟨1, rfl⟩
  have hp7' : p ≠ 7 := by
    rintro rfl
    exact hp7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have h7 : (7 : κ) ≠ 0 := seven_ne_zero_of_charP hp7'
  have : (cm28 κ).IsElliptic := cm28_isElliptic hp2 hp7'
  have hQ : (cm28 κ).toAffine.Equation 14 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm28]
    norm_num
  have hgy : (cm28 κ).veluGy 14 0 = 0 := by simp [WeierstrassCurve.veluGy, cm28]
  have hV : (cm28 κ).veluQuotient2 14 0 = ⟨0, 0, 0, -560, 6272⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm28] <;> norm_num
  have hΔ : ((cm28 κ).veluQuotient2 14 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 0, 0, -560, 6272⟩ : WeierstrassCurve κ).Δ = -(2 ^ 24 * 7 ^ 3) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7))
  obtain ⟨φ, -, -, ⟨φ', -, hφ'φ, -⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm28 κ) hQ hgy hΔ
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-4 : κ) two_pos
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h2
    have : (2 : κ) ^ 2 = 0 := by linear_combination hu
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 u hu0, 0, 0, 0⟩ with hCdef
  have hC : C • (cm28 κ).veluQuotient2 14 0 = cm7 κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [cm7, hCdef]
      field_simp
      linear_combination (-35 * (u ^ 2 - 4)) * hu
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [cm7, hCdef]
      field_simp
      linear_combination (98 * (u ^ 4 - 4 * u ^ 2 + 16)) * hu
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm28 κ).veluQuotient2 14 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  let φ'' : ((cm28 κ).veluQuotient2 14 0).toAffine.Point →+ (cm28 κ).toAffine.Point := φ'
  refine noTorsion_of_isogeny φ φ'' 2 (not_dvd_two_int hp2) (fun P => ?_) (fun Q hQ' => ?_)
  · have h' : φ'' (φ P) = 2 • P := DFunLike.congr_fun hφ'φ P
    rw [h', two_nsmul, two_zsmul]
  · have h0 := cm7_supersingular hp7 (μ Q) (by rw [← map_nsmul, hQ', map_zero])
    exact μ.injective (h0.trans (map_zero μ).symm)

/-! ## 7. The epochs -/

/-- **`j = −3375` at the primes inert in `ℚ(√−7)`**: over an algebraically closed field of characteristic `p` with `−7`
not a square mod `p`, a curve with `j = −3375` has no nonzero point of order `p`. -/
theorem jNeg3375_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] (W : WeierstrassCurve κ) [W.IsElliptic] (hj : W.j = -3375) (hp7 : ¬ IsSquare (-7 : ZMod p)) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp7 ⟨1, rfl⟩
  have hp7' : p ≠ 7 := by
    rintro rfl
    exact hp7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  have : (cm7 κ).IsElliptic := cm7_isElliptic hp2 hp7'
  exact noTorsion_of_j_eq W (cm7 κ)
    (hj.trans (cm7_j (two_ne_zero_of_charP hp2) (seven_ne_zero_of_charP hp7')).symm) (cm7_supersingular hp7)

/-- **The CM epoch `j = 16581375` at its inert primes is supersingular**: over an algebraically closed field of
characteristic `p` with `−7` not a square mod `p`, a curve with `j = 16581375` has no nonzero point of order `p`. -/
theorem cm28Epoch_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] (W : WeierstrassCurve κ) [W.IsElliptic] (hj : W.j = 16581375) (hp7 : ¬ IsSquare (-7 : ZMod p)) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp7 ⟨1, rfl⟩
  have hp7' : p ≠ 7 := by
    rintro rfl
    exact hp7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  have : (cm28 κ).IsElliptic := cm28_isElliptic hp2 hp7'
  exact noTorsion_of_j_eq W (cm28 κ)
    (hj.trans (cm28_j (two_ne_zero_of_charP hp2) (seven_ne_zero_of_charP hp7')).symm) (cm28_supersingular hp7)

/-- **The CM epoch `j = 16581375` at its inert primes is a point of the quaternion model.** With the FLT inputs, the
endomorphism ring of a curve with `j = 16581375` over `κ` algebraic over `𝔽_p`, `−7` not a square mod `p`, is a maximal
order of a definite quaternion algebra ramified exactly at `p`. On the proof path: `deuringEnd_every_prime` with its
hypothesis discharged by `cm28Epoch_supersingular`. -/
theorem cm28Epoch_end (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime]
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (W : WeierstrassCurve κ) [W.IsElliptic] (hj : W.j = 16581375)
    (hp7 : ¬ IsSquare (-7 : ZMod p)) :
    ∃ (a b : ℚ) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (θ : ↥(WeierstrassCurve.rationalEndSubring κ W) →+* ℍ[ℚ, a, b]),
      IsDefiniteRamifiedExactlyAt a b p ∧ IsMaximalOrder Λ ∧ Function.Injective θ ∧
        Set.range θ = (Λ : Set ℍ[ℚ, a, b]) :=
  deuringEnd_every_prime hD hCD hfin p κ W (cm28Epoch_supersingular W hj hp7)

end RH.OggShtuka
