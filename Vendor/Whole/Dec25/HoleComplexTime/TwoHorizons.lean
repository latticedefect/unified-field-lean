import Vendor.Whole.Dec25.HoleComplexTime.ComplexTime
import Vendor.Whole.Nov21.KerrDoubling.KerrDoubling
import Vendor.Whole.Dec24.GravityLaw.Horizon.AreaLaw
import Vendor.Whole.Dec24.GravityLaw.HoleLattice
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# The two horizons of a hole are one point of the modular curve

Tom, 2026-12-25: "commit it, push it and keep chasing this".

`ComplexTime.lean` gave a spinning hole the point `τ = iΩ/κ`. The tree had `κ/Ω = 2πT_R`, the right temperature of the hole (`RH.GravityLaw.Horizon.tR_eq`), with a left partner `T_L`
(`RH.KerrCFT`). Here all four numbers are put on the imaginary axis: the two horizons at `i r₊/a` and `i r₋/a`, the two temperatures at `2πi T_L` and `2πi T_R`.

* **`flip_swaps_horizons`**: the modular flip `S : τ ↦ −1/τ` exchanges the outer and the inner horizon. `horizons_meet_iff`: they meet, at the corner `i`, exactly for the hole at full spin.
  `entropy_point`: the outer point is `S₊/2πJ`, the entropy over the spin. `temps_from_horizons`: `2πT_L`, `2πT_R` are half the sum and half the difference of the two.
* **`fricke_fixes_inner_iff`**: Fricke's involution of level `N`, `τ ↦ −1/(Nτ)`, fixes the inner horizon exactly when the outer horizon has `N` times its area. **`rung_fricke`**: so for the hole of a
  prime `q` the inner horizon is the fixed point `i/√q` of the involution of level `q`.
* **Which holes have complex multiplication.** `Quadratic τ`: `τ` is a root of a quadratic equation with whole coefficients. **`horizon_quadratic_iff`**: the horizons are quadratic exactly when the ratio
  of their areas is rational. **`temp_quadratic_iff`**: the temperatures are, both at once, exactly when `(M/a)²` is rational. `temps_of_horizons`: the first gives the second. **`golden_split`**: the golden
  hole has the second and not the first.
* **`rung_forms`**: for an odd `q = 2n + 1`, with `w = i/√q`: `2πi T_R = n w`, `2πi T_L = (n + 1) w`, roots of `qτ² + n² = 0` and `qτ² + (n + 1)² = 0`, whose coefficients have no common factor.
  All four points of the hole of a prime are in `ℚ(√−q)`, and `w` is the difference of the two temperatures.
* **Both horizons carry the same curve.** `shape y = H₂/H₃` at `iy`. `shape_flip`: `shape (1/y) = 1 − shape y`; **`same_curve`**: Legendre's curves of the two horizons have the same `j`;
  `shape_strictAnti`: the shape determines the height, so `shape_eq_half_iff`: it is `½` exactly at `i`, where `j = 1728` (`corner_j`).
* **`universe_meets_hole`**: a closed universe under the Ricci flow (`HalphenFlow`) that comes low enough passes first the point of the outer horizon, then the corner `i`, where its middle side is half
  way between the others, then the point of the inner horizon, where its shape is the first one mirrored.
* **The waves are on the other wall.** For any mass and spin the horizons are `r = −i a z` with `z² − i(2M/a) z − 1 = 0` (`HorizonPt`). `horizon_flip`: the other root is `−1/z`.
  `horizon_wall`: with two horizons the points are on the line `Re z = 0`; past full spin they are on the circle `|z| = 1`; these are two walls of the billiard and they meet at `i`.
  **`rp_iff_circle`**: Ramanujan–Petersson for the waves of the table is the statement that all their horizon points are on the circle.

**Triviality check.** `flip_swaps_horizons` is `r₊ r₋ = a²` read on the axis, and `rp_iff_circle` is the known form of Ramanujan's bound, that the Satake pair is on the unit circle, in the variable `z = iα`.
`√q` is in the hole of `q` by its definition, `a = √q/2`; that its temperatures are rational multiples of the fixed point of Fricke's involution uses `(q + 1)² − 4q = (q − 1)²`. What was not put in:
that the exchange of the horizons is the exchange of the two legs of the universe's triple, that the two horizons have one curve, and the test by areas.

What is not here: that a root of such an equation gives a curve with complex multiplication, and the class numbers of the orders of discriminant `−4qn²`, `−4q(n + 1)²` (both known, cited); a map
from the universe to a hole that respects any dynamics; Ramanujan–Petersson.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleComplexTime

open RH.KerrComplexTime RH.HalphenFlow SPPort
open scoped Real ModularForm

variable {M a : ℝ}

/-! ## 1. The horizons on the axis -/

theorem rp_pos'' (h : a < M) (ha : 0 < a) : 0 < rp M a := (rm_pos h ha).trans (rp_gt_rm h ha)

/-- The two points have the product one: `r₊ r₋ = a²`. -/
theorem points_mul (h : a ≤ M) (ha : 0 < a) : rp M a / a * (rm M a / a) = 1 := by
  rw [div_mul_div_comm, rp_mul_rm h ha.le, sq, div_self (by positivity)]

/-- `S • iy = i/y`. -/
theorem S_iy {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') (h : y * y' = 1) : ModularGroup.S • iy y hy = iy y' hy' := by
  have e : y' = y / 1 / (y * y) := by field_simp; linear_combination h
  have h1 : 0 < y / 1 := by simpa using hy
  have h2 : 0 < 1 / y := by positivity
  have h3 := spin_heat_dual h1 h2
  have e1 : iy (y / 1) h1 = iy y hy := by simp only [div_one]
  have e2 : iy (1 / y) h2 = iy y' hy' := by
    have : 1 / y = y' := by field_simp; linear_combination -h
    simp only [this]
  rw [← e1, h3, e2]

/-- **The modular flip exchanges the two horizons.** -/
theorem flip_swaps_horizons (h : a < M) (ha : 0 < a) :
    ModularGroup.S • iy (rp M a / a) (div_pos (rp_pos'' h ha) ha) = iy (rm M a / a) (div_pos (rm_pos h ha) ha) :=
  S_iy _ _ (points_mul h.le ha)

/-- **They meet at the corner `i` exactly at full spin.** -/
theorem horizons_meet_iff (h : a ≤ M) (ha : 0 < a) : rp M a / a = 1 ↔ a = M := by
  have hM : 0 < M := ha.trans_le h
  rw [div_eq_one_iff_eq ha.ne']
  constructor
  · intro e
    unfold rp at e
    have : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _
    linarith
  · rintro rfl
    unfold rp RH.KerrComplexTime.D
    rw [sub_self, Real.sqrt_zero, add_zero]

/-- The point of the outer horizon is the entropy over the spin, `S₊/2πJ`, and that of the inner horizon is `S₋/2πJ`. -/
theorem entropy_point (h : a < M) (ha : 0 < a) :
    RH.FabricEntropy.area M a / 4 / (2 * π * RH.FabricEntropy.angMom M a) = rp M a / a ∧
      RH.FabricEntropy.innerArea M a / 4 / (2 * π * RH.FabricEntropy.angMom M a) = rm M a / a := by
  have hM : 0 < M := ha.trans h
  have hpi := Real.pi_pos
  unfold RH.FabricEntropy.area RH.FabricEntropy.innerArea RH.FabricEntropy.angMom
  rw [rp_sq_add h.le ha.le, rm_sq_add h.le ha.le]
  constructor <;> field_simp

/-- The ratio of the two areas is the ratio of the two radii. -/
theorem area_ratio (h : a < M) (ha : 0 < a) : RH.FabricEntropy.area M a / RH.FabricEntropy.innerArea M a = rp M a / rm M a := by
  have hM : 0 < M := ha.trans h
  have hpi := Real.pi_pos
  have hr := rm_pos h ha
  unfold RH.FabricEntropy.area RH.FabricEntropy.innerArea
  rw [rp_sq_add h.le ha.le, rm_sq_add h.le ha.le]
  field_simp

/-- **The two temperatures are half the sum and half the difference of the two horizons.** -/
theorem temps_from_horizons (ha : 0 < a) :
    2 * π * RH.KerrCFT.tL M a = (rp M a / a + rm M a / a) / 2 ∧ 2 * π * RH.KerrCFT.tR M a = (rp M a / a - rm M a / a) / 2 := by
  have hpi := Real.pi_pos
  unfold RH.KerrCFT.tL RH.KerrCFT.tR
  constructor <;> (field_simp; ring)

theorem two_pi_tL (ha : 0 < a) : 2 * π * RH.KerrCFT.tL M a = M / a := by
  rw [(temps_from_horizons ha).1, ← add_div, rp_add_rm]
  ring

theorem two_pi_tR (ha : 0 < a) : 2 * π * RH.KerrCFT.tR M a = D M a / a := by
  rw [(temps_from_horizons ha).2, ← sub_div]
  unfold rp rm
  ring

/-! ## 2. Fricke's involution -/

/-- Fricke's involution of level `N`: `τ ↦ −1/(Nτ)`. -/
def fricke (N : ℝ) (z : ℂ) : ℂ := -1 / (N * z)

/-- **It fixes the inner horizon exactly when the outer horizon has `N` times its area.** -/
theorem fricke_fixes_inner_iff (h : a < M) (ha : 0 < a) {N : ℝ} (hN : 0 < N) :
    fricke N (Complex.I * (rm M a / a : ℝ)) = Complex.I * (rm M a / a : ℝ) ↔
      RH.FabricEntropy.area M a / RH.FabricEntropy.innerArea M a = N := by
  have hr := rm_pos h ha
  have hy : 0 < rm M a / a := div_pos hr ha
  have hz : (N : ℂ) * (Complex.I * (rm M a / a : ℝ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hN.ne') (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy.ne'))
  have hp := rp_mul_rm h.le ha.le
  rw [area_ratio h ha, fricke, div_eq_iff hz, div_eq_iff hr.ne']
  have e : Complex.I * ((rm M a / a : ℝ) : ℂ) * (N * (Complex.I * (rm M a / a : ℝ))) = ((-(N * (rm M a / a) ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination ((N : ℂ) * ((rm M a : ℂ) / a) ^ 2) * Complex.I_sq
  rw [e]
  have e' : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by push_cast; ring
  have hrp := rp_pos'' h ha
  have e4 : rm M a ^ 2 / (rp M a * rm M a) = rm M a / rp M a := by field_simp
  rw [e', Complex.ofReal_inj, neg_inj, div_pow, ← hp, e4, ← mul_div_assoc, eq_div_iff hrp.ne', one_mul]

/-- **For the hole of a prime `q` the inner horizon is the fixed point `i/√q` of the involution of level `q`.** -/
theorem rung_fricke {q : ℝ} (hq : 1 < q) :
    rm ((q + 1) / 4) (√q / 2) / (√q / 2) = 1 / √q ∧ fricke q (Complex.I * (1 / √q : ℝ)) = Complex.I * (1 / √q : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have h1 := (RH.KerrDoubling.rung_horizons_norm hq).2
  refine ⟨h1, ?_⟩
  have hs1 : √q ≠ 1 := fun h => by have := Real.sq_sqrt hq0.le; rw [h] at this; linarith
  have hlt : √q / 2 < (q + 1) / 4 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hs1), Real.sq_sqrt hq0.le]
  have := (fricke_fixes_inner_iff hlt (by positivity) hq0).2 (by rw [area_ratio hlt (by positivity)]; exact RH.KerrDoubling.rung_horizon_ratio hq)
  rwa [h1] at this

/-! ## 3. Which holes have complex multiplication -/

/-- `τ` is a root of a quadratic equation with whole coefficients. -/
def Quadratic (z : ℂ) : Prop := ∃ A B C : ℤ, A ≠ 0 ∧ (A : ℂ) * z ^ 2 + B * z + C = 0

/-- On the axis: exactly when the square of the height is rational. -/
theorem quadratic_iff (y : ℝ) : Quadratic (Complex.I * y) ↔ ∃ r : ℚ, y ^ 2 = r := by
  constructor
  · rintro ⟨A, B, C, hA, h⟩
    have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA
    have e : (A : ℂ) * (Complex.I * y) ^ 2 + B * (Complex.I * y) + C = ((-(A * y ^ 2) + C : ℝ) : ℂ) + ((B * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination ((A : ℂ) * y ^ 2) * Complex.I_sq
    rw [e] at h
    have h1 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero,
      Complex.zero_re] at h1
    refine ⟨(C : ℚ) / A, ?_⟩
    push_cast
    rw [eq_div_iff hA']
    linarith
  · rintro ⟨r, h⟩
    refine ⟨r.den, 0, r.num, by exact_mod_cast r.den_ne_zero, ?_⟩
    have hd : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have h' : (y : ℂ) ^ 2 = (r.num : ℂ) / r.den := by
      have h2 : (y : ℂ) ^ 2 = ((r : ℚ) : ℂ) := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h
      rw [h2]
      exact_mod_cast (Rat.num_div_den r).symm
    rw [mul_pow, Complex.I_sq, h']
    push_cast
    field_simp
    ring

theorem outer_sq (h : a < M) (ha : 0 < a) : (rp M a / a) ^ 2 = rp M a / rm M a := by
  have hr := rm_pos h ha
  rw [div_pow, ← rp_mul_rm h.le ha.le, div_eq_div_iff (mul_pos (rp_pos'' h ha) hr).ne' hr.ne']
  ring

/-- **The horizons are quadratic points, both at once, exactly when the ratio of their areas is rational.** -/
theorem horizon_quadratic_iff (h : a < M) (ha : 0 < a) :
    (Quadratic (Complex.I * (rp M a / a : ℝ)) ↔ ∃ r : ℚ, RH.FabricEntropy.area M a / RH.FabricEntropy.innerArea M a = r) ∧
      (Quadratic (Complex.I * (rm M a / a : ℝ)) ↔ ∃ r : ℚ, RH.FabricEntropy.area M a / RH.FabricEntropy.innerArea M a = r) := by
  have hr := rm_pos h ha
  have hp := rp_pos'' h ha
  rw [quadratic_iff, quadratic_iff, area_ratio h ha, outer_sq h ha]
  refine ⟨Iff.rfl, ?_⟩
  have e : (rm M a / a) ^ 2 = (rp M a / rm M a)⁻¹ := by
    rw [← outer_sq h ha, ← inv_pow, eq_inv_of_mul_eq_one_right (points_mul h.le ha)]
  rw [e]
  constructor
  · rintro ⟨r, k⟩
    exact ⟨r⁻¹, by rw [Rat.cast_inv, ← k, inv_inv]⟩
  · rintro ⟨r, k⟩
    exact ⟨r⁻¹, by rw [Rat.cast_inv, ← k]⟩

/-- **The two temperatures are quadratic points, both at once, exactly when `(M/a)²` is rational.** -/
theorem temp_quadratic_iff (h : a ≤ M) (ha : 0 < a) :
    (Quadratic (Complex.I * (2 * π * RH.KerrCFT.tL M a : ℝ)) ↔ ∃ r : ℚ, (M / a) ^ 2 = r) ∧
      (Quadratic (Complex.I * (2 * π * RH.KerrCFT.tR M a : ℝ)) ↔ ∃ r : ℚ, (M / a) ^ 2 = r) := by
  rw [quadratic_iff, quadratic_iff, two_pi_tL ha, two_pi_tR ha]
  refine ⟨Iff.rfl, ?_⟩
  have e : (D M a / a) ^ 2 = (M / a) ^ 2 - 1 := by
    rw [div_pow, D_sq h ha.le, div_pow]
    field_simp
  rw [e]
  constructor
  · rintro ⟨r, k⟩
    exact ⟨r + 1, by push_cast; linarith⟩
  · rintro ⟨r, k⟩
    exact ⟨r - 1, by push_cast; linarith⟩

/-- If the horizons are quadratic points, so are the temperatures. -/
theorem temps_of_horizons (h : a < M) (ha : 0 < a) (H : Quadratic (Complex.I * (rp M a / a : ℝ))) :
    Quadratic (Complex.I * (2 * π * RH.KerrCFT.tL M a : ℝ)) ∧ Quadratic (Complex.I * (2 * π * RH.KerrCFT.tR M a : ℝ)) := by
  obtain ⟨r, k⟩ := (quadratic_iff _).1 H
  have hy : 0 < rp M a / a := div_pos (rp_pos'' h ha) ha
  have hm := points_mul h.le ha
  have hs : M / a = (rp M a / a + rm M a / a) / 2 := by rw [← two_pi_tL ha, (temps_from_horizons ha).1]
  have hr0 : (r : ℝ) ≠ 0 := by rw [← k]; positivity
  have : ∃ s : ℚ, (M / a) ^ 2 = s := by
    refine ⟨(r + 2 + r⁻¹) / 4, ?_⟩
    have e : (rm M a / a) ^ 2 = (r : ℝ)⁻¹ := by rw [← k, ← inv_pow, eq_inv_of_mul_eq_one_right hm]
    push_cast
    rw [hs, ← k, ← inv_pow, ← eq_inv_of_mul_eq_one_right hm]
    linear_combination (1 / 2 : ℝ) * hm
  exact ⟨(temp_quadratic_iff h.le ha).1.2 this, (temp_quadratic_iff h.le ha).2.2 this⟩

/-- **The golden hole has quadratic temperatures and horizons that are not**: `(M/a)² = 5/4`, and the ratio of the areas is `φ²`. -/
theorem golden_split (hM : 0 < M) :
    Quadratic (Complex.I * (2 * π * RH.KerrCFT.tL M (2 * M / √5) : ℝ)) ∧ Quadratic (Complex.I * (2 * π * RH.KerrCFT.tR M (2 * M / √5) : ℝ)) ∧
      ¬Quadratic (Complex.I * (rp M (2 * M / √5) / (2 * M / √5) : ℝ)) ∧ ¬Quadratic (Complex.I * (rm M (2 * M / √5) / (2 * M / √5) : ℝ)) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨-, -, hlt, hk⟩ := golden_kerr hM
  have ha : 0 < 2 * M / √5 := by positivity
  have hq : ∃ r : ℚ, (M / (2 * M / √5)) ^ 2 = r := by
    refine ⟨5 / 4, ?_⟩
    have : M / (2 * M / √5) = √5 / 2 := by field_simp
    rw [this, div_pow, h5]
    norm_num
  have hn : ¬∃ r : ℚ, RH.FabricEntropy.area M (2 * M / √5) / RH.FabricEntropy.innerArea M (2 * M / √5) = r := by
    rintro ⟨r, k⟩
    rw [area_ratio hlt ha, ← kappa_ratio hlt ha, hk, Real.goldenRatio_sq] at k
    exact Real.goldenRatio_irrational ⟨r - 1, by push_cast; linarith⟩
  exact ⟨(temp_quadratic_iff hlt.le ha).1.2 hq, (temp_quadratic_iff hlt.le ha).2.2 hq, fun H => hn ((horizon_quadratic_iff hlt ha).1.1 H),
    fun H => hn ((horizon_quadratic_iff hlt ha).2.1 H)⟩

/-- **The hole of an odd `q = 2n + 1`**: with `w = i/√q` the right temperature is at `n w`, the left at `(n + 1) w`, their difference is `w`, and they are roots of `qτ² + n² = 0` and
`qτ² + (n + 1)² = 0`, whose coefficients have no common factor. -/
theorem rung_forms {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : q = 2 * n + 1) :
    2 * π * RH.KerrCFT.tR (((q : ℝ) + 1) / 4) (√q / 2) = n * (1 / √q) ∧ 2 * π * RH.KerrCFT.tL (((q : ℝ) + 1) / 4) (√q / 2) = (n + 1) * (1 / √q) ∧
      (q : ℂ) * (Complex.I * (n * (1 / √q) : ℝ)) ^ 2 + n ^ 2 = 0 ∧ (q : ℂ) * (Complex.I * ((n + 1) * (1 / √q) : ℝ)) ^ 2 + (n + 1) ^ 2 = 0 ∧
        Nat.Coprime q (n ^ 2) ∧ Nat.Coprime q ((n + 1) ^ 2) := by
  have hq1 : (1 : ℝ) < q := by
    have : 1 < q := by omega
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by linarith
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hs2 : √(q : ℝ) ^ 2 = q := Real.sq_sqrt hq0.le
  have hqn : (q : ℝ) = 2 * n + 1 := by rw [hq]; push_cast; ring
  obtain ⟨h1, h2⟩ := RH.KerrDoubling.rung_horizons_norm hq1
  obtain ⟨t1, t2⟩ := temps_from_horizons (M := ((q : ℝ) + 1) / 4) (a := √q / 2) (by positivity)
  have key : ∀ x : ℝ, (q : ℂ) * (Complex.I * (x * (1 / √q) : ℝ)) ^ 2 + (x : ℂ) ^ 2 = 0 := by
    intro x
    have e : (q : ℝ) * (x * (1 / √q)) ^ 2 = x ^ 2 := by rw [mul_pow, div_pow, hs2]; field_simp
    have e' : (q : ℂ) * ((x * (1 / √q) : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by exact_mod_cast congrArg (fun y : ℝ => (y : ℂ)) e
    rw [mul_pow, Complex.I_sq]
    linear_combination -e'
  refine ⟨?_, ?_, by simpa using key n, by simpa using key (n + 1), ?_, ?_⟩
  · rw [t2, h1, h2]
    field_simp
    rw [hs2, hqn]
    ring
  · rw [t1, h1, h2]
    field_simp
    rw [hs2, hqn]
    ring
  · refine Nat.Coprime.pow_right 2 ?_
    rw [hq, Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left n
  · refine Nat.Coprime.pow_right 2 ?_
    have e : q + 1 = 2 * (n + 1) := by omega
    have h' : Nat.gcd q (n + 1) ∣ 1 := by
      have d1 : Nat.gcd q (n + 1) ∣ q := Nat.gcd_dvd_left _ _
      have d2 : Nat.gcd q (n + 1) ∣ q + 1 := e ▸ Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2
      exact (Nat.dvd_add_right d1).1 d2
    exact Nat.dvd_one.1 h'

/-! ## 4. Both horizons carry the same curve -/

theorem ax_flip {F G : UpperHalfPlane → ℂ} (h : (F ∣[(2 : ℤ)] ModularGroup.S) = -G) {y : ℝ} (hy : 0 < y) : ax F (1 / y) = y ^ 2 * ax G y := by
  have hS := ResToImagAxis.SlashActionS F 2 hy
  have hIz : (Complex.I : ℂ) ^ (-(2 : ℤ)) = -1 := by norm_num1
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have e : (F ∣[(2 : ℤ)] ModularGroup.S).resToImagAxis y = -G.resToImagAxis y := by
    rw [h]
    simp [Function.resToImagAxis, ResToImagAxis, hy]
  rw [e, hIz] at hS
  have e2 : F.resToImagAxis (1 / y) = ((y ^ 2 : ℝ) : ℂ) * G.resToImagAxis y := by
    have e3 : (y : ℂ) ^ (-(2 : ℤ)) = ((y : ℂ) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [e3] at hS
    have e4 : G.resToImagAxis y = ((y : ℂ) ^ 2)⁻¹ * F.resToImagAxis (1 / y) := by linear_combination -hS
    rw [e4]
    push_cast
    field_simp
  unfold ax
  rw [e2, Complex.re_ofReal_mul]

/-- The shape of the curve at the height `y`: the modular function `λ = H₂/H₃` at `iy`. -/
def shape (y : ℝ) : ℝ := ax H₂ y / ax H₃ y

theorem theta_sum {y : ℝ} (hy : 0 < y) : ax H₃ y = ax H₂ y + ax H₄ y := by
  rw [ax_eq _ hy, ax_eq _ hy, ax_eq _ hy, ← Complex.add_re]
  exact congrArg Complex.re (congrFun jacobi_identity (iy _ hy)).symm

theorem shape_mem {y : ℝ} (hy : 0 < y) : 0 < shape y ∧ shape y < 1 := by
  have p2 : 0 < ax H₂ y := H₂_imag_axis_pos.2 _ hy
  have p4 : 0 < ax H₄ y := H₄_imag_axis_pos.2 _ hy
  unfold shape
  rw [theta_sum hy]
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-- **The flip mirrors the shape.** -/
theorem shape_flip {y : ℝ} (hy : 0 < y) : shape (1 / y) = 1 - shape y := by
  have p2 : 0 < ax H₂ y := H₂_imag_axis_pos.2 _ hy
  have p4 : 0 < ax H₄ y := H₄_imag_axis_pos.2 _ hy
  unfold shape
  rw [theta_sum (one_div_pos.2 hy), theta_sum hy, ax_flip H₂_S_action hy, ax_flip H₄_S_action hy]
  field_simp
  ring

/-- **The curves of the two horizons have the same `j`.** -/
theorem same_curve (h : a < M) (ha : 0 < a) :
    shape (rm M a / a) = 1 - shape (rp M a / a) ∧ RH.CMCorners.jLegendre (shape (rm M a / a)) = RH.CMCorners.jLegendre (shape (rp M a / a)) := by
  have hy : 0 < rp M a / a := div_pos (rp_pos'' h ha) ha
  have e : rm M a / a = 1 / (rp M a / a) := by
    rw [one_div]
    exact eq_inv_of_mul_eq_one_right (points_mul h.le ha)
  have e1 : shape (rm M a / a) = 1 - shape (rp M a / a) := by rw [e, shape_flip hy]
  refine ⟨e1, ?_⟩
  rw [e1]
  unfold RH.CMCorners.jLegendre
  congr 1 <;> ring

theorem ratio_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => ax H₂ t / ax H₄ t) (-(π * (ax H₂ y + ax H₄ y) * (ax H₂ y / ax H₄ y))) y := by
  have p4 : 0 < ax H₄ y := H₄_imag_axis_pos.2 _ hy
  have rh2 := real_eq H₂_imag_axis_real hy
  have rh4 := real_eq H₄_imag_axis_real hy
  have rE : ∃ e : ℝ, E₂ (iy y hy) = (e : ℂ) := ⟨ax E₂ y, real_eq E₂_imag_axis_real hy⟩
  obtain ⟨e, he⟩ := rE
  have d2 : HasDerivAt (ax H₂) (-2 * π * (e * ax H₂ y / 6 + ax H₂ y * (ax H₂ y + 2 * ax H₄ y) / 6)) y :=
    ax_hasDerivAt mdifferentiable_H₂ hy (by rw [D_H₂, rh2, rh4, he]; push_cast; ring)
  have d4 : HasDerivAt (ax H₄) (-2 * π * (e * ax H₄ y / 6 - ax H₄ y * (2 * ax H₂ y + ax H₄ y) / 6)) y :=
    ax_hasDerivAt mdifferentiable_H₄ hy (by rw [D_H₄, rh2, rh4, he]; push_cast; ring)
  refine (d2.div d4 p4.ne').congr_deriv ?_
  field_simp
  ring

/-- **The shape falls along the axis**, so it determines the height. -/
theorem shape_strictAnti : StrictAntiOn shape (Set.Ioi 0) := by
  have hR : StrictAntiOn (fun t => ax H₂ t / ax H₄ t) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun y hy => (ratio_hasDerivAt hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    have p2 : 0 < ax H₂ y := H₂_imag_axis_pos.2 _ hy
    have p4 : 0 < ax H₄ y := H₄_imag_axis_pos.2 _ hy
    rw [(ratio_hasDerivAt hy).deriv]
    have := Real.pi_pos
    exact neg_neg_of_pos (by positivity)
  intro x hx y hy hxy
  have h := hR hx hy hxy
  have x2 : 0 < ax H₂ x := H₂_imag_axis_pos.2 _ hx
  have x4 : 0 < ax H₄ x := H₄_imag_axis_pos.2 _ hx
  have y2 : 0 < ax H₂ y := H₂_imag_axis_pos.2 _ hy
  have y4 : 0 < ax H₄ y := H₄_imag_axis_pos.2 _ hy
  simp only at h
  rw [div_lt_div_iff₀ y4 x4] at h
  unfold shape
  rw [theta_sum hx, theta_sum hy, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The shape is one half exactly at the corner `i`.** -/
theorem shape_eq_half_iff {y : ℝ} (hy : 0 < y) : shape y = 1 / 2 ↔ y = 1 := by
  have h1 : shape 1 = 1 / 2 := by
    have := shape_flip one_pos
    rw [div_one] at this
    linarith
  rw [← h1]
  exact ⟨fun h => shape_strictAnti.injOn hy (Set.mem_Ioi.2 one_pos) h, fun h => by rw [h]⟩

/-- At the corner, the point of the hole at full spin, `j = 1728`. -/
theorem corner_j : RH.CMCorners.jLegendre (shape 1) = 1728 := by
  rw [(shape_eq_half_iff one_pos).2 rfl]
  norm_num [RH.CMCorners.jLegendre]

/-! ## 5. The universe passes both horizons -/

theorem height_reach {u₀ m y : ℝ} (hm : 0 < m) (hy : -u₀ < 2 * π * y) : 0 < m / (2 * π * y + u₀) ∧ height u₀ m (m / (2 * π * y + u₀)) = y := by
  have h : 0 < 2 * π * y + u₀ := by linarith
  have hpi := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  unfold height
  field_simp
  ring

/-- **A closed universe that comes low enough passes the outer horizon, the corner and the inner horizon of a hole, in this order.** At the corner its middle side is half way between the other two; at
the inner horizon its shape is that at the outer horizon, mirrored. -/
theorem universe_meets_hole {u₀ m : ℝ} (hu : u₀ < 0) (hm : 0 < m) (h : a < M) (ha : 0 < a) (hlow : -u₀ < 2 * π * (rm M a / a)) :
    ∃ T₁ T₂ T₃ : ℝ, 0 < T₁ ∧ T₁ < T₂ ∧ T₂ < T₃ ∧ height u₀ m T₁ = rp M a / a ∧ height u₀ m T₂ = 1 ∧ height u₀ m T₃ = rm M a / a ∧
      (uniFace th0 u₀ m T₂ + uniFace th2 u₀ m T₂) / 2 = uniFace th1 u₀ m T₂ ∧
        (uniFace th0 u₀ m T₃ - uniFace th1 u₀ m T₃) / (uniFace th0 u₀ m T₃ - uniFace th2 u₀ m T₃) =
          1 - (uniFace th0 u₀ m T₁ - uniFace th1 u₀ m T₁) / (uniFace th0 u₀ m T₁ - uniFace th2 u₀ m T₁) := by
  have hpi := Real.pi_pos
  have h1 : 1 < rp M a / a := by rw [lt_div_iff₀ ha, one_mul]; unfold rp; have := D_pos h ha.le; linarith
  have h3 : rm M a / a < 1 := by
    have := points_mul h.le ha
    have hr : 0 < rm M a / a := div_pos (rm_pos h ha) ha
    nlinarith
  have l2 : -u₀ < 2 * π * 1 := by nlinarith
  have l1 : -u₀ < 2 * π * (rp M a / a) := by nlinarith
  obtain ⟨p1, e1⟩ := height_reach hm l1
  obtain ⟨p2, e2⟩ := height_reach hm l2
  obtain ⟨p3, e3⟩ := height_reach hm hlow
  refine ⟨_, _, _, p1, ?_, ?_, e1, e2, e3, ?_, ?_⟩
  · exact div_lt_div_of_pos_left hm (by linarith) (by nlinarith)
  · exact div_lt_div_of_pos_left hm (by linarith) (by nlinarith)
  · obtain ⟨d1, d2, -, -⟩ := uni_uneven hu hm p2
    rw [e2] at d1 d2
    have e : ax H₂ 1 = ax H₄ 1 := by
      have := ax_flip H₂_S_action one_pos
      rwa [div_one, one_pow, one_mul] at this
    rw [e] at d1
    linarith
  · rw [uni_shape hu hm p3, uni_shape hu hm p1, e1, e3]
    exact (same_curve h ha).1

/-! ## 6. The waves are on the other wall -/

/-- `z` is the point of a horizon of the hole `M, a`, real or complex: `r = −i a z` is a root of `r² − 2Mr + a²`. -/
def HorizonPt (M a : ℝ) (z : ℂ) : Prop := z ^ 2 - Complex.I * (2 * M / a : ℝ) * z - 1 = 0

theorem horizonPt_iff (ha : a ≠ 0) (z : ℂ) :
    HorizonPt M a z ↔ (-Complex.I * a * z) ^ 2 - 2 * M * (-Complex.I * a * z) + (a : ℂ) ^ 2 = 0 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have e : (-Complex.I * a * z) ^ 2 - 2 * M * (-Complex.I * a * z) + (a : ℂ) ^ 2 = -(a : ℂ) ^ 2 * (z ^ 2 - Complex.I * (2 * M / a : ℝ) * z - 1) := by
    push_cast
    field_simp
    linear_combination ((a : ℂ) * z ^ 2) * Complex.I_sq
  rw [e, mul_eq_zero, or_iff_right (neg_ne_zero.2 (pow_ne_zero 2 ha')), HorizonPt]

/-- **The other horizon is the flip `−1/z`.** -/
theorem horizon_flip {z : ℂ} (h : HorizonPt M a z) : z ≠ 0 ∧ HorizonPt M a (-1 / z) ∧ z + -1 / z = Complex.I * (2 * M / a : ℝ) := by
  unfold HorizonPt at *
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at h
  refine ⟨hz, ?_, ?_⟩
  · field_simp
    linear_combination -h
  · field_simp
    linear_combination h

/-- **With two horizons the points are on the line `Re z = 0`, past full spin on the circle `|z| = 1`.** -/
theorem horizon_wall (ha : 0 < a) {z : ℂ} (h : HorizonPt M a z) : (a ^ 2 ≤ M ^ 2 → z.re = 0) ∧ (M ^ 2 ≤ a ^ 2 → ‖z‖ = 1) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * M / a := ⟨_, rfl⟩
  unfold HorizonPt at h
  rw [← hs] at h
  have hsa : s ^ 2 * a ^ 2 = 4 * M ^ 2 := by rw [hs]; field_simp; ring
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.zero_re, Complex.zero_im] at h1 h2
  replace h1 : z.re ^ 2 - z.im ^ 2 + s * z.im - 1 = 0 := by linear_combination h1
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h2' : z.re * (2 * z.im - s) = 0 := by linear_combination h2
  constructor
  · intro hc
    rcases mul_eq_zero.1 h2' with h0 | h0
    · exact h0
    · have hsq : 4 ≤ s ^ 2 := by
        by_contra hlt
        push Not at hlt
        nlinarith [mul_pos ha ha]
      have : z.im = s / 2 := by linarith
      rw [this] at h1
      have : z.re ^ 2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  · intro hc
    have hsq : s ^ 2 ≤ 4 := by
      by_contra hlt
      push Not at hlt
      nlinarith [mul_pos ha ha]
    have hone : ‖z‖ ^ 2 = 1 := by
      rw [hn]
      rcases mul_eq_zero.1 h2' with h0 | h0
      · rw [h0] at h1 ⊢
        have k : (z.im - s / 2) ^ 2 ≤ 0 := by nlinarith
        have k0 : z.im = s / 2 := by
          have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm k (sq_nonneg _))
          linarith
        rw [k0] at h1 ⊢
        nlinarith
      · have : z.im = s / 2 := by linarith
        rw [this] at h1 ⊢
        nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hone

/-- All the horizon points are on the circle exactly when the hole has no two horizons. -/
theorem all_on_circle_iff (ha : 0 < a) : (∀ z, HorizonPt M a z → ‖z‖ = 1) ↔ M ^ 2 ≤ a ^ 2 := by
  constructor
  · intro H
    obtain ⟨α, β, hs, hm⟩ := RH.BilliardBound.exists_satake (2 * M / a)
    have hz : HorizonPt M a (Complex.I * α) := by
      unfold HorizonPt
      rw [← hs]
      linear_combination (α ^ 2 - (α + β) * α) * Complex.I_sq + hm
    obtain ⟨-, k1, k2⟩ := horizon_flip hz
    have n1 := H _ hz
    have n2 := H _ k1
    have hle : ‖Complex.I * ((2 * M / a : ℝ) : ℂ)‖ ≤ 2 := by
      rw [← k2]
      exact (norm_add_le _ _).trans (by rw [n1, n2]; norm_num)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_mul, abs_two] at hle
    exact sq_le_sq' (by linarith [neg_abs_le M]) (by linarith [le_abs_self M])
  · intro h z hz
    exact (horizon_wall ha hz).2 h

/-- **Ramanujan–Petersson is that the horizon points of every wave are on the circle `|z| = 1`.** The hole of a wave of value `λ_p` at the prime `p` is `M = λ_p/4`, `a = √p/2`. -/
theorem rp_iff_circle : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ∀ z, HorizonPt ((lam p).re / 4) (√(p : ℝ) / 2) z → ‖z‖ = 1 := by
  have key : ∀ (p : ℕ) (x : ℝ), p.Prime → ((∀ z, HorizonPt (x / 4) (√(p : ℝ) / 2) z → ‖z‖ = 1) ↔ x ^ 2 ≤ 4 * p) := by
    intro p x hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [all_on_circle_iff (by positivity), div_pow, div_pow, Real.sq_sqrt hp0.le]
    constructor <;> intro h <;> linarith
  constructor
  · intro H ψ s lam h p hp
    exact (key p _ hp).2 (H ψ s lam h p hp)
  · intro H ψ s lam h p hp
    exact (key p _ hp).1 (H ψ s lam h p hp)

end RH.HoleComplexTime

#print axioms RH.HoleComplexTime.flip_swaps_horizons
#print axioms RH.HoleComplexTime.horizons_meet_iff
#print axioms RH.HoleComplexTime.entropy_point
#print axioms RH.HoleComplexTime.temps_from_horizons
#print axioms RH.HoleComplexTime.fricke_fixes_inner_iff
#print axioms RH.HoleComplexTime.rung_fricke
#print axioms RH.HoleComplexTime.horizon_quadratic_iff
#print axioms RH.HoleComplexTime.temp_quadratic_iff
#print axioms RH.HoleComplexTime.temps_of_horizons
#print axioms RH.HoleComplexTime.golden_split
#print axioms RH.HoleComplexTime.rung_forms
#print axioms RH.HoleComplexTime.shape_flip
#print axioms RH.HoleComplexTime.same_curve
#print axioms RH.HoleComplexTime.shape_strictAnti
#print axioms RH.HoleComplexTime.shape_eq_half_iff
#print axioms RH.HoleComplexTime.corner_j
#print axioms RH.HoleComplexTime.universe_meets_hole
#print axioms RH.HoleComplexTime.horizon_flip
#print axioms RH.HoleComplexTime.horizon_wall
#print axioms RH.HoleComplexTime.rp_iff_circle
