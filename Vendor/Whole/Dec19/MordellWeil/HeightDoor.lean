import Mathlib
import Vendor.Whole.Dec19.MordellWeil.PowIdentityAddIdentity

/-!
# The height side of the rank: descent from the weak theorem, and the canonical height as a quadratic form

Two things are put on the tree's own objects here.

* `fg_point_of_weak`: for an elliptic curve over a number field, finiteness of `E(K)/2E(K)` gives that `E(K)` is finitely
  generated. It is Mathlib's descent theorem applied to the naive height, with the approximate parallelogram law and the
  Northcott property of `MathlibNaiveHeight`. The one input left is the weak theorem, as the hypothesis `hweak`.
* On `y² = x³ + Ax + B` over `ℚ`, the canonical height `canon` of `Alpoge.Corollaries.powIdentityAddIdentity`: it is the
  limit of `h(2ᵐP)/4ᵐ`, non-negative, zero exactly on torsion, `canon (n • P) = n² canon P`, and it satisfies the
  parallelogram law. Its polarisation `pair P Q = (canon (P + Q) − canon P − canon Q)/2` is symmetric, additive in each
  argument and has `pair P P = canon P` (`pair_comm`, `pair_add_left`, `pair_self`): the height pairing, whose Gram
  determinant on a basis is the regulator.

On the proof path: the rank of `E(ℚ)` and the regulator are the arithmetic side of the Birch and Swinnerton-Dyer statement;
this file is what the tree has of that side, with the weak Mordell–Weil theorem named as the hypothesis still to be brought
in.
-/

set_option autoImplicit false

namespace RH.MordellWeil

open WeierstrassCurve Filter Topology

section Descent

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F} [W.IsElliptic]

omit [DecidableEq F] [W.IsElliptic] in
/-- The naive height of a point is non-negative. -/
theorem naiveHeight_nonneg (P : W.Point) : 0 ≤ P.naiveHeight := by
  rw [Affine.Point.naiveHeight_eq_logHeight]
  positivity

/-- **Mordell–Weil from the weak theorem.** If `2 E(K)` has finite index in `E(K)`, then `E(K)` is finitely generated. -/
theorem fg_point_of_weak (hweak : (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex) :
    AddGroup.FG W.Point := by
  obtain ⟨C, hC⟩ := Affine.approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' hweak naiveHeight_nonneg hC

end Descent

/-! ## A function with the parallelogram law is a quadratic form -/

section Polar

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

/-- The polarisation of `H`. -/
noncomputable def polar (P Q : G) : ℝ := (H (P + Q) - H P - H Q) / 2

theorem polar_comm (P Q : G) : polar H P Q = polar H Q P := by
  simp only [polar, add_comm P Q]
  ring

variable {H} (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q)
include hH

theorem par_zero : H 0 = 0 := by
  have := hH 0 0
  simp only [add_zero, sub_zero] at this
  linarith

theorem par_two (P : G) : H (P + P) = 4 * H P := by
  have := hH P P
  rw [sub_self, par_zero hH] at this
  linarith

/-- The cube identity: `H (P + Q + R)` in terms of the pairs and the singles. -/
theorem par_three (P Q R : G) :
    H (P + Q + R) = H (P + Q) + H (P + R) + H (Q + R) - H P - H Q - H R := by
  have h1 := hH (P + R) Q
  have h2 := hH P (R - Q)
  have h3 := hH (P + Q) R
  have h4 := hH R Q
  have e1 : P + R + Q = P + Q + R := by abel
  have e2 : P + (R - Q) = P + R - Q := by abel
  have e3 : P - (R - Q) = P + Q - R := by abel
  have e4 : R + Q = Q + R := by abel
  rw [e1] at h1
  rw [e2, e3] at h2
  rw [e4] at h4
  linarith

theorem polar_self (P : G) : polar H P P = H P := by
  rw [polar, par_two hH]
  ring

theorem polar_add_left (P R Q : G) : polar H (P + R) Q = polar H P Q + polar H R Q := by
  have h := par_three hH P R Q
  simp only [polar]
  linarith

theorem polar_add_right (P Q R : G) : polar H P (Q + R) = polar H P Q + polar H P R := by
  rw [polar_comm, polar_add_left hH, polar_comm H Q P, polar_comm H R P]

end Polar

/-! ## The canonical height on `y² = x³ + Ax + B` over `ℚ` -/

section Canon

open Alpoge.Corollaries

variable {A B : ℤ}

/-- The canonical height on `E_{A,B}(ℚ)`: the limit of `h(2ᵐ P)/4ᵐ`. -/
noncomputable abbrev canon (P : ShortWeierstrassPoint A B) : ℝ := filterLimUnder P

theorem canon_tendsto (hd : negCubicDiscr A B ≠ 0) (P : ShortWeierstrassPoint A B) :
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canon P)) :=
  powIdentityAddIdentity.1 A B hd P

theorem canon_zsmul (hd : negCubicDiscr A B ≠ 0) (P : ShortWeierstrassPoint A B) (n : ℤ) :
    canon (n • P) = (n : ℝ) ^ 2 * canon P :=
  powIdentityAddIdentity.2.1 A B hd P n

theorem canon_parallelogram (hd : negCubicDiscr A B ≠ 0) (P Q : ShortWeierstrassPoint A B) :
    canon (P + Q) + canon (P - Q) = 2 * canon P + 2 * canon Q :=
  powIdentityAddIdentity.2.2.1 A B hd P Q

theorem canon_eq_zero_iff (hd : negCubicDiscr A B ≠ 0) (P : ShortWeierstrassPoint A B) :
    canon P = 0 ↔ IsOfFinAddOrder P :=
  powIdentityAddIdentity.2.2.2 A B hd P

theorem canon_nonneg (hd : negCubicDiscr A B ≠ 0) (P : ShortWeierstrassPoint A B) : 0 ≤ canon P := by
  refine ge_of_tendsto' (canon_tendsto hd P) fun m => div_nonneg ?_ (by positivity)
  rw [Affine.Point.naiveHeight_eq_logHeight]
  positivity

/-- A point of infinite order has positive canonical height. -/
theorem canon_pos (hd : negCubicDiscr A B ≠ 0) {P : ShortWeierstrassPoint A B} (hP : ¬ IsOfFinAddOrder P) :
    0 < canon P :=
  lt_of_le_of_ne (canon_nonneg hd P) fun h => hP ((canon_eq_zero_iff hd P).1 h.symm)

/-- The height pairing on `E_{A,B}(ℚ)`. -/
noncomputable def pair (P Q : ShortWeierstrassPoint A B) : ℝ := polar (fun R : ShortWeierstrassPoint A B => canon R) P Q

theorem pair_comm (P Q : ShortWeierstrassPoint A B) : pair P Q = pair Q P := polar_comm _ P Q

theorem pair_self (hd : negCubicDiscr A B ≠ 0) (P : ShortWeierstrassPoint A B) : pair P P = canon P :=
  polar_self (canon_parallelogram hd) P

theorem pair_add_left (hd : negCubicDiscr A B ≠ 0) (P R Q : ShortWeierstrassPoint A B) :
    pair (P + R) Q = pair P Q + pair R Q :=
  polar_add_left (canon_parallelogram hd) P R Q

theorem pair_add_right (hd : negCubicDiscr A B ≠ 0) (P Q R : ShortWeierstrassPoint A B) :
    pair P (Q + R) = pair P Q + pair P R :=
  polar_add_right (canon_parallelogram hd) P Q R

/-- `y² = x³ + Ax + B` is an elliptic curve when `4A³ + 27B² ≠ 0`. -/
theorem isElliptic_shortWeierstrass (hd : negCubicDiscr A B ≠ 0) : (shortWeierstrass A B).IsElliptic := by
  have e : (shortWeierstrass A B).Δ = -16 * (negCubicDiscr A B : ℚ) := by
    simp only [shortWeierstrass, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    push_cast
    ring
  refine ⟨?_⟩
  rw [e, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast hd)

/-- **The rank side, with its one input.** On `y² = x³ + Ax + B` over `ℚ`, the weak theorem gives a finitely generated
group on which the canonical height is a quadratic form that is positive off torsion. -/
theorem fg_and_canon_pos (hd : negCubicDiscr A B ≠ 0)
    (hweak : (nsmulAddMonoidHom (α := ShortWeierstrassPoint A B) 2).range.FiniteIndex) :
    AddGroup.FG (ShortWeierstrassPoint A B) ∧
      ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → 0 < canon P :=
  haveI := isElliptic_shortWeierstrass hd
  ⟨fg_point_of_weak hweak, fun _ hP => canon_pos hd hP⟩

end Canon

end RH.MordellWeil
