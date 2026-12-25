import OAI.NumberTheory.Beal.Cyclic.Cover
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# D10: Beal's two shapes are the two CM corners

`dag/plans/2026-12-25_big_picture.md` §5 D10: OpenAI's `Shape.Root` square and hex against the quarter turn on `y² = x³ − x`
and the third turn on `y² = x³ + 1`.

**Used by name.**
* OpenAI's Beal shapes (`Ports/OpenaiErh/OAI/NumberTheory/Beal/Cyclic/Cover.lean`): `OAI.NumberTheory.Beal.Cyclic.Shape`
  (`square`, `hex`), `Shape.n` (`2`, `3`), `Shape.e` (`0`, `1`), and `Shape.Root s w : w² + e w + 1 = 0`, the root of unity of
  the cyclotomic identity their Beal proof runs on (`w = i` for `x² + y²`, `w = ω` for `x² + xy + y²`; OpenAI's
  `TwoCubes/Height.lean` uses `Shape.hex.Root (f ω)` for the Eisenstein integers).
* The tree's two CM corners (`Vendor/Whole/Dec14/CMCorners/CMCorners.lean`): `RH.CMCorners.legendreCurve`,
  `legendreCurve_equation` (Legendre's `y² = x(x − 1)(x − m)`), and the stabilisers of the corners `i`, `ρ` of the modular
  table in `SL₂(ℤ)`, `RH.CMCorners.stabI`, `stabρ`, with `stabI_card : stabI.card = 4`, `stabρ_card : stabρ.card = 6`.
* Mathlib's `WeierstrassCurve`, its `VariableChange` action and `WeierstrassCurve.j`.

**New here.** For a field `K` and a shape `s`:
* `cmCurve s`: `y² = x³ − x` for `square` (it is the tree's `legendreCurve (−1)`, `cmCurve_square_eq_legendre`) and
  `y² = x³ + 1` for `hex`; `cmCurve_j`: in characteristic 0 their `j` are `1728` and `0`.
* **`corner_turn`**: a root `w` of `Shape.Root s` turns the corner's curve: `(x, y) ↦ (−x, w y)` on `y² = x³ − x` (the quarter
  turn, `w² = −1`) and `(x, y) ↦ (w x, y)` on `y² = x³ + 1` (the third turn, `w³ = 1`).
* **`corner_variableChange`**: the same as Mathlib's change of variables `(u, 0, 0, 0)` with `u = w` (square) or `u = −w`
  (hex): `C • cmCurve s = cmCurve s`, so `u` is an automorphism of the Weierstrass curve.
* **`corner_order`**: in characteristic 0 that automorphism has order `2 · s.n` (4 and 6), which is the order of the stabiliser
  of the corner of the modular table: `stabI.card = 4`, `stabρ.card = 6`. So the two shapes of OpenAI's Beal proof are the
  two corners `i` and `ρ` of the table, with `|Aut| = |Stab|`.

**Triviality check.** `corner_turn` and `corner_variableChange` are not by construction: the shapes are defined by OpenAI's
quadratic `w² + e w + 1` with no curve in sight, the curves by Weierstrass coefficients; the proofs use the root relation
(`w² = −1`, resp. `w³ = 1` from `(w − 1)(w² + w + 1)`). `corner_order` uses characteristic 0 to exclude the smaller orders, and
the stabiliser counts are the tree's kernel-checked `decide`s, a different object (matrices in `SL₂(ℤ)`): the equality of
the two numbers is the content, and it is checked, not assumed. Not here: that the automorphism group of `cmCurve s` is
exactly `μ_{2n}` (only that `u` is an automorphism of this order), and an identification of `Aut` with `Stab` as groups.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.Rest

open OAI.NumberTheory.Beal.Cyclic

variable {K : Type*} [Field K]

/-- The corner's curve: `y² = x³ − x` (`j = 1728`) for `square`, `y² = x³ + 1` (`j = 0`) for `hex`. -/
def cmCurve : Shape → WeierstrassCurve K
  | .square => { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }
  | .hex => { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 1 }

/-- The automorphism's unit: `u = w` for `square`, `u = −w` for `hex`. -/
def cmUnit (s : Shape) (w : K) : K :=
  match s with
  | .square => w
  | .hex => -w

/-- The stabiliser of the corner of the modular table: `{±1, ±S}` at `i`, `{±1, ±ST, ±T⁻¹S}` at `ρ`. -/
def cornerStab : Shape → Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)
  | .square => RH.CMCorners.stabI
  | .hex => RH.CMCorners.stabρ

theorem root_square {w : K} : Shape.square.Root w ↔ w ^ 2 = -1 := by
  simp only [Shape.Root, Shape.e, Nat.cast_zero, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

theorem root_hex {w : K} : Shape.hex.Root w ↔ w ^ 2 + w + 1 = 0 := by
  simp only [Shape.Root, Shape.e, Nat.cast_one, one_mul]

theorem root_hex_cube {w : K} (hw : Shape.hex.Root w) : w ^ 3 = 1 := by
  rw [root_hex] at hw
  linear_combination (w - 1) * hw

theorem cmCurve_square_eq_legendre : (cmCurve .square : WeierstrassCurve K) = RH.CMCorners.legendreCurve (-1) := by
  simp only [cmCurve, RH.CMCorners.legendreCurve]
  congr 1 <;> ring

theorem cmCurve_equation (s : Shape) (x y : K) :
    (cmCurve s).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (if s = .square then -x else 1) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  cases s <;> simp only [cmCurve, reduceCtorEq, if_true, if_false] <;>
    constructor <;> intro h <;> linear_combination h

/-- **The quarter turn and the third turn.** For a root `w` of OpenAI's shape `s`: on `y² = x³ − x`, `(x, y) ↦ (−x, w y)`;
on `y² = x³ + 1`, `(x, y) ↦ (w x, y)`. -/
theorem corner_turn {w x y : K} :
    (Shape.square.Root w → (cmCurve .square).toAffine.Equation x y →
        (cmCurve .square).toAffine.Equation (-x) (w * y)) ∧
      (Shape.hex.Root w → (cmCurve .hex).toAffine.Equation x y →
        (cmCurve .hex).toAffine.Equation (w * x) y) := by
  refine ⟨fun hw h => ?_, fun hw h => ?_⟩
  · rw [root_square] at hw
    rw [cmCurve_equation] at h ⊢
    simp only [if_true] at h ⊢
    linear_combination y ^ 2 * hw - h
  · have h3 := root_hex_cube hw
    rw [cmCurve_equation] at h ⊢
    simp only [reduceCtorEq, if_false] at h ⊢
    linear_combination h - x ^ 3 * h3

/-- The quarter turn has order 4 on the points: applied twice it is `(x, y) ↦ (x, −y)`, four times the identity. -/
theorem quarter_turn_order {w x y : K} (hw : Shape.square.Root w) :
    ((-(-x), w * (w * y)) = (x, -y)) ∧ (-(-(-(-x))), w * (w * (w * (w * y)))) = (x, y) := by
  rw [root_square] at hw
  refine ⟨Prod.ext (neg_neg x) ?_, Prod.ext (by simp) ?_⟩
  · show w * (w * y) = -y
    linear_combination y * hw
  · show w * (w * (w * (w * y))) = y
    linear_combination (w ^ 2 * y - y) * hw

/-- The third turn has order 3 on the points. -/
theorem third_turn_order {w x y : K} (hw : Shape.hex.Root w) : (w * (w * (w * x)), y) = (x, y) := by
  have h3 := root_hex_cube hw
  refine Prod.ext ?_ rfl
  show w * (w * (w * x)) = x
  linear_combination x * h3

theorem cmUnit_ne_zero {s : Shape} {w : K} (hw : s.Root w) : cmUnit s w ≠ 0 := by
  intro h
  cases s
  · simp only [cmUnit] at h
    rw [root_square, h] at hw
    have : (1 : K) = 0 := by linear_combination hw
    exact one_ne_zero this
  · simp only [cmUnit, neg_eq_zero] at h
    rw [root_hex, h] at hw
    simp at hw

/-- The change of variables `(x, y) ↦ (u² x, u³ y)`, `r = s = t = 0`. -/
def cornerChange {s : Shape} {w : K} (hw : s.Root w) : WeierstrassCurve.VariableChange K :=
  ⟨Units.mk0 (cmUnit s w) (cmUnit_ne_zero hw), 0, 0, 0⟩

theorem cmUnit_pow_six {s : Shape} {w : K} (hw : s.Root w) :
    cmUnit s w ^ 4 = 1 ∧ s = .square ∨ cmUnit s w ^ 6 = 1 ∧ s = .hex := by
  cases s
  · left
    refine ⟨?_, rfl⟩
    rw [root_square] at hw
    simp only [cmUnit]
    linear_combination (w ^ 2 - 1) * hw
  · right
    refine ⟨?_, rfl⟩
    have h3 := root_hex_cube hw
    simp only [cmUnit]
    linear_combination (w ^ 3 + 1) * h3

/-- **The shape's root is an automorphism of the corner's curve**: Mathlib's change of variables by `u = cmUnit s w` fixes
`cmCurve s`. -/
theorem corner_variableChange {s : Shape} {w : K} (hw : s.Root w) : cornerChange hw • (cmCurve s : WeierstrassCurve K) = cmCurve s := by
  have hu := cmUnit_ne_zero hw
  rw [WeierstrassCurve.variableChange_def]
  simp only [cornerChange, Units.val_inv_eq_inv_val, Units.val_mk0]
  cases s
  · rw [root_square] at hw
    have h4 : (cmUnit Shape.square w)⁻¹ ^ 4 = 1 := by
      rw [inv_pow]; simp only [cmUnit]
      rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw]; norm_num
    simp only [cmCurve]
    congr 1 <;> simp [h4]
  · have h3 := root_hex_cube hw
    have h6 : (cmUnit Shape.hex w)⁻¹ ^ 6 = 1 := by
      rw [inv_pow]; simp only [cmUnit]
      rw [show (-w) ^ 6 = (w ^ 3) ^ 2 by ring, h3]; norm_num
    simp only [cmCurve]
    congr 1 <;> simp [h6]

/-- **The order of the turn is the order of the corner's stabiliser**: in characteristic 0, `orderOf (cmUnit s w) = 2 · s.n`
(4 at the square, 6 at the hex), and the stabiliser of the corner (`i`, resp. `ρ`) in `SL₂(ℤ)` has `2 · s.n` elements. -/
theorem corner_order [CharZero K] {s : Shape} {w : K} (hw : s.Root w) :
    orderOf (cmUnit s w) = 2 * s.n ∧ (cornerStab s).card = 2 * s.n := by
  cases s
  · refine ⟨?_, by simp only [cornerStab, Shape.n]; exact RH.CMCorners.stabI_card⟩
    rw [root_square] at hw
    simp only [cmUnit, Shape.n]
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by linear_combination (w ^ 2 - 1) * hw, fun m hm hm0 h => ?_⟩
    interval_cases m
    · have : (2 : K) = 0 := by linear_combination hw - (w + 1) * h
      norm_num at this
    · have : (2 : K) = 0 := by linear_combination hw - h
      norm_num at this
    · have : (2 : K) = 0 := by linear_combination (1 - w * (w - 1)) * hw + (w - 1) * h
      norm_num at this
  · refine ⟨?_, by simp only [cornerStab, Shape.n]; exact RH.CMCorners.stabρ_card⟩
    have h3 := root_hex_cube hw
    rw [root_hex] at hw
    simp only [cmUnit, Shape.n]
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by linear_combination (w ^ 3 + 1) * h3, fun m hm hm0 h => ?_⟩
    interval_cases m
    · have : (1 : K) = 0 := by linear_combination hw + w * h
      exact one_ne_zero this
    · have : (3 : K) = 0 := by linear_combination (2 - w) * hw + (w - 1) * h
      norm_num at this
    · have : (2 : K) = 0 := by linear_combination -h - (w - 1) * hw
      norm_num at this
    · have : (3 : K) = 0 := by linear_combination (1 + (w + 2) * w * (w - 1)) * hw - (w + 2) * h
      norm_num at this
    · have : (1 : K) = 0 := by
        linear_combination (1 - (w + 1) * (w ^ 2 * (w - 1) + 1)) * hw - (w + 1) * h
      exact one_ne_zero this

theorem cmCurve_Δ (s : Shape) : (cmCurve s : WeierstrassCurve K).Δ = if s = .square then 64 else -432 := by
  cases s <;> simp only [cmCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, reduceCtorEq, if_true, if_false] <;> ring

theorem cmCurve_c₄ (s : Shape) : (cmCurve s : WeierstrassCurve K).c₄ = if s = .square then 48 else 0 := by
  cases s <;> simp only [cmCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, reduceCtorEq,
    if_true, if_false] <;> ring

instance cmCurve_isElliptic [CharZero K] (s : Shape) : (cmCurve s : WeierstrassCurve K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [cmCurve_Δ]
  split_ifs <;> norm_num

/-- **The two corners' `j`**: `1728` at the square, `0` at the hex. -/
theorem cmCurve_j [CharZero K] (s : Shape) : (cmCurve s : WeierstrassCurve K).j = if s = .square then 1728 else 0 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', cmCurve_Δ, cmCurve_c₄]
  cases s <;> simp only [reduceCtorEq, if_true, if_false] <;> norm_num

end RH.InputJoins.Rest

#print axioms RH.InputJoins.Rest.corner_turn
#print axioms RH.InputJoins.Rest.quarter_turn_order
#print axioms RH.InputJoins.Rest.third_turn_order
#print axioms RH.InputJoins.Rest.corner_variableChange
#print axioms RH.InputJoins.Rest.corner_order
#print axioms RH.InputJoins.Rest.cmCurve_square_eq_legendre
#print axioms RH.InputJoins.Rest.cmCurve_j
#print axioms RH.CMCorners.stabI_card
#print axioms RH.CMCorners.stabρ_card
