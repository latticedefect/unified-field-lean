import Mathlib
import Vendor.Whole.Dec19.MordellWeil.HeightDoor
import Vendor.Whole.Dec19.MordellWeil.Stoll.MordellWeil

/-!
# The rank of `E(ℚ)` as a number

Michael Stoll's Mordell–Weil theorem (`WeierstrassCurve.Affine.fg_point_of_numberField`, in `Stoll/MordellWeil.lean`) applied
to `y² = x³ + Ax + B` over `ℚ`, next to the canonical height of `HeightDoor`:

* `fg_shortWeierstrass`: `E_{A,B}(ℚ)` is finitely generated;
* `rank A B`: its rank, `Module.finrank ℤ`;
* `weak`: the hypothesis of `fg_point_of_weak` holds over every number field, so that theorem has no open input;
* `mordellWeil_canon`: finitely generated, with the canonical height positive off torsion, and finitely many torsion
  points.

On the proof path: `rank A B` is the left side of the Birch and Swinnerton-Dyer rank statement, now a defined number on the
tree's own curve, and `pair` of `HeightDoor` is the form whose Gram determinant on a basis is the regulator.
-/

set_option autoImplicit false

namespace RH.MordellWeil

open WeierstrassCurve Alpoge.Corollaries

section NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F} [W.IsElliptic]

/-- **The weak Mordell–Weil theorem**, in the form `fg_point_of_weak` takes: `2 E(K)` has finite index in `E(K)`. -/
theorem weak : (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  have : AddGroup.FG W.Point := Affine.fg_point_of_numberField
  exact AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg W.Point two_ne_zero

end NumberField

variable {A B : ℤ}

/-- **Mordell–Weil on `y² = x³ + Ax + B` over `ℚ`.** -/
theorem fg_shortWeierstrass (hd : negCubicDiscr A B ≠ 0) : AddGroup.FG (ShortWeierstrassPoint A B) :=
  haveI := isElliptic_shortWeierstrass hd
  Affine.fg_point_of_numberField

/-- The rank of `E_{A,B}(ℚ)`. -/
noncomputable def rank (A B : ℤ) : ℕ := Module.finrank ℤ (ShortWeierstrassPoint A B)

/-- **The arithmetic side, with no hypothesis.** `E_{A,B}(ℚ)` is finitely generated, its torsion is finite, and the
canonical height is positive on every point of infinite order. -/
theorem mordellWeil_canon (hd : negCubicDiscr A B ≠ 0) :
    AddGroup.FG (ShortWeierstrassPoint A B) ∧ Finite (AddCommGroup.torsion (ShortWeierstrassPoint A B)) ∧
      ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → 0 < canon P :=
  haveI := isElliptic_shortWeierstrass hd
  ⟨fg_shortWeierstrass hd, Affine.finite_torsion, fun _ hP => canon_pos hd hP⟩

end RH.MordellWeil
