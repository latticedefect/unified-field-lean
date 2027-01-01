import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh7.Kohnen
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Nov01.BrandtGolden

/-!
# (H167): Kohnen's `g₆` and the golden block of `B(167)` carry one Hecke module

Tom's thesis, `intake/raw/thesis_rh/L_AUTOMORPHIC_BRIDGE_2026-09-20.md` §"An exact Hecke coordinate bridge at 167" (receipt 362):
on the two-dimensional golden block of `BrandtModule(167)` and the golden part of the Kohnen plus space of `S_{3/2}(668)`,
`T_q^B = T(q²)^K` for `q = 3, 5, 7, 11, 13`, and the ramified operator is `T_{167}^B = −I`.

Here, on the tree's objects:
* **Brandt side** (`RH.ThesisCh4.HeckeLadder.golden_hecke_table`): on the golden vectors `gold1`, `gold2` (Tom's basis: his
  `T₇ = [[−2, −1], [−1, −3]]` is `GoldenAngles`' `B₇` on them), `B_q = a_q + b_q B₂` with
  `(a, b) = (−1, −1), (−1, 0), (−2, 1), (0, 0), (−3, −1)` for `q = 3, 5, 7, 11, 13`.
* **The endpoint**: the golden plane is exactly the `−1` space of the Frobenius swap `frob167`
  (`RH.Connect.BrandtGolden.frob_minus_space_vendored`), the level involution by `Bridge167.level_eq_frob167_vendored`;
  `frob_odd`: `gold1`, `gold2` are odd.
* **Kohnen side** (`RH.ThesisCh7.Kohnen.heckeOK`, on Tom's `g₆` of receipt 110f): `T(q²)` acts on `g₆` by
  `a_q + b_q (y − 1)`, the same `(a, b)`, at `B₂ ↦ a₂ = y − 1 = 1/φ` (`toK`).

So the five Hecke operators act on `g₆` by the Brandt block's own coefficients, and `W = −1` there is why Gross's ternary sum
vanishes on the golden form (`RH.BrandtTower.ip_fixed_odd_vendored`; `Kohnen.lean`). Not here: the signed Heegner divisor
map (receipts 355, 359), which fixes the scale of the intertwiner inside its `ℚ(√5)` of choices.
-/

namespace RH.ThesisCh7.H167

open RH.ThesisCh4.HeckeLadder RH.Connect.BrandtGolden

attribute [-instance] Classical.propDecidable Classical.decEq

/-- A Brandt coefficient pair `a + b B₂` at `B₂ ↦ y − 1`, as a Kohnen pair `A + B y`. -/
def toK (a b : ℤ) : ℤ × ℤ := (a - b, b)

/-- `gold1`, `gold2` are odd under `frob167`. -/
theorem frob_odd : (∀ i, gold1 (frob167 i) = -gold1 i) ∧ (∀ i, gold2 (frob167 i) = -gold2 i) := by
  decide +kernel

/-- **(H167).** The golden block of `B(167)`, its endpoint, and Kohnen's `g₆`: one set of Hecke coefficients. -/
theorem h167 :
    (OnGolden B3 (-1) (-1) ∧ OnGolden B5 (-1) 0 ∧ OnGolden B7 (-2) 1 ∧ OnGolden B11 0 0 ∧ OnGolden B13 (-3) (-1)) ∧
    (∀ v : Fin 15 → ℚ, (∀ i, v (frob167 i) = -v i) ↔
      ∃ a b : ℚ, v = fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ)) ∧
    (Kohnen.heckeOK 3 (toK (-1) (-1)) = true ∧ Kohnen.heckeOK 5 (toK (-1) 0) = true ∧
      Kohnen.heckeOK 7 (toK (-2) 1) = true ∧ Kohnen.heckeOK 11 (toK 0 0) = true ∧
      Kohnen.heckeOK 13 (toK (-3) (-1)) = true) := by
  obtain ⟨h3, h5, h7, h11, h13, -⟩ := golden_hecke_table
  exact ⟨⟨h3, h5, h7, h11, h13⟩, frob_minus_space_vendored,
    Kohnen.hecke_3, Kohnen.hecke_5, Kohnen.hecke_7, Kohnen.hecke_11, Kohnen.hecke_13⟩

end RH.ThesisCh7.H167
