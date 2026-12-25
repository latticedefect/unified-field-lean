-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/ScaledCoord.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.IntegerCoords  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IntegerCoords`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Basic lemmas about `scaledCoord`

This file relates `coord` and `scaledCoord` and records that, in an orthonormal frame, equality of
all scaled coordinates determines the vector.

## Main statements
* `sqrt8_ne_zero`
* `coord_eq_scaledCoord_div_sqrt8`
* `scaledCoord_sub`
* `eq_of_scaledCoord_eq`
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21

noncomputable section

open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- `Real.sqrt 8` is nonzero. -/
lemma sqrt8_ne_zero : (Real.sqrt 8 : ℝ) ≠ 0 := by  -- PORT: dropped `public`
  have : (0 : ℝ) < 8 := by norm_num
  exact Real.sqrt_ne_zero'.2 this

/-- The coordinate `coord e i x` is `scaledCoord e i x / √8`. -/
lemma coord_eq_scaledCoord_div_sqrt8  -- PORT: dropped `public`
    (e : Fin 24 → ℝ²⁴) (i : Fin 24) (x : ℝ²⁴) :
    coord e i x = scaledCoord e i x / Real.sqrt 8 := by
  simp [scaledCoord]

/-- `scaledCoord` is additive with respect to subtraction. -/
lemma scaledCoord_sub (e : Fin 24 → ℝ²⁴) (i : Fin 24) (x y : ℝ²⁴) :  -- PORT: dropped `public`
    scaledCoord e i (x - y) = scaledCoord e i x - scaledCoord e i y := by
  simp [scaledCoord, coord, inner_sub_right, mul_sub]

/-- In an orthonormal frame, a vector is determined by its `scaledCoord` values. -/
lemma eq_of_scaledCoord_eq  -- PORT: dropped `public`
    (e : Fin 24 → ℝ²⁴) (he : Orthonormal ℝ e) {x y : ℝ²⁴}
    (h : ∀ i : Fin 24, scaledCoord e i x = scaledCoord e i y) :
    x = y := by
  have hcoord : ∀ i : Fin 24, coord e i x = coord e i y := by
    intro i
    have := congrArg (fun t : ℝ => t / Real.sqrt 8) (h i)
    simpa [coord_eq_scaledCoord_div_sqrt8] using this
  calc
    x = ∑ i : Fin 24, (coord e i x) • e i := coord_eq_of_orthonormal e he x
    _ = ∑ i : Fin 24, (coord e i y) • e i := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [hcoord i]
    _ = y := (coord_eq_of_orthonormal e he y).symm

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21

end SPPort  -- PORT: see the namespace line
