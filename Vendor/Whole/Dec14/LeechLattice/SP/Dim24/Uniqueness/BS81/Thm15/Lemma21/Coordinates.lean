-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/Coordinates.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Coordinates in a `D₂₄` frame

In BS81 Lemma 21 we work in `ℝ²⁴` with an orthonormal frame `e : Fin 24 → ℝ²⁴` coming from the
embedding `D₂₄ ⊆ latticeL C` (Lemma 20). This file defines the coordinate function `coord` and
records the basic expansions in an orthonormal basis (coordinate formula and Parseval).

## Main definitions
* `coord`

## Main statements
* `coord_eq_of_orthonormal`
* `norm_sq_eq_sum_coord_sq`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21

noncomputable section

open scoped RealInnerProductSpace Pointwise

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- Coordinates of a vector in an orthonormal frame `e : Fin 24 → ℝ²⁴`. -/
def coord (e : Fin 24 → ℝ²⁴) (i : Fin 24) (x : ℝ²⁴) : ℝ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ⟪e i, x⟫

private lemma top_le_span_range_of_orthonormal (e : Fin 24 → ℝ²⁴) (he : Orthonormal ℝ e) :
    (⊤ : Submodule ℝ ℝ²⁴) ≤ Submodule.span ℝ (Set.range e) := by
  have htop : Submodule.span ℝ (Set.range e) = ⊤ := by
    have hcard : Fintype.card (Fin 24) = Module.finrank ℝ ℝ²⁴ := by
      -- `finrank(ℝ²⁴) = 24`
      simp [finrank_euclideanSpace]
    exact he.linearIndependent.span_eq_top_of_card_eq_finrank hcard
  exact htop.ge

/-- Expansion of a vector in an orthonormal frame via the coordinates `coord`. -/
theorem coord_eq_of_orthonormal  -- PORT: dropped `public`
    (e : Fin 24 → ℝ²⁴) (he : Orthonormal ℝ e) (x : ℝ²⁴) :
    x = ∑ i : Fin 24, (coord e i x) • e i := by
  let b : OrthonormalBasis (Fin 24) ℝ ℝ²⁴ :=
    OrthonormalBasis.mk he (top_le_span_range_of_orthonormal e he)
  -- Expand `x` in the orthonormal basis and rewrite `coord`.
  simpa [coord, b, OrthonormalBasis.coe_mk] using (OrthonormalBasis.sum_repr' b x).symm

/-- Parseval's identity: the squared norm is the sum of squared coordinates in an orthonormal
frame. -/
theorem norm_sq_eq_sum_coord_sq  -- PORT: dropped `public`
    (e : Fin 24 → ℝ²⁴) (he : Orthonormal ℝ e) (x : ℝ²⁴) :
    ‖x‖ ^ 2 = ∑ i : Fin 24, (coord e i x) ^ 2 := by
  let b : OrthonormalBasis (Fin 24) ℝ ℝ²⁴ :=
    OrthonormalBasis.mk he (top_le_span_range_of_orthonormal e he)
  -- Parseval in the orthonormal basis.
  simpa [coord, b, OrthonormalBasis.coe_mk] using (OrthonormalBasis.sum_sq_inner_right b x).symm

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21

end SPPort  -- PORT: see the namespace line
