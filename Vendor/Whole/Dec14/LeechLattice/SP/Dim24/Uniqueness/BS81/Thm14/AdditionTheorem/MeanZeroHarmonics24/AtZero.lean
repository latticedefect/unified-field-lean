-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/MeanZeroHarmonics24/AtZero.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.DoubleSumsToHarmonics24  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.DoubleSumsToHarmonics24`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Mean-zero bridge: evaluation at `0`

This step file isolates the algebraic fact that `evalPk24` at `0` vanishes for homogeneous pieces
of positive degree.

## Main statements
* `MeanZeroHarmonics24Steps.evalPk24_at_zero_eq_zero_of_degree_pos_step`
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.Bridge24

noncomputable section

open scoped BigOperators RealInnerProductSpace

open Uniqueness.BS81.LP

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace MeanZeroHarmonics24Steps

/-- Evaluation at the origin vanishes for homogeneous polynomials of positive degree. -/
theorem evalPk24_at_zero_eq_zero_of_degree_pos_step  -- PORT: dropped `public`
    (k : ℕ) (hk : 1 ≤ k)
    (p : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k) :
    evalPk24 (k := k) (y := (0 : ℝ²⁴)) p = 0 := by
  -- Evaluation at `0` is the constant coefficient, which vanishes for homogeneous degree `k > 0`.
  have hpHom :
      MvPolynomial.IsHomogeneous (p.1 : MvPolynomial (Fin 24) ℝ) k := by
    simpa using
      (MvPolynomial.mem_homogeneousSubmodule (σ := Fin 24) (R := ℝ) k
            (p := (p.1 : MvPolynomial (Fin 24) ℝ))).1 p.2
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hconst : MvPolynomial.constantCoeff (p.1 : MvPolynomial (Fin 24) ℝ) = 0 := by
    -- `constantCoeff` is the `0`-monomial coefficient.
    have hcoeff :
        MvPolynomial.coeff (0 : (Fin 24) →₀ ℕ) (p.1 : MvPolynomial (Fin 24) ℝ) = 0 := by
      refine hpHom.coeff_eq_zero ?_
      -- `degree 0 = 0 ≠ k` since `k > 0`.
      simpa using (Ne.symm hk0)
    simpa [MvPolynomial.constantCoeff_eq] using hcoeff
  -- Now compute the evaluation.
  simp [evalPk24, evalPoly24, hconst]

end MeanZeroHarmonics24Steps

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.Bridge24

end SPPort  -- PORT: see the namespace line
