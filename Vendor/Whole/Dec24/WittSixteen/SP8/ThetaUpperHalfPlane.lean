-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/Niemeier/ThetaUpperHalfPlane.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITT8: rank-8 copy of the `SP16/` file of the same name (`ℝ¹⁶ → ℝ⁸`, namespace `Dim16 → Rank8`, weight `8 → 4`), for `Vendor/Whole/Dec24/WittSixteen/ThetaEight.lean`; the `PORT:` lines are the original port's.
import Vendor.Whole.Dec24.WittSixteen.SP8.ThetaTransform  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.ThetaTransform`
import Vendor.Whole.Dec24.WittSixteen.SP8.DualSelf  -- PORT: was `import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.DualSelf`
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Theta series on the upper half-plane

This is a lightweight bridge layer between the analytic theta series `thetaSeries L : ℂ → ℂ`
and the modular-forms framework, which is phrased over `UpperHalfPlane` (`ℍ`).

We only record the `T`-invariance (for even lattices) and the `S`-transformation law (for even
unimodular lattices), in the explicit `ℍ` terms that are convenient for later use.

## Main definitions
* `thetaSeriesUHP`

## Main statements
* `thetaSeries_transform_S_of_even_unimodular`
* `thetaSeriesUHP_vadd_one`
* `thetaSeriesUHP_mk_inv_neg`
-/


namespace SpherePacking.Rank8.Uniqueness.RigidityClassify
noncomputable section

open scoped RealInnerProductSpace
open Complex UpperHalfPlane MeasureTheory _root_.Complex _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- For an even unimodular lattice `L` in rank `8`, the analytic theta series satisfies the usual
`S`-transformation law. -/
theorem thetaSeries_transform_S_of_even_unimodular  -- PORT: dropped `public`
    (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : EvenNormSq L) (hUnimod : Unimodular L) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSeries L (-1 / τ) = (-(τ * Complex.I)) ^ (4 : ℂ) * thetaSeries L τ := by
  have hS := thetaSeries_transform_S (L := L) (τ := τ) hτ
  have hcov : ZLattice.covolume L volume = 1 := by simpa [Unimodular] using hUnimod
  have hdual : DualLattice L = L := by
    simpa using
      (dualLattice_eq_of_integral_unimodular (L := L)
        (integral_of_evenNormSq (L := L) hEven) hUnimod)
  simpa [hcov, hdual, mul_assoc, mul_left_comm, mul_comm] using hS

/-- Theta series viewed as a function on `ℍ` by restriction. -/
  -- PORT: dropped `@[expose]`
noncomputable def thetaSeriesUHP (L : Submodule ℤ ℝ⁸) (z : ℍ) : ℂ :=  -- PORT: dropped `public`
  thetaSeries L (z : ℂ)

/-- `T`-invariance of the theta series on `ℍ`, for even lattices. -/
theorem thetaSeriesUHP_vadd_one  -- PORT: dropped `public`
    (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : EvenNormSq L) (z : ℍ) :
    thetaSeriesUHP L ((1 : ℝ) +ᵥ z) = thetaSeriesUHP L z := by
  -- `((1 : ℝ) +ᵥ z : ℂ) = (1 : ℂ) + z`, then commute to match `τ + 1`.
  simpa [thetaSeriesUHP, UpperHalfPlane.coe_vadd, add_comm] using
    (thetaSeries_add_one_of_even (L := L) hEven (τ := (z : ℂ)))

/-- `S`-transformation of the theta series on `ℍ`, for even unimodular lattices. -/
theorem thetaSeriesUHP_mk_inv_neg  -- PORT: dropped `public`
    (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : EvenNormSq L) (hUnimod : Unimodular L) (z : ℍ) :
    thetaSeriesUHP L (UpperHalfPlane.mk (-z : ℂ)⁻¹ z.im_inv_neg_coe_pos) =
      (-(z : ℂ) * Complex.I) ^ (4 : ℂ) * thetaSeriesUHP L z := by
  -- `(-1 / z) = (-z)⁻¹`, and the `S`-action on `ℍ` is given by `z ↦ (-z)⁻¹`.
  simpa [thetaSeriesUHP, div_eq_mul_inv, UpperHalfPlane.coe_mk, inv_neg, mul_assoc] using
    (thetaSeries_transform_S_of_even_unimodular (L := L) hEven hUnimod (τ := (z : ℂ)) z.2)

end

end SpherePacking.Rank8.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
