-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/Eigen/PermI12CurveIntegrals.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.PermI12Prelude  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Eigen.PermI12Prelude`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.Segments  -- PORT: was `import SpherePacking.Contour.Segments`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Curve-integral representations for `I₁'` through `I₄'`

We rewrite the real integrals `RealIntegrals.I₁'`, ..., `RealIntegrals.I₄'` as contour
integrals along straight segments in `ℂ`. These formulas are used in the contour deformation
step for the `I₁/I₂` and `I₃/I₄` permutation identities.

## Main statements
* `I₁'_eq_curveIntegral_segment`, `I₂'_eq_curveIntegral_segment`
* `I₃'_eq_curveIntegral_segment`, `I₄'_eq_curveIntegral_segment`
-/

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24.AFourier
open MeasureTheory Set Complex Real Filter _root_.Set _root_.Complex _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval Topology RealInnerProductSpace UpperHalfPlane Manifold _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

open MagicFunction.Parametrisations
open MagicFunction
open scoped Interval


/-- `I₁' r` as a contour integral along the segment from `-1` to `-1 + i`. -/
lemma I₁'_eq_curveIntegral_segment (r : ℝ) :  -- PORT: dropped `public`
    RealIntegrals.I₁' r =
      (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
        scalarOneForm (Φ₁' r) z) := by
  rw [RealIntegrals.I₁']
  rw [curveIntegral_segment (ω := scalarOneForm (Φ₁' r)) (-1 : ℂ) ((-1 : ℂ) + Complex.I)]
  have hba : (((-1 : ℂ) + Complex.I) - (-1 : ℂ)) = (Complex.I : ℂ) :=
    SpherePacking.Contour.dir_z₁line
  refine intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) ?_
  intro t ht
  have htIcc : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le zero_le_one] using ht
  have hzlin : AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) t = z₁' t :=
    SpherePacking.Contour.lineMap_z₁_eq_z₁' (t := t) htIcc
  simp [scalarOneForm_apply, RealIntegrals.RealIntegrands.Φ₁, RealIntegrals.ComplexIntegrands.Φ₁',
    Φ₁', hba, hzlin]

/-- `I₂' r` as a contour integral along the segment from `-1 + i` to `i`. -/
lemma I₂'_eq_curveIntegral_segment (r : ℝ) :  -- PORT: dropped `public`
    RealIntegrals.I₂' r =
      (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
        scalarOneForm (Φ₁' r) z) := by
  rw [RealIntegrals.I₂']
  rw [curveIntegral_segment (ω := scalarOneForm (Φ₁' r)) ((-1 : ℂ) + Complex.I) Complex.I]
  have hba : (Complex.I - ((-1 : ℂ) + Complex.I)) = (1 : ℂ) :=
    SpherePacking.Contour.dir_z₂line
  refine intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) ?_
  intro t ht
  have htIcc : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le zero_le_one] using ht
  have hzlin : AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t = z₂' t :=
    SpherePacking.Contour.lineMap_z₂_eq_z₂' (t := t) htIcc
  simp [scalarOneForm_apply, RealIntegrals.RealIntegrands.Φ₂, RealIntegrals.ComplexIntegrands.Φ₂',
    RealIntegrals.ComplexIntegrands.Φ₁', Φ₁', hba, hzlin]

/-- `I₃' r` as a contour integral along the segment from `1` to `1 + i`. -/
lemma I₃'_eq_curveIntegral_segment (r : ℝ) :  -- PORT: dropped `public`
    RealIntegrals.I₃' r =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
        scalarOneForm (Φ₃' r) z) := by
  rw [RealIntegrals.I₃']
  rw [curveIntegral_segment (ω := scalarOneForm (Φ₃' r)) (1 : ℂ) ((1 : ℂ) + Complex.I)]
  have hba : (((1 : ℂ) + Complex.I) - (1 : ℂ)) = (Complex.I : ℂ) :=
    SpherePacking.Contour.dir_z₃line
  refine intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) ?_
  intro t ht
  have htIcc : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le zero_le_one] using ht
  have hzlin : AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t = z₃' t :=
    SpherePacking.Contour.lineMap_z₃_eq_z₃' (t := t) htIcc
  simp [scalarOneForm_apply, RealIntegrals.RealIntegrands.Φ₃, RealIntegrals.ComplexIntegrands.Φ₃',
    Φ₃', hba, hzlin]

/-- `I₄' r` as a contour integral along the segment from `1 + i` to `i`. -/
lemma I₄'_eq_curveIntegral_segment (r : ℝ) :  -- PORT: dropped `public`
    RealIntegrals.I₄' r =
      (∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
        scalarOneForm (Φ₃' r) z) := by
  rw [RealIntegrals.I₄']
  rw [curveIntegral_segment (ω := scalarOneForm (Φ₃' r)) ((1 : ℂ) + Complex.I) Complex.I]
  have hba : (Complex.I - ((1 : ℂ) + Complex.I)) = (-1 : ℂ) :=
    SpherePacking.Contour.dir_z₄line
  refine intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) ?_
  intro t ht
  have htIcc : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le zero_le_one] using ht
  have hzlin : AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t = z₄' t :=
    SpherePacking.Contour.lineMap_z₄_eq_z₄' (t := t) htIcc
  simp [scalarOneForm_apply, RealIntegrals.RealIntegrands.Φ₄, RealIntegrals.ComplexIntegrands.Φ₄',
    RealIntegrals.ComplexIntegrands.Φ₃', Φ₃', hba, hzlin]

/-- A combined segment representation of `I₃' r + I₄' r`. -/
lemma I₃'_add_I₄'_eq_curveIntegral_segments (r : ℝ) :  -- PORT: dropped `public`
    RealIntegrals.I₃' r + RealIntegrals.I₄' r =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
          scalarOneForm (Φ₃' r) z) +
        ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Φ₃' r) z := by
  simp [I₃'_eq_curveIntegral_segment (r := r), I₄'_eq_curveIntegral_segment (r := r)]


end

end SpherePacking.Dim24.AFourier

end SPPort  -- PORT: see the namespace line
