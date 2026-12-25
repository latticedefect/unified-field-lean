-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/MobiusInv/Segments.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Convex.PathConnected  -- PORT: was `public import Mathlib.Analysis.Convex.PathConnected`
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Algebra.GroupWithZero

import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.Basic  -- PORT: was `public import SpherePacking.Contour.MobiusInv.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.Segments  -- PORT: was `import SpherePacking.Contour.Segments`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Mobius inversion on segments

This file proves continuity of `SpherePacking.mobiusInv` along the two line segments
`-1 → -1 + I` and `-1 + I → I`.

These lemmas are used to form `Path.map'` images under `mobiusInv` in the dim-8 and dim-24
permutation/contour-change arguments.
-/

namespace SpherePacking

noncomputable section

open Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

private lemma continuousOn_mobiusInv_segment_of_ne_zero (a b : ℂ)
    (segment_ne_zero : ∀ t : Set.Icc (0 : ℝ) 1, Path.segment a b t ≠ 0) :
    ContinuousOn mobiusInv (Set.range (Path.segment a b)) := by
  rintro _ ⟨t, rfl⟩
  simpa [mobiusInv] using! (continuousAt_inv₀ (segment_ne_zero t)).neg.continuousWithinAt

/-- `mobiusInv` is continuous on the segment `-1 → -1 + I`. -/
lemma continuousOn_mobiusInv_segment_z₁ :  -- PORT: dropped `public`
    ContinuousOn mobiusInv
      (Set.range (Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I))) := by
  simpa using continuousOn_mobiusInv_segment_of_ne_zero (-1) (-1 + I) segment_z₁_ne_zero

/-- `mobiusInv` is continuous on the segment `-1 + I → I`. -/
lemma continuousOn_mobiusInv_segment_z₂ :  -- PORT: dropped `public`
    ContinuousOn mobiusInv
      (Set.range (Path.segment ((-1 : ℂ) + Complex.I) Complex.I)) := by
  simpa using continuousOn_mobiusInv_segment_of_ne_zero (-1 + I) I segment_z₂_ne_zero

/-! ### Canonical mapped paths -/

/-- The segment `-1 → -1 + I` mapped by `mobiusInv`, bundled as a path. -/
abbrev mobiusInv_segment_z₁ :  -- PORT: dropped `public`
    Path (mobiusInv (-1 : ℂ)) (mobiusInv ((-1 : ℂ) + Complex.I)) :=
  (Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I)).map'
    (f := mobiusInv)
    (by
      simpa using continuousOn_mobiusInv_segment_z₁)

/-- The segment `-1 + I → I` mapped by `mobiusInv`, bundled as a path. -/
abbrev mobiusInv_segment_z₂ :  -- PORT: dropped `public`
    Path (mobiusInv ((-1 : ℂ) + Complex.I)) (mobiusInv Complex.I) :=
  (Path.segment ((-1 : ℂ) + Complex.I) Complex.I).map'
    (f := mobiusInv)
    (by
      simpa using continuousOn_mobiusInv_segment_z₂)

end

end SpherePacking

end SPPort  -- PORT: see the namespace line
