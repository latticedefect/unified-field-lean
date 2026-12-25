-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/Niemeier/Setup.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.Discrete  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.Discrete`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.FundamentalDomain  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.FundamentalDomain`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Setup objects for the Niemeier/Leech step

This file introduces a small structure bundling the ad-hoc predicates used in this repo
(`EvenNormSq`, `Unimodular`, `Rootless`) together with the basic typeclass consequences needed
for later analytic/combinatorial arguments (e.g. discreteness, existence of a fundamental domain).

No classification results are proved here.

## Main definitions
* `EvenUnimodularRootlessLattice`
-/


namespace SpherePacking.Dim24.Uniqueness.RigidityClassify

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
/-- A rank-24 candidate for the Niemeier/Leech classification step. -/
structure EvenUnimodularRootlessLattice where  -- PORT: dropped `public`
  /-- The underlying `ℤ`-submodule of `ℝ²⁴`. -/
  L : Submodule ℤ ℝ²⁴
  /-- Evenness of squared norms (ad-hoc predicate used throughout this repo). -/
  hEven : EvenNormSq L
  /-- Unimodularity, expressed as `ZLattice.covolume L volume = 1`. -/
  hUnimod : Unimodular L
  /-- Rootlessness: no vectors of squared norm `2`. -/
  hRootless : Rootless L

namespace EvenUnimodularRootlessLattice

variable (X : EvenUnimodularRootlessLattice)

/-- An even rootless lattice has the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology X.L :=  -- PORT: dropped `public`
  instDiscreteTopology_of_even_rootless (L := X.L) X.hEven X.hRootless

/-- A unimodular lattice admits an additive fundamental domain. -/
theorem hasAddFundamentalDomain :  -- PORT: dropped `public`
    MeasureTheory.HasAddFundamentalDomain X.L ℝ²⁴ MeasureTheory.volume :=
  hasAddFundamentalDomain_of_unimodular (L := X.L) X.hUnimod

/-- Evenness of squared norms implies integrality of inner products. -/
theorem integral : Integral X.L :=  -- PORT: dropped `public`
  integral_of_evenNormSq (L := X.L) X.hEven

end SpherePacking.Dim24.Uniqueness.RigidityClassify.EvenUnimodularRootlessLattice

end SPPort  -- PORT: see the namespace line
