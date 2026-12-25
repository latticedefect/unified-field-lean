-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/FundamentalDomain.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.LatticeInvariants  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.LatticeInvariants`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Fundamental domains from unimodularity

In this repo `Unimodular L` is the ad-hoc assertion `ZLattice.covolume L volume = 1`.
Since `ZLattice.covolume` is the real part of `MeasureTheory.addCovolume`, which is `0` when no
fundamental domain exists, unimodularity forces the existence of an additive fundamental domain.

## Main statements
* `hasAddFundamentalDomain_of_unimodular`
-/

namespace SpherePacking.Dim24.Uniqueness.RigidityClassify

open MeasureTheory

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
/-- A unimodular lattice admits an additive fundamental domain. -/
theorem hasAddFundamentalDomain_of_unimodular (L : Submodule ℤ ℝ²⁴)  -- PORT: dropped `public`
    (hUnimod : Unimodular L) :
    MeasureTheory.HasAddFundamentalDomain L ℝ²⁴ volume := by
  by_contra hFD
  have h0 : ZLattice.covolume L volume = 0 := by
    simp [ZLattice.covolume, MeasureTheory.addCovolume, hFD]
  exact zero_ne_one ((show (0 : ℝ) = 1 from h0.symm.trans hUnimod))

end SpherePacking.Dim24.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
