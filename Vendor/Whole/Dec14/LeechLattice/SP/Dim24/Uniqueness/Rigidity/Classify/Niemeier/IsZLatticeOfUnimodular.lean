-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/Niemeier/IsZLatticeOfUnimodular.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.LatticeInvariants  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.LatticeInvariants`
import Mathlib.MeasureTheory.Group.FundamentalDomain  -- PORT: was `public import Mathlib.MeasureTheory.Group.FundamentalDomain`
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace  -- PORT: was `public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace`
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional`
import Mathlib.Topology.Bases  -- PORT: was `public import Mathlib.Topology.Bases`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Unimodular implies full rank

In this repo, `Unimodular L` is defined as `ZLattice.covolume L volume = 1`.
Since `ZLattice.covolume` is defined using `MeasureTheory.addCovolume`, and `ENNReal.toReal ⊤ = 0`,
any lattice whose action admits *only* infinite-volume fundamental domains has covolume `0`.

We use this to show: if `L` is discrete and unimodular in `ℝ²⁴`, then it spans `ℝ²⁴` over `ℝ`.

## Main definitions
* `IsZLatticeOfUnimodular.spanR`

## Main statements
* `IsZLatticeOfUnimodular.countable_of_discrete`
* `IsZLatticeOfUnimodular.volume_univ_orthogonal_eq_top`
-/


namespace SpherePacking.Dim24.Uniqueness.RigidityClassify

noncomputable section

open scoped RealInnerProductSpace Topology
open MeasureTheory

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace IsZLatticeOfUnimodular

variable (L : Submodule ℤ ℝ²⁴)

/-- The real span of `L`, as an `ℝ`-subspace of `ℝ²⁴`. -/
  -- PORT: dropped `@[expose]`
abbrev spanR : Submodule ℝ ℝ²⁴ :=  -- PORT: dropped `public`
  Submodule.span ℝ (L : Set ℝ²⁴)

/-- The underlying set of `L` is contained in its real span `spanR L`. -/
lemma subset_spanR : (L : Set ℝ²⁴) ⊆ (spanR (L := L)) := by  -- PORT: dropped `public`
  intro x hx
  exact Submodule.subset_span hx

/-! ### Countability -/

/-- A discrete `ℤ`-submodule of `ℝ²⁴` is countable. -/
lemma countable_of_discrete [DiscreteTopology L] : Countable L := by  -- PORT: dropped `public`
  -- A discrete separable space is countable; `L` is separable as a subspace of `ℝ²⁴`.
  haveI : TopologicalSpace.SeparableSpace L := by infer_instance
  exact (TopologicalSpace.separableSpace_iff_countable (α := L)).1 (by infer_instance)

/-! ### Orthogonal complement nontriviality -/

/-- If `spanR L` is not all of `ℝ²⁴`, then its orthogonal complement is nontrivial. -/
lemma orthogonal_ne_bot_of_spanR_ne_top (h : spanR (L := L) ≠ ⊤) :  -- PORT: dropped `public`
    (spanR (L := L))ᗮ ≠ ⊥ := by
  intro hbot
  exact h (by simpa [Submodule.orthogonal_eq_bot_iff] using hbot)

/-- If `spanR L` is not all of `ℝ²⁴`, then the orthogonal complement has infinite volume. -/
lemma volume_univ_orthogonal_eq_top (h : spanR (L := L) ≠ ⊤) :  -- PORT: dropped `public`
    volume (Set.univ : Set (↥((spanR (L := L))ᗮ))) = ⊤ := by
  have hne : (spanR (L := L))ᗮ ≠ ⊥ := orthogonal_ne_bot_of_spanR_ne_top (L := L) h
  haveI : Nontrivial ((spanR (L := L))ᗮ) :=
    Submodule.nontrivial_iff_ne_bot.mpr hne
  simp_all

end IsZLatticeOfUnimodular

end

end SpherePacking.Dim24.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
