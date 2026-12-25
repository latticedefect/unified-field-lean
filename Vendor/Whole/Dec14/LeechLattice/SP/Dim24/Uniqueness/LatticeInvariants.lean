-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/LatticeInvariants.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Norm  -- PORT: was `public import SpherePacking.Dim24.LeechLattice.Norm`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Basis  -- PORT: was `public import SpherePacking.Dim24.LeechLattice.Basis`
import Mathlib.Analysis.InnerProductSpace.Basic

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Lattice invariants for the Leech lattice

This file defines a few standard predicates on `Submodule ℤ ℝ²⁴` and proves that the Leech lattice
satisfies them.

## Main definitions
* `EvenNormSq`, `Integral`, `Rootless`, `Unimodular`

## Main statements
* `integral_of_evenNormSq`
* `leech_evenNormSq`, `leech_integral`, `leech_rootless`, `leech_unimodular`
-/


namespace SpherePacking.Dim24

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

open scoped RealInnerProductSpace
open MeasureTheory

/-- `L` has even squared norms: `‖v‖^2 = 2n` for some `n` (depending on `v`). -/
def EvenNormSq (L : Submodule ℤ ℝ²⁴) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∀ v : ℝ²⁴, v ∈ L → ∃ n : ℕ, ‖v‖ ^ 2 = (2 : ℝ) * n

/-- `L` is integral: all inner products of lattice vectors are integers. -/
def Integral (L : Submodule ℤ ℝ²⁴) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∀ u v : ℝ²⁴, u ∈ L → v ∈ L → ∃ m : ℤ, ⟪u, v⟫ = m

/-- `L` has no vectors of squared norm `2`. -/
def Rootless (L : Submodule ℤ ℝ²⁴) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∀ v : ℝ²⁴, v ∈ L → v ≠ 0 → ‖v‖ ^ 2 ≠ (2 : ℝ)

/-- `L` is unimodular (covolume `1`). -/
def Unimodular (L : Submodule ℤ ℝ²⁴) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ZLattice.covolume L volume = 1

/-- A lattice with even norm squares is integral (by the polarization identity). -/
lemma integral_of_evenNormSq (L : Submodule ℤ ℝ²⁴) (hEven : EvenNormSq L) : Integral L := by  -- PORT: dropped `public`
  intro u v hu hv
  have huv : u + v ∈ L := add_mem hu hv
  rcases hEven u hu with ⟨a, ha⟩
  rcases hEven v hv with ⟨b, hb⟩
  rcases hEven (u + v) huv with ⟨c, hc⟩
  refine ⟨(c : ℤ) - (a : ℤ) - (b : ℤ), ?_⟩
  have hadd : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real u v
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have : ⟪u, v⟫ = (c : ℝ) - (a : ℝ) - (b : ℝ) := by
    have : (2 : ℝ) * ⟪u, v⟫ = (2 : ℝ) * (c : ℝ) - (2 : ℝ) * (a : ℝ) - (2 : ℝ) * (b : ℝ) := by
      linarith [hadd, ha, hb, hc]
    nlinarith [this, h2]
  norm_cast at this
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this

/-- The Leech lattice has even squared norms. -/
lemma leech_evenNormSq : EvenNormSq LeechLattice := by  -- PORT: dropped `public`
  simpa [EvenNormSq] using leech_norm_sq_eq_two_mul

/-- The Leech lattice is integral. -/
lemma leech_integral : Integral LeechLattice :=  -- PORT: dropped `public`
  by simpa using integral_of_evenNormSq (L := LeechLattice) leech_evenNormSq

/-- The Leech lattice is rootless: it contains no nonzero vectors of squared norm `2`. -/
lemma leech_rootless : Rootless LeechLattice := by  -- PORT: dropped `public`
  intro v hv hv0
  have h2 : (2 : ℝ) ≤ ‖v‖ := leech_norm_lower_bound v hv hv0
  have hsq : (4 : ℝ) ≤ ‖v‖ ^ 2 := by nlinarith [h2]
  intro h
  nlinarith [hsq, h]

/-- The Leech lattice is unimodular. -/
lemma leech_unimodular : Unimodular LeechLattice := by  -- PORT: dropped `public`
  simpa [Unimodular] using leech_covolume

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
