-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/Isometry/Types.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Patterns  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Patterns`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma17.Shell4  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma17.Shell4`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma20.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma20.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Type I/II/III subsets of the shell

In the BS81 Lemma 21 counting argument, shell vectors are split into three families (`TypeI`,
`TypeII`, `TypeIII`) according to which integer coordinate pattern they realize.

This file isolates these definitions so later modules can depend on them without importing the
full counting development.

## Main definitions
* `CodeIsGolayCountFinal.TypeI`
* `CodeIsGolayCountFinal.TypeII`
* `CodeIsGolayCountFinal.TypeIII`
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

noncomputable section

open Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open Uniqueness.BS81
open Uniqueness.BS81.Thm15.Lemma21

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace CodeIsGolayCountFinal

local notation "shell4" => Uniqueness.BS81.latticeShell4

/-!
## Pattern subclasses of the shell
-/

/-- Type I vectors: shell vectors whose integer coordinates satisfy `isPattern2`. -/
def TypeI (C : Set ℝ²⁴)  -- PORT: dropped `@[expose]`, dropped `public`
    (hDn : Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24) : Set ℝ²⁴ :=
  {u : ℝ²⁴ | u ∈ shell4 C ∧ ∃ z : Fin 24 → ℤ,
      (∀ i : Fin 24, scaledCoord hDn.e i u = (z i : ℝ)) ∧ isPattern2 z}

/-- Type II vectors: shell vectors whose integer coordinates satisfy `isPattern1`. -/
def TypeII (C : Set ℝ²⁴)  -- PORT: dropped `@[expose]`, dropped `public`
    (hDn : Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24) : Set ℝ²⁴ :=
  {u : ℝ²⁴ | u ∈ shell4 C ∧ ∃ z : Fin 24 → ℤ,
      (∀ i : Fin 24, scaledCoord hDn.e i u = (z i : ℝ)) ∧ isPattern1 z}

/-- Type III vectors: shell vectors whose integer coordinates satisfy `isPattern3`. -/
def TypeIII (C : Set ℝ²⁴)  -- PORT: dropped `@[expose]`, dropped `public`
    (hDn : Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24) : Set ℝ²⁴ :=
  {u : ℝ²⁴ | u ∈ shell4 C ∧ ∃ z : Fin 24 → ℤ,
      (∀ i : Fin 24, scaledCoord hDn.e i u = (z i : ℝ)) ∧ isPattern3 z}

end CodeIsGolayCountFinal

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

end SPPort  -- PORT: see the namespace line
