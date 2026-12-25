-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/Biplane23632.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.Finset.Card  -- PORT: was `public import Mathlib.Data.Finset.Card`
import Mathlib.Data.Fintype.Basic  -- PORT: was `public import Mathlib.Data.Fintype.Basic`
import Mathlib.Tactic.FinCases

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Uniqueness of the `2-(6,3,2)` design

This file follows `paper/Notes/CodingTheory/golay_uniqueness_from_biplane.tex`,
Lemma `23632_unique`.

## Main definitions
* `Design23632.canonicalBlocks`
* `Design23632.pairCount`
* `Design23632.Is23632`

## Main statements
* `Design23632.canonical_is23632`
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory
noncomputable section

namespace Design23632

/-- The point type for the `2-(6,3,2)` design. -/
abbrev Point := Fin 6  -- PORT: dropped `public`
/-- A block is a finite set of points. In an `Is23632` design, blocks have cardinality `3`. -/
abbrev Block := Finset Point  -- PORT: dropped `public`

/-- The canonical family of ten blocks of the `2-(6,3,2)` design. -/
def canonicalBlocks : Finset Block :=  -- PORT: dropped `@[expose]`, dropped `public`
  { ({0, 1, 2} : Block),
    ({0, 1, 4} : Block),
    ({0, 2, 3} : Block),
    ({0, 3, 5} : Block),
    ({0, 4, 5} : Block),
    ({1, 2, 5} : Block),
    ({1, 3, 4} : Block),
    ({1, 3, 5} : Block),
    ({2, 3, 4} : Block),
    ({2, 4, 5} : Block) }

/-- Count how many blocks in `T` contain both points `a` and `b`. -/
def pairCount (T : Finset Block) (a b : Point) : ℕ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (T.filter fun B => a ∈ B ∧ b ∈ B).card

/-- Predicate asserting that `T` is a `2-(6,3,2)` design. -/
def Is23632 (T : Finset Block) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  T.card = 10 ∧
  (∀ B ∈ T, B.card = 3) ∧
  (∀ a b : Point, a ≠ b → pairCount T a b = 2)

/-- The canonical family of blocks satisfies `Is23632`. -/
lemma canonical_is23632 : Is23632 canonicalBlocks := by  -- PORT: dropped `public`
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro B hB
    rcases (by simpa [canonicalBlocks] using hB) with
      rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · intro a b hab
    fin_cases a <;> fin_cases b <;> try cases hab rfl
    all_goals decide

end Design23632

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
