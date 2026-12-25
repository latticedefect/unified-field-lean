-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ReconstructedCanonBiplane.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.BiplaneBasic  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.BiplaneBasic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# A canonical biplane on `Fin 11`

This file defines an explicit `2-(11,5,2)` biplane structure on `Fin 11`, used as a fixed target
for reconstruction and uniqueness arguments. The distinguished block is
`{0,1,2,3,4}`, and the remaining ten blocks each contain exactly two points from this block and
three points from `{5,6,7,8,9,10}`.

The particular choice of explicit model is not important: any fixed biplane would serve as a
canonical target once uniqueness up to isomorphism is established.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

noncomputable section

namespace GolayUniquenessSteps.WittDesignUniqueTheory.ReconstructedCanonicalBiplane

open Biplane

/-- The distinguished block `{0,1,2,3,4}`. -/
def B0 : Block := ({(0 : Point), 1, 2, 3, 4} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `0,1` and the triple `{5,6,7}`. -/
def B01 : Block := ({(0 : Point), 1, 5, 6, 7} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `0,2` and the triple `{7,9,10}`. -/
def B02 : Block := ({(0 : Point), 2, 7, 9, 10} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `0,3` and the triple `{5,8,10}`. -/
def B03 : Block := ({(0 : Point), 3, 5, 8, 10} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `0,4` and the triple `{6,8,9}`. -/
def B04 : Block := ({(0 : Point), 4, 6, 8, 9} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `1,2` and the triple `{6,8,10}`. -/
def B12 : Block := ({(1 : Point), 2, 6, 8, 10} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `1,3` and the triple `{7,8,9}`. -/
def B13 : Block := ({(1 : Point), 3, 7, 8, 9} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `1,4` and the triple `{5,9,10}`. -/
def B14 : Block := ({(1 : Point), 4, 5, 9, 10} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `2,3` and the triple `{5,6,9}`. -/
def B23 : Block := ({(2 : Point), 3, 5, 6, 9} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `2,4` and the triple `{5,7,8}`. -/
def B24 : Block := ({(2 : Point), 4, 5, 7, 8} : Block)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The block containing `3,4` and the triple `{6,7,10}`. -/
def B34 : Block := ({(3 : Point), 4, 6, 7, 10} : Block)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The list of all blocks of the canonical biplane. -/
def canonBlocks : Finset Block :=  -- PORT: dropped `@[expose]`, dropped `public`
  {B0, B01, B02, B03, B04, B12, B13, B14, B23, B24, B34}

/-- The canonical biplane has `11` blocks. -/
lemma canonBlocks_card : canonBlocks.card = 11 := by decide  -- PORT: dropped `public`

/-- Every canonical block has cardinality `5`. -/
lemma block_card (B : Block) (hB : B ∈ canonBlocks) : B.card = 5 := by  -- PORT: dropped `public`
  rcases (by simpa [canonBlocks] using hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
    <;> decide

/-- Any two distinct canonical blocks intersect in exactly `2` points. -/
lemma inter_card  -- PORT: dropped `public`
    {B B' : Block} (hB : B ∈ canonBlocks) (hB' : B' ∈ canonBlocks) (hne : B ≠ B') :
    (B ∩ B').card = 2 := by
  rcases (by simpa [canonBlocks] using hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl <;>
    rcases (by simpa [canonBlocks] using hB') with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl
    <;> first | cases hne rfl | decide

/-- The canonical biplane structure on `Fin 11` with block set `canonBlocks`. -/
def canonicalStructure : Biplane.Structure where  -- PORT: dropped `@[expose]`, dropped `public`
  blocks := canonBlocks
  blocks_card := canonBlocks_card
  block_card := block_card
  inter_card := by
    intro B B' hB hB' hne
    exact inter_card (hB := hB) (hB' := hB') hne

/-- The block finset `canonBlocks` is definitionally `canonicalStructure.blocks`. -/
lemma canonBlocks_eq_blocks : canonBlocks = canonicalStructure.blocks := rfl  -- PORT: dropped `public`

end GolayUniquenessSteps.WittDesignUniqueTheory.ReconstructedCanonicalBiplane

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
