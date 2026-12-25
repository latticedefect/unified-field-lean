-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/CodeFromDes.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.LinearAlgebra.Span.Defs  -- PORT: was `public import Mathlib.LinearAlgebra.Span.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.SteinerDefs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.SteinerDefs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.LinearCode  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.LinearCode`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# A binary linear code from a Witt design

Given a Steiner system `S : SteinerSystem 24 8 5`, this file defines the binary linear code
spanned by the indicator vectors of its blocks. Concretely, we take the `ZMod 2`-submodule spanned
by block words and view it as a `Code 24`.

Roadmap source (in-repo): `paper/Notes/CodingTheory/golay_uniqueness_from_biplane.tex`.
Supporting exposition: `paper/Bro08Witt/brouwer_witt_designs_golay_mathieu.tex`.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

namespace GolayUniquenessSteps.WittDesignUniqueTheory.ClassicalWitt

noncomputable section

open CodeFromOctadsAux

/-- The set of indicator words coming from a block set. -/
def blockWordSet (blocks : Set (Finset (Fin 24))) : Set (BinWord 24) :=  -- PORT: dropped `@[expose]`, dropped `public`
  {w | ∃ B : Finset (Fin 24), B ∈ blocks ∧ w = wordOfFinset (n := 24) B}

/-- The `ZMod 2`-submodule spanned by block indicator words. -/
def blockSubmodule (blocks : Set (Finset (Fin 24))) :  -- PORT: dropped `@[expose]`, dropped `public`
    Submodule (ZMod 2) (BinWord 24) :=
  Submodule.span (ZMod 2) (blockWordSet blocks)

/-- The code spanned by a block set (as a `Set` of words). -/
def codeFromBlocks (blocks : Set (Finset (Fin 24))) : Code 24 :=  -- PORT: dropped `@[expose]`, dropped `public`
  (blockSubmodule blocks : Set (BinWord 24))

/-- The code `codeFromBlocks blocks` is a linear code. -/
lemma isLinearCode_codeFromBlocks (blocks : Set (Finset (Fin 24))) :  -- PORT: dropped `public`
    IsLinearCode (codeFromBlocks blocks) := by
  refine ⟨?_, ?_⟩
  · exact (blockSubmodule blocks).zero_mem
  · intro x y hx hy
    exact (blockSubmodule blocks).add_mem hx hy

/-- The code spanned by the blocks of a Steiner system. -/
def codeFromSteinerSystem (S : SteinerSystem 24 8 5) : Code 24 :=  -- PORT: dropped `@[expose]`, dropped `public`
  codeFromBlocks S.blocks

/-- The code `codeFromSteinerSystem S` is a linear code. -/
lemma isLinearCode_codeFromSteinerSystem (S : SteinerSystem 24 8 5) :  -- PORT: dropped `public`
    IsLinearCode (codeFromSteinerSystem S) :=
  isLinearCode_codeFromBlocks (blocks := S.blocks)

end

end GolayUniquenessSteps.WittDesignUniqueTheory.ClassicalWitt

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
