-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/Span.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Algebra.Module.Equiv.Basic  -- PORT: was `public import Mathlib.Algebra.Module.Equiv.Basic`
import Mathlib.LinearAlgebra.Span.Defs  -- PORT: was `public import Mathlib.LinearAlgebra.Span.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.LinearCode  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.LinearCode`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Span of octads in a binary linear code

For a code `C : Code 24`, we consider the indicator words of its octads and the `ZMod 2`-submodule
they span. These objects are used to compare codes that share the same octads, and to transport
this span along coordinate permutations.

## Main definitions
* `octadWordSet`
* `octadSubmodule`
* `permuteLinearEquiv`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniquenessSteps.CodeFromOctads

noncomputable section

open LinearCode
open CodeFromOctadsAux

local notation "Word" => BinWord 24

/-- The set of indicator words of octads of a code `C`. -/
def octadWordSet (C : Code 24) : Set Word :=  -- PORT: dropped `@[expose]`, dropped `public`
  {w | ∃ B : Finset (Fin 24), B ∈ octadsFromCode C ∧ w = wordOfFinset (n := 24) B}

/-- The `ZMod 2`-submodule spanned by the octad indicator words of `C`. -/
def octadSubmodule (C : Code 24) : Submodule (ZMod 2) Word :=  -- PORT: dropped `@[expose]`, dropped `public`
  Submodule.span (ZMod 2) (octadWordSet C)

/-- If `B` is an octad coming from `C`, then its indicator word lies in `C`. -/
lemma wordOfFinset_mem_code_of_mem_octads {C : Code 24} {B : Finset (Fin 24)}  -- PORT: dropped `public`
    (hB : B ∈ octadsFromCode C) :
    wordOfFinset (n := 24) B ∈ C := by
  rcases hB with ⟨w, hwC, _hw8, rfl⟩
  -- `w` is uniquely determined by its support.
  have hw : wordOfFinset (n := 24) (support w) = w :=
    (word_eq_wordOfFinset_support (w := w)).symm
  simpa [hw] using hwC

/-- For a linear code, the octad span is contained in the associated submodule. -/
lemma octadSubmodule_le_codeSubmodule (C : Code 24) (hC : IsLinearCode C) :  -- PORT: dropped `public`
    octadSubmodule C ≤ submodule (n := 24) C hC := by
  -- It suffices to show every generator is a codeword.
  refine Submodule.span_le.2 ?_
  rintro w ⟨B, hB, rfl⟩
  exact wordOfFinset_mem_code_of_mem_octads (C := C) hB

/-- Linear equivalence given by permuting coordinates (restricted to length `24`). -/
def permuteLinearEquiv (σ : Equiv (Fin 24) (Fin 24)) : Word ≃ₗ[ZMod 2] Word :=  -- PORT: dropped `@[expose]`, dropped `public`
  LinearEquiv.funCongrLeft (R := ZMod 2) (M := ZMod 2) σ

/-- Evaluation lemma for `permuteLinearEquiv`. -/
@[simp] lemma permuteLinearEquiv_apply (σ : Equiv (Fin 24) (Fin 24)) (w : Word)  -- PORT: dropped `public`
    (i : Fin 24) : permuteLinearEquiv σ w i = w (σ i) := by
  simp [permuteLinearEquiv]

/-- Permuting the indicator word corresponds to mapping the underlying finset. -/
lemma permuteWord_wordOfFinset (σ : Equiv (Fin 24) (Fin 24)) (B : Finset (Fin 24)) :  -- PORT: dropped `public`
    permuteWord (n := 24) σ (wordOfFinset (n := 24) B) =
      wordOfFinset (n := 24) (B.map σ.symm.toEmbedding) := by
  funext i
  simp [permuteWord, wordOfFinset, Finset.mem_map_equiv]

attribute [grind =] permuteWord_wordOfFinset

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniquenessSteps.CodeFromOctads

end SPPort  -- PORT: see the namespace line
