-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneFromSharp/EvenBasis.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.PunctureEven  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.PunctureEven`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Even-weight basis words on a dodecad complement

This file corresponds to Lemma `even_basis` in the in-repo note
`paper/Notes/CodingTheory/golay_uniqueness_from_biplane.tex`:
given a labeled `12`-set `T = {t₀,t₁,...,t₁₁}`, the `11` weight-2 words `t₀+tᵢ` form a basis of the
even-weight code on `T`.

In the Lean development we embed those words back into length `24` via `evenWeightCode S`, where
`S : Finset (Fin 24)` plays the role of the dodecad support being punctured away.
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

namespace GolayUniquenessSteps.WittDesignUniqueTheory.BiplaneFromSharp

noncomputable section

open GolayUniquenessSteps.CodeFromOctadsAux

/-- The weight-2 word supported on the pair `{t0,t1}`. -/
def evenBasisWord (t0 t1 : Fin 24) : BinWord 24 :=  -- PORT: dropped `@[expose]`, dropped `public`
  wordOfFinset (n := 24) ({t0, t1} : Finset (Fin 24))

/-- The family of weight-2 words `{t0, t i}` indexed by `i : Fin 11`. -/
def evenBasisFamily (t0 : Fin 24) (t : Fin 11 → Fin 24) : Fin 11 → BinWord 24 :=  -- PORT: dropped `@[expose]`, dropped `public`
  fun i => evenBasisWord t0 (t i)

/-- If `t0,t1 ∉ S` are distinct, then `evenBasisWord t0 t1` lies in `evenWeightCode S`. -/
theorem evenBasisWord_mem_evenWeightCode  -- PORT: dropped `public`
    (S : Finset (Fin 24)) {t0 t1 : Fin 24}
    (ht0 : t0 ∉ S) (ht1 : t1 ∉ S) (hne : t0 ≠ t1) :
    evenBasisWord t0 t1 ∈ evenWeightCode S := by
  refine ⟨?_, ?_⟩
  · intro i hiS
    have hiB : i ∉ ({t0, t1} : Finset (Fin 24)) := by
      intro hi
      have : i = t0 ∨ i = t1 := by simpa using hi
      rcases this with rfl | rfl
      · exact ht0 hiS
      · exact ht1 hiS
    simp [evenBasisWord, wordOfFinset, hiB]
  · have hw : weight (evenBasisWord t0 t1) = 2 := by
      simpa [evenBasisWord, GolayBounds.weight_eq_card_support, support_wordOfFinset] using
        (Finset.card_pair hne)
    simp [hw]

end

end GolayUniquenessSteps.WittDesignUniqueTheory.BiplaneFromSharp

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
