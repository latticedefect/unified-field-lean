-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/WordFinset.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniqueness.CodeFromOctadsAux`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Words and supports as a finset equivalence

We bundle the fact that binary words `Fin n → ZMod 2` are in bijection with their supports.
This is a key bridge for translating coding-theory statements into finset combinatorics.
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniquenessSteps.CodeFromOctads

noncomputable section

open scoped symmDiff

open GolayBounds
open CodeFromOctadsAux

/-- The equivalence between a binary word and the finset of indices where it is `1`. -/
def wordSupportEquiv (n : ℕ) : BinWord n ≃ Finset (Fin n) where  -- PORT: dropped `@[expose]`, dropped `public`
  toFun := support (n := n)
  invFun := wordOfFinset (n := n)
  left_inv := by
    intro w
    exact (word_eq_wordOfFinset_support (w := w)).symm
  right_inv := by
    intro B
    exact support_wordOfFinset (n := n) B

/-- Unfolding lemma for `wordSupportEquiv`. -/
@[simp] lemma wordSupportEquiv_apply (n : ℕ) (w : BinWord n) :  -- PORT: dropped `public`
    wordSupportEquiv n w = support w := rfl

/-- Unfolding lemma for the inverse of `wordSupportEquiv`. -/
@[simp] lemma wordSupportEquiv_symm_apply (n : ℕ) (B : Finset (Fin n)) :  -- PORT: dropped `public`
    (wordSupportEquiv n).symm B = wordOfFinset (n := n) B := rfl

/-- Addition of indicator words corresponds to symmetric difference of supports. -/
lemma wordOfFinset_add {n : ℕ} (A B : Finset (Fin n)) :  -- PORT: dropped `public`
    (fun i => wordOfFinset (n := n) A i + wordOfFinset (n := n) B i) =
      wordOfFinset (n := n) (A ∆ B) := by
  funext i
  grind (splits := 2) only [wordOfFinset, Finset.mem_symmDiff]

/-- Cardinality of `s ∆ t` in terms of `|s|`, `|t|`, and `|s ∩ t|`. -/
lemma card_symmDiff_eq_card_add_card_sub_two_mul_card_inter  -- PORT: dropped `public`
    {α : Type} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card = s.card + t.card - 2 * (s ∩ t).card := by
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (Nat.eq_sub_of_add_eq (card_symmDiff_add_two_mul_card_inter (A := s) (B := t)))

attribute [grind =] card_symmDiff_eq_card_add_card_sub_two_mul_card_inter

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayUniquenessSteps.CodeFromOctads

end SPPort  -- PORT: see the namespace line
