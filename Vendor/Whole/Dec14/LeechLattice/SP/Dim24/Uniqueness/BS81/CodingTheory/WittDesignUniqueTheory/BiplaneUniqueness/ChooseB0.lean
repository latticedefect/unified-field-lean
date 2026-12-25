-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneUniqueness/ChooseB0.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.BiplaneParams  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.BiplaneParams`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.BiplaneUniqueness.Extract  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.BiplaneUniqueness.Extract`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Setup for biplane uniqueness

We pick a distinguished block `B₀ ∈ D.blocks` and define its complement `U = univ \\ B₀`.
This corresponds to the first line of the proof of Theorem `thm:biplane_unique` in the in-repo note
`paper/Notes/CodingTheory/golay_uniqueness_from_biplane.tex`.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

namespace GolayUniquenessSteps.WittDesignUniqueTheory.BiplaneUniqueness.Aux

noncomputable section

variable (D : Biplane.Structure)

/-- A biplane has at least one block. -/
lemma blocks_card_pos : 0 < D.blocks.card := by simp [D.blocks_card]

/-- A distinguished block in a biplane structure (chosen nonconstructively). -/
def chooseBlock : Biplane.Block :=  -- PORT: dropped `public`
  Classical.choose <| Finset.card_pos.1 (blocks_card_pos D)

/-- The chosen block is indeed a member of `D.blocks`. -/
lemma chooseBlock_mem : chooseBlock D ∈ D.blocks :=  -- PORT: dropped `public`
  (Classical.choose_spec <| Finset.card_pos.1 (blocks_card_pos D))

lemma chooseBlock_card : (chooseBlock D).card = 5 :=
  D.block_card _ (chooseBlock_mem D)

/-- The complement of the chosen block, viewed as a finset of points. -/
def U : Finset Biplane.Point := U0 (B0 := chooseBlock D)

lemma mem_U_iff {x : Biplane.Point} : x ∈ U D ↔ x ∉ chooseBlock D := by
  simpa [U] using (mem_U0_iff (B0 := chooseBlock D) (x := x))

attribute [grind =] mem_U_iff

lemma U_card : (U D).card = 6 := by
  simpa [U] using U0_card (D := D) (B0 := chooseBlock D) (chooseBlock_mem D)

lemma union_chooseBlock_U : chooseBlock D ∪ U D = (Finset.univ : Finset Biplane.Point) := by
  ext x
  by_cases hx : x ∈ chooseBlock D <;> simp [Finset.mem_union, mem_U_iff (D := D), hx]

lemma disjoint_chooseBlock_U : Disjoint (chooseBlock D) (U D) := by
  refine Finset.disjoint_left.2 ?_
  intro x hxB hxU
  exact (mem_U_iff (D := D) (x := x)).1 hxU hxB

end

end GolayUniquenessSteps.WittDesignUniqueTheory.BiplaneUniqueness.Aux

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
