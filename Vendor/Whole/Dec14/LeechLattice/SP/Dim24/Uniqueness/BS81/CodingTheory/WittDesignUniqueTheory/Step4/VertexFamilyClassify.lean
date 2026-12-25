-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/Step4/VertexFamilyClassify.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.Step4.AuxLemmas  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.Step4.Aux` (file renamed: `Aux` is a reserved module name at Lean 4.33)
import Mathlib.Data.List.Sublists

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Classifying vertex families (computational)

This file provides a computational classification of vertex families for the canonical `2-(6,3,2)`
design, in a form convenient for Step 4.

We introduce a lightweight boolean predicate on `List BlockIdx` that checks the paper conditions:
`length = 4`, no duplicates, pairwise block intersections have card `1`, and the union of points is
all of `Fin 6`. We then enumerate all `4`-sublists of `finRange 10` and certify by `decide` that
there are exactly five such families, matching `famA`-`famE`.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

namespace Design23632

/-- Boolean check that all pairs of blocks in the list intersect in `1` point. -/
def allPairsInterOneB : List BlockIdx → Bool  -- PORT: dropped `@[expose]`, dropped `public`
  | [] => true
  | i :: is =>
      (is.all (fun j => decide ((blk i ∩ blk j).card = 1))) && allPairsInterOneB is

/-- The propositional version of `allPairsInterOneB`. -/
def PairwiseInterOne (L : List BlockIdx) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  L.Pairwise fun i j => (blk i ∩ blk j).card = 1

/-- `allPairsInterOneB` returns `true` exactly when `PairwiseInterOne` holds. -/
lemma allPairsInterOneB_eq_true_iff (L : List BlockIdx) :  -- PORT: dropped `public`
    allPairsInterOneB L = true ↔ PairwiseInterOne L := by
  induction L with
  | nil =>
      simp [allPairsInterOneB, PairwiseInterOne]
  | cons i is ih =>
      simp [allPairsInterOneB, PairwiseInterOne, ih, List.pairwise_cons, List.all_eq_true,
        decide_eq_true_eq]

/-- Boolean predicate for being a vertex family (length `4`). -/
def isVertexFamilyIdxB₄ (L : List BlockIdx) : Bool :=  -- PORT: dropped `@[expose]`, dropped `public`
  decide (L.length = 4) &&
  decide L.Nodup &&
  allPairsInterOneB L &&
  decide ((L.toFinset.image blk).sup id = (Finset.univ : Finset Point))

/-- All vertex families, found by filtering `4`-sublists of `finRange 10`. -/
def vertexFamilies₄ : List (List BlockIdx) :=  -- PORT: dropped `public`
  (List.sublistsLen 4 (List.finRange 10)).filter isVertexFamilyIdxB₄

/-- The precomputed list of vertex families agrees with `[famE, famD, famC, famB, famA]`. -/
lemma vertexFamilies₄_eq : vertexFamilies₄ = [famE, famD, famC, famB, famA] := by decide  -- PORT: dropped `public`

/-- Classify a vertex family given as a finset of indices, via `listOfFam`. -/
lemma classify_vertexFamilyIdxB₄_toFinset  -- PORT: dropped `public`
    (F : Finset BlockIdx) (hF : isVertexFamilyIdxB₄ (listOfFam F) = true) :
    F = famA' ∨ F = famB' ∨ F = famC' ∨ F = famD' ∨ F = famE' := by
  have hF' :
      (((listOfFam F).length = 4 ∧ (listOfFam F).Nodup) ∧ allPairsInterOneB (listOfFam F) = true) ∧
        (listOfFam F).toFinset.sup blk = (Finset.univ : Finset Point) := by
    simpa [isVertexFamilyIdxB₄, Bool.and_eq_true_iff] using hF
  have hlen : (listOfFam F).length = 4 := hF'.1.1.1
  have hmem_sublists : listOfFam F ∈ List.sublistsLen 4 (List.finRange 10) :=
    (List.mem_sublistsLen.2 ⟨listOfFam_sublist F, hlen⟩)
  have hmem : listOfFam F ∈ vertexFamilies₄ := by
    simp [vertexFamilies₄, hmem_sublists, hF]
  have hmem' :
      listOfFam F = famE ∨ listOfFam F = famD ∨ listOfFam F = famC ∨ listOfFam F = famB ∨
        listOfFam F = famA := by
    simpa [vertexFamilies₄_eq] using hmem
  rcases hmem' with h | h | h | h | h
  · have : F = famE' := by
      simpa [listOfFam_toFinset (F := F), famE'] using congrArg List.toFinset h
    grind
  · have : F = famD' := by
      simpa [listOfFam_toFinset (F := F), famD'] using congrArg List.toFinset h
    grind
  · have : F = famC' := by
      simpa [listOfFam_toFinset (F := F), famC'] using congrArg List.toFinset h
    grind
  · have : F = famB' := by
      simpa [listOfFam_toFinset (F := F), famB'] using congrArg List.toFinset h
    grind
  · have : F = famA' := by
      simpa [listOfFam_toFinset (F := F), famA'] using congrArg List.toFinset h
    grind

end Design23632

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
