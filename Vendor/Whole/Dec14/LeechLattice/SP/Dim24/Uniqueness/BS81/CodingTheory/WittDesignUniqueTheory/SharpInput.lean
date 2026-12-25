-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/SharpInput.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayDefs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayDefs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.Orthogonality  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.Orthogonality`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Sharp Golay input assumptions

Besides `IsExtendedBinaryGolayCode` (linearity/cardinality/minimum distance), the biplane-reduction
route uses extra hypotheses:
- self-orthogonality,
- doubly evenness,
- and the sharp weight-`8` count `759`.

This file packages those assumptions without changing the project-wide definition of
`IsExtendedBinaryGolayCode`.
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory
noncomputable section

namespace GolayUniquenessSteps.WittDesignUniqueTheory

/-- A code is doubly even if every codeword has weight divisible by `4`. -/
def IsDoublyEven (C : Code 24) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∀ ⦃w : BinWord 24⦄, w ∈ C → 4 ∣ weight w

/-- Sharp BS81 Lemma 21 coding input (the hypotheses of `golay_uniqueness_from_biplane.tex`). -/
structure IsSharpBS81GolayInput (C : Code 24) : Prop where  -- PORT: dropped `public`
  linear : IsLinearCode C
  card_eq : Set.ncard C = 2 ^ 12
  minDist_eq : minDist C = 8
  selfOrth : IsSelfOrthogonal C
  doublyEven : IsDoublyEven C
  weight8_card : Set.ncard (weight8Words C) = 759

attribute [grind cases] IsSharpBS81GolayInput

/-- A convenience lemma: `minDist = 8` implies `8 ≤ minDist`. -/
lemma IsSharpBS81GolayInput.minDist_ge (C : Code 24) (hC : IsSharpBS81GolayInput C) :  -- PORT: dropped `public`
    8 ≤ minDist C := by
  simp [hC.minDist_eq]

attribute [grind →] IsSharpBS81GolayInput.minDist_ge

/-!
From the sharp BS81 coding input, the weight-`8` supports form a Steiner system `S(5,8,24)`.

This is Proposition `steiner` in `paper/Notes/CodingTheory/golay_uniqueness_from_biplane.tex`.
In the codebase, it is already available as `WittDesign.steiner_S_5_8_24_of_weight8_count` in
`CodingTheory/GolayDefs.lean`.
-/

/-- From sharp input assumptions, the weight-`8` supports form a Steiner system `S(5,8,24)`. -/
theorem steiner_S_5_8_24_of_sharp  -- PORT: dropped `public`
    (C : Code 24) (hC : IsSharpBS81GolayInput C) :
    ∃ S : SteinerSystem 24 8 5, S.blocks = octadsFromCode C := by
  have hmin : 8 ≤ minDist C := hC.minDist_ge
  exact WittDesign.steiner_S_5_8_24_of_weight8_count (C := C) hmin hC.weight8_card

end GolayUniquenessSteps.WittDesignUniqueTheory
end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
