-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneIso.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.BiplaneBasic  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.BiplaneBasic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Isomorphisms of `2-(11,5,2)` biplanes

We keep the notion lightweight: an isomorphism is just a permutation of points carrying the
family of blocks to the other family (as a `Finset` of `Finset`s).
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.Biplane

/-- Map a family of blocks by applying a point permutation to each block. -/
def mapBlocks (σ : Equiv Point Point) (T : Finset Block) : Finset Block :=  -- PORT: dropped `public`
  T.map
    { toFun := fun B => B.map σ.toEmbedding
      inj' := by
        intro B B' h
        exact (Finset.map_inj (f := σ.toEmbedding)).1 h }

/-- Membership in `mapBlocks σ T` is membership in `T` after mapping by `σ`. -/
@[simp] lemma mem_mapBlocks {σ : Equiv Point Point} {T : Finset Block} {B : Block} :  -- PORT: dropped `public`
    B ∈ mapBlocks σ T ↔ ∃ B0 ∈ T, B = B0.map σ.toEmbedding := by
  -- `Finset.mem_map` gives `∃ B0 ∈ T, B0.map σ = B`; swap sides for readability.
  simp [mapBlocks, eq_comm]
  exact Iff.rfl  -- PORT: simp now leaves the embedding `{ toFun := fun B => B.map σ.toEmbedding, .. } a` unreduced; the two sides agree definitionally

attribute [grind =] mem_mapBlocks

/-- Mapping blocks by a permutation preserves cardinality. -/
@[simp] lemma card_mapBlocks (σ : Equiv Point Point) (T : Finset Block) :  -- PORT: dropped `public`
    (mapBlocks σ T).card = T.card := by
  simp [mapBlocks]

/-- An isomorphism of biplane structures is a point permutation transporting the block family. -/
def IsIso (D₁ D₂ : Structure) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∃ σ : Equiv Point Point, mapBlocks σ D₁.blocks = D₂.blocks

/-- `mapBlocks` respects composition of permutations. -/
lemma mapBlocks_trans (σ₁ σ₂ : Equiv Point Point) (T : Finset Block) :  -- PORT: dropped `public`
    mapBlocks (σ₁.trans σ₂) T = mapBlocks σ₂ (mapBlocks σ₁ T) := by
  ext B
  constructor  -- PORT: was `simp [mapBlocks, Finset.map_map]`, which now leaves the embedding applications unreduced; membership is unpacked by `mem_mapBlocks` and `Finset.map_map` closes each block
  · intro h  -- PORT: see `constructor` above
    obtain ⟨B0, hB0, rfl⟩ := mem_mapBlocks.1 h  -- PORT: see `constructor` above
    exact mem_mapBlocks.2 ⟨B0.map σ₁.toEmbedding, mem_mapBlocks.2 ⟨B0, hB0, rfl⟩,  -- PORT: see `constructor` above
      (Finset.map_map σ₁.toEmbedding σ₂.toEmbedding B0).symm⟩  -- PORT: see `constructor` above
  · intro h  -- PORT: see `constructor` above
    obtain ⟨B1, hB1, rfl⟩ := mem_mapBlocks.1 h  -- PORT: see `constructor` above
    obtain ⟨B0, hB0, rfl⟩ := mem_mapBlocks.1 hB1  -- PORT: see `constructor` above
    exact mem_mapBlocks.2 ⟨B0, hB0, Finset.map_map σ₁.toEmbedding σ₂.toEmbedding B0⟩  -- PORT: see `constructor` above

/-- `mapBlocks` by the identity permutation is the identity on block families. -/
lemma mapBlocks_refl (T : Finset Block) :  -- PORT: dropped `public`
    mapBlocks (Equiv.refl Point) T = T := by
  ext B
  simp [mapBlocks]

/-- Reflexivity of biplane isomorphism. -/
lemma IsIso.refl (D : Structure) : IsIso D D :=  -- PORT: dropped `public`
  ⟨Equiv.refl _, by simp [mapBlocks_refl]⟩

/-- Symmetry of biplane isomorphism. -/
lemma IsIso.symm {D₁ D₂ : Structure} : IsIso D₁ D₂ → IsIso D₂ D₁ := by  -- PORT: dropped `public`
  rintro ⟨σ, hσ⟩
  refine ⟨σ.symm, ?_⟩
  have h := congrArg (mapBlocks σ.symm) hσ
  calc
    mapBlocks σ.symm D₂.blocks = mapBlocks σ.symm (mapBlocks σ D₁.blocks) := by
      simpa using h.symm
    _ = mapBlocks (σ.trans σ.symm) D₁.blocks := by
      simpa using (mapBlocks_trans (σ₁ := σ) (σ₂ := σ.symm) (T := D₁.blocks)).symm
    _ = mapBlocks (Equiv.refl Point) D₁.blocks := by simp
    _ = D₁.blocks := mapBlocks_refl (T := D₁.blocks)

/-- Transitivity of biplane isomorphism. -/
lemma IsIso.trans {D₁ D₂ D₃ : Structure} : IsIso D₁ D₂ → IsIso D₂ D₃ → IsIso D₁ D₃ := by  -- PORT: dropped `public`
  rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
  refine ⟨σ₁.trans σ₂, ?_⟩
  calc
    mapBlocks (σ₁.trans σ₂) D₁.blocks = mapBlocks σ₂ D₂.blocks := by
      simp [mapBlocks_trans, h₁]
    _ = D₃.blocks := by
      simp [h₂]

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.Biplane

end SPPort  -- PORT: see the namespace line
