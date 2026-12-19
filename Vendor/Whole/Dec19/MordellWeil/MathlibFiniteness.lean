/-
Copyright (c) 2021 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.GroupTheory.Finiteness

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `GroupTheory/Finiteness.lean`, the declarations our pin
-- 0df444a lacks (`IsMulFG.of_ker_le`; their class `IsMulFG` (finite generation as a semigroup, for groups the same as finite generation as a group, their `Group.isMulFG_iff`) does not exist at our pin, so the statement is written with our `Group.FG` and the proof is redone with our API), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

section Extension

variable {G G' : Type*} [Group G] [Group G']

-- Note that the following fails for monoids in place of groups (e.g., consider `ℕ →₀ ℕ` (the free
-- commutative monoid on countably many generators) and the degree map `x ↦ ∑ i, x i` to `ℕ`.
-- Its kernel is `⊥` and its image is `ℕ`, both finitely generated, but `ℕ →₀ ℕ` is not.)
open Subgroup MonoidHom in
/-- If `f : G → G'` satisfies `f.ker ≤ H` and both `f.range` and `H` are finitely generated,
then so is `G`. This implies that `G` is finitely generated when there exists a short exact
sequence `G'' → G → G' → 1` with `G'` and `G''` finitely generated. -/
@[to_additive /-- If `f : G → G'` satisfies `f.ker ≤ H` and both `f.range` and `H` are finitely
generated, then so is `G`. This implies that `G` is finitely generated when there exists a short
exact sequence `G'' → G → G' → 0` with `G'` and `G''` finitely generated. -/]
-- PORT: their `theorem IsMulFG.of_ker_le {H : Subgroup G} (f : G →* G') (h : f.ker ≤ H) [IsMulFG H]
-- [IsMulFG f.range] : IsMulFG G`, with `IsMulFG` ↦ `Group.FG`; their proof uses their `IsMulFG` API
theorem Group.FG.of_ker_le {H : Subgroup G} (f : G →* G') (h : f.ker ≤ H) [Group.FG H]
    [Group.FG f.range] :
    Group.FG G := by
  classical
  obtain ⟨t, ht⟩ := (Group.fg_iff_subgroup_fg f.range).mp ‹_›
  have hts : (t : Set G') ⊆ f '' Set.univ := fun x hx ↦ by
    obtain ⟨y, hy⟩ : x ∈ f.range := ht ▸ subset_closure hx
    exact ⟨y, trivial, hy⟩
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hts
  rw [Finset.coe_image, ← MonoidHom.map_closure, Subgroup.map_eq_range_iff, codisjoint_iff] at ht
  have hsup : closure (s : Set G) ⊔ H = ⊤ := top_le_iff.mp (ht.ge.trans (sup_le_sup_left h _))
  exact Group.fg_def.mpr (hsup ▸ (Subgroup.FG.sup ⟨s, rfl⟩ ((Group.fg_iff_subgroup_fg H).mp ‹_›)))

end Extension
