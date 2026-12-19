import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Subgroup.Ker
open Subgroup MonoidHom in
theorem Group.FG.of_ker_le {G G' : Type*} [Group G] [Group G'] {H : Subgroup G} (f : G →* G')
    (h : f.ker ≤ H) [Group.FG H] [Group.FG f.range] : Group.FG G := by
  classical
  obtain ⟨t, ht⟩ := (Group.fg_iff_subgroup_fg f.range).mp ‹_›
  have hts : (t : Set G') ⊆ f '' Set.univ := fun x hx ↦ by
    obtain ⟨y, hy⟩ : x ∈ f.range := ht ▸ subset_closure hx
    exact ⟨y, trivial, hy⟩
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hts
  rw [Finset.coe_image, ← MonoidHom.map_closure, Subgroup.map_eq_range_iff, codisjoint_iff] at ht
  have hsup : closure (s : Set G) ⊔ H = ⊤ := top_le_iff.mp (ht.ge.trans (sup_le_sup_left h _))
  exact Group.fg_def.mpr (hsup ▸ (Subgroup.FG.sup ⟨s, rfl⟩ ((Group.fg_iff_subgroup_fg H).mp ‹_›)))
#print axioms Group.FG.of_ker_le
