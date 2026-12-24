import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeaf

set_option autoImplicit false

namespace R35.Cross

def triangleEdges (b : Axis → Bool) : Finset E :=
  {((0,b 0),(1,b 1)), ((0,b 0),(2,b 2)), ((1,b 1),(2,b 2))}

def triangles : Finset (Finset E) := Finset.univ.image triangleEdges

theorem triangles_le : triangles.card ≤ 8 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_univ, Fintype.card_fun]
  norm_num [Axis]

private def incident (s : Finset E) (a : V) : Finset E :=
  s.filter (fun e => left e = a ∨ right e = a)

private theorem no_parallel_axis {s : Finset E} (h : s ⊆ oct) (i : Axis) :
    Disjoint (incident s (i,false)) (incident s (i,true)) := by
  apply Finset.disjoint_left.mpr
  intro e hf ht
  obtain ⟨he,hf⟩ := Finset.mem_filter.mp hf
  have hl := (mem_oct _).mp (h he)
  have hh := (Finset.mem_filter.mp ht).2
  rcases hf with h1|h1 <;> rcases hh with h2|h2
  · simp [h1] at h2
  · simp [h1,h2] at hl
  · simp [h1,h2] at hl
  · simp [h1] at h2

private theorem triangle_mem (b : Axis → Bool) (i j : Axis) (hl : i < j) :
    ((i,b i),(j,b j)) ∈ triangleEdges b := by
  have hh : ∀ i j : Axis, i < j → i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by decide
  have h := hh i j hl
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [triangleEdges]

/-- Two distinct occupied sites on the same axis of a leafless support would
require at least four edges. A leafless triple therefore fits in one triangle. -/
theorem triple_leaf {s : Finset E} (h : s ⊆ oct) (hs : s.card = 3) (ht : s ∉ triangles) :
    ∃ e ∈ s, ∃ a : V, left e ≠ right e ∧ (left e = a ∨ right e = a) ∧
      (∀ f ∈ s, f ≠ e → left f ≠ a ∧ right f ≠ a) := by
  by_contra hleaf
  have hlo (a : V) (ha : (incident s a).Nonempty) : 2 ≤ (incident s a).card := by
    by_contra hn
    have hpos := Finset.card_pos.mpr ha
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show (incident s a).card = 1 by omega)
    obtain ⟨hes,hea⟩ := Finset.mem_filter.mp (show e ∈ incident s a by simp [he])
    apply hleaf
    refine ⟨e,hes,a,distinct_ends (h hes),hea,fun f hf hne => ?_⟩
    have hey (hx : left f = a ∨ right f = a) : False := by
      have hh : f ∈ incident s a := Finset.mem_filter.mpr ⟨hf,hx⟩
      exact hne (Finset.mem_singleton.mp (he ▸ hh))
    exact ⟨fun hh => hey (.inl hh), fun hh => hey (.inr hh)⟩
  have hsep (i : Axis) (hf : (incident s (i,false)).Nonempty) :
      ¬(incident s (i,true)).Nonempty := by
    intro hr
    have hu : (incident s (i,false) ∪ incident s (i,true)).card ≤ s.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint (no_parallel_axis h i)] at hu
    have := hlo _ hf
    have := hlo _ hr
    omega
  let b := fun i => decide (incident s (i,true)).Nonempty
  have hsel (a : V) (ha : (incident s a).Nonempty) : a.2 = b a.1 := by
    rcases a with ⟨i,j⟩
    cases j
    · exact (decide_eq_false (hsep i ha)).symm
    · exact (decide_eq_true ha).symm
  have hh : s ⊆ triangleEdges b := by
    rintro ⟨⟨i,a⟩,⟨j,c⟩⟩ he
    have hi : a = b i := hsel (i,a) ⟨_, Finset.mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
    have hj : c = b j := hsel (j,c) ⟨_, Finset.mem_filter.mpr ⟨he,Or.inr rfl⟩⟩
    rw [hi,hj]
    exact triangle_mem b i j ((mem_oct _).mp (h he))
  have hcard : (triangleEdges b).card = 3 := by simp [triangleEdges]
  apply ht
  exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,
    (Finset.eq_of_subset_of_card_le hh (by omega)).symm⟩

end R35.Cross
