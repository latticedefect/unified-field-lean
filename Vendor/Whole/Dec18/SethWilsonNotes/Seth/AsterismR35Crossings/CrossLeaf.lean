import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProfile

set_option autoImplicit false

namespace R35.Cross

theorem Pattern.edges_sub (P : Pattern) : P.edges ⊆ oct :=
  Finset.filter_subset _ _

theorem distinct_ends {e : E} (h : e ∈ oct) : left e ≠ right e := by
  have he := (mem_oct e).mp h
  exact fun h' => he.ne (congrArg Prod.fst h')

private theorem not_both {e f : E} (he : e ∈ oct) (hf : f ∈ oct) (hne : f ≠ e)
    (hl : left f = left e ∨ right f = left e) :
    left f ≠ right e ∧ right f ≠ right e := by
  have ha := (mem_oct e).mp he
  have hb := (mem_oct f).mp hf
  rcases hl with h|h
  · exact ⟨fun h' => distinct_ends he (h.symm.trans h'), fun h' => hne (Prod.ext h h')⟩
  · refine ⟨fun h' => ?_, fun h' => distinct_ends he (h.symm.trans h')⟩
    rw [h, h'] at hb
    exact (not_lt_of_ge ha.le) hb

/-- The canonical order forbids parallel edges in opposite orientations. -/
theorem small_leaf {s : Finset E} (h : s ⊆ oct) (hn : s.Nonempty) (hs : s.card ≤ 2) :
    ∃ e ∈ s, ∃ a : V, left e ≠ right e ∧ (left e = a ∨ right e = a) ∧
      (∀ f ∈ s, f ≠ e → left f ≠ a ∧ right f ≠ a) := by
  obtain ⟨e,he⟩ := hn
  refine ⟨e,he,?_⟩
  by_cases hl : ∀ f ∈ s, f ≠ e → left f ≠ left e ∧ right f ≠ left e
  · exact ⟨left e,distinct_ends (h he),Or.inl rfl,hl⟩
  refine ⟨right e,distinct_ends (h he),Or.inr rfl,?_⟩
  push Not at hl
  obtain ⟨f,hf,hne,hle⟩ := hl
  have hf' : left f = left e ∨ right f = left e := or_iff_not_imp_left.mpr hle
  have hc : (s.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem he]
    omega
  intro g hg hge
  have hgf : g = f := Finset.card_le_one.mp hc g (Finset.mem_erase.mpr ⟨hge,hg⟩)
    f (Finset.mem_erase.mpr ⟨hne,hf⟩)
  rw [hgf]
  exact not_both (h he) (h hf) hne hf'

end R35.Cross
