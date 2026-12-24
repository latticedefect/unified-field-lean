import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace R35.Cross.Patch

/-- Selecting the crossing edges first gives exactly the fiber of the full
product expansion under intersection with the crossing set. -/
def crossingFiber : Prop := ∀ {A : Type} [DecidableEq A] {B C S : Finset A}
    (_hc : C ⊆ B) (_hs : S ⊆ C) (f : A → ℝ),
    (∏ e ∈ B \ C, (1 + f e)) * (∏ e ∈ S, f e) =
      ∑ s ∈ B.powerset.filter (fun s => s ∩ C = S), ∏ e ∈ s, f e

theorem crossing_fiber : crossingFiber := by
  unfold crossingFiber
  intro A _ B C S hc hs f
  have hd {s : Finset A} (h : s ∈ (B \ C).powerset) : Disjoint s C :=
    Finset.disjoint_left.mpr fun _ he => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp h he)).2
  have he {s : Finset A} (h : s ∈ (B \ C).powerset) : (s ∪ S) \ C = s := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1,h2⟩ => h1.resolve_right (fun t => h2 (hs t)),
      fun h1 => ⟨Or.inl h1, Finset.disjoint_left.mp (hd h) h1⟩⟩
  rw [Finset.prod_one_add, Finset.sum_mul]
  refine Finset.sum_bij (fun s _ => s ∪ S) ?_ ?_ ?_ ?_
  · intro s h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.Subset.trans (Finset.mem_powerset.mp h)
        Finset.sdiff_subset) (Finset.Subset.trans hs hc)), ?_⟩
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h1,h2⟩ => h1.resolve_left (fun t => Finset.disjoint_left.mp (hd h) t h2),
      fun h1 => ⟨Or.inr h1, hs h1⟩⟩
  · intro s h t k hst
    exact (he h).symm.trans ((congrArg (fun u => u \ C) hst).trans (he k))
  · intro t h
    obtain ⟨ht, hS⟩ := Finset.mem_filter.mp h
    refine ⟨t \ C, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro e he'
      obtain ⟨ht', hn⟩ := Finset.mem_sdiff.mp he'
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp ht ht', hn⟩
    · rw [← hS]
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
  · intro s h
    exact (Finset.prod_union (Disjoint.mono_right hs (hd h))).symm

end R35.Cross.Patch
