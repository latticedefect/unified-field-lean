import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLag
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSlice

set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L : ℕ} [NeZero L]

/-- Exchange all links based in the ball around s on the periodic time circle,
including the temporal links based there. -/
def slab (s t : ZMod L) (i : Fin (lag s t)) : Finset (Link L) :=
  Finset.univ.filter fun k => lag s (k.1 0) ≤ i.val

theorem mem_slab (s t : ZMod L) (i : Fin (lag s t)) (k : Link L) :
    k ∈ slab s t i ↔ lag s (k.1 0) ≤ i.val := by simp [slab]

theorem slab_nested (s t : ZMod L) {i j : Fin (lag s t)} (h : i ≤ j) :
    slab s t i ⊆ slab s t j := by
  intro k hk
  exact (mem_slab _ _ _ _).mpr (((mem_slab _ _ _ _).mp hk).trans h)

theorem slab_source (s t : ZMod L) (i : Fin (lag s t)) (F : C(Slice 0 s, ℝ)) :
    Supports (slab s t i) (probe F) := by
  intro U V h
  apply congrArg F
  funext y j
  apply h (y.val,j.val)
  simp [slab, y.property, lag]

theorem slab_target (s t : ZMod L) (i : Fin (lag s t)) (J : C(Slice 0 t, ℝ)) :
    Supports (slab s t i)ᶜ (probe J) := by
  intro U V h
  apply congrArg J
  funext y j
  apply h (y.val,j.val)
  rw [Finset.mem_compl, mem_slab]
  simpa only [y.property] using i.isLt.not_ge

theorem radius_lt (s t : ZMod L) (i : Fin (lag s t)) : 2*i.val+1 < L := by
  have h := i.isLt
  unfold lag at h
  omega

private theorem crossing_test (s t : ZMod L) (i : Fin (lag s t))
    (x : LatticeSite L) (a b : Fin 4) (hab : a < b) :
    (x,a,b) ∈ boundary (slab s t i) ↔
      a = 0 ∧ ¬ (lag s (x 0) ≤ i.val ↔ lag s (x 0 + 1) ≤ i.val) := by
  have hb : (0 : Fin 4) ≠ b := by omega
  have hb' : latticeShift x b 0 = x 0 := by
    simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hb, add_zero]
  simp only [boundary, Finset.mem_filter, faces_mem, hab, true_and,
    plaqLinks, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_compl, mem_slab, hb']
  by_cases ha : a = 0
  · subst a
    simp only [latticeShift, Pi.add_apply, Pi.single_eq_same]
    tauto
  · have ha' : latticeShift x a 0 = x 0 := by
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm ha), add_zero]
    rw [ha']
    tauto

/-- A crossing plaquette has time direction 0, plus one strictly spatial
direction. Its base lies on exactly one of the two boundary hyperplanes. -/
theorem slab_boundary (s t : ZMod L) (i : Fin (lag s t))
    (x : LatticeSite L) (a b : Fin 4) :
    (x,a,b) ∈ boundary (slab s t i) ↔
      a = 0 ∧ 0 < b ∧ ((x 0-s).val = i.val ∨ (x 0-s).val = L-(i.val+1)) := by
  by_cases hab : a < b
  · rw [crossing_test s t i x a b hab, crossing_arcs s (x 0) i.val (radius_lt s t i)]
    have hb : 0 < b := by omega
    simp only [hb, true_and]
  have hn : (x,a,b) ∉ boundary (slab s t i) := fun h =>
    hab ((faces_mem _).mp (Finset.mem_filter.mp h).1)
  exact iff_of_false hn (fun ⟨he,hb,_⟩ => hab (he.symm ▸ hb))

theorem slab_disjoint (s t : ZMod L) (i j : Fin (lag s t)) (hne : i ≠ j) :
    Disjoint (boundary (slab s t i)) (boundary (slab s t j)) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,a,b⟩ hi hj
  have hi' := ((slab_boundary s t i x a b).mp hi).2.2
  have hj' := ((slab_boundary s t j x a b).mp hj).2.2
  have h1 := radius_lt s t i
  have h2 := radius_lt s t j
  apply hne
  exact Fin.ext (by omega)

end R35.Cut
