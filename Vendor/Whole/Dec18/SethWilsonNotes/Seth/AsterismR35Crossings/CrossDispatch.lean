import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPlacement
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSigns

set_option autoImplicit false

namespace R35.Cross

def occupied (m : Fin 4) : Finset V := Finset.univ.filter (fun a => kept m a)
def extraSites (m : Fin 4) : Finset V := Finset.univ.filter (fun a => side m a)
def core (m : Fin 4) : Finset V := Finset.univ.filter (fun a => a = tri m a.1)

/-- Literal representatives, in order of the number m of extra vertices. -/
theorem representatives : ∀ m : Fin 4,
    occupied m = ![{v0,v2,v4},{v0,v1,v2,v4},{v0,v1,v2,v3,v4},Finset.univ] m ∧
    extraSites m = ![∅,{v0},{v0,v2},{v0,v2,v4}] m ∧
    core m = ![{v0,v2,v4},{v1,v2,v4},{v1,v3,v4},{v1,v3,v5}] m ∧
    (occupied m).card = 3 + m.val ∧ (extraSites m).card = m.val ∧
    occupied m \ extraSites m = core m := by decide

theorem core_triangle (m : Fin 4) : IsTriangle (core m) := by
  intro a
  refine ⟨decide (a.val < m.val), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro b hb
    exact congrArg Prod.snd (Finset.mem_filter.mp hb).2

/-- The first edge in the script's increasing order, after canonicalization. -/
theorem chord_first (P : Pattern) (e : E) (he : e ∈ oct)
    (hl : left e ∈ core P.m) (hr : right e ∈ core P.m) :
    index (left P.chord) < index (left e) ∨
      left P.chord = left e ∧ index (right P.chord) ≤ index (right e) := by
  have h : ∀ (m : Fin 4) (i j : Axis), i < j →
      index (tri m 0) < index (tri m i) ∨
      tri m 0 = tri m i ∧ index (tri m 1) ≤ index (tri m j) := by decide
  have hh := h P.m _ _ ((mem_oct _).mp he)
  rw [← (Finset.mem_filter.mp hl).2, ← (Finset.mem_filter.mp hr).2] at hh
  exact hh

theorem mask_count_dispatch (P : Pattern) :
    P.masks.card = if P.splitSides then 2 ^ (P.m.val-1) else 1 := by
  rw [Pattern.masks, Finset.card_powerset, Pattern.io_size]
  split <;> simp

end R35.Cross
