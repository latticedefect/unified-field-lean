import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLabels

set_option autoImplicit false

namespace R35.Cross

/-- k₁ = 3 − m and k₃ = 3 − j. -/
def din (m j : Fin 4) : ℕ := m.val + 6 + j.val

def exponent (j : Fin 4) : ℝ := if j = 0 then 3 else 4

theorem profile (m j : Fin 4) :
    (3 - m.val) + m.val + (3 - j.val) + j.val = 6 ∧
    m.val + 2 * (3 - j.val) + 3 * j.val = din m j ∧
    6 ≤ din m j ∧ din m j ≤ 12 := by
  unfold din
  omega

theorem all_profiles (k₁ k₂ k₃ k₄ : ℕ) (hs : k₁+k₂+k₃+k₄ = 6) (ht : k₃+k₄ = 3) :
    ∃ m j : Fin 4, k₁ = 3 - m.val ∧ k₂ = m.val ∧ k₃ = 3 - j.val ∧ k₄ = j.val := by
  exact ⟨⟨k₂, by omega⟩, ⟨k₄, by omega⟩, by dsimp; omega, rfl, by dsimp; omega, rfl⟩

theorem exponent_cases (j : Fin 4) : exponent j = 3 ∨ exponent j = 4 := by
  unfold exponent
  split <;> simp

theorem mem_oct : ∀ e : E, e ∈ oct ↔ (left e).1 < (right e).1 := by decide

theorem mem_induced (m : Fin 4) (e : E) :
    e ∈ induced m ↔ (left e).1 < (right e).1 ∧ kept m (left e) ∧ kept m (right e) := by
  simp only [induced, Finset.mem_filter, mem_oct, Bool.and_eq_true]

def extras (m : Fin 4) : Finset Axis := Finset.univ.filter (fun a => a.val < m.val)
def sides (m : Fin 4) (b : Axis → Bool) : Finset Axis := (extras m).filter (fun a => b a)

theorem extras_size : ∀ m : Fin 4, (extras m).card = m.val := by decide

namespace Pattern

variable (P : Pattern)

def aIn : Finset Axis := sides P.m P.incoming
def aOut : Finset Axis := sides P.m (fun a => !P.incoming a)
def splitSides : Prop := P.aIn.Nonempty ∧ P.aOut.Nonempty
instance : Decidable P.splitSides := by unfold splitSides; infer_instance

theorem edges_size : P.edges.card = 3 + 2 * P.m.val + P.m.val.choose 2 := by
  have h : ∀ m : Fin 4, (induced m).card = 3 + 2*m.val + m.val.choose 2 := by decide
  exact h _

theorem sides_size : P.aIn.card + P.aOut.card = P.m.val := by
  simpa [aIn, aOut, sides, extras_size] using
    (extras P.m).card_filter_add_card_filter_not (fun a => P.incoming a = true)

theorem io_product : P.io.card = P.aIn.card * P.aOut.card := by
  have h : ∀ (m : Fin 4) (a b c : Bool), (crossing m ![a,b,c]).card =
      (sides m ![a,b,c]).card * (sides m (fun j => !(![a,b,c] j))).card := by decide
  have he : P.incoming = ![P.incoming 0,P.incoming 1,P.incoming 2] := by
    funext a
    fin_cases a <;> rfl
  rw [io, aIn, aOut, he]
  exact h _ _ _ _

theorem io_size : P.io.card = if P.splitSides then P.m.val - 1 else 0 := by
  rw [io_product]
  have hs := P.sides_size
  unfold splitSides
  simp only [← Finset.card_pos]
  split
  · have ha : P.aIn.card = 1 ∨ P.aOut.card = 1 := by omega
    rcases ha with h|h <;> rw [h] <;> simp only [one_mul, mul_one] <;> omega
  · have ha : P.aIn.card = 0 ∨ P.aOut.card = 0 := by omega
    rcases ha with h|h <;> rw [h] <;> simp

theorem masks_size : P.masks.card = 2 ^ (P.aIn.card * P.aOut.card) := by
  rw [masks, Finset.card_powerset, io_product]

theorem mask_membership (S : Finset E) :
    S ∈ P.masks ↔ ∀ e ∈ S, e ∈ P.edges ∧ side P.m (left e) ∧ side P.m (right e) ∧
      P.incoming (left e).1 ≠ P.incoming (right e).1 := by
  simp only [masks, Finset.mem_powerset, Finset.subset_iff, io, crossing, Finset.mem_filter,
    Bool.and_eq_true, bne_iff_ne, and_assoc, edges]

theorem ordinary_size : P.ordinary.card + P.io.card = P.edges.card :=
  Finset.card_sdiff_add_card_eq_card P.io_sub

end Pattern

end R35.Cross
