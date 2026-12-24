import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProfile

set_option autoImplicit false

namespace R35.Cross

abbrev Draw := Equiv.Perm (Fin 4) × (Fin 4 → Bool)

def geometry (m : Fin 4) (tau : Axis → Fin 3) (ω : Draw) : Pattern := ⟨m,ω.1,ω.2,tau⟩

theorem card_draw : Fintype.card Draw = 384 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun]
  norm_num [Nat.factorial]

theorem six_le_din (m j : Fin 4) : 6 ≤ din m j := (profile m j).2.2.1

theorem din_le_twelve (m j : Fin 4) : din m j ≤ 12 := (profile m j).2.2.2

theorem all_draws (P : Pattern) : P = geometry P.m P.tau (P.perm, P.neg) := rfl

end R35.Cross
