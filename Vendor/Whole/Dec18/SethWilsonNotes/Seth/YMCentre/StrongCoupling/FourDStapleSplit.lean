import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.FourDStapleCollapse

/-!
# The Wilson action as a function of one link, staple by staple

PORT: rebuilt here. Seth Wilson's `wilsonAction_updateLink_split` belongs to his
`YMCentre/StrongCoupling/FourDStapleCollapse.lean`, which is not on disk; the statement is read off its use
in his `NextPhysical.lean`, and the proof is from the tree's `fourD_link_boltzmann_collapse`.

`R35.Next.physical_weight` uses it to write the Wilson weight of one link as a six-staple tilt.
-/

set_option autoImplicit false

namespace YMCentre.StrongCoupling

open StatementsV3

theorem wilsonAction_updateLink_split {L : ℕ} [NeZero L] (hL : 2 ≤ L) (β : ℝ)
    (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (g : SUN 2) :
    wilsonAction 2 L β (updateLink U x ρ g) = linkRestAction L β U x ρ + 6 * β -
      (β / 2) * ∑ j : Fin 6, (Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ) *
        (staple U x ρ j : Matrix (Fin 2) (Fin 2) ℂ))).re := by
  obtain ⟨r, W, _, _, hs, ha, _⟩ := fourD_link_boltzmann_collapse hL β U x ρ
  have ht : (∑ j : Fin 6, (Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (staple U x ρ j : Matrix (Fin 2) (Fin 2) ℂ))).re) =
      r * (Matrix.trace ((g * W : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re :=
    sum_re_trace_mul_eq Finset.univ (staple U x ρ) r W hs g
  rw [ha g, ht]
  ring

end YMCentre.StrongCoupling
