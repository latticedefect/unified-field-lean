module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M12741.lean`, readable `P/ResidueGeometry/AdaptedBases/FgSpanSingletonIsCompl.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M59303  -- PORT: their `P.M59303`
public import AlpogeP05.P.M30217  -- PORT: their `P.M30217`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F} {A A' N N' : w943200 p m}

namespace w199202
variable (h : w199202 m κ ζ)
include h

theorem w224517 (hA : w480725 A) (hA' : w480725 A') (c : IsCompl A A') : w560912.w880964 (ζ A) (ζ A') := by
  rw [w560912.w880964, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, w360789]

theorem w990904 (hA : A.FG) (hA' : w415338 A') (c : IsCompl A A') (hN : w480725 N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    w560912.w746031 (ζ A) (ζ A') (ζ N) := by
  refine ((h.w224517 (.inl hA) (.inr hA') c).w584887 _).2 ?_
  obtain ⟨e₁, e₂⟩ := w679818 c e
  rcases hN with hN | hN
  · rw [h.w361286 N A hN hA, h.w107468 N A' hN hA', e₁, add_neg_cancel]
  · rw [w044525, h.w107468 A N hA hN, h.w871252 N A' hN hA', e₂, neg_add_cancel]

theorem w943628 (hA : A.FG) (hA' : w415338 A') (c : IsCompl A A') (hN : w480725 N) (e : N ≤ A ∨ N ≤ A') :
    w560912.w746031 (ζ A) (ζ A') (ζ N) := by
  refine h.w990904 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem w071880 (hA : A.FG) (hA' : w415338 A') (c : IsCompl A A') (hN : w480725 N) (e : A ≤ N ∨ A' ≤ N) :
    w560912.w746031 (ζ A) (ζ A') (ζ N) := by
  refine h.w990904 hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem w161072 (hN : w480725 N) (hN' : w480725 N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, w360789]

theorem w480590 (hN : w480725 N) (hN' : w480725 N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, w661912, w360789]

theorem w802354 (hN : N.FG) : w225675 (ζ N) ^ 2 = κ * w339841 N ⊥ := by
  rw [← w206583, h.w361286 N N hN hN, inf_idem]

theorem w143768 (g : w234091 p m) : w560912.w469112 (fun l => ζ (.span _ {w080701.v099498 g l})) fun l => ζ (hyp g l) where
  w224517 l := h.w224517 (.inl (Submodule.fg_span_singleton _)) (.inr (w995239 g l)) (w546812 g l)
  w990904 l l' := by
    have k := fun {N} => h.w943628 (N := N) (Submodule.fg_span_singleton _) (w995239 g l) (w546812 g l)
    have k' := fun {N} => h.w071880 (N := N) (Submodule.fg_span_singleton _) (w995239 g l) (w546812 g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (w995239 g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (w995239 g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end w199202

namespace w760996
variable (h : w760996 m κ ζ)
include h

theorem w640404 (hN : w480725 N) : v645707 (ζ N) :=
  let ⟨g, hg⟩ := hN.w528022
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem v570375 (hN : w480725 N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).v008408 {a} = 0 := (h.w640404 hN).v570375 h0 a
end w760996

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
