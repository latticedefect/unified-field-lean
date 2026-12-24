import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLayer

set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 R35.Spokes

namespace R35.Cut

variable {L : ℕ} [NeZero L] (s t : ZMod L) (i : Fin (lag s t))

private abbrev Chart (n : ℕ) := Bool × (Fin 3 → ZMod n) × Fin 3

private def arc (b : Bool) : ℕ := if b then i.val else L-(i.val+1)

private theorem time_val (b : Bool) :
    (s + (arc s t i b : ZMod L) - s).val = arc s t i b := by
  have hi := radius_lt s t i
  rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt]
  unfold arc
  split <;> omega

private theorem arc_inj : Function.Injective (arc s t i) := by
  have hi := radius_lt s t i
  intro b c h
  cases b <;> cases c <;> simp only [arc, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> omega

private def wall (k : Chart L) : FaceId L :=
  (Fin.cons (s + (arc s t i k.1 : ZMod L)) k.2.1, 0, k.2.2.succ)

private theorem wall_inj : Function.Injective (wall s t i) := by
  rintro ⟨a,y,b⟩ ⟨c,z,d⟩ h
  have hm := congrArg (fun p : FaceId L => (p.1 0-s).val) h
  have hn := congrArg (fun p : FaceId L => p.2.2) h
  simp only [wall, Fin.cons_zero, time_val] at hm
  simp only [wall, Fin.succ_inj] at hn
  have ht : y = z := by
    funext j
    simpa only [wall, Fin.cons_succ] using congrArg (fun p : FaceId L => p.1 j.succ) h
  exact Prod.ext (arc_inj s t i hm) (Prod.ext ht hn)

private theorem wall_image :
    boundary (slab s t i) = Finset.univ.image (wall s t i) := by
  ext p
  rcases p with ⟨x,a,b⟩
  rw [slab_boundary]
  constructor
  · rintro ⟨rfl,hb,ht⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hb.ne'
    obtain ⟨c,hc⟩ : ∃ c, (x 0-s).val = arc s t i c := by
      rcases ht with h | h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    have hx : s + (arc s t i c : ZMod L) = x 0 := by
      rw [← hc, ZMod.natCast_zmod_val, add_sub_cancel]
    refine Finset.mem_image.mpr ⟨(c,Fin.tail x,j), Finset.mem_univ _, ?_⟩
    simp only [wall, hx, Fin.cons_self_tail]
  · intro hp
    obtain ⟨⟨c,y,j⟩,_,he⟩ := Finset.mem_image.mp hp
    have hm := congrArg (fun p : FaceId L => (p.1 0-s).val) he
    have ha := congrArg (fun p : FaceId L => p.2.1) he
    have hb := congrArg (fun p : FaceId L => p.2.2) he
    simp only [wall, Fin.cons_zero, time_val] at hm
    refine ⟨ha.symm, ?_, ?_⟩
    · change j.succ = b at hb
      exact hb ▸ Fin.succ_pos j
    · rw [← hm]
      cases c <;> simp [arc]

/-- One face for each choice of an arc, three spatial coordinates and
one of the three spatial directions, including the L=2 winding case. -/
theorem slab_card_eq : (boundary (slab s t i)).card = 6 * L ^ 3 := by
  rw [wall_image, Finset.card_image_of_injective _ (wall_inj s t i), Finset.card_univ]
  simp only [Chart, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_bool]
  ring

theorem slab_card : (boundary (slab s t i)).card ≤ 6 * L ^ 3 :=
  (slab_card_eq s t i).le

end R35.Cut
