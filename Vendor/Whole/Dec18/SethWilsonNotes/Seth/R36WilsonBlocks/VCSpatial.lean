import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCBands

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

def spatialRow {L : ℕ} [NeZero L] (t : ZMod L) : Finset (Link L) :=
  Finset.univ.filter fun e => e.1 0 = t ∧ e.2 ≠ 0

/-- With both layers inside the block, a gauge change at the upper
endpoints removes every temporal link from the row at once. -/
theorem one_row {n h : ℕ} [NeZero (n*h)] (hh : 2 ≤ h) (j : Fin n)
    (S : Finset (Link (n*h))) (hb : mask (h:=h) 0 j ⊆ S)
    (t : ZMod (n*h)) (ht : Hits h j t) (hu : Hits h j (t+1))
    (F : C(LatticeConfig 2 (n*h),ℝ))
    (hf : Supports (Sᶜ ∪ (Finset.univ.filter fun e : Link (n*h) => e.1 0 = t)) F)
    (hq : Quiet (mask (h:=h) 0 j) F) : Supports (Sᶜ ∪ spatialRow t) F := by
  intro X Y hXY
  have hL : 2 ≤ n*h := by
    have hn : 1 ≤ n := by have := j.isLt; omega
    have hm := Nat.mul_le_mul_right h hn
    rw [one_mul] at hm
    exact hh.trans hm
  have hne : t ≠ t + 1 := by
    intro he
    have h1 : (1 : ZMod (n*h)) = 0 := add_left_cancel (he.symm.trans (add_zero t).symm)
    have := ZMod.one_eq_zero_iff.mp h1
    omega
  let g : LatticeSite (n*h) → SUN 2 := fun z =>
    if z 0 = t + 1 then (Y (z - Pi.single 0 1) 0)⁻¹ * X (z - Pi.single 0 1) 0 else 1
  have hg : FixOff (mask (h:=h) 0 j) g := by
    rintro U ⟨p,b⟩ hk
    have hn : ¬ Hits h j (p 0) := fun h' =>
      Finset.mem_compl.mp hk ((mem_mask 0 j (p,b)).mpr h')
    have hp : g p = 1 := if_neg (fun he : p 0 = t + 1 => hn (he.symm ▸ hu))
    have he : g (latticeShift p b) = 1 := by
      apply if_neg
      intro hs
      apply hn
      by_cases hd : (0:Fin 4) = b
      · subst b
        simp only [latticeShift, Pi.add_apply, Pi.single_eq_same] at hs
        rw [add_right_cancel hs]
        exact ht
      · simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hd, add_zero] at hs
        rw [hs]
        exact hu
    simp [gaugeTransform, hp, he]
  rw [← hq g hg X]
  apply hf
  rintro ⟨p,b⟩ hk
  rcases Finset.mem_union.mp hk with ho | hr
  · exact (hg X (p,b) (Finset.mem_compl.mpr fun h' => Finset.mem_compl.mp ho (hb h'))).trans
      (hXY (p,b) (Finset.mem_union.mpr (Or.inl ho)))
  have hp : p 0 = t := (Finset.mem_filter.mp hr).2
  have hp' : g p = 1 := if_neg (fun he : p 0 = t + 1 => hne (hp.symm.trans he))
  change g p * X p b * (g (latticeShift p b))⁻¹ = Y p b
  rw [hp', one_mul]
  by_cases hd : (0:Fin 4) = b
  · subst b
    have hs : latticeShift p 0 0 = t + 1 := by
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_same, hp]
    have he : g (latticeShift p 0) = (Y p 0)⁻¹ * X p 0 := by
      rw [show g (latticeShift p 0) = _ from if_pos hs]
      simp only [latticeShift, add_sub_cancel_right]
    rw [he, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · have he : g (latticeShift p b) = 1 := by
      apply if_neg
      simpa only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hd, add_zero, hp] using hne
    rw [he, inv_one, mul_one]
    exact hXY (p,b) (Finset.mem_union.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, Ne.symm hd⟩)))

end R35.Twist
