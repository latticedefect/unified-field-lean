import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWDeficit

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

theorem free_time {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (v : LatticeSite (n*h)) (d : Fin 4) :
    (v,d) ∈ (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) ↔
      0 < (v 0 + 1).val ∧ (v 0 + 1).val < 3*h := by
  have hsize := Nat.mul_le_mul_right h hn
  have hit (k : Fin n) (hk : k.val*h ≤ h) :
      Hits h k (v 0) ↔ k.val*h < (v 0 + 1).val ∧ (v 0 + 1).val < k.val*h + 2*h := by
    constructor
    · rintro ⟨s, hs, he⟩
      have hm : ((k.val*h+s+1 : ℕ) : ZMod (n*h)).val = (v 0 + 1).val := by
        rw [Nat.cast_add, Nat.cast_one, he]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k.val*h+s+1 < n*h)] at hm
      omega
    · rintro ⟨ha,hb⟩
      refine ⟨(v 0 + 1).val - k.val*h - 1, by omega, ?_⟩
      apply add_right_cancel (b := (1 : ZMod (n*h)))
      rw [← Nat.cast_succ, show (k.val*h + ((v 0 + 1).val - k.val*h - 1)).succ =
        (v 0 + 1).val by omega, ZMod.natCast_zmod_val]
  rw [Finset.mem_union, mem_mask, mem_mask]
  change Hits h i (v 0) ∨ Hits h j (v 0) ↔ _
  rw [hit i (by simp [hi]), hit j (by simp [hj]), hi, hj, zero_mul, one_mul]
  omega

theorem covered {L N : ℕ} [NeZero L] (z v : LatticeSite L) (hz : z 0 = -1)
    (hx : z 1 = 0) (ht : (v 0 + 1).val < N) :
    (v, (0:Fin 4), (1:Fin 4)) ∈ tiled z N := by
  let w := v - Pi.single (1 : Fin 4) (v 1) - Pi.single (0 : Fin 4) (v 0 + 1)
  have hw : w ∈ bundle z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [w, Pi.sub_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
        Pi.single_eq_same, sub_zero, sub_add_eq_sub_sub, sub_self, zero_sub, hz]
    · simp only [w, Pi.sub_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Pi.single_eq_same, sub_self, hx]
  refine Finset.mem_image.mpr ⟨(w, (v 0 + 1).val, (v 1).val),
    Finset.mem_product.mpr ⟨hw, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ht, Finset.mem_range.mpr (ZMod.val_lt _)⟩⟩, ?_⟩
  simp only [tile, pt, w, ZMod.natCast_zmod_val, sub_add_cancel]

end R35.Twist
