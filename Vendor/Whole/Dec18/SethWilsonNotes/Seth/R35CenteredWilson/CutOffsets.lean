import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLag

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace R35.Cut

def cyclicOffsets : Prop := ∀ {L : ℕ} [NeZero L] (s t : ZMod L),
    lag s (t+1) ≤ lag s t + 1 ∧ lag s t ≤ lag s (t+1) + 1 ∧
      ∀ r : ℕ, lag s t ≤ r → ∃ k : Fin (2*r+1), t = s + k.val - r

/-- A unit move changes periodic distance by at most one. All sites in
a radius-r interval are covered by 2r+1 offsets, even with wraparound. -/
theorem cyclic_offsets : cyclicOffsets := by
  intro L _ s t
  have hv := ZMod.val_lt (t-s)
  have he : (t+1-s).val = ((t-s).val+1) % L := by
    rw [show t+1-s = t-s+1 by abel]
    conv_lhs => rw [← ZMod.natCast_zmod_val (t-s), ← Nat.cast_succ]
    exact ZMod.val_natCast _ _
  unfold lag
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · by_cases ha : (t-s).val + 1 = L
    · rw [ha, Nat.mod_self]
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases ha : (t-s).val + 1 = L
    · rw [ha, Nat.mod_self]
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  intro r hr
  by_cases ha : (t-s).val ≤ r
  · refine ⟨⟨r+(t-s).val,by omega⟩, ?_⟩
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]
    abel
  have hb : L-(t-s).val ≤ r := by omega
  refine ⟨⟨r-(L-(t-s).val), by omega⟩, ?_⟩
  simp only [Nat.cast_sub hb, Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
  abel

end R35.Cut
