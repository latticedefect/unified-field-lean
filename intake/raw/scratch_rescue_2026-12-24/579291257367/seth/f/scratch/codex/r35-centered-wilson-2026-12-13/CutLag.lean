import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace R35.Cut

/-- Length of the shorter of the two arcs on the time circle. -/
def lag {L : ℕ} [NeZero L] (s t : ZMod L) : ℕ := min (t-s).val (L-(t-s).val)

def circleCrossing : Prop := ∀ {L : ℕ} [NeZero L] (s t : ZMod L) (i : ℕ)
    (_hi : 2*i+1 < L),
    (¬ (lag s t ≤ i ↔ lag s (t+1) ≤ i)) ↔
      ((t-s).val = i ∨ (t-s).val = L-(i+1))

/-- A periodic radius cut crosses the forward bond in each arc. -/
theorem crossing_arcs : circleCrossing := by
  intro L _ s t i hi
  have hv := ZMod.val_lt (t-s)
  have he : (t+1-s).val = ((t-s).val+1) % L := by
    rw [show t+1-s = t-s+1 by abel]
    conv_lhs => rw [← ZMod.natCast_zmod_val (t-s), ← Nat.cast_succ]
    exact ZMod.val_natCast _ _
  unfold lag
  rw [he]
  by_cases ha : (t-s).val + 1 = L
  · rw [ha, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

end R35.Cut
