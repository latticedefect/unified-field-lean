import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCMask
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBoundary

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink

namespace R35.Block

variable {n h : ℕ}

/-- Both arcs between the block starts contain at least two strides. -/
def Apart {n : ℕ} (i j : Fin n) : Prop :=
  (i.val + 2 ≤ j.val ∧ j.val + 2 ≤ n + i.val) ∨
  (j.val + 2 ≤ i.val ∧ i.val + 2 ≤ n + j.val)

theorem Apart.symm {i j : Fin n} (ha : Apart i j) : Apart j i := by
  unfold Apart at *
  exact Or.elim ha Or.inr Or.inl

/-- If either layer of a face meets a block, the upper layer lies in the
block extended by one layer. The extended interval has length exactly 2h. -/
private theorem lift_touch (hn : 8 ≤ n) (hh : 2 ≤ h) {i : Fin n}
    {t : ZMod (n * h)} (ht : Hits h i t ∨ Hits h i (t + 1)) :
    (i.val * h ≤ (t + 1).val ∧ (t + 1).val < i.val * h + 2 * h) ∨
    (i.val * h ≤ n * h + (t + 1).val ∧ n * h + (t + 1).val < i.val * h + 2 * h) := by
  have he : ∃ r : ℕ, r < 2 * h ∧ ((i.val * h + r : ℕ) : ZMod (n * h)) = t + 1 := by
    rcases ht with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
    · refine ⟨r + 1, by omega, ?_⟩
      rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one, he]
    · exact ⟨r, by omega, he⟩
  obtain ⟨r, hr, he⟩ := he
  have hm := congrArg (fun z : ZMod (n * h) => z.val) he
  simp only [ZMod.val_natCast] at hm
  have hi := Nat.mul_le_mul_right h (Nat.le_of_lt i.isLt)
  have hb := Nat.mul_le_mul_right h hn
  rcases lt_or_ge (i.val * h + r) (n * h) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hm
    left
    omega
  · have hlt : i.val * h + r - n * h < n * h := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at hm
    right
    omega

private theorem apart_time (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (ha : Apart i j) {t : ZMod (n * h)} (hi : Hits h i t ∨ Hits h i (t + 1))
    (hj : Hits h j t ∨ Hits h j (t + 1)) : False := by
  have hi' := lift_touch hn hh hi
  have hj' := lift_touch hn hh hj
  rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  all_goals
    have h₃ := Nat.mul_le_mul_right h h₁
    have h₄ := Nat.mul_le_mul_right h h₂
    simp only [Nat.add_mul] at h₃ h₄
    omega

variable [NeZero (n * h)]

theorem mask_disjoint (d : Fin 4) (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (ha : Apart i j) : Disjoint (mask (h := h) d i) (mask (h := h) d j) := by
  apply Finset.disjoint_left.mpr
  intro k hi hj
  exact apart_time hn hh ha (t := k.1 d) (Or.inl ((mem_mask d i k).mp hi))
    (Or.inl ((mem_mask d j k).mp hj))

private theorem plaq_avoids (d : Fin 4) (x : LatticeSite (n * h)) (a b : Fin 4)
    {i : Fin n} (hs : ¬ (Hits h i (x d) ∨ Hits h i (x d + 1))) :
    plaqLinks x a b ⊆ (mask (h := h) d i)ᶜ := by
  have shifted (c : Fin 4) (ht : Hits h i (latticeShift x c d)) :
      Hits h i (x d) ∨ Hits h i (x d + 1) := by
    by_cases hdc : d = c
    · subst c
      right
      simpa only [latticeShift, Pi.add_apply, Pi.single_eq_same] using ht
    · left
      simpa only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hdc, add_zero] using ht
  intro k hk
  rw [Finset.mem_compl, mem_mask]
  intro hit
  apply hs
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact Or.inl hit
  · exact shifted a hit
  · exact shifted b hit
  · exact Or.inl hit

/-- No Wilson plaquette contains a link from each of two separated blocks. -/
theorem plaq_apart (d : Fin 4) (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (ha : Apart i j) (q : FaceId (n * h)) :
    plaqLinks q.1 q.2.1 q.2.2 ⊆ (mask (h := h) d i)ᶜ ∨
    plaqLinks q.1 q.2.1 q.2.2 ⊆ (mask (h := h) d j)ᶜ := by
  rcases q with ⟨x, a, b⟩
  by_cases hi : Hits h i (x d) ∨ Hits h i (x d + 1)
  · exact Or.inr (plaq_avoids d x a b (apart_time hn hh ha hi))
  · exact Or.inl (plaq_avoids d x a b hi)

end R35.Block
