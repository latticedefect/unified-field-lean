import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCTwo
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXMask

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open StatementsV3 R35.Block R35.Cut
noncomputable section
namespace R35.Twist

def mid {n : ℕ} (h : ℕ) (i : Fin n) : ZMod (n*h) :=
  ((i.val*h+(h-1) : ℕ) : ZMod (n*h))

theorem mid_hit {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n) :
    Hits h i (mid h j) ↔ i = j := by
  constructor
  · rintro ⟨s, hs, he⟩
    have bound (k : Fin n) : k.val*h + h ≤ n*h := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right h (show k.val.succ ≤ n from k.isLt)
    have hi := bound i
    have hj := bound j
    have hb := Nat.mul_le_mul_right h hn
    have hm := congrArg ZMod.val he
    unfold mid at hm
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : j.val*h+(h-1) < n*h)] at hm
    rcases lt_or_ge (i.val*h+s) (n*h) with hl | hg
    · rw [Nat.mod_eq_of_lt hl] at hm
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hx := Nat.mul_le_mul_right h (show i.val.succ ≤ j.val from hlt)
        rw [Nat.succ_mul] at hx
        omega
      · exact heq
      · have hx := Nat.mul_le_mul_right h (show j.val.succ ≤ i.val from hgt)
        rw [Nat.succ_mul] at hx
        omega
    · rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt (by omega : i.val*h+s-n*h < n*h)] at hm
      omega
  · rintro rfl
    exact ⟨h-1, by omega, rfl⟩

theorem rescue_ne {n : ℕ} (hn : 8 ≤ n) {i j : Fin n} (hne : i ≠ j) (ha : ¬ Apart i j) :
    rescue i j ≠ i ∧ rescue i j ≠ j := by
  have hp := rescue_apart hn hne ha
  constructor
  · intro he
    rw [he] at hp
    unfold Apart at hp
    omega
  · intro he
    exact ha (he ▸ hp)

theorem mid_pair {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1) :
    mid h (rescue i j) = -1 + ((3*h:ℕ) : ZMod (n*h)) ∧ mid h (rescue j i) = -1 := by
  have hr : (rescue i j).val = 2 := by
    simp only [rescue]
    split_ifs <;> omega
  have hl : (rescue j i).val = n-1 := by
    simp only [rescue]
    split_ifs <;> omega
  have he : (n-1)*h + h = n*h := by
    rw [← Nat.succ_mul, show (n-1).succ = n by omega]
  unfold mid
  rw [hr, hl]
  constructor
  · apply add_right_cancel (b := (1 : ZMod (n*h)))
    rw [← Nat.cast_succ, show (2*h+(h-1)).succ = 3*h by omega,
      add_right_comm, neg_add_cancel, zero_add]
  · apply add_right_cancel (b := (1 : ZMod (n*h)))
    rw [← Nat.cast_succ, show ((n-1)*h+(h-1)).succ = n*h by omega,
      ZMod.natCast_self, neg_add_cancel]

end R35.Twist
