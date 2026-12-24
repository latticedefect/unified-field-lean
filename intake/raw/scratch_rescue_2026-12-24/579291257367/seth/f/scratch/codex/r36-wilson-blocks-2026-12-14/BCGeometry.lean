import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block
variable {n h : ℕ}

/-- Time layers by link base point. The equation is periodic. -/
def Hits (h : ℕ) (i : Fin n) (t : ZMod (n * h)) : Prop :=
  ∃ j : ℕ, j < 2 * h - 1 ∧ ((i.val * h + j : ℕ) : ZMod (n * h)) = t

theorem cover (hn : 8 ≤ n) (hh : 2 ≤ h) (t : ZMod (n * h)) :
    ∃ i : Fin n, Hits h i t := by
  have hp : 0 < h := by omega
  let _ : NeZero (n * h) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hp)⟩
  have hi : t.val / h < n := (Nat.div_lt_iff_lt_mul hp).mpr (ZMod.val_lt t)
  have hj := Nat.mod_lt t.val hp
  refine ⟨⟨t.val / h, hi⟩, t.val % h, by omega, ?_⟩
  change ((t.val / h * h + t.val % h : ℕ) : ZMod (n * h)) = t
  rw [Nat.mul_comm (t.val / h), Nat.div_add_mod, ZMod.natCast_zmod_val]

private theorem lift_hit (hn : 8 ≤ n) (hh : 2 ≤ h) {i : Fin n}
    {r : ℕ} (hr : r < n * h) (hit : Hits h i (r : ZMod (n * h))) :
    (i.val * h ≤ r ∧ r < i.val * h + 2 * h - 1) ∨
    (i.val * h ≤ n * h + r ∧ n * h + r < i.val * h + 2 * h - 1) := by
  let _ : NeZero (n * h) := ⟨by omega⟩
  obtain ⟨j, hj, he⟩ := hit
  have hm := congrArg (fun z : ZMod (n * h) => z.val) he
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hm
  have hi := Nat.mul_le_mul_right h (Nat.le_of_lt i.isLt)
  have hb := Nat.mul_le_mul_right h hn
  rcases lt_or_ge (i.val * h + j) (n * h) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hm
    left
    omega
  · have hlt : i.val * h + j - n * h < n * h := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at hm
    right
    omega

theorem hits_zero (hn : 8 ≤ n) (hh : 2 ≤ h) {i : Fin n}
    (hit : Hits h i 0) : i.val = 0 ∨ i.val = n - 1 := by
  have hb := Nat.mul_le_mul_right h hn
  rcases lift_hit hn hh (i := i) (r := 0) (by omega) (by simpa using hit) with hw | hw
  · left
    by_contra he
    have := Nat.mul_le_mul_right h (show 1 ≤ i.val by omega)
    omega
  · right
    by_contra he
    have hi := i.isLt
    have hb' := Nat.mul_le_mul_right h (show i.val + 2 ≤ n by omega)
    rw [Nat.add_mul] at hb'
    omega

theorem hits_four (hn : 8 ≤ n) (hh : 2 ≤ h) {i : Fin n}
    (hit : Hits h i ((4 * h : ℕ) : ZMod (n * h))) :
    i.val = 4 ∨ i.val = 3 := by
  have hb := Nat.mul_le_mul_right h hn
  rcases lift_hit hn hh (r := 4 * h) (by omega) hit with hw | hw
  · have lo : 3 ≤ i.val := by
      by_contra he
      have := Nat.mul_le_mul_right h (show i.val ≤ 2 by omega)
      omega
    have hi : i.val ≤ 4 := by
      by_contra he
      have := Nat.mul_le_mul_right h (show 5 ≤ i.val by omega)
      omega
    omega
  · have := Nat.mul_le_mul_right h (Nat.le_of_lt i.isLt)
    omega

theorem no_both (hn : 8 ≤ n) (hh : 2 ≤ h) {i : Fin n}
    (hz : Hits h i 0) (hf : Hits h i ((4 * h : ℕ) : ZMod (n * h))) : False := by
  have h₁ := hits_zero hn hh hz
  have h₂ := hits_four hn hh hf
  omega

def active (hn : 8 ≤ n) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}

theorem active_le (hn : 8 ≤ n) : (active hn).card ≤ 4 := by
  unfold active
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.add_le_add_right
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.add_le_add_right
  apply le_trans (Finset.card_insert_le _ _)
  simp

theorem outside (hn : 8 ≤ n) (hh : 2 ≤ h) {i : Fin n} (hi : i ∉ active hn) :
    ¬ Hits h i 0 ∧ ¬ Hits h i ((4 * h : ℕ) : ZMod (n * h)) := by
  simp only [active, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
  exact ⟨fun e => by have := hits_zero hn hh e; omega, fun e => by have := hits_four hn hh e; omega⟩

end R35.Block
