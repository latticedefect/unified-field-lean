import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCFar

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block

variable {n h : ℕ}

/-- Distance on the block cycle from the two blocks at the origin,
truncated at the desired exponent. -/
def ramp (m : ℕ) (i : Fin n) : ℕ := min m (min i.val (n - 1 - i.val))

theorem ramp_adj (m : ℕ) (i j : Fin n) (h : ¬ Apart i j) :
    ramp m i ≤ ramp m j + 1 := by
  unfold Apart at h
  unfold ramp
  omega

private theorem ramp_lift_hit (hn : 8 ≤ n) (hh : 2 ≤ h) {i : Fin n}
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

/-- Every layer of the first stride has exponent zero on each block that hits it. -/
theorem ramp_first (hn : 8 ≤ n) (hh : 2 ≤ h) (m p : ℕ) (hp : p < h)
    (i : Fin n) (hi : Hits h i (p : ZMod (n*h))) : ramp m i = 0 := by
  have hb := Nat.mul_le_mul_right h hn
  rcases ramp_lift_hit hn hh (r := p) (by omega) hi with hw | hw
  · have he : i.val = 0 := by
      by_contra he
      have := Nat.mul_le_mul_right h (show 1 ≤ i.val by omega)
      omega
    simp [ramp, he]
  · have he : i.val = n - 1 := by
      by_contra he
      have hu := Nat.mul_le_mul_right h (show i.val + 2 ≤ n by omega)
      rw [Nat.add_mul] at hu
      omega
    simp [ramp, he]

theorem ramp_zero (hn : 8 ≤ n) (hh : 2 ≤ h) (m : ℕ) (i : Fin n)
    (hi : Hits h i 0) : ramp m i = 0 := by
  apply ramp_first hn hh m 0 (by omega) i
  simpa using hi

/-- Both periodic arcs leave enough room for the exponent to reach its cutoff. -/
theorem ramp_target (hn : 8 ≤ n) (hh : 2 ≤ h) (m p : ℕ)
    (hp : (m+1)*h ≤ p) (hq : p < (n-m)*h) (i : Fin n)
    (hi : Hits h i (p : ZMod (n*h))) : ramp m i = m := by
  have hr : p < n*h := hq.trans_le (Nat.mul_le_mul_right h (Nat.sub_le n m))
  rcases ramp_lift_hit hn hh hr hi with hw | hw
  · have hlo : m ≤ i.val := by
      by_contra he
      have hu := Nat.mul_le_mul_right h (show i.val + 2 ≤ m + 1 by omega)
      rw [Nat.add_mul] at hu
      omega
    have hhi : i.val < n - m := by
      by_contra! he
      exact (not_lt_of_ge (Nat.mul_le_mul_right h he)) (hw.1.trans_lt hq)
    unfold ramp
    exact min_eq_left (le_min hlo (by omega))
  · have hlo : h ≤ p := (Nat.le_mul_of_pos_left h (Nat.succ_pos m)).trans hp
    have hu := Nat.mul_le_mul_right h (show i.val + 1 ≤ n from i.isLt)
    rw [Nat.add_mul, one_mul] at hu
    omega


/-- A block meeting any of the first s + 1 strides has exponent at most s. -/
theorem ramp_source {n h : ℕ} (hn : 8 ≤ n) (hh : 2 ≤ h) (s m p : ℕ)
    (hp : p < (s+1)*h) (i : Fin n) (hi : Hits h i (p : ZMod (n*h))) :
    ramp (s+m) i ≤ s := by
  unfold ramp
  by_contra! ht
  have hlo : s + 1 ≤ i.val := by omega
  have hr : p < n*h := hp.trans_le (Nat.mul_le_mul_right h (show s + 1 ≤ n by omega))
  rcases ramp_lift_hit hn hh hr hi with hw | hw
  · exact (not_lt_of_ge (Nat.mul_le_mul_right h hlo)) (hw.1.trans_lt hp)
  · have hu := Nat.mul_le_mul_right h (show i.val + 2 ≤ n by omega)
    rw [Nat.add_mul] at hu
    omega


end R35.Block
