import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCCycle

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block

/-- For a neighbor j of i, continue one step past j in the same direction. -/
def rescue {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨if i.val + 1 = j.val ∨ i.val + 1 = j.val + n then
      if j.val + 1 = n then 0 else j.val + 1
    else if j.val = 0 then n - 1 else j.val - 1, by split_ifs <;> omega⟩

private theorem rescue_side {n : ℕ} (hn : 8 ≤ n) {i j : Fin n}
    (hne : i ≠ j) (ha : ¬ Apart i j) :
    ((i.val + 1 = j.val ∨ i.val + 1 = j.val + n) ∧
      (i.val + 2 = (rescue i j).val ∨ i.val + 2 = (rescue i j).val + n)) ∨
    ((j.val + 1 = i.val ∨ j.val + 1 = i.val + n) ∧
      ((rescue i j).val + 2 = i.val ∨ (rescue i j).val + 2 = i.val + n)) := by
  have hv : i.val ≠ j.val := fun e => hne (Fin.ext e)
  unfold Apart at ha
  simp only [rescue]
  split_ifs <;> omega

theorem rescue_apart {n : ℕ} (hn : 8 ≤ n) {i j : Fin n}
    (hne : i ≠ j) (ha : ¬ Apart i j) : Apart i (rescue i j) := by
  unfold Apart
  rcases rescue_side hn hne ha with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem rescue_inj {n : ℕ} (hn : 8 ≤ n) {i j k : Fin n}
    (hj : i ≠ j) (ha : ¬ Apart i j) (hk : i ≠ k) (hb : ¬ Apart i k)
    (he : rescue i j = rescue i k) : j = k := by
  have h₁ := rescue_side hn hj ha
  have h₂ := rescue_side hn hk hb
  rw [he] at h₁
  apply Fin.ext
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

open Classical in
theorem rescue_sum {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (p b : Fin n → ℝ)
    (hb : ∀ j, Apart i j → 0 ≤ b j)
    (hp : ∀ j, i ≠ j → ¬ Apart i j → p j ≤ b (rescue i j)) :
    (∑ j, if i ≠ j ∧ ¬ Apart i j then p j else 0) ≤
      ∑ j, if Apart i j then b j else 0 := by
  let S := Finset.univ.filter (fun j => i ≠ j ∧ ¬ Apart i j)
  let T := Finset.univ.filter (fun j => Apart i j)
  have hs {j : Fin n} (hj : j ∈ S) := (Finset.mem_filter.mp hj).2
  have hinj : Set.InjOn (rescue i) (S : Set (Fin n)) := by
    intro j hj k hk he
    exact rescue_inj hn (hs hj).1 (hs hj).2 (hs hk).1 (hs hk).2 he
  have hsub : S.image (rescue i) ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rescue_apart hn (hs hj).1 (hs hj).2⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  calc
    ∑ j ∈ S, p j ≤ ∑ j ∈ S, b (rescue i j) :=
      Finset.sum_le_sum fun j hj => hp j (hs hj).1 (hs hj).2
    _ = ∑ k ∈ S.image (rescue i), b k := by rw [Finset.sum_image hinj]
    _ ≤ ∑ k ∈ T, b k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hb k (Finset.mem_filter.mp hk).2

end R35.Block
