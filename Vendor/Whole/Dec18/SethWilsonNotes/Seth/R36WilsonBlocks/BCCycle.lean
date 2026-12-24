import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCFar

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block

variable {n : ℕ}

private noncomputable def neighbors (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => i ≠ j ∧ ¬ Apart i j)

private theorem mem_neighbors {i j : Fin n} :
    j ∈ neighbors i ↔ i ≠ j ∧ ¬ Apart i j := by
  classical
  simp [neighbors]

private theorem neighbors_card (hn : 8 ≤ n) (i : Fin n) : (neighbors i).card ≤ 2 := by
  let prev : Fin n := ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
  let nextIdx : Fin n := ⟨if i.val + 1 = n then 0 else i.val + 1, by split <;> omega⟩
  have hs : neighbors i ⊆ {prev, nextIdx} := by
    intro j hj
    obtain ⟨hne, ha⟩ := mem_neighbors.mp hj
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    unfold Apart at ha
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, prev, nextIdx]
    split_ifs <;> omega
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_insert_le _ _).trans
  simp

/-- Every ordered neighbor pair is charged at both endpoints. Summing
the two charges in opposite orders uses only the degree bound. -/
theorem cycle_lower {n : ℕ} (hn : 8 ≤ n) (e : Fin n → ℝ) (b : Fin n → Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (he : ∀ i, 0 ≤ e i) (hd : ∀ i, b i i = e i)
    (hf : ∀ i j, Apart i j → 0 ≤ b i j)
    (hx : ∀ i j, i ≠ j → ¬ Apart i j → -c * (e i + e j) ≤ 2 * b i j) :
    (1 - 2 * c) * (∑ i, e i) ≤ ∑ i, ∑ j, b i j := by
  let diag := fun i j : Fin n => if j = i then e i else 0
  let charge := fun i j : Fin n => if j ∈ neighbors i then c * e i else 0
  have hdiag : (∑ i, ∑ j, diag i j) = ∑ i, e i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold diag
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact if_pos rfl
    · intro j _ hj
      exact if_neg hj
  have hcost : (∑ i, ∑ j, charge i j) ≤ 2 * c * (∑ i, e i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs : (Finset.univ.filter (fun j => j ∈ neighbors i)) = neighbors i := by
      ext j
      simp
    have hcard : ((neighbors i).card : ℝ) ≤ 2 := by exact_mod_cast neighbors_card hn i
    unfold charge
    rw [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul, mul_assoc (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hc (he i))
  have hpair (i j : Fin n) :
      2 * diag i j ≤ 2 * b i j + charge i j + charge j i := by
    by_cases h : i = j
    · subst j
      have hz : i ∉ neighbors i := fun hm => (mem_neighbors.mp hm).1 rfl
      simp [diag, charge, hz, hd]
    by_cases ha : Apart i j
    · have hi : j ∉ neighbors i := fun hm => (mem_neighbors.mp hm).2 ha
      have hj : i ∉ neighbors j := fun hm => (mem_neighbors.mp hm).2 ha.symm
      simp only [diag, charge, if_neg (Ne.symm h), if_neg hi, if_neg hj, add_zero, mul_zero]
      exact mul_nonneg (by norm_num) (hf i j ha)
    · have hi : j ∈ neighbors i := mem_neighbors.mpr ⟨h, ha⟩
      have hj : i ∈ neighbors j := mem_neighbors.mpr ⟨Ne.symm h, fun h' => ha h'.symm⟩
      simp only [diag, charge, if_neg (Ne.symm h), if_pos hi, if_pos hj]
      linarith only [hx i j h ha]
  have hsum : (∑ i, ∑ j, 2 * diag i j) ≤
      ∑ i, ∑ j, (2 * b i j + charge i j + charge j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hswap : (∑ i, ∑ j, charge j i) = ∑ i, ∑ j, charge i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hdiag, hswap] at hsum
  linarith only [hsum, hcost]

end R35.Block
