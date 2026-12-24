import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCCycle

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block

open Classical in
private theorem charged_sum {n : ℕ} (b p q : Fin n → Fin n → ℝ)
    (hpay : ∀ i, ∑ j, p i j ≤ ∑ j, if Apart i j then b i j else 0)
    (hpair : ∀ i j, 2 * q i j + 2 * (if Apart i j then b i j else 0) ≤
      2 * b i j + p i j + p j i) :
    (∑ i, ∑ j, q i j) ≤ ∑ i, ∑ j, b i j := by
  have hs : (∑ i, ∑ j, (2 * q i j + 2 * (if Apart i j then b i j else 0))) ≤
      ∑ i, ∑ j, (2 * b i j + p i j + p j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hb : (∑ i, ∑ j, p i j) ≤ ∑ i, ∑ j, if Apart i j then b i j else 0 :=
    Finset.sum_le_sum fun i _ => hpay i
  have hswap : (∑ i, ∑ j, p j i) = ∑ i, ∑ j, p i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [hswap] at hs
  linarith only [hs, hb]

open Classical in
theorem charged_cycle {n : ℕ} (hn : 8 ≤ n) (e : Fin n → ℝ) (b p : Fin n → Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (he : ∀ i, 0 ≤ e i) (hd : ∀ i, b i i = e i)
    (hf : ∀ i j, Apart i j → 0 ≤ b i j) (hp : ∀ i j, 0 ≤ p i j)
    (hz : ∀ i j, (i = j ∨ Apart i j) → p i j = 0)
    (hpay : ∀ i, ∑ j, p i j ≤ ∑ j, if Apart i j then b i j else 0)
    (hx : ∀ i j, i ≠ j → ¬ Apart i j → -c * (e i + e j) ≤ 2 * b i j + p i j + p j i) :
    (1 - 2 * c) * (∑ i, e i) ≤ ∑ i, ∑ j, b i j := by
  let q (i j : Fin n) := if Apart i j then min 0 (b i j) else b i j + (p i j + p j i) / 2
  have hfar (i j : Fin n) (ha : Apart i j) : q i j = 0 := by
    simp only [q, if_pos ha, min_eq_left (hf i j ha)]
  refine (cycle_lower hn e q hc he ?_ (fun i j ha => (hfar i j ha).ge) ?_).trans
    (charged_sum b p q hpay ?_)
  · intro i
    have ha : ¬ Apart i i := by unfold Apart; omega
    simp [q, ha, hz i i (Or.inl rfl), hd]
  · intro i j hij ha
    simp only [q, if_neg ha]
    linarith only [hx i j hij ha]
  · intro i j
    by_cases ha : Apart i j
    · rw [hfar i j ha, if_pos ha]
      linarith only [hp i j, hp j i]
    · simp only [q, if_neg ha]
      exact le_of_eq (by ring)

end R35.Block
