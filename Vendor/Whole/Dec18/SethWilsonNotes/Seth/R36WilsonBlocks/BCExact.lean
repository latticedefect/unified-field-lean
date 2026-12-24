import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCContract

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open R35.Spokes
namespace R35.Block

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "K" => (exterior (n := n) (h := h) d β)
open Classical in
/-- Exact ordered-pair expansion, retaining every square and every signed
    correction, including both orientations of the periodic seam. -/
theorem signed_decomposition (hn : 8 ≤ n) (hh : 2 ≤ h) (x : Space (n*h)) :
    let D := lossMap K
    ‖generator K x‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        if i = j then ‖D i x‖ ^ 2
        else ‖D i (D j x)‖ ^ 2 +
          if Apart i j then 0
          else ⟪x - D j x, D i (D j x) - D j (D i (D j x))⟫ := by
  dsimp only
  rw [square]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · rw [if_pos he, he, real_inner_self_eq_norm_sq]
  rw [if_neg he]
  by_cases ha : Apart i j
  · rw [if_pos ha, add_zero, separated_square d β hn hh ha x]
  rw [if_neg ha]
  exact pair_residual K i j x

end R35.Block
