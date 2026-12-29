import Vendor.Whole.Dec29.ThroatNodes.AllRankMoments
import Vendor.Whole.Dec29.AmplituhedronCodes.FlipTiling

/-!
# ThroatCodes: the throat's point of the amplituhedron reads the Hamming and Golay coset leaders

Tom 2026-12-29: "Throat reads the codes. Prove the throat point at 9 and 25 nodes reads a Hamming and a Golay coset leader".

Two lines of the same day meet here. `ThroatNodes.lean` makes the throat a point of the `m = 2` amplituhedron: the cut tower's Gauss nodes `x` (strictly
increasing) and weights `w` (positive) give `C = momentRows x w k` and `Z = nodeCurve x (k + 2)`, and `Y = C · Z` is the Hankel matrix of the throat's
moments, which by `allrank_moments` are the moments of `|Γ(n/4 + it/2)|²` (`throat_point`, `throat_flips`). `AmplituhedronCodes/FlipTiling.lean` reads a
point's flip word over `F₂` and proves that for 9 particles and `k ≤ 1` the only Hamming word within one flip of it is `0`, and for 25 particles and
`k ≤ 3` the only Golay word within three flips is `0` (`amplituhedron_leader_nine`, `amplituhedron_leader_twentyfive`), the tilings of `F₂⁷` and `F₂²³`
by the perfect codes (`ham7_perfect`, `golay23_perfect`).

* **`throat_leader_nine`**: at every rank `n ≥ 1` and `k ≤ 1`, with the 9 Gauss nodes of the tower cut at level 8, the throat's point reads a Hamming
  coset leader: its flip word is the coset leader, and the nearest Hamming codeword is `0`.
* **`throat_leader_twentyfive`**: with 25 Gauss nodes (cut at level 24) and `k ≤ 3`, the same for the Golay code.

The hypotheses of the coset-leader theorems are supplied by the Gauss rule itself: positive data from the strictly increasing nodes
(`posData_nodeCurve`), a totally nonnegative `C` from the positive weights (`tnn_momentRows`), full rank from any `k` of the nodes (`fullRank_of_seen`).
As in `throat_flips`, the brackets are assumed nonzero.

**What it does not say.** The node counts 9 and 25 are where the codes tile; they are not the ranks. That the ranks 8 and 24 (`E₈`, Leech) are also the
lengths of the extended Hamming and Golay codes is not used and not joined here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Matrix RH.PositiveGeometry RH.SyntheticRR.BlockAmplituhedron RH.ArkaniHamedJoin

/-- **The throat reads the Hamming coset leaders**: at every rank, with the 9 Gauss nodes of the throat tower and `k ≤ 1`, the throat's point `Y`
(the Hankel matrix of the moments) has a flip word whose only Hamming codeword within one flip is `0`. -/
theorem throat_leader_nine {n : ℕ} (hn : 0 < n) {k : ℕ} (hk1 : k ≤ 1) :
    ∃ x w : Fin (7 + 2) → ℝ, StrictMono x ∧ (∀ i, 0 < w i) ∧
      point x w k 2 = (Matrix.of fun (a : Fin k) (I : Fin (k + 2)) => moment n ((a : ℕ) + (I : ℕ))) ∧
      ((∀ j ≤ 7, bracketTwo (point x w k 2) (nodeCurve x (k + 2) 0) (rowN (nodeCurve x (k + 2)) (j + 1)) ≠ 0) →
        ∀ c ∈ RH.OpenAIERH.Tensor.rowCode RH.AmplituhedronCodes.ham7Gen,
          RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (RH.AmplituhedronCodes.sgnW
            (fun j => bracketTwo (point x w k 2) (nodeCurve x (k + 2) 0) (rowN (nodeCurve x (k + 2)) (j + 1))) 7) + c) ≤ 1 → c = 0) := by
  obtain ⟨x, w, hx, hw, hpt, -⟩ := throat_flips hn (k := k) (K := 7) (by omega)
  refine ⟨x, w, hx, hw, hpt, fun hnz c hc hwt => ?_⟩
  exact RH.AmplituhedronCodes.amplituhedron_leader_nine hk1 (posData_nodeCurve hx _) (tnn_momentRows hx (fun j => (hw j).le) k)
    (fullRank_of_seen hx ⟨fun i => ⟨i, by omega⟩, fun a b hab => hab, fun i => hw _⟩) hnz hc hwt

/-- **The throat reads the Golay coset leaders**: with the 25 Gauss nodes of the throat tower and `k ≤ 3`, the only Golay codeword within three flips of
the throat point's flip word is `0`. -/
theorem throat_leader_twentyfive {n : ℕ} (hn : 0 < n) {k : ℕ} (hk3 : k ≤ 3) :
    ∃ x w : Fin (23 + 2) → ℝ, StrictMono x ∧ (∀ i, 0 < w i) ∧
      point x w k 2 = (Matrix.of fun (a : Fin k) (I : Fin (k + 2)) => moment n ((a : ℕ) + (I : ℕ))) ∧
      ((∀ j ≤ 23, bracketTwo (point x w k 2) (nodeCurve x (k + 2) 0) (rowN (nodeCurve x (k + 2)) (j + 1)) ≠ 0) →
        ∀ c ∈ RH.OpenAIERH.Tensor.rowCode RH.AmplituhedronCodes.golay23Gen,
          RH.CodeLadder.wt (RH.AmplituhedronCodes.flip (RH.AmplituhedronCodes.sgnW
            (fun j => bracketTwo (point x w k 2) (nodeCurve x (k + 2) 0) (rowN (nodeCurve x (k + 2)) (j + 1))) 23) + c) ≤ 3 → c = 0) := by
  obtain ⟨x, w, hx, hw, hpt, -⟩ := throat_flips hn (k := k) (K := 23) (by omega)
  refine ⟨x, w, hx, hw, hpt, fun hnz c hc hwt => ?_⟩
  exact RH.AmplituhedronCodes.amplituhedron_leader_twentyfive hk3 (posData_nodeCurve hx _) (tnn_momentRows hx (fun j => (hw j).le) k)
    (fullRank_of_seen hx ⟨fun i => ⟨i, by omega⟩, fun a b hab => hab, fun i => hw _⟩) hnz hc hwt

end RH.ThroatNodes
