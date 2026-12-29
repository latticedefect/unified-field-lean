import Vendor.Whole.Dec28.ArkaniHamed.HelicityIndex
import Vendor.Whole.Dec28.ArkaniHamed.BlockFlips

/-!
# The `k` of a block of zeros is a Morse index

Tom, 2026-12-28: "Wire it". `HelicityIndex.amplituhedron_index` at the point of `BlockFlips`.

* **`block_index`**: the chain of lenses of a piece of zeros of L-functions, seen from the window's moment point `Y`, has exactly `k` negative squares, when none of the zeros after the first is a root of
  `x ↦ ⟨Y Z_0 Z(x)⟩`. The walls need no hypothesis: `bracket_two_pos`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ArkaniHamedJoin

open Matrix RH.PositiveGeometry RH.GrassmannJoin RH.SyntheticRR RH.SyntheticRR.BlockAmplituhedron RH.LensSturm RH.LensLaps YangMills.InertiaFlow
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open RH.FieldWeilLevels.ExplicitFormulaWindows
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

attribute [-instance] Classical.decEq Classical.propDecidable

variable {k K : ℕ} {t w : Fin (K + 2) → ℝ}

/-- The chain of lenses of the nodes seen from `Y` has exactly `k` negative squares. -/
theorem nodes_index (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) (hnz : ∀ j, j ≠ 0 → t j ∉ radau t w k) :
    HasNeg (chainOp (lens (nrm (planeData (point t w k 2) (nodeCurve t (k + 2))))) K) k ∧
      ¬ HasNeg (chainOp (lens (nrm (planeData (point t w k 2) (nodeCurve t (k + 2))))) K) (k + 1) := by
  refine amplituhedron_index hk (posData_nodeCurve ht _) (tnn_momentRows ht (fun j => (hw j).le) k) (fullRank_momentRows ht hw (by omega)) (fun j hj => ?_) fun j hj h => ?_
  · rw [rowN_val _ ⟨j, by omega⟩ rfl, rowN_val _ ⟨j + 1, by omega⟩ rfl]
    exact (bracket_two_pos (posMinors_momentRows ht hw) (posData_nodeCurve ht (k + 2)) (by omega) rfl).ne'
  · refine hnz ⟨j + 1, by omega⟩ (fun h => by simp [Fin.ext_iff] at h) ((mem_radau hk ht hw).2 ?_)
    rw [rowN_val (j := 0) _ 0 (by simp), rowN_val _ ⟨j + 1, by omega⟩ rfl] at h
    exact h

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (M : ∀ ψ : Spectral.Character F, Spectral.Model ψ) {g : ℝ → ℝ}

/-- **The `k` of a block is a Morse index**: the chain of lenses of its zeros seen from `Y` has exactly `k` negative squares. -/
theorem block_index (hk : k ≤ K) (y : Fin (K + 2) → artinIdx M) (hy : StrictMono (ords M y)) (hw : ∀ j, 0 < wts M g y j)
    (hnz : ∀ j, j ≠ 0 → artinOrd M (y j) ∉ radau (ords M y) (wts M g y) k) :
    HasNeg (chainOp (lens (nrm (planeData (point (ords M y) (wts M g y) k 2) (nodeCurve (ords M y) (k + 2))))) K) k ∧
      ¬ HasNeg (chainOp (lens (nrm (planeData (point (ords M y) (wts M g y) k 2) (nodeCurve (ords M y) (k + 2))))) K) (k + 1) :=
  nodes_index hk hy hw hnz

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.nodes_index
#print axioms RH.ArkaniHamedJoin.block_index
