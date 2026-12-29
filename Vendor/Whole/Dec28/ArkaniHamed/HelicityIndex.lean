import Vendor.Whole.Dec28.ArkaniHamed.ArkaniHamedJoin
import Vendor.Whole.Dec28.ArkaniHamed.FlipCount

/-!
# The `k` of the amplituhedron is the Morse index of a chain of lenses

Tom, 2026-12-28: "Prove the projection", "Prove in Lean that our amplituhedron's points have exactly k flips; no new papers".

`ArkaniHamedJoin.helicity_is_index` counts the sign flips of plane vectors as the negative squares of a chain of lenses, and `FlipCount.flips_two` proves that a point `Y = C · Z` of the
tree's `amplituhedron k 2 Z` has exactly `k` flips. Here they are joined through the projection of `FlipCount.plane_bracket`.

* `planeData Y Z j`: the `j`-th external vector projected through `Y`, in the basis of the images of the first two; `brk_planeData`: its brackets are `⟨Y i j⟩`.
* **`amplituhedron_index`**: off the walls `⟨Y i i+1⟩ = 0` and where no `⟨Y 0 j⟩` is zero, the chain of `n − 2` lenses of the projected data has exactly `k` negative squares.

**Triviality check.** `k` enters only through the size of `C`: neither the lenses nor the plane vectors carry it. For `n = k + 2 = K + 2` the index is the largest a chain of `K` lenses can have.

**Not here.** The converse; the points on the walls; `m = 4`, where `FlipCount.flips_four` has the count and there is no chain of lenses.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ArkaniHamedJoin

open Matrix RH.PositiveGeometry RH.LensSturm RH.LensLaps YangMills.InertiaFlow

variable {k : ℕ}

/-- The external vectors projected through `Y` to the plane, in the basis of the images of the first two. -/
def planeData {n : ℕ} (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (Z : Matrix (Fin n) (Fin (k + 2)) ℝ) (j : ℕ) : ℝ × ℝ :=
  plane Y (rowN Z 0) (rowN Z 1) (rowN Z j)

/-- The brackets of the projected vectors are the brackets through `Y`. -/
theorem brk_planeData {n : ℕ} {Y : Matrix (Fin k) (Fin (k + 2)) ℝ} {Z : Matrix (Fin n) (Fin (k + 2)) ℝ}
    (h : bracketTwo Y (rowN Z 0) (rowN Z 1) ≠ 0) (i j : ℕ) : brk (planeData Y Z i) (planeData Y Z j) = bracketTwo Y (rowN Z i) (rowN Z j) :=
  plane_bracket Y h _ _

/-- **The projected data of a point of the amplituhedron have exactly `k` sign flips.** -/
theorem flips_planeData {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z) {C : Matrix (Fin k) (Fin (K + 2)) ℝ} (hC : TNN C)
    (hr : FullRank C) (hnz : ∀ j ≤ K, bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 1)) ≠ 0) : flips (planeData (C * Z) Z) K = k := by
  have h01 := hnz 0 (Nat.zero_le K)
  have h0 : rowN Z 0 = Z 0 := rowN_val Z 0 rfl
  have hf : nflips (fun j => bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 1))) K = k := by
    rw [h0] at hnz ⊢
    exact flips_two hk hZ hC hr hnz
  refine Eq.trans ?_ hf
  unfold flips nflips
  rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range
    (fun i => if bracketTwo (C * Z) (rowN Z 0) (rowN Z (i + 1)) * bracketTwo (C * Z) (rowN Z 0) (rowN Z (i + 1 + 1)) < 0 then 1 else 0) K]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [brk_planeData h01, brk_planeData h01]

/-- **The `k` of the amplituhedron is a Morse index.** At a point `Y = C · Z` of the tree's `amplituhedron k 2 Z`, off the walls `⟨Y i i+1⟩ = 0` and where no `⟨Y 0 j⟩` is zero, the chain of
`n − 2` lenses of the data projected through `Y` has exactly `k` negative squares. -/
theorem amplituhedron_index {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z) {C : Matrix (Fin k) (Fin (K + 2)) ℝ} (hC : TNN C)
    (hr : FullRank C) (hwall : ∀ j ≤ K, bracketTwo (C * Z) (rowN Z j) (rowN Z (j + 1)) ≠ 0)
    (hnz : ∀ j ≤ K, bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 1)) ≠ 0) :
    HasNeg (chainOp (lens (nrm (planeData (C * Z) Z))) K) k ∧ ¬ HasNeg (chainOp (lens (nrm (planeData (C * Z) Z))) K) (k + 1) := by
  have h01 := hnz 0 (Nat.zero_le K)
  have h := helicity_is_index (planeData (C * Z) Z) K (fun j hj => ?_) (fun j h1 h2 => ?_)
  · rwa [flips_planeData hk hZ hC hr hnz] at h
  · rw [brk_planeData h01]
    refine lt_of_le_of_ne ?_ (Ne.symm (hwall j hj))
    rw [rowN_val Z ⟨j, by omega⟩ rfl, rowN_val Z ⟨j + 1, by omega⟩ rfl]
    exact bracket_two_nonneg hC hZ rfl
  · rw [brk_planeData h01]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    exact hnz i (by omega)

/-- **Every point of the set**: `L` in `amplituhedron k 2 Z` is spanned by the rows of a `Y` for which the same holds. -/
theorem mem_amplituhedron_index {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z) {L : Submodule ℝ (Fin (k + 2) → ℝ)}
    (hL : L ∈ amplituhedron k 2 Z) : ∃ Y : Matrix (Fin k) (Fin (k + 2)) ℝ, L = Submodule.span ℝ (Set.range fun i => Y i) ∧
      ((∀ j ≤ K, bracketTwo Y (rowN Z j) (rowN Z (j + 1)) ≠ 0) → (∀ j ≤ K, bracketTwo Y (rowN Z 0) (rowN Z (j + 1)) ≠ 0) →
        HasNeg (chainOp (lens (nrm (planeData Y Z))) K) k ∧ ¬ HasNeg (chainOp (lens (nrm (planeData Y Z))) K) (k + 1)) := by
  obtain ⟨C, hC, hr, rfl⟩ := hL
  exact ⟨C * Z, rfl, amplituhedron_index hk hZ hC hr⟩

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.flips_planeData
#print axioms RH.ArkaniHamedJoin.amplituhedron_index
#print axioms RH.ArkaniHamedJoin.mem_amplituhedron_index
