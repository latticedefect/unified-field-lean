import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCAngle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCTest
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCVacuum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCRefine

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Filter R35.Spokes
namespace R35.Block

private theorem angle_closed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (K : ι → Submodule ℝ E) (i j : ι)
    (hK : ∀ k, IsClosed (K k : Set E)) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ht : ∀ p ∈ K i, p ∈ (K i ⊓ K j)ᗮ → ∀ q ∈ K j, ⟪p,q⟫ ≤ c * ‖p‖ * ‖q‖)
    (x : E) :
    -c * (‖lossMap K i x‖ ^ 2 + ‖lossMap K j x‖ ^ 2) ≤
      2 * ⟪lossMap K i x, lossMap K j x⟫ := by
  let : CompleteSpace (K i) := IsClosed.completeSpace_coe (hs := hK i)
  let : CompleteSpace (K j) := IsClosed.completeSpace_coe (hs := hK j)
  let : CompleteSpace ↥(K i ⊓ K j) := IsClosed.completeSpace_coe (hs := (hK i).inter (hK j))
  exact angle_loss K i j hc hc1 ht x

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "K" => (exterior (n := n) (h := h) d β)

/-- The only signed pairs left to estimate are adjacent, including the seam. -/
def NeighborTest (n h : ℕ) [NeZero (n*h)] (c : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j → MeanTest d β h i j c

theorem neighbor_signed (hn : 8 ≤ n) (hh : 2 ≤ h) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ht : NeighborTest d β n h c) : SignedBound K (1-2*c) := by
  intro x
  refine cycle_lower hn (fun i => ‖lossMap K i x‖ ^ 2)
    (fun i j => ⟪lossMap K i x,lossMap K j x⟫) hc (fun _ => sq_nonneg _)
      (fun _ => real_inner_self_eq_norm_sq _) ?_ ?_
  · intro i j ha
    rw [separated_square d β hn hh ha x]
    exact sq_nonneg _
  · intro i j hne ha
    exact angle_closed K i j (fun _ => Submodule.isClosed_topologicalClosure _) hc hc1
      (mean_angle d β i j hc (ht i j hne ha)) x

/-- The full Wilson block test now requires just the signed estimate. -/
theorem block_of_signed (hn : 8 ≤ n) (hh : 2 ≤ h) {ρ : ℝ}
    (hb : SignedBound (exterior (n := n) (h := h) 0 β) ρ) : BlockTest n h β ρ :=
  ⟨hb, wilson_vacuum 0 β hn hh _, wilson_vacuum 0 β hn hh _⟩

theorem neighbor_norm (hn : 8 ≤ n) (hh : 2 ≤ h) {c : ℝ} (hc : 0 ≤ c) (hs : c < 1/2)
    (ht : NeighborTest d β n h c) :
    ‖rowTransfer d β (0 : ZMod (n*h)) ((4*h : ℕ) : ZMod (n*h))‖ ≤ 1/2 + c := by
  rw [show 1/2 + c = 1 - (1-2*c)/2 by ring]
  exact wilson_norm d β hn hh (by linarith) (by linarith)
    (neighbor_signed d β hn hh hc (by linarith) ht)
    (wilson_vacuum d β hn hh _) (wilson_vacuum d β hn hh _)

/-- One fixed gain at physical stride τ, with no vacuum or separated-pair
premise. The adjacent two-block estimate remains an explicit hypothesis. -/
theorem neighbor_stride (b : ℕ → ℝ) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c) (hs : c < 1/2)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop, NeighborTest 0 (b k) (v+8) (k+2) c) :
    let a := fun k : ℕ => τ / ((4 * (k+2) : ℕ) : ℝ)
    (∀ k, 0 < a k ∧ a k * ((4 * (k+2) : ℕ) : ℝ) = τ) ∧ Tendsto a atTop (𝓝 0) ∧
    volumeFirst (fun k v => (v+8)*(k+2)) b (fun k => 4*(k+2)) ≤ 1/2+c ∧
    1/2+c < 1 := by
  rw [show 1/2+c = 1 - (1-2*c)/2 by ring]
  apply refining_stride b hτ (by linarith) (by linarith)
  filter_upwards [ht] with k hk
  filter_upwards [hk] with v hv
  exact block_of_signed _ (by omega) (by omega)
    (neighbor_signed 0 (b k) (by omega) (by omega) hc (by linarith) hv)

end R35.Block
