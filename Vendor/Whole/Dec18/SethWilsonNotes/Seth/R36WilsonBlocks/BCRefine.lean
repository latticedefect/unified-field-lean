import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter R35.Spokes
open scoped Topology
namespace R35.Block

/-- Concrete cutoffs with fixed physical separation τ. The coupling trajectory
is arbitrary. Only the implication from the uniform block test is asserted. -/
theorem refining_stride (b : ℕ → ℝ) {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hr : ρ ≤ 2)
    (hb : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop, BlockTest (v+8) (k+2) (b k) ρ) :
    let a := fun k : ℕ => τ / ((4 * (k+2) : ℕ) : ℝ)
    (∀ k, 0 < a k ∧ a k * ((4 * (k+2) : ℕ) : ℝ) = τ) ∧ Tendsto a atTop (𝓝 0) ∧
    volumeFirst (fun k v => (v+8)*(k+2)) b (fun k => 4*(k+2)) ≤ 1 - ρ / 2 ∧
    1 - ρ / 2 < 1 := by
  let a := fun k : ℕ => τ / ((4 * (k+2) : ℕ) : ℝ)
  have ha (k : ℕ) : a k * ((4 * (k+2) : ℕ) : ℝ) = τ := div_mul_cancel₀ τ (by positivity)
  have ht : Tendsto (fun k => a k * ((4 * (k+2) : ℕ) : ℝ)) atTop (𝓝 τ) := by
    simp only [ha]
    exact tendsto_const_nhds
  have hv : Tendsto (fun v : ℕ => v + 8) atTop atTop :=
    tendsto_atTop_mono (fun v => Nat.le_add_right v 8) tendsto_id
  have hl := block_stride b (fun _ v => v+8) (fun k => k+2) hτ ht (fun _ => hv)
    (Eventually.of_forall fun k => by omega) hρ hr hb
  refine ⟨fun k => ⟨div_pos hτ (by positivity), ha k⟩, ?_, hl.1, hl.2.1⟩
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun k : ℕ => show k ≤ 4 * (k+2) by omega) tendsto_id))

end R35.Block
