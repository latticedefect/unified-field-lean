import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTInverse
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTWeight

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {n : ℕ} (K : Fin n → Submodule ℝ E)

private theorem select_pair (x f : E) (w : Fin n → ℝ) (a : ℝ)
    (hf : ∀ i, w i = a ∨ f ∈ K i) :
    ⟪f, ∑ i, w i • (lossMap K i x)⟫ = a * ⟪f, generator K x⟫ := by
  simp only [generator, sum_apply, inner_sum, Finset.mul_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hf i with hi | hi
  · rw [hi]
  · have hz : ⟪f, lossMap K i x⟫ = 0 :=
      (K i)ᗮ.starProjection_apply_mem x f hi
    simp [hz]

/-- Weighted comparison for a possibly large source and target.
No count of the blocks meeting either observable appears in the conclusion. -/
theorem weighted_comparison {t : ℝ} (ht : 0 < t) (hn : 8 ≤ n)
    (hs : SignedBound K (1 - 2*stepC (t^2)))
    (hf : ∀ x i j, Apart i j → 0 ≤ ⟪lossMap K i x, lossMap K j x⟫)
    (hx : ∀ x i j, i ≠ j → ¬ Apart i j →
      -stepC (t^2) * ‖lossMap K i x‖ * ‖lossMap K j x‖ ≤
        ⟪lossMap K i x, lossMap K j x⟫)
    (s m : ℕ) (f g : E) (hk : f ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (ha : ∀ i, depth s m i = 0 ∨ f ∈ K i)
    (hb : ∀ i, depth s m i = m ∨ g ∈ K i) :
    (1+t)^m * |⟪f,g⟫| ≤ Real.sqrt 2 * ‖f‖ * ‖g‖ := by
  have hρ : 0 < 1 - 2 * stepC (t^2) := by
    linarith only [stepC_lt (pow_pos ht 2)]
  obtain ⟨x, he⟩ := gen_preimage K hρ hs f hk
  let w := tilt t s m (n := n)
  let z := ∑ i, w i • lossMap K i x
  have hs₁ : ⟪f, ∑ i, (w i)^2 • lossMap K i x⟫ = 1 * ⟪f, generator K x⟫ := by
    apply select_pair
    intro i
    exact (ha i).imp_left fun e => by simp only [w, tilt, e, pow_zero, one_pow]
  have hs₂ : ⟪g, z⟫ = (1+t)^m * ⟪g, generator K x⟫ := by
    apply select_pair
    intro i
    exact (hb i).imp_left fun e => by simp only [w, tilt, e]
  have hu : ∑ i, lossMap K i x = f := by simpa only [generator, sum_apply] using he
  have hsq := weighted_cycle hn (fun i => lossMap K i x) w (stepC_nonneg (sq_nonneg t))
    (fun i => (tilt_pos ht.le s m i).le) (fun i j _ h => tilt_budget ht.le s m i j h)
    (hf x) (hx x)
  rw [hu, hs₁, he, one_mul, real_inner_self_eq_norm_sq] at hsq
  have hz : ‖z‖ ≤ Real.sqrt 2 * ‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact hsq
  rw [he, real_inner_comm f g] at hs₂
  calc
    _ = |⟪g,z⟫| := by rw [hs₂, abs_mul, abs_of_pos (by positivity : 0 < (1+t)^m)]
    _ ≤ ‖g‖ * ‖z‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by rw [mul_comm ‖g‖]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg g)

end R35.Block
