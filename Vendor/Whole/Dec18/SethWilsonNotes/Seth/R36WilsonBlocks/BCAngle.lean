import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scaled inner product estimate also applies when either vector vanishes. -/
private theorem scaled_pairing (a : ℝ) (y z : E) :
    2 * a * ⟪y, z⟫ ≤ a ^ 2 * ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  have hs := sq_nonneg ‖a • y - z‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left] at hs
  linarith only [hs]

variable [CompleteSpace E] {ι : Type*}

/-- An angle bound after removing the common exterior controls the signed
cross term of the two losses, including the endpoint c = 1. -/
theorem angle_loss (K : ι → Submodule ℝ E) (i j : ι)
    [(K i).HasOrthogonalProjection] [(K j).HasOrthogonalProjection]
    [(K i ⊓ K j).HasOrthogonalProjection]
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h : ∀ p ∈ K i, p ∈ (K i ⊓ K j)ᗮ →
      ∀ q ∈ K j, ⟪p, q⟫ ≤ c * ‖p‖ * ‖q‖) (x : E) :
    -c * (‖lossMap K i x‖ ^ 2 + ‖lossMap K j x‖ ^ 2) ≤
      2 * ⟪lossMap K i x, lossMap K j x⟫ := by
  let y := x - (K i ⊓ K j).starProjection x
  have hy : y ∈ (K i ⊓ K j)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hm := (K i ⊓ K j).starProjection_apply_mem x
  have hi : lossMap K i y = lossMap K i x := by
    unfold y
    rw [map_sub, loss_zero K i hm.1, sub_zero]
  have hj : lossMap K j y = lossMap K j x := by
    unfold y
    rw [map_sub, loss_zero K j hm.2, sub_zero]
  rw [← hi, ← hj]
  let p := (K i).starProjection y
  let q := (K j).starProjection y
  have hp : p ∈ (K i ⊓ K j)ᗮ := by
    intro w hw
    have hw' : (K i).starProjection w = w :=
      Submodule.starProjection_eq_self_iff.mpr hw.1
    unfold p
    rw [← (K i).inner_starProjection_left_eq_right, hw']
    exact hy w hw
  have hpq := h p ((K i).starProjection_apply_mem y) hp q ((K j).starProjection_apply_mem y)
  have hsum : ‖p + q‖ ^ 2 ≤ (1 + c) * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
    rw [norm_add_sq_real]
    linarith only [hpq, mul_nonneg hc (sq_nonneg (‖p‖ - ‖q‖))]
  have hproj (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
      ⟪y, U.starProjection y⟫ = ‖U.starProjection y‖ ^ 2 := by
    rw [real_inner_comm]
    exact U.re_inner_starProjection_eq_normSq y
  have he : ⟪y, p + q⟫ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [inner_add_right]
    exact congrArg₂ (· + ·) (hproj (K i)) (hproj (K j))
  have hupper : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ (1 + c) * ‖y‖ ^ 2 := by
    have hs := scaled_pairing (1 + c) y (p + q)
    rw [he] at hs
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 + c by linarith only [hc])
    linarith only [hs, hsum]
  have hpi : ‖y‖ ^ 2 = ‖p‖ ^ 2 + ‖lossMap K i y‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection y (K i)
  have hpj : ‖y‖ ^ 2 = ‖q‖ ^ 2 + ‖lossMap K j y‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection y (K j)
  have hlower : (1 - c) * ‖y‖ ^ 2 ≤ ‖lossMap K i y‖ ^ 2 + ‖lossMap K j y‖ ^ 2 := by
    linarith only [hpi, hpj, hupper]
  have hd : ⟪y, lossMap K i y + lossMap K j y⟫ =
      ‖lossMap K i y‖ ^ 2 + ‖lossMap K j y‖ ^ 2 := by
    rw [inner_add_right]
    exact congrArg₂ (· + ·) (hproj ((K i)ᗮ)) (hproj ((K j)ᗮ))
  have hs := scaled_pairing (1 - c) y (lossMap K i y + lossMap K j y)
  rw [hd, norm_add_sq_real] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hc1)]

end R35.Block
