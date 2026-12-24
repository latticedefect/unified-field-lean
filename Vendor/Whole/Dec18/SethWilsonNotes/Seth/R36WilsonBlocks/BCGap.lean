import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace R35.Block

/-- The estimate extends from the range to its closure. No compactness,
finite dimension, closed range, or spectral decomposition is required. -/
theorem curvature_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hs : A.toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪x, A x⟫) {ρ : ℝ} (hρ : 0 < ρ)
    (hcurv : ∀ x, ρ * ⟪x, A x⟫ ≤ ‖A x‖ ^ 2)
    (f : E) (hf : f ∈ (LinearMap.ker A.toLinearMap)ᗮ) :
    ρ * ‖f‖ ^ 2 ≤ ⟪f, A f⟫ := by
  have hCS (u v : E) : ⟪u, A v⟫ ^ 2 ≤ ⟪u, A u⟫ * ⟪v, A v⟫ := by
    have hcross : ⟪v, A u⟫ = ⟪u, A v⟫ :=
      (real_inner_comm (A u) v).trans (hs u v)
    have hd : discrim ⟪u, A u⟫ (2 * ⟪u, A v⟫) ⟪v, A v⟫ ≤ 0 := by
      apply discrim_le_zero
      intro t
      have ht := hp (t • u + v)
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hcross] at ht
      nlinarith only [ht]
    unfold discrim at hd
    nlinarith only [hd]
  have hr : (LinearMap.range A.toLinearMap : Set E) ⊆
      {z : E | ρ * ‖z‖ ^ 2 ≤ ⟪z, A z⟫} := by
    rintro _ ⟨x, rfl⟩
    change ρ * ‖A x‖ ^ 2 ≤ ⟪A x, A (A x)⟫
    by_cases hz : A x = 0
    · simp [hz]
    have ht := hCS (A x) x
    rw [real_inner_self_eq_norm_sq] at ht
    refine le_of_mul_le_mul_right ?_ (pow_pos (norm_pos_iff.mpr hz) 2)
    calc
      ρ * ‖A x‖ ^ 2 * ‖A x‖ ^ 2 = ρ * (‖A x‖ ^ 2) ^ 2 := by ring
      _ ≤ ρ * (⟪A x, A (A x)⟫ * ⟪x, A x⟫) :=
        mul_le_mul_of_nonneg_left ht hρ.le
      _ = ⟪A x, A (A x)⟫ * (ρ * ⟪x, A x⟫) := by ring
      _ ≤ ⟪A x, A (A x)⟫ * ‖A x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hcurv x) (hp (A x))
  have hc : IsClosed {z : E | ρ * ‖z‖ ^ 2 ≤ ⟪z, A z⟫} :=
    isClosed_le (continuous_const.mul (continuous_id.norm.pow 2))
      (continuous_id.inner A.continuous)
  rw [← hs.orthogonal_range, Submodule.orthogonal_orthogonal_eq_closure] at hf
  exact closure_minimal hr hc hf

end R35.Block
