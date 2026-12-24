import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace R35.Spokes

def densePairingBound : Prop := ∀ {E F I J : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) (u : I → E) (v : J → F) (_hu : DenseRange u) (_hv : DenseRange v)
    (c : ℝ) (_hc : 0 ≤ c)
    (_h : ∀ i j, |inner ℝ (v j) (T (u i))| ≤ c * ‖v j‖ * ‖u i‖),
    ‖T‖ ≤ c

/-- A bound on pairings of two dense families controls the whole operator. -/
theorem norm_on_dense : densePairingBound := by
  intro E F I J _ _ _ _ T u v hu hv c hc h
  have hx (x : E) (j : J) : |inner ℝ (v j) (T x)| ≤ c * ‖v j‖ * ‖x‖ := by
    apply hu.induction_on (p := fun y => |inner ℝ (v j) (T y)| ≤ c * ‖v j‖ * ‖y‖) x
    · exact isClosed_le (continuous_const.inner T.continuous).abs
        (continuous_const.mul continuous_norm)
    · exact fun i => h i j
  apply T.opNorm_le_bound hc
  intro x
  have hxx : |inner ℝ (T x) (T x)| ≤ c * ‖T x‖ * ‖x‖ := by
    apply hv.induction_on (p := fun y => |inner ℝ y (T x)| ≤ c * ‖y‖ * ‖x‖) (T x)
    · exact isClosed_le (continuous_id.inner continuous_const).abs
        ((continuous_const.mul continuous_norm).mul continuous_const)
    · exact hx x
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq, mul_comm c,
    mul_assoc] at hxx
  rcases (norm_nonneg (T x)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hc (norm_nonneg x)
  · exact le_of_mul_le_mul_left hxx hp

end R35.Spokes
