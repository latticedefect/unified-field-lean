import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCProduct
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCGram

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace R35.Block
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bound on one component of T controls vectors that pair with T
through just that component. The range need not be closed. -/
private theorem component_floor (T D : E →L[ℝ] E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ x : E, ρ * ‖D x‖ ^ 2 ≤ ‖T x‖ ^ 2)
    (u : E) (hu : u ∈ (LinearMap.range T.toLinearMap).topologicalClosure)
    (hp : ∀ x : E, ⟪u,T x⟫ = ⟪D u,D x⟫) :
    ρ * ‖u‖ ^ 2 ≤ ‖D u‖ ^ 2 := by
  let S := {y : E | 2 * ρ * ⟪u,y⟫ ≤ ‖D u‖ ^ 2 + ρ * ‖y‖ ^ 2}
  have hs : IsClosed S :=
    isClosed_le (continuous_const.mul (continuous_const.inner continuous_id))
      (continuous_const.add (continuous_const.mul (continuous_id.norm.pow 2)))
  have hr : (LinearMap.range T.toLinearMap : Set E) ⊆ S := by
    rintro _ ⟨x,rfl⟩
    change 2 * ρ * ⟪u,T x⟫ ≤ ‖D u‖ ^ 2 + ρ * ‖T x‖ ^ 2
    rw [hp]
    have he := sq_nonneg ‖D u - ρ • D x‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at he
    linarith only [he, mul_le_mul_of_nonneg_left (hT x) hρ]
  have he : 2 * ρ * ⟪u,u⟫ ≤ ‖D u‖ ^ 2 + ρ * ‖u‖ ^ 2 :=
    closure_minimal hr hs hu
  rw [real_inner_self_eq_norm_sq] at he
  linarith only [he]

variable [CompleteSpace E] {X Y Z : Submodule ℝ E}

/-- A vector orthogonal to the range has zero energy in every component. -/
private theorem triple_dense (hx : IsClosed (X : Set E)) (hy : IsClosed (Y : Set E))
    (hz : IsClosed (Z : Set E)) (u : E) (hu : u ∈ ((X ⊓ Y) ⊓ Z)ᗮ) :
    u ∈ (LinearMap.range
      (Xᗮ.starProjection + Yᗮ.starProjection + Zᗮ.starProjection).toLinearMap).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro x h
  have he : ⟪Xᗮ.starProjection x + Yᗮ.starProjection x + Zᗮ.starProjection x,x⟫ = 0 :=
    h _ ⟨x,rfl⟩
  have hproj (U : Submodule ℝ E) : ⟪Uᗮ.starProjection x,x⟫ = ‖Uᗮ.starProjection x‖ ^ 2 :=
    Uᗮ.re_inner_starProjection_eq_normSq x
  rw [inner_add_left, inner_add_left, hproj X, hproj Y, hproj Z] at he
  have hmem (U : Submodule ℝ E) (hc : IsClosed (U : Set E))
      (h0 : ‖Uᗮ.starProjection x‖ ^ 2 ≤ 0) : x ∈ U := by
    let : CompleteSpace U := IsClosed.completeSpace_coe (hs := hc)
    have hp : Uᗮ.starProjection x = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hp
    exact hp
  have ha := sq_nonneg ‖Xᗮ.starProjection x‖
  have hb := sq_nonneg ‖Yᗮ.starProjection x‖
  have hd := sq_nonneg ‖Zᗮ.starProjection x‖
  exact hu x ⟨⟨hmem X hx (by linarith only [he,hb,hd]),
    hmem Y hy (by linarith only [he,ha,hd])⟩, hmem Z hz (by linarith only [he,ha,hb])⟩

/-- Attach the first two subspaces of a three-term chain. The far pair
only needs nonnegative loss pairing on each common input. -/
theorem edge_attach (hx : IsClosed (X : Set E)) (hy : IsClosed (Y : Set E))
    (hz : IsClosed (Z : Set E)) {c : ℝ} (hc : 0 ≤ c) (hs : c^2 < 1/2)
    (hxy : Edge X Y c) (hyz : Edge Y Z c)
    (hxz : ∀ x : E, 0 ≤ ⟪Xᗮ.starProjection x, Zᗮ.starProjection x⟫) :
    Edge (X ⊓ Y) Z (Real.sqrt (c^2 / (1-c^2))) := by
  let T := Xᗮ.starProjection + Yᗮ.starProjection + Zᗮ.starProjection
  have hd : 0 < 1 - c^2 := by linarith only [hs]
  have hr : 0 ≤ 1 - c^2 / (1-c^2) :=
    sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith only [hs]))
  have hT (x : E) : (1 - c^2 / (1-c^2)) * ‖Zᗮ.starProjection x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    change _ ≤ ‖Xᗮ.starProjection x + Yᗮ.starProjection x + Zᗮ.starProjection x‖ ^ 2
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    have hg := gram3 ‖Xᗮ.starProjection x‖ ‖Yᗮ.starProjection x‖ ‖Zᗮ.starProjection x‖ c hs
    linarith only [hg, edge_product hx hy hc hxy x, edge_product hy hz hc hyz x, hxz x]
  intro u hu hu' v hv
  have hp (x : E) : ⟪u,T x⟫ = ⟪Zᗮ.starProjection u,Zᗮ.starProjection x⟫ := by
    change ⟪u,Xᗮ.starProjection x + Yᗮ.starProjection x + Zᗮ.starProjection x⟫ = _
    rw [inner_add_right, inner_add_right,
      Submodule.inner_right_of_mem_orthogonal hu.1 (Xᗮ.starProjection_apply_mem x),
      Submodule.inner_right_of_mem_orthogonal hu.2 (Yᗮ.starProjection_apply_mem x),
      zero_add, zero_add, Zᗮ.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Zᗮ.starProjection_apply_mem x)]
  have hf := component_floor T Zᗮ.starProjection hr hT u (triple_dense hx hy hz u hu') hp
  let : CompleteSpace Z := IsClosed.completeSpace_coe (hs := hz)
  have hb : ‖Z.starProjection u‖ ≤ Real.sqrt (c^2 / (1-c^2)) * ‖u‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg _) hd.le)]
    linarith only [hf, Submodule.norm_sq_eq_add_norm_sq_starProjection u Z]
  calc
    ⟪u,v⟫ = ⟪Z.starProjection u,v⟫ := by
      rw [Z.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]
    _ ≤ ‖Z.starProjection u‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end R35.Block
