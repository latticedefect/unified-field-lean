import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCExact

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Correlation after removing the common subspace on the left. -/
def Edge (U V : Submodule ℝ E) (c : ℝ) : Prop :=
  ∀ p ∈ U, p ∈ (U ⊓ V)ᗮ → ∀ q ∈ V, ⟪p,q⟫ ≤ c * ‖p‖ * ‖q‖

/-- Apply Cauchy–Schwarz after subtracting the component parallel to y.
The estimate works for either half of an orthogonal splitting of y. -/
private theorem product_gram (y u v a b : E) (hy : 0 < ‖y‖ ^ 2)
    (hu : ⟪u,y⟫ = ‖u‖ ^ 2) (hv : ⟪v,y⟫ = ‖v‖ ^ 2)
    (ha : ‖y‖ ^ 2 = ‖u‖ ^ 2 + ‖a‖ ^ 2)
    (hb : ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖b‖ ^ 2) :
    ‖u‖ * ‖v‖ * (‖u‖ * ‖v‖ - ‖a‖ * ‖b‖) ≤ ‖y‖ ^ 2 * ⟪u,v⟫ := by
  let f (z : E) := ‖y‖ ^ 2 • z - ‖z‖ ^ 2 • y
  have hn (z w : E) (hz : ⟪z,y⟫ = ‖z‖ ^ 2) (hw : ‖y‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2) :
      ‖f z‖ = ‖y‖ * ‖z‖ * ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    simp only [f, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hz]
    linear_combination ‖y‖ ^ 2 * ‖z‖ ^ 2 * hw
  have hv' : ⟪y,v⟫ = ‖v‖ ^ 2 := by rw [real_inner_comm, hv]
  have hs := (neg_le_abs ⟪f u, f v⟫).trans (abs_real_inner_le_norm _ _)
  rw [hn u a hu ha, hn v b hv hb] at hs
  simp only [f, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hu, hv', real_inner_self_eq_norm_sq] at hs
  refine le_of_mul_le_mul_left ?_ hy
  linarith only [hs]

variable [CompleteSpace E]

/-- The same correlation constant bounds negative interference between the
two orthogonal losses on a common input, with the product of their norms. -/
theorem edge_product {U V : Submodule ℝ E} (hU : IsClosed (U : Set E))
    (hV : IsClosed (V : Set E)) {c : ℝ} (hc : 0 ≤ c) (he : Edge U V c) (x : E) :
    -c * ‖Uᗮ.starProjection x‖ * ‖Vᗮ.starProjection x‖ ≤
      ⟪Uᗮ.starProjection x, Vᗮ.starProjection x⟫ := by
  let : CompleteSpace U := IsClosed.completeSpace_coe (hs := hU)
  let : CompleteSpace V := IsClosed.completeSpace_coe (hs := hV)
  let : CompleteSpace ↥(U ⊓ V) := IsClosed.completeSpace_coe (hs := hU.inter hV)
  let y := x - (U ⊓ V).starProjection x
  have hy : y ∈ (U ⊓ V)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hm := (U ⊓ V).starProjection_apply_mem x
  have hi (W : Submodule ℝ E) (hw : (U ⊓ V).starProjection x ∈ W) :
      Wᗮ.starProjection y = Wᗮ.starProjection x := by
    have hz := Wᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ hw)
    unfold y
    rw [map_sub, hz, sub_zero]
  rw [← hi U hm.1, ← hi V hm.2]
  by_cases hz : y = 0
  · simp [hz]
  have hpos := pow_pos (norm_pos_iff.mpr hz) 2
  let p := U.starProjection y
  let q := V.starProjection y
  let a := Uᗮ.starProjection y
  let b := Vᗮ.starProjection y
  have hp : p ∈ (U ⊓ V)ᗮ := by
    intro w hw
    have hw' : U.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hw.1
    unfold p
    rw [← U.inner_starProjection_left_eq_right, hw']
    exact hy w hw
  have ha : ‖y‖ ^ 2 = ‖p‖ ^ 2 + ‖a‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection y U
  have hb : ‖y‖ ^ 2 = ‖q‖ ^ 2 + ‖b‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection y V
  have hdiff : ‖p‖ * ‖q‖ - ‖a‖ * ‖b‖ ≤ c * ‖y‖ ^ 2 := by
    rcases (mul_nonneg (norm_nonneg p) (norm_nonneg q)).eq_or_lt with hzero | hlt
    · rw [← hzero]
      exact (sub_nonpos.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (mul_nonneg hc hpos.le)
    refine le_of_mul_le_mul_left ?_ hlt
    refine (product_gram y p q a b hpos (U.re_inner_starProjection_eq_normSq y)
      (V.re_inner_starProjection_eq_normSq y) ha hb).trans ?_
    have hpq := he p (U.starProjection_apply_mem y) hp q (V.starProjection_apply_mem y)
    linarith only [mul_le_mul_of_nonneg_left hpq hpos.le]
  change -c * ‖a‖ * ‖b‖ ≤ ⟪a,b⟫
  refine le_of_mul_le_mul_left ?_ hpos
  have hab := product_gram y a b p q hpos (Uᗮ.re_inner_starProjection_eq_normSq y)
    (Vᗮ.re_inner_starProjection_eq_normSq y) (ha.trans (add_comm _ _)) (hb.trans (add_comm _ _))
  linarith only [hab, mul_le_mul_of_nonneg_left hdiff (mul_nonneg (norm_nonneg a) (norm_nonneg b))]

end R35.Block
