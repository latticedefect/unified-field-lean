import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCTriple
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCStable
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCFlow

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
namespace R35.Block
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The outer spaces reduce each other's projections. Project onto B once
and use both three-space estimates, paying e twice. -/
private theorem join_outer {A B C : Submodule ℝ E}
    (ha : IsClosed (A : Set E)) (hb : IsClosed (B : Set E)) (hc : IsClosed (C : Set E))
    (hba : Red B A) {e : ℝ} (he : 0 ≤ e)
    (hp : Edge (A ⊓ C) B e) (hq : Edge (B ⊓ C) A e) :
    Edge (A ⊓ C) (B ⊓ C) (e^2) := by
  let : CompleteSpace B := IsClosed.completeSpace_coe (hs := hb)
  intro p h1 h0 q h2
  let w := B.starProjection p
  have hw : w ∈ B := B.starProjection_apply_mem p
  have hwa : w ∈ A := by
    have hr := hba p h1.1
    rw [Submodule.starProjection_orthogonal, sub_apply,
      ContinuousLinearMap.id_apply] at hr
    simpa only [sub_sub_cancel] using A.sub_mem h1.1 hr
  have ho : p ∈ ((A ⊓ C) ⊓ B)ᗮ :=
    fun v hv => h0 v ⟨hv.1, hv.2, hv.1.2⟩
  have hw0 : w ∈ (A ⊓ (B ⊓ C))ᗮ := by
    intro v hv
    change ⟪v, B.starProjection p⟫ = 0
    rw [← B.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv.2.1]
    exact h0 v ⟨⟨hv.1, hv.2.2⟩,hv.2⟩
  have hwle : ‖w‖ ≤ e*‖p‖ := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; exact mul_nonneg he (norm_nonneg _)
    apply le_of_mul_le_mul_right _ h
    rw [← sq, ← real_inner_self_eq_norm_sq]
    have hh : ⟪p,w⟫ = ⟪w,w⟫ := by
      change _ = ⟪B.starProjection p,w⟫
      rw [B.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
    rw [← hh]
    exact hp p h1 ho w hw
  have ht : ⟪p,q⟫ = ⟪w,q⟫ := by
    change _ = ⟪B.starProjection p,q⟫
    rw [B.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr h2.1]
  rw [ht]
  refine ((hq.reverse he (hb.inter hc) ha) w hwa hw0 q h2).trans ?_
  rw [sq, mul_assoc e e ‖p‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwle he) (norm_nonneg _)

/-- Five consecutive fine exterior spaces control two coarse ones.
The four adjacent signs are all retained. -/
theorem edge_five {A B C D E' : Submodule ℝ E} {c : ℝ}
    (hc : 0 ≤ c) (hs : c ≤ 1/2)
    (ha : IsClosed (A : Set E)) (hb : IsClosed (B : Set E)) (hc' : IsClosed (C : Set E))
    (hd : IsClosed (D : Set E)) (he : IsClosed (E' : Set E))
    (hab : Edge A B c) (hbc : Edge B C c) (hcd : Edge C D c) (hde : Edge D E' c)
    (hac : Red A C) (had : Red A D) (hae : Red A E')
    (hbd : Red B D) (hbe : Red B E') (hce : Red C E') :
    Edge ((A ⊓ B) ⊓ C) ((C ⊓ D) ⊓ E') (nextEdge c) := by
  let d := Real.sqrt (c^2 / (1-c^2))
  have hlim : c^2 < 1/2 := by linarith [pow_le_pow_left₀ hc hs 2]
  obtain ⟨hd0,hd1,heq⟩ := sq_ratio hc hs
  have hl : Edge (A ⊓ B) C d := edge_attach ha hb hc' hc hlim hab hbc hac.nonneg
  have hr : Edge (E' ⊓ D) C d := edge_attach he hd hc' hc hlim
    (hde.reverse hc hd he) (hcd.reverse hc hc' hd) (hce.reverse hc').nonneg
  have hfar : Red (E' ⊓ D) (A ⊓ B) :=
    ((hae.both had).reverse ha).both ((hbe.both hbd).reverse hb)
  have hl' := edge_attach (ha.inter hb) hc' (he.inter hd) hd0 hd1 hl
    (hr.reverse hd0 (he.inter hd) hc') (hfar.reverse (he.inter hd)).nonneg
  have hr' := edge_attach (he.inter hd) hc' (ha.inter hb) hd0 hd1 hr
    (hl.reverse hd0 (ha.inter hb) hc') hfar.nonneg
  rw [← heq, show (C ⊓ D) ⊓ E' = (E' ⊓ D) ⊓ C by ac_rfl]
  exact join_outer (ha.inter hb) (he.inter hd) hc' hfar (Real.sqrt_nonneg _) hl' hr'

end R35.Block
