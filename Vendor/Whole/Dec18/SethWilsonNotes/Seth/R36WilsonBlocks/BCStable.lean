import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCProduct

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
namespace R35.Block
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U V W : Submodule ℝ E}

def Red (U V : Submodule ℝ E) : Prop :=
  ∀ x ∈ V, Uᗮ.starProjection x ∈ V

theorem Red.reverse (h : Red U V) (hu : IsClosed (U : Set E)) : Red V U := by
  let K : Bool → Submodule ℝ E := fun b => if b then U else V
  let : CompleteSpace U := IsClosed.completeSpace_coe (hs := hu)
  intro x hx
  have hh : lossMap K true (lossMap K false x) = lossMap K false (lossMap K true x) :=
    loss_commute K true false h x
  rw [loss_zero K true hx, map_zero] at hh
  have hmem : Vᗮ.starProjection x ∈ Uᗮᗮ := (Uᗮ.starProjection_apply_eq_zero_iff).mp hh
  rwa [U.orthogonal_orthogonal] at hmem

theorem Red.both (h : Red U V) (g : Red U W) : Red U (V ⊓ W) :=
  fun x hx => ⟨h x hx.1, g x hx.2⟩

theorem Red.nonneg (h : Red U V) (x : E) :
    0 ≤ ⟪Uᗮ.starProjection x, Vᗮ.starProjection x⟫ := by
  let K : Bool → Submodule ℝ E := fun b => if b then U else V
  have hh : lossMap K true (lossMap K false x) = lossMap K false (lossMap K true x) :=
    loss_commute K true false h x
  change 0 ≤ ⟪lossMap K true x, lossMap K false x⟫
  rw [pair_square K true false x (by rw [hh]; exact (K false)ᗮ.starProjection_apply_mem _)]
  exact sq_nonneg _

omit [CompleteSpace E] in
theorem Edge.mono {a b : ℝ} (h : Edge U V a) (hab : a ≤ b) : Edge U V b :=
  fun p hp h0 q hq => (h p hp h0 q hq).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) (norm_nonneg _))

theorem Edge.reverse {c : ℝ} (h : Edge U V c) (hc : 0 ≤ c)
    (hu : IsClosed (U : Set E)) (hv : IsClosed (V : Set E)) : Edge V U c := by
  let : CompleteSpace ↥(U ⊓ V) := IsClosed.completeSpace_coe (hs := hu.inter hv)
  intro p hp h0 q hq
  rw [inf_comm] at h0
  let w := (U ⊓ V).starProjection q
  have hw : w ∈ U ⊓ V := (U ⊓ V).starProjection_apply_mem q
  have ha := h (q-w) (U.sub_mem hq hw.1)
    (Submodule.sub_starProjection_mem_orthogonal q) p hp
  have hm : ⟪w,p⟫ = 0 := h0 w hw
  have hn : ‖q-w‖ ≤ ‖q‖ := by
    have hperp : q-w ∈ (U ⊓ V)ᗮ := Submodule.sub_starProjection_mem_orthogonal q
    have ho : ⟪w,q-w⟫ = 0 := hperp w hw
    have hh := norm_add_sq_real w (q-w)
    rw [ho, add_comm w (q-w), sub_add_cancel] at hh
    nlinarith [norm_nonneg q, sq_nonneg ‖w‖]
  rw [inner_sub_left, hm, sub_zero, real_inner_comm] at ha
  rw [mul_right_comm]
  exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hc) (norm_nonneg _))

end R35.Block
