import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelBlocks

set_option autoImplicit false
-- PORT: his lakefile sets this option for every module; this library does not.
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace R35.HaarKernel

abbrev Op := SumL →L[ℝ] SumL

theorem hs_le (k : K) : Real.sqrt (hsSq k) ≤ ‖k‖ := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨norm_nonneg _, ?_⟩
  have hi : Continuous fun I => ‖embed (k.curry I)‖ ^ 2 :=
    (embed.continuous.comp k.curry.continuous).norm.pow 2
  have he : hsSq k = ∫ I, ‖embed (k.curry I)‖ ^ 2 ∂H := by
    simp only [hsSq, embed_sq, ContinuousMap.curry_apply]
  rw [he]
  have h (I : G) : ‖embed (k.curry I)‖ ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [embed_sq]
    have hn : ∀ O, ‖(k.curry I) O ^ 2‖ ≤ ‖k‖ ^ 2 := fun O => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (k.norm_coe_le_norm (I,O)) 2
    have hj := norm_integral_le_of_norm_le_const (μ := H) (ae_of_all _ hn)
    rw [probReal_univ, mul_one] at hj
    exact (le_abs_self _).trans hj
  refine (integral_mono (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _) h).trans ?_
  rw [integral_const, probReal_univ, one_smul]

theorem norm_transfer_le (k : K) : ‖transfer k‖ ≤ ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖pack (action k (unpack z))‖ ≤ _
  rw [norm_pack]
  apply (action_bound _ _).trans
  have h : ‖unpack z‖ = ‖z‖ := by rw [← norm_pack, pack_unpack]
  rw [h]
  exact mul_le_mul_of_nonneg_right (hs_le k) (norm_nonneg _)

theorem action_add (k j : K) (f : L) : action (k + j) f = action k f + action j f := by
  have h := action_sub (k + j) j f
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem action_smul (r : ℝ) (k : K) (f : L) : action (r • k) f = r • action k f := by
  change embed (image (r • k) f) = r • embed (image k f)
  rw [← map_smul]
  apply congrArg embed
  ext I
  change ⟪embed (r • k.curry I), f⟫ = r * ⟪embed (k.curry I), f⟫
  rw [map_smul, real_inner_smul_left]

/-- Uniform convergence of continuous kernels implies operator-norm convergence. -/
def transferL : K →L[ℝ] Op :=
  LinearMap.mkContinuous ({
    toFun := transfer
    map_add' := by
      intro k j
      apply ContinuousLinearMap.ext
      intro z
      simp only [transfer, ContinuousLinearMap.comp_apply, action_add, map_add,
        add_apply]
    map_smul' := by
      intro r k
      apply ContinuousLinearMap.ext
      intro z
      simp only [transfer, ContinuousLinearMap.comp_apply, action_smul, map_smul,
        smul_apply, RingHom.id_apply]
  } : K →ₗ[ℝ] Op) 1 (fun k => by rw [one_mul]; exact norm_transfer_le k)

def rows : K →L[ℝ] C(G, C(G, ℝ)) :=
  LinearMap.mkContinuous ({
    toFun := ContinuousMap.curry
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } : K →ₗ[ℝ] C(G, C(G, ℝ))) 1 (by
    intro k
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro I
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro O
    exact k.norm_coe_le_norm (I,O))

def avg : K →L[ℝ] ℝ :=
  let m := mean.comp embed
  m.comp ((m.compLeftContinuous ℝ G).comp rows)

theorem avg_eq (k : K) : avg k = ∫ I, ∫ O, k (I,O) ∂H ∂H := by
  change mean (embed ((mean.comp embed).compLeftContinuous ℝ G k.curry)) = _
  rw [mean_embed]
  apply integral_congr_ae
  exact ae_of_all _ fun I => mean_embed (k.curry I)

def eraseBoth : K →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : K) |>.comp avg

theorem eraseBoth_eq (k : K) : eraseBoth k = ka k := by
  ext ⟨I,O⟩
  change avg k * (1 : ℝ) = _
  rw [mul_one, avg_eq, ka_apply]

end R35.HaarKernel
