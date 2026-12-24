import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSplit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelContinuous
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.HaarPythagoras

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D

noncomputable section
namespace R35.HaarKernel

private theorem inner_remove (k : K) :
    hsSq (k - eraseO k) = hsSq (k - ka k) - hsSq (kc k) := by
  have he : (k - ka k) - kc k = k - eraseO k := by rw [kc, sub_sub_sub_cancel_right]
  rw [← he]
  refine Triangle.out_split
    (f := fun I O => (k - ka k) (I,O)) (g := fun I O => kc k (I,O))
    (k - ka k).continuous (kc k).continuous ?_
  intro I O
  simp only [kc, ContinuousMap.sub_apply, ka_apply, eraseO_apply]
  erw [integral_sub (integrable_sunHaar (k.curry I).continuous) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  rfl

private theorem outer_remove (k : K) :
    hsSq (kd k) = hsSq (k - eraseO k) - hsSq (kb k) := by
  refine Triangle.in_split
    (f := fun I O => (k - eraseO k) (I,O)) (g := fun I O => kb k (I,O))
    (k - eraseO k).continuous (kb k).continuous ?_
  intro I O
  have hi (j : K) : Integrable (fun x => j (x,O)) H :=
    integrable_sunHaar (j.continuous.comp (continuous_id.prodMk continuous_const))
  simp only [kb, ka, ContinuousMap.sub_apply, eraseI_apply]
  exact integral_sub (hi k) (hi (eraseO k))

/-- The three squared kernel norms sum to the norm square of the joint
projection away from the constant corner, at each fixed chord value. -/
theorem offSq_eq (k : K) : offSq k = hsSq (k - ka k) := by
  rw [offSq, outer_remove, inner_remove]
  ring

abbrev LPair := Lp ℝ 2 (H.prod H)
def pairEmbed : K →L[ℝ] LPair := ContinuousMap.toLp 2 (H.prod H) ℝ

theorem pairEmbed_sq (k : K) : ‖pairEmbed k‖ ^ 2 = hsSq k := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : (∫ z, inner ℝ (pairEmbed k z) (pairEmbed k z) ∂H.prod H) =
      ∫ z, k z ^ 2 ∂H.prod H := by
    refine integral_congr_ae ?_
    filter_upwards [k.coeFn_toLp (p := 2) (𝕜 := ℝ) (H.prod H)] with z hz
    change pairEmbed k z = k z at hz
    rw [hz, Real.inner_apply, sq]
  rw [he, integral_prod (fun z => k z ^ 2) ((k.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  rfl

def offL : K →L[ℝ] LPair := pairEmbed.comp (ContinuousLinearMap.id ℝ K - eraseBoth)

theorem offL_sq (k : K) : ‖offL k‖ ^ 2 = offSq k := by
  change ‖pairEmbed (k - eraseBoth k)‖ ^ 2 = _
  rw [eraseBoth_eq, pairEmbed_sq, offSq_eq]

theorem offL_norm (k : K) : ‖offL k‖ = Real.sqrt (offSq k) := by
  rw [← offL_sq, Real.sqrt_sq (norm_nonneg _)]

end R35.HaarKernel
