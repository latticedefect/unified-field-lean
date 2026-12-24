import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.NeutralMultiplicity

/-! Conjugation averages reduce a squared trace in any direction to radial moments. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace R35.Loss

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.Toy2D.NeutralMultiplicity
open YMCentre.Compactified (halfReTr)

private theorem frame_average (f : SUN 2 → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂sunHaar 2) =
      ∫ U, ∫ g, f (g * U * g⁻¹) ∂sunHaar 2 ∂sunHaar 2 := by
  let F := fun (U g : SUN 2) => f (g * U * g⁻¹)
  have hc : Continuous (Function.uncurry F) :=
    hf.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  rw [integral_integral_swap (f := F)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold F
  simp_rw [integral_conj_invariant f]
  rw [integral_const, probReal_univ, one_smul]

private theorem frame_moment (a c : ℝ) (U V : SUN 2) :
    (∫ g, (a * junctionTrace U V g - c)^2 ∂sunHaar 2) =
      (a * halfReTr V * halfReTr U - c)^2 +
        (a^2 * (1 - halfReTr V^2) / 3) * (1 - halfReTr U^2) := by
  have hc : Continuous (junctionTrace U V) :=
    continuous_halfReTr.comp
      (((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const)
  have hi := integrable_sunHaar hc
  have hs : Integrable (fun g => junctionTrace U V g ^ 2) (sunHaar 2) :=
    integrable_sunHaar (hc.pow 2)
  have he (g : SUN 2) : (a * junctionTrace U V g - c)^2 =
      (a^2 * junctionTrace U V g ^ 2 - (2*a*c) * junctionTrace U V g) + c^2 := by ring
  simp_rw [he]
  rw [integral_add (f := fun g => a^2 * junctionTrace U V g ^ 2 - (2*a*c) * junctionTrace U V g)
      ((hs.const_mul (a^2)).sub (hi.const_mul (2*a*c)))
      (integrable_const (c^2)),
    integral_sub (hs.const_mul (a^2)) (hi.const_mul (2*a*c)),
    integral_const_mul, integral_const_mul, haar_junctionTrace_sq,
    haar_junctionTrace_mean, integral_const, probReal_univ, one_smul]
  ring

/-- Affine square about any constant in an arbitrary unit quaternion direction. -/
theorem framed_square (r a c : ℝ) (V : SUN 2) :
    (∫ U, (a * halfReTr (U * V) - c)^2 * plaqWeight r U ∂sunHaar 2) =
      radial r (fun z => (a * halfReTr V * z - c)^2) +
        (a^2 * (1 - halfReTr V^2) / 3) * radial r (fun z => 1-z^2) := by
  let f := fun U : SUN 2 => (a * halfReTr (U * V) - c)^2 * plaqWeight r U
  have hf : Continuous f :=
    (((continuous_const.mul (continuous_halfReTr.comp (continuous_id.mul continuous_const))).sub
      continuous_const).pow 2).mul (continuous_plaqWeight r)
  have he (U : SUN 2) : (∫ g, f (g * U * g⁻¹) ∂sunHaar 2) =
      ((a * halfReTr V * halfReTr U - c)^2 +
        (a^2 * (1 - halfReTr V^2) / 3) * (1 - halfReTr U^2)) * plaqWeight r U := by
    unfold f
    simp_rw [plaqWeight_conj]
    rw [integral_mul_const]
    exact congrArg (· * plaqWeight r U) (frame_moment a c U V)
  change (∫ U, f U ∂sunHaar 2) = _
  rw [frame_average f hf]
  simp_rw [he]
  rw [← radial_scale]
  exact radial_add r (f := fun z => (a * halfReTr V * z - c)^2)
    (g := fun z => (a^2 * (1 - halfReTr V^2) / 3) * (1-z^2)) (by fun_prop) (by fun_prop)

end R35.Loss
