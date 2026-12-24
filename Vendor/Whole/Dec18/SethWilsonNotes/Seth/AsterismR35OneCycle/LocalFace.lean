import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonFace

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35

variable {L : ℕ} [NeZero L] {β p : ℝ} {μ ν : Fin 4}

/-- Convert the one-link moment bound into the unrooted integral used in the transfer. -/
theorem link_moment_pow_le {f : SUN 2 → ℝ} {A : ℝ} (hp : 0 < p)
    (hn : ∀ g, 0 ≤ f g) (ha : moment (sunHaar 2) p f ≤ A) :
    (∫ g, f g ^ p ∂(sunHaar 2)) ≤ A ^ p := by
  have hi : 0 ≤ ∫ g, f g ^ p ∂(sunHaar 2) :=
    integral_nonneg fun g => Real.rpow_nonneg (hn g) p
  unfold moment at ha
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hi _) ha hp.le
  rwa [one_div, Real.rpow_inv_rpow hi hp.ne'] at h

/-- The full Wilson numerator is integrable for every nonnegative exponent. -/
theorem wilson_face_integrable (β : ℝ) (hp : 0 ≤ p) (x : LatticeSite L) (μ ν : Fin 4) :
    Integrable (fun U => wilsonFaceMagnitude β x μ ν U ^ p *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) := by
  have hf := (continuous_wilsonFaceMagnitude β x μ ν).rpow_const (fun _ => Or.inr hp)
  exact integrable_config_of_continuous
    (hf.mul (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg))

/-- Uniform in the periodic side length. Both the face and the ambient
Wilson law have the same positive coupling. All spin modes are retained. -/
theorem wilson_face_local_moment (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) :
    wilsonExpectation 2 L β (fun U => wilsonFaceMagnitude β x μ ν U ^ p) ≤
      Real.exp (6 * β) / Zβ (6 * β) * wilsonLp1c β p ^ p := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  refine wilson_link_upper hL hβ.le x μ
    ((continuous_wilsonFaceMagnitude β x μ ν).rpow_const (fun _ => Or.inr hp0.le))
    (fun U => Real.rpow_nonneg (abs_nonneg _) p) ?_
  intro U
  let f := fun g => |plaqWeight β g / Zβ β - 1|
  have h := link_moment_pow_le (f := f) hp0 (fun _ => abs_nonneg _)
    (wilson_plaquette_lp1c hβ hp).2
  simp only [wilsonFaceMagnitude, plaquetteHolonomy_linkUpdate_base hL U x hμν]
  exact (integral_mul_right_eq_self (μ := sunHaar 2)
    (fun g => f g ^ p) (plaqRest U x μ ν)).trans_le h

end R35
