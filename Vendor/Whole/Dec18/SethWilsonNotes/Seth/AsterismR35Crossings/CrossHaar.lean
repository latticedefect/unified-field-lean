import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFive
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate

set_option autoImplicit false

open StatementsV3 MeasureTheory R35.Triangle

noncomputable section

namespace R35.Cross

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "Y" => (V → G)

private def sampleAt (a : V) (f : Y → ℝ) (g : Y) : ℝ :=
  ∫ v, f (Function.update g a v) ∂H

private theorem continuous_sampleAt (a : V) {f : Y → ℝ} (h : Continuous f) :
    Continuous (sampleAt a f) := by
  apply continuous_H
  exact h.comp (continuous_update a)

private theorem integral_sampleAt (a : V) {f : Y → ℝ} (h : Continuous f) :
    (∫ g, f g ∂vertexHaar) = ∫ g, sampleAt a f g ∂vertexHaar :=
  YMIRBasin.ConcreteLink.integral_pi_update (fun _ : V => H) f
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) a

private def fill (g : Y) (x y u v : G) : Y :=
  Function.update (Function.update (Function.update (Function.update g v1 x) v3 y) v0 u) v2 v

private theorem fill_shift (g : Y) (x y u v : G) :
    fill g (g v4*x) (g v4*y) (g v4*u) (g v4*v) =
      fun a => g v4 * neutralFive.vertices x y u v ((g v4)⁻¹ * g v5) a := by
  funext ⟨a,b⟩
  fin_cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · change g v4 = g v4 * 1
    rw [mul_one]
  · change g v5 = g v4 * ((g v4)⁻¹ * g v5)
    rw [mul_inv_cancel_left]

private theorem shift_four (f : G → G → G → G → ℝ) (r : G) :
    (∫ x, ∫ y, ∫ u, ∫ v, f x y u v ∂H ∂H ∂H ∂H) =
      ∫ x, ∫ y, ∫ u, ∫ v, f (r*x) (r*y) (r*u) (r*v) ∂H ∂H ∂H ∂H := by
  have hl (q : G → ℝ) : (∫ x, q x ∂H) = ∫ x, q (r*x) ∂H :=
    (integral_mul_left_eq_self (μ := H) q r).symm
  refine (hl _).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  refine (hl _).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  refine (hl _).trans (integral_congr_ae (ae_of_all _ fun u => ?_))
  exact hl _

/-- Resample coordinates 1,3,0,2, retain the root 4 and the unused coordinate 5,
then divide out a common left factor. -/
theorem vertex_integral_five (f : Y → ℝ) (hf : Continuous f)
    (hl : ∀ (r : G) (g : Y), f (fun a => r * g a) = f g)
    (q : G → G → G → G → ℝ)
    (he : ∀ x y u v w, f (neutralFive.vertices x y u v w) = q x y u v) :
    (∫ g, f g ∂vertexHaar) = ∫ x, ∫ y, ∫ u, ∫ v, q x y u v ∂H ∂H ∂H ∂H := by
  have hv := continuous_sampleAt v2 hf
  have hu := continuous_sampleAt v0 hv
  have hy := continuous_sampleAt v3 hu
  rw [integral_sampleAt v2 hf, integral_sampleAt v0 hv,
    integral_sampleAt v3 hu, integral_sampleAt v1 hy]
  have h (g : Y) : sampleAt v1 (sampleAt v3 (sampleAt v0 (sampleAt v2 f))) g =
      ∫ x, ∫ y, ∫ u, ∫ v, q x y u v ∂H ∂H ∂H ∂H := by
    refine (shift_four (fun x y u v => f (fill g x y u v)) (g v4)).trans ?_
    simp_rw [fill_shift, hl, he]
  simp [h]

theorem edge_invariant (β α : ℝ) (P : Pattern) (z : E → G) (r : G) (g : Y) (e : E) :
    edge β α P z (fun a => r * g a) e = edge β α P z g e := by
  have h : r * g (left e) * z e * (r * g (right e))⁻¹ =
      r * (g (left e) * z e * (g (right e))⁻¹) * r⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
  rw [edge, edge, h, D, D, YMCentre.Toy2D.plaqWeight_conj]

theorem product_invariant (β α : ℝ) (P : Pattern) (S : Finset E) (z : E → G) (r : G) (g : Y) :
    product β α P S z (fun a => r * g a) = product β α P S z g := by
  simp only [product, edge_invariant]

theorem product_continuous (β α : ℝ) (P : Pattern) (S : Finset E) (z : E → G) :
    Continuous (product β α P S z) := by
  have hu : Continuous (fun g : Y => (z,g)) := continuous_const.prodMk continuous_id
  have hv := (continuous_product β α P S).comp hu
  simpa only [Function.comp_def, Function.uncurry] using hv

end R35.Cross
