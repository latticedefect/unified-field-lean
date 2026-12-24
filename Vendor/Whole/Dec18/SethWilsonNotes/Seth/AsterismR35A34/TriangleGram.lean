import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSchur
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFubini

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "A" => (G × G)
local notation "mA" => (Measure.prod H H)

theorem continuous_B (k : ℕ) (r : G → ℝ) (hr : Continuous r) :
    Continuous (Function.uncurry (B k r)) := by
  unfold Function.uncurry B
  apply continuous_const.mul
  apply continuous_H
  exact ((hr.comp continuous_snd).mul
    ((continuous_chiK k).comp (continuous_snd.inv.mul continuous_fst.fst))).mul
    ((continuous_chiK k).comp (continuous_snd.inv.mul continuous_fst.snd))

theorem gram_integral {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (f g : G → X → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    (∫ x, (∫ z, f z x ∂H) * (∫ w, g w x ∂H) ∂μ) =
      ∫ z, ∫ w, ∫ x, f z x * g w x ∂μ ∂H ∂H := by
  have he (x : X) : (∫ z, f z x ∂H) * (∫ w, g w x ∂H) =
      ∫ a : A, f a.1 x * g a.2 x ∂mA :=
    (integral_prod_mul (fun z => f z x) (fun w => g w x)).symm
  have hc : Continuous (fun p : X × A => f p.2.1 p.1 * g p.2.2 p.1) :=
    (hf.comp (continuous_snd.fst.prodMk continuous_fst)).mul
      (hg.comp (continuous_snd.snd.prodMk continuous_fst))
  have hr : Continuous (fun p : A × X => f p.1.1 p.2 * g p.1.2 p.2) :=
    hc.comp continuous_swap
  have ht := hr.integrable_of_hasCompactSupport (μ := (mA).prod μ)
    (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_prod _ ht.integral_prod_left]

/-- Integrating the two visible variables gives the square of the same
character correlation. All factors of the dimension are retained. -/
theorem B_square (k : ℕ) (r : G → ℝ) (hr : Continuous r) :
    (∫ x, ∫ y, B k r x y ^ 2 ∂H ∂H) =
      ((k : ℝ) + 1)^2 * ∫ z, ∫ w, r z * (r w * chiK k (w⁻¹ * z)^2) ∂H ∂H := by
  let f := fun z (a : A) => r z * chiK k (z⁻¹ * a.1) * chiK k (z⁻¹ * a.2)
  have hf : Continuous (Function.uncurry f) :=
    ((hr.comp continuous_fst).mul
      ((continuous_chiK k).comp (continuous_fst.inv.mul continuous_snd.fst))).mul
      ((continuous_chiK k).comp (continuous_fst.inv.mul continuous_snd.snd))
  have he (z w : G) :
      (∫ a, f z a * f w a ∂mA) =
        (r z * (r w * chiK k (w⁻¹ * z)^2)) / ((k : ℝ) + 1)^2 := by
    let p := fun x => chiK k (z⁻¹ * x) * chiK k (w⁻¹ * x)
    have h (a : A) : f z a * f w a = (r z * r w) * (p a.1 * p a.2) := by
      unfold f p
      ring
    simp_rw [h]
    rw [integral_const_mul, integral_prod_mul p p]
    unfold p
    rw [schur_diag]
    field_simp
  have h := gram_integral mA f f hf hf
  simp_rw [he, integral_div] at h
  have hb : Continuous (fun a : A => B k r a.1 a.2 ^ 2) := (continuous_B k r hr).pow 2
  have hx (a : A) : B k r a.1 a.2 ^ 2 =
      (((k : ℝ) + 1)^2)^2 * ((∫ z, f z a ∂H) * ∫ z, f z a ∂H) := by
    rw [B, mul_pow, sq (∫ z, _ ∂H)]
  rw [← pair_int _ hb]
  simp_rw [hx]
  rw [integral_const_mul, h]
  field_simp

end R35.Triangle
