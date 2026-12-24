import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonFace

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem center_square (x a : ℝ) : (x - a)^2 = x^2 - 2*a*x + a^2 := by ring

theorem one_variable {f g : G → ℝ} (hf : Continuous f) (h : ∀ y, (∫ x, f x ∂H) = g y) :
    (∫ x, (f x - g x)^2 ∂H) = (∫ x, f x ^ 2 ∂H) - ∫ x, g x ^ 2 ∂H := by
  let a := ∫ x, f x ∂H
  have hi : Integrable (fun x => f x ^ 2) H := integrable_sunHaar (hf.pow 2)
  have hj := (integrable_sunHaar hf).const_mul (2 * a)
  simp_rw [← h, center_square]
  erw [integral_add (hi.sub hj) (integrable_const _), integral_sub hi hj, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  unfold a
  ring

private theorem ci {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → G → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂H) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := H) h isCompact_univ)

variable {f g : G → G → ℝ}

private theorem square_mean (hf : Continuous (Function.uncurry f)) :
    Integrable (fun x => ∫ y, f x y ^ 2 ∂H) H :=
  integrable_sunHaar (ci (hf.pow 2))

theorem out_split (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ x y, (∫ t, f x t ∂H) = g x y) :
    (∫ x, ∫ y, (f x y - g x y)^2 ∂H ∂H) =
      (∫ x, ∫ y, f x y ^ 2 ∂H ∂H) - ∫ x, ∫ y, g x y ^ 2 ∂H ∂H := by
  rw [← integral_sub (square_mean hf) (square_mean hg)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact one_variable (hf.comp (continuous_const.prodMk continuous_id)) (h x)

private theorem switch (hf : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ^ 2 ∂H ∂H) = ∫ y, ∫ x, f x y ^ 2 ∂H ∂H :=
  integral_integral_swap ((hf.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem in_split (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ x y, (∫ t, f t y ∂H) = g x y) :
    (∫ x, ∫ y, (f x y - g x y)^2 ∂H ∂H) =
      (∫ x, ∫ y, f x y ^ 2 ∂H ∂H) - ∫ x, ∫ y, g x y ^ 2 ∂H ∂H := by
  rw [switch (f := fun x y => f x y - g x y) (hf.sub hg), switch hf, switch hg]
  exact out_split (f := fun y x => f x y) (g := fun y x => g x y)
    (hf.comp continuous_swap) (hg.comp continuous_swap) (fun y x => h x y)

theorem integrate_split {u v : G → G → G → ℝ}
    (hu : Continuous fun z : G × G × G => u z.1 z.2.1 z.2.2)
    (hv : Continuous fun z : G × G × G => v z.1 z.2.1 z.2.2)
    (h : ∀ w, (∫ x, ∫ y, (u w x y - v w x y)^2 ∂H ∂H) =
      (∫ x, ∫ y, u w x y ^ 2 ∂H ∂H) - ∫ x, ∫ y, v w x y ^ 2 ∂H ∂H) :
    (∫ w, ∫ x, ∫ y, (u w x y - v w x y)^2 ∂H ∂H ∂H) =
      (∫ w, ∫ x, ∫ y, u w x y ^ 2 ∂H ∂H ∂H) - ∫ w, ∫ x, ∫ y, v w x y ^ 2 ∂H ∂H ∂H := by
  have hI (f : G → G → G → ℝ) (hf : Continuous fun z : G × G × G => f z.1 z.2.1 z.2.2) :
      Integrable (fun w => ∫ x, ∫ y, f w x y ^ 2 ∂H ∂H) H := by
    apply integrable_sunHaar
    apply ci
    apply ci
    exact (hf.comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.prodMk continuous_snd))).pow 2
  simp_rw [h]
  exact integral_sub (hI u hu) (hI v hv)

end

end R35.Triangle
