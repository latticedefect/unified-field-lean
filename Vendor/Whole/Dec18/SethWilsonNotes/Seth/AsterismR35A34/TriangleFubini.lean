import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleKernel

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "A" => (G × G)
local notation "B" => (G × G × G)
local notation "mA" => (Measure.prod H H)
local notation "mB" => (Measure.prod H mA)

theorem pair_int (f : A → ℝ) (h : Continuous f) :
    (∫ a, f a ∂mA) = ∫ x, ∫ y, f (x,y) ∂H ∂H :=
  integral_prod f (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem triple_int (f : B → ℝ) (h : Continuous f) :
    (∫ b, f b ∂mB) = ∫ W, ∫ I, ∫ O, f (W,I,O) ∂H ∂H ∂H := by
  rw [integral_prod f (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  have hc : Continuous (fun z : A => (W,z)) := continuous_const.prodMk continuous_id
  exact pair_int (fun z => f (W,z)) (h.comp hc)

private theorem shift (f : A → ℝ) (h : Continuous f) (x : A) :
    (∫ u, f (u * x) ∂mA) = ∫ u, f u ∂mA := by
  rw [pair_int (fun u => f (u * x)) (h.comp (continuous_id.mul continuous_const)), pair_int f h]
  have he (a : G) : (∫ b, f ((a,b) * x) ∂H) = ∫ b, f (a*x.1,b) ∂H :=
    integral_mul_right_eq_self (μ := H) (fun b => f (a*x.1,b)) x.2
  simp_rw [he]
  exact integral_mul_right_eq_self (μ := H) (fun a => ∫ b, f (a,b) ∂H) x.1

private theorem shifted_square (f : A → ℝ) (h : Continuous f) :
    (∫ x, f x ∂mA) ^ 2 = ∫ c : A × A, f c.2 * f (c.1 * c.2) ∂(Measure.prod mA mA) := by
  have hc : Continuous (fun c : A × A => f c.2 * f (c.1 * c.2)) :=
    (h.comp continuous_snd).mul (h.comp (continuous_fst.mul continuous_snd))
  rw [integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_const_mul, shift f h]
  rw [integral_mul_const, sq]

/-- Two independent copies of the hidden variables. Write the second as u*x
with Haar-preserving right translation, then integrate the visible labels first. -/
theorem shifted_gram (f : A → B → ℝ) (h : Continuous (Function.uncurry f)) :
    (∫ b, (∫ a, f a b ∂mA)^2 ∂mB) =
      ∫ u, ∫ x, ∫ b, f x b * f (u*x) b ∂mB ∂mA ∂mA := by
  have hf (b : B) : Continuous (fun a => f a b) :=
    h.comp (show Continuous (fun a : A => (a,b)) from continuous_id.prodMk continuous_const)
  have hc : Continuous (fun z : B × (A × A) => f z.2.2 z.1 * f (z.2.1 * z.2.2) z.1) :=
    (h.comp (continuous_snd.snd.prodMk continuous_fst)).mul
      (h.comp ((continuous_snd.fst.mul continuous_snd.snd).prodMk continuous_fst))
  have hr : Continuous (fun z : (A × A) × B => f z.1.2 z.2 * f (z.1.1 * z.1.2) z.2) :=
    hc.comp continuous_swap
  have ht := hr.integrable_of_hasCompactSupport (μ := (Measure.prod mA mA).prod mB)
    (HasCompactSupport.of_compactSpace _)
  simp_rw [fun b => shifted_square _ (hf b)]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_prod _ ht.integral_prod_left]

end R35.Triangle
