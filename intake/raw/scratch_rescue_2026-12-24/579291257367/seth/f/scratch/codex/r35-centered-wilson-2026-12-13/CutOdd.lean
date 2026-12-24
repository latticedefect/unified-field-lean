import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35.Cut
def oddSuppression : Prop := ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (σ : X → X) (_hc : Continuous σ) (_hi : Function.Involutive σ)
    (_hs : ∀ f : X → ℝ, Continuous f →
      MeasureTheory.integral μ (fun x => f (σ x)) = MeasureTheory.integral μ f)
    (a h : X → ℝ) (_ha : Continuous a) (_hh : Continuous h) (_ho : ∀ x, h (σ x) = -h x),
    MeasureTheory.integral μ (fun x => Real.exp (a x) * h x) =
      MeasureTheory.integral μ (fun x => Real.exp (a x) * h x * Real.tanh ((a x - a (σ x)) / 2))
theorem odd_suppression : oddSuppression := by
  intro X _ _ _ _ μ _ σ hc hi hs a h ha hh ho
  have ratio (u v : ℝ) : (Real.exp u + Real.exp v) * Real.tanh ((u-v)/2) =
      Real.exp u - Real.exp v := by
    have he : Real.exp u * Real.exp (-((u-v)/2)) = Real.exp v * Real.exp ((u-v)/2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [Real.tanh_eq, ← mul_div_assoc, div_eq_iff (by positivity)]
    linarith only [he]
  let g := fun x => Real.exp (a x) * h x
  let t := fun x => Real.tanh ((a x - a (σ x))/2)
  have hg : Continuous g := (Real.continuous_exp.comp ha).mul hh
  have ht : Continuous t := by
    have hk := (ha.sub (ha.comp hc)).div_const (2:ℝ)
    unfold t
    simp_rw [Real.tanh_eq]
    exact ((Real.continuous_exp.comp hk).sub (Real.continuous_exp.comp hk.neg)).div
      ((Real.continuous_exp.comp hk).add (Real.continuous_exp.comp hk.neg))
      (fun x => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')
  let r := fun x => g x - g x * t x
  have hr : Continuous r := hg.sub (hg.mul ht)
  have eq (x : X) : r (σ x) = -r x := by
    unfold r g t
    rw [hi x, ho, ← neg_sub (a x) (a (σ x)), neg_div, Real.tanh_neg]
    linarith only [congrArg (fun s => s * h x) (ratio (a x) (a (σ x)))]
  have hz := hs r hr
  simp_rw [eq, MeasureTheory.integral_neg] at hz
  have hz' : MeasureTheory.integral μ r = 0 := by linarith
  have hI {f : X → ℝ} (hf : Continuous f) : MeasureTheory.Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold r at hz'
  erw [MeasureTheory.integral_sub (hI hg) (hI (hg.mul ht))] at hz'
  exact sub_eq_zero.mp hz'
end R35.Cut
