import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35.Spokes
def evenResponse : Prop := ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (f c r : X → ℝ) (_hf : Continuous f) (_hc : Continuous c) (_hr : Continuous r)
    (m a d b : ℝ) (_ha : 0 ≤ a) (_hd : 0 ≤ d)
    (_hm : |MeasureTheory.integral μ f| ≤ m) (_hu : ∀ x, |f x| ≤ a)
    (_hv : ∀ x, 1 ≤ c x ∧ c x - 1 ≤ d * r x ^ 2)
    (_hb : MeasureTheory.integral μ (fun x => r x ^ 2) ≤ b),
    |MeasureTheory.integral μ (fun x => c x * f x)| ≤ m + a * d * b
theorem even_response : evenResponse := by
  intro X _ _ _ _ μ _ f c r hf hc hr m a d b ha hd hm hu hv hb
  let u := fun x => c x * f x - f x
  have hi {g : X → ℝ} (hg : Continuous g) : MeasureTheory.Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : |u x| ≤ a * d * r x ^ 2 := by
    unfold u
    rw [← sub_one_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hv x).1), mul_comm, mul_assoc]
    exact mul_le_mul (hu x) (hv x).2 (sub_nonneg.mpr (hv x).1) ha
  have hu' : |MeasureTheory.integral μ u| ≤ a * d * b := by
    have h1 : Continuous u := (hc.mul hf).sub hf
    have h2 : Continuous (fun x => a * d * r x ^ 2) := continuous_const.mul (hr.pow 2)
    apply MeasureTheory.abs_integral_le_integral_abs.trans
    apply (MeasureTheory.integral_mono (hi h1.abs) (hi h2) he).trans
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (mul_nonneg ha hd)
  have eq : MeasureTheory.integral μ (fun x => c x * f x) =
      MeasureTheory.integral μ f + MeasureTheory.integral μ u := by
    unfold u
    erw [MeasureTheory.integral_sub (hi (hc.mul hf)) (hi hf), add_sub_cancel]
    rfl
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add hm hu')
end R35.Spokes
