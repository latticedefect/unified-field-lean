import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35.Ward
def wardBalance : Prop := ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (T S : X → X) (_ht : Continuous T) (_hs : Continuous S) (_hi : Function.LeftInverse S T)
    (_hm : ∀ f : X → ℝ, Continuous f →
      MeasureTheory.integral μ (fun x => f (T x)) = MeasureTheory.integral μ f)
    (w F u : X → ℝ) (_hw : Continuous w) (_hp : ∀ x, 0 < w x)
    (_hf : Continuous F) (_hu : Continuous u),
    MeasureTheory.integral μ (fun x => F x *
      (w (T x) / (w x + w (T x)) * (u x - u (T x)) +
       w (S x) / (w x + w (S x)) * (u x - u (S x))) * w x) =
    MeasureTheory.integral μ (fun x =>
      w (T x) / (w x + w (T x)) * (F x - F (T x)) * (u x - u (T x)) * w x)
theorem ward_balance : wardBalance := by
  intro X _ _ _ _ μ _ T S ht hs hi hm w F u hw hp hf hu
  let k := fun (g : X → X) (x : X) =>
    F x * (w (g x) / (w x + w (g x)) * (u x - u (g x))) * w x
  have hc (g : X → X) (hg : Continuous g) : Continuous (k g) :=
    (hf.mul (((hw.comp hg).div (hw.add (hw.comp hg))
      (fun x => (add_pos (hp x) (hp (g x))).ne')).mul (hu.sub (hu.comp hg)))).mul hw
  have hI {f : X → ℝ} (h : Continuous f) : MeasureTheory.Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have left (x : X) :
      F x * (w (T x) / (w x + w (T x)) * (u x - u (T x)) +
        w (S x) / (w x + w (S x)) * (u x - u (S x))) * w x = k T x + k S x := by
    simp only [k, mul_add, add_mul]
  have right (x : X) :
      w (T x) / (w x + w (T x)) * (F x - F (T x)) * (u x - u (T x)) * w x =
        k T x + k S (T x) := by
    unfold k
    rw [hi x, add_comm (w (T x)) (w x)]
    ring
  simp_rw [left, right]
  have hst : Continuous (fun x => k S (T x)) := (hc S hs).comp ht
  rw [MeasureTheory.integral_add (hI (hc T ht)) (hI (hc S hs)),
    MeasureTheory.integral_add (hI (hc T ht)) (hI hst), hm (k S) (hc S hs)]
end R35.Ward
