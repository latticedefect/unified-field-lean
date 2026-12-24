import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PolyProjected
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinSupplier
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedWilson

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35.PolyProjected

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {K J : Submodule 𝕜 H} [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]
  {N L : ℕ} [NeZero L] {p β : ℝ}
  {A R : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {E F U V : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]
  {T : LatticeConfig N L → WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)}

/-- Same Wilson observable, matrix family and coefficient normalization
as for the exponential theorem. Both terms on the right now use the new
polynomial reading, including its full spin-zero subtraction. -/
theorem wilson_spin_le (x : PolyProjected K J)
    (hN : 0 < N) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4)
    (D : SpinFamily (latticeHaar N L))
    (a : SpinCoefficients A (fun k => (x.mass k).a))
    (r : SpinCoefficients R (fun k => (x.mass k).off))
    (hm : AEStronglyMeasurable (fun z => ‖T z‖) (latticeHaar N L))
    (h : ∀ᵐ z ∂latticeHaar N L, OperatorSplit (T z) (a.magnitude D z)
      (Real.sqrt (x.mass 0).b) (Real.sqrt (x.mass 0).c) (Real.sqrt (x.mass 0).d)
      (r.magnitude D z)) :
    Integrable (fun z => ‖T z‖ ^ p * Real.exp (-wilsonAction N L β z)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun z => ‖T z‖ ^ p) ≤
        ((x.readings (sGross p)).mainLp p + (x.readings (sGross p)).remOff p) ^ p / wilsonPartitionFunction N L β := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  let s := sGross p
  have hn (k : ℕ) : (x.mass k).Nonneg := projectionMass_nonneg K J (x.coeff k)
  have h₁ := x.budget_low s 1 (by decide)
  have h₂ := x.budget_low s 2 (by decide)
  rw [← x.budget_readings]
  apply (x.budget s).wilson_le hN hβ hp
    (a.supply D polyTailWeights le_rfl hp0 (fun k => (hn k).1) (x.corner_series s).summable
      (fun k => ((x.budget s).mass k).a) (congrArg Quad.a h₁) (congrArg Quad.a h₂)
      (x.corner_energy s))
    (r.supply D polyTailWeights le_rfl hp0 (fun k => (hn k).off) (x.off_series s).summable
      (fun k => ((x.budget s).mass k).off) (congrArg Quad.off h₁) (congrArg Quad.off h₂)
      (x.off_energy s)) hm
  rw [x.budget_low s 0 (by decide)]
  exact h

end R35.PolyProjected
