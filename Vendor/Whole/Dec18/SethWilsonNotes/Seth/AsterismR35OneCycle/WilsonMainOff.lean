import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Gibbs
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35

variable {N L : ℕ} [NeZero L] {p β : ℝ} {g : GraphReadings} {a r : LatticeConfig N L → ℝ}
  {𝕜 E F U V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]
  {T : LatticeConfig N L → WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)}

/-- Direct p = 3,4 Wilson transfer from the ordinary Haar decomposition.
The unitary trace bound permits dropping the numerator weight for β ≥ 0. -/
theorem wilson_mainOff_le (hN : 0 < N) (hβ : 0 ≤ β) (hp : p = 3 ∨ p = 4)
    (ha : OneCycleInput (latticeHaar N L) p (sGross p) g.q0.a g.q12.a g.q2.a g.qg.a a)
    (hr : OneCycleInput (latticeHaar N L) p (sGross p) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) r)
    (hm : AEStronglyMeasurable (fun x => ‖T x‖) (latticeHaar N L))
    (h : ∀ᵐ x ∂latticeHaar N L, OperatorSplit (T x) (a x)
      (Real.sqrt g.q0.b) (Real.sqrt g.q0.c) (Real.sqrt g.q0.d) (r x)) :
    Integrable (fun x => ‖T x‖ ^ p * Real.exp (-wilsonAction N L β x)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun x => ‖T x‖ ^ p) ≤
        (g.mainLp p + g.remOff p) ^ p / wilsonPartitionFunction N L β := by
  obtain ⟨hi, hA⟩ := operator_mainOff_le hp ha hr hm h
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  exact wilson_of_haar_moment hN hβ hp0 (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi hA

/-- At every β, use the quartic Haar decomposition to retain Z(4β) in
the estimate of the cubic Wilson moment of the very same operator. -/
theorem wilson_cubic_mainOff_le (β : ℝ)
    (ha : OneCycleInput (latticeHaar N L) 4 (sGross 4) g.q0.a g.q12.a g.q2.a g.qg.a a)
    (hr : OneCycleInput (latticeHaar N L) 4 (sGross 4) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) r)
    (hm : AEStronglyMeasurable (fun x => ‖T x‖) (latticeHaar N L))
    (h : ∀ᵐ x ∂latticeHaar N L, OperatorSplit (T x) (a x)
      (Real.sqrt g.q0.b) (Real.sqrt g.q0.c) (Real.sqrt g.q0.d) (r x)) :
    Integrable (fun x => ‖T x‖ ^ 3 * Real.exp (-wilsonAction N L β x)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun x => ‖T x‖ ^ 3) ≤
        (g.mainLp 4 + g.remOff 4) ^ 3 * wilsonPartitionFunction N L (4 * β) ^ (1 / (4 : ℝ)) /
          wilsonPartitionFunction N L β := by
  obtain ⟨hi, hA⟩ := operator_mainOff_le (Or.inr rfl) ha hr hm h
  exact wilson_cubic_of_haar_fourth β (Filter.Eventually.of_forall fun _ => norm_nonneg _) hm hi hA

/-- At every β and p = 3,4 one can instead decompose the operator
multiplied by exp(-S/p). This route keeps the entire tilt. It needs
one-cycle inputs for that new decomposition. -/
theorem wilson_weighted_mainOff_le (hp : p = 3 ∨ p = 4)
    (ha : OneCycleInput (latticeHaar N L) p (sGross p) g.q0.a g.q12.a g.q2.a g.qg.a a)
    (hr : OneCycleInput (latticeHaar N L) p (sGross p) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) r)
    (hm : AEStronglyMeasurable (fun x => ‖T x‖) (latticeHaar N L))
    (h : ∀ᵐ x ∂latticeHaar N L, OperatorSplit
      ((↑(Real.exp (-wilsonAction N L β x / p)) : 𝕜) • T x) (a x)
      (Real.sqrt g.q0.b) (Real.sqrt g.q0.c) (Real.sqrt g.q0.d) (r x)) :
    Integrable (fun x => ‖T x‖ ^ p * Real.exp (-wilsonAction N L β x)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun x => ‖T x‖ ^ p) ≤
        (g.mainLp p + g.remOff p) ^ p / wilsonPartitionFunction N L β := by
  let f := fun x => ‖T x‖
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hn : ∀ᵐ x ∂latticeHaar N L, 0 ≤ f x := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hw : ∀ᵐ x ∂latticeHaar N L, 0 ≤ wilsonWeighted β p f x :=
    hn.mono fun _ hx => mul_nonneg hx (Real.exp_pos _).le
  have hc := Real.continuous_exp.comp ((wilsonAction_continuous N L β).neg.div_const p)
  have hm' : AEStronglyMeasurable (wilsonWeighted β p f) (latticeHaar N L) :=
    hm.mul hc.aestronglyMeasurable
  refine (mainOff_le hp ha hr hw hm' ?_).elim (wilson_of_weighted_moment hp0 hn)
  filter_upwards [h, hr.nonneg] with x hx hrx
  have hbound := hx.opNorm_le hrx
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), mul_comm] at hbound
  exact hbound

end R35
