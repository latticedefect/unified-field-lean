import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphReadings
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OffBlock
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OneCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Probability

set_option autoImplicit false

open MeasureTheory

namespace R35

noncomputable section

def GraphReadings.aLp (g : GraphReadings) (p : ℝ) : ℝ :=
  lp1c p (sGross p) g.q0.a g.q12.a g.q2.a g.qg.a

def GraphReadings.mainLp (g : GraphReadings) (p : ℝ) : ℝ :=
  let b := Real.sqrt g.q0.b
  let c := Real.sqrt g.q0.c
  let d := Real.sqrt g.q0.d
  Real.sqrt (profile (block 0 b c d) (min b c) (g.aLp p ^ 2))

/-- The entire clamped spin-zero tuple outside the first position is
subtracted once, before `lp1c` forms its clamped high-spin remainder. -/
def GraphReadings.remOff (g : GraphReadings) (p : ℝ) : ℝ :=
  lp1c p (sGross p) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : ℝ} {g : GraphReadings} {a r f : Ω → ℝ}

/-- The third candidate in 46B, under the two separate one-cycle inputs.
The target is any nonnegative measurable magnitude below this pointwise
block envelope. Its moment is proved finite. -/
theorem mainOff_le (hp : p = 3 ∨ p = 4)
    (ha : OneCycleInput μ p (sGross p) g.q0.a g.q12.a g.q2.a g.qg.a a)
    (hr : OneCycleInput μ p (sGross p) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) r)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hm : AEStronglyMeasurable f μ)
    (h : ∀ᵐ ω ∂μ, f ω ≤ block (a ω) (Real.sqrt g.q0.b) (Real.sqrt g.q0.c)
      (Real.sqrt g.q0.d) + r ω) :
    Integrable (fun ω => f ω ^ p) μ ∧ moment μ p f ≤ g.mainLp p + g.remOff p := by
  let b := Real.sqrt g.q0.b
  let c := Real.sqrt g.q0.c
  let d := Real.sqrt g.q0.d
  let B := fun ω => block (a ω) b c d
  have hp2 : 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hnB : ∀ᵐ ω ∂μ, 0 ≤ B ω := Filter.Eventually.of_forall fun _ => block_nonneg _ _ _ _
  obtain ⟨ia, hA⟩ := oneCycle_le ha hp
  obtain ⟨ir, hR⟩ := oneCycle_le hr hp
  obtain ⟨iB, hB⟩ := block_integral_lp_le μ a b c d p ha.nonneg ia
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hp2
  have hma : 0 ≤ moment μ p a := Real.rpow_nonneg
    (integral_nonneg_of_ae (ha.nonneg.mono fun _ hω => Real.rpow_nonneg hω _)) _
  have hmain : moment μ p B ≤ g.mainLp p :=
    hB.trans (envelope_mono (block 0 b c d) (min b c) hma (hma.trans hA) hA)
  obtain ⟨iBr, hBr⟩ := moment_add_le (by linarith : 1 ≤ p) hnB hr.nonneg iB ir
  obtain ⟨if', hf⟩ := moment_mono (by linarith : 0 < p) hn hm h iBr
  exact ⟨if', hf.trans (hBr.trans (add_le_add hmain hR))⟩

variable {𝕜 E F U V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]

/-- The target is the operator norm on the actual direct sums. Only the
norm of the whole operator needs a separate measurability hypothesis. -/
theorem operator_mainOff_le {T : Ω → WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)}
    (hp : p = 3 ∨ p = 4)
    (ha : OneCycleInput μ p (sGross p) g.q0.a g.q12.a g.q2.a g.qg.a a)
    (hr : OneCycleInput μ p (sGross p) 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) r)
    (hm : AEStronglyMeasurable (fun ω => ‖T ω‖) μ)
    (h : ∀ᵐ ω ∂μ, OperatorSplit (T ω) (a ω) (Real.sqrt g.q0.b)
      (Real.sqrt g.q0.c) (Real.sqrt g.q0.d) (r ω)) :
    Integrable (fun ω => ‖T ω‖ ^ p) μ ∧
      moment μ p (fun ω => ‖T ω‖) ≤ g.mainLp p + g.remOff p := by
  refine mainOff_le hp ha hr (Filter.Eventually.of_forall fun _ => norm_nonneg _) hm ?_
  filter_upwards [h, hr.nonneg] with ω hω hrω
  exact hω.opNorm_le hrω

end

end R35
