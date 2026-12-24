import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleResidual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOffBound

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Triangle

variable {β p : ℝ}

/-- Feed the joint remainder to the one-cycle estimate. The two low moments
concern the actual projected modes, with all higher modes paid from the graph. -/
def offSupply (hβ : 0 < β) (hp : 0 < p)
    (h4 : (∫ W, modeSquare β 1 W ^ 2 ∂(sunHaar 2)) ≤ 2 * (mass β 1).off ^ 2)
    (h4' : (∫ W, modeSquare β 2 W ^ 2 ∂(sunHaar 2)) ≤ 11/3 * (mass β 2).off ^ 2) :
    OneCycleInput (sunHaar 2) p (sGross p) 0
      (readings β p).q12.off (readings β p).q2.off
      ((readings β p).qg.off - (readings β p).q0.off) (remainder β) := by
  have hs := off_series hβ p
  dsimp only at hs
  rw [q12_eq hβ, q2_eq hβ] at hs
  rw [q12_eq hβ, q2_eq hβ]
  refine {
    v0_nonneg := le_rfl
    v12_nonneg := (mass_nonneg β 1).off
    v2_nonneg := (mass_nonneg β 2).off
    low := fun W => ‖offVector β 1 W‖
    spin := fun W => ‖offVector β 2 W‖
    tail := fun _ => Real.sqrt ((readings β p).qg.off - (readings β p).q0.off -
      Real.exp (3/2 * sGross p) * (mass β 1).off -
      Real.exp (4 * sGross p) * (mass β 2).off)
    low_moments := ?_
    spin_moments := offVector_even β 2 (11/3) h4'
    tail_data := polyConstantTail hp (fun n => (mass_nonneg β (n+3)).off) hs (by linarith)
    nonneg := ae_of_all _ fun _ => Real.sqrt_nonneg _
    meas := (continuous_remainder β).aestronglyMeasurable
    dom := ae_of_all _ (residual_bound hβ p (off_bound β)) }
  simpa using offVector_even β 1 2 h4

end R35.Triangle
