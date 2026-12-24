import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSpectrum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCornerInput
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Triangle

variable {β p : ℝ}

/-- The four-plus-three split, with the three main bounds read directly
from the spin-zero graph and the same two moving functions at every p. -/
theorem graph_split (hβ : 0 < β) (p : ℝ) (W : SUN 2) :
    OperatorSplit (T β W) (corner β W)
      (Real.sqrt (readings β p).q0.b) (Real.sqrt (readings β p).q0.c)
      (Real.sqrt (readings β p).q0.d) (remainder β W) := by
  rw [q0_eq hβ]
  exact T_split β W

def graphCorner (hβ : 0 < β) (hp : 0 < p) :
    OneCycleInput (sunHaar 2) p (sGross p) (readings β p).q0.a
      (readings β p).q12.a (readings β p).q2.a (readings β p).qg.a (corner β) := by
  have hs := corner_series hβ p
  dsimp only at hs
  rw [q0_eq hβ, mass_zero, sub_zero, q12_eq hβ, q2_eq hβ] at hs
  rw [q0_eq hβ, mass_zero, q12_eq hβ, q2_eq hβ]
  exact cornerSupply hβ hp hs

/-- The original third candidate on the rooted Wilson triangle. The only
external input here is the one-cycle estimate for its off-corner remainder. -/
theorem graph_operator_le (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (hr : OneCycleInput (sunHaar 2) p (sGross p) 0
      (readings β p).q12.off (readings β p).q2.off
      ((readings β p).qg.off - (readings β p).q0.off) (remainder β)) :
    Integrable (fun W => ‖T β W‖ ^ p) (sunHaar 2) ∧
    moment (sunHaar 2) p (fun W => ‖T β W‖) ≤
      (readings β p).mainLp p + (readings β p).remOff p := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  exact operator_mainOff_le (g := readings β p) (T := T β) hp (graphCorner hβ hp0)
    hr (continuous_norm_T β).aestronglyMeasurable (ae_of_all _ (graph_split hβ p))

end R35.Triangle
