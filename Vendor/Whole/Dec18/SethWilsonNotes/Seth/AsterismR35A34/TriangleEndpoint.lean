import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleLow
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFourth
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalFace

set_option autoImplicit false
-- PORT: his lakefile sets this option for every module; this library does not.
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35.Triangle

variable {β p : ℝ}

/-- The four-plus-three candidate for the rooted seven-edge Wilson triangle.
There are no external assumptions on projections, moments or spectral tails. -/
theorem operator_le (hβ : 0 < β) (hp : p = 3 ∨ p = 4) :
    Integrable (fun W => ‖T β W‖ ^ p) (sunHaar 2) ∧
    moment (sunHaar 2) p (fun W => ‖T β W‖) ≤
      (readings β p).mainLp p + (readings β p).remOff p := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  exact graph_operator_le hβ hp
    (offSupply hβ hp0 (off_fourth_half β) (off_fourth_one β))

variable {L : ℕ} [NeZero L] {μ ν : Fin 4}

/-- Probe the chord by a single plaquette of the 4D Wilson law. This
controls a scalar observable uniformly in L, without identifying the
seven independent tree-gauge edge weights with the 4D transfer operator. -/
theorem wilson_operator_le (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) :
    Integrable (fun U => ‖T β (plaquetteHolonomy U x μ ν)‖ ^ p *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
    wilsonExpectation 2 L β (fun U => ‖T β (plaquetteHolonomy U x μ ν)‖ ^ p) ≤
      Real.exp (6 * β) / Zβ (6 * β) *
        ((readings β p).mainLp p + (readings β p).remOff p) ^ p := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hf : Continuous (fun U => ‖T β (plaquetteHolonomy U x μ ν)‖ ^ p) :=
    ((continuous_norm_T β).comp (plaquetteHolonomy_continuous x μ ν)).rpow_const
      (fun _ => Or.inr hp0.le)
  refine ⟨integrable_config_of_continuous
    (hf.mul (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg)),
    wilson_link_upper hL hβ.le x μ hf (fun U => Real.rpow_nonneg (norm_nonneg _) p) ?_⟩
  intro U
  have h := link_moment_pow_le (f := fun W => ‖T β W‖) hp0 (fun _ => norm_nonneg _)
    (operator_le hβ hp).2
  simp only [plaquetteHolonomy_linkUpdate_base hL U x hμν]
  exact (integral_mul_right_eq_self (μ := sunHaar 2)
    (fun g => ‖T β g‖ ^ p) (plaqRest U x μ ν)).trans_le h

end R35.Triangle
