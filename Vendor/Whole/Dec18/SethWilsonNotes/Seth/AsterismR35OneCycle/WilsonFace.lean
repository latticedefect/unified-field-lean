import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Gibbs
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonPlaquette
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkBetaZero

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35

variable {L : ℕ} {β p : ℝ} {μ ν : Fin 4}

/-- A Haar-normalized Wilson face evaluated on the actual four directed links.
The magnitude subtracts its spin-zero term before taking the absolute value. -/
noncomputable def wilsonFaceMagnitude (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4)
    (U : LatticeConfig 2 L) : ℝ :=
  |plaqWeight β (plaquetteHolonomy U x μ ν) / Zβ β - 1|

theorem continuous_wilsonFaceMagnitude (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) :
    Continuous (wilsonFaceMagnitude β x μ ν) :=
  ((((continuous_plaqWeight β).comp (plaquetteHolonomy_continuous x μ ν)).div_const
    (Zβ β)).sub continuous_const).abs

variable [NeZero L]

/-- The independent-link integral is the one-group integral for L ≥ 2. -/
theorem wilson_face_haar_lp1c (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) :
    Integrable (fun U => wilsonFaceMagnitude β x μ ν U ^ p) (latticeHaar 2 L) ∧
      (∫ U, wilsonFaceMagnitude β x μ ν U ^ p ∂(latticeHaar 2 L)) ^ (1 / p) ≤
        wilsonLp1c β p := by
  have hp0 : 0 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  let g := fun V => |plaqWeight β V / Zβ β - 1| ^ p
  have hg : Continuous g :=
    (((continuous_plaqWeight β).div_const _).sub continuous_const).abs.rpow_const
      (fun _ => Or.inr hp0)
  refine ⟨integrable_config_of_continuous (hg.comp (plaquetteHolonomy_continuous x μ ν)), ?_⟩
  change (∫ U, g (plaquetteHolonomy U x μ ν) ∂(latticeHaar 2 L)) ^ (1 / p) ≤ _
  rw [integral_plaquette hL g hg x hμν]
  exact (wilson_plaquette_lp1c hβ hp).2

/-- Under the full Wilson law at the same coupling, Hölder pays the fourth-root
partition function at 4β divided by the partition function at β. -/
theorem wilson_face_cubic (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) :
    Integrable (fun U => wilsonFaceMagnitude β x μ ν U ^ 3 *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun U => wilsonFaceMagnitude β x μ ν U ^ 3) ≤
        wilsonLp1c β 4 ^ 3 * wilsonPartitionFunction 2 L (4 * β) ^ (1 / (4 : ℝ)) /
          wilsonPartitionFunction 2 L β := by
  obtain ⟨hi, hb⟩ := wilson_face_haar_lp1c hL hβ (Or.inr rfl) x hμν
  exact wilson_cubic_of_haar_fourth β (ae_of_all _ fun _ => abs_nonneg _)
    (continuous_wilsonFaceMagnitude β x μ ν).aestronglyMeasurable hi hb

end R35
