import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProbe
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalTransfer

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {L : ℕ} [NeZero L] {β α p : ℝ} {P : Pattern} {b : ℕ → ℝ}

/-- Take the combined pth power under the original 4D Wilson law. Both
the numerator and the partition function use the same action. -/
theorem wilson_mass_le (Z : C(LatticeConfig 2 L × X × Y, E → G))
    (hp : 0 ≤ p) (h : Bounded β α P b) :
    Integrable (fun U => mass μ ν β α p P Z U * Real.exp (-wilsonAction 2 L β U))
      (latticeHaar 2 L) ∧
    wilsonExpectation 2 L β (mass μ ν β α p P Z) ≤ budget P p b := by
  let w := fun U => Real.exp (-wilsonAction 2 L β U)
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi := integrable_config_of_continuous ((continuous_mass μ ν β α P Z hp).mul hw)
  refine ⟨hi, (div_le_iff₀ (wilsonPartitionFunction_pos 2 L β)).mpr ?_⟩
  change (∫ U, mass μ ν β α p P Z U * w U ∂(latticeHaar 2 L)) ≤
    budget P p b * ∫ U, w U ∂(latticeHaar 2 L)
  rw [← integral_const_mul]
  exact integral_mono hi ((integrable_config_of_continuous hw).const_mul _)
    (fun U => mul_le_mul_of_nonneg_right (mass_le μ ν Z hp h U) (Real.exp_pos _).le)

theorem wilson_mass_nonneg (β α p : ℝ) (P : Pattern)
    (Z : C(LatticeConfig 2 L × X × Y, E → G)) :
    0 ≤ wilsonExpectation 2 L β (mass μ ν β α p P Z) :=
  div_nonneg (integral_nonneg fun U => mul_nonneg (mass_nonneg μ ν β α p P Z U)
    (Real.exp_pos _).le) (wilsonPartitionFunction_pos 2 L β).le

theorem wilson_moment_le (Z : C(LatticeConfig 2 L × X × Y, E → G))
    (hp : 0 < p) (h : Bounded β α P b) :
    (wilsonExpectation 2 L β (mass μ ν β α p P Z)) ^ (1 / p) ≤
      (budget P p b) ^ (1 / p) :=
  Real.rpow_le_rpow (wilson_mass_nonneg μ ν β α p P Z)
    (wilson_mass_le μ ν Z hp.le h).2 (by positivity)

/-- One actual plaquette per edge, with arbitrary continuous left and right
boundary multipliers. Repeated plaquettes and shared links are permitted. -/
def plaquettes (x : E → LatticeSite L) (i j : E → Fin 4)
    (a d : C(X × Y, E → G)) : C(LatticeConfig 2 L × X × Y, E → G) :=
  ⟨fun t e => a t.2 e * plaquetteHolonomy t.1 (x e) (i e) (j e) * d t.2 e,
    continuous_pi fun e => ((((continuous_apply e).comp (a.continuous.comp continuous_snd)).mul
      ((plaquetteHolonomy_continuous (x e) (i e) (j e)).comp continuous_fst))).mul
        ((continuous_apply e).comp (d.continuous.comp continuous_snd))⟩

theorem wilson_plaquettes_le (x : E → LatticeSite L) (i j : E → Fin 4)
    (a d : C(X × Y, E → G)) (hp : 0 < p) (h : Bounded β α P b) :
    (wilsonExpectation 2 L β (mass μ ν β α p P (plaquettes x i j a d))) ^ (1 / p) ≤
      (budget P p b) ^ (1 / p) :=
  wilson_moment_le μ ν (plaquettes x i j a d) hp h

end R35.Cross
