import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSource
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeOrientation
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.Patch

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3 R35.Cross YMCentre.Toy2D YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Spokes

local notation "G" => SUN 2

variable {L : ℕ}

def inner (β : ℝ) (x : LatticeSite L) (F : LatticeConfig 2 L → ℝ)
    (U : LatticeConfig 2 L) : ℝ :=
  ∫ g, source β x F U g * Patch.full.product β ∅ (z U x) g ∂vertexHaar

theorem spatial_weight (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (U : LatticeConfig 2 L) (g : V → G) :
    weight β (oct.image (incident x)) (refill U x g) =
      prefactor β * Patch.full.product β ∅ (z U x) g := by
  rw [weight_product, incident_card hL, prefactor, Patch.full_product,
    Finset.prod_image (incident_inj hL x)]
  exact congrArg (fun t => (Real.exp (-β) * Zβ β)^12 * t)
    (Finset.prod_congr rfl fun _ he => incident_D hL β U x g he)

variable [NeZero L]

theorem weight_refill (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (U : LatticeConfig 2 L) (g : V → G) :
    Real.exp (-wilsonAction 2 L β (refill U x g)) =
      prefactor β * weight β (outside x) U * weight β (mixed x) (refill U x g) *
        Patch.full.product β ∅ (z U x) g := by
  rw [three_weights, spatial_weight hL]
  ring

def reduced (β : ℝ) (x : LatticeSite L) (F : LatticeConfig 2 L → ℝ) : ℝ :=
  ∫ U, weight β (outside x) U * inner β x F U ∂(latticeHaar 2 L)

theorem average_refill (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (F : LatticeConfig 2 L → ℝ) (U : LatticeConfig 2 L) :
    (∫ g, F (refill U x g) * Real.exp (-wilsonAction 2 L β (refill U x g)) ∂vertexHaar)
    = prefactor β * (weight β (outside x) U * inner β x F U) := by
  rw [inner, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [weight_refill hL, source]
  ring

variable {F : LatticeConfig 2 L → ℝ}

theorem continuous_reduced (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hF : Continuous F) :
    Continuous (fun U => weight β (outside x) U * inner β x F U) := by
  have hp := (prefactor_pos β).ne'
  have he (U : LatticeConfig 2 L) : weight β (outside x) U * inner β x F U =
      (∫ g, F (refill U x g) * Real.exp (-wilsonAction 2 L β (refill U x g)) ∂vertexHaar) /
        prefactor β := by
    rw [average_refill hL, mul_div_cancel_left₀ _ hp]
  rw [funext he]
  exact (continuous_average x
    (hF.mul (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg))).div_const _

theorem integrable_reduced (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hF : Continuous F) :
    Integrable (fun U => weight β (outside x) U * inner β x F U) (latticeHaar 2 L) :=
  integrable_config_of_continuous (continuous_reduced hL β x hF)

/-- The full numerator with the twelve normalized spatial densities and
twelve incident temporal factors inside the same six-variable integral. -/
theorem numerator (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hF : Continuous F) :
    (∫ U, F U * Real.exp (-wilsonAction 2 L β U) ∂(latticeHaar 2 L)) =
      prefactor β * reduced β x F := by
  have hc : Continuous (fun U => F U * Real.exp (-wilsonAction 2 L β U)) :=
    hF.mul (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg)
  rw [integral_refill hL x hc]
  simp_rw [average_refill hL, integral_const_mul]
  rfl

theorem partition (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) :
    wilsonPartitionFunction 2 L β = prefactor β * reduced β x (fun _ => 1) := by
  simpa only [one_mul, wilsonPartitionFunction] using numerator hL β x
    (show Continuous (fun _ : LatticeConfig 2 L => (1:ℝ)) from continuous_const)

theorem reduced_pos (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) :
    0 < reduced β x (fun _ => 1) := by
  have hz := wilsonPartitionFunction_pos 2 L β
  rw [partition hL β x] at hz
  exact pos_of_mul_pos_right hz (prefactor_pos _).le

theorem expectation (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (hF : Continuous F) :
    wilsonExpectation 2 L β F = reduced β x F / reduced β x (fun _ => 1) := by
  rw [wilsonExpectation, numerator hL β x hF, partition hL β x,
    mul_div_mul_left _ _ (prefactor_pos β).ne']

end R35.Spokes
