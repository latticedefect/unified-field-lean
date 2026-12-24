import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossNormalized
-- PORT: `wilsonAction_updateLink_split` is in its own module here.
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.FourDStapleSplit

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Next

variable {L : ℕ} [NeZero L]
local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "Ω" => LatticeConfig 2 L

def physicalMean (β : ℝ) (U : Ω) (x : LatticeSite L) (ρ : Fin 4) (V : G) : ℝ :=
  mean V (fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)))

theorem physical_weight (hL : 2 ≤ L) (β : ℝ) (U : Ω) (x : LatticeSite L)
    (ρ : Fin 4) (g : G) :
    Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) =
      Real.exp (-linkRestAction L β U x ρ - 6 * β) * tilt β (staple U x ρ) g := by
  rw [wilsonAction_updateLink_split hL, tilt, ← Real.exp_add]
  congr 1
  simp_rw [halfReTr, coe_mul_SUN]
  rw [← Finset.sum_div]
  ring

theorem physicalMean_eq (hL : 2 ≤ L) (β : ℝ) (U : Ω) (x : LatticeSite L)
    (ρ : Fin 4) (V : G) :
    physicalMean β U x ρ V = mean V (tilt β (staple U x ρ)) := by
  let C := Real.exp (-linkRestAction L β U x ρ - 6 * β)
  let w := tilt β (staple U x ρ)
  have hw : (fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))) =
      (fun g => C * w g) := funext (physical_weight hL β U x ρ)
  have hm : moment V (fun g => C * w g) = C * moment V w := by
    unfold moment
    simp_rw [mul_left_comm (halfReTr _) C, integral_const_mul]
  have hz : mass (fun g => C * w g) = C * mass w := integral_const_mul C w
  rw [physicalMean, hw, mean, hm, hz, mul_div_mul_left _ _ (show C ≠ 0 from (Real.exp_pos _).ne')]
  rfl

theorem physicalMean_continuous_dir (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) {V : Ω → G} (hv : Continuous V) :
    Continuous (fun U => physicalMean β U x ρ (V U)) := by
  let w := fun (U : Ω) (g : G) => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
  let f := fun (U : Ω) (g : G) => halfReTr (g * V U) * w U g
  have hu : Continuous (fun p : Ω × G => updateLink p.1 x ρ p.2) :=
    continuous_fst.update x (((continuous_apply x).comp continuous_fst).update ρ continuous_snd)
  have hw : Continuous (Function.uncurry w) :=
    Real.continuous_exp.comp ((wilsonAction_continuous 2 L β).comp hu).neg
  have hf : Continuous (Function.uncurry f) :=
    (continuous_halfReTr.comp (continuous_snd.mul (hv.comp continuous_fst))).mul hw
  have hZ : Continuous (fun U => ∫ g, w U g ∂H) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := H) hw isCompact_univ)
  have hM : Continuous (fun U => ∫ g, f U g ∂H) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := H) hf isCompact_univ)
  exact hM.div hZ fun U => (R35.Loss.normalizer_pos hL β U x ρ).ne'

theorem physicalMean_continuous (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) (V : G) : Continuous (fun U => physicalMean β U x ρ V) :=
  physicalMean_continuous_dir hL β x ρ (V := fun _ => V) continuous_const

end R35.Next
