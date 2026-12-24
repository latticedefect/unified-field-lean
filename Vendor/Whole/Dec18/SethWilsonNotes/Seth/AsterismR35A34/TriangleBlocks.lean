import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleKernel

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

def bCell (β : ℝ) (k : ℕ) (W I O : G) : ℝ :=
  projected β k false true W I O - projected β k false false W I O

def cCell (β : ℝ) (k : ℕ) (W I O : G) : ℝ :=
  projected β k true false W I O - projected β k false false W I O

def dCell (β : ℝ) (k : ℕ) (W I O : G) : ℝ :=
  F β k W I O - projected β k true false W I O - bCell β k W I O

/-- A single collection of squared norms. Only the constant corner at k = 0 is removed. -/
def mass (β : ℝ) (k : ℕ) : Quad :=
  ⟨if k = 0 then 0 else energy (projected β k false false),
    energy (bCell β k), energy (cCell β k), energy (dCell β k)⟩

theorem projected_zero_const (β : ℝ) (i o : Bool) (W I O : G) :
    projected β 0 i o W I O = projected β 0 i o 1 I O := by
  simp only [projected, coeff, phi, chiK_zero]

theorem energy_nn (f : G → G → G → ℝ) : 0 ≤ energy f :=
  integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem mass_nonneg (β : ℝ) (k : ℕ) : (mass β k).Nonneg := by
  refine ⟨?_, energy_nn _, energy_nn _, energy_nn _⟩
  simp only [mass]
  split
  · exact le_rfl
  · exact energy_nn _

theorem mass_zero (β : ℝ) : (mass β 0).a = 0 := by simp [mass]

theorem continuous_bCell (β : ℝ) (k : ℕ) :
    Continuous (fun z : G × G × G => bCell β k z.1 z.2.1 z.2.2) :=
  (continuous_projected β k false true).sub (continuous_projected β k false false)

theorem continuous_cCell (β : ℝ) (k : ℕ) :
    Continuous (fun z : G × G × G => cCell β k z.1 z.2.1 z.2.2) :=
  (continuous_projected β k true false).sub (continuous_projected β k false false)

theorem continuous_dCell (β : ℝ) (k : ℕ) :
    Continuous (fun z : G × G × G => dCell β k z.1 z.2.1 z.2.2) :=
  ((continuous_projected β k true true).sub (continuous_projected β k true false)).sub
    (continuous_bCell β k)

theorem energy_at_one {f : G → G → G → ℝ} (h : ∀ W I O, f W I O = f 1 I O) (W : G) :
    (∫ I, ∫ O, f W I O ^ 2 ∂H ∂H) = energy f := by
  simp only [energy, h, integral_const, probReal_univ, one_smul]

theorem b_zero_energy (β : ℝ) (W : G) :
    (∫ I, ∫ O, bCell β 0 W I O ^ 2 ∂H ∂H) = (mass β 0).b := by
  apply energy_at_one (f := bCell β 0) _ W
  intro w i o
  simp only [bCell, projected_zero_const β _ _ w]

theorem c_zero_energy (β : ℝ) (W : G) :
    (∫ I, ∫ O, cCell β 0 W I O ^ 2 ∂H ∂H) = (mass β 0).c := by
  apply energy_at_one (f := cCell β 0) _ W
  intro w i o
  simp only [cCell, projected_zero_const β _ _ w]

theorem d_zero_energy (β : ℝ) (W : G) :
    (∫ I, ∫ O, dCell β 0 W I O ^ 2 ∂H ∂H) = (mass β 0).d := by
  apply energy_at_one (f := dCell β 0) _ W
  intro w i o
  simp only [dCell, F, bCell, projected_zero_const β _ _ w]

end

end R35.Triangle
