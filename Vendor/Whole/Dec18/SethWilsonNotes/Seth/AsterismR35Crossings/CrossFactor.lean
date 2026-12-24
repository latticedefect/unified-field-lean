import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLabels

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

/-- One copy of a selected edge. The exponent multiplies the entire
nonconstant part of the Wilson density before doubling. -/
def edge (β α : ℝ) (P : Pattern) (z : E → G) (g : V → G) (e : E) : ℝ :=
  α ^ P.labels e * (Triangle.D β (g (left e) * z e * (g (right e))⁻¹) - 1)

/-- All ordinary edges, the selected crossings, and no other factors. -/
def product (β α : ℝ) (P : Pattern) (S : Finset E) (z : E → G) (g : V → G) : ℝ :=
  (∏ e ∈ P.ordinary, (1 + edge β α P z g e)) * ∏ e ∈ S, edge β α P z g e

def EdgeControl (β α δ : ℝ) : Prop :=
  ∀ a : ℤ, a = -1 ∨ a = 0 ∨ a = 1 → ∀ g : G, |α ^ a * (Triangle.D β g - 1)| ≤ δ

def ceiling (δ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then (1 + δ)^12 - 1 else (1 + δ)^12 * δ^n

def fac (n : ℕ) : ℝ := (Real.sqrt 2)⁻¹ ^ n

def budget (P : Pattern) (p : ℝ) (b : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.masks, (fac S.card * b S.card) ^ p

abbrev vertexHaar := Measure.pi (fun _ : V => sunHaar 2)

/-- Subtract the vacuum on the empty selection only. -/
def kernel (β α : ℝ) (P : Pattern) (S : Finset E) (z : E → G) : ℝ :=
  (∫ g, product β α P S z g ∂vertexHaar) - (if S = ∅ then 1 else 0)

def Bounded (β α : ℝ) (P : Pattern) (b : ℕ → ℝ) : Prop :=
  ∀ S ∈ P.masks, ∀ z, |kernel β α P S z| ≤ b S.card

theorem continuous_edge (β α : ℝ) (P : Pattern) (e : E) :
    Continuous (fun t : (E → G) × (V → G) => edge β α P t.1 t.2 e) :=
  continuous_const.mul (((Triangle.continuous_D β).comp
    (((continuous_apply (left e)).comp continuous_snd |>.mul
      ((continuous_apply e).comp continuous_fst)).mul
        ((continuous_apply (right e)).comp continuous_snd).inv)).sub continuous_const)

theorem continuous_product (β α : ℝ) (P : Pattern) (S : Finset E) :
    Continuous (Function.uncurry (product β α P S)) := by
  unfold Function.uncurry product
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun e _ => continuous_const.add (continuous_edge β α P e))
  · exact continuous_finsetProd _ (fun e _ => continuous_edge β α P e)

theorem continuous_kernel (β α : ℝ) (P : Pattern) (S : Finset E) :
    Continuous (kernel β α P S) := by
  unfold kernel
  apply Continuous.sub _ continuous_const
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := vertexHaar)
      (continuous_product β α P S) isCompact_univ)

end R35.Cross
