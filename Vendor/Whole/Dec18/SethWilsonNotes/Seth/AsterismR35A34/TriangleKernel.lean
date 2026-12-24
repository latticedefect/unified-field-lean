import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonFace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphReadings

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- Normalized single-edge Wilson density and its correlation. -/
def D (β : ℝ) (x : G) : ℝ := plaqWeight β x / Zβ β

def K (β : ℝ) (z : G) : ℝ := ∫ x, D β x * D β (z⁻¹ * x) ∂H

def phi (β : ℝ) (k : ℕ) (x : G) : ℝ := wilsonMode β k * chiK k x

def wing (β : ℝ) (i : Bool) (z : G) : ℝ := if i then K β z else 1

/-- The chord is (1,3), with vertex 4 fixed. A retained private vertex contributes
one two-edge kernel. I belongs to vertex 0 and O belongs to vertex 2. -/
def coeff (β : ℝ) (f : G → ℝ) (i o : Bool) (W I O : G) : ℝ :=
  ∫ x, ∫ y, D β x * D β y * f (x * W * y⁻¹) *
    wing β i (I * y⁻¹) * wing β o (O * x⁻¹) ∂H ∂H

def projected (β : ℝ) (k : ℕ) (i o : Bool) : G → G → G → ℝ := coeff β (phi β k) i o

def F (β : ℝ) (k : ℕ) : G → G → G → ℝ := projected β k true true

def full (β : ℝ) : G → G → G → ℝ := coeff β (D β) true true

def energy (f : G → G → G → ℝ) : ℝ := ∫ W, ∫ I, ∫ O, f W I O ^ 2 ∂H ∂H ∂H

theorem normalized_D (β : ℝ) : (∫ x, D β x ∂H) = 1 := by
  unfold D
  rw [integral_div]
  exact div_self (Zβ_pos β).ne'

theorem continuous_D (β : ℝ) : Continuous (D β) :=
  (continuous_plaqWeight β).div_const _

theorem continuous_phi (β : ℝ) (k : ℕ) : Continuous (phi β k) :=
  continuous_const.mul (continuous_chiK k)

theorem continuous_H {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → G → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y, f x y ∂H := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := H) h isCompact_univ)

theorem swap_H {f : G → G → ℝ} (h : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ∂H ∂H) = ∫ y, ∫ x, f x y ∂H ∂H :=
  integral_integral_swap (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem continuous_K (β : ℝ) : Continuous (K β) := by
  unfold K
  apply continuous_H
  exact ((continuous_D β).comp continuous_snd).mul
    ((continuous_D β).comp (continuous_fst.inv.mul continuous_snd))

theorem continuous_wing (β : ℝ) (i : Bool) : Continuous (wing β i) := by
  cases i
  · exact continuous_const
  · exact continuous_K β

theorem continuous_sample {X : Type*} [TopologicalSpace X] (β : ℝ)
    {f : G → ℝ} (hf : Continuous f) (i o : Bool) {x y W I O : X → G}
    (hx : Continuous x) (hy : Continuous y) (hw : Continuous W)
    (hi : Continuous I) (ho : Continuous O) :
    Continuous (fun z => D β (x z) * D β (y z) * f (x z * W z * (y z)⁻¹) *
      wing β i (I z * (y z)⁻¹) * wing β o (O z * (x z)⁻¹)) :=
  ((((continuous_D β).comp hx).mul ((continuous_D β).comp hy)).mul
    (hf.comp ((hx.mul hw).mul hy.inv)) |>.mul
    ((continuous_wing β i).comp (hi.mul hy.inv))).mul
    ((continuous_wing β o).comp (ho.mul hx.inv))

theorem continuous_coeff (β : ℝ) {f : G → ℝ} (hf : Continuous f) (i o : Bool) :
    Continuous (fun z : G × G × G => coeff β f i o z.1 z.2.1 z.2.2) := by
  unfold coeff
  apply continuous_H
  unfold Function.uncurry
  apply continuous_H
  unfold Function.uncurry
  exact continuous_sample β hf i o continuous_fst.snd continuous_snd
    continuous_fst.fst.fst continuous_fst.fst.snd.fst continuous_fst.fst.snd.snd

theorem continuous_projected (β : ℝ) (k : ℕ) (i o : Bool) :
    Continuous (fun z : G × G × G => projected β k i o z.1 z.2.1 z.2.2) :=
  continuous_coeff β (continuous_phi β k) i o

theorem continuous_F (β : ℝ) (k : ℕ) (W : G) :
    Continuous (fun z : G × G => F β k W z.1 z.2) := by
    have hu : Continuous (fun z : G × G => (W,z)) := continuous_const.prodMk continuous_id
    have hv := (continuous_projected β k true true).comp hu
    simpa only [Function.comp_def, F] using hv

theorem continuous_full (β : ℝ) (W : G) :
    Continuous (fun z : G × G => full β W z.1 z.2) := by
    have hu : Continuous (fun z : G × G => (W,z)) := continuous_const.prodMk continuous_id
    have hv := (continuous_coeff β (continuous_D β) true true).comp hu
    simpa only [Function.comp_def, full] using hv

end

end R35.Triangle
