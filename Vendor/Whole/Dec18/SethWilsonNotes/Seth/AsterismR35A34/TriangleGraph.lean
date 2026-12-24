import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleKernel

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- The marked chord of the doubled graph before its energy weight. -/
def J (β : ℝ) (k : ℕ) (z : G) : ℝ := ∫ t, phi β k t * phi β k (z⁻¹ * t) ∂H

def wingFactor (β : ℝ) (i : Bool) (z : G) : ℝ :=
  ∫ t, wing β i t * wing β i (t * z⁻¹) ∂H

theorem wingFactor_true (β : ℝ) (z : G) :
    wingFactor β true z = ∫ t, K β t * K β (t * z⁻¹) ∂H := rfl

theorem wingFactor_false (β : ℝ) (z : G) : wingFactor β false z = 1 := by
  simp [wingFactor, wing]

/-- Rooted seven-edge A34 triangle graph at vertex 4. The chord is (1,3).
The active wings attach at vertex 3 for in, and vertex 1 for out. -/
def graph (β : ℝ) (k : ℕ) (i o : Bool) : ℝ :=
  ∫ x, ∫ y, K β x * K β y * J β k (x * y⁻¹) *
    wingFactor β i y * wingFactor β o x ∂H ∂H

def raw (β : ℝ) (k : ℕ) : GraphSlice :=
  ⟨graph β k true true, graph β k false false, graph β k true false, graph β k false true⟩

theorem K_inv (β : ℝ) (z : G) : K β z⁻¹ = K β z := by
  unfold K
  rw [inv_inv, ← integral_mul_left_eq_self (μ := H)
    (fun x => D β x * D β (z⁻¹ * x)) z]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [inv_mul_cancel_left, mul_comm])

theorem J_inv (β : ℝ) (k : ℕ) (z : G) : J β k z⁻¹ = J β k z := by
  unfold J
  rw [inv_inv, ← integral_mul_left_eq_self (μ := H)
    (fun x => phi β k x * phi β k (z⁻¹ * x)) z]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [inv_mul_cancel_left, mul_comm])

theorem chi_mul_comm (k : ℕ) (x y : G) : chiK k (x * y) = chiK k (y * x) := by
  simpa only [← mul_assoc, mul_inv_cancel_right] using chiK_conj k x (y * x)

theorem phi_mul_comm (β : ℝ) (k : ℕ) (x y : G) :
    phi β k (x * y) = phi β k (y * x) := by
  unfold phi
  rw [chi_mul_comm]

end

end R35.Triangle
