import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCharacter
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFubini

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "A" => (G × G)
local notation "B" => (G × G × G)
local notation "mA" => (Measure.prod H H)
local notation "mB" => (Measure.prod H mA)

private theorem chord_int (β : ℝ) (k : ℕ) (u v x y : G) :
    (∫ W, phi β k (x * W * y⁻¹) * phi β k ((u*x) * W * (v*y)⁻¹) ∂H) =
      J β k (u * v⁻¹) := by
  let f := fun t => phi β k t * phi β k ((v⁻¹ * u) * t)
  have he (W : G) : phi β k (x * W * y⁻¹) * phi β k ((u*x) * W * (v*y)⁻¹) =
      f (x * W * y⁻¹) := by
    have h : (u*x)*W*(v*y)⁻¹ = u*(x*W*y⁻¹)*v⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    rw [h, phi_mul_comm β k _ v⁻¹, ← mul_assoc v⁻¹]
  simp_rw [he]
  rw [integral_mul_left_eq_self (μ := H) (fun W => f (W * y⁻¹)) x,
    integral_mul_right_eq_self (μ := H) f y⁻¹, J_mul_comm, ← J_inv, J, inv_inv]

private theorem wing_int (β : ℝ) (i : Bool) (v y : G) :
    (∫ I, wing β i (I * y⁻¹) * wing β i (I * (v*y)⁻¹) ∂H) = wingFactor β i v := by
  simp only [mul_inv_rev, ← mul_assoc]
  exact integral_mul_right_eq_self (μ := H)
    (fun t => wing β i t * wing β i (t * v⁻¹)) y⁻¹

def sample (β : ℝ) (k : ℕ) (i o : Bool) (a : A) (b : B) : ℝ :=
  D β a.1 * D β a.2 * phi β k (a.1 * b.1 * a.2⁻¹) *
    wing β i (b.2.1 * a.2⁻¹) * wing β o (b.2.2 * a.1⁻¹)

theorem sample_cont (β : ℝ) (k : ℕ) (i o : Bool) :
    Continuous (Function.uncurry (sample β k i o)) := by
  unfold Function.uncurry sample
  exact continuous_sample β (continuous_phi β k) i o continuous_fst.fst continuous_fst.snd
    continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd

private theorem split_integral (c : ℝ) (f g h : G → ℝ) :
    (∫ W, ∫ I, ∫ O, c * f W * g I * h O ∂H ∂H ∂H) =
      c * (∫ W, f W ∂H) * (∫ I, g I ∂H) * (∫ O, h O ∂H) := by
  simp only [integral_const_mul, integral_mul_const]

/-- Contract the three independent labels W, I, O, retaining the two vertex
pairs. The chord carries the relative group value u*v⁻¹ in this order. -/
theorem contract_labels (β : ℝ) (k : ℕ) (i o : Bool) (p a : A) :
    (∫ b, sample β k i o a b * sample β k i o (p*a) b ∂mB) =
      (D β a.1 * D β (p.1*a.1)) * (D β a.2 * D β (p.2*a.2)) *
      J β k (p.1 * p.2⁻¹) * wingFactor β i p.2 * wingFactor β o p.1 := by
  have hc (z : A) : Continuous (sample β k i o z) := by
    unfold sample
    exact continuous_sample β (continuous_phi β k) i o continuous_const continuous_const
      continuous_fst continuous_snd.fst continuous_snd.snd
  rw [triple_int (fun b => sample β k i o a b * sample β k i o (p*a) b) ((hc a).mul (hc (p*a)))]
  let c := (D β a.1 * D β (p.1*a.1)) * (D β a.2 * D β (p.2*a.2))
  let f := fun W => phi β k (a.1 * W * a.2⁻¹) * phi β k ((p.1*a.1) * W * (p.2*a.2)⁻¹)
  let g := fun I => wing β i (I * a.2⁻¹) * wing β i (I * (p.2*a.2)⁻¹)
  let h := fun O => wing β o (O * a.1⁻¹) * wing β o (O * (p.1*a.1)⁻¹)
  have he (W I O : G) : sample β k i o a (W,I,O) * sample β k i o (p*a) (W,I,O) =
      c * f W * g I * h O := by
    simp only [sample, c, f, g, h, Prod.fst_mul, Prod.snd_mul]
    ring
  simp_rw [he]
  rw [split_integral]
  unfold c f g h
  rw [chord_int, wing_int, wing_int]

/-- The other two edges are the root spokes, with their exact autocorrelations. -/
theorem contract_vertices (β : ℝ) (k : ℕ) (i o : Bool) (p : A) :
    (∫ a, ∫ b, sample β k i o a b * sample β k i o (p*a) b ∂mB ∂mA) =
      K β p.1 * K β p.2 * J β k (p.1 * p.2⁻¹) * wingFactor β i p.2 * wingFactor β o p.1 := by
  simp_rw [contract_labels, integral_mul_const]
  rw [integral_prod_mul (fun x => D β x * D β (p.1*x)) (fun y => D β y * D β (p.2*y)),
    ← K_inv β p.1, ← K_inv β p.2, K, K, inv_inv, inv_inv]

end

end R35.Triangle
