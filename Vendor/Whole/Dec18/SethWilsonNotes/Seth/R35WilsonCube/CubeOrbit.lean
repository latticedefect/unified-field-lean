import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardIdentity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeAlgebra

set_option autoImplicit false

open StatementsV3 R35.Ward

noncomputable section
namespace R35.Cube

variable {L : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L

def weight (U : Ω) : ℝ := Real.exp (-wilsonAction 2 L β U)

theorem weight_pos (U : Ω) : 0 < weight β U := Real.exp_pos _

theorem weight_cont : Continuous (weight (L := L) β) :=
  Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg

variable (g : LatticeConfig 2 L)

/-- For g³ = 1 these are the three cyclic positions, counting
multiplicity even when g is the identity. -/
def P (F : Ω → ℝ) (U : Ω) : ℝ :=
  mean (weight β U) (weight β (g * U)) (weight β (g⁻¹ * U)) (F U) (F (g * U)) (F (g⁻¹ * U))

def denom (U : Ω) : ℝ :=
  D (weight β U) (weight β (g * U)) (weight β (g⁻¹ * U))

def phi (F : Ω → ℝ) (U : Ω) : ℝ := (3 * F U - K β g F U) / denom β g U

theorem denom_pos (U : Ω) : 0 < denom β g U :=
  D_pos (weight_pos β _) (weight_pos β _) (weight_pos β _)

omit [NeZero L] in
private theorem tr_cont (h : Ω) : Continuous (fun U : Ω => h * U) :=
  continuous_const.mul continuous_id

theorem denom_cont : Continuous (denom β g) := by
  have a := weight_cont (L := L) β
  have b := a.comp (tr_cont g)
  have c := a.comp (tr_cont g⁻¹)
  have hp (U V : Ω) : 0 < weight β U + weight β V := add_pos (weight_pos β U) (weight_pos β V)
  exact continuous_const.add ((((continuous_const.mul a).mul b).mul c).div
    (((a.add b).mul (b.add c)).mul (c.add a)) (fun _ =>
      (mul_pos (mul_pos (hp _ _) (hp _ _)) (hp _ _)).ne'))

theorem phi_cont {F : Ω → ℝ} (hf : Continuous F) : Continuous (phi β g F) :=
  ((continuous_const.mul hf).sub (K_cont β g hf)).div (denom_cont β g)
    (fun U => (denom_pos β g U).ne')

theorem P_cont {F : Ω → ℝ} (hf : Continuous F) : Continuous (P β g F) := by
  have a := weight_cont (L := L) β
  have b := a.comp (tr_cont g)
  have c := a.comp (tr_cont g⁻¹)
  exact (((a.mul hf).add (b.mul (hf.comp (tr_cont g)))).add
    (c.mul (hf.comp (tr_cont g⁻¹)))).div ((a.add b).add c) (fun _ =>
      (add_pos (add_pos (weight_pos β _) (weight_pos β _)) (weight_pos β _)).ne')

omit [NeZero L] in
private theorem turn (hg : g ^ 3 = 1) : g * g = g⁻¹ := by
  have he : g * g * g = 1 := by rw [← pow_two, ← pow_succ]; exact hg
  rw [← one_mul g⁻¹, ← he, mul_assoc (g * g), mul_inv_cancel, mul_one]

theorem P_invariant (F : Ω → ℝ) (hg : g ^ 3 = 1) (U : Ω) :
    P β g F (g * U) = P β g F U := by
  simp only [P, ← mul_assoc, turn g hg, inv_mul_cancel, one_mul]
  exact mean_cycle _ _ _ _ _ _

private theorem K_step (F : Ω → ℝ) (U : Ω) :
    K β g F U = step (weight β U) (weight β (g * U)) (weight β (g⁻¹ * U))
      (F U) (F (g * U)) (F (g⁻¹ * U)) := rfl

private theorem phi_trial (F : Ω → ℝ) (U : Ω) :
    phi β g F U = trial (weight β U) (weight β (g * U)) (weight β (g⁻¹ * U))
      (F U) (F (g * U)) (F (g⁻¹ * U)) := rfl

/-- Exact solution of the Ward equation on one Wilson orbit. -/
theorem orbit_K (F : Ω → ℝ) (hg : g ^ 3 = 1) (U : Ω) :
    K β g (phi β g F) U = F U - P β g F U := by
  have hi : g⁻¹ * g⁻¹ = g := by rw [← mul_inv_rev, turn g hg, inv_inv]
  rw [K_step]
  simp only [phi_trial, ← mul_assoc, turn g hg, hi, inv_mul_cancel, mul_inv_cancel, one_mul]
  exact recover (weight_pos β U) (weight_pos β (g * U)) (weight_pos β (g⁻¹ * U))
    (F U) (F (g * U)) (F (g⁻¹ * U))

end R35.Cube
