import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Twist

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

def phase (x : SUN 2) : ℝ :=
  Real.arccos ((Matrix.trace (x : Mat₂)).re / 2)

private def entries (x : SUN 2) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin 2 => (x : Mat₂) p.1 p.2)

private theorem entries_inner (x y : SUN 2) :
    ⟪entries x, entries y⟫ = (Matrix.trace ((y * x⁻¹ : SUN 2) : Mat₂)).re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, coe_mul_SUN, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem entries_norm (x : SUN 2) : ‖entries x‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg (entries x)), ← real_inner_self_eq_norm_sq,
    entries_inner, mul_inv_cancel, coe_one_SUN, Matrix.trace_one]
  norm_num

private theorem entries_angle (x y : SUN 2) :
    angle (entries x) (entries y) = phase (y * x⁻¹) := by
  rw [angle, phase, entries_inner, entries_norm, entries_norm,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem phase_mul (x y : SUN 2) : phase (x*y) ≤ phase x + phase y := by
  have h := angle_le_angle_add_angle (entries 1) (entries y) (entries (x*y))
  rw [entries_angle, entries_angle, entries_angle, inv_one, mul_one, mul_one,
    mul_inv_cancel_right, add_comm] at h
  exact h

theorem phase_conj (x y : SUN 2) : phase (x*y*x⁻¹) = phase y := by
  unfold phase
  rw [trace_conj_SUN]

theorem phase_inv (x : SUN 2) : phase x⁻¹ = phase x := by
  have h := angle_comm (entries x) (entries 1)
  rw [entries_angle, entries_angle, one_mul, inv_one, mul_one] at h
  exact h

theorem phase_one : phase 1 = 0 := by
  rw [phase, coe_one_SUN, Matrix.trace_one]
  norm_num

theorem cos_phase (x : SUN 2) :
    Real.cos (phase x) = (Matrix.trace (x : Mat₂)).re / 2 := by
  have h := cos_angle (entries 1) (entries x)
  rw [entries_angle, entries_inner, inv_one, mul_one, entries_norm, entries_norm,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h

theorem trace_ext_one (x : SUN 2) (hx : (Matrix.trace (x : Mat₂)).re / 2 = 1) :
    x = 1 := by
  have he : ‖entries 1 - entries x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, entries_norm, entries_norm, entries_inner, inv_one, mul_one,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have h := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  apply Subtype.ext
  ext i j
  exact congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (i,j)) h.symm

end R35.Twist
