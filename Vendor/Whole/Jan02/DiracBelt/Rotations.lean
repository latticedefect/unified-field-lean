import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The rotation matrix of four numbers, and every rotation is one (Shepperd)

From `SO3Lift.lean` of ym_gap, word for word, so that it can be used without the lattice theory round it: `rot`, **`rot_mul`**, `rot_orth`, `rot_det`, **`rot_eq_one_iff`** (the kernel is `±1`), `shepperd`, **`exists_rot`**. Used by `Cover.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracBelt

/-! ## 1. Rotation matrices of quaternion coordinates (from ym_gap's `SO3Lift.lean`) -/

/-- The adjoint matrix of `U = [[a, b], [−b̄, ā]]`, `a = a₁ + i a₂`, `b = b₁ + i b₂`, on the Pauli basis
(`conj_pauli`: `U σ_q U† = ∑_p rot_{pq} σ_p`). Homogeneous of degree two in `(a₁, a₂, b₁, b₂)`. -/
def rot (a1 a2 b1 b2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a1^2 - a2^2 - b1^2 + b2^2, 2*a1*a2 + 2*b1*b2, -2*a1*b1 + 2*a2*b2;
     -2*a1*a2 + 2*b1*b2, a1^2 - a2^2 + b1^2 - b2^2, 2*a2*b1 + 2*a1*b2;
     2*a1*b1 + 2*a2*b2, 2*a2*b1 - 2*a1*b2, a1^2 + a2^2 - b1^2 - b2^2]

/-- **`rot` is multiplicative**: the coordinates of `U V` (with `U = [[a, b], [−b̄, ā]]`, `V = [[c, d], [−d̄, c̄]]`,
`(UV)₀₀ = ac − b d̄`, `(UV)₀₁ = ad + b c̄`) rotate by the product. A polynomial identity. -/
theorem rot_mul (a1 a2 b1 b2 c1 c2 d1 d2 : ℝ) :
    rot (a1*c1 - a2*c2 - (b1*d1 + b2*d2)) (a1*c2 + a2*c1 - b2*d1 + b1*d2)
        (a1*d1 - a2*d2 + b1*c1 + b2*c2) (a1*d2 + a2*d1 + b2*c1 - b1*c2) =
      rot a1 a2 b1 b2 * rot c1 c2 d1 d2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The norm of the product of quaternion coordinates. -/
lemma norm_mul (a1 a2 b1 b2 c1 c2 d1 d2 : ℝ) :
    (a1*c1 - a2*c2 - (b1*d1 + b2*d2))^2 + (a1*c2 + a2*c1 - b2*d1 + b1*d2)^2 +
        (a1*d1 - a2*d2 + b1*c1 + b2*c2)^2 + (a1*d2 + a2*d1 + b2*c1 - b1*c2)^2 =
      (a1^2 + a2^2 + b1^2 + b2^2) * (c1^2 + c2^2 + d1^2 + d2^2) := by ring

theorem rot_mul_transpose (a1 a2 b1 b2 : ℝ) :
    rot a1 a2 b1 b2 * (rot a1 a2 b1 b2).transpose =
      ((a1^2 + a2^2 + b1^2 + b2^2)^2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_rot (a1 a2 b1 b2 : ℝ) : (rot a1 a2 b1 b2).det = (a1^2 + a2^2 + b1^2 + b2^2)^3 := by
  rw [Matrix.det_fin_three]; simp [rot]; ring

theorem trace_rot (a1 a2 b1 b2 : ℝ) : (rot a1 a2 b1 b2).trace = 3*a1^2 - a2^2 - b1^2 - b2^2 := by
  rw [Matrix.trace_fin_three]; simp [rot]; ring

/-- On unit coordinates `rot` is orthogonal. -/
lemma rot_orth {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) :
    rot a1 a2 b1 b2 * (rot a1 a2 b1 b2).transpose = 1 := by
  rw [rot_mul_transpose, h]; simp

/-- On unit coordinates `rot` has determinant one. -/
lemma rot_det {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) : (rot a1 a2 b1 b2).det = 1 := by
  rw [det_rot, h]; norm_num



/-- **The kernel on unit coordinates**: `rot q = 1` exactly at `q = (±1, 0, 0, 0)`. -/
theorem rot_eq_one_iff {a1 a2 b1 b2 : ℝ} (h : a1^2 + a2^2 + b1^2 + b2^2 = 1) :
    rot a1 a2 b1 b2 = 1 ↔ a2 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ (a1 = 1 ∨ a1 = -1) := by
  constructor
  · intro hr
    have e0 := congrFun (congrFun hr 0) 0
    have e1 := congrFun (congrFun hr 1) 1
    have e2 := congrFun (congrFun hr 2) 2
    simp [rot] at e0 e1 e2
    have ha : a1 * a1 = 1 := by nlinarith
    refine ⟨by nlinarith [sq_nonneg a2, sq_nonneg b1, sq_nonneg b2],
      by nlinarith [sq_nonneg a2, sq_nonneg b1, sq_nonneg b2],
      by nlinarith [sq_nonneg a2, sq_nonneg b1, sq_nonneg b2], mul_self_eq_one_iff.mp ha⟩
  · rintro ⟨rfl, rfl, rfl, h1 | h1⟩ <;> subst h1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot]

/-! ## Every rotation is a `rot` (Shepperd) -/

/-- **Shepperd's quaternion of a rotation, as ten polynomial identities.** For a real `3 × 3` matrix with
`R Rᵀ = Rᵀ R = 1` and `det R = 1` (written entrywise), the unnormalised quaternion
`q' = (1 + tr R, r₀₁ − r₁₀, r₂₀ − r₀₂, r₁₂ − r₂₁)` has `|q'|² = 4 (1 + tr R)` and `rot q' = 4 (1 + tr R) R`.
Each identity is an explicit combination of the thirteen relations (ideal-membership certificates computed with
Sage, `certificates_lean.sage`). -/
theorem shepperd (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℝ)
    (hA01 : r00*r10 + r01*r11 + r02*r12 = 0)
    (hA02 : r00*r20 + r01*r21 + r02*r22 = 0) (hA11 : r10*r10 + r11*r11 + r12*r12 = 1)
    (hA12 : r10*r20 + r11*r21 + r12*r22 = 0) (hA22 : r20*r20 + r21*r21 + r22*r22 = 1)
    (hB00 : r00*r00 + r10*r10 + r20*r20 = 1) (hB01 : r00*r01 + r10*r11 + r20*r21 = 0)
    (hB02 : r00*r02 + r10*r12 + r20*r22 = 0) (hB11 : r01*r01 + r11*r11 + r21*r21 = 1)
    (hB12 : r01*r02 + r11*r12 + r21*r22 = 0) (hB22 : r02*r02 + r12*r12 + r22*r22 = 1)
    (hdet : r00*r11*r22 - r00*r12*r21 - r01*r10*r22 + r01*r12*r20 + r02*r10*r21 - r02*r11*r20 = 1) :
    ((1 + r00 + r11 + r22)^2 + (r01 - r10)^2 + (r20 - r02)^2 + (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22)) ∧
    ((1 + r00 + r11 + r22)^2 - (r01 - r10)^2 - (r20 - r02)^2 + (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22) * r00) ∧
    (2*(1 + r00 + r11 + r22)*(r01 - r10) + 2*(r20 - r02)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r01) ∧
    (-2*(1 + r00 + r11 + r22)*(r20 - r02) + 2*(r01 - r10)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r02) ∧
    (-2*(1 + r00 + r11 + r22)*(r01 - r10) + 2*(r20 - r02)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r10) ∧
    ((1 + r00 + r11 + r22)^2 - (r01 - r10)^2 + (r20 - r02)^2 - (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22) * r11) ∧
    (2*(r01 - r10)*(r20 - r02) + 2*(1 + r00 + r11 + r22)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r12) ∧
    (2*(1 + r00 + r11 + r22)*(r20 - r02) + 2*(r01 - r10)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r20) ∧
    (2*(r01 - r10)*(r20 - r02) - 2*(1 + r00 + r11 + r22)*(r12 - r21) = 4 * (1 + r00 + r11 + r22) * r21) ∧
    ((1 + r00 + r11 + r22)^2 + (r01 - r10)^2 - (r20 - r02)^2 - (r12 - r21)^2 = 4 * (1 + r00 + r11 + r22) * r22) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (2*r12*r20*r22 - 2*r12*r20) * hA01 + (2*r20*r22^2 + 2*r11*r20 - 2*r10*r21 - 2*r20*r22 - 2*r20) * hA02 + (-2*r02*r20*r22 + 2*r02*r20) * hA11 + (-2*r01*r20 + 2*r00*r21) * hA12 + (-2*r02*r20*r22 + 2*r01*r10 - 2*r00*r11 + 2*r02*r20 + 2*r00) * hA22 + (2*r02*r20*r22 - 2*r02*r20 + 1) * hB00 + (2*r02*r21*r22 - 2*r01*r22^2 - 2*r02*r21 + 2*r01*r22) * hB01 + (-2*r02*r21^2 - 2*r00*r20*r22 + 2*r01*r21*r22 + 2*r00*r20) * hB02 + (2*r00*r22^2 - 2*r00*r22 + 1) * hB11 + (2*r02*r20*r21 - 4*r00*r21*r22 + 2*r00*r21) * hB12 + (-2*r01*r20*r21 + 2*r00*r21^2 + 1) * hB22 + (2*r12*r21 - 2*r11*r22 + 2*r11 + 2*r22) * hdet
  · linear_combination (2*r12*r20*r22 + 2*r12*r20) * hA01 + (2*r20*r22^2 - 2*r11*r20 + 2*r10*r21 + 2*r20*r22 - 2*r20) * hA02 + (-2*r02*r20*r22 - 2*r02*r20 + 2) * hA11 + (2*r01*r20 - 2*r00*r21) * hA12 + (-2*r02*r20*r22 - 2*r01*r10 + 2*r00*r11 - 2*r02*r20 + 2*r00 + 2) * hA22 + (2*r02*r20*r22 + 2*r02*r20 - 3) * hB00 + (2*r02*r21*r22 - 2*r01*r22^2 + 2*r02*r21 - 2*r01*r22) * hB01 + (-2*r02*r21^2 - 2*r00*r20*r22 + 2*r01*r21*r22 - 2*r00*r20) * hB02 + (2*r00*r22^2 + 2*r00*r22 - 1) * hB11 + (2*r02*r20*r21 - 4*r00*r21*r22 - 2*r00*r21) * hB12 + (-2*r01*r20*r21 + 2*r00*r21^2 - 1) * hB22 + (2*r12*r21 - 2*r11*r22 - 2*r11 - 2*r22) * hdet
  · linear_combination (-2*r11 - 2) * hA01 + (2*r01*r11*r20 + 2*r10*r11*r20 + 2*r02*r12*r20 - 2*r01*r10*r21 - 2*r10^2*r21 - 2*r02*r10*r22 - 2*r21) * hA02 + (2*r01) * hA11 + (-2*r01^2*r20 - 2*r02^2*r20 - 2*r01*r10*r20 + 2*r00*r01*r21 + 2*r00*r10*r21 + 2*r00*r02*r22 + 2*r20) * hA12 + (2*r01^2*r10 + 2*r02^2*r10 + 2*r01*r10^2 - 2*r00*r01*r11 - 2*r00*r10*r11 - 2*r00*r02*r12 + 2*r01 - 2*r10) * hA22 + (-2*r11 - 2) * hB01 + (2*r02*r20*r21 - 2*r01*r20*r22 - 2*r12) * hB02 + (2*r10) * hB11 + (-2*r02*r20^2 + 2*r00*r20*r22 + 2*r02) * hB12 + (2*r01*r20^2 - 2*r00*r20*r21 - 2*r01 + 2*r10) * hB22 + (-2*r12*r20 - 2*r02*r21 + 2*r01*r22 + 2*r10*r22) * hdet
  · linear_combination (-2*r02*r12*r20 - 2*r12*r20^2) * hA01 + (2*r10*r12*r20 - 2*r10^2*r22 - 2*r02*r20*r22 - 2*r20^2*r22 - 2*r00 - 2) * hA02 + (2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA11 + (-2*r02*r10*r20 + 2*r00*r10*r22) * hA12 + (2*r02*r10^2 - 2*r00*r10*r12 + 2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA22 + (-2*r02^2*r20 - 2*r02*r20^2 + 2*r02 + 2*r20) * hB00 + (-2*r02^2*r21 - 2*r02*r20*r21 + 2*r01*r02*r22 + 2*r01*r20*r22) * hB01 + (2*r00*r02*r20 + 2*r00*r20^2 + 2*r01*r02*r21 - 2*r01^2*r22 - 2*r00 - 2) * hB02 + (-2*r00*r02*r22 - 2*r00*r20*r22 + 2*r20) * hB11 + (-2*r01*r02*r20 + 2*r00*r02*r21 + 2*r00*r20*r21 + 2*r00*r01*r22) * hB12 + (2*r01^2*r20 - 2*r00*r01*r21 + 2*r20) * hB22 + (2*r02*r11 - 2*r01*r12 + 2*r11*r20 - 2*r10*r21) * hdet
  · linear_combination (-2*r11 - 2) * hA01 + (2*r01*r11*r20 + 2*r10*r11*r20 + 2*r02*r12*r20 - 2*r01*r10*r21 - 2*r10^2*r21 - 2*r02*r10*r22 - 2*r21) * hA02 + (2*r01) * hA11 + (-2*r01^2*r20 - 2*r02^2*r20 - 2*r01*r10*r20 + 2*r00*r01*r21 + 2*r00*r10*r21 + 2*r00*r02*r22 + 2*r20) * hA12 + (2*r01^2*r10 + 2*r02^2*r10 + 2*r01*r10^2 - 2*r00*r01*r11 - 2*r00*r10*r11 - 2*r00*r02*r12 + 2*r01 - 2*r10) * hA22 + (-2*r11 - 2) * hB01 + (2*r02*r20*r21 - 2*r01*r20*r22 - 2*r12) * hB02 + (2*r10) * hB11 + (-2*r02*r20^2 + 2*r00*r20*r22 + 2*r02) * hB12 + (2*r01*r20^2 - 2*r00*r20*r21 - 2*r01 + 2*r10) * hB22 + (-2*r12*r20 - 2*r02*r21 + 2*r01*r22 + 2*r10*r22) * hdet
  · linear_combination (-2*r12*r20*r22 - 2*r12*r20) * hA01 + (-2*r20*r22^2 - 2*r11*r20 + 2*r10*r21 - 2*r20*r22 + 2*r20) * hA02 + (2*r02*r20*r22 + 2*r02*r20 - 2) * hA11 + (2*r01*r20 - 2*r00*r21) * hA12 + (2*r02*r20*r22 - 2*r01*r10 + 2*r00*r11 + 2*r02*r20 - 2*r00) * hA22 + (-2*r02*r20*r22 - 2*r02*r20 + 1) * hB00 + (-2*r02*r21*r22 + 2*r01*r22^2 - 2*r02*r21 + 2*r01*r22) * hB01 + (2*r02*r21^2 + 2*r00*r20*r22 - 2*r01*r21*r22 + 2*r00*r20) * hB02 + (-2*r00*r22^2 - 2*r00*r22 - 1) * hB11 + (-2*r02*r20*r21 + 4*r00*r21*r22 + 2*r00*r21) * hB12 + (2*r01*r20*r21 - 2*r00*r21^2 + 1) * hB22 + (-2*r12*r21 + 2*r11*r22 + 2*r11 - 2*r22) * hdet
  · linear_combination (-2*r12*r20 + 2*r10*r22) * hA02 + (2*r02*r20 - 2*r00*r22 - 2) * hA12 + (-2*r02*r10 + 2*r00*r12) * hA22 + (-2*r02*r21 + 2*r01*r22) * hB02 + (2*r02*r20 - 2*r00*r22 - 2) * hB12 + (-2*r01*r20 + 2*r00*r21) * hB22 + (2*r12 + 2*r21) * hdet
  · linear_combination (-2*r02*r12*r20 - 2*r12*r20^2) * hA01 + (2*r10*r12*r20 - 2*r10^2*r22 - 2*r02*r20*r22 - 2*r20^2*r22 - 2*r00 - 2) * hA02 + (2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA11 + (-2*r02*r10*r20 + 2*r00*r10*r22) * hA12 + (2*r02*r10^2 - 2*r00*r10*r12 + 2*r02^2*r20 + 2*r02*r20^2 - 2*r20) * hA22 + (-2*r02^2*r20 - 2*r02*r20^2 + 2*r02 + 2*r20) * hB00 + (-2*r02^2*r21 - 2*r02*r20*r21 + 2*r01*r02*r22 + 2*r01*r20*r22) * hB01 + (2*r00*r02*r20 + 2*r00*r20^2 + 2*r01*r02*r21 - 2*r01^2*r22 - 2*r00 - 2) * hB02 + (-2*r00*r02*r22 - 2*r00*r20*r22 + 2*r20) * hB11 + (-2*r01*r02*r20 + 2*r00*r02*r21 + 2*r00*r20*r21 + 2*r00*r01*r22) * hB12 + (2*r01^2*r20 - 2*r00*r01*r21 + 2*r20) * hB22 + (2*r02*r11 - 2*r01*r12 + 2*r11*r20 - 2*r10*r21) * hdet
  · linear_combination (-2*r12*r20 + 2*r10*r22) * hA02 + (2*r02*r20 - 2*r00*r22 - 2) * hA12 + (-2*r02*r10 + 2*r00*r12) * hA22 + (-2*r02*r21 + 2*r01*r22) * hB02 + (2*r02*r20 - 2*r00*r22 - 2) * hB12 + (-2*r01*r20 + 2*r00*r21) * hB22 + (2*r12 + 2*r21) * hdet
  · linear_combination (-2*r12*r20*r22 + 2*r12*r20) * hA01 + (-2*r20*r22^2 + 2*r11*r20 - 2*r10*r21 + 2*r20*r22 + 2*r20) * hA02 + (2*r02*r20*r22 - 2*r02*r20) * hA11 + (-2*r01*r20 + 2*r00*r21) * hA12 + (2*r02*r20*r22 + 2*r01*r10 - 2*r00*r11 - 2*r02*r20 - 2*r00 - 2) * hA22 + (-2*r02*r20*r22 + 2*r02*r20 + 1) * hB00 + (-2*r02*r21*r22 + 2*r01*r22^2 + 2*r02*r21 - 2*r01*r22) * hB01 + (2*r02*r21^2 + 2*r00*r20*r22 - 2*r01*r21*r22 - 2*r00*r20) * hB02 + (-2*r00*r22^2 + 2*r00*r22 + 1) * hB11 + (-2*r02*r20*r21 + 4*r00*r21*r22 - 2*r00*r21) * hB12 + (2*r01*r20*r21 - 2*r00*r21^2 - 1) * hB22 + (-2*r12*r21 + 2*r11*r22 - 2*r11 + 2*r22) * hdet

/-- The entrywise relations of a rotation. -/
lemma rel_of {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1) (i j : Fin 3) :
    R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = if i = j then 1 else 0 := by
  have := congrFun (congrFun hR i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this

lemma rel_of' {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.transpose * R = 1) (i j : Fin 3) :
    R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hR i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this

/-- **A rotation with `1 + tr R > 0` is `rot` of unit coordinates**: `q = q' / (2 √(1 + tr R))`. -/
theorem exists_rot_of_trace (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * R.transpose = 1) (hdet : R.det = 1)
    (ht : 0 < 1 + R.trace) :
    ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
  have hR' : R.transpose * R = 1 := mul_eq_one_comm.mp hR
  rw [Matrix.det_fin_three] at hdet
  rw [Matrix.trace_fin_three] at ht
  obtain ⟨hn, h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    shepperd (R 0 0) (R 0 1) (R 0 2) (R 1 0) (R 1 1) (R 1 2) (R 2 0) (R 2 1) (R 2 2)
      (by simpa using rel_of hR 0 1) (by simpa using rel_of hR 0 2) (by simpa using rel_of hR 1 1)
      (by simpa using rel_of hR 1 2) (by simpa using rel_of hR 2 2) (by simpa using rel_of' hR' 0 0)
      (by simpa using rel_of' hR' 0 1) (by simpa using rel_of' hR' 0 2) (by simpa using rel_of' hR' 1 1)
      (by simpa using rel_of' hR' 1 2) (by simpa using rel_of' hR' 2 2) hdet
  have ht' : 0 < 1 + R 0 0 + R 1 1 + R 2 2 := by linarith
  have hs := Real.sq_sqrt ht'.le
  have hs0 := Real.sqrt_pos.mpr ht'
  set c := 1 / (2 * Real.sqrt (1 + R 0 0 + R 1 1 + R 2 2)) with hc_def
  have hc : c ^ 2 * (4 * (1 + R 0 0 + R 1 1 + R 2 2)) = 1 := by
    rw [hc_def, div_pow, mul_pow, hs]; field_simp; ring
  refine ⟨c * (1 + R 0 0 + R 1 1 + R 2 2), c * (R 0 1 - R 1 0), c * (R 2 0 - R 0 2), c * (R 1 2 - R 2 1),
    ?_, ?_⟩
  · linear_combination c ^ 2 * hn + hc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
    · linear_combination c ^ 2 * h00 + R 0 0 * hc
    · linear_combination c ^ 2 * h01 + R 0 1 * hc
    · linear_combination c ^ 2 * h02 + R 0 2 * hc
    · linear_combination c ^ 2 * h10 + R 1 0 * hc
    · linear_combination c ^ 2 * h11 + R 1 1 * hc
    · linear_combination c ^ 2 * h12 + R 1 2 * hc
    · linear_combination c ^ 2 * h20 + R 2 0 * hc
    · linear_combination c ^ 2 * h21 + R 2 1 * hc
    · linear_combination c ^ 2 * h22 + R 2 2 * hc

/-- Right multiplication by `rot e` of a unit `e` with `rot e * rot e = 1` reduces the general case. -/
lemma exists_rot_of_mul (R : Matrix (Fin 3) (Fin 3) ℝ) (c1 c2 d1 d2 : ℝ)
    (hc : c1^2 + c2^2 + d1^2 + d2^2 = 1) (hsq : rot c1 c2 d1 d2 * rot c1 c2 d1 d2 = 1)
    (h : ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R * rot c1 c2 d1 d2) :
    ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
  obtain ⟨a1, a2, b1, b2, ha, hr⟩ := h
  refine ⟨a1*c1 - a2*c2 - (b1*d1 + b2*d2), a1*c2 + a2*c1 - b2*d1 + b1*d2, a1*d1 - a2*d2 + b1*c1 + b2*c2,
    a1*d2 + a2*d1 + b2*c1 - b1*c2, ?_, ?_⟩
  · rw [norm_mul, ha, hc, one_mul]
  · rw [rot_mul, hr, Matrix.mul_assoc, hsq, Matrix.mul_one]

/-- **Every rotation is `rot` of unit coordinates** (`SU(2) → SO(3)` is onto). One of `1 + tr R`,
`1 + tr (R diag(1,−1,−1))`, `1 + tr (R diag(−1,1,−1))`, `1 + tr (R diag(−1,−1,1))` is positive (they sum to `4`). -/
theorem exists_rot (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * R.transpose = 1) (hdet : R.det = 1) :
    ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
  have key : ∀ c1 c2 d1 d2 : ℝ, c1^2 + c2^2 + d1^2 + d2^2 = 1 → rot c1 c2 d1 d2 * rot c1 c2 d1 d2 = 1 →
      0 < 1 + (R * rot c1 c2 d1 d2).trace →
      ∃ a1 a2 b1 b2 : ℝ, a1^2 + a2^2 + b1^2 + b2^2 = 1 ∧ rot a1 a2 b1 b2 = R := by
    intro c1 c2 d1 d2 hc hsq ht
    refine exists_rot_of_mul R c1 c2 d1 d2 hc hsq (exists_rot_of_trace _ ?_ ?_ ht)
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rot c1 c2 d1 d2), rot_orth hc,
        Matrix.one_mul, hR]
    · rw [Matrix.det_mul, hdet, rot_det hc, one_mul]
  have sq : ∀ c1 c2 d1 d2 : ℝ, (c1 = 0 ∨ c1 = 1) → (c2 = 0 ∨ c2 = 1) → (d1 = 0 ∨ d1 = 1) → (d2 = 0 ∨ d2 = 1) →
      c1 + c2 + d1 + d2 = 1 → rot c1 c2 d1 d2 * rot c1 c2 d1 d2 = 1 := by
    intro c1 c2 d1 d2 h1 h2 h3 h4 hs
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      rcases h4 with rfl | rfl <;> norm_num at hs <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three])
  have t1 : (R * rot 1 0 0 0).trace = R 0 0 + R 1 1 + R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]
  have t2 : (R * rot 0 0 0 1).trace = R 0 0 - R 1 1 - R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
  have t3 : (R * rot 0 0 1 0).trace = -R 0 0 + R 1 1 - R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
  have t4 : (R * rot 0 1 0 0).trace = -R 0 0 - R 1 1 + R 2 2 := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
  by_cases h1 : 0 < 1 + (R * rot 1 0 0 0).trace
  · exact key 1 0 0 0 (by norm_num) (sq 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) h1
  by_cases h2 : 0 < 1 + (R * rot 0 0 0 1).trace
  · exact key 0 0 0 1 (by norm_num) (sq 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) h2
  by_cases h3 : 0 < 1 + (R * rot 0 0 1 0).trace
  · exact key 0 0 1 0 (by norm_num) (sq 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) h3
  · refine key 0 1 0 0 (by norm_num) (sq 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) ?_
    rw [t1] at h1; rw [t2] at h2; rw [t3] at h3; rw [t4]
    linarith


end RH.DiracBelt
