import Vendor.Whole.Dec31.GaugeUniverse.Field
import Vendor.Whole.Dec25.ColeyProblems.Statements

/-!
# The three components are the tree's `SU(2)` curvature

`RH.ColeyProblems.curv` is the curvature `∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` of a potential with values in `2 × 2` matrices, with which the tree states Yau's question on Yang–Mills fields. `strength` is that curvature in the basis
`−(i/2) τ` of `su(2)`.

* `gen_bracket`: `[T_{i+1}, T_{i+2}] = T_i`. `gen_su2`: skew-Hermitian, trace zero.
* **`curv_toMatrix`**: `curv (toMatrix A) = ∑ F^i T_i`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaugeUniverse

open Complex (I)
open RH.GravityLaw RH.ColeyProblems
open scoped Matrix

/-- The basis `−(i/2) τ` of `su(2)`. -/
def gen : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, -(I / 2); -(I / 2), 0], !![0, -(1 / 2); 1 / 2, 0], !![-(I / 2), 0; 0, I / 2]]

theorem gen_bracket (i : Fin 3) : gen (i + 1) * gen (i + 2) - gen (i + 2) * gen (i + 1) = gen i := by
  have h := Complex.I_sq
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [gen, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [h] <;> ring

theorem gen_su2 (i : Fin 3) : (gen i)ᴴ = -gen i ∧ (gen i).trace = 0 := by
  constructor
  · fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [gen, Matrix.conjTranspose_apply] <;> ring
  · fin_cases i <;> simp [gen, Matrix.trace_fin_two]

/-- The potential with values in `su(2)`. -/
def toMatrix (A : Triplet) : Potential := fun μ x => ∑ i, (A i μ x : ℂ) • gen i

theorem dMat_toMatrix {A : Triplet} {ν : Fin 4} {x : Coord 4} (h : ∀ i, DifferentiableAt ℝ (A i ν) x) (μ : Fin 4) :
    dMat μ (toMatrix A ν) x = ∑ i, ((coordPartial μ (A i ν) x : ℝ) : ℂ) • gen i := by
  ext a b
  have e : (fun y => toMatrix A ν y a b) = fun y => ∑ i, (A i ν y : ℂ) * gen i a b := by
    funext y; simp [toMatrix, Matrix.sum_apply]
  have d : ∀ i, HasFDerivAt (fun y => (A i ν y : ℂ) * gen i a b) ((Complex.ofRealCLM.comp (fderiv ℝ (A i ν) x)).smulRight (gen i a b)) x := fun i =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (h i).hasFDerivAt).mul_const' (gen i a b) |>.congr_fderiv (by ext v; simp [mul_comm])
  rw [dMat, Matrix.of_apply, e, (HasFDerivAt.fun_sum fun i _ => d i).fderiv]
  simp [Matrix.sum_apply, coordPartial]

/-- **The three components are the tree's curvature.** -/
theorem curv_toMatrix {A : Triplet} {x : Coord 4} (h : ∀ i μ, DifferentiableAt ℝ (A i μ) x) (μ ν : Fin 4) :
    curv (toMatrix A) μ ν x = ∑ i, (strength A i μ ν x : ℂ) • gen i := by
  have g0 := gen_bracket 0
  have g1 := gen_bracket 1
  have g2 := gen_bracket 2
  simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at g0 g1 g2
  rw [curv, dMat_toMatrix fun i => h i ν, dMat_toMatrix fun i => h i μ]
  have b : toMatrix A μ x * toMatrix A ν x - toMatrix A ν x * toMatrix A μ x = ∑ i, (cross (fun a => A a μ x) (fun a => A a ν x) i : ℂ) • gen i := by
    simp only [toMatrix, Fin.sum_univ_three, cross, Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    have : ∀ u v : Fin 3 → ℂ, (u 0 • gen 0 + u 1 • gen 1 + u 2 • gen 2) * (v 0 • gen 0 + v 1 • gen 1 + v 2 • gen 2) - (v 0 • gen 0 + v 1 • gen 1 + v 2 • gen 2) * (u 0 • gen 0 + u 1 • gen 1 + u 2 • gen 2) =
        (u 1 * v 2 - u 2 * v 1) • (gen 1 * gen 2 - gen 2 * gen 1) + (u 2 * v 0 - u 0 * v 2) • (gen 2 * gen 0 - gen 0 * gen 2) + (u 0 * v 1 - u 1 * v 0) • (gen 0 * gen 1 - gen 1 * gen 0) := fun u v => by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, sub_smul]
      module
    have k := this (fun a => (A a μ x : ℂ)) fun a => (A a ν x : ℂ)
    rw [g0, g1, g2] at k
    push_cast
    exact k
  rw [b, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [strength]; push_cast; rw [← sub_smul, ← add_smul]

theorem toMatrix_su2 (A : Triplet) (μ : Fin 4) (x : Coord 4) : (toMatrix A μ x)ᴴ = -toMatrix A μ x ∧ (toMatrix A μ x).trace = 0 := by
  constructor
  · rw [toMatrix, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_smul, (gen_su2 i).1, smul_neg]; simp
  · rw [toMatrix, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Matrix.trace_smul, (gen_su2 i).2, smul_zero]

end RH.GaugeUniverse
