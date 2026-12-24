import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWDeficit

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open StatementsV3 YMCentre.Compactified YMCentre.StrongCoupling
open YMCentre.Toy2D (cartan_zero_zero cartan_zero_one cartan_one_zero cartan_one_one)
noncomputable section
namespace R35.Twist

def diagU (t : ℝ) : SUN 2 := cartan t

def rot : SUN 2 := ⟨quatMat 0 (-1), quatMat_mem (by simp)⟩

theorem diagU_add (x y : ℝ) : diagU (x+y) = diagU x * diagU y := by
  unfold diagU
  apply sun2_ext_col
  · rw [coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_two, cartan_zero_one, zero_mul, add_zero]
    simp only [cartan_zero_zero, ← Complex.exp_ofReal_mul_I, Complex.ofReal_add, add_mul,
      Complex.exp_add]
  · rw [coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_two, cartan_one_zero,
      cartan_one_zero, cartan_one_zero, zero_mul, mul_zero, add_zero]

theorem diagU_zero : diagU 0 = 1 := by
  apply sun2_ext_col <;> rw [coe_one_SUN] <;> simp [diagU, cartan]

theorem diagU_pi : diagU Real.pi = negI := by
  unfold diagU
  apply sun2_ext_col
  · rw [cartan_zero_zero]
    simp [negI]
  · rw [cartan_one_zero]
    simp [negI]

theorem diagU_cos (t : ℝ) : halfReTr (diagU t) = Real.cos t :=
  YMCentre.Toy2D.halfReTr_cartan t

theorem rot_marker :
    rot * (negI * diagU (Real.pi/2)) * rot⁻¹ = diagU (Real.pi/2) := by
  rw [mul_inv_eq_iff_eq_mul]
  unfold diagU
  apply sun2_ext_col
  · simp only [coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_two]
    rw [cartan_one_zero, cartan_zero_one, cartan_zero_zero]
    simp [negI, rot, quatMat]
  · simp only [coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_two]
    rw [cartan_one_zero, cartan_one_one, cartan_zero_zero]
    simp [negI, rot, quatMat]

end R35.Twist
