import Mathlib
import Vendor.FLT.Definitions.Def_ModularForm_HeckeOperator

namespace T1
open ModularForm UpperHalfPlane SlashInvariantForm Polynomial
open scoped MatrixGroups ModularForm
theorem one_mem_strictPeriods {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ) :
    (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, hT, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T,
      Matrix.GeneralLinearGroup.upperRightHom]
end T1

namespace T2
open UpperHalfPlane
open scoped MatrixGroups ModularForm
namespace ModularCurve
namespace QexpN
open Matrix.SpecialLinearGroup ModularForm

theorem det_eq (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

def conjSL {p : ℕ} (g : SL(2, ℤ)) (e : ℤ) (he : g 1 0 = p * e) : SL(2, ℤ) :=
  ⟨!![g 0 0, p * g 0 1; e, g 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination det_eq g + g 0 1 * he⟩

theorem heckeDiagMatrix_mul_mapGL {p : ℕ} (hp : p ≠ 0) (g : SL(2, ℤ)) (e : ℤ)
    (he : g 1 0 = p * e) :
    heckeDiagMatrix p * mapGL ℝ g = mapGL ℝ (conjSL g e he) * heckeDiagMatrix p := by
  ext i j
  simp only [Units.val_mul, mapGL_coe_matrix, map_apply_coe]
  fin_cases i <;> fin_cases j <;>
    simp [hp, conjSL, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first
    | (have := congrArg (Int.cast : ℤ → ℝ) he; push_cast at this ⊢; linear_combination this)
    | (have := congrArg (Int.cast : ℤ → ℝ) he; push_cast at this ⊢; linear_combination -this)
    | ring1
end QexpN
end ModularCurve
end T2
