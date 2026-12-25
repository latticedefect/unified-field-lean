import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.BoostWick
import Vendor.Whole.Dec22.QuaternionRung.Hurwitz
import Vendor.Whole.Dec22.HartnollAdelic.ShtukaOneClass

/-!
# A Kneser step of the Hurwitz order is a quaternionic Hecke matrix of level `p²`

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".
Found by a sweep of the whole tree (one Opus agent, briefed with the tree's hits; its statements were compiled outside
the tree and are checked here in the build).

`RH.QuaternionRung` has the quaternion half space `ℍ⁵` with its Hermitian matrices `mkH α β q`, the form `delta`, the
matrices `upper`, `lower`, `diag2`, and the Hecke set `Hk O n` of matrices over an order `O` with `delta (S Sᴴ) = n`.
`RH.D16Rung.nbrIso` is the map of a Kneser step on `V ⊕ U`. Here `V = ℍ[ℚ]` with the Hurwitz trace form
`RH.BilliardBound.hurTr`.

* `hermU`, `delta_hermU`: a vector `(q, a, b)` of `ℍ ⊕ U` is the Hermitian matrix `mkH (−a) b q`, and `delta` is minus
  half the form of `ℍ ⊕ U`.
* `herm_shearE`, `herm_shearF`, `herm_boostU`: the shears are conjugation by `upper` and `lower`, the boost by `c` is
  conjugation by `diag2 1 c`, up to the scalar `c`.
* `stepM`, **`herm_nbrIso`**: the map of a step at `p` is conjugation by the matrix
  `stepM p v y = upper (v/p) · diag2 1 p · lower (−ȳ)`, up to the scalar `p`.
* **`stepM_eq`**: that matrix is `[[1 − v ȳ, v], [−p ȳ, p]]`: the `v/p` cancels and every entry is integral.
* `delta_stepM`, **`stepM_mem_Hk`**: `delta (S Sᴴ) = p²`, and for `v, y` in the Hurwitz order the matrix lies in the
  Hecke set `Hk hurwitz p²`.

Why it is here: at rank 4 the Kneser step of the Hurwitz order, read on the plane, is one of the coset matrices of the
Hecke operator of level `p²` on the quaternion half space of `RH.QuaternionRung.hurwitz_hecke`.

Not here: the count of such matrices against the neighbours; the action on points through `herm_act`.
-/

open scoped Quaternion Matrix
open Quaternion RH.QuaternionRung RH.D16Rung RH.AbsoluteShtuka
open RH.BilliardBound (hurTr hurTr_apply)
noncomputable section
namespace RH.PlaneJoins
/-- plane vector as Hermitian matrix -/
def hermU (X : ℍ[ℚ] × ℚ × ℚ) : M2 := mkH (-(X.2.1 : ℝ)) (X.2.2 : ℝ) (castQ X.1)

theorem delta_hermU (X : ℍ[ℚ] × ℚ × ℚ) : delta (hermU X) = -((formU hurTr X X : ℚ) : ℝ) / 2 := by
  obtain ⟨q, a, b⟩ := X
  simp only [hermU, delta_mkH, formU, RH.BilliardBound.hurTr_self, normSq_castQ]
  push_cast; ring

theorem herm_shearE (w : ℍ[ℚ]) (X) : upper (castQ w) * hermU X * (upper (castQ w))ᴴ = hermU (shearE hurTr w X) := by
  obtain ⟨q, a, b⟩ := X
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hermU, mkH, upper, shearE_apply, Matrix.mul_apply, Fin.sum_univ_two, hurTr_apply] <;> ring

theorem herm_shearF (u : ℍ[ℚ]) (X) : lower (castQ (-star u)) * hermU X * (lower (castQ (-star u)))ᴴ = hermU (shearF hurTr u X) := by
  obtain ⟨q, a, b⟩ := X
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hermU, mkH, lower, shearF_apply, Matrix.mul_apply, Fin.sum_univ_two, hurTr_apply] <;> ring

theorem herm_boostU {c : ℚ} (hc : c ≠ 0) (X) : diag2 1 ((c : ℝ) : ℍ[ℝ]) * hermU X * (diag2 1 ((c : ℝ) : ℍ[ℝ]))ᴴ = (c : ℝ) • hermU (boostU c X) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨q, a, b⟩ := X
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hermU, mkH, diag2, boostU_apply, Matrix.mul_apply, Fin.sum_univ_two, ← Quaternion.coe_div, ← Quaternion.coe_mul] <;>
    (try field_simp) <;> (try ring)

/-- the matrix of the step -/
def stepM (p : ℚ) (v y : ℍ[ℚ]) : M2 := upper (castQ (p⁻¹ • v)) * diag2 1 ((p : ℝ) : ℍ[ℝ]) * lower (castQ (-star y))

theorem herm_nbrIso {p : ℚ} (hp : p ≠ 0) (v y : ℍ[ℚ]) (X) :
    stepM p v y * hermU X * (stepM p v y)ᴴ = (p : ℝ) • hermU (nbrIso hurTr p v y X) := by
  have : stepM p v y * hermU X * (stepM p v y)ᴴ = upper (castQ (p⁻¹ • v)) * (diag2 1 ((p : ℝ) : ℍ[ℝ]) *
      (lower (castQ (-star y)) * hermU X * (lower (castQ (-star y)))ᴴ) * (diag2 1 ((p : ℝ) : ℍ[ℝ]))ᴴ) * (upper (castQ (p⁻¹ • v)))ᴴ := by
    simp only [stepM, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [this, herm_shearF, herm_boostU hp, Matrix.mul_smul, Matrix.smul_mul, herm_shearE]
  rfl

theorem stepM_eq {p : ℚ} (hp : p ≠ 0) (v y : ℍ[ℚ]) :
    stepM p v y = !![castQ (1 - v * star y), castQ v; castQ (-(p • star y)), castQ (algebraMap ℚ _ p)] := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [stepM, upper, lower, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem delta_stepM {p : ℚ} (hp : p ≠ 0) (v y : ℍ[ℚ]) : delta (stepM p v y * (stepM p v y)ᴴ) = (p : ℝ) ^ 2 := by
  rw [stepM, delta_mul_conj, delta_mul_conj, delta_self_of_scales (scales_upper _), delta_self_of_scales (scales_lower _)]
  have h := scales_diag2 1 ((p : ℝ) : ℍ[ℝ]) 1 Matrix.isHermitian_one
  rw [Matrix.mul_one, delta_one] at h
  rw [h]; simp [Quaternion.normSq_coe]

end RH.PlaneJoins
#print axioms RH.PlaneJoins.herm_nbrIso
#print axioms RH.PlaneJoins.stepM_eq
#print axioms RH.PlaneJoins.delta_stepM
namespace RH.PlaneJoins
theorem stepM_mem_Hk {p : ℕ} (hp : p ≠ 0) {v y : ℍ[ℚ]} (hv : v ∈ hurwitzQ) (hy : y ∈ hurwitzQ) :
    stepM p v y ∈ Hk hurwitz ((p : ℝ) ^ 2) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hV : castQ v ∈ hurwitz := mem_hurwitz.2 ⟨v, hv, rfl⟩
  have hY : star (castQ y) ∈ hurwitz := hurwitz_star _ (mem_hurwitz.2 ⟨y, hy, rfl⟩)
  have hP : castQ (algebraMap ℚ ℍ[ℚ] p) ∈ hurwitz := by
    rw [show algebraMap ℚ ℍ[ℚ] p = ((p : ℕ) : ℍ[ℚ]) by simp]; rw [map_natCast]; exact natCast_mem _ _
  refine ⟨?_, by rw [delta_stepM hp']; push_cast; ring⟩
  rw [stepM_eq hp']
  intro i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  · rw [map_sub, map_one, map_mul, castQ_star]; exact sub_mem (one_mem _) (mul_mem hV hY)
  · exact hV
  · rw [map_neg, Algebra.smul_def, map_mul, castQ_star]; exact neg_mem (mul_mem hP hY)
  · exact hP
end RH.PlaneJoins
#print axioms RH.PlaneJoins.stepM_mem_Hk
