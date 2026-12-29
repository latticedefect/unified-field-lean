import Vendor.Whole.Dec29.EichlerSelbergLevel.DivisorTerms
import Vendor.Whole.Dec29.EichlerSelberg.DimW

/-!
# `dim W₂ = dim W₄ = 1`

`dim ker(1 + S) = ((w + 1) − h_w(0, 1))/2` and `dim ker(1 + U + U²) = (2(w + 1) − h_w(1, 1) − h_w(−1, 1))/3` on `V_w`
(`finrank_A_cast`, `finrank_B_cast`; the method of `RH.EichlerSelberg.finrank_A10`), so with `A + B = V_w` (`sup_AB`)
`dim W₂ = 2 + 2 − 3 = 1` and `dim W₄ = 2 + 4 − 5 = 1` (`finrank_W2`, `finrank_W4`): in weights 4 and 6 the period
polynomials are the Eisenstein line `1 − X^w` alone (`S₄ = S₆ = 0`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

open RH.EichlerSelberg Polynomial LinearMap RH.LefschetzTau

instance finiteDimensional_degreeLT (w : ℕ) : FiniteDimensional ℂ (degreeLT ℂ (w + 1)) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (w + 1)).symm

theorem trace_S_w (w : ℕ) : LinearMap.trace ℂ _ (actLT w Sc) = (symTrace w 0 1 : ℂ) :=
  trace_actLT w Sc (by rw [det_Sc]; norm_num) 0 1 (by simp [Sc]) (by rw [det_Sc]; norm_num)

theorem trace_U_w (w : ℕ) : LinearMap.trace ℂ _ (actLT w Uc) = (symTrace w 1 1 : ℂ) :=
  trace_actLT w Uc (by rw [det_Uc]; norm_num) 1 1 (by simp [Uc]) (by rw [det_Uc]; norm_num)

theorem trace_UU_w (w : ℕ) : LinearMap.trace ℂ _ (actLT w Uc ∘ₗ actLT w Uc) = (symTrace w (-1) 1 : ℂ) := by
  have hU : Uc.det ≠ 0 := by rw [det_Uc]; norm_num
  rw [← actLT_mul w hU hU]
  have hdet : (Uc * Uc).det = 1 := by rw [Matrix.det_mul, det_Uc, one_mul]
  exact trace_actLT w (Uc * Uc) (by rw [hdet]; norm_num) (-1) 1
    (by simp [Uc, Matrix.mul_apply, Fin.sum_univ_two]) (by rw [hdet]; norm_num)

/-- `dim ker(1 + S) = ((w + 1) − h_w(0, 1))/2`. -/
theorem finrank_A_cast (w : ℕ) (hw : Even w) :
    ((Module.finrank ℂ (Asub w) : ℕ) : ℂ) = ((w : ℂ) + 1 - (symTrace w 0 1 : ℂ)) / 2 := by
  set e : degreeLT ℂ (w + 1) →ₗ[ℂ] degreeLT ℂ (w + 1) :=
    (1 / 2 : ℂ) • (LinearMap.id + (-1 : ℂ) • actLT w Sc) with he
  have hSS : ∀ v, actLT w Sc (actLT w Sc v) = v := fun v => by
    have := congrArg (fun F => F v) (S_sq w hw); simpa using this
  have hproj : LinearMap.IsProj (Asub w) e := by
    constructor
    · intro x
      rw [Asub, LinearMap.mem_ker]
      simp only [he, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_smul, map_add, hSS]
      module
    · intro x hx
      rw [Asub, LinearMap.mem_ker] at hx
      simp only [LinearMap.add_apply, LinearMap.id_apply] at hx
      have : actLT w Sc x = -x := eq_neg_of_add_eq_zero_right hx
      simp only [he, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, this]
      module
  have : Module.Free ℂ (Asub w) := @Module.Free.of_divisionRing ℂ (Asub w) _ (Submodule.addCommGroup _) _
  have : Module.Free ℂ (LinearMap.ker e) :=
    @Module.Free.of_divisionRing ℂ (LinearMap.ker e) _ (Submodule.addCommGroup _) _
  have ht := hproj.trace
  simp only [he] at ht
  simp only [map_add, map_smul, LinearMap.trace_id, finrank_V, trace_S_w, smul_eq_mul] at ht
  rw [← ht]; push_cast; ring

/-- `dim ker(1 + U + U²) = (2(w + 1) − h_w(1, 1) − h_w(−1, 1))/3`. -/
theorem finrank_B_cast (w : ℕ) (hw : Even w) :
    ((Module.finrank ℂ (Bsub w) : ℕ) : ℂ) =
      (2 * ((w : ℂ) + 1) - (symTrace w 1 1 : ℂ) - (symTrace w (-1) 1 : ℂ)) / 3 := by
  set e : degreeLT ℂ (w + 1) →ₗ[ℂ] degreeLT ℂ (w + 1) :=
    (1 / 3 : ℂ) • ((2 : ℂ) • LinearMap.id + (-1 : ℂ) • actLT w Uc + (-1 : ℂ) • (actLT w Uc ∘ₗ actLT w Uc)) with he
  have hU3 : ∀ v, actLT w Uc (actLT w Uc (actLT w Uc v)) = v := fun v => by
    have := congrArg (fun F => F v) (U_cube w hw); simpa using this
  have hproj : LinearMap.IsProj (Bsub w) e := by
    constructor
    · intro x
      rw [Bsub, LinearMap.mem_ker]
      simp only [he, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        map_add, hU3]
      module
    · intro x hx
      rw [Bsub, LinearMap.mem_ker] at hx
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply] at hx
      have hsum : actLT w Uc (actLT w Uc x) = -x - actLT w Uc x := by
        rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hx]; abel
      simp only [he, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, hsum]
      module
  have : Module.Free ℂ (Bsub w) := @Module.Free.of_divisionRing ℂ (Bsub w) _ (Submodule.addCommGroup _) _
  have : Module.Free ℂ (LinearMap.ker e) :=
    @Module.Free.of_divisionRing ℂ (LinearMap.ker e) _ (Submodule.addCommGroup _) _
  have ht := hproj.trace
  simp only [he] at ht
  simp only [map_add, map_smul, LinearMap.trace_id, finrank_V, trace_U_w, trace_UU_w, smul_eq_mul] at ht
  rw [← ht]; push_cast; ring

/-- `dim W_w = dim A + dim B − (w + 1)`. -/
theorem finrank_W_cast (w : ℕ) (hw : Even w) (hw0 : w ≠ 0) :
    ((Module.finrank ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1))) : ℕ) : ℂ) =
      ((Module.finrank ℂ (Asub w) : ℕ) : ℂ) + ((Module.finrank ℂ (Bsub w) : ℕ) : ℂ) - ((w : ℂ) + 1) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Asub w) (Bsub w)
  rw [sup_AB w hw hw0, finrank_top, finrank_V] at h
  have h' : ((w + 1 : ℕ) : ℂ) + ((Module.finrank ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1))) : ℕ) : ℂ) =
      ((Module.finrank ℂ (Asub w) : ℕ) : ℂ) + ((Module.finrank ℂ (Bsub w) : ℕ) : ℂ) := by exact_mod_cast h
  push_cast at h'
  linear_combination h'

/-- **`dim W₂ = 1`.** -/
theorem finrank_W2 : Module.finrank ℂ (Asub 2 ⊓ Bsub 2 : Submodule ℂ (degreeLT ℂ (2 + 1))) = 1 := by
  have h := finrank_W_cast 2 (by decide) (by decide)
  rw [finrank_A_cast 2 (by decide), finrank_B_cast 2 (by decide),
    show symTrace 2 0 1 = -1 by decide, show symTrace 2 1 1 = 0 by decide, show symTrace 2 (-1) 1 = 0 by decide] at h
  have : ((Module.finrank ℂ (Asub 2 ⊓ Bsub 2 : Submodule ℂ (degreeLT ℂ (2 + 1))) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    rw [h]; norm_num
  exact_mod_cast this

/-- **`dim W₄ = 1`.** -/
theorem finrank_W4 : Module.finrank ℂ (Asub 4 ⊓ Bsub 4 : Submodule ℂ (degreeLT ℂ (4 + 1))) = 1 := by
  have h := finrank_W_cast 4 (by decide) (by decide)
  rw [finrank_A_cast 4 (by decide), finrank_B_cast 4 (by decide),
    show symTrace 4 0 1 = 1 by decide, show symTrace 4 1 1 = -1 by decide, show symTrace 4 (-1) 1 = -1 by decide] at h
  have : ((Module.finrank ℂ (Asub 4 ⊓ Bsub 4 : Submodule ℂ (degreeLT ℂ (4 + 1))) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    rw [h]; norm_num
  exact_mod_cast this

end RH.EichlerSelbergLevel
