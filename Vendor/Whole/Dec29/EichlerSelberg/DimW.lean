import Vendor.Whole.Dec29.EichlerSelberg.PeriodSpace

/-!
# `dim W₁₀ = 3`

`dim ker(1 + S) = tr((1 − S)/2) = (11 − tr S)/2 = 6` and `dim ker(1 + U + U²) = tr((2 − U − U²)/3) = (22 − tr U − tr U²)/3 = 8`,
the traces from `trace_actLT` (`h₁₀(0, 1) = h₁₀(±1, 1) = −1`); with `ker(1 + S) + ker(1 + U + U²) = V₁₀` (`sup_AB`),
`dim W₁₀ = 6 + 8 − 11 = 3` (**`finrank_W10`**), the dimension of `M₁₂ ⊕ S₁₂`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Polynomial LinearMap

theorem finrank_V (n : ℕ) : Module.finrank ℂ (degreeLT ℂ n) = n := by
  rw [(degreeLTEquiv ℂ n).finrank_eq, Module.finrank_fin_fun]

theorem sym10_S : RH.LefschetzTau.symTrace 10 0 1 = -1 := by decide
theorem sym10_U : RH.LefschetzTau.symTrace 10 1 1 = -1 := by decide
theorem sym10_U2 : RH.LefschetzTau.symTrace 10 (-1) 1 = -1 := by decide

theorem trace_S10 : LinearMap.trace ℂ _ (actLT 10 Sc) = -1 := by
  rw [trace_actLT 10 Sc (by rw [det_Sc]; norm_num) 0 1 (by simp [Sc]) (by rw [det_Sc]; norm_num), sym10_S]
  norm_num

theorem trace_U10 : LinearMap.trace ℂ _ (actLT 10 Uc) = -1 := by
  rw [trace_actLT 10 Uc (by rw [det_Uc]; norm_num) 1 1 (by simp [Uc]) (by rw [det_Uc]; norm_num), sym10_U]
  norm_num

theorem trace_UU10 : LinearMap.trace ℂ _ (actLT 10 Uc ∘ₗ actLT 10 Uc) = -1 := by
  have hU : Uc.det ≠ 0 := by rw [det_Uc]; norm_num
  rw [← actLT_mul 10 hU hU]
  have hdet : (Uc * Uc).det = 1 := by rw [Matrix.det_mul, det_Uc, one_mul]
  rw [trace_actLT 10 (Uc * Uc) (by rw [hdet]; norm_num) (-1) 1
    (by simp [Uc, Matrix.mul_apply, Fin.sum_univ_two]) (by rw [hdet]; norm_num), sym10_U2]
  norm_num

instance : FiniteDimensional ℂ (degreeLT ℂ (10 + 1)) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (10 + 1)).symm

theorem finrank_A10 : Module.finrank ℂ (Asub 10) = 6 := by
  set e : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1) := (1 / 2 : ℂ) • (LinearMap.id + (-1 : ℂ) • actLT 10 Sc) with he
  have hSS : ∀ v, actLT 10 Sc (actLT 10 Sc v) = v := fun v => by
    have := congrArg (fun F => F v) (S_sq 10 (by decide)); simpa using this
  have hproj : LinearMap.IsProj (Asub 10) e := by
    constructor
    · intro x
      rw [Asub, LinearMap.mem_ker]
      simp only [he, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_add,
        map_sub, hSS]
      module
    · intro x hx
      rw [Asub, LinearMap.mem_ker] at hx
      simp only [LinearMap.add_apply, LinearMap.id_apply] at hx
      have : actLT 10 Sc x = -x := eq_neg_of_add_eq_zero_right hx
      simp only [he, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, this]
      module
  haveI : Module.Free ℂ (Asub 10) := @Module.Free.of_divisionRing ℂ (Asub 10) _ (Submodule.addCommGroup _) _
  haveI : Module.Free ℂ (LinearMap.ker e) := @Module.Free.of_divisionRing ℂ (LinearMap.ker e) _ (Submodule.addCommGroup _) _
  have ht := hproj.trace
  simp only [he] at ht
  simp only [map_add, map_smul, LinearMap.trace_id, finrank_V, trace_S10, smul_eq_mul] at ht
  have : ((Module.finrank ℂ (Asub 10) : ℕ) : ℂ) = 6 := by rw [← ht]; norm_num
  exact_mod_cast this

theorem finrank_B10 : Module.finrank ℂ (Bsub 10) = 8 := by
  set e : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1) :=
    (1 / 3 : ℂ) • ((2 : ℂ) • LinearMap.id + (-1 : ℂ) • actLT 10 Uc + (-1 : ℂ) • (actLT 10 Uc ∘ₗ actLT 10 Uc)) with he
  have hU3 : ∀ v, actLT 10 Uc (actLT 10 Uc (actLT 10 Uc v)) = v := fun v => by
    have := congrArg (fun F => F v) (U_cube 10 (by decide)); simpa using this
  have hproj : LinearMap.IsProj (Bsub 10) e := by
    constructor
    · intro x
      rw [Bsub, LinearMap.mem_ker]
      simp only [he, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, map_smul, map_sub, map_add, hU3]
      module
    · intro x hx
      rw [Bsub, LinearMap.mem_ker] at hx
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply] at hx
      have hsum : actLT 10 Uc (actLT 10 Uc x) = -x - actLT 10 Uc x := by
        rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hx]; abel
      simp only [he, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, hsum]
      module
  haveI : Module.Free ℂ (Bsub 10) := @Module.Free.of_divisionRing ℂ (Bsub 10) _ (Submodule.addCommGroup _) _
  haveI : Module.Free ℂ (LinearMap.ker e) := @Module.Free.of_divisionRing ℂ (LinearMap.ker e) _ (Submodule.addCommGroup _) _
  have ht := hproj.trace
  simp only [he] at ht
  simp only [map_add, map_smul, LinearMap.trace_id, finrank_V, trace_U10, trace_UU10, smul_eq_mul] at ht
  have : ((Module.finrank ℂ (Bsub 10) : ℕ) : ℂ) = 8 := by rw [← ht]; norm_num
  exact_mod_cast this

/-- **`dim W₁₀ = 3`.** -/
theorem finrank_W10 : Module.finrank ℂ (Asub 10 ⊓ Bsub 10 : Submodule ℂ (degreeLT ℂ (10 + 1))) = 3 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Asub 10) (Bsub 10)
  rw [sup_AB 10 (by decide) (by decide), finrank_top, finrank_V, finrank_A10, finrank_B10] at h
  omega

end RH.EichlerSelberg
