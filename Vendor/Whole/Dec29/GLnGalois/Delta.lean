import Vendor.Whole.Dec29.GLnGalois.Statement
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTau
import Vendor.Whole.Dec18.TurokCmHartnollMp.EtaExpansion

/-!
# `Δ` is an eigenform of weight 12 in constantterm/gln's sense

Tom, 2026-12-29: "The τ representation. Match its Galois representations to DeligneDelta, the open rank 16 input; no port".

No hypothesis. Mathlib's `Δ` is a cusp form for `Γ₁(1)` of weight `11 + 1` with trivial character, and `T_p Δ = τ(p) Δ` as functions
(`heckeT_delta`, from the coefficients' `RH.HeckeTau.hecke_eigen`), so `Δ` is an eigenform of their kind `.hol 11` with eigenvalues
`τ(p)/p^{11/2}` (`isEigenform_delta`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open RH.GLnWaves (Kind IsEigenform)
open RH.HeckeTau (tau heckeT heckeCoeff hasSum_heckeT hecke_eigen up down coe_up coe_down hS_of)
open scoped MatrixGroups Real

/-- `Δ`'s Hecke eigenvalues in the unitary normalisation, `τ(p)/p^{11/2}`. -/
def aDelta (p : ℕ) : ℂ := tau p / (√(p : ℝ) : ℂ) ^ 11

theorem gamma1_one : ((Gamma1 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  have h : Gamma1 1 = ⊤ := by
    ext γ
    simp only [Gamma1_mem, Subgroup.mem_top, iff_true]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [h]
  exact (MonoidHom.range_eq_map _).symm

theorem cuspForm_of_eq {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hΓ : Γ = 𝒮ℒ) (hk : k = 12) :
    ∃ g : CuspForm Γ k, ⇑g = ModularForm.discriminant := by
  subst hΓ hk
  exact ⟨CuspForm.discriminant, rfl⟩

/-- **`T_p Δ = τ(p) Δ` as functions on `ℍ`.** -/
theorem heckeT_delta (p : ℕ) [Fact p.Prime] (z : ℍ) :
    heckeT p 12 ModularForm.discriminant z = tau p * ModularForm.discriminant z := by
  let D : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ) := CuspForm.discriminant
  have hD : ⇑D = ModularForm.discriminant := CuspForm.coe_discriminant
  have h1 := hasSum_heckeT (p := p) (k := 12) D z
  have h2 := (ModularForm.hasSum_qExpansion D one_pos one_mem_strictPeriods_SL z).mul_left (tau p)
  have hc : ∀ m, heckeCoeff p 12 D m = tau p * PowerSeries.coeff m (qExpansion 1 ⇑D) := fun m => by
    rw [heckeCoeff, hD]
    exact hecke_eigen p m
  have h3 := h1.unique (h2.congr_fun fun m => by rw [hc m, smul_eq_mul]; ring)
  rwa [hD] at h3

/-- **`Δ` is an eigenform of level one and weight twelve in constantterm/gln's sense.** -/
theorem isEigenform_delta : IsEigenform (.hol 11) (1 : DirichletCharacter ℂ 1) ModularForm.discriminant aDelta where
  pos := one_pos
  form := by
    refine ⟨cuspForm_of_eq gamma1_one (by norm_num), fun γ _ z => ?_⟩
    rw [Subsingleton.elim (((γ 1 1 : ℤ)) : ZMod 1) 1, map_one, one_mul]
    exact hS_of (k := 12) (CuspForm.discriminant : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ)) γ z
  ne h := ModularForm.discriminant_ne_zero UpperHalfPlane.I (congrFun h _)
  eigen p hp _ := by
    have : Fact p.Prime := ⟨hp⟩
    funext z
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have e1 : (ofComplex ((p : ℂ) * z) : ℍ) = up p z := by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp0 z.im_pos)]
      rfl
    have e2 : ∀ j : ℕ, (ofComplex (((z : ℂ) + j) / p) : ℍ) = down p (j : ℤ) z := fun j => by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa [Complex.div_natCast_im] using div_pos z.im_pos hp0)]
      simp [coe_down]
    have h := heckeT_delta p z
    rw [heckeT] at h
    rw [RH.GLnWaves.hecke, Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one, one_mul, e1]
    simp only [e2, Kind.k, Pi.smul_apply, smul_eq_mul, aDelta]
    rw [show ((11 : ℕ) : ℤ) + 1 - 1 = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast, zpow_natCast,
      show (tau p / (√(p : ℝ) : ℂ) ^ 11) * ModularForm.discriminant z =
        (tau p * ModularForm.discriminant z) / (√(p : ℝ) : ℂ) ^ 11 by ring, ← h]
    congr 1
    rw [div_eq_inv_mul]

/-- The tree's integer `τ` is the coefficient of Mathlib's `Δ`. -/
theorem tau_cast {p : ℕ} (hp : p.Prime) : (RH.Rank16Holonomy.tau p : ℂ) = tau p :=
  RH.EtaExpansion.tauLink p hp.pos

end RH.GLnGalois
