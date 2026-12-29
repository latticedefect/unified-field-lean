import Vendor.Whole.Dec29.GLnGalois.Bound
import Vendor.Whole.Dec25.HurwitzWalk.OneHypothesis

/-!
# Deligne's bound at level 2 and the Hurwitz walk on `SU(2)`

Tom, 2026-12-29: "okay lets mine it then".

The tree's `FormsRamanujan` (`Dec25/SpinCharacters/HurwitzMoments.lean`) is Deligne's bound for the normalised eigenforms of weight `n + 2`,
`n ≥ 1`, on `Γ₀(2)`, a named hypothesis there. It bounds every moment of the angles of the Hurwitz quaternions of norm `p`, points of
`SU(2)`, and so gives their equidistribution (`hurwitz_satoTate`).

* `hecke_relation`, `heckeT_eq_smul` (proved): a normalised eigenform in the coefficient sense is an eigenfunction of the Fermat tree's
  `T_p` at odd `p`.
* `isEigenform_levelTwo` (proved): it is an eigenform of level 2 in constantterm/gln's sense.
* `formsRamanujan_of_gln`, and `hurwitzWalk_of_gln` through the tree's `RH.HurwitzWalk.deligne_at_two_gives_all`: on
  `EigenformRepresentation` and `RepresentationRamanujan` (hypotheses, `Statement.lean`).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.GLnGalois

open Complex CongruenceSubgroup ModularFormClass
open UpperHalfPlane hiding I
open RH.GLnWaves (Kind IsEigenform)
open RH.EichlerLink (IsNormalizedEigenformWt)
open RH.SpinCharacters RH.HurwitzWalk Filter Topology
open scoped MatrixGroups

variable {n : ℕ} {g : CuspForm (Gamma0 2) ((n : ℤ) + 2)}

/-- **Hecke's relation in every degree**, from the relations at coprime arguments and at prime powers. -/
theorem hecke_relation (h : IsNormalizedEigenformWt ((n : ℤ) + 2) 2 g) {p : ℕ} (hp : p.Prime) (hp2 : ¬p ∣ 2) (m : ℕ) :
    ModularForm.coeffHeckeT ((n : ℤ) + 2) p (qCoeff g) m = qCoeff g p * qCoeff g m := by
  rw [ModularForm.coeffHeckeT_apply]
  have h0 : qCoeff g 0 = 0 := CuspFormClass.qExpansion_coeff_zero g one_pos RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h0]
  obtain ⟨r, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hcop : ∀ e, (p ^ e).Coprime m' := fun e => Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hm')
  rcases r with _ | r
  · have := h.qCoeff_mul_of_coprime p m' (by simpa using hcop 1)
    rw [pow_zero, one_mul, if_neg hm', add_zero, mul_comm m' p, this]
  · have hd : p ∣ p ^ (r + 1) * m' := Dvd.dvd.mul_right (dvd_pow_self p r.succ_ne_zero) m'
    have hq : p ^ (r + 1) * m' / p = p ^ r * m' := by
      rw [pow_succ, mul_assoc, mul_comm p m', ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    rw [if_pos hd, hq, show p ^ (r + 1) * m' * p = p ^ (r + 2) * m' by ring, h.qCoeff_mul_of_coprime _ _ (hcop _),
      h.qCoeff_mul_of_coprime _ _ (hcop _), h.qCoeff_mul_of_coprime _ _ (hcop _), h.qCoeff_prime_pow_of_not_dvd p r hp hp2]
    ring

/-- **`T_p g = a(p) g`** at every odd prime, as functions on `ℍ`. -/
theorem heckeT_eq_smul (h : IsNormalizedEigenformWt ((n : ℤ) + 2) 2 g) {p : ℕ} (hp : p.Prime) (hp2 : ¬p ∣ 2) (τ : ℍ) :
    ModularForm.heckeT ((n : ℤ) + 2) p g τ = qCoeff g p * g τ := by
  have hΓ := RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  have : Fact (IsCusp OnePoint.infty (((Gamma0 2 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hcoeff : ∀ m : ℕ, (qExpansion 1 (CuspForm.heckeTLin ((n : ℤ) + 2) hp hp2 g)).coeff m = qCoeff g p * qCoeff g m := by
    intro m
    have h1 := UpperHalfPlane.qCoeff_heckeT (SlashInvariantFormClass.periodic_comp_ofComplex g hΓ)
      (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) ((n : ℤ) + 2) hp.ne_zero m
    rw [CuspForm.coe_heckeTLin_apply]
    exact h1.trans (hecke_relation h hp hp2 m)
  have h1 := ModularForm.hasSum_qExpansion one_pos (f := CuspForm.heckeTLin ((n : ℤ) + 2) hp hp2 g) hΓ τ
  have h2 := (ModularForm.hasSum_qExpansion one_pos (f := g) hΓ τ).mul_left (qCoeff g p)
  simp only [hcoeff, mul_assoc] at h1
  exact h1.unique h2

/-- A cusp form on a group is one on a smaller group. -/
theorem exists_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (hΓ : Γ' ≤ Γ) {k k' : ℤ} (hk : k' = k) (f : CuspForm Γ k) :
    ∃ f' : CuspForm Γ' k', ⇑f' = f := by
  subst hk
  exact ⟨{ toFun := f
           slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (hΓ hγ)
           holo' := f.holo'
           zero_at_cusps' := fun hc => f.zero_at_cusps' (hc.mono hΓ) }, rfl⟩

/-- An element of `Γ₀(2)` has odd lower right entry. -/
theorem isUnit_lowerRight {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 2) : IsUnit ((γ 1 1 : ℤ) : ZMod 2) := by
  have h1 : ((γ 1 0 : ℤ) : ZMod 2) = 0 := Gamma0_mem.1 hγ
  have h2 : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have h3 := congrArg (Int.cast : ℤ → ZMod 2) h2
  push_cast at h3
  rw [h1, mul_zero, sub_zero] at h3
  exact IsUnit.of_mul_eq_one_right _ h3

/-- **A normalised eigenform on `Γ₀(2)` is an eigenform of level 2 in constantterm/gln's sense.** -/
theorem isEigenform_levelTwo (h : IsNormalizedEigenformWt ((n : ℤ) + 2) 2 g) :
    IsEigenform (.hol (n + 1)) (1 : DirichletCharacter ℂ 2) g (fun p => qCoeff g p / (√(p : ℝ) : ℂ) ^ (n + 1)) where
  pos := two_pos
  form := by
    refine ⟨exists_restrict (Subgroup.map_mono (Gamma1_in_Gamma0 2)) (by push_cast; ring) g, fun γ hγ z => ?_⟩
    rw [MulChar.one_apply (isUnit_lowerRight hγ), one_mul]
    have h1 := SlashInvariantForm.slash_action_eqn g (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, hγ, rfl⟩
    have h2 := (ModularForm.slash_action_eq'_iff ((n : ℤ) + 2) (⇑g) γ z).mp (congrFun h1 z)
    have he : ∀ w : ℂ, w ^ ((n : ℤ) + 2) = w ^ (n + 1 + 1) := fun w => by
      rw [show ((n : ℤ) + 2) = ((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact h2.trans (by rw [he])
  ne h0 := by
    have h1 := h.qCoeff_one
    rw [qCoeff, h0, qExpansion_zero] at h1
    simp at h1
  eigen p hp hp2 := by
    funext z
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hu : IsUnit ((p : ℕ) : ZMod 2) := (ZMod.isUnit_iff_coprime p 2).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hp2)
    have e1 : (ofComplex ((p : ℂ) * z) : ℍ) = ModularForm.heckeDiagMatrix p • z := by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp0 z.im_pos), ModularForm.coe_heckeDiagMatrix_smul hp.ne_zero]
    have e2 : ∀ j : ℕ, (ofComplex (((z : ℂ) + j) / p) : ℍ) = ModularForm.heckeMatrix p j • z := fun j => by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa [Complex.div_natCast_im] using div_pos z.im_pos hp0),
        ModularForm.coe_heckeMatrix_smul hp.ne_zero]
    have h1 := heckeT_eq_smul h hp hp2 z
    rw [ModularForm.heckeT_apply _ hp.ne_zero] at h1
    rw [RH.GLnWaves.hecke, MulChar.one_apply hu, one_mul, e1]
    simp only [e2, Kind.k, Pi.smul_apply, smul_eq_mul]
    rw [show ((n + 1 : ℕ) : ℤ) + 1 - 1 = ((n + 1 : ℕ) : ℤ) by ring, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, ← h1,
      show ((n : ℤ) + 2 - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    congr 1
    rw [div_eq_inv_mul, add_comm]

/-- **Deligne's bound for the eigenforms of level 2**, on constantterm/gln's theorems: the tree's `FormsRamanujan`. -/
theorem formsRamanujan_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) : FormsRamanujan := by
  intro n _ g h p hp hp2
  have hd : ¬p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd)
  have h1 := eigenvalue_le_two hR hT (isEigenform_levelTwo h) hp hd
  have hs : (0 : ℝ) < √(p : ℝ) ^ (n + 1) := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)) _
  rwa [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hs] at h1

/-- **The Hurwitz walk on `SU(2)`**, on constantterm/gln's theorems: the tree's `deligne_at_two_gives_all` with its one hypothesis supplied.
At every odd prime `p` and every spin `n/2 ≥ ½` the walk's eigenvalues are at most `2p^{(n+1)/2}`; the points of norm `p^k` equidistribute as
`k → ∞`; and the angles of the points of norm `p` tend to `(2/π) sin²θ dθ` as `p → ∞`. -/
theorem hurwitzWalk_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) :
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p) ∧
    HurwitzRamanujan ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → Tendsto (fun k => charAvg n (p ^ k)) atTop (𝓝 0)) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p →
      |hurwitzMean p f - ∫ θ in (0 : ℝ)..Real.pi, f θ * RH.HeckeAngleLaw.haar θ| < ε :=
  deligne_at_two_gives_all (formsRamanujan_of_gln hR hT)

end RH.GLnGalois
