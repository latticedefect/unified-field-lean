import Vendor.Whole.Dec29.GLnGalois.Representation
import Vendor.Whole.Dec27.Rank32Node.ThetaNode
import Vendor.Whole.Dec24.SixteenEuler.SixWeights

/-!
# Rank 32: Deligne's representation of `E₄Δ` from constantterm/gln, fed to the rank-32 node

Tom, 2026-12-31: "okay unless this unlocks something massive go to bed or do 32".

The rank-32 node (`RH.Rank32Node`, Dec27) proves the Frobenius equation on every eigen-system that a rank-32 genus's theta series
sees, with one arithmetic hypothesis: a continuous 2-dimensional `ℓ`-adic representation with traces `a₁₆(p)`, the coefficients of
`E₄Δ`, the cusp form of weight 16 (`RepAt ℓ (Fin 2) a16`), "as `DeligneDelta` is at rank 16". At rank 16 that input came from
constantterm/gln (`RH.GLnGalois.deligneDelta_of_gln`). Here the same for `E₄Δ`, word for word at weight 16:

* `heckeT_f16`, `isEigenform_f16`: `T_p(E₄Δ) = a₁₆(p) E₄Δ` as functions, from the Hecke relation of the six one-dimensional weights
  (`RH.SixteenEuler.isHecke_six`); so `E₄Δ` is an eigenform of constantterm/gln's kind `.hol 15`, level one, eigenvalues
  `a₁₆(p)/p^{15/2}`. No hypothesis.
* `repAt_a16_of_compatible`, `repAt_a16_of_gln`: the representation at every `ℓ`, on gln's two statements.
* `sym_rep_of_gln`, `rank32_visible_holonomy_of_gln`, `globalHolonomy_rank32_of_gln`: the rank-32 node with that input supplied.
  Every eigen-system a rank-32 genus's theta series sees satisfies the Frobenius equation, given the genus's own conditions
  (balanced counts, Eichler's relation in degree one, theta in `M₁₆`), and `GlobalHolonomy` is reduced to the eigen-systems of the
  Siegel side.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace RH.TreeStitch.Rank32Gln

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
  RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Recip (IsWeil IsCompatible polynomial)
open RH.GluedGenus (IsFrobeniusAt)
open RH.GLnGalois
open RH.GLnWaves (Kind IsEigenform)
open RH.HeckeTau (heckeT heckeCoeff hasSum_heckeT up down coe_up coe_down hS_of)
open RH.Rank32Node (a16 a16_cast)
open scoped MatrixGroups Real

/- The grh-compact port makes `Classical.decEq` an instance; keep the computable ones, as `RH.Rank32Node` does, so that
`RepAt ℓ (Fin 2) a16` is the node's hypothesis. -/
attribute [local instance 10000] instDecidableEqFin instDecidableEqProd instDecidableEqSum

/-- `E₄Δ` with its weight written as a natural number, for the tree's Hecke operator. -/
abbrev F16 : CuspForm 𝒮ℒ ((16 : ℕ) : ℤ) := RH.LeechLock.f16

/-- `E₄Δ`'s Hecke eigenvalues in the unitary normalisation, `a₁₆(p)/p^{15/2}`. -/
def aF16 (p : ℕ) : ℂ := (a16 p : ℂ) / (√(p : ℝ) : ℂ) ^ 15

theorem cuspForm16_of_eq {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hΓ : Γ = 𝒮ℒ) (hk : k = 16) :
    ∃ g : CuspForm Γ k, ⇑g = ⇑RH.LeechLock.f16 := by
  subst hΓ hk
  exact ⟨RH.LeechLock.f16, rfl⟩

/-- **`T_p(E₄Δ) = a₁₆(p) E₄Δ` as functions on `ℍ`.** -/
theorem heckeT_f16 (p : ℕ) [Fact p.Prime] (z : ℍ) :
    heckeT p 16 ⇑F16 z = (a16 p : ℂ) * F16 z := by
  have h1 := hasSum_heckeT (p := p) (k := 16) F16 z
  have h2 := (ModularForm.hasSum_qExpansion F16 one_pos one_mem_strictPeriods_SL z).mul_left (a16 p : ℂ)
  have hc : ∀ m, heckeCoeff p 16 F16 m = (a16 p : ℂ) * PowerSeries.coeff m (qExpansion 1 ⇑F16) := fun m => by
    have h := RH.SixteenEuler.isHecke_six.2.1.eigen p Fact.out m
    simp only [RH.SixteenEuler.coef] at h
    unfold RH.HeckeTau.heckeCoeff
    rw [a16_cast]
    exact h
  exact h1.unique (h2.congr_fun fun m => by rw [hc m, smul_eq_mul]; ring)

/-- **`E₄Δ` is an eigenform of level one and weight sixteen in constantterm/gln's sense.** -/
theorem isEigenform_f16 : IsEigenform (.hol 15) (1 : DirichletCharacter ℂ 1) ⇑RH.LeechLock.f16 aF16 where
  pos := one_pos
  form := by
    refine ⟨cuspForm16_of_eq gamma1_one (by norm_num), fun γ _ z => ?_⟩
    rw [Subsingleton.elim (((γ 1 1 : ℤ)) : ZMod 1) 1, map_one, one_mul]
    exact hS_of (k := 16) F16 γ z
  ne h := RH.ZetaLadder.cuspForm_ne_zero_of_coeff_one RH.LeechLock.f16 RH.LeechLock.f16_coeff_one
    (DFunLike.ext _ _ fun z => congrFun h z)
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
    have h := heckeT_f16 p z
    rw [heckeT] at h
    rw [RH.GLnWaves.hecke, Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one, one_mul, e1]
    simp only [e2, Kind.k, Pi.smul_apply, smul_eq_mul, aF16]
    rw [show ((15 : ℕ) : ℤ) + 1 - 1 = ((15 : ℕ) : ℤ) by norm_num, zpow_natCast, zpow_natCast,
      show ((a16 p : ℂ) / (√(p : ℝ) : ℂ) ^ 15) * RH.LeechLock.f16 z =
        ((a16 p : ℂ) * F16 z) / (√(p : ℝ) : ℂ) ^ 15 by ring, ← h]
    congr 1
    rw [div_eq_inv_mul]

/-- The middle coefficient of the Frobenius polynomial of weight 15 is `−a₁₆(p)`. -/
theorem polynomial_coeff_one16 {a : Pl ℚ → Multiset ℂ} {v : Pl ℚ} {p : ℕ} (hp : p.Prime) (hv : Ideal.absNorm v.asIdeal = p)
    (ha : ∃ α β : ℂ, a v = {α, β} ∧ α + β = aF16 p ∧ α * β = 1) :
    (polynomial a 15 v).coeff 1 = ((-a16 p : ℚ) : ℂ) := by
  obtain ⟨α, β, h, hs, -⟩ := ha
  have hq : q v = (p : ℝ) := by rw [q, hv]
  have hs0 : (√(p : ℝ) : ℂ) ^ 15 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne')
  have hexp : polynomial a 15 v = Polynomial.X ^ 2 - Polynomial.C ((√(p : ℝ) : ℂ) ^ 15 * (α + β)) * Polynomial.X +
      Polynomial.C ((√(p : ℝ) : ℂ) ^ 15 * α * ((√(p : ℝ) : ℂ) ^ 15 * β)) := by
    rw [polynomial, h, hq]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      Polynomial.C_mul, Polynomial.C_add]
    ring
  rw [hexp, hs, aF16, mul_div_cancel₀ _ hs0]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
    Polynomial.coeff_C]
  push_cast
  norm_num

/-- **The representation with traces `a₁₆(p)` from a compatible system of weight 15 with `E₄Δ`'s Hecke polynomials.** -/
theorem repAt_a16_of_compatible {a : Pl ℚ → Multiset ℂ} (h : IsCompatible a 2 15)
    (ha : ∀ v : Pl ℚ, ∃ α β : ℂ, a v = {α, β} ∧ α + β = aF16 (Ideal.absNorm v.asIdeal) ∧ α * β = 1)
    (ℓ : ℕ) [Fact ℓ.Prime] : RH.GaloisBlocks.RepAt ℓ (Fin 2) a16 := by
  obtain ⟨E, f, hE, hf, hr⟩ := h
  let μ : E →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl ℓ)).toRingHom
  obtain ⟨r, hrv⟩ := hr ℓ μ
  have hfin : {v : Pl ℚ | ¬ ((f v).map E.subtype = polynomial a 15 v ∧ HasPolynomial r v ((f v).map μ))}.Finite :=
    (hf.and hrv)
  refine ⟨r.toMonoidHom, hfin.toFinset.image fun v => Ideal.absNorm v.asIdeal, Units.continuous_val.comp r.continuous_toFun,
    fun p hp hpS σ hσ => ?_⟩
  obtain ⟨v, hpv, hv⟩ := exists_place hp
  have hgood : (f v).map E.subtype = polynomial a 15 v ∧ HasPolynomial r v ((f v).map μ) := by
    by_contra hbad
    exact hpS (Finset.mem_image.2 ⟨v, hfin.mem_toFinset.2 hbad, hv⟩)
  obtain ⟨𝔓, h𝔓, hover, hfrob⟩ := exists_prime_of_isFrobeniusAt hp hσ hpv hv
  have hchar := (hgood.2 𝔓 h𝔓 hover σ).2 hfrob
  have hE1 : (f v).coeff 1 = ((-a16 p : ℚ) : E) := by
    apply E.subtype.injective
    rw [← Polynomial.coeff_map, hgood.1, polynomial_coeff_one16 hp hv (hv ▸ ha v), map_ratCast]
  have htr : (r σ).val.trace = -((f v).map μ).coeff 1 := by
    rw [← hchar, Matrix.trace_eq_neg_charpoly_coeff]
    rfl
  show (r σ).val.trace = _
  rw [htr, Polynomial.coeff_map, hE1, map_ratCast]
  push_cast
  rw [neg_neg, eq_ratCast]

/-- **Deligne's representation of `E₄Δ` at every `ℓ`**, on constantterm/gln's theorems. -/
theorem repAt_a16_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) (ℓ : ℕ) [Fact ℓ.Prime] :
    RH.GaloisBlocks.RepAt ℓ (Fin 2) a16 := by
  obtain ⟨M, χ, g, b, e, η, hS⟩ := hR _ _ _ _ _ isEigenform_f16
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  obtain ⟨σ, hn, he, hv⟩ := hS.representation
  refine repAt_a16_of_compatible (compatible_of_cuspidal hG hn 15 fun τ => by simpa [kindS] using he τ).2 (fun v => ?_) ℓ
  obtain ⟨α, β, h, hs, hm⟩ := roots_pair χ b (Ideal.absNorm v.asIdeal)
  have hpr := absNorm_prime v
  exact ⟨α, β, (hv v).1.trans h, hs.trans (hS.eigenvalues _ hpr fun hd => hpr.one_lt.ne' (Nat.dvd_one.1 hd)).symm, hm⟩

/-- The second visible eigen-system of rank 32, `Sym² Δ₁₅ ⊕ [29]`, has its Galois representation, on gln. -/
theorem sym_rep_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) :
    RH.GluedGenus.HasGaloisRep 32 RH.Rank32Node.symEig :=
  RH.Rank32Node.sym_rep 2 (repAt_a16_of_gln hG hR 2)

/-- **Every eigen-system a rank-32 genus's theta series sees satisfies the Frobenius equation**, on gln, given the genus's own
conditions. -/
theorem rank32_visible_holonomy_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) {G : RH.GluedGenus}
    {β : G.ι → ℚ} (hr : G.rank = 32) (hB : ∀ p, p.Prime → RH.GluedGenus.BalancedAt G p)
    (hE : RH.Rank32Node.EichlerOne G 16) (hT : RH.Rank32Node.ThetaSixteen G β) {f : G.ι → ℚ} {a : ℕ → ℚ}
    (hf : RH.GluedGenus.IsHeckeEigen G f a) (hvis : RH.Rank32Node.cE G f ≠ 0 ∨ RH.Rank32Node.cF G β f ≠ 0) :
    RH.GluedGenus.HasGaloisRep G.rank a :=
  RH.Rank32Node.rank32_visible_holonomy 2 (repAt_a16_of_gln hG hR 2) hr hB hE hT hf hvis

/-- **`GlobalHolonomy` of a rank-32 genus from the eigen-systems its theta series does not see**, on gln. -/
theorem globalHolonomy_rank32_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) {G : RH.GluedGenus}
    {β : G.ι → ℚ} (hr : G.rank = 32) (hB : ∀ p, p.Prime → RH.GluedGenus.BalancedAt G p)
    (hE : RH.Rank32Node.EichlerOne G 16) (hT : RH.Rank32Node.ThetaSixteen G β)
    (hinv : RH.Rank32Node.InvisibleHolonomy G β) : RH.GluedGenus.GlobalHolonomy G :=
  RH.Rank32Node.globalHolonomy_rank32 2 (repAt_a16_of_gln hG hR 2) hr hB hE hT hinv

end RH.TreeStitch.Rank32Gln

#print axioms RH.TreeStitch.Rank32Gln.heckeT_f16
#print axioms RH.TreeStitch.Rank32Gln.isEigenform_f16
#print axioms RH.TreeStitch.Rank32Gln.polynomial_coeff_one16
#print axioms RH.TreeStitch.Rank32Gln.repAt_a16_of_compatible
#print axioms RH.TreeStitch.Rank32Gln.repAt_a16_of_gln
#print axioms RH.TreeStitch.Rank32Gln.sym_rep_of_gln
#print axioms RH.TreeStitch.Rank32Gln.rank32_visible_holonomy_of_gln
#print axioms RH.TreeStitch.Rank32Gln.globalHolonomy_rank32_of_gln
