import Vendor.Whole.Dec25.EichlerLink.Eigenbasis
import Vendor.Whole.Dec25.EichlerTheta.Join
import Vendor.FLT.Definitions.Def_FLTPrelim_Modularity
import Vendor.FLT.Definitions.Def_ModularForm_HeckeOperatorForms
import Vendor.FLT.Theorems.Thm_UpperHalfPlane_qCoeff_heckeT

/-!
# Eichler's link at level 2, C2 and C3: the eigenforms of weight `n + 2` on `Γ₀(2)`

Parts C2 and C3 of Eichler's link. For each joint eigenvector `w_a` of the Hecke operators `TU n m` (`Eigenbasis.lean`)
there is a cusp form `g` of weight `n + 2` on `Γ₀(2)` whose `q^m` coefficient is the eigenvalue `λ_a(m)`, for every `m`
(`exists_form`); when `λ_a(1) = 1` it is a normalized Hecke eigenform of weight `n + 2` and level `2`
(`isNormalizedEigenformWt_of`), and at every odd prime `p` it is an eigenvector, with eigenvalue `a(p)`, of the Fermat
tree's Hecke operator `CuspForm.heckeTLin` (`heckeTLin_eq_smul`).

**Used by name.** Part B: `RH.EichlerTheta.eichler_matrixCoeff` (the cusp form `Σ_m u ⬝ (B n m · v) q^m`),
`RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two`. `Eigenbasis.lean`: `eigenval`, `fvec`, `fvec_ne_zero`,
`B_mulVec_fvec`, `eigenval_mul_coprime`, `eigenval_prime_pow`, `eigenval_two_pow`, `eigenval_mul_prime_odd`. The
Fermat tree: `CuspForm.IsNormalizedEigenform` and `ModularFormClass.qCoeff` (`Vendor/FLT/Definitions/
Def_FLTPrelim_Modularity.lean`, weight 2, the model of `IsNormalizedEigenformWt`), `CuspForm.heckeTLin`
(`Def_ModularForm_HeckeOperatorForms.lean`), `ModularForm.heckeT`, `ModularForm.coeffHeckeT`
(`Def_ModularForm_HeckeOperator.lean`), and `UpperHalfPlane.qCoeff_heckeT` (`Vendor/FLT/Theorems/
Thm_UpperHalfPlane_qCoeff_heckeT.lean`: the `q`-expansion of `T_p f` is `a(mp) + p^{k−1} a(m/p)`). Mathlib's
`ModularForm.hasSum_qExpansion`.

**Here.**
* `IsNormalizedEigenformWt k N f`: the Fermat tree's `IsNormalizedEigenform` for any weight `k`, with `p^{k−1}` in place
  of `p`; `isNormalizedEigenformWt_two_iff`: at weight 2 it is the Fermat tree's predicate.
* **`exists_form`**, **`isNormalizedEigenformWt_of`**, **`heckeTLin_eq_smul`**, and their union
  **`exists_eigenform`**.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerLink

open RH.EichlerHurwitz Matrix CongruenceSubgroup UpperHalfPlane ModularFormClass
open scoped MatrixGroups

/-! ## Normalized eigenforms of any weight -/

/-- **A normalized Hecke eigenform of weight `k` and level `N`**, in the coefficient sense: `a(1) = 1`, `a` is
multiplicative on coprime arguments, `a(p^{r+2}) = a(p) a(p^{r+1}) − p^{k−1} a(p^r)` at the primes `p ∤ N`, and
`a(p^{r+2}) = a(p) a(p^{r+1})` at the primes `p ∣ N`. The Fermat tree's `CuspForm.IsNormalizedEigenform`
(`Vendor/FLT/Definitions/Def_FLTPrelim_Modularity.lean`) is the case `k = 2` (`isNormalizedEigenformWt_two_iff`). -/
structure IsNormalizedEigenformWt (k : ℤ) (N : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) : Prop where
  qCoeff_one : qCoeff f 1 = 1
  qCoeff_mul_of_coprime : ∀ m n : ℕ, m.Coprime n → qCoeff f (m * n) = qCoeff f m * qCoeff f n
  qCoeff_prime_pow_of_not_dvd : ∀ p r : ℕ, p.Prime → ¬ p ∣ N →
    qCoeff f (p ^ (r + 2)) = qCoeff f p * qCoeff f (p ^ (r + 1)) - (p : ℂ) ^ (k - 1) * qCoeff f (p ^ r)
  qCoeff_prime_pow_of_dvd : ∀ p r : ℕ, p.Prime → p ∣ N →
    qCoeff f (p ^ (r + 2)) = qCoeff f p * qCoeff f (p ^ (r + 1))

/-- **At weight 2 it is the Fermat tree's `CuspForm.IsNormalizedEigenform`.** -/
theorem isNormalizedEigenformWt_two_iff {N : ℕ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    IsNormalizedEigenformWt 2 N f ↔ f.IsNormalizedEigenform := by
  constructor
  · intro h
    exact ⟨h.1, h.2, fun p r hp hpN => by rw [h.3 p r hp hpN]; norm_num, h.4⟩
  · intro h
    exact ⟨h.1, h.2, fun p r hp hpN => by rw [h.3 p r hp hpN]; norm_num, h.4⟩

/-! ## The cusp form of a joint eigenvector -/

/-- **C2: the cusp form of the `a`-th joint eigenvector.** For `n ≥ 1` there is a cusp form of weight `n + 2` on `Γ₀(2)`
whose `q^m` coefficient is the eigenvalue `λ_a(m)` of `TU n m`, for every `m`: Part B's `eichler_matrixCoeff` with
`v = v_a` (`B n m · v_a = 24 λ_a(m) v_a`) and `u` dual to `v_a` divided by 24. -/
theorem exists_form (n : ℕ) (hn : 1 ≤ n) (a : Idx n) :
    ∃ g : CuspForm (Gamma0 2) ((n : ℤ) + 2), ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m := by
  obtain ⟨i, hi⟩ : ∃ i, fvec n a i ≠ 0 := by
    by_contra h
    push Not at h
    exact fvec_ne_zero n a (funext h)
  obtain ⟨g, hg⟩ :=
    RH.EichlerTheta.eichler_matrixCoeff n hn (Pi.single i ((24 : ℂ)⁻¹ * (fvec n a i)⁻¹)) (fvec n a)
  refine ⟨g, fun m => ?_⟩
  rw [hg m, B_mulVec_fvec, dotProduct_smul, single_dotProduct, smul_eq_mul]
  field_simp

/-- **C3: the form of an invariant eigenvector is a normalized Hecke eigenform of weight `n + 2` and level `2`**: the
coefficient relations are the Hecke relations of the eigenvalues (`eigenval_mul_coprime`, `eigenval_prime_pow`,
`eigenval_two_pow`). -/
theorem isNormalizedEigenformWt_of (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) :
    IsNormalizedEigenformWt ((n : ℤ) + 2) 2 g where
  qCoeff_one := by rw [qCoeff, hg, h1]
  qCoeff_mul_of_coprime m m' h := by
    simp only [qCoeff, hg]
    exact eigenval_mul_coprime n a h
  qCoeff_prime_pow_of_not_dvd p r hp hpN := by
    have hp2 : p ≠ 2 := by rintro rfl; exact hpN dvd_rfl
    simp only [qCoeff, hg]
    rw [eigenval_prime_pow n a hp hp2 r,
      show ((n : ℤ) + 2 - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  qCoeff_prime_pow_of_dvd p r hp hpN := by
    obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpN
    simp only [qCoeff, hg]
    exact eigenval_two_pow n a (r + 1)

/-- **C3, the Hecke operators of the Fermat tree**: at every prime `p ∤ 2`, the form of the `a`-th joint eigenvector is
an eigenvector of `CuspForm.heckeTLin` with eigenvalue its `p`-th coefficient. By the tree's `q`-expansion of `T_p`
(`UpperHalfPlane.qCoeff_heckeT`), `T_p g` has coefficients `a(mp) + p^{n+1} a(m/p) = a(p) a(m)`
(`eigenval_mul_prime_odd`), and a form is the sum of its `q`-expansion. -/
theorem heckeTLin_eq_smul (n : ℕ) (a : Idx n) (g : CuspForm (Gamma0 2) ((n : ℤ) + 2))
    (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 2) :
    CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN g = qCoeff g p • g := by
  have hp2 : p ≠ 2 := by rintro rfl; exact hpN dvd_rfl
  have hΓ := RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  have : Fact (IsCusp OnePoint.infty (((Gamma0 2 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hcoeff : ∀ m : ℕ, (qExpansion 1 (CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN g)).coeff m =
      eigenval n a p * eigenval n a m := by
    intro m
    have h := UpperHalfPlane.qCoeff_heckeT (SlashInvariantFormClass.periodic_comp_ofComplex g hΓ)
      (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) ((n : ℤ) + 2) hp.ne_zero m
    rw [CuspForm.coe_heckeTLin_apply]
    change qCoeff _ m = _
    rw [h, ModularForm.coeffHeckeT_apply]
    simp only [qCoeff, hg]
    have hrel := eigenval_mul_prime_odd n a (m := m) hp hp2
    rw [mul_comm m p, mul_comm (eigenval n a p), hrel,
      show ((n : ℤ) + 2 - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  ext τ
  have h1 := ModularForm.hasSum_qExpansion one_pos (f := CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN g) hΓ τ
  have h2 := (ModularForm.hasSum_qExpansion one_pos (f := g) hΓ τ).mul_left (eigenval n a p)
  simp only [hcoeff, mul_assoc] at h1
  simp only [hg] at h2
  rw [h1.unique h2]
  simp [qCoeff, hg]

/-- **C2 and C3 together**: for `n ≥ 1` and each invariant joint eigenvector (`λ_a(1) = 1`), a normalized Hecke
eigenform of weight `n + 2` and level `2` with `q^m` coefficient `λ_a(m)` for every `m`, an eigenvector of every
`CuspForm.heckeTLin` at an odd prime. -/
theorem exists_eigenform (n : ℕ) (hn : 1 ≤ n) (a : Idx n) (h1 : eigenval n a 1 = 1) :
    ∃ g : CuspForm (Gamma0 2) ((n : ℤ) + 2), (∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) ∧
      IsNormalizedEigenformWt ((n : ℤ) + 2) 2 g ∧
      ∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ 2), CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN g = qCoeff g p • g := by
  obtain ⟨g, hg⟩ := exists_form n hn a
  exact ⟨g, hg, isNormalizedEigenformWt_of n a h1 g hg, fun p hp hpN => heckeTLin_eq_smul n a g hg hp hpN⟩

end RH.EichlerLink

#print axioms RH.EichlerLink.isNormalizedEigenformWt_two_iff
#print axioms RH.EichlerLink.exists_form
#print axioms RH.EichlerLink.isNormalizedEigenformWt_of
#print axioms RH.EichlerLink.heckeTLin_eq_smul
#print axioms RH.EichlerLink.exists_eigenform
