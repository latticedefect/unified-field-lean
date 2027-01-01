import Vendor.FLT.Theorems.Thm_UpperHalfPlane_qCoeff_heckeT
import Vendor.FLT.Theorems.Thm_CongruenceSubgroup_one_mem_strictPeriods_Gamma0
import Vendor.FLT.Definitions.Def_ModularForm_HeckeOperatorForms
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.Analytic.HW.Local

/-!
# The form of a curve of prime conductor: level `p`, first coefficient `1`, and `a_ℓ = ℓ + 1 − #E(𝔽_ℓ)`

**In plain words.** OpenAI's modularity theorem (`OAI.NumberTheory.RankCircuits.LT.modularity`) gives every elliptic curve `E` over `ℚ` a
weight-two cusp form on some `Γ₀(N)` whose `q`-expansion is the curve's Euler product, with the level fixed by the curve's reduction
(`XL.Classic.Atlas.StrongAt`: `N` has no factor at a good prime and the factor `q¹` at a multiplicative one). For a curve with good
reduction at every prime but `p` and multiplicative reduction at `p` (`PrimeConductor E p`) this level is `p` itself (`level_eq`), the
form's first coefficient is `1`, and its `ℓ`-th coefficient is `ℓ + 1 − #Ẽ(𝔽_ℓ)`, `Ẽ` the reduction of the minimal model at `ℓ`
(`curve_form`). Its `ℓ`-th coefficient is also the first coefficient of `T_ℓ f` (`qCoeff_heckeT_one`, from the Fermat tree's
`UpperHalfPlane.qCoeff_heckeT`).

**What it teaches.** "The curve has conductor `p`" and "its form lives on `Γ₀(p)`" are the same condition, read off the local polynomials:
the `X²` coefficient says good or bad, the `X` coefficient says multiplicative. Nothing about the form beyond its level and two
coefficients is needed below.

**What it is not.** Not multiplicativity of the coefficients, not that `f` is an eigenform of `T_ℓ` (that comes in `Eigen.lean` from the
dimension, at the levels where it is one), not the conductor at additive primes.

Used by name: `LT.modularity`, `XL.Classic.Atlas` and its `coeff`, `pp`, `poly`, `det`, `StrongAt`, `Score` (OpenAI); `HW.res_card`
(OpenAI); Mathlib's `WeierstrassCurve.localPolynomial`, `ModularFormClass.qExpansion_coeff_unique`; the Fermat tree's
`CongruenceSubgroup.one_mem_strictPeriods_Gamma0`, `UpperHalfPlane.qCoeff_heckeT`, `ModularForm.coeffHeckeT_apply`,
`CuspForm.heckeTLin`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveFluid

open Polynomial CongruenceSubgroup OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic

attribute [local instance] OAI.NumberTheory.RankCircuits.HW.pFact

/-- The reduction of the minimal model of `E` at the prime `q`, over the residue field of `ℤ_q`. -/
abbrev redCurve (E : WeierstrassCurve ℚ) (q : Nat.Primes) :=
  ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).reduction (PadicInt q.val)

/-- **The number of points of `E` mod `q`**: the points of the reduction of the minimal model, the point at infinity included. -/
abbrev pts (E : WeierstrassCurve ℚ) (q : Nat.Primes) : ℕ := Nat.card (redCurve E q).toAffine.Point

/-- **`E` has prime conductor `p`**: good reduction at every prime `q ≠ p` and multiplicative reduction at `p`. -/
def PrimeConductor (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  (∀ q : Nat.Primes, (q : ℕ) ≠ p → ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val)) ∧
    ∀ q : Nat.Primes, (q : ℕ) = p →
      ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasMultiplicativeReduction (PadicInt q.val)

/-! ## 1. The local polynomials -/

theorem lp_good (E : WeierstrassCurve ℚ) (q : Nat.Primes)
    (h : ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val)) :
    (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) =
      1 - C ((q : ℤ) + 1 - pts E q) * X + C (q : ℤ) * X ^ 2 := by
  classical
  unfold WeierstrassCurve.localPolynomial
  rw [HW.res_card]
  simp only [if_pos h]

theorem lp_mult (E : WeierstrassCurve ℚ) (q : Nat.Primes)
    (h : ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasMultiplicativeReduction (PadicInt q.val)) :
    (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = 1 - X ∨
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = 1 + X := by
  classical
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg h.not_hasGoodReduction]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem poly_coeff_one (A : Atlas) (q : Nat.Primes) : (A.poly q).coeff 1 = -A.trace q := by
  simp only [Atlas.poly, coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X_one, coeff_X_pow]
  norm_num

theorem poly_coeff_two (A : Atlas) (q : Nat.Primes) : (A.poly q).coeff 2 = A.det q := by
  simp only [Atlas.poly, coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

/-- At a good prime the atlas is good and its trace is `q + 1 − #Ẽ(𝔽_q)`. -/
theorem atlas_good (E : WeierstrassCurve ℚ) (A : Atlas) (q : Nat.Primes)
    (hpoly : (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (h : ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val)) :
    A.good q ∧ A.trace q = (q : ℤ) + 1 - pts E q := by
  classical
  rw [lp_good E q h] at hpoly
  have h2 := congrArg (fun P : ℤ[X] => P.coeff 2) hpoly
  have h1 := congrArg (fun P : ℤ[X] => P.coeff 1) hpoly
  simp only [poly_coeff_two, poly_coeff_one] at h1 h2
  simp [coeff_X, coeff_C, coeff_one] at h1 h2
  refine ⟨?_, by linarith⟩
  by_contra hg
  rw [Atlas.det, if_neg hg] at h2
  exact q.2.ne_zero (by exact_mod_cast h2)

/-- At a multiplicative prime the atlas is bad with a nonzero trace. -/
theorem atlas_mult (E : WeierstrassCurve ℚ) (A : Atlas) (q : Nat.Primes)
    (hpoly : (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (h : ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasMultiplicativeReduction (PadicInt q.val)) :
    ¬ A.good q ∧ A.trace q ≠ 0 := by
  classical
  have h2 := congrArg (fun P : ℤ[X] => P.coeff 2) hpoly
  have h1 := congrArg (fun P : ℤ[X] => P.coeff 1) hpoly
  simp only [poly_coeff_two, poly_coeff_one] at h1 h2
  rcases lp_mult E q h with e | e <;> rw [e] at h1 h2 <;> simp [coeff_X, coeff_one] at h1 h2
  · refine ⟨fun hg => ?_, by omega⟩
    rw [Atlas.det, if_pos hg] at h2
    exact q.2.ne_zero (by exact_mod_cast h2.symm)
  · refine ⟨fun hg => ?_, by omega⟩
    rw [Atlas.det, if_pos hg] at h2
    exact q.2.ne_zero (by exact_mod_cast h2.symm)

/-- **The level of the form of a curve of prime conductor `p` is `p`.** -/
theorem level_eq (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (hE : PrimeConductor E p) (A : Atlas) {N : ℕ}
    (hA : A.StrongAt N) (hpoly : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q) :
    N = p := by
  apply Nat.eq_of_factorization_eq hA.pos.ne' hp.ne_zero
  intro q
  by_cases hq : q.Prime
  · by_cases hqp : q = p
    · subst hqp
      obtain ⟨hb, ht⟩ := atlas_mult E A ⟨q, hq⟩ (hpoly _) (hE.2 ⟨q, hq⟩ rfl)
      rw [hp.factorization_self]
      exact (hA.bad ⟨q, hq⟩ hb).1 ht
    · obtain ⟨hg, -⟩ := atlas_good E A ⟨q, hq⟩ (hpoly _) (hE.1 ⟨q, hq⟩ hqp)
      rw [(hA.good ⟨q, hq⟩).1 hg, Nat.factorization_eq_zero_of_not_dvd]
      exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

/-! ## 2. The coefficients -/

theorem atlas_coeff_one (A : Atlas) : A.coeff 1 = 1 := by
  simp [Atlas.coeff, Atlas.pp]

theorem atlas_coeff_prime (A : Atlas) (ℓ : Nat.Primes) : A.coeff ℓ = A.trace ℓ := by
  rw [Atlas.coeff, if_neg ℓ.2.ne_zero, ℓ.2.factorization]
  rw [finprod_eq_single _ ℓ]
  · simp [Atlas.pp]
  · intro q hq
    have : (q : ℕ) ≠ ℓ := fun h => hq (Subtype.ext h)
    simp [Finsupp.single_apply, Ne.symm this, Atlas.pp]

/-- The coefficients of a `Score` are the `q`-expansion. -/
theorem qCoeff_of_score {N : ℕ} (f : CuspForm (Gamma0 N) 2) {a : ℕ → ℂ} (hf : Score f a) (n : ℕ) :
    ModularFormClass.qCoeff f n = a n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma0 N) (f := f)
    (fun τ => by simpa [smul_eq_mul] using hf τ) n).symm

/-- **The first coefficient of `T_ℓ f` is the `ℓ`-th coefficient of `f`.** -/
theorem qCoeff_heckeT_one {N : ℕ} (f : CuspForm (Gamma0 N) 2) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    ModularFormClass.qCoeff (CuspForm.heckeTLin 2 hℓ hℓN f) 1 = ModularFormClass.qCoeff f ℓ := by
  have hΓ := one_mem_strictPeriods_Gamma0 N
  haveI : Fact (IsCusp OnePoint.infty (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 N))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have h := UpperHalfPlane.qCoeff_heckeT (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) 2 hℓ.ne_zero 1
  rw [CuspForm.coe_heckeTLin_apply, h, ModularForm.coeffHeckeT_apply, one_mul,
    if_neg (fun h => hℓ.one_lt.ne' (Nat.dvd_one.1 h)), add_zero]

/-- **The form of a curve of prime conductor `p`**: a cusp form of weight two on `Γ₀(p)` with first coefficient `1` and `ℓ`-th coefficient
`ℓ + 1 − #Ẽ(𝔽_ℓ)` at every prime `ℓ ≠ p`. -/
theorem curve_form (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (hE : PrimeConductor E p) :
    ∃ f : CuspForm (Gamma0 p) 2, ModularFormClass.qCoeff f 1 = 1 ∧
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ p → ModularFormClass.qCoeff f ℓ = ((ℓ : ℕ) : ℂ) + 1 - pts E ℓ := by
  obtain ⟨A, ⟨N, hA⟩, hpoly⟩ := LT.modularity E inferInstance
  obtain rfl := level_eq E hp hE A hA hpoly
  obtain ⟨f, hf, -⟩ := hA.cusp
  refine ⟨f, ?_, fun ℓ hℓ => ?_⟩
  · rw [qCoeff_of_score f hf, atlas_coeff_one]; simp
  · rw [qCoeff_of_score f hf, atlas_coeff_prime, (atlas_good E A ℓ (hpoly ℓ) (hE.1 ℓ hℓ)).2]
    push_cast; ring

end RH.CurveFluid

#print axioms RH.CurveFluid.level_eq
#print axioms RH.CurveFluid.curve_form
