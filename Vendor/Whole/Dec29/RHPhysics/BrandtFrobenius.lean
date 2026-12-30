import Vendor.Whole.Dec23.FltInputs.EveryLevel

/-!
# Every cusp mode of the Brandt step is a Frobenius trace of `J₀(p)`, at every prime level

Tom, 2026-12-29: "don't we have for all primes?", "okay do it if you think it's impactful". Thesis chapter 13 (§13.1.3, §13.8)
identifies the inverse local factor `det(1 − uB_q + qu²)` of the level-`p` Brandt matrix with that of `ζ(s)ζ(s − 1)∏_f L(f, s)`
through Jacquet–Langlands, checked in Sage at `p = 167`. The tree reaches the same identification at every prime level through the
FLT tree: `RH.FLTRamanujan.Levels.ramanujan_every_level_vendored` goes Deuring (the Brandt matrix is the supersingular Hecke matrix),
the toric part of `J₀(p)` at `p` (its character lattice is the degree-zero divisors on the supersingular points, with `T_ℓ` acting as
the Brandt matrix), Eichler–Shimura on `J₀(p)` (`σ² − T_ℓσ + ℓ = 0` on prime-to-`ℓ` torsion), and the Weil polynomial `P` of `X₀(p)`
mod `ℓ` (`P(σ) = 0` on that torsion, every root of norm `√ℓ`); it concludes `normPoly(P)(B) = 0` on degree-zero vectors and keeps
only the bound `λ² ≤ 4ℓ`. Here the polynomial is kept.

* **`frobenius_trace_flt`** (the twenty FLT statements as hypotheses, as in the tree's chain) and **`frobenius_trace_every_level`**
  (no hypothesis: the statements supplied by `RH.FltInputs`, as in `RH.FltInputs.ramanujan_every_level`): for every prime `p`, every
  prime `ℓ ≠ p`, there are a Frobenius `σ` at `ℓ`, a prime `r ≠ ℓ` and `P ∈ ℤ[X]` with `P(σ) = 0` on the `r`-power torsion of
  `J₀(p)` and every complex root of norm `√ℓ`, such that **every eigenvalue `μ` of the supersingular Hecke matrix `B(ℓ)` on a
  degree-zero vector is `α + ᾱ` for a root `α` of `P`**: the cusp spectrum of the level-`p` Brandt step is made of the traces of
  Frobenius eigenvalues of `J₀(p)` at `ℓ`, each real and in `[−2√ℓ, 2√ℓ]`.
* `eigen_frobenius_of_kill`: the step from the kill to the eigenvalues, for any integer matrix.

**What it does not say.** The identification of the roots of `P` with the Satake parameters `a_f(ℓ)` of the weight-two newforms of
level `p` (Eichler–Shimura's isomorphism of `S₂(Γ₀(p))` with the cotangent space of `J₀(p)`, Hecke-equivariantly) is not in this
file; `RH.Physics.adelic_lift` (`AdelicLift.lean`) states the global side for those forms.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix ComplexConjugate

namespace RH.Physics

/-! ## 1. From the kill to the eigenvalues -/

/-- A matrix that kills every integer vector of sum zero kills every complex vector of sum zero. -/
theorem kill_complex {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℤ)
    (h : ∀ D : S → ℤ, ∑ i, D i = 0 → M *ᵥ D = 0) (v : S → ℂ) (hv : ∑ i, v i = 0) :
    (M.map (Int.cast : ℤ → ℂ)) *ᵥ v = 0 := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨i0⟩⟩
  · funext a; exact isEmptyElim a
  have hcol : ∀ a i, M a i = M a i0 := by
    intro a i
    have h1 := congrFun (h (Pi.single i 1 - Pi.single i0 1) (by simp [Finset.sum_sub_distrib])) a
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply] at h1
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h1
    simpa [sub_eq_zero] using h1
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
  simp_rw [hcol a]
  rw [← Finset.mul_sum, hv, mul_zero]

/-- On an eigenvector, every integer polynomial in the matrix acts by its value at the eigenvalue. -/
theorem aeval_mulVec_eigen {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℂ) (v : S → ℂ) (μ : ℂ)
    (hev : B *ᵥ v = μ • v) (R : ℤ[X]) : aeval B R *ᵥ v = aeval μ R • v := by
  have hpow : ∀ n : ℕ, (B ^ n) *ᵥ v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction R using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, Matrix.add_mulVec, hp, hr, add_smul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow, smul_mul_assoc, one_mul, smul_assoc]

/-- **From the kill to the eigenvalues.** If every root of `P ∈ ℤ[X]` has norm `√ℓ` and `normPoly ℓ P` kills the integer
matrix `B` on vectors of sum zero, then every eigenvalue `μ` of `B` on a complex vector of sum zero is `α + ᾱ = α + ℓ/α` for a root
`α` of `P`. -/
theorem eigen_frobenius_of_kill {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (P : ℤ[X])
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (hkill : ∀ D : S → ℤ, ∑ i, D i = 0 → aeval B (RHIntake.BrandtRamanujan.normPoly (ℓ : ℤ) P) *ᵥ D = 0)
    (v : S → ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0) (μ : ℂ) (hev : (B.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    ∃ α : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot α ∧ ‖α‖ = Real.sqrt ℓ ∧ μ = α + (ℓ : ℂ) / α ∧ μ = α + conj α := by
  set R := RHIntake.BrandtRamanujan.normPoly (ℓ : ℤ) P with hRdef
  -- the kill, over `ℂ`
  have hmap : (aeval B R).map (Int.cast : ℤ → ℂ) = aeval (B.map (Int.cast : ℤ → ℂ)) R := by
    have := Polynomial.aeval_algHom_apply ((Int.castRingHom ℂ).mapMatrix (m := S)).toIntAlgHom B R
    exact this.symm
  have h1 : aeval (B.map (Int.cast : ℤ → ℂ)) R *ᵥ v = 0 := by
    rw [← hmap]; exact kill_complex _ hkill v hsum
  rw [aeval_mulVec_eigen _ v μ hev R] at h1
  have hRμ : aeval μ R = 0 := (smul_eq_zero.1 h1).resolve_right hv
  -- the two roots of `X² − μX + ℓ`
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (μ ^ 2 - 4 * (ℓ : ℂ)) two_pos
  set s := (μ + c) / 2
  set t := (μ - c) / 2
  have hst : s * t = ((ℓ : ℤ) : ℂ) := by
    simp only [s, t]; push_cast; linear_combination -hc / 4
  have hsum' : s + t = μ := by simp only [s, t]; ring
  have hN := RHIntake.BrandtRamanujan.aeval_normPoly_vendored (ℓ : ℤ) P s t hst
  rw [hsum', hRμ] at hN
  have hroot : ∀ z : ℂ, aeval z P = 0 → (P.map (Int.castRingHom ℂ)).IsRoot z := by
    intro z hz
    rw [aeval_def, algebraMap_int_eq, eval₂_eq_eval_map] at hz
    exact hz
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have key : ∀ α β : ℂ, α * β = ℓ → α + β = μ → aeval α P = 0 →
      ∃ α : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot α ∧ ‖α‖ = Real.sqrt ℓ ∧ μ = α + (ℓ : ℂ) / α ∧ μ = α + conj α := by
    intro α β hαβ hab hα
    have hn := hroots α (hroot α hα)
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hn
      exact (Real.sqrt_pos.2 hℓ0).ne hn
    have hβ : β = (ℓ : ℂ) / α := by field_simp; linear_combination hαβ
    have hconj : conj α = (ℓ : ℂ) / α := by
      have hm : α * conj α = (ℓ : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, Real.sq_sqrt hℓ0.le]; push_cast; ring
      field_simp; linear_combination hm
    exact ⟨α, hroot α hα, hn, by rw [← hab, hβ], by rw [← hab, hβ, hconj]⟩
  have hst' : s * t = (ℓ : ℂ) := by rw [hst]; push_cast; ring
  rcases mul_eq_zero.1 hN.symm with hs | ht
  · exact key s t hst' hsum' hs
  · exact key t s (by rw [mul_comm]; exact hst') (by rw [add_comm]; exact hsum') ht

/-! ## 2. At every prime level -/

open RHIntake.FLTInputs in
/-- **Every cusp mode of the Brandt step is a Frobenius trace of `J₀(p)`**, from the twenty FLT statements of
`RH.FLTRamanujan.Levels.ramanujan_every_level_vendored` (hypotheses here, discharged in `frobenius_trace_every_level`). For a prime
`p`, a valuation ring `A` of `ℚ̄` over `p` and a prime `ℓ ≠ p`: there are a valuation ring `A'` over `ℓ` with a Frobenius `σ`, a prime
`r ≠ ℓ` and `P ∈ ℤ[X]` with every complex root of norm `√ℓ` and `P(σ) = 0` on the `r`-power torsion of `J₀(p)`, such that every
eigenvalue `μ` of the supersingular Hecke matrix `B(ℓ)` on a complex vector of sum zero is `α + ᾱ` for a root `α` of `P`. -/
theorem frobenius_trace_flt
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hES : ModularCurve_frobeniusQuadratic_JZero)
    (hSMul : ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar)
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hFrob : ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ (A' : ValuationSubring (AlgebraicClosure ℚ)) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (r : ℕ) (P : ℤ[X]),
      A'.LiesOverPrime ℓ ∧ A'.IsFrobeniusAt σ ℓ ∧ r.Prime ∧ r ≠ ℓ ∧
      (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt (ℓ : ℕ)) ∧
      (∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
        aeval (DistribSMul.toAddMonoidHom (JZero p) σ).toIntLinearMap P z = 0) ∧
      ∀ (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ), v ≠ 0 → ∑ i, v i = 0 →
        ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v →
        ∃ α : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot α ∧ ‖α‖ = Real.sqrt (ℓ : ℕ) ∧ μ = α + conj α := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hℓp' : ¬ (ℓ : ℕ) ∣ p := fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h)
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := hAlgCl A
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p + ℓ + 1)
  have : Fact r.Prime := ⟨hr⟩
  have hrℓ : r ≠ ℓ := by omega
  have hrp : r ≠ p := by omega
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral :=
    fun m _ => ⟨hα (IsLocalRing.ResidueField A) 1 m, hβ (IsLocalRing.ResidueField A) 1 m⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData p
  have hKr' := hKr p data
  let := heckeModuleBar p
  obtain ⟨n, hcol, ε, hε, hn⟩ := hToric p 1 p (one_mul p).symm hp.not_dvd_one A hA data hKr' hlegs
  set B : Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℤ :=
    ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc with hBdef
  have hfam : ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ = B := by
    simp only [ssHeckeFamilyC]
    rw [if_neg hℓp]
  let Bx := heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ).transpose
    (hcol ℓ)
  have hBx : ∀ x, (Bx x : _ → ℤ) = B *ᵥ (x : _ → ℤ) := by
    intro x
    funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfam]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  let T : JZero p →+ JZero p := (heckeOperatorBar p ℓ).toAddMonoidHom
  let Tor := toricMonodromyPart (J := JZero p) p (A.inertiaSubgroupIn ℚ)
  let ι : Tor →+ JZero p := Tor.subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  let Tℓ : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen ℓ)
  have hTℓ : ∀ y, ι (Tℓ y) = T (ι y) := fun y =>
    heckeModuleBar_heckeGen_smul (hComm p) ℓ (y : JZero p)
  have hε' : ∀ y x, ε (Tℓ y) x = ε y (Bx x) := fun y x => hε ℓ y x
  have hG : ∀ m : ℕ, ∃ ζ : (IsLocalRing.ResidueField A)ˣ, IsPrimitiveRoot ζ (r ^ m) := by
    intro m
    have : NeZero ((r : ℕ) : IsLocalRing.ResidueField A) :=
      ⟨(CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p r).not.mpr
        fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField A) (r ^ m)
    exact ⟨(hζ.isUnit (pow_pos hr.pos m).ne').unit, IsPrimitiveRoot.coe_units_iff.mp hζ⟩
  obtain ⟨A', σ, hA', hσ⟩ := hFrob ℓ
  set σJ : JZero p ≃+ JZero p := DistribMulAction.toAddEquiv (JZero p) σ
  have hndvd : ¬ (ℓ : ℕ) ∣ p * r := fun h => (hℓ.dvd_mul.mp h).elim hℓp'
    fun h => hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp h).symm
  have hESr : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 → σJ (σJ z) - T (σJ z) + (ℓ : ℕ) • z = 0 := by
    intro m z hz
    have h := hES p r (hComm p) (hSMul p (hComm p)) ℓ hℓ hndvd A' hA' σ hσ z ⟨m, hz⟩
    have e : (heckeOperatorBar p ℓ) (σ • z) = heckeGen ℓ • (σ • z) :=
      (heckeModuleBar_heckeGen_smul (hComm p) ℓ (σ • z)).symm
    show σ • σ • z - heckeOperatorBar p ℓ (σ • z) + (ℓ : ℕ) • z = 0
    rw [e]
    exact h
  obtain ⟨P, hroots, hW0⟩ :=
    RHIntake.BrandtRamanujan.weil_jZero_of_flt_vendored hWeil hRedSmul hRedInj hRedIn hField hAlgCl p hℓ hℓp' hr hrℓ A' hA' σ hσ
  have hW : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
      aeval (σJ : JZero p →+ JZero p).toIntLinearMap P z = 0 := hW0
  have hR : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
      aeval T.toIntLinearMap (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) z = 0 :=
    fun m z hz => RHIntake.BrandtRamanujan.aeval_normPoly_eq_zero_of_torsion_vendored (ℓ : ℕ) P (r ^ m) σJ T (hESr m) (hW m) z hz
  have hX := RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) r
    hr.two_le T hR ι hι Tℓ hTℓ hG ε Bx hε'
  have hkillB : ∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval B (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) *ᵥ D = 0 := by
    intro D hD
    have h := RH.FLTRamanujan.Levels.coe_aeval_lattice_vendored B Bx hBx
      (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) ⟨D, mem_characterLattice.mpr hD⟩
    rw [hX] at h
    exact h.symm
  refine ⟨A', σ, r, P, hA', hσ, hr, hrℓ, hroots, hW0, fun v μ hv hsum hev => ?_⟩
  obtain ⟨α, hαP, hαn, -, hαc'⟩ := eigen_frobenius_of_kill B hℓ.pos P hroots hkillB v hv hsum μ hev
  exact ⟨α, hαP, hαn, hαc'⟩

/-- **Every cusp mode of the Brandt step is a Frobenius trace of `J₀(p)`, at every prime level, with no hypothesis**:
`frobenius_trace_flt` with its FLT statements supplied by `RH.FltInputs` (as in `RH.FltInputs.ramanujan_every_level`). -/
theorem frobenius_trace_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ (A' : ValuationSubring (AlgebraicClosure ℚ)) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (r : ℕ) (P : ℤ[X]),
      A'.LiesOverPrime ℓ ∧ A'.IsFrobeniusAt σ ℓ ∧ r.Prime ∧ r ≠ ℓ ∧
      (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt (ℓ : ℕ)) ∧
      (∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
        aeval (DistribSMul.toAddMonoidHom (JZero p) σ).toIntLinearMap P z = 0) ∧
      ∀ (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ), v ≠ 0 → ∑ i, v i = 0 →
        ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v →
        ∃ α : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot α ∧ ‖α‖ = Real.sqrt (ℓ : ℕ) ∧ μ = α + conj α :=
  frobenius_trace_flt
    RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
    RH.FltInputs.modularCurve_heckeOperatorsCommuteBar
    RH.FltInputs.modularCurve_frobeniusQuadratic_JZero
    RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
    RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
    RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
    RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
    RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
    RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
    RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed
    RH.KroneckerVanishing.modularCurve_kroneckerCongruence
    RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional
    RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional
    p hp A hA ℓ hℓp hαc hβc

end RH.Physics
