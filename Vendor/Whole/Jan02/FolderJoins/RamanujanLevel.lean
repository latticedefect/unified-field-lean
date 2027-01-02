import Vendor.Whole.Dec23.FltInputs.EveryLevel

/-!
# Ramanujan's bound for the supersingular networks at every level `L`, with no hypothesis

Tom, 2027-01-02: "Yes, prove it" (item 1 of `dag/plans/2027-01-02_folder_comparison.md`).

**What the tree had.** `RH.FltInputs.ramanujan_every_level`: at every prime `p` the network of the supersingular curves of level 1 satisfies
Ramanujan's bound at every prime `ℓ ≠ p`, from nineteen theorems of the Fermat tree (`RH.FLTRamanujan.Levels.ramanujan_every_level_vendored`, on
`J₀(p)`). Each of the nineteen is stated by the Fermat tree at every level: the toric part of `J₀(Lp)` at `p` against the character lattice of the
supersingular places of `X₀(L)` (`p ∤ L`), Eichler–Shimura and the Weil polynomial on `J₀(N)` for `ℓ ∤ N`, the two width statements at every
level `M` with `ℓ, p ∤ M`, the widths and the principal divisors.

* `ssHeckeMatrixC_balance_level`: weighted by the widths of level `L` the supersingular Hecke matrix is symmetric.
* `ramanujan_level_of`: the proof of the prime-level theorem with `J₀(Lp)` in place of `J₀(p)`, the nineteen as hypotheses.
* **`ramanujan_level`**: with the nineteen supplied, no hypothesis. For every prime `p`, every `L` with `p ∤ L` and every prime `ℓ ≠ p`, `ℓ ∤ L`:
  the half-step family on the supersingular places of `X₀(L)` mod `p`, counts the transposed `ssHeckeMatrixC p κ L ℓ`, masses `1/placeWidthChar`,
  satisfies Ramanujan's bound. These are the networks of the Eichler orders of level `L` (`RH.FibreCount`).

**Triviality check.** The mathematics is Deligne's bound in weight two (Eichler, Shimura, Igusa, Weil) at level `Lp`, through the toric part;
the proof is the prime-level one with its level changed. New in the tree: the networks of every Eichler order, not only of maximal ones.
**Not here.** `ℓ ∣ L`, where the step is `U_ℓ`, not a half-step family with `ℓ + 1` out of every place.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

namespace RH.FolderJoins

open RHIntake.FLTInputs RH.FLTRamanujan.Levels in
/-- Weighted by the place widths of level `L`, the supersingular Hecke matrix at `ℓ ∤ L` is symmetric. -/
theorem ssHeckeMatrixC_balance_level (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] [IsAlgClosed K] [DecidableEq K]
    (L : ℕ) [NeZero L] (hpL : ¬ p ∣ L) (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (hℓL : ¬ ℓ ∣ L)
    [AlgebraicCurve.HasPrincipalDivisors K ↥(charLDegeneracyRoof K L ℓ)]
    (hα : (heckeAlphaC K L ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC K L ℓ).toRingHom.IsIntegral)
    (y x : ↥(ssPlaces p L K)) :
    (placeWidthChar p L y.1 : ℤ) * ssHeckeMatrixC p K L ℓ hα hβ y x =
      (placeWidthChar p L x.1 : ℤ) * ssHeckeMatrixC p K L ℓ hα hβ x y := by
  rw [ssHeckeMatrixC_apply_vendored hCorr, ssHeckeMatrixC_apply_vendored hCorr,
    hWexch L ℓ p hℓ hℓp hpL hℓL hα hβ x.1 y.1, hWexch L ℓ p hℓ hℓp hpL hℓL hα hβ y.1 x.1]
  exact hWcomm L ℓ p hℓ hℓp hpL hℓL hα hβ x.1 y.1

open RHIntake.FLTInputs RH.FLTRamanujan.Levels in
/-- **Ramanujan at every level, from the nineteen statements of the Fermat tree.** -/
theorem ramanujan_level_of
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
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) (hp : p.Prime) (L : ℕ) [NeZero L] (hpL : ¬ p ∣ L)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) (hℓL : ¬ (ℓ : ℕ) ∣ L) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p L (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p L i.1 : ℝ)) ∧ F.Ramanujan := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (L * p) := ⟨mul_ne_zero (NeZero.ne L) hp.ne_zero⟩
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hℓp' : ¬ (ℓ : ℕ) ∣ p := fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h)
  have hℓLp : ¬ (ℓ : ℕ) ∣ L * p := fun h => (hℓ.dvd_mul.mp h).elim hℓL hℓp'
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := hAlgCl A
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p + ℓ + 1)
  have : Fact r.Prime := ⟨hr⟩
  have hrℓ : r ≠ ℓ := by omega
  have hrp : r ≠ p := by omega
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) L m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) L m).toRingHom.IsIntegral :=
    fun m _ => ⟨hα (IsLocalRing.ResidueField A) L m, hβ (IsLocalRing.ResidueField A) L m⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData p
  have hKr' := hKr p data
  let := heckeModuleBar (L * p)
  obtain ⟨n, hcol, ε, hε, hn⟩ := hToric p L (L * p) rfl hpL A hA data hKr' hlegs
  set B : Matrix ↥(ssPlaces p L (IsLocalRing.ResidueField A)) ↥(ssPlaces p L (IsLocalRing.ResidueField A)) ℤ :=
    ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hαc hβc with hBdef
  have hfam : ssHeckeFamilyC p (IsLocalRing.ResidueField A) L data hKr' hlegs ℓ = B := by
    simp only [ssHeckeFamilyC]
    rw [if_neg hℓp]
  have hcol' : ∀ i, ∑ j, B j i = (ℓ : ℤ) + 1 := by
    intro i
    have h := hcol ℓ i
    rw [hn ℓ hℓLp, hfam] at h
    simpa only [Matrix.transpose_apply] using h
  let Bx := heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField A) L data hKr' hlegs ℓ).transpose
    (hcol ℓ)
  have hBx : ∀ x, (Bx x : _ → ℤ) = B *ᵥ (x : _ → ℤ) := by
    intro x
    funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfam]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  let T : JZero (L * p) →+ JZero (L * p) := (heckeOperatorBar (L * p) ℓ).toAddMonoidHom
  let Tor := toricMonodromyPart (J := JZero (L * p)) p (A.inertiaSubgroupIn ℚ)
  let ι : Tor →+ JZero (L * p) := Tor.subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  let Tℓ : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen ℓ)
  have hTℓ : ∀ y, ι (Tℓ y) = T (ι y) := fun y =>
    heckeModuleBar_heckeGen_smul (hComm (L * p)) ℓ (y : JZero (L * p))
  have hε' : ∀ y x, ε (Tℓ y) x = ε y (Bx x) := fun y x => hε ℓ y x
  have hG : ∀ m : ℕ, ∃ ζ : (IsLocalRing.ResidueField A)ˣ, IsPrimitiveRoot ζ (r ^ m) := by
    intro m
    have : NeZero ((r : ℕ) : IsLocalRing.ResidueField A) :=
      ⟨(CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p r).not.mpr
        fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField A) (r ^ m)
    exact ⟨(hζ.isUnit (pow_pos hr.pos m).ne').unit, IsPrimitiveRoot.coe_units_iff.mp hζ⟩
  obtain ⟨A', σ, hA', hσ⟩ := hFrob ℓ
  set σJ : JZero (L * p) ≃+ JZero (L * p) := DistribMulAction.toAddEquiv (JZero (L * p)) σ
  have hndvd : ¬ (ℓ : ℕ) ∣ L * p * r := fun h => (hℓ.dvd_mul.mp h).elim hℓLp
    fun h => hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp h).symm
  have hESr : ∀ (m : ℕ) (z : JZero (L * p)), (r ^ m) • z = 0 → σJ (σJ z) - T (σJ z) + (ℓ : ℕ) • z = 0 := by
    intro m z hz
    have h := hES (L * p) r (hComm (L * p)) (hSMul (L * p) (hComm (L * p))) ℓ hℓ hndvd A' hA' σ hσ z ⟨m, hz⟩
    have e : (heckeOperatorBar (L * p) ℓ) (σ • z) = heckeGen ℓ • (σ • z) :=
      (heckeModuleBar_heckeGen_smul (hComm (L * p)) ℓ (σ • z)).symm
    show σ • σ • z - heckeOperatorBar (L * p) ℓ (σ • z) + (ℓ : ℕ) • z = 0
    rw [e]
    exact h
  obtain ⟨P, hroots, hW0⟩ :=
    RHIntake.BrandtRamanujan.weil_jZero_of_flt_vendored hWeil hRedSmul hRedInj hRedIn hField hAlgCl (L * p) hℓ hℓLp hr hrℓ
      A' hA' σ hσ
  have hW : ∀ (m : ℕ) (z : JZero (L * p)), (r ^ m) • z = 0 →
      aeval (σJ : JZero (L * p) →+ JZero (L * p)).toIntLinearMap P z = 0 := hW0
  have hR : ∀ (m : ℕ) (z : JZero (L * p)), (r ^ m) • z = 0 →
      aeval T.toIntLinearMap (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) z = 0 :=
    fun m z hz => RHIntake.BrandtRamanujan.aeval_normPoly_eq_zero_of_torsion_vendored (ℓ : ℕ) P (r ^ m) σJ T (hESr m)
      (hW m) z hz
  have hX := RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) r
    hr.two_le T hR ι hι Tℓ hTℓ hG ε Bx hε'
  have hkillB : ∀ D : ↥(ssPlaces p L (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval B (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) *ᵥ D = 0 := by
    intro D hD
    have h := coe_aeval_lattice_vendored B Bx hBx (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P)
      ⟨D, mem_characterLattice.mpr hD⟩
    rw [hX] at h
    exact h.symm
  let w : ↥(ssPlaces p L (IsLocalRing.ResidueField A)) → ℕ+ := fun i => ⟨placeWidthChar p L i.1, hWpos hpL i.2⟩
  have hℓκ : ((ℓ : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff _ p] at h
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm
  have hLκ : ((L : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff _ p] at h
    exact hpL h
  have := hPD (IsLocalRing.ResidueField A) L ℓ hLκ hℓκ
  have hsymm : ∀ i j, (w i : ℤ) * B i j = (w j : ℤ) * B j i := fun i j =>
    ssHeckeMatrixC_balance_level hCorr hWcomm hWexch p L hpL ℓ hℓ hℓp hℓL hαc hβc i j
  have hT : ∀ i j, 0 ≤ B i j := fun i j => ssHeckeMatrixC_nonneg_vendored p L ℓ hαc hβc i j
  refine ⟨RH.FLTRamanujan.familyOf ℓ B hT w hsymm hcol', rfl, fun i j => ?_, fun i => rfl, ?_⟩
  · show (((B j i).toNat : ℕ) : ℤ) = B j i
    exact Int.toNat_of_nonneg (hT j i)
  · exact ramanujan_of_normPoly_vendored _ P hℓ.pos hroots
      (RH.FLTRamanujan.familyOf_kill_vendored ℓ B hT w hsymm hcol' _ hkillB)

open RH.FltInputs in
/-- **Ramanujan's bound for the supersingular network of every level `L`, at every prime `ℓ ∤ Lp`**, with no hypothesis. -/
theorem ramanujan_level (p : ℕ) (hp : p.Prime) (L : ℕ) [NeZero L] (hpL : ¬ p ∣ L)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) (hℓL : ¬ (ℓ : ℕ) ∣ L) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p L (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p L i.1 : ℝ)) ∧ F.Ramanujan :=
  ramanujan_level_of
    modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
    modularCurve_heckeOperatorsCommuteBar
    modularCurve_frobeniusQuadratic_JZero
    modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
    modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
    modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
    modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
    modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
    modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
    valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
    valuationSubring_isAlgClosed_residueField_of_isAlgClosed
    RH.KroneckerVanishing.modularCurve_kroneckerCongruence
    modularCurve_heckeAlphaCIntegral_unconditional
    modularCurve_heckeBetaCIntegral_unconditional
    algebraicCurve_divisor_correspondence_single
    modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
    modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
    modularCurve_one_le_placeWidthChar_of_mem_ssPlaces
    modularCurve_hasPrincipalDivisors_charLDegeneracyRoof
    p hp L hpL A hA ℓ hℓp hℓL hαc hβc

end RH.FolderJoins

#print axioms RH.FolderJoins.ramanujan_level
