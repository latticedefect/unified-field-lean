import Vendor.Nov19.FLTRamanujanLevels
import Vendor.Whole.Dec23.FltInputs.FromFlt
import Vendor.Whole.Dec23.FltInputs.ResidueFields
import Vendor.Whole.Dec23.FltInputs.FrobeniusPlace
import Vendor.Whole.Dec23.FltInputs.CorrespondenceSingle
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral
import Vendor.Whole.Dec23.FltInputs.PrincipalRoof
import Vendor.Whole.Dec18.TurokCmHartnollMp.KroneckerDoors

open ModularCurve

namespace RH.FltInputs

/-- For a prime `p`, a valuation ring `A` of `ℚ̄` over `p` and a prime `ℓ ≠ p` with both degeneracy maps of level 1 integral
over the residue field, there is a half-step family on the supersingular places of level 1 mod `p` whose counts are the
transposed supersingular Hecke matrix `ssHeckeMatrixC p κ 1 ℓ`, whose masses are the inverse widths `1 / placeWidthChar`, and
which satisfies the Ramanujan bound. It is `RH.FLTRamanujan.Levels.ramanujan_every_level_vendored` with its nineteen FLT
inputs supplied by the theorems of `RH.FltInputs` and `RH.KroneckerVanishing.modularCurve_kroneckerCongruence`, so it has no
FLT hypothesis. On the proof path: the Brandt side of the Brandt routes (sites, tower, the Brandt–Banach door) at every
prime level, where the record had it at the certified levels only. -/
theorem ramanujan_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧ F.Ramanujan :=
  RH.FLTRamanujan.Levels.ramanujan_every_level_vendored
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
    p hp A hA ℓ hℓp hαc hβc

end RH.FltInputs
