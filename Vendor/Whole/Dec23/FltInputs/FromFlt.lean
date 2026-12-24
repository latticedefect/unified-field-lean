import Definitions.Def_U64_ModularCurve_ssPlaces_finite
import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Vendor.Whole.Nov19.FltRamanujan.ModularCurve_ssPlaces_nonempty
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_finite
import Vendor.FLT.Theorems.Thm_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Vendor.FLT.Theorems.Thm_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_nonempty
import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar
import Vendor.FLT.Theorems.Thm_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Vendor.FLT.Theorems.Thm_ModularCurve_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Vendor.FLT.Theorems.Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
import Vendor.FLT.Theorems.Thm_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
import Vendor.FLT.Theorems.Thm_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Vendor.FLT.Theorems.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero
import Vendor.FLT.Theorems.Thm_ModularCurve_frobeniusQuadratic_JZero
import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC

universe u

namespace RH.FltInputs

/-- For a prime `q`, a level `N ≠ 0` and an algebraically closed field `K` of characteristic `q`, the set
`ModularCurve.ssPlaces q N K` of supersingular places is finite: the input `RHIntake.FLTInputs.ModularCurve_ssPlaces_finite`,
with no hypothesis, as `ModularCurve.ssPlaces_finite` of the FLT tree states it. On the proof path: the supersingular
places index the finite family that `ssHeckeMatrixC` and the width balance sum over. -/
theorem modularCurve_ssPlaces_finite : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{u} :=
  @ModularCurve.ssPlaces_finite

/-- For `q` prime not dividing `N ≠ 0` and an algebraically closed field `k` of characteristic `q`, there is a
supersingular place: the input `RHIntake.FLTInputs.ModularCurve_ssPlaces_nonempty`, with no hypothesis, as
`ModularCurve.ssPlaces_nonempty` of the FLT tree states it. On the proof path: the cascade level built on the
supersingular places is not empty. -/
theorem modularCurve_ssPlaces_nonempty : RHIntake.FLTInputs.ModularCurve_ssPlaces_nonempty.{u} :=
  @ModularCurve.ssPlaces_nonempty

/-- For `q` prime not dividing `N ≠ 0`, `K` algebraically closed of characteristic `q`, and a supersingular place `w`
of the modular function field over `K`, the width `placeWidthChar q N w` is at least 1: the input
`RHIntake.FLTInputs.ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces`, with no hypothesis, as
`ModularCurve.one_le_placeWidthChar_of_mem_ssPlaces` of the FLT tree states it. On the proof path: the widths are
positive, so their inverses are the masses of the supersingular family. -/
theorem modularCurve_one_le_placeWidthChar_of_mem_ssPlaces :
    RHIntake.FLTInputs.ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{u} :=
  @ModularCurve.one_le_placeWidthChar_of_mem_ssPlaces

/-- When the Hecke operators commute with Galois on the function field (`ModularCurve.HeckeOperatorsCommuteBar N`),
the action of `Gal(ℚ̄/ℚ)` on `J₀(N)` commutes with that of the Hecke algebra: the input
`RHIntake.FLTInputs.ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar`, with no hypothesis, as
`ModularCurve.smulCommClass_JZero_of_heckeOperatorsCommuteBar` of the FLT tree states it. On the proof path: it is the
input to Eichler–Shimura on `J₀(N)`. -/
theorem modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar :
    RHIntake.FLTInputs.ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar :=
  @ModularCurve.smulCommClass_JZero_of_heckeOperatorsCommuteBar

/-- For every level `M ≠ 0`, the `q`-expansion function field of `Γ₀(M)` over `ℚ` is `modularFunctionFieldFull M`: the
input `RHIntake.FLTInputs.ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull`, with no hypothesis, as
`ModularCurve.qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` of the FLT tree states it. On the proof path: it is
the function field `J₀(M)` is built on. -/
theorem modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull :
    RHIntake.FLTInputs.ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull :=
  @ModularCurve.qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull

/-- For every level `N ≠ 0`, the Hecke operators `heckeOperatorBar N ℓ` on `J₀(N)` commute with each other
(`ModularCurve.HeckeOperatorsCommuteBar N`): the input `RHIntake.FLTInputs.ModularCurve_heckeOperatorsCommuteBar`, with no
hypothesis, as `ModularCurve.heckeOperatorsCommuteBar` of the FLT tree states it. On the proof path: `heckeGen ℓ` acts on
`J₀(N)` as `T_ℓ`, and it is the hypothesis of `modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar`. -/
theorem modularCurve_heckeOperatorsCommuteBar : RHIntake.FLTInputs.ModularCurve_heckeOperatorsCommuteBar :=
  @ModularCurve.heckeOperatorsCommuteBar

/-- For `ℓ` prime not dividing `M`, a valuation ring `A` of `ℚ̄` over `ℓ` whose residue field has characteristic `ℓ`, the
reduction inputs of `J_H(M)` at `A`, and `σ` a Frobenius at `ℓ` for `A`: reducing `σ • z` mod `ℓ` is applying the
`ℓ`-Frobenius pushforward to the reduction of `z`. The input
`RHIntake.FLTInputs.ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt`, with no hypothesis, as
`ModularCurve.reductionQExpModL_gammaH_smul_of_isFrobeniusAt` of the FLT tree states it. On the proof path: reduction
mod `ℓ` carries a Frobenius at `ℓ` to the Frobenius of the curve mod `ℓ`, for Eichler–Shimura and Weil. -/
theorem modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt :
    RHIntake.FLTInputs.ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt :=
  @ModularCurve.reductionQExpModL_gammaH_smul_of_isFrobeniusAt

/-- For a supersingular elliptic curve `X₀` over an algebraically closed field of characteristic `q'` and a maximal order `Λ` of the definite quaternion algebra ramified exactly at `q'` that is its endomorphism ring, the class set of `Λ` is in bijection with the supersingular places of level 1, by kernel ideals: the input `RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`, with no hypothesis, as `CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` of the FLT tree states it. On the proof path: the Čerednik–Drinfeld matching of the Brandt side with the supersingular places. -/
theorem cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring :
    RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring :=
  @CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring

/-- For primes `s ≠ q'` not dividing `M`, the width-weighted correspondence of `β` then `α` from `w₀` to `w'` equals the width-weighted correspondence of `α` then `β` from `w'` to `w₀`: the input `RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime`, with no hypothesis, as `ModularCurve.placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime` of the FLT tree states it. On the proof path: the width balance that makes the supersingular Hecke matrix symmetric for the width inner product. -/
theorem modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime :
    RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{u} :=
  @ModularCurve.placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime

/-- For primes `s ≠ q'` not dividing `M`, the width-weighted correspondence of `α` then `β` is symmetric in the two places: the input `RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime`, with no hypothesis, as `ModularCurve.placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime` of the FLT tree states it. On the proof path: the second width balance of the supersingular Hecke matrix. -/
theorem modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime :
    RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{u} :=
  @ModularCurve.placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime

/-- Every maximal order of the definite quaternion algebra ramified exactly at `q'` is the endomorphism ring of a supersingular elliptic curve over an algebraically closed field of characteristic `q'`: the input `RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, with no hypothesis, as `WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` of the FLT tree states it. On the proof path: Deuring's correspondence, the abbrev `RH.OggShtuka.DeuringEvery`. -/
theorem weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder :
    RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder :=
  @WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-- For `ℓ` prime not dividing `M` and a valuation ring of `ℚ̄` over `ℓ`, the function field of `X_H(M)` over the residue field is finite over a transcendental element, and the reduction inputs of `J_H(M)` at `A` hold: the input `RHIntake.FLTInputs.ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd`, with no hypothesis, as `ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` of the FLT tree states it. On the proof path: the reduction of `J_H(M)` mod `ℓ`, for Eichler–Shimura and Weil. -/
theorem modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd :
    RHIntake.FLTInputs.ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd :=
  @ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd

/-- For `ℓ` prime not dividing `M` and `m` prime to `ℓ`, an `m`-torsion point of `J_H(M)` whose reduction mod `ℓ` is zero is zero: the input `RHIntake.FLTInputs.ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero`, with no hypothesis, as `ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero` of the FLT tree states it. On the proof path: reduction mod `ℓ` is injective on prime-to-`ℓ` torsion, for Eichler–Shimura and Weil. -/
theorem modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero :
    RHIntake.FLTInputs.ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero :=
  @ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero

/-- Eichler–Shimura on `J₀(N)`: when the Hecke operators on `J₀(N)` commute and Galois commutes with the Hecke algebra, a
Frobenius at a good prime `p` satisfies `σ² − T_p σ + p = 0` on the prime-power torsion (`ModularCurve.FrobeniusQuadratic`):
the input `RHIntake.FLTInputs.ModularCurve_frobeniusQuadratic_JZero`, with no hypothesis, as
`ModularCurve.frobeniusQuadratic_JZero` of the FLT tree states it. On the proof path: Eichler–Shimura, which with Weil gives
the Ramanujan bound on the Hecke eigenvalues of `J₀(N)`. -/
theorem modularCurve_frobeniusQuadratic_JZero : RHIntake.FLTInputs.ModularCurve_frobeniusQuadratic_JZero :=
  @ModularCurve.frobeniusQuadratic_JZero

/-- Weil for the curve of `Γ` mod `p`: over an algebraically closed `K` of characteristic `p`, when the `q`-expansion
function field of `Γ` is finite over a transcendental element, there is a monic `P ∈ ℤ[X]` of degree `2g` with `P(0) = p^g`
that kills the `ℓ`-power torsion of `Pic⁰` under the `p`-Frobenius pushforward for every prime `ℓ ≠ p`, and every complex root
of `P` has absolute value `√p`: the input `RHIntake.FLTInputs.ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt`, with no hypothesis, as
`ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` of the FLT tree states it.
On the proof path: with Eichler–Shimura, the Ramanujan bound `|a_p| ≤ 2√p` on `J₀(N)`. -/
theorem modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt :
    RHIntake.FLTInputs.ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{u} :=
  @ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt

/-- The toric part at `p` for the level `Lp = L·p`, `p ∤ L`: for a valuation ring `A` of `ℚ̄` over `p` and the supersingular
places mod `p`, there are column sums `n ℓ` of the supersingular Hecke matrices `ssHeckeFamilyC` and an isomorphism of the
toric monodromy part of `J₀(Lp)` at the inertia of `A` with the character group of the supersingular places, carrying
`T_ℓ` to the supersingular Hecke matrix (the Cartier anchor): the input `RHIntake.FLTInputs.ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`, with no hypothesis, as
`ModularCurve.exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` of the FLT tree states it. On the proof path: the
toric part of `J₀` at `p` is `Hom(X, κ̄ˣ)` with `T_ℓ` acting by the supersingular Hecke matrix, which joins the Brandt side
to `J₀`. -/
theorem modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC :
    RHIntake.FLTInputs.ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC :=
  @ModularCurve.exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC

end RH.FltInputs
