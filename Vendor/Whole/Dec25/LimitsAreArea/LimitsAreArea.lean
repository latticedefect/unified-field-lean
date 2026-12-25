import Vendor.Whole.Dec25.LimitsAreArea.Weyl
import Vendor.Whole.Dec25.LimitsAreArea.Lindenstrauss

/-!
# `LimitsAreArea`, Root I's open input for the classical limit: what is joined

`ClassicalLimit.LimitsAreArea` (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean:68`, a field of
`RH.GravityLaw.Root.OpenInputs`): every weak limit of the densities `|ψ_j|² dA` of the Hecke waves is a multiple of the area.
With `NoEscape` it gives `QuantumUniqueErgodicity` (`que_of_lindenstrauss_soundararajan`, `ClassicalLimit.lean:175`).

`limits_are_area_joins` collects what this folder proves, with no hypothesis:
1. `LimitsAreArea ↔ LimitsOnTest` (test functions of compact support, Riesz–Markov–Kakutani uniqueness);
2. Lindenstrauss's own vague form gives it, and quantum unique ergodicity gives both: `VagueLimitsAreArea → LimitsAreArea`,
   `QuantumUniqueErgodicity → VagueLimitsAreArea`;
3. the Weyl criterion of the even spectrum: `EvenWeylDensity → EisensteinPartR → CuspPart → LimitsAreArea`, and with
   `NoEscape` quantum unique ergodicity;
4. the Eisenstein part is a statement on the waves' Fourier coefficients, `EisensteinPart ↔ EisensteinCoeff`, by the
   Rankin–Selberg unfolding of an incomplete Eisenstein series (`wave_incEis_unfold`, of which Shimura's `shimura_unfold`
   is the profile `y^σ`);
5. at every prime the Hecke eigenvalues satisfy `b(p²) = b(p)² − 1` and `|b(p)| ≥ ½ ∨ |b(p²)| ≥ ¾` (`hecke_dichotomy`).

The smallest set of named Props from which `LimitsAreArea` is proved here is the single Prop `VagueLimitsAreArea`, which is
Lindenstrauss's Theorem as published (for vague limits); the analytic route uses the three Props `EvenWeylDensity`,
`EisensteinPartR`, `CuspPart`. The measure-theoretic route is stated in `Lindenstrauss.lean` (`MicrolocalLift`,
`BourgainLindenstrauss`, `MeasureRigidity`), without the join to `LimitsAreArea`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open RH.GravityLaw.ClassicalLimit

/-- **What is joined for `LimitsAreArea`.** -/
theorem limits_are_area_joins :
    (LimitsAreArea ↔ LimitsOnTest) ∧
    (VagueLimitsAreArea → LimitsAreArea) ∧
    (QuantumUniqueErgodicity → VagueLimitsAreArea) ∧
    (QuantumUniqueErgodicity → LimitsAreArea) ∧
    (EvenWeylDensity → EisensteinPartR → CuspPart → LimitsAreArea) ∧
    (EvenWeylDensity → EisensteinPartR → CuspPart → NoEscape → QuantumUniqueErgodicity) ∧
    (VagueLimitsAreArea → NoEscape → QuantumUniqueErgodicity) ∧
    (EisensteinPart ↔ EisensteinCoeff) :=
  ⟨limitsAreArea_iff_test, limitsAreArea_of_vague, vague_of_que, limitsAreArea_of_que, limitsAreArea_of_weyl,
    fun hD hE hC hS => que_of_lindenstrauss_soundararajan (limitsAreArea_of_weyl hD hE hC) hS, que_of_vague_noEscape,
    eisensteinPart_iff_coeff⟩

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.limits_are_area_joins
