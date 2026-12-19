import Vendor.Whole.Dec18.TurokCmHartnollMp.KroneckerVanishing
import Vendor.Whole.Dec14.MixedEichlerShimura.KroneckerRoots
import Definitions.Def_U64_ModularCurve_kroneckerCongruence

/-!
# Kronecker's congruence into the record's doors

`kroneckerCongruence` proves the FLT input `RHIntake.FLTInputs.ModularCurve_kroneckerCongruence`
(`modularCurve_kroneckerCongruence`). That input is the hypothesis `hKr` of the Brandt–Ramanujan statements, the Ogg
and Čerednik–Drinfeld doors, and the mixed Eichler–Shimura chain. With it, the congruence relation on points,
`T_ℓ ≡ Fr_* + Fr^*` at every place over `ℓ`, holds with no hypothesis (`roots_kroneckerFibre_residue'`).
-/

namespace RH.KroneckerVanishing

open Polynomial ModularCurve IsLocalRing

/-- **The FLT input `ModularCurve_kroneckerCongruence`, proved**: for every prime `ℓ` and every
`ModularPolynomialData ℓ`, `Φ_ℓ ≡ (Y^ℓ − X)(Y − X^ℓ) mod ℓ`. On the proof path it discharges the hypothesis
`hKr : ModularCurve_kroneckerCongruence` wherever the record's statements carry it. -/
theorem modularCurve_kroneckerCongruence : RHIntake.FLTInputs.ModularCurve_kroneckerCongruence :=
  fun _ _ data => kroneckerCongruence data

/-- **The congruence relation on points, with no hypothesis: `T_ℓ ≡ Fr_* + Fr^*`.** At a place `A` of an algebraically
closed field over `ℓ`, with `a ∈ A` and `c^ℓ = ā`, the `ℓ + 1` roots of `Φ_ℓ(a, Y)` reduce to `ā^ℓ` once and to `c`
`ℓ` times. On the proof path it is `RH.MixedEichlerShimura.roots_kroneckerFibre_residue` with Kronecker's congruence
supplied, the step of Eichler–Shimura from characteristic `0` to the special fibre. -/
theorem roots_kroneckerFibre_residue' {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K) {ℓ : ℕ}
    [NeZero ℓ] [Fact ℓ.Prime] [CharP (ResidueField A) ℓ] (data : ModularPolynomialData ℓ) (a : A)
    {c : ResidueField A} (hc : c ^ ℓ = residue A a) :
    (RH.MixedEichlerShimura.kroneckerFibre A data a).roots.map (residue A) = {residue A a ^ ℓ} + ℓ • {c} :=
  RH.MixedEichlerShimura.roots_kroneckerFibre_residue A data (kroneckerCongruence data) a hc

end RH.KroneckerVanishing
