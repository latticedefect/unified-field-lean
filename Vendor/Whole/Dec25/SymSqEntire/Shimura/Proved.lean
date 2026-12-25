import Vendor.Whole.Dec25.SymSqEntire.Shimura.Assembly
import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussTwist
import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussSign
import Vendor.Whole.Dec25.SymSqEntire.Shimura.OddLocal
import Vendor.Whole.Dec25.SymSqEntire.Shimura.TwoPart
import Vendor.Whole.Dec25.SymSqEntire.Shimura.ZeroSeries
import Vendor.Whole.Dec25.SymSqEntire.Shimura.CoprimeSeries
import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussJoin

/-!
# `SymSqEntire`: the completed symmetric square of every odd Hecke wave is entire, with nothing assumed

By Shimura's integral (1975, for holomorphic forms) in the Maass case (Gelbart–Jacquet 1978 is the published source; the
lift to `GL₃` is not proved here). Odd waves of level one only, as `HeckeWave` has oddness as a field. Three independent
checkers of the whole chain confirmed the theorem on 2026-12-25.

This module only composes. It proves Root I's input `RH.GravityLaw.WaveRamanujan.SymSqEntire`
(`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/SymSq.lean`, the field `symSq_entire` of `RH.GravityLaw.Root.OpenInputs`) from
the fourteen results of this folder, each written by one agent to the interfaces `Interface.lean` and `GaussInterface.lean`
and each confirmed by an independent checker on 2026-12-25:

* Shimura's integral (`Interface.lean`): `thetaMultiplier`, `unfolding`, `foldedHolomorphy`, `zeroMode`, `localFactors`,
  `eisFourier`, `join`; assembled in `Assembly.lean` as `symSqEntire_of_factor : EisArithZero → EisArithNonzero → SymSqEntire`.
* The arithmetic of the Eisenstein coefficients (`GaussInterface.lean`): `gaussTwist`, `gaussSign` (Gauss's sign of the
  quadratic Gauss sum at every odd prime, from Hecke's functional equation for `ℚ(ζ_p)`), `oddLocal`, `twoPart`, `zeroSeries`,
  `coprimeSeries`, `gaussJoin`; composed by `eisArith_of_gaussPieces`.

New here: nothing but the two compositions below. What they say is new for the tree: `SymSqEntire` had been an open input.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura

/-- **The coefficients of the half-integral weight Eisenstein series are quadratic `L`-values**: the two identities of
`EisArith.lean`, with nothing assumed. -/
theorem eisArith_factor : EisArithZero ∧ EisArithNonzero :=
  eisArith_of_gaussPieces gaussTwist gaussSign oddLocal twoPart zeroSeries coprimeSeries gaussJoin

/-- The sixth piece of Shimura's integral. -/
theorem eisArith : EisArith := eisArith_of_factor eisArith_factor.1 eisArith_factor.2

/-- **`SymSqEntire`, with nothing assumed.** For every odd Hecke wave of the table and every `C₁ ≠ 0` there is an entire
function that agrees with the completed symmetric-square `L`-function `symSqΛ C₁` at every `w ∉ {0, 1}` with `ξ(w) ≠ 0`. -/
theorem symSqEntire : RH.GravityLaw.WaveRamanujan.SymSqEntire :=
  symSqEntire_of_factor eisArith_factor.1 eisArith_factor.2

/-- The same in the series form of `Series.lean`. -/
theorem symSqSeriesEntire : SymSqSeriesEntire :=
  symSqSeriesEntire_of_factor eisArith_factor.1 eisArith_factor.2

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.eisArith_factor
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.eisArith
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqSeriesEntire
