import Vendor.Whole.Dec24.OggTheorem.DeuringEichler
import Vendor.Whole.Dec23.FltInputs.OggFrobenius
import Vendor.Whole.Dec24.HeckeMatchLevelOne.OggPlaces

/-!
# Ogg's theorem in the rings and on the shtuka

`RH.OggTheorem.oggCurves` (every supersingular `j` lies in `𝔽_p` exactly when `p` is one of the 15 primes of
`monsterPrimes`) read in the two other places the tree states it:

* `oggRings`: `RH.OggShtuka.OggRings`, in the maximal orders of the definite quaternion algebra ramified exactly at `p`.
* `flipTrivial_iff_monster`: on the shtuka at level 1, over an algebraically closed field algebraic over `𝔽_p`.

On the proof path: the shtuka's Frobenius at its own prime, read against the Monster.
-/

set_option autoImplicit false

namespace RH.OggTheorem

/-- **Ogg in the rings.** For the definite quaternion algebra ramified exactly at `p`, every maximal order contains a
square root of `−p` exactly when `p ∈ monsterPrimes`. It is `oggCurves` through Deuring's criterion
(`RH.FltInputs.deuringFrobenius`) and Deuring's correspondence
(`RH.FltInputs.OggShtuka.oggRings_of_deuring_of_curves`). On the proof path: the shtuka's trivial flip read in the
endomorphism rings. -/
theorem oggRings : RH.OggShtuka.OggRings :=
  RH.FltInputs.OggShtuka.oggRings_of_deuring_of_curves oggCurves

/-- **Ogg on the shtuka, over the fields algebraic over `𝔽_p`.** At level 1, over an algebraically closed field `K`
algebraic over `𝔽_p`, Frobenius fixes every supersingular place exactly when `p ∈ monsterPrimes`. It is `oggCurves`
through `RH.HeckeMatchLevelOne.oggAlg_iff_oggCurves`. On the proof path: the statement `RH.OggShtuka.Ogg` at these
fields. -/
theorem flipTrivial_iff_monster (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    [DecidableEq K] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (data : ModularCurve.ModularPolynomialData p) (hKr : ModularCurve.KroneckerCongruence p data) :
    RH.OggShtuka.FlipTrivial p K 1 data hKr ↔ p ∈ RH.Thesis.PackingMass.monsterPrimes :=
  RH.HeckeMatchLevelOne.oggAlg_iff_oggCurves.2 oggCurves p K data hKr

end RH.OggTheorem
