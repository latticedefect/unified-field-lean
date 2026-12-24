import Vendor.Whole.Dec23.FltInputs.Applied

/-!
# The Ogg doors with both halves of Deuring supplied

`RH.OggShtuka.DeuringEnd` is `RH.FltInputs.OggShtuka.deuringEnd_of_flt` and `RH.OggShtuka.DeuringEvery` is
`RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`. Each theorem here is a
theorem of `Vendor.Whole.Dec14.OggShtuka.OggDeuring` with these supplied.
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra

namespace RH.FltInputs

/-- If every maximal order of the definite algebra `ℍ[ℚ, a, b]` ramified exactly at `p` contains a square root of `−p`,
then `p` is a Monster prime, given `OggCurves` and `DeuringFrobenius`. On the proof path: it is one direction of
`RH.OggShtuka.OggRings`, Ogg's statement in the rings, which needs only `OggCurves` and `DeuringFrobenius`. -/
theorem OggShtuka.monster_of_containsSqrtNeg_of_ogg {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (hC : RH.OggShtuka.OggCurves) (hF : RH.OggShtuka.DeuringFrobenius)
    (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (h : ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → RH.OggShtuka.ContainsSqrtNeg Λ p) :
    p ∈ RH.Thesis.PackingMass.monsterPrimes :=
  RH.OggShtuka.monster_of_containsSqrtNeg hC hF RH.FltInputs.OggShtuka.deuringEnd_of_flt hdef h

/-- Every maximal order of the definite algebra ramified exactly at `p` contains a square root of `−p` exactly when `p`
is a Monster prime, given `OggCurves` and `DeuringFrobenius`. On the proof path: it is Ogg's statement in the rings,
`RH.OggShtuka.OggRings`, needing only `OggCurves` and `DeuringFrobenius`. -/
theorem OggShtuka.oggRings_of_deuring_of_ogg
    (hC : RH.OggShtuka.OggCurves) (hF : RH.OggShtuka.DeuringFrobenius) : RH.OggShtuka.OggRings :=
  RH.OggShtuka.oggRings_of_deuring hC hF
    RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
    RH.FltInputs.OggShtuka.deuringEnd_of_flt

end RH.FltInputs
