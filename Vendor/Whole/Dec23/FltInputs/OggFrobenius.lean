import Vendor.Whole.Dec23.FltInputs.DeuringDescent
import Vendor.Whole.Dec23.FltInputs.Applied
import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd
import Vendor.Whole.Dec14.OggShtuka.OggDeuring
import Vendor.Whole.Dec14.OggShtuka.OggRings

namespace RH.FltInputs

/-- For a supersingular curve `X` over an algebraically closed field of characteristic `p` whose endomorphism ring is
matched with an order `Λ` of `ℍ[ℚ, a, b]` by an injective ring map onto it: `j(X)^p = j(X)` exactly when `Λ` contains a
square root of `−p`. It is `RH.OggShtuka.j_frob_iff_containsSqrtNeg` with `DeuringFrobenius` supplied by
`RH.FltInputs.deuringFrobenius`, so it has no hypothesis beyond the curve and the matching. On the proof path: Ogg's
statement read in the rings, `RH.OggShtuka.OggRings`. -/
theorem OggShtuka.j_frob_iff_containsSqrtNeg {p : ℕ} [i : Fact (Nat.Prime p)] {a b : ℚ} :
    type_of% (@RH.OggShtuka.j_frob_iff_containsSqrtNeg p i a b deuringFrobenius) :=
  @RH.OggShtuka.j_frob_iff_containsSqrtNeg p i a b deuringFrobenius

/-- Given `OggRings`, at a Monster prime `p` every supersingular curve over an algebraically closed field of characteristic
`p` whose endomorphism ring is a maximal order of the definite algebra ramified exactly at `p` has `j^p = j`. It is
`RH.OggShtuka.ogg_rings_curve` with `DeuringFrobenius` supplied by `RH.FltInputs.deuringFrobenius`. On the proof path: from
Ogg's statement in the rings to the curves. -/
theorem OggShtuka.ogg_rings_curve {p : ℕ} [i : Fact (Nat.Prime p)] {a b : ℚ} (hO : RH.OggShtuka.OggRings) :
    type_of% (@RH.OggShtuka.ogg_rings_curve p i a b hO deuringFrobenius) :=
  @RH.OggShtuka.ogg_rings_curve p i a b hO deuringFrobenius

/-- Given `OggCurves`, at a Monster prime `p` every maximal order of the definite algebra ramified exactly at `p` contains a
square root of `−p`. It is `RH.OggShtuka.containsSqrtNeg_of_monster` with `DeuringFrobenius` (`RH.FltInputs.deuringFrobenius`)
and `DeuringEvery` supplied, so `OggCurves` is its only hypothesis beyond `p` and the order. On the proof path: one
direction of `RH.OggShtuka.OggRings`. -/
theorem OggShtuka.containsSqrtNeg_of_monster_of_curves {p : ℕ} [i : Fact (Nat.Prime p)] {a b : ℚ}
    (hC : RH.OggShtuka.OggCurves) :
    type_of% (@RH.OggShtuka.containsSqrtNeg_of_monster p i a b hC deuringFrobenius
      weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder) :=
  @RH.OggShtuka.containsSqrtNeg_of_monster p i a b hC deuringFrobenius
    weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-- Given `OggCurves`, if every maximal order of the definite algebra ramified exactly at `p` contains a square root of
`−p`, then `p` is a Monster prime. It is `RH.OggShtuka.monster_of_containsSqrtNeg` with `DeuringFrobenius`
(`RH.FltInputs.deuringFrobenius`) and `DeuringEnd` (`RH.FltInputs.OggShtuka.deuringEnd_of_flt`) supplied. On the proof path:
the other direction of `RH.OggShtuka.OggRings`. -/
theorem OggShtuka.monster_of_containsSqrtNeg_of_curves {p : ℕ} [i : Fact (Nat.Prime p)] {a b : ℚ}
    (hC : RH.OggShtuka.OggCurves) :
    type_of% (@RH.OggShtuka.monster_of_containsSqrtNeg p i a b hC deuringFrobenius OggShtuka.deuringEnd_of_flt) :=
  @RH.OggShtuka.monster_of_containsSqrtNeg p i a b hC deuringFrobenius OggShtuka.deuringEnd_of_flt

/-- `OggCurves` gives `OggRings`: Ogg's statement on the curves gives it in the rings. It is
`RH.OggShtuka.oggRings_of_deuring` with `DeuringFrobenius` (`RH.FltInputs.deuringFrobenius`), `DeuringEvery` and
`DeuringEnd` supplied. On the proof path: `RH.OggShtuka.OggRings`, Ogg's statement in the endomorphism rings. -/
theorem OggShtuka.oggRings_of_deuring_of_curves (hC : RH.OggShtuka.OggCurves) :
    type_of% (@RH.OggShtuka.oggRings_of_deuring hC deuringFrobenius
      weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder OggShtuka.deuringEnd_of_flt) :=
  @RH.OggShtuka.oggRings_of_deuring hC deuringFrobenius
    weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder OggShtuka.deuringEnd_of_flt

/-- `OggCurves` gives `OggRings`, by the Fermat tree's Deuring and Čerednik–Drinfeld. It is `RH.OggShtuka.oggRings_of_flt`
with `DeuringFrobenius` (`RH.FltInputs.deuringFrobenius`), `DeuringEvery`, the Čerednik–Drinfeld matching and the finiteness
of the supersingular places supplied. On the proof path: `RH.OggShtuka.OggRings`, Ogg's statement in the endomorphism
rings. -/
theorem OggShtuka.oggRings_of_flt_of_curves (hC : RH.OggShtuka.OggCurves) :
    type_of% (@RH.OggShtuka.oggRings_of_flt hC deuringFrobenius
      weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
      cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
      modularCurve_ssPlaces_finite) :=
  @RH.OggShtuka.oggRings_of_flt hC deuringFrobenius
    weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
    cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    modularCurve_ssPlaces_finite

end RH.FltInputs
