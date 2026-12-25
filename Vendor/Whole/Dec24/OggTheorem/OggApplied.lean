import Vendor.Whole.Dec24.OggTheorem.OggJoins
import Vendor.Whole.Dec23.FltInputs.AppliedInner
import Vendor.Whole.Dec23.FltInputs.OggDeuringEnd
import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd

/-!
# The theorems that took Ogg's theorem as a hypothesis

Every theorem of the tree with a hypothesis `RH.OggShtuka.Ogg`, `OggCurves` or `OggRings`, with that hypothesis supplied
by `RH.OggTheorem.ogg`, `oggCurves`, `oggRings`, and with its Deuring and Fermat-tree hypotheses supplied by
`RH.FltInputs` (`deuringFrobenius`, Deuring's correspondence, `deuringEnd_of_flt`, the Čerednik–Drinfeld matching, the
finiteness of the supersingular places). Each statement is the source theorem's statement without those hypotheses
(`type_of%`). The namespaces under `RH.OggTheorem.Applied` are the source files.

On the proof path: the doors of the shtuka's Frobenius at its own prime, read against the Monster, with no node left.
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra ModularCurve CerednikDrinfeld RH.GluedGenus Matrix

namespace RH.OggTheorem.Applied

local notation "dF" => RH.FltInputs.deuringFrobenius
local notation "dEvery" =>
  RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
local notation "dEnd" => RH.FltInputs.OggShtuka.deuringEnd_of_flt
local notation "cD" =>
  RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
local notation "ssFin" => RH.FltInputs.modularCurve_ssPlaces_finite

/-! ## `Vendor.Whole.Dec14.OggShtuka.OggShtuka`: the shtuka's operator at its own prime -/

namespace OggShtuka

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K]
  [Fintype ↥(ssPlaces p 1 K)] {data : ModularPolynomialData p} {hKr : KroneckerCongruence p data}
  {hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K 1 ℓ).toRingHom.IsIntegral}
  {hw : ∀ x : ↥(ssPlaces p 1 K), 0 < placeWidthChar p 1 x.1}

/-- At a Monster prime the shtuka's operator at its own prime is the identity, and it has no vector of eigenvalue `−1`.
It is `RH.OggShtuka.ogg_monster` with `ogg` supplied. On the proof path: the shtuka's Frobenius at a Monster prime. -/
theorem ogg_monster : type_of% (RH.OggShtuka.ogg_monster (p := p) (K := K) (data := data) (hKr := hKr)
    (hlegs := hlegs) (hw := hw) ogg) :=
  RH.OggShtuka.ogg_monster ogg

/-- Away from the Monster primes the shtuka's operator at its own prime has a nonzero vector of eigenvalue `−1`. It is
`RH.OggShtuka.ogg_not_monster` with `ogg` supplied. On the proof path: the shtuka's Frobenius at the other primes. -/
theorem ogg_not_monster : type_of% (RH.OggShtuka.ogg_not_monster (p := p) (K := K) (data := data) (hKr := hKr)
    (hlegs := hlegs) (hw := hw) ogg) :=
  RH.OggShtuka.ogg_not_monster ogg

/-- The shtuka's operator at its own prime has a nonzero vector of eigenvalue `−1` exactly when `p` is not a Monster
prime. It is `RH.OggShtuka.flipOdd_iff_not_monster` with `ogg` supplied. On the proof path: the odd part of the flip is
the complement of the Monster's primes. -/
theorem flipOdd_iff_not_monster : type_of% (RH.OggShtuka.flipOdd_iff_not_monster (p := p) (K := K) (data := data)
    (hKr := hKr) (hlegs := hlegs) (hw := hw) ogg) :=
  RH.OggShtuka.flipOdd_iff_not_monster ogg

end OggShtuka

/-! ## `Vendor.Whole.Dec14.OggShtuka.OggRings`: the maximal orders -/

namespace OggRings

/-- At a Monster prime every maximal order of the definite algebra ramified exactly at `p` contains a square root of
`−p`. It is `RH.OggShtuka.ogg_rings_monster` with `oggRings` supplied. On the proof path: the trivial flip in the rings. -/
theorem ogg_rings_monster {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.OggShtuka.ogg_rings_monster p i a b oggRings) :=
  @RH.OggShtuka.ogg_rings_monster p i a b oggRings

/-- Away from the Monster primes some maximal order of the definite algebra ramified exactly at `p` contains no square
root of `−p`. It is `RH.OggShtuka.ogg_rings_not_monster` with `oggRings` supplied. On the proof path: the flip's odd part
in the rings. -/
theorem ogg_rings_not_monster {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.OggShtuka.ogg_rings_not_monster p i a b oggRings) :=
  @RH.OggShtuka.ogg_rings_not_monster p i a b oggRings

/-- At a Monster prime a supersingular curve whose endomorphism ring is a maximal order of the definite algebra has
`j^p = j`. It is `RH.OggShtuka.ogg_rings_curve` with `oggRings` and `deuringFrobenius` supplied. On the proof path: the
rings' statement read back on the curves. -/
theorem ogg_rings_curve {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.OggShtuka.ogg_rings_curve p i a b oggRings dF) :=
  @RH.OggShtuka.ogg_rings_curve p i a b oggRings dF

/-- Frobenius fixes every level-one supersingular place exactly when every maximal order of the definite algebra ramified
exactly at `p` contains a square root of `−p`. It is `RH.OggShtuka.flipTrivial_iff_rings` with `ogg` and `oggRings`
supplied. On the proof path: the shtuka's and the rings' readings of the flip are one condition. -/
theorem flipTrivial_iff_rings {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.OggShtuka.flipTrivial_iff_rings p i a b ogg oggRings) :=
  @RH.OggShtuka.flipTrivial_iff_rings p i a b ogg oggRings

end OggRings

/-! ## `Vendor.Whole.Dec14.OggShtuka.OggDeuring`: from the curves to the rings -/

namespace OggDeuring

/-- At a Monster prime every maximal order of the definite algebra ramified exactly at `p` contains a square root of
`−p`. It is `RH.OggShtuka.containsSqrtNeg_of_monster` with `oggCurves`, `deuringFrobenius` and Deuring's correspondence
supplied. On the proof path: one direction of `OggRings`. -/
theorem containsSqrtNeg_of_monster {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.OggShtuka.containsSqrtNeg_of_monster p i a b oggCurves dF dEvery) :=
  @RH.OggShtuka.containsSqrtNeg_of_monster p i a b oggCurves dF dEvery

/-- If every maximal order of the definite algebra ramified exactly at `p` contains a square root of `−p`, then `p` is a
Monster prime. It is `RH.OggShtuka.monster_of_containsSqrtNeg` with `oggCurves`, `deuringFrobenius` and `DeuringEnd`
supplied. On the proof path: the other direction of `OggRings`. -/
theorem monster_of_containsSqrtNeg {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.OggShtuka.monster_of_containsSqrtNeg p i a b oggCurves dF dEnd) :=
  @RH.OggShtuka.monster_of_containsSqrtNeg p i a b oggCurves dF dEnd

/-- `RH.OggShtuka.OggRings`. It is `RH.OggShtuka.oggRings_of_deuring` with `oggCurves` and its three Deuring hypotheses
supplied. On the proof path: Ogg's statement in the rings. -/
theorem oggRings_of_deuring : type_of% (@RH.OggShtuka.oggRings_of_deuring oggCurves dF dEvery dEnd) :=
  @RH.OggShtuka.oggRings_of_deuring oggCurves dF dEvery dEnd

end OggDeuring

/-! ## `Vendor.Whole.Dec23.DeuringBridge.DeuringEnd` -/

namespace DeuringEnd

/-- `RH.OggShtuka.OggRings`. It is `RH.OggShtuka.oggRings_of_flt` with `oggCurves`, `deuringFrobenius`, Deuring's
correspondence, the Čerednik–Drinfeld matching and the finiteness of the supersingular places supplied. On the proof
path: Ogg's statement in the rings by the Fermat tree. -/
theorem oggRings_of_flt : type_of% (@RH.OggShtuka.oggRings_of_flt oggCurves dF dEvery cD ssFin) :=
  @RH.OggShtuka.oggRings_of_flt oggCurves dF dEvery cD ssFin

end DeuringEnd

/-! ## `Vendor.Whole.Dec24.HeckeMatchLevelOne.OggPlaces` -/

namespace OggPlaces

/-- `RH.OggShtuka.OggCurves`. It is `RH.HeckeMatchLevelOne.oggCurves_of_ogg` with `ogg` supplied. On the proof path:
Ogg's statement on the curves from the shtuka. -/
theorem oggCurves_of_ogg : type_of% (RH.HeckeMatchLevelOne.oggCurves_of_ogg ogg) :=
  RH.HeckeMatchLevelOne.oggCurves_of_ogg ogg

/-- `RH.OggShtuka.OggRings`. It is `RH.HeckeMatchLevelOne.oggRings_of_curves` with `oggCurves` and its three Fermat-tree
hypotheses supplied. On the proof path: the rings' statement from the curves' with no `DeuringFrobenius`. -/
theorem oggRings_of_curves : type_of% (RH.HeckeMatchLevelOne.oggRings_of_curves oggCurves dEvery cD ssFin) :=
  RH.HeckeMatchLevelOne.oggRings_of_curves oggCurves dEvery cD ssFin

/-- `RH.OggShtuka.OggCurves`. It is `RH.HeckeMatchLevelOne.oggCurves_of_oggRings` with `oggRings` and its three
Fermat-tree hypotheses supplied. On the proof path: the curves' statement from the rings'. -/
theorem oggCurves_of_oggRings : type_of% (RH.HeckeMatchLevelOne.oggCurves_of_oggRings oggRings dEvery cD ssFin) :=
  RH.HeckeMatchLevelOne.oggCurves_of_oggRings oggRings dEvery cD ssFin

/-- Frobenius fixes every level-one supersingular place exactly when every maximal order of the definite algebra ramified
exactly at `p` contains a square root of `−p`. It is `RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves` with `ogg`
and its three Fermat-tree hypotheses supplied. On the proof path: the shtuka's and the rings' readings of the flip. -/
theorem flipTrivial_iff_rings_of_curves {a b : ℚ} :
    type_of% (@RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves a b ogg dEvery cD ssFin) :=
  @RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves a b ogg dEvery cD ssFin

end OggPlaces

/-! ## `Vendor.Whole.Dec23.FltInputs.AppliedInner` -/

namespace AppliedInner

/-- Frobenius fixes every level-one supersingular place exactly when every maximal order of the definite algebra ramified
exactly at `p` contains a square root of `−p`. It is `RH.FltInputs.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves`
with `ogg` supplied. On the proof path: the shtuka's and the rings' readings of the flip. -/
theorem flipTrivial_iff_rings_of_curves {a b : ℚ} :
    type_of% (@RH.FltInputs.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves a b ogg) :=
  @RH.FltInputs.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves a b ogg

/-- `RH.OggShtuka.OggCurves`. It is `RH.FltInputs.HeckeMatchLevelOne.oggCurves_of_oggRings` with `oggRings` supplied. On
the proof path: the curves' statement from the rings'. -/
theorem oggCurves_of_oggRings : type_of% (RH.FltInputs.HeckeMatchLevelOne.oggCurves_of_oggRings oggRings) :=
  RH.FltInputs.HeckeMatchLevelOne.oggCurves_of_oggRings oggRings

/-- `RH.OggShtuka.OggRings`. It is `RH.FltInputs.HeckeMatchLevelOne.oggRings_of_curves` with `oggCurves` supplied. On the
proof path: the rings' statement from the curves'. -/
theorem oggRings_of_curves : type_of% (RH.FltInputs.HeckeMatchLevelOne.oggRings_of_curves oggCurves) :=
  RH.FltInputs.HeckeMatchLevelOne.oggRings_of_curves oggCurves

/-- At a Monster prime every maximal order of the definite algebra ramified exactly at `p` contains a square root of
`−p`. It is `RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster` with `oggCurves` and `deuringFrobenius` supplied. On the
proof path: one direction of `OggRings`. -/
theorem containsSqrtNeg_of_monster {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster p i a b oggCurves dF) :=
  @RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster p i a b oggCurves dF

/-- `RH.OggShtuka.OggRings`. It is `RH.FltInputs.OggShtuka.oggRings_of_deuring` with `oggCurves`, `deuringFrobenius` and
`DeuringEnd` supplied. On the proof path: Ogg's statement in the rings. -/
theorem oggRings_of_deuring : type_of% (RH.FltInputs.OggShtuka.oggRings_of_deuring oggCurves dF dEnd) :=
  RH.FltInputs.OggShtuka.oggRings_of_deuring oggCurves dF dEnd

/-- `RH.OggShtuka.OggRings`. It is `RH.FltInputs.OggShtuka.oggRings_of_flt` with `oggCurves` and `deuringFrobenius`
supplied. On the proof path: Ogg's statement in the rings by the Fermat tree. -/
theorem oggRings_of_flt : type_of% (RH.FltInputs.OggShtuka.oggRings_of_flt oggCurves dF) :=
  RH.FltInputs.OggShtuka.oggRings_of_flt oggCurves dF

end AppliedInner

/-! ## `Vendor.Whole.Dec23.FltInputs.OggDeuringEnd` -/

namespace OggDeuringEnd

/-- If every maximal order of the definite algebra ramified exactly at `p` contains a square root of `−p`, then `p` is a
Monster prime. It is `RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_ogg` with `oggCurves` and `deuringFrobenius`
supplied. On the proof path: one direction of `OggRings`. -/
theorem monster_of_containsSqrtNeg_of_ogg {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_ogg p i a b oggCurves dF) :=
  @RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_ogg p i a b oggCurves dF

/-- `RH.OggShtuka.OggRings`. It is `RH.FltInputs.OggShtuka.oggRings_of_deuring_of_ogg` with `oggCurves` and
`deuringFrobenius` supplied. On the proof path: Ogg's statement in the rings. -/
theorem oggRings_of_deuring_of_ogg :
    type_of% (RH.FltInputs.OggShtuka.oggRings_of_deuring_of_ogg oggCurves dF) :=
  RH.FltInputs.OggShtuka.oggRings_of_deuring_of_ogg oggCurves dF

end OggDeuringEnd

/-! ## `Vendor.Whole.Dec23.FltInputs.OggFrobenius` -/

namespace OggFrobenius

/-- At a Monster prime a supersingular curve whose endomorphism ring is a maximal order of the definite algebra has
`j^p = j`. It is `RH.FltInputs.OggShtuka.ogg_rings_curve` with `oggRings` supplied. On the proof path: the rings'
statement read back on the curves. -/
theorem ogg_rings_curve {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.FltInputs.OggShtuka.ogg_rings_curve p i a b oggRings) :=
  @RH.FltInputs.OggShtuka.ogg_rings_curve p i a b oggRings

/-- At a Monster prime every maximal order of the definite algebra ramified exactly at `p` contains a square root of
`−p`. It is `RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster_of_curves` with `oggCurves` supplied. On the proof path:
one direction of `OggRings`. -/
theorem containsSqrtNeg_of_monster_of_curves {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster_of_curves p i a b oggCurves) :=
  @RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster_of_curves p i a b oggCurves

/-- If every maximal order of the definite algebra ramified exactly at `p` contains a square root of `−p`, then `p` is a
Monster prime. It is `RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_curves` with `oggCurves` supplied. On the
proof path: the other direction of `OggRings`. -/
theorem monster_of_containsSqrtNeg_of_curves {p : ℕ} [i : Fact p.Prime] {a b : ℚ} :
    type_of% (@RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_curves p i a b oggCurves) :=
  @RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_curves p i a b oggCurves

/-- `RH.OggShtuka.OggRings`. It is `RH.FltInputs.OggShtuka.oggRings_of_deuring_of_curves` with `oggCurves` supplied. On
the proof path: Ogg's statement in the rings. -/
theorem oggRings_of_deuring_of_curves :
    type_of% (RH.FltInputs.OggShtuka.oggRings_of_deuring_of_curves oggCurves) :=
  RH.FltInputs.OggShtuka.oggRings_of_deuring_of_curves oggCurves

/-- `RH.OggShtuka.OggRings`. It is `RH.FltInputs.OggShtuka.oggRings_of_flt_of_curves` with `oggCurves` supplied. On the
proof path: Ogg's statement in the rings by the Fermat tree. -/
theorem oggRings_of_flt_of_curves : type_of% (RH.FltInputs.OggShtuka.oggRings_of_flt_of_curves oggCurves) :=
  RH.FltInputs.OggShtuka.oggRings_of_flt_of_curves oggCurves

end OggFrobenius

end RH.OggTheorem.Applied
