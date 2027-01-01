import Vendor.Whole.Jan01.FrictionJoin.Networks
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral

/-!
# The viscosity of the supersingular networks at every prime level, with no hypothesis

`viscosity_every_level` asks that the two maps of the Hecke correspondence be integral. Both are theorems of the tree, as in `RH.PastExtremal.every_level_root`; here they are put in.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Friction

open RH.FltInputs ModularCurve

/-- **Ramanujan's bound is a bound on a viscosity, at every prime level and every prime `ℓ ≠ p`.** No hypothesis. -/
theorem viscosity_every_level_free (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    type_of% (viscosity_every_level p hp A hA ℓ hℓp (modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ) (modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)) :=
  viscosity_every_level p hp A hA ℓ hℓp _ _

end RH.Friction

#print axioms RH.Friction.viscosity_every_level_free
