import Vendor.Whole.Dec25.SymSqEntire.Shimura.ThetaMultiplier
import Vendor.Whole.Dec25.SymSqEntire.Shimura.Unfold
import Vendor.Whole.Dec25.SymSqEntire.Shimura.UnfoldHolomorphy
import Vendor.Whole.Dec25.SymSqEntire.Shimura.ZeroMode
import Vendor.Whole.Dec25.SymSqEntire.Shimura.LocalFactors
import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisFourierContinuation
import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisArith
import Vendor.Whole.Dec25.SymSqEntire.Shimura.Join

/-!
# Shimura's integral, assembled: `SymSqEntire` from the arithmetic of the Eisenstein coefficients alone

Five of the six pieces of `Interface.lean` and the join are theorems (each built by one agent and checked by another,
2026-12-25): `thetaMultiplier`, `unfolding`, `foldedHolomorphy`, `zeroMode`, `localFactors`, `eisFourier`, `join`. The sixth,
`EisArith`, is reduced in `EisArith.lean` to two named identities on the Gauss-type sums of the half-integral weight
Eisenstein series, `EisArithZero` and `EisArithNonzero` (`eisArith_of_factor`). This module only composes them, to check that
the pieces import together and to state what is left of Root I's open input `WaveRamanujan.SymSqEntire`.

Nothing new is proved here: the theorems are compositions. When this module was written `EisArith` was open; it was proved
the same night, and `SymSqEntire` with it: `Proved.lean`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura

/-- `SymSqEntire` from the sixth piece (a theorem since `Proved.lean`: `eisArith`). -/
theorem symSqEntire_of_eisArith (h : EisArith) : RH.GravityLaw.WaveRamanujan.SymSqEntire :=
  symSqEntire_of_six thetaMultiplier ⟨unfolding, foldedHolomorphy⟩ zeroMode localFactors eisFourier h

/-- `SymSqEntire` from the two arithmetic identities on the Gauss-type sums. -/
theorem symSqEntire_of_factor (h0 : EisArithZero) (hnz : EisArithNonzero) : RH.GravityLaw.WaveRamanujan.SymSqEntire :=
  symSqEntire_of_eisArith (eisArith_of_factor h0 hnz)

/-- The series form, the same way. -/
theorem symSqSeriesEntire_of_factor (h0 : EisArithZero) (hnz : EisArithNonzero) : SymSqSeriesEntire :=
  symSqSeriesEntire_of_pieces join thetaMultiplier ⟨unfolding, foldedHolomorphy⟩ zeroMode localFactors eisFourier
    (eisArith_of_factor h0 hnz)

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire_of_eisArith
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire_of_factor
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqSeriesEntire_of_factor
