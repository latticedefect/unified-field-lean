import Vendor.Whole.Dec25.LimitsAreArea.AfterNoEscape
import Vendor.Whole.Dec25.LimitsAreArea.AfterSymSq

/-!
# `LimitsAreArea` on the analytic route, with what is now proved

Used by name: `limitsAreArea_of_weyl`, `EvenWeylDensity`, `CuspPart` (`Weyl.lean`); `eisensteinPartR_of_line`, `SymSqLine`,
`MellinShift`, `ProfileApprox` (`AfterSymSq.lean`, `EisensteinPart.lean`); `que_of_limitsAreArea`
(`Vendor/Whole/Dec25/NoEscape/Join.lean`); `limitsAreArea_iff_que` (`AfterNoEscape.lean`).

New: `limitsAreArea_of_line`: **`EvenWeylDensity ∧ SymSqLine ∧ MellinShift ∧ ProfileApprox ∧ CuspPart → LimitsAreArea`**,
and so quantum unique ergodicity (`que_of_line`), with no `NoEscape` hypothesis. Of the five, two are about functions only
(`EvenWeylDensity`, `ProfileApprox`), one is the contour step for one wave at a time (`MellinShift`), and two are about
`j → ∞` (`SymSqLine`, the symmetric square on `Re w = ½`; `CuspPart`, the triple products). This is conditional on all
five; none is proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open RH.GravityLaw.ClassicalLimit

theorem limitsAreArea_of_line (hD : EvenWeylDensity) (hS : SymSqLine) (hM : MellinShift) (hA : ProfileApprox)
    (hC : CuspPart) : LimitsAreArea :=
  limitsAreArea_of_weyl hD (eisensteinPartR_of_line hS hM hA) hC

theorem que_of_line (hD : EvenWeylDensity) (hS : SymSqLine) (hM : MellinShift) (hA : ProfileApprox)
    (hC : CuspPart) : QuantumUniqueErgodicity :=
  limitsAreArea_iff_que.1 (limitsAreArea_of_line hD hS hM hA hC)

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_of_line
#print axioms RH.GravityLaw.LimitsAreAreaProof.que_of_line
