import AlpogeP05.P.M69823
import AlpogeP05.P.M19069
import Vendor.Whole.Dec19.MordellWeil.Superelliptic

/-!
# `LogMaxCondition_2` from Alpöge's project 05

`Alpoge.Corollaries.LogMaxCondition_2` (`Vendor/Whole/Dec19/MordellWeil/Superelliptic.lean`, his project 10): the integral
points of `y² = x³ + Ax + B` (`4A³ + 27B² ≠ 0`, `|A|, |B| ≤ H`) have `log max(|x|, 1) ≤ c · log max(H, 2)`, one `c` for
all curves. It is the last hypothesis of `RH.FourRows.integralPoints_le_of_abc` and `integralPoints_le_order`.

Project 05 (`Ports/AlpogeP05`, the anonymised edition of Sutherland's release, every name under `AlpogeP05`; notes:
`intake/raw/plans_2026-12-25/alpoge_p05_port/NOTES.md`) proves it in two steps:
- `iocLeB : AbcStatement.UniformImpl` (release `P.M69823`, readable
  `P/EffectiveVojtaInequality/RestrictionOfScalars/IocLeB.lean`), coded `AlpogeP05.w439130.v656763 : AlpogeP05.w351061.v419420`:
  abc over number fields of every degree, `ht x ≤ (1 + ε) · logarithmicRadical x + A (1 + log |disc F|)` for
  `[F : ℚ] = d`, every `ε > 0`, every `d`;
- `uniformCondition_12 : UniformCondition_11` (release `P.M19069`, readable
  `P/DiophantineApplications/SuperellipticHeights/Range3.lean`), coded `AlpogeP05.w000636.w283589 : AlpogeP05.w387988.w969180`,
  where `UniformCondition_11 := UniformImpl → LogMaxCondition_2` (`w969180 := v419420 → w446045`, release `P.M15260`).

Their `LogMaxCondition_2` (`AlpogeP05.w387988.w446045`, release `P.M15260`, readable
`P/DiophantineApplications/SuperellipticHeights/Superelliptic.lean`) is the tree's word for word, in Mathlib terms only, so
the two are the same proposition by unfolding (`Iff.rfl`, below).
-/

namespace RH.AlpogeP05Bridge

/-- Project 05's `LogMaxCondition_2` is the tree's (project 10's): the same `Prop`, by unfolding both definitions. -/
theorem logMaxCondition_2_iff : AlpogeP05.w387988.w446045 ↔ Alpoge.Corollaries.LogMaxCondition_2 := Iff.rfl

/-- **`LogMaxCondition_2`**: one constant `c` with `log max(|x|, 1) ≤ c · log max(H, 2)` for every integral point
`(x, y)` of every `y² = x³ + Ax + B` with `4A³ + 27B² ≠ 0` and `|A|, |B| ≤ H`. Alpöge's `uniformCondition_12` applied to
his `iocLeB`. -/
theorem logMaxCondition_2 : Alpoge.Corollaries.LogMaxCondition_2 :=
  logMaxCondition_2_iff.mp (AlpogeP05.w000636.w283589 AlpogeP05.w439130.v656763)

end RH.AlpogeP05Bridge

#print axioms RH.AlpogeP05Bridge.logMaxCondition_2
