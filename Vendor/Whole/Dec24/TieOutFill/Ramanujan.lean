import Vendor.Whole.Dec24.TieOutFill.Fill
import Vendor.Whole.Nov20.CoinLatch.CoinPays
import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.Whole.Nov18.RamanujanDoor

/-!
# The window bound at every prime and the dilation bound, supplied to their consumers

`RH.CoinPays.ramanujanAt` is the window bound `RamanujanAt q` at every prime `q`, from the root, and
`RH.RootFill.OneSided.dilationRamanujan` is the dilation bound. Each statement below takes one of them as a hypothesis.

* The pair function of a symmetric bump at a prime `q`: its second difference at step `2 log q` is bounded by twice its
  drop from `0` to `2 log q` (`pairAt_secondDiff_le`), and it grows more slowly than every power `x^e`
  (`pairAt_le_rpow`).
* The far pairing of a symmetric bump with its shift is at most the mean of the two self-pairings (`OneSided.weilSB_le`).

Left out: `RH.HconvLevels.tower_hypotheses_of_ramanujanAt` with the window bound supplied states what
`HconvLevels.tower_door_input` (`Iffs`) states.
-/

namespace RH.TieOutFill

/-! ## The pair function at a prime (`RH.BoundGivesHeat`) -/

/-- For a prime `q` and a symmetric bump `φ` on `[0, a]`: the second difference of `pairAt (cen a φ)` at step `2 log q` is
at most twice `pairAt (cen a φ) 0 − pairAt (cen a φ) (2 log q)`. On the proof path: `RH.BoundGivesHeat.pairAt_secondDiff_le`
with the window bound at `q` from `RH.CoinPays.ramanujanAt`. -/
theorem BoundGivesHeat.pairAt_secondDiff_le {q : ℕ} (hq : q.Prime) {a : ℝ} {φ : ℝ → ℝ}
    (hφ : RH.LevinsonStep.IsBump 0 a φ) (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w) (S : ℝ) :
    type_of% (RH.BoundGivesHeat.pairAt_secondDiff_le hq (RH.CoinPays.ramanujanAt hq) hφ ha hsym S) :=
  RH.BoundGivesHeat.pairAt_secondDiff_le hq (RH.CoinPays.ramanujanAt hq) hφ ha hsym S

/-- For a prime `q`, a symmetric bump `φ` on `[0, a]` and every `e > 0`: `pairAt (cen a φ) (log x + a + ⅛) ≤ C x^e` for
all `x ≥ 1`, for some `C`. On the proof path: `RH.BoundGivesHeat.pairAt_le_rpow` with the window bound at `q` from
`RH.CoinPays.ramanujanAt`. -/
theorem BoundGivesHeat.pairAt_le_rpow {q : ℕ} (hq : q.Prime) {a : ℝ} {φ : ℝ → ℝ}
    (hφ : RH.LevinsonStep.IsBump 0 a φ) (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w) {e : ℝ} (he : 0 < e) :
    type_of% (RH.BoundGivesHeat.pairAt_le_rpow hq (RH.CoinPays.ramanujanAt hq) hφ ha hsym he) :=
  RH.BoundGivesHeat.pairAt_le_rpow hq (RH.CoinPays.ramanujanAt hq) hφ ha hsym he

/-! ## The dilation bound on far pairings (`RH.OneSided`) -/

tie_fill RH.OneSided.weilSB_le_of_dilationRamanujan as OneSided.weilSB_le

end RH.TieOutFill
