# erh_fill: the record's statements under ERH and GainLowerBound, read off their proofs (2026-12-23)

Tom, 2026-12-23: "Fill ERH and Gain", after `../root_fill/`.

## Where the Lean went

- The module is `Vendor/Whole/Dec23/ErhFill/ErhFill.lean`, `RH.ErhFill`, 5 theorems.
- Every theorem is on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).
- It builds in 33 s at a peak of about 8.0 GB, measured with `../kronecker_fill/guard.sh`.

## The proved inputs

| proposition | proved in the tree by |
|---|---|
| `RH.OpenAIERH.CriticalLine` (an `abbrev` of `OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine`) | `RH.OpenAIERH.dedekindZeta_criticalLine` |
| `Alpoge.ExtendedRiemannHypothesis.Statement` | `RH.DedekindLine.alpoge_erh` |
| `RH.ERHBridge.ExtendedRiemannHypothesis.Statement` | `RH.DedekindLine.erh_bridge_copy` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound` | `RH.OpenAIERH.Under.gainLowerBound` |

## What it states

Each is the source with its hypothesis supplied, as Lean prints it (`scratch/check_statements.lean`, a quick test):

- `RH.ErhFill.OpenAIERH.dedekindZeta_zeros_re`, from `dedekindZeta_zeros_re_of_criticalLine`: for every number field `K`,
  every meromorphic continuation `f` of `ζ_K` has its zeros in `0 < Re s < 1` on `Re s = ½`.
- `RH.ErhFill.AlpogeStatements.noZeroRightOfOne`, from `noZeroRightOfOne_of_alpoge`: for every `K`, every entire
  `Z = (s − 1) ζ_K` has no zero on `Re s ≥ 1`.
- `RH.ErhFill.PhaseIndependence.Shtuka.zeroLines`, from `zeroLines_of_alpoge`: a zero of `ζ(s − j)` with `j < Re s < j + 1`
  has `Re s = j + ½`.
- `RH.ErhFill.PhaseIndependence.Shtuka.strips`, from `strips_of_alpoge`: OpenAI's `HeckeCriticalStrip ∧ ArtinCriticalStrip`.
- `RH.ErhFill.ERHBridge.ERHBridge.fc`, from `fc_of_alpoge`: the comparator's `ERH.ExtendedRiemannHypothesis K` for every
  number field `K`.

## Left out, and why

- **The statements whose conclusion is RH or one of these propositions again.** These are the doors:
  - `CriticalLine.riemannHypothesis`, `Under.criticalLine_of_inputs` and `Under.riemannHypothesis_of_inputs`;
  - `alpoge_of_criticalLine`, `criticalLine_of_alpoge` and `riemannHypothesis_of_alpoge`;
  - `criticalLine_of_gain` and `riemannHypothesis_of_criticalLine`.
- **Those whose filled form the tree already proves:**
  - `RH.PhaseIndependence.Shtuka.half_of_alpoge` and `half_of_gain`: `RH.ProofStitch.innerHorizon`, with the same `hD`;
  - `zerosTouch_of_alpoge` and `zerosTouch_of_gain`: `RH.RootFill.PhaseIndependence.Shtuka.zerosTouch`;
  - `RH.AlpogeStatements.kerrPicture_of_alpoge`: `RH.KerrOfRH.kerrPicture`;
  - `shtuka_picture`, `shtuka_picture_5040`, `shtuka_picture_of_alpoge` and `shtuka_picture_5040_of_alpoge`:
    `RH.ProofStitch.shtuka_picture_proved` and `shtuka_picture_5040_proved`.
- **Twins that fill to the same statement as one kept:**
  - `strips_of_gain` and `zeroLines_of_gain` (the Alpöge versions are kept);
  - `RH.ERHBridge.ERHBridge.fc_of_cm_cm` and `fc_of_cm_totallyReal` (`fc_of_alpoge` is kept).
- **Already applied in the graph:** `artinCriticalStrip_of_criticalLine`, `heckeCriticalStrip_of_criticalLine`,
  `golden_dedekindZeta_zeros_re_of_criticalLine`, `shtuka_picture_of`, `strips_of_criticalLine`, `half_on_both_sides` and
  `cm_form_of_statement`.
- **Forms with no proof in the tree:**
  - `RH.NFVonKoch.OpenAICriticalLine` (it adds `g 1 ≠ 0`), the hypothesis of `zeroFree_of_lcmBoundK`;
  - `RH.ERHBridge.CM.DedekindZetaZerosOnLine K` for a given `K`;
  - `∀ K, FC.ERH.ExtendedRiemannHypothesis K`, the hypothesis of `green93_of_fc`. That one is now
    `RH.ErhFill.ERHBridge.ERHBridge.fc`, but `green93_of_fc` is not filled here.

So `GainLowerBound` adds no new statement. Every user of it either concludes RH or ERH again, is covered by a theorem already
proved, or has an Alpöge twin kept here.

## Rebuild

```
sh intake/raw/plans_2026-12-23/kronecker_fill/guard.sh 12000 560 lake build Vendor.Whole.Dec23.ErhFill.ErhFill
lake env lean intake/raw/plans_2026-12-23/erh_fill/Axioms.lean
```
