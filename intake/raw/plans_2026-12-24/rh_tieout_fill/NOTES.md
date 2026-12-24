# rh_tieout_fill: the tie-out, the later equivalences and the second ring, read off the proved roots

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_tieout_fill.json` (candidates R1-07, R1-08, R1-09, R2-13, R2-14,
R1-10, R1-11, each with its checker's verdict; every verdict was keep or fix, none drop).

## Where the Lean is

`Vendor/Whole/Dec24/TieOutFill/`, namespace `RH.TieOutFill`, six modules, 192 theorems:

| module | theorems | candidates |
|---|---|---|
| `Vendor.Whole.Dec24.TieOutFill.Fill` | 3 (`thesisRH`, `leaf`, `stability`) and the command `tie_fill` | the roots of all seven |
| `Vendor.Whole.Dec24.TieOutFill.FromTieOut` | 152 | R1-07 |
| `Vendor.Whole.Dec24.TieOutFill.Iffs` | 24 | R1-08 |
| `Vendor.Whole.Dec24.TieOutFill.Thesis` | 4 | R1-09, R2-13 |
| `Vendor.Whole.Dec24.TieOutFill.SecondRing` | 6 | R2-14, R1-10 |
| `Vendor.Whole.Dec24.TieOutFill.Ramanujan` | 3 | R1-11 |

Each module was compiled with `lake env lean` and built with `lake build <module>` (oleans in `.lake/build`), one at a
time behind `check.sh` (waits for 9 GB available, then runs under `alpoge_zeros_port/tools/sysguard.sh`). Each build took
10–32 s; the lowest available memory seen during any of them was 7.1 GB. The build of `FromTieOut` rebuilt
`Vendor.Dec13.TieOut` once (its trace was stale; no source changed). `Axioms.lean` prints `#print axioms` for all 192;
`axioms.out`: every one `[propext, Classical.choice, Quot.sound]`.

## The command and the roots

`tie_fill src` (or `tie_fill src as name`) reads the elaborated statement of `src`. Every binder, in the hypotheses and in
the conclusion's own implications, whose type is a root's proposition is removed and the root's proof put in its place.
A binder type matches a root first by the constant, then, when it is a closed proposition, by `isDefEq` at default
transparency: this is what lets one root serve the textual copies of a definition in other namespaces
(`RH.Plans.Stitches.RamanujanBound` against `RH.Companion.RamanujanBound`) and the definitions read unfolded. If what is left
concludes `a ↔ b` with one side a root's proposition (same test), the theorem concludes the other side by `Iff.mp` or
`Iff.mpr`. The command refuses a source with no root in it, a result that is a root's proposition again (by the same
test) or concludes one under hypotheses, and an equivalence whose two sides are both roots. Name: `RH.TieOutFill.` and the
source's name without `RH.`, `TieOut.`, a last `_vendored` and a last root suffix (`_of_rh`, `_of_RH`,
`_of_riemannHypothesis`, `_of_everyCharacter`, `_of_thesisRH`), or `RH.TieOutFill.<name>` with `as`. It is RootFill's
`fill_root` with three changes: matching by definitional equality as well as by constant, the equivalence step, and the
larger list of roots.

| proposition | proof |
|---|---|
| `RiemannHypothesis` | `RH.riemann_hypothesis` |
| `RH.AlpoClose.EveryCharacter` | `RH.generalized_riemann_hypothesis` |
| `RH.Thesis.RiemannHypothesis` | `RH.TieOutFill.thesisRH` (`RH.Hub.mathlibRH_imp_thesisRH RH.riemann_hypothesis`) |
| `RH.Hub.Leaf` | `RH.TieOutFill.leaf` (`RH.zeta_ne_zero_of_half_lt_re`) |
| `RH.Thesis.StabilityHypothesis` | `RH.TieOutFill.stability` (`RH.Hub.leaf_iff_stability.1 leaf`) |
| `RH.Thesis.PhotonFree.PhotonFreePositivity` | `RH.RootFill.GrossKeatingHeight.photonFree` |
| `RH.FoldOrbits.FoldStep` | `RH.RootFill.FoldOrbits.foldStep` |
| `RH.FoldDoor.FoldStep` | `RH.RootFill.FoldDoor.foldStep` |
| `RH.Companion.RamanujanBound` | `RH.RootFill.HeatRamanujan.ramanujanBound` |
| `RH.Plans.FillM3M7.RamanujanBound` | `RH.RootFill.Plans.FillM3M7.ramanujanBound` |
| `RH.OneSided.DilationRamanujan` | `RH.RootFill.OneSided.dilationRamanujan` |

The defeq test found five tie-out statements that are roots written out (listed under "Not built"): the Riemann–Roch
`h¹ ≥ 0` side is Weil stability, the golden-induction level statement `∀ x₀ > 1, Fib.PFLevel x₀` is photon-free
positivity, `∀ D ∈ (2, 4], FoldStepAt D` is the fold step, and `∀ s, ½ < Re s → ζ s ≠ 0` is the leaf.

## What each candidate became

- **R1-07** (keep): `FromTieOut`, 152 theorems. They cover 248 of the 347 theorems of `Vendor/Dec13/TieOut.lean`: where
  several entries print the same statement one line stands for all, and the others are named in the comment above that
  line and in its entry below.
  The other 99 are under "Not built".
- **R1-08** (fix): `Iffs`, the checker's list of 27 less three: `RH.Helicity.rh_iff_stripZero_re` (its other side,
  `∀ ρ, StripZero ρ → ρ.re = ½`, is the thesis's RH by definitional equality: `tie_fill` refused it), and
  `RH.KerrComplexTime.rh_iff_corner` and `RH.BoundGivesHeat.rh_iff_pairsWithin`, whose other sides are already the theorems
  `RH.RootFill.FoldOrbits.rungDefinite` and `RH.RootFill.KerrOfRH.pairs_within` (quick test `scratch/dups.lean`). The
  checker's five duplicates of the tie-out are left out as it said. The Lax–Phillips lines are door statements: they hold
  for every `L` with `L.ModularSpectrum`. The one statement on disk that such an `L` exists, `laxPhillips_modular_exists`
  (`intake/raw/plans_2026-11-01/scattering/Scattering.lean:1219`), is `sorry` there and cut from
  `Definitions/Def_RH_Triangle_Scattering.lean`; `rg --no-ignore --hidden` over every `*.lean` for `ModularSpectrum` and
  `laxPhillips_modular_exists` finds no other, so these two may be vacuous. `RH.YMPositivity.rh_iff_weilKernel_gt_seven_halves`
  is among the candidate's uses but in neither its proposed nor its corrected fill list; not built.
- **R1-09 and R2-13** (fix, the same content): `Thesis`, 4 theorems: the Casimir Hankel cone, the Casimir atoms, the
  Selberg time reversal, and `EFBridge.stability_explicit_formula` (written by hand, because its statement is the root
  `stability` and `tie_fill` refuses that; kept as R1-09's checker asked, for its route through the explicit formula).
  Left out as duplicates: `liCoeff_nonneg_of_thesisRH` (its statement is `FromTieOut`'s
  `Connections.Wire.widen_core_iff_li_nonneg`), `WardSpectral.spectral_of_rh` (`FromTieOut`'s
  `WardSpectral.spectral_iff_rh`), `Window.windowPositivity_of_rh` (its conclusion is `RH.Thesis.StabilityHypothesis`
  written out, the root `stability`).
- **R2-14 and R1-10** (fix): `SecondRing`, 6 theorems: the Weil triangle and companion unitarity in `RH.Plans.Stitches`,
  companion unitarity in `RH.Companion` (by hand: `RH.Companion.companionUnitary_of` with the Stitches triangle, which
  checks by the definitional equality of the copies), the fold step pointwise, Weil-parity convolution positivity, and the
  far-pairing bound from photon-free positivity. Left out: `RH.Plans.FillM3M7.companionUnitary` (`FromTieOut`'s
  `Plans.FillM3M7.companionUnitary_iff_mathlibRH` states it), and `YMPositivity.nnKernel_of_stability` filled (its
  statement is `Iffs`'s `YMPositivity.weilKernel_nnKernel`).
- **R1-11** (fix): `Ramanujan`, 3 theorems: the two pair-function bounds at every prime (by hand, with `type_of%`, the
  window bound `RamanujanAt q` from `RH.CoinPays.ramanujanAt hq`), and the dilation far-pairing bound. Left out:
  `HconvLevels.tower_hypotheses` (its statement is `Iffs`'s `HconvLevels.tower_door_input`), and `pairAt_le_sq`, named in
  the candidate's uses but not in its corrected Lean.

The quick test `scratch/dups.lean` (`dups.out`) also lists the pairs of `RH.TieOutFill` theorems with one statement: only
`stability` and `EFBridge.stability_explicit_formula` remain, kept on purpose. It compares elaborated statements by
`Expr` equality, within the six modules' imports; a duplicate up to definitional equality or outside those imports is not
detected by it.

## Not filed here

This pass did not run `scripts/mk_roots.sh` (no line in `Vendor.lean`), and wrote no row in `dag/backlog.tsv`,
`dag/STATE.md`, `scripts/intake_modules.tsv`, and no `AREA_OF_PREFIX` entry for `RH.TieOutFill` in `scripts/viewer.py`;
nothing is committed.

## Quick tests (`scratch/`, not receipts)

- `dups.lean` → `dups.out`: every `RH.TieOutFill` theorem against every theorem in its imports with the same elaborated
  statement, with `sorryAx` checked; and the axioms of each. Its first run found the ten duplicates of tree theorems
  named above; its second, with the comparison among the new theorems added, found five pairs, of which four were removed
  (`door_348.in0`, `riemannHypothesis_of_poincare.in0`, `nnKernel`, `tower_hypotheses`).
- `statements.lean` → `statements.out`: every theorem's statement, read into the sections below.

## Not built from the tie-out, and why

**The tie-out entries that conclude a root again** (8):
- `RH.AlpoClose.EveryCharacter`: `RH.TieOut.Door.AlpoClose.leaf_of_everyCharacter.in0`, `RH.TieOut.Door.AlpoClose.riemannHypothesis_of_everyCharacter.in0`.
- `RiemannHypothesis`: `RH.TieOut.Door.FoldOrbits.zeta_ne_zero_of_rh.in0_vendored`, `RH.TieOut.Door.Hub.mathlibRH_imp_thesisRH.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_10.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_116.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_453.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_512.in0_vendored`.

**The tie-out entries whose statement is literally a root used here or `RH.CoinPays.ramanujanAt`** (24, in 8 statements):
- `∀ {q : ℕ}, Nat.Prime q → RH.BoundGivesHeat.RamanujanAt q`, the theorem `RH.CoinPays.ramanujanAt`: `RH.TieOut.BoundGivesHeat.rh_iff_ramanujanAt`, `RH.TieOut.Door.BoundGivesHeat.riemannHypothesis_of_ramanujanAt.in2`, `RH.TieOut.Door.BoundGivesHeat.zeta_ne_zero_of_ramanujanAt.in2`.
- `RH.Companion.RamanujanBound`, the theorem `RH.RootFill.HeatRamanujan.ramanujanBound`: `RH.TieOut.BoundGivesHeat.rh_iff_ramanujanBound_vendored`, `RH.TieOut.Door.BoundGivesHeat.riemannHypothesis_of_ramanujanBound.in0_vendored`.
- `RH.Thesis.RiemannHypothesis`, the theorem `RH.TieOutFill.thesisRH`: `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH_vendored`, `RH.TieOut.Door.Window.leaf_of_thesisRH.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_330.in0_vendored`.
- `RH.FoldOrbits.FoldStep`, the theorem `RH.RootFill.FoldOrbits.foldStep`: `RH.TieOut.FoldOrbits.foldStep_iff_rh_vendored`, `RH.TieOut.Door.FoldOrbits.rh_of_foldStep.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_112.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_339.in0_vendored`.
- `RH.Hub.Leaf`, the theorem `RH.TieOutFill.leaf`: `RH.TieOut.Hub.leaf_iff_mathlibRH_vendored`.
- `RH.Thesis.PhotonFree.PhotonFreePositivity`, the theorem `RH.RootFill.GrossKeatingHeight.photonFree`: `RH.TieOut.Hub.leaf_iff_photonFree_vendored`, `RH.TieOut.Door.OneSided.riemannHypothesis_of_photonFreePos.in0_vendored`, `RH.TieOut.Door.OneSided.zeta_ne_zero_of_photonFreePos.in0_vendored`, `RH.TieOut.Door.Thesis.PhotonFree.zeta_ne_zero_of_photonFree.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_316.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_68.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_72.in0_vendored`.
- `RH.Thesis.StabilityHypothesis`, the theorem `RH.TieOutFill.stability`: `RH.TieOut.Hub.leaf_iff_stability_vendored`.
- `RH.OneSided.DilationRamanujan`, the theorem `RH.RootFill.OneSided.dilationRamanujan`: `RH.TieOut.OneSided.riemannHypothesis_iff_dilationRamanujan`, `RH.TieOut.Door.OneSided.riemannHypothesis_of_dilationRamanujan.in0`, `RH.TieOut.Door.OneSided.zeta_ne_zero_of_dilationRamanujan.in0`.

**Refused by `tie_fill`: the statement left is a root's proposition by definitional equality** (29 entries):
- `RH.TieOut.RiemannRochAttack.h1_nonneg_iff_rh_vendored`: RH.Thesis.StabilityHypothesis, by definitional equality (RH.TieOutFill.stability).
- `RH.TieOut.Door.Thesis.Fib.zeta_ne_zero_of_golden_induction.in2_vendored` (with `RH.TieOut.Door.WiringAuto.door_200.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_201.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_202.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_203.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_204.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_205.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_208.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_209.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_210.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_211.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_212.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_213.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_214.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_216.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_220.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_222.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_223.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_224.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_225.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_226.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_227.in2_vendored`, `RH.TieOut.Door.WiringAuto.door_230.in2_vendored`, the same statement): RH.Thesis.PhotonFree.PhotonFreePositivity, by definitional equality (RH.RootFill.GrossKeatingHeight.photonFree).
- `RH.TieOut.Door.WiringAuto.door_316.in1_vendored` (with `RH.TieOut.Door.WiringAuto.door_68.in1_vendored`, `RH.TieOut.Door.WiringAuto.door_72.in1_vendored`, the same statement): PhotonFreePositivity → RH.Companion.RamanujanBound; with photon-free positivity supplied it is RH.Companion.RamanujanBound (RH.RootFill.HeatRamanujan.ramanujanBound).
- `RH.TieOut.Door.WiringAuto.door_8.in0_vendored`: RH.FoldOrbits.FoldStep, by definitional equality (RH.RootFill.FoldOrbits.foldStep).
- `RH.TieOut.Door.riemann_hypothesis_of_zeta_ne_zero.in0_vendored`: RH.Hub.Leaf, by definitional equality (RH.TieOutFill.leaf).

**Refused by `tie_fill`: the statement left concludes RH again under hypotheses** (14 entries, door inputs of `RH.WiringAuto`):
- `RH.TieOut.Door.WiringAuto.door_173.in5_vendored`: concludes RH.Thesis.RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_193.in5_vendored`: concludes RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_202.in5_vendored`: concludes RH.Thesis.RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_224.in5_vendored`: concludes RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_235.in3_vendored`: concludes RH.Thesis.RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_255.in3_vendored`: concludes RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_265.in3_vendored`: concludes RH.Thesis.RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_286.in3_vendored`: concludes RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_32.in1`: concludes RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_362.in1_vendored`: concludes RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_402.in2_vendored`: concludes RH.Thesis.RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_422.in2_vendored`: concludes RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_77.in5_vendored`: concludes RH.Thesis.RiemannHypothesis again, under hypotheses.
- `RH.TieOut.Door.WiringAuto.door_97.in5_vendored`: concludes RiemannHypothesis again, under hypotheses.

**The statement is already a theorem in the file's imports** (quick test `scratch/dups.lean`, equality of elaborated statements; 14 entries):
- `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis_vendored` (with `RH.TieOut.Door.Stitch.riemannHypothesis_of_widen_core.in0_vendored`, the same statement): its statement is already the theorem RH.Stitch.TransferStep.widen_core.
- `RH.TieOut.Plans.WidenPrime.widenCore_iff_pfLevel`: its statement is already the theorem RH.RootFill.Plans.WidenPrime.widenCore.
- `RH.TieOut.rh_iff_re_logDeriv_xi_nonneg_vendored` (with `RH.TieOut.Door.riemannHypothesis_of_re_logDeriv_xi_nonneg.in0_vendored`, the same statement): its statement is already the theorem RH.RootFill.re_logDeriv_xi_nonneg.
- `RH.TieOut.Golden.goldenRH_of_everyCharacter`: its statement is already the theorem RH.Golden.goldenRH.
- `RH.TieOut.CoinDoor.rh_iff_coin_pays`: its statement is already the theorem RH.CoinPays.coin_pays.
- `RH.TieOut.Connections.Wire.widen_core_iff_curveTowerLimit_vendored` (with `RH.TieOut.Door.DoorCascade.rh_of_curveTowerLimit.in0_vendored`, the same statement): its statement is already the theorem RH.RootFill.DoorCascade.curveTowerLimit.
- `RH.TieOut.Door.WiringAuto.door_163.in0_vendored` (with `RH.TieOut.Door.WiringAuto.door_477.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_517.in0_vendored`, the same statement): its statement is already the theorem RH.Stitch.TransferStep.widen_core_ge_three.
- `RH.TieOut.Connections.Wire.widen_core_iff_rungDefinite_all_vendored` (with `RH.TieOut.Door.FoldOrbits.rh_of_rungDefinite.in0_vendored`, the same statement): its statement is already the theorem RH.RootFill.FoldOrbits.rungDefinite.

**The statement, printed differently in the tie-out, is that of another line of `FromTieOut`** (10 entries):
- `RH.TieOut.Door.WiringAuto.door_348.in0_vendored` (with `RH.TieOut.Door.WiringAuto.door_362.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_372.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_382.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_384.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_386.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_387.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_390.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_393.in0_vendored`, the same statement): its statement is the statement of RH.TieOutFill.Connections.WidenShell.posAt_succ_iff_crossBound (this file).
- `RH.TieOut.Door.ZQSwitch.MagicMap.riemannHypothesis_of_poincare.in0_vendored`: its statement is the statement of RH.TieOutFill.ZQSwitch.MagicMap.widen_core_iff_poincare (this file).

## The theorems

### `Fill`: the roots

#### `RH.TieOutFill.thesisRH`

RH in the thesis's form, `RH.Thesis.RiemannHypothesis`, from `RH.riemann_hypothesis` through `RH.Hub.mathlibRH_imp_thesisRH`. On the proof path: the root, for the statements that take RH in that form.

```lean
RH.Thesis.RiemannHypothesis
```

#### `RH.TieOutFill.leaf`

The leaf `RH.Hub.Leaf`: `riemannZeta s ≠ 0` whenever `½ < Re s`. On the proof path: the root, for the statements that take the leaf as a hypothesis or as one side of an equivalence.

```lean
RH.Hub.Leaf
```

#### `RH.TieOutFill.stability`

Weil's stability hypothesis, `RH.Thesis.StabilityHypothesis`: the Weil form is nonnegative on every window of every level `x > 1`, from the leaf through `RH.Hub.leaf_iff_stability`. On the proof path: the root read as Weil positivity, for the statements that take it.

```lean
RH.Thesis.StabilityHypothesis
```

### `FromTieOut`: the tie-out read off the roots (R1-07)

#### `RH.TieOutFill.Bootstrap.Kerr.rh_iff_zeros_in_gap`

Source `RH.TieOut.Bootstrap.Kerr.rh_iff_zeros_in_gap`; joins the equivalence `RH.Bootstrap.Kerr.rh_iff_zeros_in_gap`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_gap.in0`.

```lean
∀ (ρ : ℂ),
  RH.Thesis.IsNontrivialZero ρ →
    (RH.Bootstrap.Kerr.slitVar ρ).im = 0 ∧
      Real.exp (-(2 * Real.arsinh 1)) ≤ (RH.Bootstrap.Kerr.slitVar ρ).re ∧
        (RH.Bootstrap.Kerr.slitVar ρ).re ≤ Real.exp (2 * Real.arsinh 1)
```

#### `RH.TieOutFill.Bootstrap.Winding.rh_iff_winding_bound`

Source `RH.TieOut.Bootstrap.Winding.rh_iff_winding_bound_vendored`; joins the equivalence `RH.Bootstrap.Winding.rh_iff_winding_bound`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.Bootstrap.Winding.riemannHypothesis_of_winding_bound.in0_vendored`.

```lean
∀ (ρ : ℂ),
  RH.Thesis.IsNontrivialZero ρ → ∃ ℓ, 1 < ℓ ∧ ∃ C, ∀ (k : ℕ), ‖(↑ℓ ^ ρ) ^ k + (↑ℓ ^ (1 - ρ)) ^ k‖ ≤ C * √ℓ ^ k
```

#### `RH.TieOutFill.BrandtSeries.rh_iff_eisEigen_zeros`

Source `RH.TieOut.BrandtSeries.rh_iff_eisEigen_zeros`; joins the equivalence `RH.BrandtSeries.rh_iff_eisEigen_zeros`, its other side from `RiemannHypothesis`.

```lean
∀ {p : ℕ},
  Nat.Prime p →
    ∀ (s : ℂ), 0 < s.re → s.re < 2 → RH.BrandtSeries.eisEigen p s = 0 → s.re = 1 / 2 ∨ s.re = 1 ∨ s.re = 3 / 2
```

#### `RH.TieOutFill.Bridge.DeBruijn.realRooted_zero_iff_rh`

Source `RH.TieOut.Bridge.DeBruijn.realRooted_zero_iff_rh_vendored`; joins the equivalence `RH.Bridge.DeBruijn.realRooted_zero_iff_rh`, its other side from `RiemannHypothesis`.

```lean
RH.Thesis.Polya.RealRooted 0
```

#### `RH.TieOutFill.ConnectLeeYang.rh_iff_realRooted_approximants`

Source `RH.TieOut.ConnectLeeYang.rh_iff_realRooted_approximants_vendored`; joins the equivalence `RH.ConnectLeeYang.rh_iff_realRooted_approximants`, its other side from `RiemannHypothesis`.

```lean
∃ F,
  (∀ (k : ℕ), Differentiable ℂ (F k)) ∧
    (∀ (k : ℕ) (z : ℂ), F k z = 0 → z.im = 0) ∧ TendstoLocallyUniformly F RH.ConnectLeeYang.xiLine Filter.atTop
```

#### `RH.TieOutFill.Connections.NullWindow.riemannHypothesis_iff_lowerAt_tendsto`

Source `RH.TieOut.Connections.NullWindow.riemannHypothesis_iff_lowerAt_tendsto`; joins the equivalence `RH.Connections.NullWindow.riemannHypothesis_iff_lowerAt_tendsto`, its other side from `RiemannHypothesis`.

```lean
∃ x m,
  Filter.Tendsto x Filter.atTop Filter.atTop ∧
    Filter.Tendsto m Filter.atTop (nhds 0) ∧ ∀ (k : ℕ), RH.Connections.NullWindow.LowerAt (x k) (m k)
```

#### `RH.TieOutFill.Connections.WidenShell.posAt_succ_iff_crossBound`

Source `RH.TieOut.Connections.WidenShell.posAt_succ_iff_crossBound_vendored`; joins the equivalence `RH.Connections.WidenShell.posAt_succ_iff_crossBound`, its other side from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`.

```lean
∀ {n : ℕ}, 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel ↑n → RH.Connections.WidenShell.CrossBound n
```

#### `RH.TieOutFill.Connections.WidenShell.posAt_succ_iff_crossBound_of_shell`

Source `RH.TieOut.Connections.WidenShell.posAt_succ_iff_crossBound_of_shell_vendored`; joins the equivalence `RH.Connections.WidenShell.posAt_succ_iff_crossBound_of_shell`, its other side from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`.

```lean
∀ {n : ℕ},
  2 ≤ n →
    RH.Thesis.Transfer.PFLevel ↑n →
      (∀ (e : ℝ → ℝ), RH.Connections.WidenShell.ShellWindow n e → 0 ≤ RH.Thesis.weilForm (↑n) e) →
        RH.Connections.WidenShell.CrossBound n
```

#### `RH.TieOutFill.Connections.Wire.widen_core_iff_allLevels`

Source `RH.TieOut.Connections.Wire.widen_core_iff_allLevels_vendored`; joins the equivalence `RH.Connections.Wire.widen_core_iff_allLevels`, its other side from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.Paths.FirstFailure.rh_of_allLevels.in0_vendored`.

```lean
∀ (n : ℕ), 2 ≤ n → RH.Thesis.Transfer.PFLevel ↑n
```

#### `RH.TieOutFill.Connections.Wire.widen_core_iff_lambdaT_le_zero`

Source `RH.TieOut.Connections.Wire.widen_core_iff_lambdaT_le_zero_vendored`; joins the equivalence `RH.Connections.Wire.widen_core_iff_lambdaT_le_zero`, its other side from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`.

```lean
RH.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT ≤ 0
```

#### `RH.TieOutFill.Connections.Wire.widen_core_iff_li_nonneg`

Source `RH.TieOut.Connections.Wire.widen_core_iff_li_nonneg_vendored`; joins the equivalence `RH.Connections.Wire.widen_core_iff_li_nonneg`, its other side from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`.

```lean
∀ (n : ℕ), 0 ≤ RH.DoorDeBruijn.LiXi.liCoeff n
```

#### `RH.TieOutFill.Connections.Wire.widen_core_iff_rungMap_all`

Source `RH.TieOut.Connections.Wire.widen_core_iff_rungMap_all_vendored`; joins the equivalence `RH.Connections.Wire.widen_core_iff_rungMap_all`, its other side from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.RungRoute.riemannHypothesis_of_rungMaps.in0_vendored`.

```lean
∀ (D : ℝ), 2 < D → D ≤ 4 → RH.RungRoute.RungMap D
```

#### `RH.TieOutFill.Connections.Wire.widen_core_iff_weilHodgeIndex`

Source `RH.TieOut.Connections.Wire.widen_core_iff_weilHodgeIndex_vendored`; joins the equivalence `RH.Connections.Wire.widen_core_iff_weilHodgeIndex`, its other side from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`.

```lean
RH.Paths.WeilHodge.WeilHodgeIndex
```

#### `RH.TieOutFill.ConnesVSQuad.Wire.rh_iff_no_badRung_lt_four`

Source `RH.TieOut.ConnesVSQuad.Wire.rh_iff_no_badRung_lt_four_vendored`; joins the equivalence `RH.ConnesVSQuad.Wire.rh_iff_no_badRung_lt_four`, its other side from `RiemannHypothesis`.

```lean
∀ (D : ℝ), 2 < D → D < 4 → D ∉ RH.FoldOrbits.badRungs
```

#### `RH.TieOutFill.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg`

Source `RH.TieOut.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg_vendored`; joins the equivalence `RH.ConnesVSQuad.Wire.rh_iff_weilPairing_nonneg`, its other side from `RiemannHypothesis`.

```lean
∀ (n : ℕ),
  2 ≤ n →
    ∀ (g : ℝ → ℝ),
      RH.Thesis.IsWindow (↑n) g →
        RH.Thesis.poleMoment g = 0 →
          0 ≤
            ((∫ (y : ℝ) in 0..Real.log ↑n,
                  2 * Real.cosh (y / 2) *
                    (RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) y +
                        RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (-y)).re) +
                RH.ConnesVSQuad.archPair (Real.log ↑n) fun y =>
                  (RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) y +
                      RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (-y)).re) +
              ∑ k ∈ Finset.Icc 1 ⌊↑n⌋₊,
                -(ArithmeticFunction.vonMangoldt k / √↑k) *
                  (RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (Real.log ↑k) +
                      RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (-Real.log ↑k)).re
```

#### `RH.TieOutFill.Counting.B.rh_iff_floor_ge_flips`

Source `RH.TieOut.Counting.B.rh_iff_floor_ge_flips_vendored`; joins the equivalence `RH.Counting.B.rh_iff_floor_ge_flips`, its other side from `RiemannHypothesis`.

```lean
∀ (x : ℝ),
  1 < x →
    ∀ (g : ℝ → ℝ),
      RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → RH.Counting.B.flipTerm x g ≤ RH.Counting.B.floorTerm g
```

#### `RH.TieOutFill.Counting.D.rh_iff_count`

Source `RH.TieOut.Counting.D.rh_iff_count_vendored`; joins the equivalence `RH.Counting.D.rh_iff_count`, its other side from `RiemannHypothesis`.

```lean
∀ (T : ℝ), 0 < T → RH.Counting.D.N₀ T = RH.Counting.D.N T
```

#### `RH.TieOutFill.DimensionCollapse.rh_iff_d4Lines`

Source `RH.TieOut.DimensionCollapse.rh_iff_d4Lines_vendored`; joins the equivalence `RH.DimensionCollapse.rh_iff_d4Lines`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_294.in0_vendored`, `RH.TieOut.Door.WiringPass.riemannHypothesis_of_d4Lines_explicit.in0_vendored`.

```lean
RH.DimensionCollapse.D4Lines
```

#### `RH.TieOutFill.DimensionCollapse.rh_iff_e8Lines`

Source `RH.TieOut.DimensionCollapse.rh_iff_e8Lines_vendored`; joins the equivalence `RH.DimensionCollapse.rh_iff_e8Lines`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_293.in0_vendored`, `RH.TieOut.Door.WiringPass.riemannHypothesis_of_e8Lines_explicit.in0_vendored`.

```lean
RH.DimensionCollapse.E8Lines
```

#### `RH.TieOutFill.DoorDeBruijn.LiXi.thesisRH_iff_li_poly_lower`

Source `RH.TieOut.DoorDeBruijn.LiXi.thesisRH_iff_li_poly_lower_vendored`; joins the equivalence `RH.DoorDeBruijn.LiXi.thesisRH_iff_li_poly_lower`, its other side from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`. The same statement is also the tie-out's `RH.TieOut.Door.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower.in0_vendored`, `RH.TieOut.Door.DoorDeBruijn.LiXi.thesisRH_of_li_poly_lower.in0_vendored`.

```lean
∃ C K, ∀ (n : ℕ), -C * (↑n + 1) ^ K ≤ RH.DoorDeBruijn.LiXi.liCoeff n
```

#### `RH.TieOutFill.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower`

Source `RH.TieOut.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower_vendored`; joins the equivalence `RH.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower`, its other side from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`. The same statement is also the tie-out's `RH.TieOut.Door.DoorDeBruijn.LiXi.riemannHypothesis_of_li_subexp_lower.in0_vendored`, `RH.TieOut.Door.DoorDeBruijn.LiXi.thesisRH_of_li_subexp_lower.in0_vendored`.

```lean
∀ (b : ℝ), 1 < b → ∃ C, ∀ (n : ℕ), -C * b ^ n ≤ RH.DoorDeBruijn.LiXi.liCoeff n
```

#### `RH.TieOutFill.EFBridge.riemannHypothesis_iff_offLine_zero`

Source `RH.TieOut.EFBridge.riemannHypothesis_iff_offLine_zero`; joins the equivalence `RH.EFBridge.riemannHypothesis_iff_offLine_zero`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.EFBridge.riemannHypothesis_of_offLine_zero.in0`.

```lean
∀ (x : ℝ),
  1 < x → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → RH.EFBridge.offLineSum g = 0
```

#### `RH.TieOutFill.EisensteinPoint.rh_iff_eisenstein_points`

Source `RH.TieOut.EisensteinPoint.rh_iff_eisenstein_points_vendored`; joins the equivalence `RH.EisensteinPoint.rh_iff_eisenstein_points`, its other side from `RiemannHypothesis`.

```lean
∀ (D : ℝ), 2 < D → D ≤ 4 → ∀ (t : ℝ), RH.EisensteinPoint.eisL (↑D / 4) (1 / 2 + ↑t * Complex.I) ≠ 0
```

#### `RH.TieOutFill.FoldOrbits.noSplit_iff_rh`

Source `RH.TieOut.FoldOrbits.noSplit_iff_rh_vendored`; joins the equivalence `RH.FoldOrbits.noSplit_iff_rh`, its other side from `RiemannHypothesis`.

```lean
∀ (D : ℝ), RH.FoldOrbits.NoSplit D
```

#### `RH.TieOutFill.FoldOrbits.orbitFoldStep_iff_foldStep`

Source `RH.TieOut.FoldOrbits.orbitFoldStep_iff_foldStep_vendored`; joins the equivalence `RH.FoldOrbits.orbitFoldStep_iff_foldStep`, its other side from `RiemannHypothesis` through `RH.TieOut.FoldOrbits.foldStep_iff_rh`. The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_11.in0_vendored`, `RH.TieOut.Door.WiringPass.riemannHypothesis_of_orbitFoldStep.in0_vendored`.

```lean
RH.FoldOrbits.OrbitFoldStep
```

#### `RH.TieOutFill.FoldOrbits.rh_iff_no_badRung`

Source `RH.TieOut.FoldOrbits.rh_iff_no_badRung_vendored`; joins the equivalence `RH.FoldOrbits.rh_iff_no_badRung`, its other side from `RiemannHypothesis`.

```lean
∀ (D : ℝ), 2 < D → D ≤ 4 → D ∉ RH.FoldOrbits.badRungs
```

#### `RH.TieOutFill.FoldStepChase.foldStepAt_four_iff_quasiRH`

Source `RH.TieOut.FoldStepChase.foldStepAt_four_iff_quasiRH_vendored`; joins the equivalence `RH.FoldStepChase.foldStepAt_four_iff_quasiRH`, its other side from `RiemannHypothesis` through `RH.TieOut.FoldOrbits.foldStep_iff_rh`. The same statement is also the tie-out's `RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa.in0_vendored`, `RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt.in0_vendored`.

```lean
∃ θ < 1, RH.FoldStepChase.ZeroFreeAbove θ
```

#### `RH.TieOutFill.FoldStepChase.foldStepAt_four_iff_uniform`

Source `RH.TieOut.FoldStepChase.foldStepAt_four_iff_uniform_vendored`; joins the equivalence `RH.FoldStepChase.foldStepAt_four_iff_uniform`, its other side from `RiemannHypothesis` through `RH.TieOut.FoldOrbits.foldStep_iff_rh`.

```lean
∃ ε, 0 < ε ∧ ∀ (T D'' : ℝ), 2 < D'' → 4 - ε < D'' → D'' ≤ 4 → RH.FoldStepChase.RungDefiniteUpTo D'' T
```

#### `RH.TieOutFill.FoldStepChase.foldStepAt_iff_abscissa`

Source `RH.TieOut.FoldStepChase.foldStepAt_iff_abscissa_vendored`; joins the equivalence `RH.FoldStepChase.foldStepAt_iff_abscissa`, its other side from `RiemannHypothesis` through `RH.TieOut.FoldOrbits.foldStep_iff_rh`.

```lean
∀ {D : ℝ}, 2 < D → D ≤ 4 → RH.FoldStepChase.ZeroFreeAbove (D / 4) → ∃ θ < D / 4, RH.FoldStepChase.ZeroFreeAbove θ
```

#### `RH.TieOutFill.FoldStepChase.foldStep_iff_abscissa`

Source `RH.TieOut.FoldStepChase.foldStep_iff_abscissa_vendored`; joins the equivalence `RH.FoldStepChase.foldStep_iff_abscissa`, its other side from `RiemannHypothesis` through `RH.TieOut.FoldOrbits.foldStep_iff_rh`. The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_7.in0_vendored`.

```lean
∀ (c : ℝ), 1 / 2 < c → c ≤ 1 → RH.FoldStepChase.ZeroFreeAbove c → ∃ θ < c, RH.FoldStepChase.ZeroFreeAbove θ
```

#### `RH.TieOutFill.FoldStepChase.rungs_definite_iff_zeroFree`

Source `RH.TieOut.FoldStepChase.rungs_definite_iff_zeroFree_vendored`; joins the equivalence `RH.FoldStepChase.rungs_definite_iff_zeroFree`, its other side from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_rungDefinite_all`.

```lean
∀ {θ : ℝ}, 1 / 2 ≤ θ → RH.FoldStepChase.ZeroFreeAbove θ
```

#### `RH.TieOutFill.GhostParity.rh_iff_ghost_free`

Source `RH.TieOut.GhostParity.rh_iff_ghost_free_vendored`; joins the equivalence `RH.GhostParity.rh_iff_ghost_free`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ), RH.Thesis.IsNontrivialZero s → RH.Thesis.Reflection.reflect s = s
```

#### `RH.TieOutFill.GrossKeatingHeight.gkSplit_noBorn_iff`

Source `RH.TieOut.GrossKeatingHeight.gkSplit_noBorn_iff`; joins the equivalence `RH.GrossKeatingHeight.gkSplit_noBorn_iff`, its other side from `RiemannHypothesis`.

```lean
∀ (G : RH.GrossKeatingHeight.GKType) {t₀ : G.Idx},
  0 < G.eisCoeff t₀ →
    ∃ cycles weight,
      (∀ (x : ℝ) (g : ℝ → ℝ) (t : G.Idx), 0 ≤ weight x g t) ∧
        ∀ (x : ℝ),
          1 < x →
            ∀ (g : ℝ → ℝ),
              RH.Thesis.IsWindow x g →
                RH.Thesis.poleMoment g = 0 → RH.Thesis.weilForm x g = ∑ t ∈ cycles x g, weight x g t * G.eisCoeff t
```

#### `RH.TieOutFill.GrossKeatingHeight.heightHalf_zero_iff`

Source `RH.TieOut.GrossKeatingHeight.heightHalf_zero_iff`; joins the equivalence `RH.GrossKeatingHeight.heightHalf_zero_iff`, its other side from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_weilHodgeIndex`.

```lean
RH.GrossKeatingHeight.HeightHalf fun x0 x1 => 0
```

#### `RH.TieOutFill.GrossKeatingHeight.nonempty_gkHeight_iff`

Source `RH.TieOut.GrossKeatingHeight.nonempty_gkHeight_iff`; joins the equivalence `RH.GrossKeatingHeight.nonempty_gkHeight_iff`, its other side from `RiemannHypothesis`.

```lean
∀ (G : RH.GrossKeatingHeight.GKType), Nonempty (RH.GrossKeatingHeight.GKHeight G)
```

#### `RH.TieOutFill.HawkingPage.rh_iff_confined_rungs`

Source `RH.TieOut.HawkingPage.rh_iff_confined_rungs`; joins the equivalence `RH.HawkingPage.rh_iff_confined_rungs`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.HawkingPage.riemannHypothesis_of_confined_rungs.in0`.

```lean
∀ (D : ℝ), 2 < D → RH.HawkingPage.z (RH.HawkingPage.yRung D) ≤ 1 → RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.HawkingPage.rh_iff_flips_le_oneLoopFloor`

Source `RH.TieOut.HawkingPage.rh_iff_flips_le_oneLoopFloor`; joins the equivalence `RH.HawkingPage.rh_iff_flips_le_oneLoopFloor`, its other side from `RiemannHypothesis`.

```lean
∀ (x : ℝ),
  1 < x →
    ∀ (g : ℝ → ℝ),
      RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → RH.Counting.B.flipTerm x g ≤ RH.HawkingPage.oneLoopFloor g
```

#### `RH.TieOutFill.HawkingPage.rh_iff_primeTrace_le_oneLoop`

Source `RH.TieOut.HawkingPage.rh_iff_primeTrace_le_oneLoop`; joins the equivalence `RH.HawkingPage.rh_iff_primeTrace_le_oneLoop`, its other side from `RiemannHypothesis`.

```lean
∀ (x : ℝ),
  1 < x →
    ∀ (g : ℝ → ℝ),
      RH.Thesis.IsWindow x g →
        RH.Thesis.poleMoment g = 0 → RH.HawkingPage.primeFlips x g ≤ RH.HawkingPage.oneLoopFloor g
```

#### `RH.TieOutFill.HawkingPage.rh_iff_pullback_and_exceptional`

Source `RH.TieOut.HawkingPage.rh_iff_pullback_and_exceptional`; joins the equivalence `RH.HawkingPage.rh_iff_pullback_and_exceptional`, its other side from `RiemannHypothesis`.

```lean
(∀ (D : ℝ),
    2 < D → D < 4 → RH.FoldOrbits.RungDefinite (RH.HawkingPage.dualRung D) → RH.FoldOrbits.RungDefinite D) ∧
  ∀ (n : ℕ), 1 ≤ n → RH.FoldOrbits.RungDefinite (RH.HawkingPage.dualRung (8 * ↑n + 12))
```

#### `RH.TieOutFill.HeatStep.rh_iff_paysHeat`

Source `RH.TieOut.HeatStep.rh_iff_paysHeat`; joins the equivalence `RH.HeatStep.rh_iff_paysHeat`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.HeatStep.riemannHypothesis_of_paysHeat.in0`.

```lean
∀ (n : ℕ), 4 ≤ n → RH.HeatStep.PaysHeatAt ↑n
```

#### `RH.TieOutFill.Helicity.rh_iff_no_antiAligned`

Source `RH.TieOut.Helicity.rh_iff_no_antiAligned_vendored`; joins the equivalence `RH.Helicity.rh_iff_no_antiAligned`, its other side from `RiemannHypothesis`.

```lean
∀ (ρ : ℂ), RH.FoldOrbits.StripZero ρ → 0 ≤ RH.Helicity.helicity ρ
```

#### `RH.TieOutFill.HodgeRealisation.rh_iff_nonempty_hodgeRealisation`

Source `RH.TieOut.HodgeRealisation.rh_iff_nonempty_hodgeRealisation_vendored`; joins the equivalence `RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation`, its other side from `RiemannHypothesis`.

```lean
Nonempty RH.HodgeRealisation.HodgeRealisation
```

#### `RH.TieOutFill.HorizonWindow.rh_iff_window_rungs`

Source `RH.TieOut.HorizonWindow.rh_iff_window_rungs`; joins the equivalence `RH.HorizonWindow.rh_iff_window_rungs`, its other side from `RiemannHypothesis`.

```lean
∀ (D : ℝ), 2 * √2 < RH.HorizonWindow.rungTemp D → RH.HorizonWindow.rungTemp D < 3 → RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.HorizonWindow.rh_iff_zero_horizons_coincide`

Source `RH.TieOut.HorizonWindow.rh_iff_zero_horizons_coincide_vendored`; joins the equivalence `RH.HorizonWindow.rh_iff_zero_horizons_coincide`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n, s = -2 * (↑n + 1)) → s ≠ 1 → ‖2 ^ (-s)‖ = ‖2 ^ (s - 1)‖
```

#### `RH.TieOutFill.Hub.leaf_iff_selfAdjoint`

Source `RH.TieOut.Hub.leaf_iff_selfAdjoint_vendored`; joins the equivalence `RH.Hub.leaf_iff_selfAdjoint`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`.

```lean
RH.Hub.SelfAdjointFace
```

#### `RH.TieOutFill.KerrComplexTime.rh_iff_corner_temperature`

Source `RH.TieOut.KerrComplexTime.rh_iff_corner_temperature`; joins the equivalence `RH.KerrComplexTime.rh_iff_corner_temperature`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.KerrComplexTime.Wire.riemannHypothesis_of_cool_corners.in0`.

```lean
∀ (D : ℝ),
  2 < D →
    RH.KerrComplexTime.km (D / 4) (√(D - 1) / 2) / (2 * Real.pi) ≤
        RH.KerrComplexTime.km (4 / 4) (√(4 - 1) / 2) / (2 * Real.pi) →
      RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.KerrComplexTime.rh_iff_resonances_inner_horizon`

Source `RH.TieOut.KerrComplexTime.rh_iff_resonances_inner_horizon`; joins the equivalence `RH.KerrComplexTime.rh_iff_resonances_inner_horizon`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ),
  0 < s.re →
    s.re < 1 / 2 →
      RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s → (2 * s).re = RH.KerrComplexTime.rm (4 / 4) (√(4 - 1) / 2)
```

#### `RH.TieOutFill.LeechLock.riemannHypothesis_iff_bwLock`

Source `RH.TieOut.LeechLock.riemannHypothesis_iff_bwLock`; joins the equivalence `RH.LeechLock.riemannHypothesis_iff_bwLock`, its other side from `RiemannHypothesis`.

```lean
RH.LeechLock.F16EulerNonvanishing → RH.LeechLock.BWLockOnLine
```

#### `RH.TieOutFill.LeechLock.riemannHypothesis_iff_bwLockSum`

Source `RH.TieOut.LeechLock.riemannHypothesis_iff_bwLockSum`; joins the equivalence `RH.LeechLock.riemannHypothesis_iff_bwLockSum`, its other side from `RiemannHypothesis`.

```lean
RH.LeechLock.BWLockSumOnLine
```

#### `RH.TieOutFill.LeechLock.riemannHypothesis_iff_leechLock`

Source `RH.TieOut.LeechLock.riemannHypothesis_iff_leechLock`; joins the equivalence `RH.LeechLock.riemannHypothesis_iff_leechLock`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.LeechLock.riemannHypothesis_of_leechLock.in1`.

```lean
RH.LeechLock.DeltaEulerNonvanishing → RH.LeechLock.LeechLockOnLine
```

#### `RH.TieOutFill.LeechLock.riemannHypothesis_iff_leechLockSum`

Source `RH.TieOut.LeechLock.riemannHypothesis_iff_leechLockSum`; joins the equivalence `RH.LeechLock.riemannHypothesis_iff_leechLockSum`, its other side from `RiemannHypothesis`.

```lean
RH.LeechLock.LeechLockSumOnLine
```

#### `RH.TieOutFill.LeechLock.riemannHypothesis_iff_lock`

Source `RH.TieOut.LeechLock.riemannHypothesis_iff_lock`; joins the equivalence `RH.LeechLock.riemannHypothesis_iff_lock`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.LeechLock.riemannHypothesis_of_lock.in7`.

```lean
∀ {k : ℕ} (hk : 3 ≤ k),
  Even k →
    4 ∣ k →
      ∀ (f : CuspForm (Matrix.SpecialLinearGroup.mapGL ℝ).range ↑k),
        RH.LeechLock.lockConst k ≠ 0 → RH.LeechLock.EulerNonvanishing hk f → RH.LeechLock.LockOnLine hk f
```

#### `RH.TieOutFill.LeechLock.riemannHypothesis_iff_lockSum`

Source `RH.TieOut.LeechLock.riemannHypothesis_iff_lockSum`; joins the equivalence `RH.LeechLock.riemannHypothesis_iff_lockSum`, its other side from `RiemannHypothesis`.

```lean
∀ {k : ℕ} (hk : 3 ≤ k),
  Even k →
    ∀ (f : CuspForm (Matrix.SpecialLinearGroup.mapGL ℝ).range ↑k),
      RH.LeechLock.lockConst k ≠ 0 → RH.LeechLock.LockSumOnLine hk f
```

#### `RH.TieOutFill.Letter.rh_iff_pointwise`

Source `RH.TieOut.Letter.rh_iff_pointwise`; joins the equivalence `RH.Letter.rh_iff_pointwise`, its other side from `RiemannHypothesis`.

```lean
∀ s ∈ RH.Letter.halfStrip, ∃ F S M, S = riemannZeta s * M ∧ ‖F - S‖ < ‖F‖
```

#### `RH.TieOutFill.LightCone.rh_iff_zeros_confined`

Source `RH.TieOut.LightCone.rh_iff_zeros_confined`; joins the equivalence `RH.LightCone.rh_iff_zeros_confined`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ),
  riemannZeta s = 0 →
    (¬∃ n, s = -2 * (↑n + 1)) → s ≠ 1 → (RH.LightCone.lam 2 s).im = 0 ∧ (RH.LightCone.lam 2 s).re ^ 2 ≤ 4 * 2
```

#### `RH.TieOutFill.LineCount.riemannHypothesis_iff_count`

Source `RH.TieOut.LineCount.riemannHypothesis_iff_count_vendored`; joins the equivalence `RH.LineCount.riemannHypothesis_iff_count`, its other side from `RiemannHypothesis`.

```lean
∀ (T : ℝ), RH.LineCount.N₀ T = RH.LineCount.N T
```

#### `RH.TieOutFill.OneSided.riemannHypothesis_iff_softLower`

Source `RH.TieOut.OneSided.riemannHypothesis_iff_softLower`; joins the equivalence `RH.OneSided.riemannHypothesis_iff_softLower`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.OneSided.riemannHypothesis_of_softLower.in0`.

```lean
∀ (e : ℝ), 0 < e → ∃ C, 0 ≤ C ∧ RH.OneSided.SoftLower e C
```

#### `RH.TieOutFill.P2M.ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds`

Source `RH.TieOut.P2M.ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds`; joins the equivalence `RH.P2M.ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds`, its other side from `RiemannHypothesis`.

```lean
∀ (t : ℝ) (ht : 0 < t),
  ConnesGreen.canonicalNegativeSynthesis t ht ∘SL
      ContinuousLinearMap.adjoint (ConnesGreen.canonicalNegativeSynthesis t ht) ≤
    ConnesGreen.canonicalPositiveCovariance t ht
```

#### `RH.TieOutFill.P2M.ConnesGreen.weilPositive_iff_all_full_covariance_bounds`

Source `RH.TieOut.P2M.ConnesGreen.weilPositive_iff_all_full_covariance_bounds`; joins the equivalence `RH.P2M.ConnesGreen.weilPositive_iff_all_full_covariance_bounds`, its other side from `RiemannHypothesis` through `RH.TieOut.P2M.ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds`.

```lean
∀ (g : ℝ → ℂ), ConnesRZ.IsTest g → 0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re
```

#### `RH.TieOutFill.Paths.Casimir.rh_iff_casimir_floor`

Source `RH.TieOut.Paths.Casimir.rh_iff_casimir_floor_vendored`; joins the equivalence `RH.Paths.Casimir.rh_iff_casimir_floor`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ),
  riemannZeta s = 0 →
    (¬∃ n, s = -2 * (↑n + 1)) →
      s ≠ 1 → (RH.Thesis.GraphCasimir.casimir s).im = 0 ∧ 1 / 4 ≤ (RH.Thesis.GraphCasimir.casimir s).re
```

#### `RH.TieOutFill.Paths.Scattering.rh_iff_casimir_parabola`

Source `RH.TieOut.Paths.Scattering.rh_iff_casimir_parabola_vendored`; joins the equivalence `RH.Paths.Scattering.rh_iff_casimir_parabola`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ),
  0 < s.re →
    s.re < 1 / 2 →
      RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s →
        (RH.Thesis.GraphCasimir.casimir s).re = 3 / 16 + 4 * (RH.Thesis.GraphCasimir.casimir s).im ^ 2
```

#### `RH.TieOutFill.Paths.Scattering.rh_iff_resonances_quarter`

Source `RH.TieOut.Paths.Scattering.rh_iff_resonances_quarter_vendored`; joins the equivalence `RH.Paths.Scattering.rh_iff_resonances_quarter`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s → s.re = 1 / 4
```

#### `RH.TieOutFill.Paths.Scattering.rh_iff_resonances_re_le_quarter`

Source `RH.TieOut.Paths.Scattering.rh_iff_resonances_re_le_quarter_vendored`; joins the equivalence `RH.Paths.Scattering.rh_iff_resonances_re_le_quarter`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s → s.re ≤ 1 / 4
```

#### `RH.TieOutFill.Paths.Scattering.rh_iff_zeta_two_mul`

Source `RH.TieOut.Paths.Scattering.rh_iff_zeta_two_mul_vendored`; joins the equivalence `RH.Paths.Scattering.rh_iff_zeta_two_mul`, its other side from `RiemannHypothesis`.

```lean
∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → riemannZeta (2 * s) = 0 → s.re = 1 / 4
```

#### `RH.TieOutFill.Paths.Shedding.leaf_iff_shed`

Source `RH.TieOut.Paths.Shedding.leaf_iff_shed_vendored`; joins the equivalence `RH.Paths.Shedding.leaf_iff_shed`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`.

```lean
∀ (s : ℂ), 1 / 2 < s.re → s ≠ 1 → RH.Thesis.GraphCasimir.casimir s * completedRiemannZeta₀ s ≠ 1
```

#### `RH.TieOutFill.PinnedLatch.free_pencil_limit_iff_rh`

Source `RH.TieOut.PinnedLatch.free_pencil_limit_iff_rh`; joins the equivalence `RH.PinnedLatch.free_pencil_limit_iff_rh`, its other side from `RiemannHypothesis`.

```lean
∀ {q : ℕ},
  Nat.Prime q →
    ∀ (p : ℕ → ℕ) (B : (k : ℕ) → RH.BrandtTower (p k)),
      (∀ (k : ℕ), q.Coprime (p k)) →
        ∀ (u : (k : ℕ) → Fin (B k).H → ℂ),
          (∀ (k : ℕ), (B k).ip (RH.BrandtTower.photon (B k).H) (u k) = 0) →
            (∀ (k : ℕ), 0 < ((B k).pen q (u k) (u k)).re) →
              ∃ Φ,
                (∀ (k : ℕ) (y : ℝ) (v : ℝ → ℝ),
                    1 < y →
                      RH.Thesis.IsWindow y v →
                        RH.Thesis.poleMoment v = 0 → (B k).ip (RH.BrandtTower.photon (B k).H) (Φ k y v) = 0) ∧
                  ∀ (y : ℝ) (v : ℝ → ℝ),
                    1 < y →
                      RH.Thesis.IsWindow y v →
                        RH.Thesis.IsWindow y (RH.NaturalHodge.heckeW q v) →
                          RH.Thesis.poleMoment v = 0 →
                            Filter.Tendsto (fun k => ((B k).pen q (Φ k y v) (Φ k y v)).re) Filter.atTop
                              (nhds (RH.BrandtLatch.zetaDeficit q y v))
```

#### `RH.TieOutFill.Plans.DoorWiden.pfLevel_iff_all_cuts`

Source `RH.TieOut.Plans.DoorWiden.pfLevel_iff_all_cuts_vendored`; joins the equivalence `RH.Plans.DoorWiden.pfLevel_iff_all_cuts`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`.

```lean
∀ {y : ℝ},
  1 < y →
    ∀ (x : ℝ), y ≤ x → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow y g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm x g
```

#### `RH.TieOutFill.Plans.FillM3M7.companionUnitary_iff_mathlibRH`

Source `RH.TieOut.Plans.FillM3M7.companionUnitary_iff_mathlibRH`; joins the equivalence `RH.Plans.FillM3M7.companionUnitary_iff_mathlibRH`, its other side from `RiemannHypothesis`.

```lean
RH.Plans.FillM3M7.CompanionUnitary
```

#### `RH.TieOutFill.Plans.Stitches.leaf_iff_definite_double`

Source `RH.TieOut.Plans.Stitches.leaf_iff_definite_double_vendored`; joins the equivalence `RH.Plans.Stitches.leaf_iff_definite_double`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`.

```lean
∃ V, ∀ (x : ℝ), 1 < x → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow x g → RH.Thesis.weilForm x g = ‖V x g‖ ^ 2
```

#### `RH.TieOutFill.Plans.WidenPrime.rh_iff_steps`

Source `RH.TieOut.Plans.WidenPrime.rh_iff_steps`; joins the equivalence `RH.Plans.WidenPrime.rh_iff_steps`, its other side from `RiemannHypothesis`.

```lean
(∀ (p k : ℕ), Nat.Prime p → k ≠ 0 → RH.Plans.WidenPrime.PrimeStep p k) ∧
  ∀ (n : ℕ), 2 ≤ n → ¬IsPrimePow n → RH.Plans.WidenPrime.FreeStep n
```

#### `RH.TieOutFill.RiemannRochAttack.exists_weilRR_iff_rh`

Source `RH.TieOut.RiemannRochAttack.exists_weilRR_iff_rh_vendored`; joins the equivalence `RH.RiemannRochAttack.exists_weilRR_iff_rh`, its other side from `RiemannHypothesis`.

```lean
∀ (x : ℝ), 1 < x → Nonempty (RH.RiemannRochAttack.WeilRR x)
```

#### `RH.TieOutFill.RiemannRochAttack.rr_any_eff_iff_rh`

Source `RH.TieOut.RiemannRochAttack.rr_any_eff_iff_rh_vendored`; joins the equivalence `RH.RiemannRochAttack.rr_any_eff_iff_rh`, its other side from `RiemannHypothesis`.

```lean
∀ (E : ℝ → (ℝ → ℝ) → Prop),
  (∀ (x : ℝ), 1 < x → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow x g → E x g → 0 < RH.Thesis.poleMoment g) →
    ∀ (x : ℝ), 1 < x → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow x g → 0 < -RH.Thesis.weilForm x g → E x g ∨ E x fun w => -g w
```

#### `RH.TieOutFill.RiemannRochAttack.weilRRQ_iff_rh`

Source `RH.TieOut.RiemannRochAttack.weilRRQ_iff_rh_vendored`; joins the equivalence `RH.RiemannRochAttack.weilRRQ_iff_rh`, its other side from `RiemannHypothesis`.

```lean
∀ (x : ℝ), 1 < x → Nonempty (RH.RiemannRochAttack.WeilRRQ x)
```

#### `RH.TieOutFill.SecondDiffDoor.rh_iff_secondDiff`

Source `RH.TieOut.SecondDiffDoor.rh_iff_secondDiff`; joins the equivalence `RH.SecondDiffDoor.rh_iff_secondDiff`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.SecondDiffDoor.riemannHypothesis_of_secondDiff.in2`, `RH.TieOut.Door.SecondDiffDoor.zeta_ne_zero_of_secondDiff.in2`.

```lean
∀ {h : ℝ}, 0 < h → RH.SecondDiffDoor.SecondDiffBounded h
```

#### `RH.TieOutFill.Stitch.TransferStep.widen_core_iff`

Source `RH.TieOut.Stitch.TransferStep.widen_core_iff_vendored`; joins the equivalence `RH.Stitch.TransferStep.widen_core_iff`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`.

```lean
∀ {n : ℕ},
  2 ≤ n → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g
```

#### `RH.TieOutFill.Thesis.BornHeight.nonempty_construction_iff`

Source `RH.TieOut.Thesis.BornHeight.nonempty_construction_iff_vendored`; joins the equivalence `RH.Thesis.BornHeight.nonempty_construction_iff`, its other side from `RiemannHypothesis`.

```lean
Nonempty RH.Thesis.BornHeight.Construction
```

#### `RH.TieOutFill.Thesis.GraphCasimir.casimir_im_eq_zero_iff`

Source `RH.TieOut.Thesis.GraphCasimir.casimir_im_eq_zero_iff_vendored`; joins the equivalence `RH.Thesis.GraphCasimir.casimir_im_eq_zero_iff`, its other side from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`.

```lean
∀ {s : ℂ}, RH.Thesis.IsNontrivialZero s → (RH.Thesis.GraphCasimir.casimir s).im = 0
```

#### `RH.TieOutFill.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter`

Source `RH.TieOut.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter_vendored`; joins the equivalence `RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter`, its other side from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`.

```lean
∀ (s : ℂ),
  RH.Thesis.IsNontrivialZero s →
    (RH.Thesis.GraphCasimir.casimir s).im = 0 ∧ 1 / 4 ≤ (RH.Thesis.GraphCasimir.casimir s).re
```

#### `RH.TieOutFill.TouchStep.rh_iff_stretch_residual`

Source `RH.TieOut.TouchStep.rh_iff_stretch_residual`; joins the equivalence `RH.TouchStep.rh_iff_stretch_residual`, its other side from `RiemannHypothesis`.

```lean
∀ (n : ℕ),
  2 ≤ n →
    RH.Thesis.Transfer.PFLevel ↑n →
      ∀ (g : ℝ → ℝ),
        RH.Thesis.IsWindow (↑n + 1) g →
          RH.Thesis.poleMoment g = 0 →
            0 ≤ RH.TouchStep.stepResidual (RH.TouchStep.touch (↑n + 2) / RH.TouchStep.touch (↑n + 1)) n g
```

#### `RH.TieOutFill.TwoSheets.riemannHypothesis_iff_golayLock`

Source `RH.TieOut.TwoSheets.riemannHypothesis_iff_golayLock`; joins the equivalence `RH.TwoSheets.riemannHypothesis_iff_golayLock`, its other side from `RiemannHypothesis`.

```lean
∀ (Θ : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range 12),
  (∀ (n : ℕ), (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 ⇑Θ) = ↑(RH.TwoSheets.golayShell n)) →
    RH.TwoSheets.GolayLockSumOnLine Θ
```

#### `RH.TieOutFill.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three`

Source `RH.TieOut.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three_vendored`; joins the equivalence `RH.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three`, its other side from `RiemannHypothesis`. The same statement is also the tie-out's `RH.TieOut.Door.WalkAngle.TwoPrimes.riemannHypothesis_of_real_hecke_two_three.in0_vendored`.

```lean
∀ (ρ : ℂ), RH.Thesis.IsNontrivialZero ρ → (2 ^ ρ + 2 ^ (1 - ρ)).im = 0 ∧ (3 ^ ρ + 3 ^ (1 - ρ)).im = 0
```

#### `RH.TieOutFill.WardSpectral.spectral_iff_rh`

Source `RH.TieOut.WardSpectral.spectral_iff_rh_vendored`; joins the equivalence `RH.WardSpectral.spectral_iff_rh`, its other side from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`. The same statement is also the tie-out's `RH.TieOut.Door.WardSpectral.rh_of_spectral.in0_vendored`.

```lean
RH.WardSpectral.SpectralPositivity
```

#### `RH.TieOutFill.WidenCoreAttempt.cofinal_iff_riemannHypothesis`

Source `RH.TieOut.WidenCoreAttempt.cofinal_iff_riemannHypothesis`; joins the equivalence `RH.WidenCoreAttempt.cofinal_iff_riemannHypothesis`, its other side from `RiemannHypothesis`.

```lean
RH.WidenCoreAttempt.PFCofinal
```

#### `RH.TieOutFill.ZQSwitch.MagicMap.widen_core_iff_poincare`

Source `RH.TieOut.ZQSwitch.MagicMap.widen_core_iff_poincare_vendored`; joins the equivalence `RH.ZQSwitch.MagicMap.widen_core_iff_poincare`, its other side from `RiemannHypothesis` through `RH.TieOut.Stitch.TransferStep.widen_core_iff`.

```lean
∀ {n : ℕ},
  2 ≤ n →
    ∀ (g : ℝ → ℝ),
      RH.Thesis.IsWindow (↑n + 1) g →
        RH.Thesis.poleMoment g = 0 →
          -RH.ZQSwitch.MagicMap.rungMass n * ∫ (w : ℝ), g w ^ 2 ≤
            RH.ZQSwitch.MagicMap.nearEnergy (Real.log (↑n + 1)) g + RH.Thesis.LevyEnergy.combEnergy (↑n) g
```

#### `RH.TieOutFill.ZQSwitch.OneWindow.mathlibRH_iff_energy`

Source `RH.TieOut.ZQSwitch.OneWindow.mathlibRH_iff_energy_vendored`; joins the equivalence `RH.ZQSwitch.OneWindow.mathlibRH_iff_energy`, its other side from `RiemannHypothesis`.

```lean
∀ (x : ℝ),
  1 < x →
    ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ),
      (∀ (i : Fin N), RH.Thesis.IsWindow x (φ i)) →
        RH.ConnectWeil.PFMat x φ ∧
          RH.ZQSwitch.OneWindow.EnergyMargin (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ)
```

#### `RH.TieOutFill.ZQSwitch.OneWindow.rh_iff_bddBelow`

Source `RH.TieOut.ZQSwitch.OneWindow.rh_iff_bddBelow_vendored`; joins the equivalence `RH.ZQSwitch.OneWindow.rh_iff_bddBelow`, its other side from `RiemannHypothesis`.

```lean
∀ (n : ℕ),
  2 ≤ n → ∃ m, ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g → RH.Thesis.poleMoment g = 1 → m ≤ RH.Thesis.weilForm (↑n) g
```

#### `RH.TieOutFill.ZQSwitch.OneWindow.stability_iff_posSpan`

Source `RH.TieOut.ZQSwitch.OneWindow.stability_iff_posSpan_vendored`; joins the equivalence `RH.ZQSwitch.OneWindow.stability_iff_posSpan`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_stability`.

```lean
∀ (x : ℝ),
  1 < x → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ (i : Fin N), RH.Thesis.IsWindow x (φ i)) → RH.ConnectWeil.PosSpan x φ
```

#### `RH.TieOutFill.Bet.photonFree_iff_S3`

Source `RH.TieOut.Bet.photonFree_iff_S3_vendored`; joins the equivalence `RH.Bet.photonFree_iff_S3`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`. The same statement is also the tie-out's `RH.TieOut.Door.WiringPass.riemannHypothesis_of_S3.in0_vendored`.

```lean
∀ (x : ℝ), 1 < x → RH.Bet.S3 x (RH.Bet.Tcut x)
```

#### `RH.TieOutFill.Bootstrap.CriticalDuality.step_iff_critical_approxFar`

Source `RH.TieOut.Bootstrap.CriticalDuality.step_iff_critical_approxFar`; joins the equivalence `RH.Bootstrap.CriticalDuality.step_iff_critical_approxFar`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`.

```lean
∀ {n : ℕ},
  2 ≤ n →
    RH.Thesis.Transfer.PFLevel ↑n →
      ∀ (ystar : ℝ),
        ↑n ≤ ystar →
          ystar < ↑n + 1 →
            RH.Connections.NullWindow.PosAt (↑n) ystar →
              (∀ (y : ℝ), ystar < y → ¬RH.Connections.NullWindow.PosAt (↑n) y) →
                Nonempty (RH.Bootstrap.NullWire.ApproxFar ystar)
```

#### `RH.TieOutFill.Bootstrap.CriticalDuality.step_iff_critical_tailDom`

Source `RH.TieOut.Bootstrap.CriticalDuality.step_iff_critical_tailDom`; joins the equivalence `RH.Bootstrap.CriticalDuality.step_iff_critical_tailDom`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`.

```lean
∀ {n : ℕ},
  2 ≤ n →
    RH.Thesis.Transfer.PFLevel ↑n →
      ∀ (ystar : ℝ),
        ↑n ≤ ystar →
          ystar < ↑n + 1 →
            RH.Connections.NullWindow.PosAt (↑n) ystar →
              (∀ (y : ℝ), ystar < y → ¬RH.Connections.NullWindow.PosAt (↑n) y) →
                RH.Bootstrap.CriticalDuality.TailDom (↑n) ystar
```

#### `RH.TieOutFill.Bootstrap.CriticalDuality.step_iff_no_critical_below`

Source `RH.TieOut.Bootstrap.CriticalDuality.step_iff_no_critical_below_vendored`; joins the equivalence `RH.Bootstrap.CriticalDuality.step_iff_no_critical_below`, its other side from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`.

```lean
∀ {n : ℕ},
  2 ≤ n →
    RH.Thesis.Transfer.PFLevel ↑n →
      ∀ (ystar : ℝ),
        ↑n ≤ ystar →
          ystar < ↑n + 1 →
            RH.Connections.NullWindow.PosAt (↑n) ystar → ¬∀ (y : ℝ), ystar < y → ¬RH.Connections.NullWindow.PosAt (↑n) y
```

#### `RH.TieOutFill.FoldStepChase.above_iff_zeroFree`

Source `RH.TieOut.FoldStepChase.above_iff_zeroFree_vendored`; joins the equivalence `RH.FoldStepChase.above_iff_zeroFree`, its other side from `RiemannHypothesis` through `RH.TieOut.FoldStepChase.rungs_definite_iff_zeroFree`.

```lean
∀ {D : ℝ}, 2 < D → ∀ (D' : ℝ), D < D' → D' ≤ 4 + 1 → RH.FoldOrbits.RungDefinite D'
```

#### `RH.TieOutFill.Hammer.WidenHammer.widen_iff_dilation`

Source `RH.TieOut.Hammer.WidenHammer.widen_iff_dilation_vendored`; joins the equivalence `RH.Hammer.WidenHammer.widen_iff_dilation`, its other side from `RiemannHypothesis` through `RH.TieOut.Stitch.TransferStep.widen_core_iff`. The same statement is also the tie-out's `RH.TieOut.Door.WiringPass.riemannHypothesis_of_dilationStep.in0_vendored`.

```lean
∀ (n : ℕ), 2 ≤ n → RH.Hammer.WidenHammer.DilationStep n
```

#### `RH.TieOutFill.Hammer.WidenTwo.widenCore_two_iff`

Source `RH.TieOut.Hammer.WidenTwo.widenCore_two_iff_vendored`; joins the equivalence `RH.Hammer.WidenTwo.widenCore_two_iff`, its other side from `RiemannHypothesis` through `RH.TieOut.Stitch.TransferStep.widen_core_iff`.

```lean
∀ (g : ℝ → ℝ),
  RH.Thesis.IsWindow 3 g →
    RH.Thesis.poleMoment g = 0 → 0 ≤ ∫ (τ : ℝ) in Set.Ioi 0, RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WidenTwo.K2 τ
```

#### `RH.TieOutFill.LeechLock.bwLockSumOnLine_iff`

Source `RH.TieOut.LeechLock.bwLockSumOnLine_iff`; joins the equivalence `RH.LeechLock.bwLockSumOnLine_iff`, its other side from `RiemannHypothesis` through `RH.TieOut.LeechLock.riemannHypothesis_iff_bwLockSum`.

```lean
RH.LeechLock.LockSumOnLine ⋯ RH.LeechLock.f16
```

#### `RH.TieOutFill.LeechLock.leechLockSumOnLine_iff`

Source `RH.TieOut.LeechLock.leechLockSumOnLine_iff`; joins the equivalence `RH.LeechLock.leechLockSumOnLine_iff`, its other side from `RiemannHypothesis` through `RH.TieOut.LeechLock.riemannHypothesis_iff_leechLockSum`.

```lean
RH.LeechLock.LockSumOnLine ⋯ CuspForm.discriminant
```

#### `RH.TieOutFill.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in0`

Source `RH.TieOut.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in0_vendored`; joins input `hlow` of the door `RH.Connections.WidenShell.riemannHypothesis_of_crossBound`. The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_395.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_396.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_397.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_398.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_399.in0_vendored`.

```lean
∀ (n : ℕ),
  3 ≤ n →
    n < 10 ^ 10 →
      RH.Thesis.Transfer.PFLevel ↑n →
        ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g
```

#### `RH.TieOutFill.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in1`

Source `RH.TieOut.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in1_vendored`; joins input `hC` of the door `RH.Connections.WidenShell.riemannHypothesis_of_crossBound`.

```lean
(∀ (n : ℕ),
    3 ≤ n →
      n < 10 ^ 10 →
        RH.Thesis.Transfer.PFLevel ↑n →
          ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g) →
  ∀ (n : ℕ), 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel ↑n → RH.Connections.WidenShell.CrossBound n
```

#### `RH.TieOutFill.Door.ConnesVSQuad.Wire.riemannHypothesis_of_weilPairing_nonneg_ge_four.in0`

Source `RH.TieOut.Door.ConnesVSQuad.Wire.riemannHypothesis_of_weilPairing_nonneg_ge_four.in0_vendored`; joins input `h` of the door `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weilPairing_nonneg_ge_four`.

```lean
∀ (n : ℕ),
  4 ≤ n →
    ∀ (g : ℝ → ℝ),
      RH.Thesis.IsWindow (↑n) g →
        RH.Thesis.poleMoment g = 0 →
          0 ≤
            ((∫ (y : ℝ) in 0..Real.log ↑n,
                  2 * Real.cosh (y / 2) *
                    (RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) y +
                        RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (-y)).re) +
                RH.ConnesVSQuad.archPair (Real.log ↑n) fun y =>
                  (RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) y +
                      RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (-y)).re) +
              ∑ k ∈ Finset.Icc 1 ⌊↑n⌋₊,
                -(ArithmeticFunction.vonMangoldt k / √↑k) *
                  (RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (Real.log ↑k) +
                      RH.ConnesVSQuad.convStar (fun w => ↑(g w)) (fun w => ↑(g w)) (-Real.log ↑k)).re
```

#### `RH.TieOutFill.Door.DimensionCollapse.rh_of_strip.in0`

Source `RH.TieOut.Door.DimensionCollapse.rh_of_strip.in0_vendored`; joins input `h` of the door `RH.DimensionCollapse.rh_of_strip`.

```lean
∀ (ρ : ℂ), riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2
```

#### `RH.TieOutFill.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa.in1`

Source `RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa.in1_vendored`; joins input `h` of the door `RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa`.

```lean
(∃ θ < 1, RH.FoldStepChase.ZeroFreeAbove θ) →
  ∀ (c : ℝ), 1 / 2 < c → c < 1 → RH.FoldStepChase.ZeroFreeAbove c → ∃ θ < c, RH.FoldStepChase.ZeroFreeAbove θ
```

#### `RH.TieOutFill.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt.in1`

Source `RH.TieOut.Door.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt.in1_vendored`; joins input `h` of the door `RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt`.

```lean
(∃ θ < 1, RH.FoldStepChase.ZeroFreeAbove θ) → ∀ (D : ℝ), 2 < D → D < 4 → RH.FoldStepChase.FoldStepAt D
```

#### `RH.TieOutFill.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in0`

Source `RH.TieOut.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in0_vendored`; joins input `hne` of the door `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero`.

```lean
∃ s, RH.Thesis.Polya.RealRooted s
```

#### `RH.TieOutFill.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in1`

Source `RH.TieOut.Door.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero.in1_vendored`; joins input `h` of the door `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero`.

```lean
(∃ s, RH.Thesis.Polya.RealRooted s) → RH.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT ≤ 0
```

#### `RH.TieOutFill.Door.Horn.rh_of_hornLimit.in5`

Source `RH.TieOut.Door.Horn.rh_of_hornLimit.in5_vendored`; joins input `hb` of the door `RH.Horn.rh_of_hornLimit`.

```lean
∀ {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → RH.Horn.TraceData} {Dc : RH.Horn.TraceData},
  RH.Horn.HornLimit adm Dn Dc → RH.Horn.PositivityDescends adm Dn Dc → RH.Horn.HornBridge adm Dc
```

#### `RH.TieOutFill.Door.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four.in0`

Source `RH.TieOut.Door.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four.in0_vendored`; joins input `h` of the door `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four`.

```lean
∀ (n : ℕ), 4 ≤ n → RH.Thesis.Transfer.PFLevel ↑n
```

#### `RH.TieOutFill.Door.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch.in4`

Source `RH.TieOut.Door.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch.in4_vendored`; joins input `hW` of the door `RH.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch`. The same statement is also the tie-out's `RH.TieOut.Door.PencilGaps.riemannHypothesis_of_eichlerGram_sectors.in4_vendored`, `RH.TieOut.Door.WiringAuto.door_505.in4_vendored`, `RH.TieOut.Door.WiringAuto.door_506.in4_vendored`.

```lean
∀ {p q : ℕ} (B : RH.BrandtTower p) (B' : RH.BrandtTower q), RH.WeilParity.WeilCriterion
```

#### `RH.TieOutFill.Door.Shot.rh_of_selfAdjoint.in0`

Source `RH.TieOut.Door.Shot.rh_of_selfAdjoint.in0_vendored`; joins input `hsa` of the door `RH.Shot.rh_of_selfAdjoint`. The same statement is also the tie-out's `RH.TieOut.Door.Shot.zeta_ne_zero_of_selfAdjoint.in0_vendored`, `RH.TieOut.Door.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero.in0_vendored`.

```lean
∀ (s : ℂ), riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0
```

#### `RH.TieOutFill.Door.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero.in1`

Source `RH.TieOut.Door.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero.in1_vendored`; joins input `hreal` of the door `RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero`.

```lean
(∀ (s : ℂ), riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0) →
  ∀ (σ : ℝ), 1 / 2 < σ → σ < 1 → riemannZeta ↑σ ≠ 0
```

#### `RH.TieOutFill.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in0`

Source `RH.TieOut.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in0_vendored`; joins input `hbase` of the door `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer`. The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_262.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_263.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_264.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_265.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_266.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_267.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_268.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_271.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_272.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_273.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_274.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_275.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_276.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_277.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_279.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_283.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_285.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_286.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_287.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_288.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_289.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_292.in0_vendored`.

```lean
∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x
```

#### `RH.TieOutFill.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in1`

Source `RH.TieOut.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in1_vendored`; joins input `hstep` of the door `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer`.

```lean
(∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
  ∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WeilParity.riemannHypothesis_of_sectors.in0`

Source `RH.TieOut.Door.WeilParity.riemannHypothesis_of_sectors.in0_vendored`; joins input `hW` of the door `RH.WeilParity.riemannHypothesis_of_sectors`. The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_297.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_298.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_306.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_437.in0_vendored`, `RH.TieOut.Door.WiringPass.riemannHypothesis_of_oddLinearRealisation.in0_vendored`, `RH.TieOut.Door.sectors_no_harch.in0_vendored`.

```lean
RH.WeilParity.WeilCriterion
```

#### `RH.TieOutFill.Door.WiringAuto.door_110.in0`

Source `RH.TieOut.Door.WiringAuto.door_110.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_110` (`RH.KerrComplexTime.Wire.riemannHypothesis_of_cool_corners` applied to `RH.FoldStepChase.rungs_definite_of_sevenEighths`.). The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_338.in0_vendored`, `RH.TieOut.Door.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs.in0_vendored`.

```lean
∀ (s : ℂ), 7 / 8 < s.re → riemannZeta s ≠ 0
```

#### `RH.TieOutFill.Door.WiringAuto.door_158.in0`

Source `RH.TieOut.Door.WiringAuto.door_158.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_158` (`RH.Stitch.riemannHypothesis_of_widen_core` applied to `RH.Stitch.TransferStep.widen_core_of_step`.). The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_232.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_233.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_234.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_235.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_236.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_237.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_238.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_240.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_241.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_242.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_243.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_244.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_245.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_246.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_248.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_252.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_254.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_255.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_256.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_257.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_258.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_261.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_473.in0_vendored`, `RH.TieOut.Door.WiringAuto.door_515.in0_vendored`, `RH.TieOut.Door.WiringPass.riemannHypothesis_of_real_step.in0_vendored`.

```lean
∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WiringAuto.door_174.in5`

Source `RH.TieOut.Door.WiringAuto.door_174.in5`; joins input `a` of the door `RH.WiringAuto.door_174` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.Plans.FillM3M7.companionUnitary_imp_photonFree`.).

```lean
∀ {x₀ : ℝ},
  1 < x₀ →
    (∀ (x : ℝ), x₀ ≤ x → RH.Thesis.Fib.PFLevel x → RH.Thesis.Fib.PFLevel (x ^ Real.goldenRatio)) →
      ∀ (s : ℂ), 1 / 2 < s.re → RH.Plans.FillM3M7.CompanionUnitary
```

#### `RH.TieOutFill.Door.WiringAuto.door_185.in5`

Source `RH.TieOut.Door.WiringAuto.door_185.in5_vendored`; joins input `a` of the door `RH.WiringAuto.door_185` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.RiemannRochAttack.nonempty_weilRRQ_iff_pfAt`.).

```lean
∀ {x₀ : ℝ},
  1 < x₀ →
    (∀ (x : ℝ), x₀ ≤ x → RH.Thesis.Fib.PFLevel x → RH.Thesis.Fib.PFLevel (x ^ Real.goldenRatio)) →
      ∀ (s : ℂ), 1 / 2 < s.re → Nonempty (RH.RiemannRochAttack.WeilRRQ x₀)
```

#### `RH.TieOutFill.Door.WiringAuto.door_190.in7`

Source `RH.TieOut.Door.WiringAuto.door_190.in7_vendored`; joins input `a` of the door `RH.WiringAuto.door_190` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.Plans.DoorWiden.pfLevel_iff_all_cuts`.).

```lean
∀ {x₀ : ℝ},
  1 < x₀ →
    (∀ (x : ℝ), x₀ ≤ x → RH.Thesis.Fib.PFLevel x → RH.Thesis.Fib.PFLevel (x ^ Real.goldenRatio)) →
      ∀ (s : ℂ), 1 / 2 < s.re → 1 < x₀ → x₀ ≤ x₀ → RH.Thesis.Transfer.PFLevel x₀
```

#### `RH.TieOutFill.Door.WiringAuto.door_192.in5`

Source `RH.TieOut.Door.WiringAuto.door_192.in5_vendored`; joins input `a` of the door `RH.WiringAuto.door_192` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ {x₀ : ℝ},
  1 < x₀ →
    (∀ (x : ℝ), x₀ ≤ x → RH.Thesis.Fib.PFLevel x → RH.Thesis.Fib.PFLevel (x ^ Real.goldenRatio)) →
      ∀ (s : ℂ), 1 / 2 < s.re → ∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x
```

#### `RH.TieOutFill.Door.WiringAuto.door_192.in6`

Source `RH.TieOut.Door.WiringAuto.door_192.in6_vendored`; joins input `a` of the door `RH.WiringAuto.door_192` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ {x₀ : ℝ},
  1 < x₀ →
    (∀ (x : ℝ), x₀ ≤ x → RH.Thesis.Fib.PFLevel x → RH.Thesis.Fib.PFLevel (x ^ Real.goldenRatio)) →
      ∀ (s : ℂ),
        1 / 2 < s.re →
          (∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
            ∀ (x : ℝ),
              2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WiringAuto.door_203.in5`

Source `RH.TieOut.Door.WiringAuto.door_203.in5`; joins input `a` of the door `RH.WiringAuto.door_203` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.Plans.FillM3M7.companionUnitary_imp_photonFree`.).

```lean
∀ {x₀ : ℝ}, 1 < x₀ → RH.Thesis.Fib.PFLevel x₀ → ∀ (s : ℂ), 1 / 2 < s.re → RH.Plans.FillM3M7.CompanionUnitary
```

#### `RH.TieOutFill.Door.WiringAuto.door_223.in5`

Source `RH.TieOut.Door.WiringAuto.door_223.in5_vendored`; joins input `a` of the door `RH.WiringAuto.door_223` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ {x₀ : ℝ},
  1 < x₀ → RH.Thesis.Fib.PFLevel x₀ → ∀ (s : ℂ), 1 / 2 < s.re → ∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x
```

#### `RH.TieOutFill.Door.WiringAuto.door_223.in6`

Source `RH.TieOut.Door.WiringAuto.door_223.in6_vendored`; joins input `a` of the door `RH.WiringAuto.door_223` (`RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ {x₀ : ℝ},
  1 < x₀ →
    RH.Thesis.Fib.PFLevel x₀ →
      ∀ (s : ℂ),
        1 / 2 < s.re →
          (∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
            ∀ (x : ℝ),
              2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WiringAuto.door_233.in3`

Source `RH.TieOut.Door.WiringAuto.door_233.in3_vendored`; joins input `a` of the door `RH.WiringAuto.door_233` (`RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` applied to `RH.Thesis.Transfer.pfLevel_mono`.).

```lean
(∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y) →
  ∀ (s : ℂ), 1 / 2 < s.re → RH.Thesis.Transfer.PFLevel 2
```

#### `RH.TieOutFill.Door.WiringAuto.door_236.in3`

Source `RH.TieOut.Door.WiringAuto.door_236.in3`; joins input `a` of the door `RH.WiringAuto.door_236` (`RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` applied to `RH.Plans.FillM3M7.companionUnitary_imp_photonFree`.).

```lean
(∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y) →
  ∀ (s : ℂ), 1 / 2 < s.re → RH.Plans.FillM3M7.CompanionUnitary
```

#### `RH.TieOutFill.Door.WiringAuto.door_246.in3`

Source `RH.TieOut.Door.WiringAuto.door_246.in3_vendored`; joins input `a` of the door `RH.WiringAuto.door_246` (`RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` applied to `RH.Thesis.Fib.pfLevel_mono`.).

```lean
(∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y) →
  ∀ (s : ℂ), 1 / 2 < s.re → RH.Thesis.Fib.PFLevel 2
```

#### `RH.TieOutFill.Door.WiringAuto.door_266.in3`

Source `RH.TieOut.Door.WiringAuto.door_266.in3`; joins input `a` of the door `RH.WiringAuto.door_266` (`RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` applied to `RH.Plans.FillM3M7.companionUnitary_imp_photonFree`.).

```lean
(∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
  ∀ (s : ℂ), 1 / 2 < s.re → RH.Plans.FillM3M7.CompanionUnitary
```

#### `RH.TieOutFill.Door.WiringAuto.door_275.in3`

Source `RH.TieOut.Door.WiringAuto.door_275.in3_vendored`; joins input `a` of the door `RH.WiringAuto.door_275` (`RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` applied to `RH.Stitch.TransferStep.transfer_step_of_widen_core`.).

```lean
(∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
  ∀ (s : ℂ),
    1 / 2 < s.re →
      ∀ (n : ℕ),
        2 ≤ n →
          RH.Thesis.Transfer.PFLevel ↑n →
            ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g
```

#### `RH.TieOutFill.Door.WiringAuto.door_326.in0`

Source `RH.TieOut.Door.WiringAuto.door_326.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_326` (`RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt` applied to `RH.FoldStepChase.foldStepAt_four_iff_quasiRH`.).

```lean
∀ (D : ℝ), 2 < D → D < 4 → RH.FoldStepChase.FoldStepAt D
```

#### `RH.TieOutFill.Door.WiringAuto.door_326.in1`

Source `RH.TieOut.Door.WiringAuto.door_326.in1_vendored`; joins input `a` of the door `RH.WiringAuto.door_326` (`RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt` applied to `RH.FoldStepChase.foldStepAt_four_iff_quasiRH`.).

```lean
(∀ (D : ℝ), 2 < D → D < 4 → RH.FoldStepChase.FoldStepAt D) → RH.FoldStepChase.FoldStepAt 4
```

#### `RH.TieOutFill.Door.WiringAuto.door_337.in0`

Source `RH.TieOut.Door.WiringAuto.door_337.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_337` (`RH.Connections.Wire.riemannHypothesis_of_xiZeros_re_le` applied to `zeroFree_of_re_logDeriv_xi_nonneg`.).

```lean
∀ (s : ℂ), 2 / 4 < s.re → RH.Thesis.Xi.xi s ≠ 0 → 0 ≤ (logDeriv RH.Thesis.Xi.xi s).re
```

#### `RH.TieOutFill.Door.WiringAuto.door_340.in7`

Source `RH.TieOut.Door.WiringAuto.door_340.in7_vendored`; joins input `a` of the door `RH.WiringAuto.door_340` (`RH.FoldStepChase.zeta_mirror_ne` applied to `RH.FoldStepChase.rungs_definite_iff_zeroFree`.).

```lean
∀ {θ D : ℝ},
  1 / 2 ≤ θ → 4 * θ < D → D ≤ 4 → ∀ (t : ℝ), 1 / 2 ≤ θ → ∀ (D : ℝ), 4 * θ < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.Door.WiringAuto.door_343.in0`

Source `RH.TieOut.Door.WiringAuto.door_343.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_343` (`riemannHypothesis_of_collapseRung_two` applied to `zeroFree_of_re_logDeriv_xi_nonneg`.).

```lean
∀ (s : ℂ), 1 - 1 / 2 < s.re → RH.Thesis.Xi.xi s ≠ 0 → 0 ≤ (logDeriv RH.Thesis.Xi.xi s).re
```

#### `RH.TieOutFill.Door.WiringAuto.door_382.in1`

Source `RH.TieOut.Door.WiringAuto.door_382.in1_vendored`; joins input `a` of the door `RH.WiringAuto.door_382` (`RH.Connections.WidenShell.riemannHypothesis_of_crossBound` applied to `RH.Stitch.TransferStep.widen_core_of_step`.).

```lean
(∀ (n : ℕ), 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel ↑n → RH.Connections.WidenShell.CrossBound n) →
  ∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WiringAuto.door_387.in1`

Source `RH.TieOut.Door.WiringAuto.door_387.in1_vendored`; joins input `a` of the door `RH.WiringAuto.door_387` (`RH.Connections.WidenShell.riemannHypothesis_of_crossBound` applied to `RH.Stitch.TransferStep.widen_core_of_ge_three`.).

```lean
(∀ (n : ℕ), 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel ↑n → RH.Connections.WidenShell.CrossBound n) →
  ∀ (n : ℕ),
    3 ≤ n →
      RH.Thesis.Transfer.PFLevel ↑n →
        ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g
```

#### `RH.TieOutFill.Door.WiringAuto.door_403.in2`

Source `RH.TieOut.Door.WiringAuto.door_403.in2`; joins input `a` of the door `RH.WiringAuto.door_403` (`RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` applied to `RH.Plans.FillM3M7.companionUnitary_imp_photonFree`.).

```lean
∀ (s : ℂ), 1 / 2 < s.re → RH.Plans.FillM3M7.CompanionUnitary
```

#### `RH.TieOutFill.Door.WiringAuto.door_413.in2`

Source `RH.TieOut.Door.WiringAuto.door_413.in2_vendored`; joins input `a` of the door `RH.WiringAuto.door_413` (`RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` applied to `RH.Paths.WeilHodge.weilHodgeIndex_iff_photonFree`.).

```lean
∀ (s : ℂ), 1 / 2 < s.re → RH.Paths.WeilHodge.WeilHodgeIndex
```

#### `RH.TieOutFill.Door.WiringAuto.door_421.in2`

Source `RH.TieOut.Door.WiringAuto.door_421.in2_vendored`; joins input `a` of the door `RH.WiringAuto.door_421` (`RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ (s : ℂ), 1 / 2 < s.re → ∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x
```

#### `RH.TieOutFill.Door.WiringAuto.door_421.in3`

Source `RH.TieOut.Door.WiringAuto.door_421.in3_vendored`; joins input `a` of the door `RH.WiringAuto.door_421` (`RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ (s : ℂ),
  1 / 2 < s.re →
    (∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
      ∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WiringAuto.door_426.in2`

Source `RH.TieOut.Door.WiringAuto.door_426.in2_vendored`; joins input `a` of the door `RH.WiringAuto.door_426` (`RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` applied to `RH.Bet.photonFree_iff_S3`.).

```lean
∀ (s : ℂ), 1 / 2 < s.re → ∀ (x : ℝ), 1 < x → RH.Bet.S3 x (RH.Bet.Tcut x)
```

#### `RH.TieOutFill.Door.WiringAuto.door_427.in2`

Source `RH.TieOut.Door.WiringAuto.door_427.in2`; joins input `a` of the door `RH.WiringAuto.door_427` (`RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` applied to `TestE.weilHodgeIndex_iff_photonFree`.).

```lean
∀ (s : ℂ), 1 / 2 < s.re → TestE.WeilHodgeIndex
```

#### `RH.TieOutFill.Door.WiringAuto.door_497.in0`

Source `RH.TieOut.Door.WiringAuto.door_497.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_497` (`RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa` applied to `RH.FoldStepChase.foldStepAt_four_iff_quasiRH`.).

```lean
∀ (c : ℝ), 1 / 2 < c → c < 1 → RH.FoldStepChase.ZeroFreeAbove c → ∃ θ < c, RH.FoldStepChase.ZeroFreeAbove θ
```

#### `RH.TieOutFill.Door.WiringAuto.door_497.in1`

Source `RH.TieOut.Door.WiringAuto.door_497.in1_vendored`; joins input `a` of the door `RH.WiringAuto.door_497` (`RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa` applied to `RH.FoldStepChase.foldStepAt_four_iff_quasiRH`.).

```lean
(∀ (c : ℝ), 1 / 2 < c → c < 1 → RH.FoldStepChase.ZeroFreeAbove c → ∃ θ < c, RH.FoldStepChase.ZeroFreeAbove θ) →
  RH.FoldStepChase.FoldStepAt 4
```

#### `RH.TieOutFill.Door.WiringAuto.door_501.in0`

Source `RH.TieOut.Door.WiringAuto.door_501.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_501` (`riemannHypothesis_of_re_logDeriv_xi_nonneg` applied to `re_logDeriv_xi_nonneg_of_OAI`.). The same statement is also the tie-out's `RH.TieOut.Door.WiringAuto.door_65.in0_vendored`.

```lean
OAIZeroFree
```

#### `RH.TieOutFill.Door.WiringAuto.door_52.in1`

Source `RH.TieOut.Door.WiringAuto.door_52.in1`; joins input `a` of the door `RH.WiringAuto.door_52` (`RH.Plans.WidenPrime.rh_of_steps` applied to `RH.Stitch.TransferStep.widen_core_of_step`.).

```lean
(∀ (p k : ℕ), Nat.Prime p → k ≠ 0 → RH.Plans.WidenPrime.PrimeStep p k) →
  ∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WiringAuto.door_57.in1`

Source `RH.TieOut.Door.WiringAuto.door_57.in1`; joins input `a` of the door `RH.WiringAuto.door_57` (`RH.Plans.WidenPrime.rh_of_steps` applied to `RH.Stitch.TransferStep.widen_core_of_ge_three`.).

```lean
(∀ (p k : ℕ), Nat.Prime p → k ≠ 0 → RH.Plans.WidenPrime.PrimeStep p k) →
  ∀ (n : ℕ),
    3 ≤ n →
      RH.Thesis.Transfer.PFLevel ↑n →
        ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g
```

#### `RH.TieOutFill.Door.WiringAuto.door_78.in5`

Source `RH.TieOut.Door.WiringAuto.door_78.in5`; joins input `a` of the door `RH.WiringAuto.door_78` (`RH.Horn.rh_of_hornLimit` applied to `RH.Plans.FillM3M7.companionUnitary_imp_photonFree`.).

```lean
∀ {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → RH.Horn.TraceData} {Dc : RH.Horn.TraceData},
  RH.Horn.HornLimit adm Dn Dc → RH.Horn.PositivityDescends adm Dn Dc → RH.Plans.FillM3M7.CompanionUnitary
```

#### `RH.TieOutFill.Door.WiringAuto.door_9.in0`

Source `RH.TieOut.Door.WiringAuto.door_9.in0_vendored`; joins input `a` of the door `RH.WiringAuto.door_9` (`RH.FoldOrbits.rh_of_foldStep` applied to `RH.FoldOrbits.foldStep_iff_noSplit`.).

```lean
∀ (D : ℝ), 2 < D → D ≤ 4 → RH.FoldOrbits.NoSplit D
```

#### `RH.TieOutFill.Door.WiringAuto.door_96.in5`

Source `RH.TieOut.Door.WiringAuto.door_96.in5_vendored`; joins input `a` of the door `RH.WiringAuto.door_96` (`RH.Horn.rh_of_hornLimit` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → RH.Horn.TraceData} {Dc : RH.Horn.TraceData},
  RH.Horn.HornLimit adm Dn Dc →
    RH.Horn.PositivityDescends adm Dn Dc → ∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x
```

#### `RH.TieOutFill.Door.WiringAuto.door_96.in6`

Source `RH.TieOut.Door.WiringAuto.door_96.in6_vendored`; joins input `a` of the door `RH.WiringAuto.door_96` (`RH.Horn.rh_of_hornLimit` applied to `RH.Thesis.Transfer.photonFree_of_base_and_transfer`.).

```lean
∀ {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → RH.Horn.TraceData} {Dc : RH.Horn.TraceData},
  RH.Horn.HornLimit adm Dn Dc →
    RH.Horn.PositivityDescends adm Dn Dc →
      (∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
        ∀ (x : ℝ), 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y
```

#### `RH.TieOutFill.Door.WiringPass.riemannHypothesis_of_certified_gram_sectors.in16`

Source `RH.TieOut.Door.WiringPass.riemannHypothesis_of_certified_gram_sectors.in16_vendored`; joins input `hW` of the door `RH.WiringPass.riemannHypothesis_of_certified_gram_sectors`.

```lean
∀ {n : ℕ} {c : RH.FillM8.BrandtCert n} {q : ℕ},
  Nat.Prime q →
    q ≠ 2 →
      c.Good q →
        ∀ (r : RH.FillM8.RamCert n),
          r.Good c →
            ∀ {n' : ℕ} {c' : RH.FillM8.BrandtCert n'} {q' : ℕ},
              Nat.Prime q' →
                q' ≠ 2 → c'.Good q' → ∀ (r' : RH.FillM8.RamCert n'), r'.Good c' → RH.WeilParity.WeilCriterion
```

#### `RH.TieOutFill.Door.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs.in1`

Source `RH.TieOut.Door.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs.in1_vendored`; joins input `hlow` of the door `RH.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs`.

```lean
(∀ (s : ℂ), 7 / 8 < s.re → riemannZeta s ≠ 0) → ∀ (D : ℝ), 2 < D → D ≤ 7 / 2 → RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.Door.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three.in0`

Source `RH.TieOut.Door.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three.in0_vendored`; joins input `H` of the door `RH.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three`.

```lean
∀ (n : ℕ),
  3 ≤ n →
    RH.Thesis.Transfer.PFLevel ↑n →
      ∀ (g : ℝ → ℝ),
        RH.Thesis.IsWindow (↑n + 1) g →
          RH.Thesis.poleMoment g = 0 →
            -RH.ZQSwitch.MagicMap.rungMass n * ∫ (w : ℝ), g w ^ 2 ≤
              RH.ZQSwitch.MagicMap.nearEnergy (Real.log (↑n + 1)) g + RH.Thesis.LevyEnergy.combEnergy (↑n) g
```

### `Iffs`: the later equivalences (R1-08)

#### `RH.TieOutFill.QueensKerr.horizonPoleCurvature`

The side of the equivalence `RH.QueensKerr.rh_iff_horizonPoleCurvature` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.QueensKerr.rh_iff_horizonPoleCurvature` states it. On the proof path it is `RH.QueensKerr.rh_iff_horizonPoleCurvature` read off the proved root.

```lean
∀ (D : ℝ), 2 < D → RH.QueensKerr.horizonPoleCurvature (D / 4) (√(D - 1) / 2) ≤ 0 → RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.QueensKerr.horizon_curvature`

The side of the equivalence `RH.QueensKerr.rh_iff_horizon_curvature` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.QueensKerr.rh_iff_horizon_curvature` states it. On the proof path it is `RH.QueensKerr.rh_iff_horizon_curvature` read off the proved root.

```lean
∀ (D : ℝ),
  2 < D →
    ∀ (K : ℝ),
      Filter.Tendsto
          (RH.QueensKerr.gaussK (RH.QueensKerr.horE (D / 4) (√(D - 1) / 2)) (RH.QueensKerr.horG (D / 4) (√(D - 1) / 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds K) →
        K ≤ 0 → RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.HawkingPage.strictly_confined_rungs`

The side of the equivalence `RH.HawkingPage.rh_iff_strictly_confined_rungs` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.HawkingPage.rh_iff_strictly_confined_rungs` states it. On the proof path it is `RH.HawkingPage.rh_iff_strictly_confined_rungs` read off the proved root.

```lean
∀ (D : ℝ), 2 < D → RH.HawkingPage.z (RH.HawkingPage.yRung D) < 1 → RH.FoldOrbits.RungDefinite D
```

#### `RH.TieOutFill.YMPositivity.weilKernel_nnKernel`

The side of the equivalence `RH.YMPositivity.rh_iff_weilKernel` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.YMPositivity.rh_iff_weilKernel` states it. On the proof path it is `RH.YMPositivity.rh_iff_weilKernel` read off the proved root.

```lean
∀ (x : ℝ), 1 < x → YM.Analysis.NNKernel (RH.YMPositivity.weilKernel x)
```

#### `RH.TieOutFill.YMPositivity.gram_gt_seven_halves`

The side of the equivalence `RH.YMPositivity.rh_iff_gram_gt_seven_halves` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.YMPositivity.rh_iff_gram_gt_seven_halves` states it. On the proof path it is `RH.YMPositivity.rh_iff_gram_gt_seven_halves` read off the proved root.

```lean
∀ (x : ℝ), 7 / 2 < x → Nonempty (YM.Kernel.Gram (RH.YMPositivity.weilKernel x))
```

#### `RH.TieOutFill.LaxPhillips.LP_decay`

The side of the equivalence `RH.Paths.Scattering.LaxPhillips.rh_iff_LP_decay_vendored` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.Paths.Scattering.LaxPhillips.rh_iff_LP_decay_vendored` states it. On the proof path it is `RH.Paths.Scattering.LaxPhillips.rh_iff_LP_decay_vendored` read off the proved root.

```lean
∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H]
  (L : RH.Paths.Scattering.LaxPhillips H),
  L.ModularSpectrum →
    ∀ (μ : ℂ),
      ∀ x ∈ L.K,
        x ≠ 0 →
          (∀ (t : ℝ), 0 ≤ t → L.Z t x = Complex.exp (μ * ↑t) • x) →
            ∀ (t : ℝ), 0 ≤ t → ‖L.Z t x‖ ≤ Real.exp (-t / 4) * ‖x‖
```

#### `RH.TieOutFill.LaxPhillips.LP_vertical`

The side of the equivalence `RH.Paths.Scattering.LaxPhillips.rh_iff_LP_vertical_vendored` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.Paths.Scattering.LaxPhillips.rh_iff_LP_vertical_vendored` states it. On the proof path it is `RH.Paths.Scattering.LaxPhillips.rh_iff_LP_vertical_vendored` read off the proved root.

```lean
∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H]
  (L : RH.Paths.Scattering.LaxPhillips H), L.ModularSpectrum → ∀ (μ : ℂ), L.IsEigen μ → μ.re = -1 / 4
```

#### `RH.TieOutFill.XiHub.xiLine_real_zeros`

The side of the equivalence `RH.ConnectLeeYang.XiHub.riemannHypothesis_iff_xiLine_real_zeros` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.ConnectLeeYang.XiHub.riemannHypothesis_iff_xiLine_real_zeros` states it. On the proof path it is `RH.ConnectLeeYang.XiHub.riemannHypothesis_iff_xiLine_real_zeros` read off the proved root.

```lean
∀ (t : ℂ), RH.ConnectLeeYang.XiHub.xiLine t = 0 → t.im = 0
```

#### `RH.TieOutFill.XiHub.xi_zeroFree`

The side of the equivalence `RH.ConnectLeeYang.XiHub.leaf_iff_xi_zeroFree` other than `RH.Hub.Leaf`, with every root it takes supplied by `RH.TieOutFill.leaf`, and every other hypothesis as `RH.ConnectLeeYang.XiHub.leaf_iff_xi_zeroFree` states it. On the proof path it is `RH.ConnectLeeYang.XiHub.leaf_iff_xi_zeroFree` read off the proved root.

```lean
∀ (s : ℂ), 1 / 2 < s.re → RH.Thesis.Xi.xi s ≠ 0
```

#### `RH.TieOutFill.XiHub.zeroFree_xi_limit`

The side of the equivalence `RH.ConnectLeeYang.XiHub.zeroFree_xi_limit_iff` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.ConnectLeeYang.XiHub.zeroFree_xi_limit_iff` states it. On the proof path it is `RH.ConnectLeeYang.XiHub.zeroFree_xi_limit_iff` read off the proved root.

```lean
∃ F,
  (∀ (k : ℕ), DifferentiableOn ℂ (F k) {s | 1 / 2 < s.re}) ∧
    (∀ (k : ℕ) (s : ℂ), 1 / 2 < s.re → F k s ≠ 0) ∧
      TendstoLocallyUniformlyOn F RH.Thesis.Xi.xi Filter.atTop {s | 1 / 2 < s.re}
```

#### `RH.TieOutFill.SelbergHalf.selberg_zeros`

The side of the equivalence `RH.SelbergHalf.rh_iff_selberg_zeros` other than `RH.Thesis.RiemannHypothesis`, with every root it takes supplied by `RH.TieOutFill.thesisRH`, and every other hypothesis as `RH.SelbergHalf.rh_iff_selberg_zeros` states it. On the proof path it is `RH.SelbergHalf.rh_iff_selberg_zeros` read off the proved root.

```lean
∀ (s : ℂ),
  RH.Thesis.IsNontrivialZero s →
    (RH.SelbergHalf.lap 2 s).im = 0 ∧ RH.FoldOrbits.spinAxis 2 ^ 2 ≤ (RH.SelbergHalf.lap 2 s).re
```

#### `RH.TieOutFill.LineCount.poisson`

The side of the equivalence `RH.LineCount.riemannHypothesis_iff_poisson_vendored` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.LineCount.riemannHypothesis_iff_poisson_vendored` states it. On the proof path it is `RH.LineCount.riemannHypothesis_iff_poisson_vendored` read off the proved root.

```lean
∀ (T : ℝ),
  0 < T →
    (∀ (u : RH.Thesis.Xi.XiZeros), (↑u).re = 1 / 2 → |(↑u).im| ≠ T) →
      Filter.Tendsto (fun σ => ∫ (τ : ℝ) in -T..T, (logDeriv RH.Thesis.Xi.xi (↑σ + ↑τ * Complex.I)).re)
        (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds (Real.pi * ↑(RH.LineCount.N T)))
```

#### `RH.TieOutFill.CrossThread.two_threads`

The side of the equivalence `RH.CrossThread.rh_iff_two_threads` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.CrossThread.rh_iff_two_threads` states it. On the proof path it is `RH.CrossThread.rh_iff_two_threads` read off the proved root.

```lean
∀ (ρ : ℂ), RH.Thesis.IsNontrivialZero ρ → (RH.LightCone.lam 2 ρ).im = 0 ∧ (RH.LightCone.lam 3 ρ).im = 0
```

#### `RH.TieOutFill.ModeClock.zeros_clocks`

The side of the equivalence `RH.ModeClock.rh_iff_zeros_clocks` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.ModeClock.rh_iff_zeros_clocks` states it. On the proof path it is `RH.ModeClock.rh_iff_zeros_clocks` read off the proved root.

```lean
∀ (ρ : ℂ), RH.Thesis.IsNontrivialZero ρ → ∃ T, T ≠ 0 ∧ Function.Periodic (RH.ModeClock.flow ρ) T
```

#### `RH.TieOutFill.SpiralTime.spiralTransport`

The side of the equivalence `RH.SpiralTime.spiralTransport_iff_rh` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.SpiralTime.spiralTransport_iff_rh` states it. On the proof path it is `RH.SpiralTime.spiralTransport_iff_rh` read off the proved root.

```lean
RH.SpiralTime.SpiralTransport
```

#### `RH.TieOutFill.SpiralTime.halfStepTransport`

The side of the equivalence `RH.SpiralTime.halfStepTransport_iff_rh` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.SpiralTime.halfStepTransport_iff_rh` states it. On the proof path it is `RH.SpiralTime.halfStepTransport_iff_rh` read off the proved root.

```lean
RH.SpiralTime.HalfStepTransport
```

#### `RH.TieOutFill.ThetaLifts.exponent_in_half_lattice`

The side of the equivalence `RH.ThetaLifts.rh_iff_exponent_in_half_lattice` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.ThetaLifts.rh_iff_exponent_in_half_lattice` states it. On the proof path it is `RH.ThetaLifts.rh_iff_exponent_in_half_lattice` read off the proved root.

```lean
∀ (u : RH.Thesis.Xi.XiZeros), ∃ m, 2 * ((↑u).re - 1 / 2) = ↑m
```

#### `RH.TieOutFill.TowerDilation.tower_pairsWithin`

The side of the equivalence `RH.TowerDilation.rh_iff_tower_pairsWithin` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.TowerDilation.rh_iff_tower_pairsWithin` states it. On the proof path it is `RH.TowerDilation.rh_iff_tower_pairsWithin` read off the proved root.

```lean
∀ (u : RH.Thesis.Xi.XiZeros) (n : ℕ), RH.BoundGivesHeat.PairWithin (RH.TowerDilation.layerNorm n) ↑u
```

#### `RH.TieOutFill.TowerDilation.secondDiff_layer`

The side of the equivalence `RH.TowerDilation.rh_iff_secondDiff_layer` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.TowerDilation.rh_iff_secondDiff_layer` states it. On the proof path it is `RH.TowerDilation.rh_iff_secondDiff_layer` read off the proved root.

```lean
∀ (n : ℕ), RH.SecondDiffDoor.SecondDiffBounded (RH.TowerDilation.layerDilation n)
```

#### `RH.TieOutFill.TouchStep.touch_step`

The side of the equivalence `RH.TouchStep.rh_iff_touch_step` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.TouchStep.rh_iff_touch_step` states it. On the proof path it is `RH.TouchStep.rh_iff_touch_step` read off the proved root.

```lean
∀ (n : ℕ),
  2 ≤ n →
    RH.Thesis.Transfer.PFLevel ↑n →
      ∀ (g : ℝ → ℝ),
        ContDiff ℝ (↑⊤) g →
          (∀ (w : ℝ), g (-w) = g w) →
            (∀ (w : ℝ), RH.TouchStep.touch (↑n + 2) < |w| → g w = 0) →
              RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n) g
```

#### `RH.TieOutFill.HeatRamanujan.ramanujan_pairs`

The side of the equivalence `RH.HeatRamanujan.rh_iff_ramanujan_pairs` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.HeatRamanujan.rh_iff_ramanujan_pairs` states it. On the proof path it is `RH.HeatRamanujan.rh_iff_ramanujan_pairs` read off the proved root.

```lean
∀ (u : RH.Thesis.Xi.XiZeros) (p : ℕ), Nat.Prime p → RH.HeatRamanujan.pairSum (↑p) (↑u).re ^ 2 ≤ 4 * ↑p
```

#### `RH.TieOutFill.GoldenRungs.quantised_boost_at`

The side of the equivalence `RH.GoldenRungs.riemannHypothesis_iff_quantised_boost_at` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.GoldenRungs.riemannHypothesis_iff_quantised_boost_at` states it. On the proof path it is `RH.GoldenRungs.riemannHypothesis_iff_quantised_boost_at` read off the proved root.

```lean
∀ {x : ℝ},
  1 < x →
    x ≤ Real.goldenRatio ^ 2 →
      ∀ (u : RH.Thesis.Xi.XiZeros), ∃ n, RH.GoldenRungs.boost (↑u) x = ↑n * Real.log Real.goldenRatio
```

#### `RH.TieOutFill.HconvLevels.tower_door_input`

The side of the equivalence `RH.HconvLevels.tower_door_says_nothing` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `RH.HconvLevels.tower_door_says_nothing` states it. On the proof path it is `RH.HconvLevels.tower_door_says_nothing` read off the proved root.

```lean
∀ {q : ℕ},
  Nat.Prime q →
    ∀ (T : RH.TowerDoors.Tower q),
      (∀ (n : ℕ), ∃ u, ∑ i, (T.page n).mass i * u i = 0 ∧ 0 < RH.TowerDoors.familyPencil (T.page n) u) →
        ∃ Φ,
          (∀ (n : ℕ) (y : ℝ) (v : ℝ → ℝ),
              1 < y → RH.Thesis.IsWindow y v → RH.Thesis.poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0) ∧
            ∀ (y : ℝ) (v : ℝ → ℝ),
              1 < y →
                RH.Thesis.IsWindow y v →
                  RH.Thesis.IsWindow y (RH.NaturalHodge.heckeW q v) →
                    RH.Thesis.poleMoment v = 0 →
                      Filter.Tendsto (fun n => RH.TowerDoors.familyPencil (T.page n) (Φ n y v)) Filter.atTop
                        (nhds (RH.BrandtLatch.zetaDeficit q y v))
```

#### `RH.TieOutFill.ConnesGreen.cofinal_quartet_half_windows`

The side of the equivalence `ConnesGreen.mathlib_RH_iff_cofinal_quartet_half_windows` other than `RiemannHypothesis`, with every root it takes supplied by `RH.riemann_hypothesis`, and every other hypothesis as `ConnesGreen.mathlib_RH_iff_cofinal_quartet_half_windows` states it. On the proof path it is `ConnesGreen.mathlib_RH_iff_cofinal_quartet_half_windows` read off the proved root.

```lean
∀ (ρ : ConnesRZFrontier.CriticalZeros) (B : ℝ),
  ∃ T, ∃ (hT : 0 < T), B < T ∧ (1 / 2) • 1 ≤ ConnesGreen.canonicalPicardMarker T hT (ConnesRZQuartet.quartet ρ)
```

### `Thesis`: RH in the thesis's form (R1-09, R2-13)

#### `RH.TieOutFill.SelbergHalf.zeros_time_reversal`

The statement of `RH.SelbergHalf.zeros_time_reversal` with its hypotheses that are roots supplied by `RH.TieOutFill.thesisRH`, and every other hypothesis as `RH.SelbergHalf.zeros_time_reversal` states it. On the proof path it is `RH.SelbergHalf.zeros_time_reversal` read off the proved root.

```lean
∀ {ρ : ℂ},
  RH.Thesis.IsNontrivialZero ρ →
    (RH.SelbergHalf.lap 2 ρ).im = 0 ∧ (RH.SelbergHalf.lap 2 ρ).re = 1 / 4 + ρ.im ^ 2 ∧ ↑(2 - 1) - ρ = (starRingEnd ℂ) ρ
```

#### `RH.TieOutFill.Thesis.CasimirMoments.det_hankel_mem_cone`

The statement of `RH.Thesis.CasimirMoments.det_hankel_mem_cone_of_rh` with its hypotheses that are roots supplied by `RH.TieOutFill.thesisRH`, and every other hypothesis as `RH.Thesis.CasimirMoments.det_hankel_mem_cone_of_rh` states it. On the proof path it is `RH.Thesis.CasimirMoments.det_hankel_mem_cone_of_rh` read off the proved root.

```lean
∀ C₀ < 0,
  ∀ (h : ℕ),
    (RH.Thesis.CasimirMoments.hankel (RH.Thesis.CasimirMoments.moment C₀) h).det ∈ RH.Thesis.CasimirMoments.cone
```

#### `RH.TieOutFill.Thesis.CasimirMoments.atom_mem_cone`

The statement of `RH.Thesis.CasimirMoments.atom_mem_cone_of_rh` with its hypotheses that are roots supplied by `RH.TieOutFill.thesisRH`, and every other hypothesis as `RH.Thesis.CasimirMoments.atom_mem_cone_of_rh` states it. On the proof path it is `RH.Thesis.CasimirMoments.atom_mem_cone_of_rh` read off the proved root.

```lean
∀ C₀ < 0,
  ∀ (u : RH.Thesis.Xi.XiZeros),
    (RH.Thesis.CasimirMoments.atom C₀ u).im = 0 ∧ 0 < (RH.Thesis.CasimirMoments.atom C₀ u).re
```

#### `RH.TieOutFill.EFBridge.stability_explicit_formula`

Weil's stability hypothesis: the Weil form is nonnegative on every window of every level `x > 1`. On the proof path: the thesis's RH read through the explicit formula on windows (`RH.EFBridge.stability_of_rh_copy`), a route to the statement of `stability` other than the hub's.

```lean
RH.Thesis.StabilityHypothesis
```

### `SecondRing`: the consumers of what the roots prove (R2-14, R1-10)

#### `RH.TieOutFill.Plans.Stitches.weilTriangle`

The statement of `RH.Plans.Stitches.weilTriangle_of_pf` with its hypotheses that are roots supplied by `RH.RootFill.GrossKeatingHeight.photonFree`, and every other hypothesis as `RH.Plans.Stitches.weilTriangle_of_pf` states it. On the proof path it is `RH.Plans.Stitches.weilTriangle_of_pf` read off the proved root.

```lean
RH.Plans.Stitches.WeilTriangle
```

#### `RH.TieOutFill.Plans.Stitches.companionUnitary`

The statement of `RH.Plans.Stitches.companionUnitary_of_pf_ramanujan` with its hypotheses that are roots supplied by `RH.RootFill.GrossKeatingHeight.photonFree`, `RH.RootFill.HeatRamanujan.ramanujanBound`, and every other hypothesis as `RH.Plans.Stitches.companionUnitary_of_pf_ramanujan` states it. On the proof path it is `RH.Plans.Stitches.companionUnitary_of_pf_ramanujan` read off the proved root.

```lean
RH.Plans.Stitches.CompanionUnitary
```

#### `RH.TieOutFill.Companion.companionUnitary`

The Hecke companion is unitary (`RH.Companion.CompanionUnitary`). On the proof path: `RH.Companion.companionUnitary_of` with photon-free positivity and the Ramanujan bound from the root, and the Weil triangle from photon-free positivity.

```lean
RH.Companion.CompanionUnitary
```

#### `RH.TieOutFill.FoldDoor.foldStepPointwise`

The statement of `RH.FoldDoor.foldStepPointwise_of_foldStep` with its hypotheses that are roots supplied by `RH.RootFill.FoldDoor.foldStep`, and every other hypothesis as `RH.FoldDoor.foldStepPointwise_of_foldStep` states it. On the proof path it is `RH.FoldDoor.foldStepPointwise_of_foldStep` read off the proved root.

```lean
RH.FoldDoor.FoldStepPointwise
```

#### `RH.TieOutFill.ConnectLeeYang.weil_conv_nonneg`

The statement of `RH.ConnectLeeYang.weil_conv_nonneg_of_stability` with its hypotheses that are roots supplied by `RH.TieOutFill.stability`, and every other hypothesis as `RH.ConnectLeeYang.weil_conv_nonneg_of_stability` states it. On the proof path it is `RH.ConnectLeeYang.weil_conv_nonneg_of_stability` read off the proved root.

```lean
∀ {x : ℝ} {g : ℝ → ℝ}, 1 < x → RH.Thesis.IsWindow x g → 0 ≤ RH.WeilParity.weil (RH.WeilParity.conv g g)
```

#### `RH.TieOutFill.OneSided.neg_weilSB_le`

The statement of `RH.OneSided.neg_weilSB_le_of_photonFree` with its hypotheses that are roots supplied by `RH.RootFill.GrossKeatingHeight.photonFree`, and every other hypothesis as `RH.OneSided.neg_weilSB_le_of_photonFree` states it. On the proof path it is `RH.OneSided.neg_weilSB_le_of_photonFree` read off the proved root.

```lean
∀ {a : ℝ} {φ : ℝ → ℝ},
  RH.LevinsonStep.IsBump 0 a φ →
    0 < a →
      ∀ {S : ℝ},
        a < S →
          -RH.LevinsonStep.weilSB (fun w => RH.OneSided.polePiece φ (a - w))
                (RH.LevinsonStep.shift S (RH.OneSided.polePiece φ)) ≤
            ((RH.LevinsonStep.weilS fun w => RH.OneSided.polePiece φ (a - w)) +
                RH.LevinsonStep.weilS (RH.OneSided.polePiece φ)) /
              2
```

### `Ramanujan`: the window bound at every prime and the dilation bound (R1-11)

#### `RH.TieOutFill.BoundGivesHeat.pairAt_secondDiff_le`

For a prime `q` and a symmetric bump `φ` on `[0, a]`: the second difference of `pairAt (cen a φ)` at step `2 log q` is at most twice `pairAt (cen a φ) 0 − pairAt (cen a φ) (2 log q)`. On the proof path: `RH.BoundGivesHeat.pairAt_secondDiff_le` with the window bound at `q` from `RH.CoinPays.ramanujanAt`.

```lean
∀ {q : ℕ},
  Nat.Prime q →
    ∀ {a : ℝ} {φ : ℝ → ℝ},
      RH.LevinsonStep.IsBump 0 a φ →
        0 < a →
          (∀ (w : ℝ), φ (a - w) = φ w) →
            ∀ (S : ℝ),
              RH.BoundGivesHeat.pairAt (RH.BoundGivesHeat.cen a φ) (S + 2 * Real.log ↑q) +
                    RH.BoundGivesHeat.pairAt (RH.BoundGivesHeat.cen a φ) (S - 2 * Real.log ↑q) -
                  2 * RH.BoundGivesHeat.pairAt (RH.BoundGivesHeat.cen a φ) S ≤
                2 *
                  (RH.BoundGivesHeat.pairAt (RH.BoundGivesHeat.cen a φ) 0 -
                    RH.BoundGivesHeat.pairAt (RH.BoundGivesHeat.cen a φ) (2 * Real.log ↑q))
```

#### `RH.TieOutFill.BoundGivesHeat.pairAt_le_rpow`

For a prime `q`, a symmetric bump `φ` on `[0, a]` and every `e > 0`: `pairAt (cen a φ) (log x + a + ⅛) ≤ C x^e` for all `x ≥ 1`, for some `C`. On the proof path: `RH.BoundGivesHeat.pairAt_le_rpow` with the window bound at `q` from `RH.CoinPays.ramanujanAt`.

```lean
∀ {q : ℕ},
  Nat.Prime q →
    ∀ {a : ℝ} {φ : ℝ → ℝ},
      RH.LevinsonStep.IsBump 0 a φ →
        0 < a →
          (∀ (w : ℝ), φ (a - w) = φ w) →
            ∀ {e : ℝ},
              0 < e →
                ∃ C,
                  ∀ (x : ℝ),
                    1 ≤ x → RH.BoundGivesHeat.pairAt (RH.BoundGivesHeat.cen a φ) (Real.log x + (a + 1 / 8)) ≤ C * x ^ e
```

#### `RH.TieOutFill.OneSided.weilSB_le`

The statement of `RH.OneSided.weilSB_le_of_dilationRamanujan` with its hypotheses that are roots supplied by `RH.RootFill.OneSided.dilationRamanujan`, and every other hypothesis as `RH.OneSided.weilSB_le_of_dilationRamanujan` states it. On the proof path it is `RH.OneSided.weilSB_le_of_dilationRamanujan` read off the proved root.

```lean
∀ {a : ℝ} {φ : ℝ → ℝ},
  RH.LevinsonStep.IsBump 0 a φ →
    0 < a →
      (∀ (w : ℝ), φ (a - w) = φ w) →
        ∀ {S : ℝ},
          a < S →
            RH.LevinsonStep.weilSB (fun w => RH.OneSided.polePiece φ (a - w))
                (RH.LevinsonStep.shift S (RH.OneSided.polePiece φ)) ≤
              ((RH.LevinsonStep.weilS fun w => RH.OneSided.polePiece φ (a - w)) +
                  RH.LevinsonStep.weilS (RH.OneSided.polePiece φ)) /
                2
```
