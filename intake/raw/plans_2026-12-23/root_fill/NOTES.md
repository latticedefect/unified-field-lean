# root_fill: the record's statements under RH and GRH, read off the proved roots (2026-12-23)

Tom, 2026-12-23: "Apply RH and GRH", item 2 of `dag/plans/2026-12-23_missing_joins.md`.

## Where the Lean went

- The module is `Vendor/Whole/Dec23/RootFill/RootFill.lean`, `RH.RootFill`, 46 theorems: 45 under RH and 1 under GRH.
- Every theorem is on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).
- It builds in 32 s at a peak of about 8.1 GB, measured with `../kronecker_fill/guard.sh`. That is the imports: both roots, the
  Selberg file and 36 source modules.

## What it states

- `RH.riemann_hypothesis : RiemannHypothesis` and `RH.generalized_riemann_hypothesis` (whose statement is
  `RH.AlpoClose.EveryCharacter` by `rfl`) are theorems of the tree.
- In the graph at `f57c827e4`, the first had 5 users and the second 1.
- `RH.RootFill.<name>` is a statement of the record that took one of them as a hypothesis, with that hypothesis supplied and
  every other hypothesis as the source states it.
- The name is the source's, without its leading `RH.` and without the suffix `_of_rh`, `_of_RH`, `_of_riemannHypothesis` or
  `_of_everyCharacter`.

| group | sources |
|---|---|
| the zeros on the lines of the ladder | `RH.DLadder.{Four.d4_lines_of_rh, Four.d4_zeros_of_rh, Low.d2_lines_of_rh, e8_lines_of_rh}`, `RH.JitterbugStates.cuboct_lines_of_rh`, `RH.GoldenRungs.re_eq_half_of_rh`, `RH.ShtukaFamily.photon_zero_lines`, `RH.PhaseIndependence.Shtuka.zerosTouch_of_rh` |
| the Kerr holes | `RH.KerrOfRH.{zeros_confined_of_rh, zero_horizons_coincide_of_rh, heat_paid_by_turn_of_rh, pairs_within_of_rh}` |
| the Weil form and its levels | `RH.ZeroModel.weilForm_eq_onLine_of_rh`, `RH.EFBridge.offLine_zero_of_rh`, `RH.RiemannRochAttack.{weilForm_nonneg_of_rh, rr_vacuous_of_rh}`, `RH.WidenCoreAttempt.pfLevel_of_rh`, `RH.AlpoClose.pfLevel_of_everyCharacter` (GRH), `RH.GrossKeatingHeight.photonFree_of_rh`, `RH.Plans.WidenPrime.{widenCore_of_rh, primeCert_two_of_rh}`, `RH.Plans.FillM3M7.{Phi_conv_nonneg_of_RH, weilForm_heckeW_le_of_RH}`, `RH.OneSided.{weilForm_dilSym_le_of_RH, softLower_zero_of_riemannHypothesis}`, `RH.SecondDiffDoor.{abs_pairAt_le_of_rh, secondDiff_of_rh}`, `RH.HeatStep.paysHeat_of_rh`, `RH.PinnedLatch.exists_free_pencil_limit_of_rh`, `RH.IwasawaHconv.zero_meets_all_but_reach` |
| Ramanujan and the dilations | `RH.HeatRamanujan.ramanujanBound_of_rh`, `RH.Plans.FillM3M7.ramanujanBound_of_rh`, `RH.OneSided.dilationRamanujan_of_riemannHypothesis` |
| the fold rungs and the curve tower | `RH.FoldDoor.{foldStep_of_rh, rungDefinite_of_rh}`, `RH.FoldOrbits.{foldStep_of_rh, rungDefinite_of_rh}`, `RH.DoorCascade.curveTowerLimit_of_rh` |
| the lattices and Yang–Mills | `RH.LeechLock.{leechLock_of_riemannHypothesis, lock_of_riemannHypothesis}`, `RH.YMPositivity.weilGram_of_rh` |
| ξ, de Bruijn–Newman and the Selberg class | `re_logDeriv_xi_nonneg_of_rh`, `RH.Plans.Hammer.XiReflect.re_logDeriv_xi_nonneg_of_rh`, `RH.Plans.FillM13.lambdaT_eq_zero_of_rh`, `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaT_eq_zero_of_rh`, `SelbergZeros.theorem11_of_RH` |

Five of them as Lean prints them (`scratch/check_statements.lean`, a quick test):

- `RH.RootFill.KerrOfRH.zeros_confined : ∀ p, 1 < p → ∀ s, riemannZeta s = 0 → (¬∃ n, s = -2 * (↑n + 1)) → s ≠ 1 →
  (RH.LightCone.lam p s).im = 0 ∧ (RH.LightCone.lam p s).re ^ 2 ≤ 4 * p`
- `RH.RootFill.YMPositivity.weilGram : ∀ {x}, 1 < x → Nonempty (YM.Kernel.Gram (RH.YMPositivity.weilKernel x))`
- `RH.RootFill.Plans.FillM13.lambdaT_eq_zero : RH.Plans.FillM13.LambdaT = 0`
- `RH.RootFill.AlpoClose.pfLevel : ∀ x, 1 < x → RH.Thesis.Transfer.PFLevel x`
- `RH.RootFill.SelbergZeros.theorem11 : SelbergZeros.Theorem11`

## How

- `fill_root src` is the Kronecker command of `../kronecker_fill/` made general. It reads the elaborated statement of `src`,
  and for each binder whose type is `RiemannHypothesis` or `RH.AlpoClose.EveryCharacter`:
  - it checks that the root's theorem proves that type (`isDefEq`);
  - it puts the proof in its place, in the later binders too.
- Then it adds the theorem, with the proof `src` applied to the proofs.
- Binder names, implicit and instance binders, and universe parameters are kept. The kernel checks each declaration.

## Left out, and why

- **The statements whose conclusion is RH, the thesis's RH or `ζ ≠ 0` again.** These are the doors; read off the root, they
  say nothing new.
- **Nine whose filled form the tree already proves, with the same remaining hypotheses:**
  - `RH.TieOut.Open.Stitch.TransferStep.widen_core_ge_three` and `RH.AlpoClose.widen_core_ge_three_of_everyCharacter`:
    `RH.Stitch.TransferStep.widen_core_ge_three`;
  - `RH.KerrOfRH.kerrPicture_of_everyCharacter`: `RH.KerrOfRH.kerrPicture`;
  - `RH.TieOutHand.goldenRH_of_everyCharacter`: `RH.Golden.goldenRH`;
  - `RH.AlpoClose.leaf_of_everyCharacter`: the leaf `RH.Hub.Leaf`, `ζ ≠ 0` right of `½`;
  - `RH.PhaseIndependence.Shtuka.{shtuka_picture, shtuka_picture_of_alpoge, shtuka_picture_5040, shtuka_picture_5040_of_alpoge}`:
    with `GRHRoot` filled each still takes `GainLowerBound` or Alpöge's ERH, and
    `RH.ProofStitch.shtuka_picture_proved` and `shtuka_picture_5040_proved` take neither.
- **The other proved inputs, not asked for here:**
  - OpenAI's ERH: `RH.OpenAIERH.CriticalLine` and Alpöge's `Alpoge.ExtendedRiemannHypothesis.Statement`;
  - `GainLowerBound`;
  - RH in the thesis's form, `RH.Thesis.RiemannHypothesis`.
- **The GRH prime sums of `plans_2026-11-22/hecke_touch/`** (`psi_grh_bound` and the rest). They are not in the tree; they import
  Alpöge's outside tree (`missing_joins.md` §5).

## Rebuild

```
sh intake/raw/plans_2026-12-23/kronecker_fill/guard.sh 12000 560 lake build Vendor.Whole.Dec23.RootFill.RootFill
lake env lean intake/raw/plans_2026-12-23/root_fill/Axioms.lean
```
