# kronecker_fill: Kronecker's congruence supplied to the statements that take it (2026-12-23)

Tom, 2026-12-23: "Kronecker fill-in", the first item of `dag/plans/2026-12-23_missing_joins.md`.

## Where the Lean went

- The module is `Vendor/Whole/Dec23/KroneckerFill/KroneckerFill.lean`, `RH.KroneckerFill`, 27 theorems.
- Every theorem is on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).
- It builds in 27 s at a peak of about 7.9 GB. That is the imports: `CdBalance` and the `Vendor/FLT` statements.

## What it states

- Kronecker's congruence `Φ_ℓ ≡ (Y^ℓ − X)(Y − X^ℓ) mod ℓ`, the Fermat-tree input
  `RHIntake.FLTInputs.ModularCurve_kroneckerCongruence`, has been proved in the tree since 2026-12-18:
  `RH.KroneckerVanishing.modularCurve_kroneckerCongruence` (`Vendor/Whole/Dec18/TurokCmHartnollMp/KroneckerDoors.lean`).
- Until now no theorem used that proof, and 27 statements of the record still took it as a hypothesis (`dag/graph.jsonl` at
  `f57c827e4`).
- `RH.KroneckerFill.<name>` is the statement `<source>.<name>` with that hypothesis supplied. Every other hypothesis is as the
  source states it.

| group | sources |
|---|---|
| Ramanujan at every level and its doors | `RH.FLTRamanujan.Levels.{ramanujan_every_level, flt_site_sq_le_four, ssHeckeMatrixC_col_sum, fltPencil_nonneg, rh_of_flt_sites, rh_of_flt_sites_vitali, rh_of_flt_deficit_limit}` |
| the Brandt bound | `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt`, `RH.CdData.brandt_ramanujan_of_flt_of_definite` |
| the glued and supersingular genus | `RH.GluedGenus.ramanujan_ssGenus`, `RH.MixedEichlerShimura.{ramanujan_ssGenus_of_reduction, ramanujan_ssGenus_of_specialFibreData}` |
| the shtuka | `RH.CdBalance.{cd_ss_shtuka_ramanujan, cd_ss_shtuka_ramanujan_maximal}`, `RH.CdData.cd_ss_shtuka_ramanujan_{of_deuring, of_deuring_definite, of_matching, of_matching_definite, two, three, five, seven, thirteen}`, `RH.ShtukaRungs.shtuka_rungs` |
| every level | `RH.ThetaLifts.theta_bound_every_level`, `RH.DeepEveryLevel.deepRH_every_level`, `RH.ExponentEveryLevel.rung_every_level` |

## How

- `fill_kronecker src as tgt` is a command defined in the module. It works on the statement of `src` as Lean elaborated it:
  - it finds the binder whose type is the constant `RHIntake.FLTInputs.ModularCurve_kroneckerCongruence`;
  - it puts the proof in its place, in the later binders too;
  - it adds `tgt` with the proof `fun pre post => src pre proof post`.
- So no binder is retyped by hand. Binder names, implicit and instance binders, and universe parameters are kept.
- It stops with an error if `src` takes the hypothesis twice. None does.
- The kernel checks each declaration like any other, and the docstring is the same sentence for each.
- `scratch/command_probe.lean` is the quick test of the command on a toy statement: an instance binder, a later binder
  depending on the filled one, a trailing `∀`. Every binder kind was kept, and the dependent binder became `pp = pp`.

## What is still open

- Each statement takes the other Fermat-tree inputs it took before: 17 to 20 of them, and 3 for `ssHeckeMatrixC_col_sum`.
- Their proofs are upstream, at our pin, and not in the tree (`dag/plans/2026-12-23_missing_joins.md` §1).
- No route of its own. The routes are the sources'.

## Rebuild

```
sh intake/raw/plans_2026-12-23/kronecker_fill/guard.sh 12000 540 lake build Vendor.Whole.Dec23.KroneckerFill.KroneckerFill
lake env lean intake/raw/plans_2026-12-23/kronecker_fill/Axioms.lean
```

`guard.sh LIMIT_MB SECONDS cmd…` stops `cmd` past `LIMIT_MB` of resident memory (the process and its children) or past
`SECONDS`, and prints the peak.
