# KerrVacuum: Kerr solves Einstein's vacuum equations

Lean, namespace `RH.GravityLaw.KerrVacuum`, root `KerrVacuum.lean`. Files under `KerrVacuum/`:
`Jet` (partials of functions of `(r, c)`), `Tables`, `JetMetric`, `JetGamma` (written by `compute/sage/gravity_law/KerrVacuum/gen.sage`), `Attr`, `Rel`
(relations of the chart and the tactic `kfin`), `AlgGamma`, `AlgRiemannDef/A/B/C`, `AlgRicci` (the tables checked against the
formulas), `Curvature`, `Vacuum`, `BoyerLindquist`, `Kretschmann` (definition and trace form for any metric), `KerrKretschmann`,
`KretschmannChart`.

## Searched and reused

`rg --no-ignore --hidden -il` over all `*.lean` for `kerr|boyer.?lindquist|kretschmann|christoffel|IsVacuum|ricci` (the printed list was
cut at 100 file names) and over `*.md *.sage *.py *.tex` for `kretschmann|boyer.?lindquist|christoffel` (cut at 60); `kretschmann` alone
over all `*.lean` gave no match. Not every matching file was opened. Read: the ones below, `WarpedMetric.lean`, and the Kerr rows of
`NEEDS.md`.

Reused:
- `intake/raw/thesis_other/04_substrate/sage/queens_kerr_radial_vacuum_derivation_2026_09_12.sage` and
  `intake/raw/thesis_other/04_substrate/QUEENS_KERR_CELL_DERIVATION_2026-09-12.md` (Theorem 1): the metric, the inverse, the tensors.
- `Defs.lean`; `Calculus` (rules for `coordPartial`, `riemann_of_eventuallyEq`, `isVacuum_congr`); `Covariance` (`isVacuum_pullback_iff`,
  `isLorentzianAt_pullback_iff`, `jac_mul_riemM`, `contract_congr`).
- `Horizon/Basic.lean`: `kerrBL`, `quad_kerrBL`, `kerrDomain`. The same metric field is used here, not a second copy, so the horizon
  quantities of `Horizon` are quantities of a proved vacuum solution.
- `Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean`: `RH.QueensKerr.kerr`.

## Targets

All proved with no named hypothesis.

| Target | Lean |
|---|---|
| 1 metric, inverse, determinant `-S²` | `kerrAnsatz`, `inverseMetric_kerrAnsatz`, `det_kerrAnsatz`, on `ansatzDomain a h` |
| 2 Christoffel, Ricci, `R = h''/S`, `R_cc` | `christoffel_kerrAnsatz` (table `Gm`), `ricci_kerrAnsatz` (`RicT`), `scalarCurvature_kerrAnsatz`, `ricci_cc_kerrAnsatz`; also every Riemann component, `riemann_kerrAnsatz` (`RmT`) |
| 3 vacuum iff `h r = C r` | `kerrAnsatz_isVacuum_iff` |
| 4 Kerr is vacuum, exterior, Lorentzian | `kerr_isVacuum`, `exterior_subset`, `cosExterior_nonempty`, `isLorentzianAt_kerrAnsatz`, `kerr_exterior` |
| 5 Boyer–Lindquist, Schwarzschild | `quad_kerrBL`, `kerrBL_eq_pullback`, `kerrBL_isVacuum`, `kerrBL_exterior`, `kerrBL_zero`, `schwarzschild_isVacuum` |
| 6 Kretschmann | `kretschmann` (the contraction `R_{lkij} R^{lkij}`), `kretschmann_kerr`; also `kretschmann_pullback`, `kretschmann_kerrBL`, `kretschmann_schwarzschild` (`48 M²/r⁶`) |

Precise forms:
- Target 2 needs `h` of class `C²` at the radius of the point only (`ContDiffAt ℝ 2 h (p 1)`); the Christoffel symbols need `h`
  differentiable there. The closed forms are the definitions in `Tables.lean`, functions of `a, r, c, S, D, v, h, h', h''`.
- Target 3: `U` open, preconnected, inside the domain, `r > 0` on `U`, `h` of class `C²` at every radius of `U`.
- Target 4 holds on the whole domain, `r < 0` included, for all real `M, a`.
- Target 5, one correction: `kerrBL = pullback cosChart (kerrCos M a)` is stated where `sin θ ≠ 0`. On the axis the `cos θ` chart has
  `g_cc = S/(1 - c²)`, whose denominator is 0, so Lean's pullback has `θθ` entry 0 there and `kerrBL` has `S`. The vacuum statement is on
  `{S ≠ 0, D ≠ 0, sin θ ≠ 0}` as asked.
- `kretschmann_pullback` takes `R_{lkij} = -R_{klij}` for the metric as a hypothesis; for Kerr it is proved (`riemPlane_anti_kerr`).

Sage: `tables.sage` (tensors, output `tables.out`), `compact.sage` (short forms), `gen.sage` (writes the Lean tables; rerun, it reproduces
the committed text), `traces.sage` (traces of the Riemann planes, output `traces.out`). Lean checks every entry.

## Next step

`R_{lkij} = -R_{klij}` for every metric of `IsMetricOn`, which removes the hypothesis of `kretschmann_pullback`; the same tables with
`h = 2 M r - Q²` for the charged hole, where `scalarCurvature_kerrAnsatz` already gives `R = 0`.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.KerrVacuum`: `Build completed successfully (9929 jobs).`

`Axioms/KerrVacuum.lean`:

```
'RH.GravityLaw.KerrVacuum.inverseMetric_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.det_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.christoffel_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.riemann_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.ricci_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.ricci_cc_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.scalarCurvature_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kerrAnsatz_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kerr_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.exterior_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.cosExterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.isLorentzianAt_kerrAnsatz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kerr_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.quad_kerrBL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kerrBL_eq_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kerrBL_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.blExterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kerrBL_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kerrBL_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.schwarzschildDomain_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.schwarzschild_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kretschmann_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kretschmann_kerr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kretschmann_kerr_equator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kretschmann_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kretschmann_kerrBL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrVacuum.kretschmann_schwarzschild' depends on axioms: [propext, Classical.choice, Quot.sound]
```
