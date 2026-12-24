# KerrVacuum: check of the Lean

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. All files of the module were read, with `Defs.lean`, the used parts of
`Horizon/Basic.lean` and `Covariance/Curvature.lean`, `QueensKerr/ErgoMetric.lean` and the thesis's Sage script. The long table and
partial entries (`Tables.lean`, `JetGamma.lean`) were read with their lines cut; the tables were evaluated in full instead.

## Build

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.KerrVacuum`: `Build completed successfully (9929 jobs).`, exit 0, no error. Lake replayed
  the last modules from its cache; it was not a clean rebuild. One warning in the module, an unused `done` (`KerrVacuum/BoyerLindquist.lean:64`).
- `scripts/lean_queue.sh …/Axioms/KerrVacuum.lean`: exit 0; 27 theorems, each `[propext, Classical.choice, Quot.sound]`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `partial def`, `extern`, `skipKernelTC`: no hit.

## Targets

| Target | Verdict | Lean |
|---|---|---|
| 1 | ok | `kerrAnsatz` `KerrVacuum/Curvature.lean:38`, `ansatzDomain` :52, `inverseMetric_kerrAnsatz` :75, `det_kerrAnsatz` :79. Entries as in the target |
| 2 | ok | `christoffel_kerrAnsatz` `Curvature.lean:92`, `ricci_kerrAnsatz` `Vacuum.lean:29`, `scalarCurvature_kerrAnsatz` :36, `ricci_cc_kerrAnsatz` :43. The left sides are the `Defs.lean` tensors of the metric; the tables are the right sides |
| 3 | ok | `kerrAnsatz_isVacuum_iff` `Vacuum.lean:61`: open, preconnected, inside the domain, `r > 0`, `h` C² at the radii of `U` |
| 4 | ok | `kerr_isVacuum` `Vacuum.lean:110` (all real `M, a`), `exterior_subset` :163, `isLorentzianAt_kerrAnsatz` :114, `kerr_exterior` :173; exterior nonempty |
| 5 | ok | `quad_kerrBL` `BoyerLindquist.lean:32`, `kerrBL_eq_pullback` :52, `kerrBL_isVacuum` :123, `kerrBL_zero` :166, `schwarzschild_isVacuum` :204 |
| 6 | ok | `kretschmann_kerr` `KerrKretschmann.lean:159`; `kretschmann` (`Kretschmann.lean`) is the contraction `R_{lkij} R^{lkij}` of the `Defs.lean` tensor |

On 5: the pullback equality has the hypothesis `sin θ ≠ 0`. That is the range where the `cos θ` chart has a metric (`g_cc = S/(1 - c²)`),
and it covers the whole vacuum domain. `kerrBL_zero` has `r ≠ 0`, the range where Schwarzschild's entries are defined.

No hypothesis is a named open Prop. The antisymmetry hypothesis of `kretschmann_pullback` is proved for Kerr (`riemPlane_anti_kerr`,
`KerrKretschmann.lean:153`), so no target depends on it as a hypothesis.

## Numerical check

`compute/sage/gravity_law/KerrVacuum/verify/check.py`, output `check.out`. Exact rational arithmetic; the tensors are coded from `Defs.lean`, the
metrics from the target and from `RH.QueensKerr.kerr`, and the tables are parsed from `Tables.lean`. All comparisons are equalities.
- 4 points with arbitrary `h, h', h''`: `gT, giT, gTr, gTc, Gm, RicT, R01 … R23`, the determinant, `R = h''/S` and `R_cc` agree. The
  Ricci tensor is not zero at these points, so the vacuum statement is not true of every `h`.
- 5 choices of `(M, a, r, c)`, with `M < 0`, `r < 0`, `a = M` and `a = 0` among them: Ricci is 0 and the Kretschmann scalar is the closed form, in
  the `cos θ` chart, and in Boyer–Lindquist at 2 angles each.

## Docstrings that say more than the statement

- `KerrVacuum/KretschmannChart.lean:5`, `:7`, `:35`: "is an invariant", "is the same function", with no mention that `kretschmann_pullback`
  (`:36`) assumes `R_{lkij} = -R_{klij}` for the metric.
- `KerrVacuum.lean:9`: "vacuum exactly when `h(r) = C r`" leaves out the connected open region, `r > 0` and `C²`.
- `KerrVacuum.lean:10`, `KerrVacuum/Vacuum.lean:172`, `KerrVacuum/BoyerLindquist.lean:10` and `:146`: "in the exterior" leaves out `0 < M`, `0 ≤ a ≤ M`.
- `KerrVacuum/Vacuum.lean:14`: "inside this family it is the only one" is the statement for connected regions with `r > 0`, and with `C` of either sign.
