# Kasner: notes

Files: `Kasner.lean` (joins), `Kasner/Bianchi.lean` (Bianchi I, the Einstein–Hilbert density), `Kasner/Epochs.lean` (Kasner),
`Axioms/Kasner.lean`, `compute/sage/gravity_law/Kasner/bianchi.py` with `bianchi.out`. Namespace `RH.GravityLaw.Kasner`.

## Searched

`rg --no-ignore --hidden -i` over the whole folder, `kasner|bianchi|dewitt` in `*.lean *.sage *.py *.tex *.md`, and
`kasner|bianchi|dewitt|supermetric|mixmaster|einstein.?hilbert` and `friedmann|frw` in `*.lean`. The matches were listed; the
files opened are those below. Most of the other `bianchi` matches under `Ports/OpenaiYm`, `.lake/ym_gap` and `intake/raw/yangmills_ym`
have names of lattice-gauge modules and were not opened.

## Reused

- `Calculus/Diagonal.lean`: `diagTime` and its Ricci formulas (`ricci_diagTime_zero`, `_self`, `_of_ne`),
  `isLorentzianAt_diagExp`, `inverseMetric_diagExp`; `Calculus/Curvature.lean`: `ricci_congr`, `christoffel_const`.
- `DeWittWave/Geometry.lean`: `dewitt`, `dewittMetric`, `quad_dewitt`, `inverse_dewitt_pairD`, `dewitt_betaVec`, `dewitt_eq`. The
  DeWitt form is defined there and not a second time here, so this module imports that file.
- `Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean` (`kasner`, `kasner_sum`, `kasner_sum_sq`), `CMEpochs.lean` (`bkl`),
  `AE3Walls.lean` (`pairD`, `RH.WallLattice.dewitt = b₀b₁ + b₁b₂ + b₂b₀`),
  `Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean` (`β₁ β₂ β₃`), `TurokRecent.lean` (`beta_dewitt`, through `dewitt_betaVec`).
- Read, not imported: `intake/raw/thesis_other/11_qm_brandt_arithmetic/sage/102_dewitt_supermetric_is_the_billiard_metric.sage`,
  the same form `∑ dβ² − (∑ dβ)²` and hyperboloid in Sage.

## Targets

| # | Lean | status |
|---|---|---|
| 1 | `kasnerMetric`, `future` (= U, `future_nonempty`), `kasnerMetric_isLorentzianAt`, `ricci_kasner_zero`, `ricci_kasner_succ`, `ricci_kasner_of_ne` | proved, no hypothesis |
| 2 | `kasner_isVacuum_iff` | proved, no hypothesis |
| 3 | `kasner_epoch_isVacuum` (every real `u`); converse `ordered_vacuum`, `ordered_vacuum_iff` | first part proved as stated; converse corrected and proved |
| 4 | `bianchiOne_isVacuum_iff`, `bianchiOne_gauge_isVacuum_iff`, `bianchiOne_gauge_free_iff`, `bianchiOne_gauge_geodesic_iff` | proved, no named Prop |
| 5 | `einsteinHilbert_bianchiOne` (`N > 0`), `einsteinHilbert_bianchiOne_abs` (`N ≠ 0`, with `\|N\|`), `scalarCurvature_bianchiOne`, `sqrt_det_bianchiOne` | proved, no named Prop |
| 6 | `dewitt_beta`, `pairD_eq_inverse`; also `dewitt_eq_wallLattice`, `einsteinHilbert_kinetic`, `kasner_iff_null`, `dewitt_kasner` | proved, no named Prop |

No named Prop is left as a hypothesis.

## The correction in target 3

As written ("every vacuum triple with `p 0 ≤ p 1 ≤ p 2`, not all zero, is `kasner u` for exactly one `u` in the right closed
range") the converse is false: `(0, 0, 1)` is an ordered vacuum triple and is `kasner u` for no real `u` (`end_not_epoch`,
`kasner_ne_end`). It is the limit of `kasner u` as `u → ∞` (`tendsto_kasner_atTop`). The true statement: such a triple is
`(0, 0, 1)` or `kasner u` for exactly one `u ≥ 1` (`ordered_vacuum`). The range is `[1, ∞)` exactly: `kasner u` is in increasing
order iff `u ≥ 1` (`kasner_ordered_iff`). Against `bkl`: `u > 1` goes into `[1, ∞)` (`bkl_mem`); at `u = 1` the tree's `bkl` divides
by zero and gives `0`, whose exponents `(0, 1, 0)` are out of order (`bkl_one`), where the ordered epoch would be the end `(0, 0, 1)`.

## Statements and signs

- Target 4: `N`, `bᵢ` are `C²` on an open set `I` of times, `N ≠ 0` on `I`, and the equations are on `slab I = {x | x 0 ∈ I}`. The evolution
  equations are `bⱼ'' + bⱼ'(∑ b' − N'/N) = 0`. `bianchiOne_gauge_free_iff` takes `I` open and preconnected: solutions are
  `b(t) = c + t v` with `dewitt v = 0`. For all times they are the null geodesics of `dewittMetric`.
- Target 5: the constant is `+1`: `√|det g| R = d/dt (2 e^(∑ b) (∑ b')/N) + (e^(∑ b)/N) dewitt(b')`, equivalently
  `−2 (e^(∑ b)/N)(b₀'b₁' + b₁'b₂' + b₂'b₀')` for the last term.
- `compute/sage/gravity_law/Kasner/bianchi.py` (run with `sage -python`) computes the Ricci tensor from the definitions of `Defs.lean`; differences from
  the formulas above, as printed in `bianchi.out`:

```
R00 0
Rjj 0
Rjj 0
Rjj 0
off diagonal [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
EH - d/dt(2 V S/N) - V/N dewitt = 0
Kasner R00 -(p0**2 - p0 + p1**2 - p1 + p2**2 - p2)/t**2
Kasner Rjj [p0*(p0 + p1 + p2 - 1), p1*(p0 + p1 + p2 - 1), p2*(p0 + p1 + p2 - 1)]
```

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Kasner`: `Build completed successfully (10932 jobs).`, exit 0.
`scripts/lean_queue.sh …/Axioms/Kasner.lean`, exit 0:

```
'RH.GravityLaw.Kasner.bianchiOne_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.det_bianchiOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ricci_bianchiOne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ricci_bianchiOne_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ricci_bianchiOne_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.bianchiOne_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.bianchiOne_gauge_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.bianchiOne_gauge_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.bianchiOne_gauge_geodesic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.scalarCurvature_bianchiOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.einsteinHilbert_bianchiOne_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.einsteinHilbert_bianchiOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.einsteinHilbert_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.kasnerMetric_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ricci_kasner_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ricci_kasner_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ricci_kasner_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.kasner_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.kasner_epoch_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.kasner_ordered_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ordered_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.ordered_vacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.end_not_epoch' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.tendsto_kasner_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.bkl_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.bkl_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.bkl_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.kasner_iff_null' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.dewitt_kasner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.dewitt_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.dewitt_eq_wallLattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Kasner.pairD_eq_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Next step

The curvature wall: the Bianchi II metric (Taub), whose field equations give the potential `e^(4 b)` and the bounce
`u ↦ u − 1` of `RH.BilliardBound.hz_bounce` between two of the epochs here. It is not stated in this module.
