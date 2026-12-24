# DeWittWave: the Wheeler–DeWitt equation on the billiard

What it proves: the Hecke waves of Hartnoll–Yang's table, multiplied by `s^(−s_j)`, are solutions of the Wheeler–DeWitt
equation (the wave equation of the DeWitt metric on the three logarithmic scale factors) that vanish on the three walls. The
operator is defined as the wave operator of a metric (`RH.GravityLaw.waveOpC`); the hyperbolic Laplacian comes out of it.

Files: `DeWittWave/Geometry.lean`, `DeWittWave/Polar.lean`, `DeWittWave/Separation.lean`, `DeWittWave.lean`,
`Axioms/DeWittWave.lean`, `compute/sage/gravity_law/DeWittWave/polar.sage` with `polar.out`. Namespace `RH.GravityLaw.DeWittWave`.

## Searched and reused

`rg --no-ignore --hidden -i` over the whole folder: `wheeler|dewitt|wdw|minisuperspace|superspace` (Lean),
`wheeler.?de.?witt|wdw|minisuperspace` (md, sage, py, tex), and in the Lean `d.?alembert|hyperboloid|polar form|klein.gordon|milne|coordPartial`,
`β₁`, `radialEq|separation of variables|separat.*laplac`. The file lists were read; of the matches, the files below were
opened. No wave operator of the DeWitt form was seen in the Lean files opened; the Lean matches for `wheeler|dewitt` outside
the listed files were not all opened.

- `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean`: `pairD`, `betaVec` (imported)
- `Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean`, `TurokRecent.lean`: `β₁ β₂ β₃`, `beta_dewitt`, the three wall lemmas
- `Definitions/Def_RH_Triangle_Scattering.lean`: `hypLap`; `TurokCmHartnollMp/SelbergHalf.lean`: `lap 2 s = s(1 − s)`
- `Vendor/Whole/Dec21/BilliardBound/`: `table`, `tile`, `Walls`, `wave_on_half_line`
- `Vendor/Whole/Dec22/HartnollAdelic/`: `HeckeWave`, `exists_heckeWave_seq`, `HeckeWave.cusp_decay`, `HeckeWave.bounded`
- `intake/raw/thesis_other/11_qm_brandt_arithmetic/sage/102_dewitt_supermetric_is_the_billiard_metric.sage`: the thesis's Sage
  computation of the metric in these coordinates, with `s = e^T/√2`; `pullback_dewitt` is its item (2) in Lean.

## Targets

| # | Lean | status |
|---|---|---|
| 1 | `dewitt`, `dewittMetric`, `quad_dewitt`, `dewitt_isLorentzianAt`, `inverse_dewitt` (`G^{ij} = δ − ½`), `inverse_dewitt_pairD` | proved, no hypothesis |
| 2 | `wdwOp`, `wdwOp_eq` | proved |
| 3 | `polar_bijOn`, `polar_contDiffOn`, `unpolar_contDiffOn`, `polar_chamber`, `cone_eq`, `nappe_disjoint`, `walls_iff` | proved |
| 4 | `polar_form`: `c1 = −½`, `c2 = +½`; `polar_form_hypLap`; `pullback_dewitt`: `−2 ds² + 2s²(dx² + dy²)/y²` | proved for `F` of class `C²` on the nappe |
| 5 | `separation`, `radialEq_pow`, `radial_solutions`, `radial_solutions_half`, `separated_solutions` | proved; statement completed at `s₀ = ½`, below |
| 6 | `exists_wdw_solutions` (from `wdwWave_solves`, `wdwWave_tendsto_wall`, `wdwWave_linearIndependent`) | proved; the apex is excluded, below |
| 7 | `time_factor`, `wdw_time` | proved; the sign of the phase corrected, below |

No named `Prop` is left as a hypothesis.

## What was changed, and why

- Target 4, sign convention: the record's `hypLap` is `−y²(∂_x² + ∂_y²)`. In its terms
  `wdwOp F = −½ s⁻² (∂_s(s² ∂_s f) + hypLap f)`.
- Target 5: the radial equation is `(s² R′)′ = −μR`. For `μ = s₀(1 − s₀)`, `s^(−s₀)` and `s^(s₀−1)` solve it for every `s₀`,
  and are all solutions (as a basis) for `s₀ ≠ ½`. At `s₀ = ½` they are the same function; the second solution is
  `s^(−½) log s` (`radial_solutions_half`).
- Target 6: "at each of the walls" is `wallPoint`: every point `0 ≤ v₀ ≤ v₁ ≤ v₂` with one equality, except `v = 0`. It
  includes the null ray `(0, 0, c)`, off the nappe, where the limit uses `HeckeWave.cusp_decay`. The apex `v = 0` has to be left
  out: `wdwWave_apex` proves that no `Ψ` of this form tends to `0` there. The equation and smoothness hold on the whole nappe
  (`wdwWave_solves`, `wdwWave_contDiffOn`), not only on the chamber.
- Target 7: `s^(−s_j) = s^(−½) e^(−iγ_j log s)`, so the phase is `−γ_j log s`; the conjugate solution `s^(s_j − 1)` has `+γ_j log s`.
- The operator is the flat wave operator with no added first-order or potential term: that is the ordering `wdwOp` fixes. The walls
  enter as a Dirichlet condition, not as a potential. `QuantumWalls` derives that condition from the potential (`notes/QuantumWalls.md`).
- The exponent `s` here is the time variable of `RH.Vesica`, `dewitt β = −2s²`.

## Sage (quick test, `compute/sage/gravity_law/DeWittWave/polar.out`)

```
polar form exact on 35 monomials: True
pullback metric: [-2, 0, 0, 0, 2*s^2/y^2, 0, 0, 0, 2*s^2/y^2]
radial exponent -s0 : (s^2 R')'/R + s0(1-s0) = 0
radial exponent s0 - 1 : (s^2 R')'/R + s0(1-s0) = 0
```

## Next step

Derive this constraint from the field equations: the Kasner and Bianchi metrics of the record with exponents `β`, whose
Hamiltonian constraint is the quadratic form `dewitt`, so that `wdwOp` is the quantisation of a constraint obtained from
`RH.GravityLaw.ricci`.

## Build and axioms

`lake build Vendor.Whole.Dec24.GravityLaw.DeWittWave` through `scripts/lean_queue.sh`: `Build completed successfully (10961 jobs).`

```
exit 0
'RH.GravityLaw.DeWittWave.quad_dewitt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.inverse_dewitt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.inverse_dewitt_pairD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.dewitt_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.cone_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.nappe_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdwOp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.polar_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.polar_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.unpolar_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.chamber_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.polar_chamber' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.walls_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.pullback_dewitt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.polar_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.polar_form_hypLap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdw_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.radialEq_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.radial_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.radial_solutions_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.separated_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdwWave_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdwWave_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdwWave_tendsto_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdwWave_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdwWave_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.exists_wdw_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.time_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.DeWittWave.wdw_time' depends on axioms: [propext, Classical.choice, Quot.sound]
```
