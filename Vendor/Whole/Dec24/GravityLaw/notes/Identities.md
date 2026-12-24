# Identities

Lean: `Identities.lean`, `Identities/{Riemann, Bianchi, Wave, LowDim}.lean`, namespace `RH.GravityLaw.Identities`;
axioms `Axioms/Identities.lean`. No named hypothesis is left. No target was refuted.

## Searched, found, reused

Patterns, over every directory with `rg --no-ignore --hidden -i`: in `*.lean`, `bianchi|christoffel|levi.?civita|
ricciTensor|ricci|laplaceBeltrami|schur…(constant|einstein)|riemann_antisymm|curvatureTensor`; in `*.md, *.sage, *.py,
*.tex`, `christoffel|bianchi ident|contracted bianchi|levi-civita|laplace.beltrami`; in Mathlib, `Vendor/`, `Ports/`
and `.lake/ym_gap`, the derivative of a determinant. The lists were read (the first Lean list was cut at 80 names; the
narrower second one was not cut); the files opened are the ones below, not every match.

- Imported: `Calculus.lean` (rules for `coordPartial`, locality) and `Covariance/{Calculus, Curvature, Fields}.lean`
  (`dM`, `SmoothM`, `IsMetricOn`, `gammaM`, `riemM_eq`, `dM_eq_gammaM`, `gammaM_unique`, `dM_dM_comm`, `SmoothM.inv`,
  `hess`). Metric compatibility and the uniqueness of the Christoffel symbols were there as matrix identities;
  `covDeriv_metric` and `levi_civita` state them for `christoffel` in components.
- Followed: `Ports/OpenaiErh/OAI/LinearAlgebra/Determinant/Jacobi.lean` (`OAI.LinearAlgebra.Determinant.jacobi`, Jacobi's
  formula for a `Derivation`). `coordPartial` at a point is not a `Derivation` of a ring to itself, so the argument is
  restated in `coordPartial_prod` and `coordPartial_det`.

## Conventions

- `IsMetricOn g V`: at every point of `V`, `g` is `C²`, symmetric, with nonzero determinant. `V` is open. The signature is
  free, so the theorems hold for Lorentzian and Riemannian metrics. `exists_isMetricOn` gives `V` from the conditions at
  and near a point; `symmetries_near` is target 1 in that form. `minkowski_isMetricOn`: the hypotheses (the `C³` one
  included) hold for Minkowski space on all of `ℝⁿ`.
- `riemannLow g l k i j = ∑_m g_{lm} R^m_{kij}`; `covDeriv g T m k j = ∇_m T_{kj}`;
  `covRiemann g m l k i j = ∇_m R^l_{kij}`; `covDiv g T j = ∑ g^{ik} ∇_i T_{kj}`; `ricciMixed = g⁻¹ Ric`;
  `mixedDiv g P j = ∇_i P^i_j`.

## Targets

| Target | Lean | Status |
|---|---|---|
| 1. antisymmetry in the last pair | `riemann_antisymm` (every matrix field) | proved |
| 1. antisymmetry of the lowered tensor in the first pair | `riemannLow_antisymm_left` | proved |
| 1. exchange of the pairs | `riemannLow_pair` | proved |
| 1. first Bianchi identity | `riemann_bianchi_first`, `riemannLow_bianchi_first` | proved |
| 1. Ricci symmetric | `ricci_symm` | proved |
| 2. divergence form of `□_g` | `waveOp_divergence`; complex functions `waveOpC_divergence`; any real normed space `wave_divergence` | proved, `f` being `C²` at the point |
| 3. second Bianchi identity | `riemann_bianchi_second` | proved |
| 3. its contraction | `contracted_bianchi` (`∂_m R = 2 ∇_i R^i_m`), `covDiv_einstein` | proved |
| 3. the source is conserved | `source_conserved` | corrected: `κ ≠ 0` added |
| 4. `∇g = 0` | `covDeriv_metric` | proved |
| 4. Levi-Civita | `levi_civita` (an equivalence) | proved |
| 5. dimension 3 | `riemann_three` (the formula), `riemann_three_determined`, `flat_of_isVacuum_three` | proved |
| 5. dimension 2 | `riemann_two_dim`, `ricci_two_dim`, `einsteinTensor_two_dim` | proved |
| 5. Schur | `schur` | proved for `C³` metrics on a preconnected open set |
| 5. no source, constant `Λ` | `einsteinEquation_zero_iff` (an equivalence), `einsteinEquation_zero_iff_isVacuum` | proved |

What was made precise:

- `source_conserved` takes `κ ≠ 0`. At `κ = 0` the equation `G + Λg = κT` puts no condition on `T`, so nothing about `T`
  follows from it.
- `waveOp_divergence` needs `f` to be `C²` at the point, which the target did not say.
- `schur` takes the metric to be `C³`, the class of target 3, which its proof uses; the target named no class. `c` is any
  function; its differentiability follows from `c = R/n`.

## Next step

`waveOp_divergence` with the divergence theorem gives the symmetry of `waveOp` for the measure `√|det g| dx` on functions
of compact support. That statement is not written here.

## Build, as printed

```
✔ [2497/2499] Built Vendor.Whole.Dec24.GravityLaw.Identities.Wave (6.5s)
✔ [2498/2499] Built Vendor.Whole.Dec24.GravityLaw.Identities.LowDim (9.5s)
✔ [2499/2499] Built Vendor.Whole.Dec24.GravityLaw.Identities (3.1s)
Build completed successfully (2499 jobs).
```

## Axioms, as printed

```
'RH.GravityLaw.Identities.exists_isMetricOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.symmetries_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemann_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemannLow_antisymm_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemannLow_antisymm_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemannLow_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemann_bianchi_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemannLow_bianchi_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.ricci_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.covDeriv_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.levi_civita' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.coordPartial_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.coordPartial_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.wave_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.waveOp_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.waveOpC_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemann_bianchi_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.contracted_bianchi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.covDiv_eq_mixedDiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.covDiv_einstein' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.source_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.array_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemann_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemann_three_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.flat_of_isVacuum_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.riemann_two_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.ricci_two_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.einsteinTensor_two_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.schur' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.einsteinEquation_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.einsteinEquation_zero_iff_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Identities.minkowski_isMetricOn' depends on axioms: [propext, Classical.choice, Quot.sound]
```
