# Covariance: the equations do not depend on the coordinates

Lean: `Covariance.lean` (the theorems), `Covariance/Calculus.lean` (derivatives of matrix-valued functions),
`Covariance/Curvature.lean` (Christoffel, Riemann, Ricci), `Covariance/Fields.lean` (waves, geodesics, Killing, signature).
Namespace `RH.GravityLaw.Covariance`. Axioms: `Axioms/Covariance.lean`, output below.

## Searched and found
`rg --no-ignore --hidden` over `*.lean` for `christoffel|pullback.*metric|covarian(t|ce).*(ricci|curvature|metric)|IsKilling|
lieMetric` and for `christoffel|ricciTensor|Levi.?Civita|jacobian.*metric`; over `*.md *.sage *.py *.tex` for
`christoffel|general covariance|diffeomorphism invarian|change of coordinates.*(metric|ricci)` and
`transformation law.*christoffel|tensorial|under a change of coordinates|coordinate.?independen`. The file lists were read;
the Lean files opened are the ones below. The remaining Lean hits (scheme pullbacks, YM covariances, plaquette `Trees/`,
the notes and Sage) were judged by file name only, not opened.
- `Vendor/Whole/Dec24/GravityLaw/Defs.lean`: imported; every statement is about its definitions.
- `Vendor/Whole/Nov17/YmGapNewer/LadderGap.lean:748` `halfPlane_pullback`: one metric pulled back along one map, dimension 2.
  Not needed here.
- `intake/raw/openai_knp/CKSBondiPenrose.lean:170-184`: Christoffel and Ricci of a metric jet in dimension 3 (declaration list read).
- `Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean`: Christoffel symbol of `E dθ² + G dφ²` (matching lines read).
- `intake/raw/thesis_rh/lean_rh_final/RHClose/MetricCovariantGolden.lean`: change of frame for a constant 2x2 Gram matrix (header read).
None of the files opened has the transformation law of the Christoffel symbols or of a curvature tensor.

## Hypotheses
- `IsLocalChange φ U V`: `U`, `V` open, `φ` maps `U` into `V`, is `C³` at each point of `U`, `det J ≠ 0` on `U`. Weaker than
  the target's "`C³` map with `C³` inverse", which is `CoordChange φ ψ U V`; `CoordChange.isLocalChange` derives it.
- `IsMetricOn g V`: components `C²`, `g` symmetric, `det g ≠ 0` on `V`. The target did not write these out. The proof of the
  Christoffel law uses symmetry and nondegeneracy, and the curvature needs differentiable Christoffel symbols.

## Targets
| target | Lean | status |
|---|---|---|
| 1 Christoffel law | `christoffel_pullback` (`J Γ̃ = JJΓ + ∂∂φ`), `christoffel_pullback_eq` (solved with `J⁻¹`) | proved |
| 2 Riemann, Ricci, scalar, Einstein tensor | `riemann_pullback`, `ricci_pullback`, `scalarCurvature_pullback`, `einsteinTensor_pullback` | proved |
| 3 the equations | `isVacuum_pullback_iff`, `isEinstein_pullback_iff`, `einsteinEquation_pullback_iff`; together on `V`: `equations_coordinate_free` | proved |
| 4 wave operator | `waveOp_pullback`, `waveOpC_pullback` | proved, `f` of class `C²` at `φ p` |
| 4 geodesics | `isGeodesic_comp_iff` | proved, `γ` of class `C²` with values in `U` |
| 4 Killing fields | `lieMetric_pullback`, `isKilling_pushforward_iff` (an iff) | proved, `ξ` differentiable on `U` |
| 4 signature | `isLorentzianAt_pullback_iff` | proved |
| 4 quadratic form | `quad_pullback` | proved for every `φ` and `g` |

No named Prop is left as a hypothesis. No sign or factor of a target changed. What was added to the targets as written are
the regularity hypotheses in the table and `IsMetricOn`: `IsGeodesic` and `waveOp` use `deriv` and `fderiv`, which are 0 at
points where the function is not differentiable, so the chain rule needs them. Whether the statements hold without them was
not examined.

The hypotheses are met by a nonlinear example: `shear s (t, x) = (t, x + s t²)` is a `CoordChange` of the plane
(`shear_coordChange`), the pulled-back Minkowski metric has `g_00 = −1 + 4 s² t²` (`shear_minkowski_00`) and solves the vacuum
equations (`shear_minkowski_isVacuum`); any constant metric does so in any coordinates (`isVacuum_pullback_const`).

## Method
With `(Γ_i)^k_j = Γ^k_{ij}` as matrices, the Christoffel symbols are the only symmetric symbols compatible with the metric
(`gammaM_unique`); `J⁻¹(A_i J + ∂_i J)`, `A_i = ∑ J^a_i Γ_a∘φ`, is symmetric and compatible with `Jᵀ g J`, so it is `Γ̃_i`.
Differentiating `∂_i J = J Γ̃_i − A_i J` and using `∂_j ∂_i J = ∂_i ∂_j J` gives `J R̃_ij = F(A)_ij J`, and `F(A)_ij = ∑ J^a_i J^b_j R_ab∘φ`.

## Next step
Use `equations_coordinate_free` / `isVacuum_pullback_iff` to carry a hole's vacuum theorem from one chart to another, by
writing the second metric as `pullback φ` of the first on an explicit `U`.

## Build, as printed
`sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Covariance`: `Build completed successfully (2241 jobs).`

## Axioms, as printed
```
'RH.GravityLaw.Covariance.christoffel_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.christoffel_pullback_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.riemann_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.ricci_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.scalarCurvature_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.einsteinTensor_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.isVacuum_pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.isEinstein_pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.einsteinEquation_pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.equations_coordinate_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.waveOp_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.waveOpC_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.isGeodesic_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.lieMetric_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.isKilling_pushforward_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.isLorentzianAt_pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.quad_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.CoordChange.isLocalChange' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.isVacuum_pullback_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.shear_coordChange' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.shear_minkowski_00' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Covariance.shear_minkowski_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
```
