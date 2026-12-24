# Calculus

Lean: `Calculus.lean` (imports the three below), `Calculus/Partial.lean`, `Calculus/Curvature.lean`,
`Calculus/Diagonal.lean`. Namespace `RH.GravityLaw.Calculus`. Import `Vendor.Whole.Dec24.GravityLaw.Calculus`.

## Searched and reused

Searched the whole tree with `rg --no-ignore --hidden`, in the Lean for
`christoffel|coordPartial|MetricField|ricciTensor|inverseMetric|minkowski(Metric|Matrix)|isSymmSndFDerivAt|second_derivative_symmetric`
and `ricci`, and in the md, sage, py and tex for `christoffel|coordPartial|ricci tensor|kasner|warped metric`.
Read of the matches: `Defs.lean`, `OpenaiTwo.lean`, OpenAI's `CoordinateDerivatives.lean` and `WarpedMetric.lean`, the
header of `LadderGap.lean`, the declaration list of `Dec23/QueensKerr/SurfaceCurvature.lean`, the first part of the Kerr
Sage script and the matching rows of `NEEDS.md`. The other matches were not opened: the `YM/**` files, `HessAPI.lean` and
`intake/raw/openai_knp/CKSBondiPenrose.lean` (dimension-3 metric jets at a point, by `NEEDS.md`).

- `Ports/OpenaiErh/OAI/Geometry/IsometricImmersion/Metrics/WarpedMetric.lean`: the method (Christoffel symbols equal to
  explicit functions near `p`, then differentiate those), and the names `coordPartial_const`, `_mul`, `_neg`. Its lemmas
  are for `Fin 2`; here they are for `Fin n`, so they are proved again rather than imported.
- `Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean`: has its own one-variable `christoffel` for surfaces of
  revolution; not used.
- Mathlib: `ContDiffAt.isSymmSndFDerivAt`, `Matrix.inv_eq_right_inv`, `Matrix.inv_smul'`, `fderiv_const_smul_field`.

## Targets

All eight are proved with no hypothesis left as a named Prop.

1. `coordPartial_{const, add, sub, neg, const_smul, const_mul, mul_const, div_const, sum, smul, mul, pow, inv, div, comp,
   real_comp, exp, sin, cos, coord}`; `coordPartial_coord_fun` (function of one coordinate); `coordPartial_congr`,
   `coordPartial_eventuallyEq`, `coordPartial_congr_of_isOpen` (locality); `coordPartial_comm` (second partials);
   `coordPartial_eq_deriv_update` (partial = derivative along the coordinate line); `differentiableAt_coordPartial`,
   `contDiffAt_coordPartial`, `eventually_differentiableAt`. The one-coordinate rule and the constant-factor rules hold for
   every function, differentiable or not.
2. `christoffel_symm`.
3. `christoffel_congr`, `riemann_congr`, `ricci_congr`, `scalarCurvature_congr`, `einsteinTensor_congr`; also
   `christoffel_eventuallyEq`, `isVacuum_congr`.
4. `riemann_of_eventuallyEq`, `ricci_of_eventuallyEq`; `riemann_of_isOpen`, `ricci_of_isOpen` for symbols known on an
   open set. Changed from the target: the hypothesis that the `G l i j` are differentiable at `p` is dropped, the
   statement holds without it (so it is stronger).
5. `riemann_const`, `isVacuum_const`; `minkowski n` for `[NeZero n]`, `minkowski_isLorentzianAt`, `minkowski_riemann`,
   `minkowski_isVacuum`.
6. `ricci_smul`, `scalarCurvature_smul`; also `inverseMetric_smul` (degenerate metrics included), `christoffel_smul`,
   `riemann_smul`, `einsteinTensor_smul`.
7. `inverseMetric_diagonal`, `inverseMetric_diagonal_apply` (simp); `blockMetric` on `ℝ^{a+b}` with
   `inverseMetric_blockMetric` and its four component lemmas (simp); `inverseMetric_two_by_two`;
   `inverseMetric_rotating` (4 × 4 with the one off-diagonal entry `(0,3)`); `inverseMetric_of_mul_eq_one` for any other
   shape. Nonzero entries or invertible blocks are hypotheses, so the simp lemmas need them supplied.
8. `diagExp e f = diag(e_i exp(2 f_i))`, `e_i = ±1`, `f_i` of class C² at `p`: `christoffel_diagExp` (needs only
   differentiability), `ricci_diagExp` (every component, one formula), `ricci_diagExp_of_ne`, `ricci_diagExp_self`
   (the sums over `l ≠ k, j`), `isLorentzianAt_diagExp`. `diagTime e φ`, `f_i = φ_i(x_0)`: `christoffel_diagTime`,
   `ricci_diagTime_zero`, `ricci_diagTime_self`, `ricci_diagTime_of_ne`, `ricci_diagTime_eq_zero_iff` (vacuum at `p` as
   ordinary differential equations at `x_0`).

Quick test `compute/sage/gravity_law/Calculus/diag_ricci.sage` (output `diag_ricci.out`): the formula of `ricci_diagExp` against the Ricci
tensor computed from the definitions, dimensions 2 and 3 with free functions of all coordinates and dimension 4 with
functions of `x_0`; all components agree.

## Next step

`ricci_diagTime_eq_zero_iff` with `φ_0 = 0`, `φ_i = p_i log x_0` is the Kasner condition; `inverseMetric_rotating` with
`ricci_of_isOpen` is the entry to Kerr.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Calculus`: `Build completed successfully (2272 jobs).`

`Axioms/Calculus.lean`:

```
'RH.GravityLaw.Calculus.coordPartial_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_congr_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_eq_deriv_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_coord_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.differentiableAt_coordPartial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.contDiffAt_coordPartial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.eventually_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_mul_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_div_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_real_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.christoffel_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.christoffel_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.christoffel_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.riemann_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.scalarCurvature_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.einsteinTensor_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.isVacuum_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.riemann_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.riemann_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.christoffel_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.riemann_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.isVacuum_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.minkowski_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.minkowski_riemann' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.minkowski_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_of_mul_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_diagonal_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.blockMetric_castAdd_castAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.blockMetric_natAdd_natAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.blockMetric_castAdd_natAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.blockMetric_natAdd_castAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_blockMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_blockMetric_castAdd_castAdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_blockMetric_natAdd_natAdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_blockMetric_castAdd_natAdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_blockMetric_natAdd_castAdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_two_by_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_rotating' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.christoffel_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.riemann_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.scalarCurvature_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.einsteinTensor_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.sign_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.sign_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ratio_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ratio_mul_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ratio_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.diagExp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.inverseMetric_diagExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.isLorentzianAt_diagExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_diagExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.christoffel_diagExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.differentiableAt_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_diagGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_diagExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_diagExp_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_diagExp_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.coordPartial_coordPartial_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.contDiffAt_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.christoffel_diagTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_diagTime_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_diagTime_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_diagTime_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Calculus.ricci_diagTime_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```
