# MyersPerryVacuum: verification

Checked: the nine files of `MyersPerryVacuum/`, `MyersPerryVacuum.lean`, `Axioms/MyersPerryVacuum.lean`, against `Defs.lean`.
Verdict: **pass**. Every target is proved in full; the defects below are docstring wording, one restated definition and registration.

## Build and scan

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum`: `Build completed successfully (10840 jobs).`
- `scripts/lean_queue.sh …/Axioms/MyersPerryVacuum.lean`: exit 0; 29 theorems, each `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `extern`, `opaque` in the module's files.

## Targets

| Target | Lean | Verdict |
|---|---|---|
| 1 metric field and chart | `MyersPerryVacuum/Metric.lean`: `mpMetric` (:52), `quad_mpMetric` (:78), `chart_tangent` (:90), `mpDomain` (:109); `Charts.lean`: `exists_chart` (:156) | ok |
| 2 `n = 1` is Kerr, and vacuum | `Charts.lean`: `myersPerry_one_eq_kerr` (:57), `mpMetric_eq_kerrBL` (:74), `kerrBL_isVacuum` (:90) | ok (`μ = 2M`, spin reversed) |
| 2 `n = 2`, `n = 3` equal, `n = 3` general | `MyersPerryVacuum.lean`: `mpMetric_six_isVacuum` (:30), `mpMetric_eight_equal_isVacuum` (:34), `mpMetric_eight_isVacuum` (:38), `cell_isVacuum` (:43) | ok |
| 2 every `n` | `Vacuum.lean`: `mpMetric_isVacuum` (:250) | ok |
| 3 horizon function | `HorizonFunction.lean`: `generator_null_iff` (:85), `horizon_iff_exists_null` (:99), `omega_unique` (:117), `isKilling_orbit`, `mpEven_eq_zero_iff` (:227) | ok |

- `mpMetric_isVacuum` has no hypothesis; `IsVacuum` is that of `Defs.lean` (Ricci from Christoffel from `fderiv`). `mpDomain` holds only
  range conditions: `y` in the chart, `r ≠ 0`, `Π ≠ μ r`, `m_i ≠ 0`. `mpMetric_isMetricOn` gives `C²` and `det ≠ 0` there, so neither division
  by zero nor the zero derivative of a nondifferentiable function makes it true. `exterior_nonempty` inhabits the domain for `n ≥ 1`.
- Structures with hypotheses (`RotData`, `IsKS`, `Pt`, `Jet`) are constructed in `mpMetric_local`, `RotData.isKS`, `RotData.pt`, `RotData.jet`.
- Target 3 is per radius. The coefficients of `orbit 1 (mpOm a (p (iR n)))` depend on `r`, so that field is not itself Killing. At a fixed radius
  `R` the constant field is Killing and is null on `r = R` iff `Π(R) = μ R`: proved from the module in `verify/Probe.lean`. `r = 0` is excluded.

## Numerical attempt to refute

`compute/sage/gravity_law/MyersPerryVacuum/verify/ricci_check.py`, output `.out`: Ricci by the formulas of `Defs.lean` from the matrix of `mpMetric`, 60 digits,
one point per case (`n = 1` outside, inside, `r < 0`; `n = 2`; `n = 3` equal, general, general inside). Largest entry 3.4e-21; a perturbed
metric gives 3.6e-3. The length formula of the generator (`n = 1, 2, 3`, on and off the horizon) and the Kerr match with `μ = 2M`, `−a` hold to 1e-60.

## Defects

1. `MyersPerryVacuum/Core.lean:387`, docstring of `RotData.isVacuum`: "every matrix of spins"; the statement needs a `RotData`, whose fields require
   `2r P Pᵀ = 2r Pᵀ P = P + Pᵀ`, `P e_o = 0` and a `ψ` with the stated derivative. `MyersPerryVacuum.lean:8` says "any matrix of spins".
2. `MyersPerryVacuum/KerrSchild.lean:8` and `:241`: vacuum "wherever the perturbation solves the linear equations of flat space"; `ricci_ks_eq_zero` assumes
   three separate equations F1, F2, F3 (sufficient, F3 quadratic in `∂k`), as its own docstring says.
3. `MyersPerryVacuum.lean:61` (`myersPerry_solution`), `HorizonFunction.lean:77` (`quad_generator`), `:84` (`generator_null_iff`): "the Killing generator" is a field with `r`-dependent
   coefficients, which is not Killing; the docstrings do not say so (the notes do).
4. `HorizonFunction.lean:172`, docstring of `orbit_degenerate_iff`: "the orbits … become null surfaces"; the statement is degeneracy of the metric on the span at a point.
5. `MyersPerryVacuum.lean:15`: "every rotating hole of the record, in every even dimension, is a solution"; the statement is on `mpDomain`, off the horizon, the axes and `r = 0`.
6. `HorizonFunction.lean:223`, `mpEven`: a restated copy of `.lake/ym_gap/YMGap/MyersPerryHecke.lean:64`; the join to that file's theorems is by reading, not in Lean.
7. The module is not imported by `Vendor.lean` (left alone on instruction).
