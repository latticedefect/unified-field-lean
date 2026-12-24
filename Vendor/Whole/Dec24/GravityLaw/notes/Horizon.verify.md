# Horizon: check of the statements

Compiled through `scripts/lean_queue.sh`: `Vendor.Whole.Dec24.GravityLaw.Horizon` "Build completed successfully (9906 jobs)"; `Axioms/Horizon.lean`
prints 40 lines, all `[propext, Classical.choice, Quot.sound]`; ten further theorems not listed there print the same.
Forbidden words outside comments: none (three hits of "partial" are docstrings).

Scratch, `compute/sage/gravity_law/Horizon/verify/`:
- `Restate.lean.txt` restates targets 1, 3, 4, 6, 7 (pullback) with the definitions written out, and
  `KerrVacuum.kerrBL = Horizon.kerrBL` by `rfl`; it compiled without error (renamed from `.lean` so the `Vendor` glob does not take it).
- `check.py` (Sage's mpmath, 40 digits; `(M, a)` = (1, -0.6), (1, 0.7), (2, 1.9), (1, 0), one latitude each): surface-gravity limit,
  area integral, gradient identity, pullback, both derivatives of the first law and Smarr agree with the closed formulas.

| Target | Verdict | Lean |
|---|---|---|
| 1 metric field | ok | `quad_kerrBL` (Basic.lean:69), every `M a p v` |
| 2 Killing | ok | `isKilling_dt`, `isKilling_dphi` (Basic.lean:189, 194), by `IsKilling` of Defs; domain nonempty (Basic.lean:130) for `0 ≤ a < M` |
| 3 generator | ok | `quad_chi_horizon`, `omega_unique`, `eventually_generator_timelike` (Generator.lean:218, 223, 230), `0 ≤ a < M` |
| 4 surface gravity | ok | `tendsto_surfaceGravity` (Generator.lean:265), `sin θ ≠ 0`, `0 ≤ a < M` |
| 5 area | ok | `area_eq_integral`, `innerArea_eq_integral` (AreaLaw.lean:65, 82) |
| 6 first law, Smarr | ok | `first_law`, `smarr` (AreaLaw.lean:168, 199), all `0 < M`, `|J| < M²` |
| 7 ingoing | ok | `pullback_kerrIn_exterior`, `horizon_gradient` (Ingoing.lean:211, 295) |

On 4: the target says every theta. On the axis the statement with `inverseMetric` is false (`radialKappaSq_axis`, Generator.lean:275:
the expression is 0, `kp² > 0`), so `sin θ ≠ 0` is the regularity condition of the chart. `horizon_gradient` covers the axis.
On 5 and 6: area is proved equal to the integral; `first_law_of_metric` and `smarr_of_metric` (Horizon.lean:70, 79) take `Ω`, `κ` from
the null and gradient conditions, and `exists_horizon_data` (Horizon.lean:87) shows the hypotheses can be met.

## Defects (none changes a verdict)

- Horizon.lean:70, 79: these hold for `J < 0` too, but the identification of `kerrIn` with Kerr (`pullback_kerrIn`, Ingoing.lean:191) is
  stated only for `0 ≤ a < M`; for negative spin no theorem here ties `kerrIn` to `kerrBL` by a change of coordinates.
- Horizon.lean:12: the docstring says no quantity except `r₊` is a closed formula; `a = J/M` (`spin`, AreaLaw.lean:98) is one too.
- Generator.lean:135: the docstring of `radialKappaSq` says its limit at a Killing horizon is the squared surface gravity, for any metric;
  the Lean proves it only for `kerrBL` at a root of `Δ`.
- Generator.lean:12: the docstring says the temperature `κ/2π` is taken from the metric; only `κ` and `Ω` are.
- Ingoing.lean:149: "ingoing coordinates are coordinates on the exterior"; the Lean says the two maps are inverse, with no smoothness.
- notes/Horizon.md: "KerrVacuum's metric was not on disk" and the next step on `eq_kerrBL_of_quad` are out of date:
  KerrVacuum/BoyerLindquist.lean:29 defines its `kerrBL` as this one.
- Vendor.lean does not import the module (only `Defs` and `OpenaiTwo` of GravityLaw).
