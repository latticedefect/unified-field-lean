# Friedmann: check of the statements

Compiled through `scripts/lean_queue.sh`: the module builds ("Build completed successfully (9939 jobs)"); `Axioms/Friedmann.lean` exits 0. It
prints 89 lines, one per theorem of the module, each `[propext, Classical.choice, Quot.sound]` (`compute/sage/gravity_law/Friedmann/verify/axioms.out`).
No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval` or `admit` in the module's files.

Closed formulas recomputed in Sage from the definitions of `Defs.lean` (`compute/sage/gravity_law/Friedmann/verify/check.sage`, `check.out`): Ricci,
scalar, Einstein tensor, both field equations with `T = (ρ+P)uu + Pg`, the constant curvature of `γ_K`, the four (anti-)de Sitter
metrics, the static values and the inversion. All agree.

| Target | Verdict | Lean |
|---|---|---|
| 1 metric and Einstein tensor | ok | `Friedmann/Curvature.lean:30` `flrw`, `:200` `ricci_flrw`, `:245` `einsteinTensor_flrw`, `:98` `flrw_isLorentzianAt` |
| 2 Einstein iff Friedmann | ok | `Friedmann/Equation.lean:135` `einstein_iff`; `:179` `einstein_iff_constraint` |
| 3a turning points | ok | `Friedmann.lean:40`, `:58` `IsUniverse.turns_iff`, `:63` `exists_turning_universe` |
| 3b static universe and the three cases | ok | `Friedmann.lean:82` `static_universe_iff`, `Friedmann/Solutions.lean:207` `exists_static_iff`; `Friedmann.lean:110, 125, 142, 167, 201` |
| 4 de Sitter, anti-de Sitter | ok | `Friedmann/Solutions.lean:256, 279, 305, 336` |
| 5a sheet swap | ok | `Friedmann/Swaps.lean:28, 70, 121` |
| 5b inversion | ok | `Friedmann/Swaps.lean:168, 178, 190`; `Friedmann.lean:225, 235` |

- The curvature is `RH.GravityLaw.ricci` / `einsteinTensor` of the metric, and the equations are `EinsteinEquation` / `IsEinstein`; nothing
  is defined by its answer. The fluid's `ρ = ρ₀/a⁴`, `P = ρ/3` are put in, as the target says.
- Not vacuous: `slab_nonempty`; `exists_universe` gives a solution through every point of the constraint with `a ≠ 0`. `a ≠ 0` and `w ≠ 0` are
  hypotheses, so no division by zero enters.
- `einstein_iff` keeps both equations, which is the target as worded. `constraint_not_sufficient` shows the second is needed for a constant `a`.
- `static_universe_iff` assumes `8πGρ₀ > 0`; `exists_static_iff` has no sign condition.
- `Bounces` and `Recollapses` (`Friedmann.lean:148, 152`) are local: the sign of `a''` at one turning point.

## Docstrings that say more than the statement

- `Friedmann/Curvature.lean:10-12`: the slices are "the space of constant curvature `K`", and for `K < 0` two copies of hyperbolic space.
  No theorem says so. The constant curvature is true (Sage).
- `Friedmann/Swaps.lean:80`: "the reflection through the bang is an isometry". The statement is an equality of component fields and needs
  `a` odd on all of `ℝ`. Then `a 0 = 0` and the metric is degenerate at the bang; and the solution of `exists_two_sheeted` is odd only on
  `(−ε, ε)`, so the theorem does not apply to it as stated.
- `Friedmann/Solutions.lean:13`: "the two-sheeted universe on which `RH.SheetSwap` acts". No statement joins `exists_two_sheeted` to
  a declaration of `RH.SheetSwap`.
- `Friedmann.lean:234`: "and this is `a'²/a⁴`" is used in the proof and is not in the statement.
