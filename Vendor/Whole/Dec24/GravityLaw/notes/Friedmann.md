# Friedmann: notes

Files: `Friedmann.lean` (the joins to `RH.SheetSwap`), `Friedmann/Curvature.lean` (the metric, Ricci and Einstein tensors),
`Friedmann/Equation.lean` (the radiation fluid, Einstein's equations as the Friedmann equations), `Friedmann/Swaps.lean`
(`a ↦ −a`, `η ↦ −η`, `a ↦ 1/a`), `Friedmann/Solutions.lean` (existence, static universe, de Sitter, anti-de Sitter),
`Axioms/Friedmann.lean`. Namespace `RH.GravityLaw.Friedmann`. 89 theorems, no hypothesis left as a named `Prop`.

## Chart and conventions

- `flrw a K = a(η)² diag(−1, 1/w², 1/w², 1/w²)`, `w = 1 + K(x² + y² + z²)/4` (`chart`): the stereographic chart of the space of
  constant curvature `K`. `slab I K = {p | p 0 ∈ I ∧ w p ≠ 0}`, nonempty for nonempty `I` (`slab_nonempty`). For `K < 0` this
  is the ball and its exterior. `a` may be negative; `a ≠ 0` is required.
- `IsScale a I`: `I` open, `a` is `C²` on `I`, nowhere zero there.
- `radiation a K ρ₀`: `(ρ + P) u u + P g`, `ρ = ρ₀/a⁴`, `P = ρ/3`, `u = −|a| dη`, proved to be the unit normal (`normal_unit`).
- `IsUniverse Λ K G ρ₀ a I`: `IsScale` and `EinsteinEquation` with coupling `8πG`. `radConst G ρ₀ = 8πGρ₀`.

## Searched

`rg --no-ignore --hidden -i` over the whole folder:
- `friedmann|flrw|robertson.?walker|de.?sitter|einstein.?static|boyle.{0,12}turok|conformal time|SheetSwap` in
  `*.lean *.md *.sage *.py *.tex`. The list of matches was cut at about 230 lines and read as a list; not every file was opened.
- `scale.?factor|constant.?curvature|stereographic|lapse` in `*.lean *.sage *.py`: first 60 file names only; none opened.

Opened: `Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean`, the header of `FriedmannBilliard.lean` there, the `Calculus`
files, and the matching lines of `intake/raw/plans_2026-12-24/quantum_gravity_needs/READ_BILLIARD.md`, which records that no
scale factor `a(η)`, no `ȧ` and no differential equation occurs in a statement of those files.

## Reused

- `Calculus/Partial.lean`, `Calculus/Curvature.lean`, `Calculus/Diagonal.lean`: `ricci_diagExp`, `ricci_congr`,
  `isLorentzianAt_diagExp`, `inverseMetric_diagonal_apply`, the rules for `coordPartial`.
- `Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean`: `turning`, `turning_kerr`, `duality`, `close_to_flat_iff`,
  `einstein_static_iff`, `far_from_flat_iff` (with `RH.HeckeHoles.kerrDelta`).
- Mathlib's Picard–Lindelöf and ODE uniqueness (`Mathlib/Analysis/ODE/ExistUnique.lean`).

## Targets

| # | Lean | status |
|---|---|---|
| 1 | `flrw`, `flrw_isLorentzianAt`, `ricci_flrw`, `scalarCurvature_flrw`, `einsteinTensor_flrw` | proved, no hypothesis |
| 2 | `einstein_iff`; `second_of_constraint`, `second_of_constraint_closure`, `einstein_iff_constraint`, `constraint_conserved`, `constraint_not_sufficient` | corrected (below), proved, no hypothesis |
| 3 | `einstein_iff_turning`, `IsUniverse.turns_iff`, `IsUniverse.turns_iff_horizon`, `exists_turning_universe`; `static_universe_iff`, `exists_static_iff`, `static_value`, `static_universe_iff_extremal`; `close_to_flat_universe_iff` (`_no_horizon`), `far_from_flat_universe_iff` (`_two_horizons`) | proved, no hypothesis |
| 4 | `isEinstein_iff`; `deSitter_flat_isEinstein`, `deSitter_closed_isEinstein` (constant `3H²`); `antiDeSitter_isEinstein`, `adsHalfSpace_isEinstein` (constant `−3H²`) | proved, no hypothesis |
| 5 | `flrw_neg`, `einstein_neg_iff`, `pullback_reversal`, `einstein_reverse_iff`, `einstein_sheetSwap_iff`, `exists_two_sheeted`; `einstein_inversion_iff`, `einstein_inversion_newton_iff`, `einstein_inversion_same_iff`, `IsUniverse.duality` | proved, no hypothesis |

What the results say:

- 2. `G₀₀ = 3(a'² + K a²)/a²`, `G_ij = −(2 a a'' − a'² + K a²)/(a² w²) δ_ij`. Einstein's equations are
  `a'² = (Λa⁴ − 3Ka² + 8πGρ₀)/3` together with `a'' = (2Λa³ − 3Ka)/3`.
- 3. `a'² = turning Λ K r (a²)/3`. For `Λ, K > 0` (and `r > 0` in the last two): `(3K)² < 4Λr` iff no solution has `a' = 0`
  anywhere; `(3K)² = 4Λr` iff a constant solution exists; `4Λr < (3K)²` iff a bouncing solution exists, and iff a
  recollapsing one does. For any signs, `exists_static_iff`: a constant solution exists iff `(3K)² = 4Λr` and `ΛK > 0`, or all
  three of `Λ, K, r` vanish.
- 5. `a ↦ −a` leaves the metric unchanged. `a(η) ↦ −a(−η)` maps solutions to solutions with the same parameters.
  `a ↦ 1/a` maps solutions with `(Λ, K, r)` to solutions with `(r, K, Λ)`. It solves the same equations as `a` only if `Λ = r` or
  `a⁴ = 1` throughout. For `r > 0` there is an odd `C²` solution of the Friedmann equations through `a = 0`, and its metric
  solves Einstein's equations on each side of `η = 0`; at `η = 0` the metric is degenerate and nothing is claimed there.

## Corrections

- Target 2, "the second-order equation that follows from it". It follows wherever `a' ≠ 0`, and on the closure of those times. For a
  constant `a` it does not: `constraint_not_sufficient` (`Λ = K = 1`, `8πGρ₀ = 2`, `a = 1`) satisfies the constraint and not
  Einstein's equations. So `einstein_iff` keeps both equations, and `einstein_iff_constraint` drops the second one under
  the condition that the times with `a' ≠ 0` are dense in `I`.
- Target 5, `A ↦ 1/A`: a map of solutions only with `Λ` and `r` exchanged.

## Scope

- `exists_universe`, `exists_turning_universe` and `exists_two_sheeted` give solutions on some interval `(−ε, ε)`, not maximal ones.
- The three-metric is called constant-curvature from its form; its own Riemann tensor is not computed separately.

## Build

`sh Vendor/Whole/Dec24/GravityLaw/check.sh Vendor.Whole.Dec24.GravityLaw.Friedmann`:

    ✔ [9938/9939] Built Vendor.Whole.Dec24.GravityLaw.Friedmann.Solutions (5.6s)
    ✔ [9939/9939] Built Vendor.Whole.Dec24.GravityLaw.Friedmann (9.4s)
    Build completed successfully (9939 jobs).

`sh scripts/forbidden-scan.sh`: `forbidden-scan: clean`.

## Next step

Continue the odd solution of `exists_two_sheeted` to its maximal interval and identify it with `sn` of modulus `m = A₁/A₂`
(`RH.SheetSwap.turok_eq6`), so that the curves of `curves_isogenous` are the time tori of solutions of Einstein's equations.

## Axioms

    'RH.GravityLaw.Friedmann.slab_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.slab_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.contDiff_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.coordPartial_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.sgn_or' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.exp_two_log' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.flrw_eq_diagExp' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.eventually_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.flrw_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.flrw_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.contDiffAt_expo' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.deriv_log_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.coordPartial_expo' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.coordPartial_coordPartial_expo' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.ratio_expo' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.ricci_flrw' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.inverseMetric_flrw' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.flrw_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.scalarCurvature_flrw' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einsteinTensor_flrw' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.normal_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.radiation_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsScale.at' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.contDiffAt_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.contDiffAt_deriv_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.hasDerivAt_constraint' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.second_of_constraint' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.second_of_constraint_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_iff_constraint' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.constraint_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.isEinstein_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.flrw_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.radiation_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.reversal_reversal' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.jacobian_reversal' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.pullback_reversal' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.pullback_reversal_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.deriv_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.deriv_deriv_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsScale.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsScale.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.constraint_reverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.secondOrder_reverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_reverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_sheetSwap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsScale.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.hasDerivAt_inv_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.deriv_deriv_inv_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.friedmann_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_inversion_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_inversion_newton_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_inversion_same_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.isUniverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsScale.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.contDiff_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.of_integralCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.exists_universe' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.exists_two_sheeted' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.isScale_const' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.static_einstein_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.constraint_not_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.exists_static_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.friedmann_of_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.deSitter_flat_isEinstein' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.deSitter_closed_isEinstein' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.antiDeSitter_isEinstein' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.adsHalfSpace_isEinstein' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.constraint_iff_turning' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.einstein_iff_turning' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsUniverse.deriv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsUniverse.deriv_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsUniverse.turns_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.exists_turning_universe' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.static_universe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.static_value' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.static_universe_iff_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.turning_root' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.close_to_flat_universe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.close_to_flat_universe_iff_no_horizon' depends on axioms: [propext,
     Classical.choice,
     Quot.sound]
    'RH.GravityLaw.Friedmann.disc_pos_of_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.far_from_flat_universe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.far_from_flat_universe_iff_two_horizons' depends on axioms: [propext,
     Classical.choice,
     Quot.sound]
    'RH.GravityLaw.Friedmann.IsUniverse.turns_iff_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsUniverse.sheetSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsUniverse.inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.GravityLaw.Friedmann.IsUniverse.duality' depends on axioms: [propext, Classical.choice, Quot.sound]
