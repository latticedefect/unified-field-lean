# BianchiTwo: the bounce law of the billiard from Einstein's equations

Namespace `RH.GravityLaw.BianchiTwo`. Files: `BianchiTwo.lean` (the joined statement), `BianchiTwo/Metric.lean`,
`BianchiTwo/Christoffel.lean`, `BianchiTwo/Ricci.lean`, `BianchiTwo/Taub.lean`, `BianchiTwo/Bounce.lean`,
`Axioms/BianchiTwo.lean`; the exact computation is `compute/sage/gravity_law/BianchiTwo/ricci.py` with `ricci.out`.

The tree's scale factors are indexed from 0, so the task's `b1, b2, b3` are `b 0, b 1, b 2`; coordinates
`(t, x, y, z) = (x₀, x₁, x₂, x₃)`.

## Searched

`rg --no-ignore --hidden -i` over the whole folder for `bianchi`, `taub`, `kasner`, `dewitt`, `bkl`, `bounce` in `*.lean`, and for
`taub`, `bianchi (type) II / 2 / IX / 9`, `mixmaster`, `bkl`, `belinski` in `*.md`, `*.sage`, `*.py`, `*.tex`. The matching lines
were listed, not every matching file opened. Among the Lean matches listed, no statement gives a Bianchi II metric or a Taub
solution outside this folder. The prose and Sage matches (`intake/raw/thesis_other/`, `intake/raw/plans_2026-12-22/hartnoll_adelic/`,
`intake/raw/scratch_rescue_2026-12-24/603161973356/src_2611.41791/human.tex`) were seen as search lines only.

## Reused

- `Defs.lean`; `Calculus` (`coordPartial_*`, `ricci_of_eventuallyEq`, `inverseMetric_of_mul_eq_one`).
- `Kasner/Bianchi.lean` (`slab`, `bianchiOne`, `bianchiOne_gauge_free_iff`, `differentiableAt_deriv`).
- `DeWittWave/Geometry.lean` (`dewitt`, `dewittMetric`, `inverse_dewitt`, `dewitt_eq`).
- `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean` (`wall3`, `on3`, `reflect3`, `pairD`, `wall3_norm`).
- `Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean` (`kasner`, `kasner_sum`, `hz_bounce`) and `CMEpochs.lean` (`bkl`,
  `bkl_kasner`).

## Targets

1. **Metric and vacuum equations. Proved, no hypothesis left open.** `bianchiTwo`, `quad_bianchiTwo`,
   `bianchiTwo_isLorentzianAt`, `christoffel_bianchiTwo`, `ricci_bianchiTwo`. `bianchiTwo_isVacuum_iff`: for any `C²` lapse
   `N ≠ 0` and any open set of times. `bianchiTwo_gauge_isVacuum_iff`: with `N = e^(∑ b)`, vacuum iff `WallSystem b I`:
   `b₀'' = −½ e^(4 b₀)`, `b₁'' = b₂'' = ½ e^(4 b₀)`, `b₀'b₁' + b₁'b₂' + b₂'b₀' = ¼ e^(4 b₀)`. So `c = ½`, and
   `dewitt(b') = −½ e^(4 b₀)`. `wallSystem_iff_dewitt`: the same as `b'' = −½ e^(2 w(b)) n`, `dewitt(b') = −½ e^(2 w(b))` with
   `w = wall3 0` and `n = G⁻¹ w`.
2. **Taub. Proved.** `taub k s c v`: `b₀ = ½ log(2k / cosh(2k(t − s)))`, `b₁ = c₀ + t v₀ − b₀`, `b₂ = c₁ + t v₁ − b₀`,
   `k > 0`, `v₀ v₁ = k²`. `isVacuum_iff_taub`: on any nonempty open interval these are all the `C²` vacuum solutions of the
   gauge. `taub_isVacuum`: they are vacuum and Lorentzian on all of `ℝ⁴`. Velocities: `tendsto_deriv_taub_atBot`
   `(k, v₀ − k, v₁ − k)`, `tendsto_deriv_taub_atTop` `(−k, v₀ + k, v₁ + k)`.
3. **Bounce law. Proved.** `bounce_law`: for every vacuum solution for all times both velocities exist, are null, and
   `v₊ = reflect3 (wall3 0) v₋`. `bounce_of_tendsto`: also as `v₋ − 2 (G(v₋, n)/G(n, n)) n`. `reflect3_eq_dewitt`: for every
   wall `w`, `reflect3 w` is that reflection. `bounce_epochs`: at each end the solution approaches a straight line that is a
   vacuum Bianchi I metric.
4. **Kasner exponents. Proved.** `exponents b t i = bᵢ'/∑ b'` (never a division by zero: `sum_deriv_ne_zero`).
   `bounce_kasner`: in as `kasner u`, out as `kasner (u − 1)` with the first two exchanged, for every real `u`.
   `bounce_of_two_le`, `bounce_of_lt_two`, `bounce_bkl`: the two cases and `bkl`. `exists_bounce`: for every `u > 0` such a
   solution exists. `bkl_is_taub_transition` joins them.

## Precise points in the statements

- In target 3 the wall form `w` is a covector. The formula `v − 2 (G(v, w)/G(w, w)) w` is read with the vector `n = G⁻¹ w`
  (`normal`, equal to `(1, −1, −1)` for the curvature wall): `G(v, n) = w(v)` and `G(n, n) = pairD 3 w w = 2`. With the
  components `(2, 0, 0)` of `w` used as a vector, `G(w, w) = 0` and the formula has no meaning.
- Incoming is `t → −∞`. A solution that comes in as `kasner u`, `u > 0`, contracts: the ones of `exists_bounce` have
  `∑ b' < 0` at all times, so `t → +∞` is the direction in which the volume `e^(∑ b)` decreases.
- The solutions with `t` running over a smaller interval are covered by target 2; targets 3 and 4 are about solutions for all
  times, since they speak of both ends.

## Next step

The other two walls `wall3 1`, `wall3 2` are symmetry walls and need a metric with off-diagonal shear; the sequence of bounces
needs the three curvature walls together (the module `BianchiNine`). Nothing here states that a Bianchi IX solution follows
the iterates of `bkl`.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.BianchiTwo`: `Build completed successfully (10938 jobs).` with two linter warnings
(`unnecessarySeqFocus`, `Bounce.lean:77`, `:84`).

`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/BianchiTwo.lean`:

```
'RH.GravityLaw.BianchiTwo.quad_bianchiTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bianchiTwo_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.christoffel_bianchiTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.ricci_bianchiTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bianchiTwo_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bianchiTwo_gauge_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.wallSystem_iff_dewitt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.eq_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.taub_wallSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.wallSystem_iff_taub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.isVacuum_iff_taub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.taub_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.tendsto_deriv_taub_atBot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.tendsto_deriv_taub_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.reflect3_eq_dewitt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bounce_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bounce_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bounce_epochs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.sum_deriv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bounce_kasner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bounce_bkl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bounce_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bounce_of_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.exists_bounce' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiTwo.bkl_is_taub_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
```
