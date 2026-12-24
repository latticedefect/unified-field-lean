# BianchiNine: notes

Vacuum Bianchi IX: the mixmaster equations from the Ricci tensor, the table and its group, the approach to the singularity.
Files: `BianchiNine.lean` (joins), `BianchiNine/{Frame,Metric,Su2,Vacuum,Walls,Flow,Decay,SharpWall,Limit,Billiard,Approach,Existence,Realise,HalfPlane}.lean`,
`Axioms/BianchiNine.lean`, `scratch/BianchiNine/ricci.py` with `ricci.out`. Namespace `RH.GravityLaw.BianchiNine`.

## Searched

`rg --no-ignore --hidden -i` over the whole folder in `*.lean *.md *.sage *.py *.tex`: `bianchi|mixmaster|kasner|dewitt|BKL|ringstr`, and
`bianchi.?(ix|nine|9)|mixmaster|ringstr`. The listings were cut at 120 file names and 70 lines. In what was listed, the second pattern matched prose (the
thesis's chapter 4, the Hartnoll and De Clerck papers, `NEEDS.md`, `READ_BILLIARD.md`), Mathlib's `RingStructure` and one Sage comment; no Lean statement of the
Bianchi IX metric or of its equations was among the matches. The files opened are those under "Reused".

## Reused

- `Defs.lean`, `Calculus/Partial.lean`, `Calculus/Curvature.lean` (`ricci_of_eventuallyEq`, `coordPartial_*`).
- `DeWittWave/Geometry.lean`: `dewitt`, `dewittMetric`, `inverse_dewitt`, `nappe`, `sOf`, `xOf`, `yOf`, `betaVec_unpolar`, `betaVec_mem_chamber`.
- `Kasner/Bianchi.lean` (`differentiableAt_deriv`), `TwoDim/Geodesic.lean` (`halfPlane`, `toCoord`, `isGeodesic_halfPlane_iff`, `quad_halfPlane`),
  `BianchiTwo/Bounce.lean`, `BianchiTwo/Taub.lean` (`taub_isVacuum`, `tendsto_deriv_taub_atTop`, `_atBot`).
- `Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean` (`W`, `tile`, `isFundamentalDomain_tile`, `eq_one_of_mem_tile`),
  `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean` (`reflect3`, `wall3`, `betaVec`, `reflect_curv`),
  `Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean` (`β₁ β₂ β₃`, `reflect_half`, `reflect_unit`).

## Targets

| # | Lean | status |
|---|---|---|
| 1 | `bianchiNine`, `quad_bianchiNine`, `bianchiNine_isLorentzianAt`; the forms: `maurerCartan`, `euler_mem`, `euler_maurerCartan`, `euler_left`; `ricci_bianchiNine`; `bianchiNine_isVacuum_iff` (every lapse), `bianchiNine_gauge_isVacuum_iff` (`N = e^(∑ b)`); `wallForce_eq` | proved, no hypothesis |
| 2 | `table_of_bianchiNine`, from `wallPot_tendsto_zero`, `wallPot_tendsto_atTop`, `curvWall_relabel`, `beta_wallRefl`, `closure_eq_W`, `exists_unique_relabel`; `isVacuum_relabel` | proved, no hypothesis |
| 3 | `approach` (limits along every sequence of times), `every_start`, `bounce_is_bianchiTwo`; the parts: `Flow.lu_decay`, `Flow.scale_bound`, `Rescaled.isBilliard`, `Rescaled.inside`, `Rescaled.speed`, `IsBilliard.plane_free`, `IsBilliard.plane_bounce`, `exists_vacuum` | proved as a statement on limits, no named Prop; the generic statement is not closed (below) |

## Target 1: signs and constants

Coordinates `(t, θ, φ, ψ)`, `σ¹ = cos ψ dθ + sin ψ sin θ dφ`, `σ² = −sin ψ dθ + cos ψ sin θ dφ`, `σ³ = dψ + cos θ dφ`, so `dσ¹ = −σ² ∧ σ³` and cyclic. The chart is
`eulerSlab I`: `t ∈ I`, `sin θ ≠ 0` (`mem_eulerSlab`: not empty). `b` is `C²` on the open set `I`. In the gauge `N = e^(∑ b)`:

- `bᵢ'' = ½((e^(2 bⱼ) − e^(2 b_k))² − e^(4 bᵢ))`, which is `−½ ∑ⱼ G^{ij} ∂ⱼV`, `G` the DeWitt metric;
- `dewitt(b') + V = 0`, `V = ½ ∑ e^(4 bᵢ) − ∑_{i<j} e^(2(bᵢ + bⱼ))`, the potential of the target.

For a general lapse the right sides carry `N²/e^(2 ∑ b)`, and `bⱼ'(∑ b' − N'/N)` is added to `bⱼ''`. `scratch/BianchiNine/ricci.py` compares the Ricci tensor from the
definitions with these components at one point, for explicit `N`, `bᵢ`, to 40 digits; as printed:

```
frame Ricci minus ricFrame, largest entry: 1.15e-41
ricFrame: [-0.48869236, 0.24689635, 1.3391771, 0.13659477]
```

## Target 2: the sign of `b`

`b = −β`: the scale factors are `e^(−βᵢ)`, and the singularity is `s → ∞`. Then `e^(4 bᵢ) = e^(−2 w(β))` with `w = 2βᵢ` (`curvWall i`), and `curvWall 0` is `wall3 0`. The region
free of the potential is the ideal triangle `0, 1, ∞` (`bigTable`); off the lines `βᵢ = βⱼ` exactly one element of the group of `z ↦ 1 − z̄`, `z ↦ 1/z̄` carries a point of it into the tile.

## Target 3: what is proved, and where it stops

Changes to the target as written:
- Time and length are rescaled. The solution is seen from a time `T` in units `P = ∑ b'(T)` of velocity and `len = ∑(−bᵢ(T) + ½ log P)` of length: `rescale`.
  Without a rescaling the walls are soft and each bounce takes a positive time, so the sharp law holds in a limit.
- The point of the half-plane is the one of `−b + ½ log P`, not of `−b`. `b(t) ↦ b(kt) + ½ log k` carries solutions to solutions, and `e^(2 bᵢ)/P` is what does not depend on it.
  That the two points have the same limits is not proved.
- `approach` asks that the volume grow at one time (`0 < ∑ b'(t₁)`); it then grew at all earlier times (`expanding_before`). The case `∑ b' ≤ 0` at all times is not treated.

`approach`: along every `T n → −∞` a subsequence converges, uniformly on bounded intervals, to a billiard: null straight lines where all `Bᵢ > 0`, and at `Bᵢ = 0` with the other two
positive the velocity goes to `reflect3 (curvWall i) v`. The reflection is derived: `B₀ + B₁`, `B₀ + B₂` are affine across the wall, the constraint fixes `(B₀')²`, and `B₀ ≥ 0`.
`B ≥ 0` is `Flow.scale_bound`, which uses `Flow.lu_decay` (the product of the three normalised scale factors decays like a power of the volume).
If `dewitt (B 0) < 0`, the limit is a `PlaneBilliard`: geodesics of `(dx² + dy²)/y²` of unit speed in `log s`, reflected by `wallRefl i`.

Not vacuous: `exists_vacuum` gives a solution through every initial datum with `∑ v > 0`, for all `t < 0`; `every_start` gives, for every point of the big table and every null direction, a
sequence of vacuum metrics (one metric for each `n`) whose limit is a `PlaneBilliard` starting there.

Not closed: for one solution, that some sequence `T n → −∞` has its limit inside the cone, i.e. for `b` as in `approach`,

```
∃ T : ℕ → ℝ, Tendsto T atTop atBot ∧ ∃ κ > 0, ∀ n,
  dewitt (fun i => rescale b (fun i => deriv (b i)) (T n) i 0) ≤ -κ
```

It is not a hypothesis of any theorem here: `approach` has the condition on its limit, `dewitt (fun i => B i 0) < 0`. It needs an assumption on `b`: for two equal scale factors (Taub) the
limits are expected at the corner `(0, 0, 1)`, where the condition fails (not proved here). Ringström's theorem for generic solutions (attraction to the
Bianchi I and II solutions) is neither used nor proved. Limits that start on the cone are billiards in the sense of `IsBilliard`, which says nothing where two walls meet.

## Build

`check.sh Vendor.Whole.Dec24.GravityLaw.BianchiNine`: `Build completed successfully (10961 jobs).`
`check.sh …/Axioms/BianchiNine.lean`, exit 0:

```
'RH.GravityLaw.BianchiNine.christoffel_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.christoffel_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.ricci_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.quad_bianchiNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.bianchiNine_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.maurerCartan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.euler_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.euler_maurerCartan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.euler_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.ricci_bianchiNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.wallForce_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.bianchiNine_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.bianchiNine_gauge_isVacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.isVacuum_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.reflect_curvWall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.wallPot_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.wallPot_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.beta_wallRefl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.beta_halfRefl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.beta_unitRefl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.closure_eq_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.exists_unique_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.relabel_bigTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.table_of_bianchiNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.velocity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.sumB_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.lu_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.scale_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.expanding_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.affine_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.wall_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.wall_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Rescaled.isBilliard' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Rescaled.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Rescaled.speed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.len_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.flow_approach' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.line_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.IsBilliard.segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.IsBilliard.plane_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.IsBilliard.plane_bounce' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.bounce_is_bianchiTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.exists_mixmaster' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.exists_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.realise' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.approach' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.every_start' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Next step

The statement above for solutions with three different scale factors, through the eras of the record's `bkl`.
