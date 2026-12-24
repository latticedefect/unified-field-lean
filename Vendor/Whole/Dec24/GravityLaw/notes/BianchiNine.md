# BianchiNine: notes

Vacuum Bianchi IX: the mixmaster equations from the Ricci tensor, the table and its group, the approach to the singularity.
Files: `BianchiNine.lean` (joins), `BianchiNine/{Frame,Metric,Su2,Vacuum,Walls,Flow,Decay,Slow,SharpWall,Limit,Billiard,Approach,Existence,Realise,HalfPlane,Cusp,VolTime,Cone,Equal,Attractor}.lean`,
`Axioms/BianchiNine.lean`, `compute/sage/gravity_law/BianchiNine/{ricci,recollapse}.py` with their `.out`. Namespace `RH.GravityLaw.BianchiNine`.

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
| 1 | `bianchiNine`, `quad_bianchiNine`, `bianchiNine_isLorentzianAt`; the forms: `maurerCartan`, `euler_mem`, `euler_maurerCartan`, `euler_left`; `ricci_bianchiNine`; `bianchiNine_isVacuum_iff` (every lapse), `bianchiNine_gauge_isVacuum_iff` (`N = e^(∑ b)`); `wallForce_eq` | proved, no named Prop |
| 2 | `table_of_bianchiNine`; `configuration_space` (from `foldPt_mem`, `foldPt_eq_iff`, `foldPt_surj`, `isVacuum_relabel`) | proved, no named Prop |
| 3 | `singular_iff_expanding`, `approach`, `approach_inside_iff`, `approach_equal`, `exists_unequal`; `bounce_is_bianchiTwo`; `every_start` | corrected (below) and proved, no named Prop |
| 3, Ringström | `attractor` (`Flow.attractor`) | proved, no named Prop; hypotheses: the volume grows at one time, no two scale factors are equal |
| 3, the other case | `Recollapse` (a `def … : Prop`), `singular_of_recollapse` | not closed: the exact statement is below. No theorem of target 3 uses it |

## Target 1: signs and constants

Coordinates `(t, θ, φ, ψ)`, `σ¹ = cos ψ dθ + sin ψ sin θ dφ`, `σ² = −sin ψ dθ + cos ψ sin θ dφ`, `σ³ = dψ + cos θ dφ`, so `dσ¹ = −σ² ∧ σ³` and cyclic. The chart is
`eulerSlab I`: `t ∈ I`, `sin θ ≠ 0` (`mem_eulerSlab`: not empty). `b` is `C²` on the open set `I`. In the gauge `N = e^(∑ b)`:

- `bᵢ'' = ½((e^(2 bⱼ) − e^(2 b_k))² − e^(4 bᵢ))`, which is `−½ ∑ⱼ G^{ij} ∂ⱼV`, `G` the DeWitt metric;
- `dewitt(b') + V = 0`, `V = ½ ∑ e^(4 bᵢ) − ∑_{i<j} e^(2(bᵢ + bⱼ))`, the potential of the target.

For a general lapse the right sides carry `N²/e^(2 ∑ b)`, and `bⱼ'(∑ b' − N'/N)` is added to `bⱼ''`. `compute/sage/gravity_law/BianchiNine/ricci.py` compares the Ricci tensor from the
definitions with these components at one point, for explicit `N`, `bᵢ`, to 40 digits; as printed:

```
frame Ricci minus ricFrame, largest entry: 1.15e-41
ricFrame: [-0.48869236, 0.24689635, 1.3391771, 0.13659477]
```

## Target 2: the sign of `b`

`b = −β`: the scale factors are `e^(−βᵢ)`, and the singularity is `s → ∞`. Then `e^(4 bᵢ) = e^(−2 w(β))` with `w = 2βᵢ` (`curvWall i`), and `curvWall 0` is `wall3 0`. The region
free of the potential is the ideal triangle `0, 1, ∞` (`bigTable`); off the lines `βᵢ = βⱼ` exactly one element of the group of `z ↦ 1 − z̄`, `z ↦ 1/z̄` carries a point of it into the tile.
`configuration_space` includes the lines: `foldPt (−b)` (the scale factors in increasing order) is in `closedTile` (`0 ≤ x ≤ ½`, `x² + y² ≥ 1`), every point of it occurs, and
`foldPt (−b) = foldPt (−b')` exactly when `−b' = c (−b) ∘ σ`, `c > 0`.

## Target 3

Changes to the target as written:
- **The limit.** "Follows the billiard" is a statement about limits. In volume time `s = −∑ b` the solution is `−b/ℓ` as a function of `l = s/ℓ`, so `∑ X = l`: the limit cannot stop.
  Along every `ℓ n → ∞` a subsequence converges, uniformly on every `[a, A]`, and every limit is a `ConeBilliard`. The points are those of `−b` itself; the earlier shift `½ log P`
  is `o(|∑ b|)` (`Flow.log_expan_small`).
- **"The singularity as `t → −∞`"** is the hypothesis `0 < ∑ b'(t₁)` at one time; `singular_iff_expanding`: it holds exactly when the volume tends to `0`.
- **"Follows … geodesics, reflected at each wall"**: with the axes ordered, the point of the limit is `g(γ(log s))`, `g ∈ RH.BilliardBound.W`, with *one* unit-speed geodesic `γ` for all `l ≥ l₁`
  (`ConeBilliard.tile_geodesic`). `ConeBilliard.unfold` is the same for one null line in the cone. This holds from a time `l₁` at which the limit is inside the cone; if it is not inside at `l₁`,
  it was `l eₖ`, a corner (cusp) of the table, for all `l ≤ l₁` (`ConeBilliard.corner`). At a cusp there is no point `(x, y)`.
- **Which solutions.** `approach_inside_iff`: a limit inside the cone at `l = 1` exists exactly when no two scale factors are equal. With two equal ones every limit is a cusp for all `l`
  (`approach_equal`). `exists_unequal`: solutions with no two equal exist, so the statements are not empty. For such a solution some sequences `ℓ n` can still have a limit that starts at a cusp.

How the proofs go:
- `Flow.log_drop`: one axis is always far from its wall, so `A = P − bₖ'` is almost constant, `V ≤ 2PA − (3/2)A²`, and `P ≥ (3/8)A`; `P` cannot fall by a power `e^(−ε|S|)`.
- `Flow.cusp_equal`: at a cusp `b₀' + b₁' = O(e^((3/2)S))`; by the constraint `½(b₀' − b₁')² + ½(e^(2b₀) − e^(2b₁))² → 0`, while its logarithm has bounded variation: it is `0`.
- `Flow.episode`: `log(n₀n₁) − ½ tanh(b₀ − b₁)(b₀' − b₁')/P` rises by at most a constant during a whole stay near a cusp; at its later end the solution is inside the cone, where `nᵢnⱼ` is
  exponentially small in `|S|`. This gives `attractor`.

`every_start` is about sequences of metrics (one for each `n`, times `T n < 0`); its docstring says so now.

Not closed, the exact statement:

```
def Recollapse : Prop :=
  ∀ (b : Fin 3 → ℝ → ℝ) (t₀ : ℝ), (∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀)) → IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀)) →
    ∃ t₁ < t₀, 0 < ∑ i, deriv (b i) t₁
```

It would remove the hypothesis `0 < ∑ b'(t₁)`: a volume that never grows on `t < t₀` is an expansion without end toward `t → −∞`, and such a solution has no singularity of zero volume there.
The literature's statement is Lin and Wald's recollapse theorem for Bianchi IX (Phys. Rev. D 40, 1989; cited from memory, not looked up). Quick test (`compute/sage/gravity_law/BianchiNine/recollapse.py`: 300 random expanding
data; then one solution toward the singularity, to compare with `attractor`), as printed:

```
expanding data: 300; expansion reached 0 in 300; largest time 75.7
t = -0: n0n1 = 5.365e-02, n1n2 = 9.826e-04, n2n0 = 7.260e-03, constraint -2.2e-17
t = -10: n0n1 = 1.936e-09, n1n2 = 2.802e-06, n2n0 = 2.818e-07, constraint 1.1e-10
t = -100: n0n1 = 6.781e-11, n1n2 = 3.321e-37, n2n0 = 1.031e-39, constraint 3.3e-10
t = -1000: n0n1 = 2.739e-28, n1n2 = 2.116e-143, n2n0 = 6.703e-126, constraint 4.8e-09
t = -3000: n0n1 = 9.809e-69, n1n2 = 1.705e-163, n2n0 = 3.694e-175, constraint 4.1e-08
```

## What the checker found, and what was done

| defect | repair |
|---|---|
| the half-plane part is conditional and no single solution meets the condition | `approach_inside_iff`, `exists_unequal` |
| `IsBilliard` allows any path at the corner and a path at rest | `ConeBilliard`: `∑ X = l`, `∑ v = 1`; at a corner the path is `l eₖ` |
| `0 < ∑ b'(t₁)` neither treated nor excluded | `singular_iff_expanding`; the exclusion of the other case is `Recollapse`, not closed |
| the point is that of `−b + ½ log ∑ b'` | the limit is that of `−b`; `Flow.log_expan_small` |
| the billiard is not folded into the tile | `foldPt_mem`, `ConeBilliard.tile_geodesic`, in `approach` |
| Ringström's theorem not stated | `attractor` |
| docstrings of `BianchiNine`, `Approach`, `Realise`, `Existence`, `Walls`, `Limit` | rewritten to what the Lean says |
| target 2 contains neither `b` nor the metric, and nothing on the symmetry lines | `configuration_space` |

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.BianchiNine`: `Build completed successfully (10967 jobs).`
`scripts/lean_queue.sh …/Axioms/BianchiNine.lean`, exit 0:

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
'RH.GravityLaw.BianchiNine.Flow.log_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.log_expan_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.equal_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.cusp_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.off_cusp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.restart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.exists_blow_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Rescaled.speed_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.limit_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.coneBilliard' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.ConeBilliard.corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.ConeBilliard.unfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.ConeBilliard.geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.foldPt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.ConeBilliard.tile_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.equal_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.equal_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.foldPt_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.foldPt_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.pair_ineq_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.episode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.Flow.attractor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.configuration_space' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.singular_iff_expanding' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.approach_inside_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.approach_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.attractor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.exists_unequal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.BianchiNine.singular_of_recollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Next step

`Recollapse`. In the direction of growing volume, with `x₂` the smallest of `xᵢ = e^(2bᵢ)`: `(b₀ + b₁)'' = −x₂(x₀ + x₁ − x₂) < 0`, and `b₂'' = ½(x₀ − x₁)² − ½x₂²` makes `x₂` grow; to be shown is that
`b₀' + b₁'` becomes negative and then `∑ b'` vanishes, also when the order of the `xᵢ` changes.
