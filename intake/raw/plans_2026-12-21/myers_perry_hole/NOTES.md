# myers_perry_hole: the black hole behind the ladder's horizon functions

Tom, 2026-12-21: "look at the thesis final chapter 4 and look at the the rh-lean and see if you can unconditionally prove
blacholees", then "its myers peryy and goes z to e8 to higher dimensionn with hammond and golay codes", then "The singularity", then "Yes, try it" (E8 inside the spacetime), "i thinnk holomoy iss involved in
higger dimension", "1/4 turn = 1/2 step.. ergopsphere heck frequncies".

## What was missing

Thesis chapter 4 (`intake/raw/thesis_other/04_substrate/chapter.md`) takes as its cell the extremal Myers–Perry black hole in
`d = 8` with three equal spins (§4.1.1–4.1.4). For the vacuum equation it cites the literature: "Receipt `04` invokes this
fact; it does not evaluate the Ricci tensor" (§4.1.4). In the tree every "hole" was a horizon polynomial: `RH.RungHoles.mp8`,
`RH.KerrComplexTime` (`Δ`), `YangMills.KerrOrbits.kerrHorizon`, `RH.HeckeHoles`, `mp5`. No file had a metric, Einstein's
equation or an event horizon (searched: Christoffel, Ricci, Lorentzian, event horizon, Myers).

## What is proved, with no hypotheses

`Vendor/Whole/Dec21/MyersPerryHole/`, namespaces `RH.MPHole` and `RH.LatticeTurn`, 348 theorems and 110 definitions, standard axioms
(`Axioms.lean`, output `axioms.out`).

| Module | Theorems | What it states |
|---|---|---|
| `Calculus` | 24 | partial derivatives on `ℝ^ι` |
| `Spacetime` | 0 | definitions: `christoffel`, `riemann`, `ricci`, `IsLorentzian`, `FutureCurve`, `blackHoleRegion`, `IsVacuumBlackHole` |
| `KerrSchildAlgebra`, `KerrSchild`, `KerrSchildRicci` | 3, 10, 20 | `ricci_kerrSchild`: `η + H k k` is Ricci-flat under seven flat-space equations, any dimension |
| `Oblate`, `NullField` | 32, 18 | the oblate radius `r` and the null field `k` of the equal-spin metric |
| `Vacuum` | 14 | `mp_ricci`: Ricci tensor `0` in every `d = 2m + 4`, every mass and spin |
| `OneWay` | 12 | `trapped`: a future-directed causal curve from `r ≤ r₊` stays at `r ≤ r₊` |
| `Outgoing` | 12 | `escapes`: from `r > r₊` an explicit light ray reaches every larger radius |
| `BlackHole` | 28 | `region_eq`, `horizon_eq`, `mp_isVacuumBlackHole`, `blackHole_iff`, `golden_iff` |
| `Rungs` | 17 | Kerr, Schwarzschild, the cell, the code rungs |
| `RaiseAlgebra`, `RiemannAlgebra` | 19, 25 | raising four indices with `η − H k k`; the Riemann tensor of `η + H k k` at a point as finite sums |
| `KretschmannFlat`, `Kretschmann` | 7, 32 | `kretschmann_kerrSchild`: `R_{abcd} R^{abcd} = T(T(H · D D H))`, `D = k·∂`, `T f = D f + (∂·k) f`, any dimension |
| `Singularity` | 23 | `kretschmann_equator`, `ends_in_singularity`, `infall_in_hole`, `naked` |
| `SingularRungs` | 7 | `kerr_kretschmann`, `schwarzschild_singularity`, `cell_singularity`, `codeHole_singularity` |
| `LatticeTurn` | 14 | the quarter turns `J` of the code lattices: `keeps_iff`, `step_angle`, `ham_turn`, `hamPow_turn`, `d16_turn`, `golay_turn` |
| `LightLoop` | 12 | `turn_isometry`, `light_loop`, `exists_turning` |
| `LatticeHole` | 19 | `no_E8_in_eight`, `LatticeInHole` on each code, `e8_in_hole`, `loop_lattice`, `loop_step`, `ergo_prime` |

* **The definition.** `IsVacuumBlackHole g U`: `U ⊂ ℝ^d` open and containing everything far from the axis of time; `g` smooth,
  Lorentzian, Ricci-flat, tending to Minkowski's metric; every causal vector moves in `t`; the black-hole region (points whose
  causal future stays within a bounded distance) and its complement both non-empty.
* **The theorem.** `blackHole_iff`: for `μ, a > 0`, in every dimension `d = 2m + 4`, the equal-spin Myers–Perry spacetime is a
  vacuum black hole exactly when `μ ≥ muExt m a = (r₀² + a²)^{m+1}/r₀`, `r₀ = a/√(d − 3)`. Its region is `{r ≤ r₊}` and its event
  horizon `{r = r₊}`, `r₊` the largest zero of `(r² + a²)^{m+1} − μ r`. Below that mass the region is empty.
* **The cell** (`cell_isVacuumBlackHole`): `d = 8`, `a = √5 r₀`, `μ = 216 r₀⁵`, region `{r ≤ r₀}`, `r₀/a = 1/(φ + φ⁻¹)`; among
  even `d` that ratio occurs only at `d = 8` (`golden_iff`). Its horizon function is `RH.RungHoles.mp8`.
* **Kerr** (`kerr_isVacuumBlackHole`): `0 ≤ a ≤ M`, region `{r ≤ RH.KerrComplexTime.rp M a}`; Schwarzschild at `a = 0`.
* **The ladder.** `D = 1, 2` (ℤ, ℤ[i]) have no rotation plane (`ladder_start`); `D = 4` is Kerr; `hamming_rung` (Hamming code,
  E8 lattice, `n = 8`, 3 planes), `hamPow_rung` (every `n = 8k`, `4k − 1` planes), `d16_rung` (16, 7 planes), `golay_rung`
  (Golay code, 24, 11 planes). `rung_ratio`: `r₊/a = 1/√(8k − 3)` on rung `8k`, golden only at E8.

## How the vacuum equation is proved

With `P = r² + a²`, `c = z/r`, `S = r² + a²c²`, `ψ = μ/(P^m S)`, `H = rψ`: `k` is null and geodesic,
`2r Σ ε ∂_α k_μ ∂_α k_ν = ∂_μ k_ν + ∂_ν k_μ`, `□H = 0`, `2∂H·∂k_μ + H□k_μ = ∂_μψ`, `k·∂H + H ∂·k = ψ`, `k·∂ψ + ψ ∂·k = 0`.
Quick test before the Lean: `scratch/ks_check.py` (finite differences, `d = 4, 6, 8, 10`, residuals `10⁻⁶` or below).

## The singularity

`EndsInSingularity g U p`: a future-directed light ray from `p`, a geodesic with affine parameter `s`, stays in the spacetime for
`0 ≤ s < S` with `S` finite, and the Kretschmann scalar `R_{abcd} R^{abcd}` tends to `+∞` along it as `s → S`.

* `ends_in_singularity`: in every `d = 2m + 4`, for every `μ ≠ 0` and every spin, the infalling light ray from each point of the
  plane `z = 0` ends in a singularity, at `S = r(p)`. With `a = 0` this holds from every point.
* `mp_kretschmann`: the scalar is `ψ · D D (r · D D H)`. Where `a z = 0` it is `μ² q(y)/((r² + a²)^{2m} r⁶)`, `y = r²/(r² + a²)`, `q`
  a polynomial of degree at most 4 with `q(0) = 12` (`kretschmann_equator`, `q4_zero`). Against the textbooks: `48 M²/r⁶` for
  Schwarzschild everywhere and for Kerr's equator (`schwarzschild_kretschmann`, `kerr_kretschmann`); at `a = 0`,
  `q(1) = (d − 1)(d − 2)²(d − 3)` (`q4_one`), Tangherlini's value.
* `infall_in_hole`: from `s = r(p) − r₊` on the ray is in the black-hole region; `cell_singularity`, `codeHole_singularity`: on
  the cell and on every code rung a ray starts outside the horizon, enters, and ends in the singularity.
* `naked`: below the extremal mass there is no black-hole region and the same rays still end in the singularity.

How: the part of the curvature linear in `H k k` carries the whole scalar (`kret_eq`) and is divergence-free, so its square is a
double divergence, `∂_q ∂_r (H (D D H) k_q k_r)`. Quick test before the Lean: `scratch/kretschmann_check.py` (curvature from the
metric by finite differences against the formula; `d = 4, 6, 8`; relative error `6·10⁻⁶` or below).

## E8 inside the spacetime

* **Not in the `d = 8` cell** (`no_E8_in_eight`): eight vectors of an eight-dimensional Minkowski space have Gram determinant `≤ 0`, E8
  has `1`. So E8 cannot be a lattice of displacements in the cell's spacetime, not even far away. This bears on the picture of
  chapter 4 ("a crystal of extremal 8D Kerr black holes packed on the E8 lattice").
* **In the `d = 10` hole.** A hole spinning in `m + 1` planes has the rotation space `ℝⁿ`, `n = 2(m + 1)`, and `d = n + 2`. A code of
  length `n` puts its lattice there: E8 at `d = 10`, `E8^k` at `8k + 2`, `D₁₆⁺` at 18, Golay at 26 (`ham_in_hole`, `hamPow_in_hole`,
  `d16_in_hole`, `golay_in_hole`). What ties the two together is the rotation: the hole's quarter turn `J` (`J² = −1`) maps the
  lattice to itself and is an isometry of the hole.
* **On the horizon** (`e8_in_hole`): with `r₀ = ½`, `a = √7/2`, `μ = 32` (extremal; the scale is chosen so that this holds) the 240 roots
  of E8 lie on the event horizon and every longer vector of E8 is outside. In general `r₀² = 2/n`.
* **The light loop** (`light_loop`; Tom's holonomy). Light sent in from radius `r₁` to `r₂` and back returns to its starting point
  turned in all planes at once by `−2a ∫ (u² + a²)^m/X du`; the turn per unit time at radius `u` is `a/(u² + a²)`, at the horizon
  the `Ω₊` of `RH.KerrComplexTime.omp`. The angle runs through all of `[0, ∞)` as `r₂` goes to the horizon (`exists_turning`).
  This is the turn of light rays in the coordinates `w`, not the holonomy of the Levi-Civita connection.
* **Which loops keep the lattice** (`loop_keeps_iff`, `loop_lattice`): exactly those whose turn is a multiple of `π/2`; for each number
  of quarter turns there is one. This holds for every code lattice of the ladder.
* **Quarter turn and half step** (Tom: "1/4 turn = 1/2 step"): two quarter turns are `−1`. In the sense of the tree's steps the
  quarter turn has norm 1, so it is a symmetry and not a step; the first step is `1 + J`, norm 2, an eighth of a turn, and
  `(1 + J)² = 2J` (`Turn.two_steps`).
* **The Hecke angles** (Tom: "ergopsphere heck frequncies"). `a' + b'J` maps the lattice into itself, multiplies the form by
  `N = a'² + b'²`, and is `√N` times the turn by `θ` with `2√N cos θ = 2a'`, `(2a')² ≤ 4N` (`step_angle`): the shape of a Hecke value
  `λ = 2√p cos θ`, for `p = a'² + b'²` the trace of the Gaussian prime `a' + b'i`. Each occurs as the turn of a light loop
  (`loop_step`). That `2a'` is the Hecke eigenvalue of the curve with multiplication by `ℤ[i]` is standard and not proved here.
* **The ergosurface** (`ergo_prime`): in Kerr's spacetime for the hole of `p` (`M = (p + 1)/4`, `a = √p/2`), `g_tt = 0` at the polar angle with
  `λ = 2√p cos θ` exactly at `r = ((p + 1) ± √((p + 1)² − λ²))/4`, the ergosurfaces of `RH.ErgoTemp.ergo_sq_eq`. So there a Hecke value
  `|λ| ≤ 2√p` is a polar angle of the hole.
* **Looked for and not found**: the record's global holonomy of E8 (`RH.GlobalHoles`) has Frobenius eigenvalues `p^e`, not `±i`, so `J`
  is not that holonomy; the horizon's rotation rate for the hole of `p`, `Ω₊ = 2/(√p (p + 1))`, is not a Hecke angle.

Quick test before the Lean: `scratch/turn_check.py` (which pairings keep each code; the angles that keep the 240 roots:
`0, 90, 180, 270` degrees; the turning radii of the `d = 10` hole).

## Not proved here

* `CodeHole` (the holes of dimension `n`) joins a lattice and a spacetime by dimension and plane count only; the lattice is inside the
  spacetime in `LatticeInHole` (dimension `n + 2`). That is one hole with a lattice in its rotation space: no solution with a hole at
  each lattice point is given, and nothing here says spacetime is a packing of cells (the chapter's *[identification]*).
* For `a ≠ 0`, what happens on rays off the plane `z = 0` (the formula of `mp_kretschmann` covers them; no limit is taken), and that
  no `C²` extension of the metric exists past the end of the ray (the standard consequence of an unbounded curvature scalar).
* Unequal spins; odd `d`; uniqueness, stability, formation by collapse.
* The entropy, temperature and Kerr/CFT statements of §4.1.4d.
* The spacetime is `{r > 0}`, one asymptotic end, not the maximal extension.

## Doors

`cell_isVacuumBlackHole` applies `RH.RungHoles.mp8_extremal` and `cellQuartic_pos`; `kerr_isVacuumBlackHole` applies
`RH.KerrComplexTime.delta_eq`; the rungs apply `RH.CodeLadder.even_unimodular_of_code`, `hamPow_even_unimodular`,
`d16_even_unimodular`, `golay_even_unimodular`. No RH or BSD statement takes any of these as input.
