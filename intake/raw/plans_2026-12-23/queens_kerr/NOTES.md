# The Queen's Kerr papers against the black holes in the Lean (2026-12-23)

Tom: "compare agains the rh-lean blackhole". Papers: `literature/papers/pelavasnearylake2001` (the ergosurface, "PNL") and
`abdelqaderlake2015` (curvature invariants, "AL"), both read in full. Lean read by its statements: `KerrComplexTime`, `KerrCFT`,
`FabricEntropy`, `HorizonHecke`, `ThermoHalf`, `ErgoTemp`, `ErgoBand`, `HeckeTouch`, `KerrOrbits`, `RungHoles` (the 8D cell only);
of `HawkingRungs` and `LatticeStates` only the area lines.

The hole of a Hecke eigenvalue `λ` at `q`: `M = λ/4`, `a = √q/2`. The rung `D = q + 1` is the photon's hole.

**Lean:** `Vendor/Whole/Dec23/QueensKerr/` (`RH.QueensKerr`, 205 theorems and 76 definitions, standard axioms: `Axioms.lean`,
`axioms.out`). No route of its own.
- `QueensKerr.lean` (Tom: "Move it in"): the matches below. The papers' formulas are entered as closed forms and checked against
  their metrics by `scratch/compare.py` and `scratch/prime_holes.py`.
- `SurfaceCurvature.lean`, `ErgoMetric.lean` (Tom: "Prove it"): PNL (19) from the Kerr metric.
- `HorizonMetric.lean` (Tom: "Derive it"): PNL (16) and the embedding bound from the Kerr metric.

- `OblateSurface.lean`, `StaticLimit.lean`, `MyersPerry.lean`, `MyersPerryErgo.lean` (Tom: "Do the 8D cell"): the Myers–Perry metric,
  equal spins in every even dimension, and the cell.
- `RungDimension.lean` (Tom: "Add the link"): the rung `D` and the spacetime dimension `D + 2`.
- `HoleTriple.lean` (Tom: "Add the triples"): the hole's three numbers, the triangle groups and Beal.
- `HorizonMap.lean` (Tom: "Work out the map"): the horizon equation as a map of the sphere, and the golden triangle of the cell.
- `CellRotations.lean` (Tom: "Build the rotations", "the rotations are really important that is sort of the mass gap mechanism"): the
  triangle's rotations as explicit quaternions, and their lags in `RH.BoostRotation`.
- `IcosianHecke.lean` (Tom: "Build it"): the Hecke operator at 3 on the icosians, levels 31, 41, 61, with Ramanujan and the gap.
- `IcosianLevels.lean` (Tom: "Build the Hecke operator at every level"): the operator at 3 built at every level at once, with the gap
  under the bound of Ramanujan at that level.
- `IcosianCurve.lean` (Tom: "it should be the same thing", "Build the door"): the bound of Ramanujan at every level from a curve
  over `𝔽₉`, with Weil's theorem from the tree.

In `ErgoMetric` and `HorizonMetric` the metric is the four-dimensional one, and `D` is the rung, which sets the mass `D/4` and spin
`√(D − 1)/2` of a four-dimensional hole; it is not a spacetime dimension.

## The total curvature, proved

`ergo_totalCurvature`: for every `0 ≤ a ≤ M`, the Gauss curvature of the metric that Kerr induces on the outer ergosurface at a
constant time integrates to `4π√(1 − (a/M)²)`. PNL's footnote 2 has only a numerical demonstration. The way is the thesis's (receipt
208, `QUEENS_KERR_CELL_DERIVATION_2026-09-12.md` §4):
1. `kerr` is the metric (AL (A.1)). On `r = M + √(M² − a² cos²θ)` it induces `ergoE dθ² + ergoG dφ²`, in closed form PNL (9)
   (`ergoE_eq`, `ergoG_eq`).
2. The curvature is taken from the Christoffel symbols (`gaussK`), and `K√(EG) = −(F′P)′` with `G = F²`, `E = P⁻²`
   (`gaussK_mul_area`), so the integral is `2π(F′P(0) − F′P(π))` (`Profile.totalCurvature_eq`).
3. `F` and `P` extend smoothly past the poles through a root `w` of `M² − a² cos²θ`: the square root itself for `a < M`, and
   `M sin θ` at `a = M` (`exists_root`). So the extremal case is covered, with a convergent integral (`ergo_intervalIntegrable`).

With it: the cone at the north pole (`ergo_cone`), the horizon's `4π` (`horizon_totalCurvature`), and `4π√(λ² − 4q)/λ` on the hole
of `λ ≥ 2√q` (`ergo_totalCurvature_hole`). `scratch/kerr_check.py` evaluates the Lean definitions as written: the integral agrees
to 12 digits at `a/M = 0.3, 0.8` and to 6 at `0.99`, and `K` agrees with the classical `−f″/f`.
Whether a proof of (19) has been published since 2001 was not searched.

## The horizon's curvature and embedding bound, derived

- `gaussK_horizon`: from the Christoffel symbols, `K = 2M r₊(r₊² − 3a² cos²θ)/(r₊² + a² cos²θ)³`, half of PNL (16); at the pole it
  tends to `horizonPoleCurvature` (`tendsto_gaussK_horizon`), on a rung `4(D − 4)/((D − 1)D²)`.
- `horizon_embeds_iff`: PNL's condition (43), `(d√G/dθ)² ≤ E` at every latitude, holds exactly for `a/M ≤ √3/2`. At one latitude it is
  `r₊⁴ − (2r₊²a² + a⁴)y − a⁴y² − a⁴y³ ≥ 0` in `y = |cos θ|` (`horizon_embeds_at`), least at the pole. `EmbedsR3` is that condition, not
  an embedding: that it suffices for one is PNL's (41)–(43), not proved here.
- `rh_iff_horizon_curvature`: `rh_iff_corner` with its bound `D ≤ 4` read as the sign of that limit. It says nothing new about zeros.
- `scratch/horizon_check.py` evaluates the definitions as written: `K` agrees to 14 digits, and the sign at the pole and the
  embedding condition both change at `D = 4`.

## Every even dimension with equal spins, and the 8D cell

`myersPerry n` is the metric in `2n + 2` dimensions (Myers, arXiv:1111.1903), any spins. For `k + 1` equal spins `a`, dimension
`2k + 4`, hold a direction in the spin planes fixed and turn all phases together: a meridian and that phase sweep `mpSlice k`,
whatever the direction (`myersPerry_slice`). `k = 0` is Kerr (`mpSlice_kerr`), `k = 2` the cell. `R` is the horizon's radius,
`B = R² + a²`, and the extremal spin is `a² = (2k + 1)R²`.

| | every even dimension | the 8D cell, `R = r₀`, `a = √5 r₀` |
|---|---|---|
| horizon, total curvature | `4π` (`mpHor_totalCurvature`) | `4π` |
| horizon, curvature at the pole | `(R² − 3a²)/B²` (`tendsto_gaussK_mpHor`) | `−7/(18 r₀²)` (`cell_horizon`) |
| horizon, embedding condition | exactly `3a² ≤ R²` (`mpHor_embeds_iff`) | fails |
| ergosurface, total curvature | `4πκ/√(κ² + Ω²)` (`mpErgo_totalCurvature`) | `0` (`cell_ergo`) |
| ergosurface, curvature at the pole, extremal spin | `−(2k + 1)²/((2k + 2)a²)` (`tendsto_gaussK_mpErgo_extremal`) | `−25/(6a²)` |

- `κ = ((2k + 1)R² − a²)/(2RB)` and `Ω = a/B` are entered as closed forms; at `k = 0` they are Kerr's (`mpKappa_kerr`).
- For `k = 2` the total is the thesis's `4πγ₈` (`QUEENS_KERR_CELL_DERIVATION_2026-09-12.md` §5), and its limit `−25/(6a²)` is proved.
- The radius of the ergosurface has no closed form for `k ≥ 1`. It is the root of `statF r = a² sin²θ`, proved to exist, to be unique
  outside the horizon and to extend smoothly past the poles (`StaticLimit.lean`). For the cell the equation is
  `(r − r₀)² cellQuartic r₀ r = 5r₀²(r² + 5r₀²)² sin²θ` (`cell_ergosurface`).
- These are two-dimensional surfaces inside the `(2k + 2)`-dimensional horizon and ergosurface. The curvature of the whole surfaces,
  unequal spins and odd dimensions are open.
- That `myersPerry` solves the vacuum equation is not proved in Lean. `scratch/mp8_vacuum.py`: its Ricci tensor is below `3·10⁻¹⁵` in
  4 dimensions and in 8, with equal and with three different spins. `scratch/mp_check.py` evaluates the Lean definitions as written:
  the integral agrees with `4πκ/√(κ² + Ω²)` to 9 digits in 4, 6, 8 and 10 dimensions, and the cell's equatorial radius is the
  thesis's `2.21032007285 r₀`.

## The rung `D` and the spacetime dimension `D + 2`

`D` is a spacetime dimension in `rotationPlanes` and `RungHoles` (`D − 1` space directions, `⌊(D − 1)/2⌋` planes) and a rung in
`KerrComplexTime` (the four-dimensional hole of mass `D/4`, spin `√(D − 1)/2`, horizons `½` and `(D − 1)/2`). For even `D = 2k + 2` the
rung's partner is the extremal hole with `k + 1` equal spins in `D + 2` spacetime dimensions, horizon at `½`, with the rung's spin.

| dimension | planes | `(d − 1)/2` | rung `D` | `D − 1` | `(D − 1)/2` |
|---|---|---|---|---|---|
| 4 (extremal Kerr) | 1 | 3/2 | 2, the cold rung | 1 | 1/2 |
| 6 | 2 | 5/2 | 4, the photon rung | 3 | 3/2 |
| 8, the cell | 3 | 7/2 | 6 | 5 | 5/2 |
| 10 | 4 | 9/2 | 8, the `E₈` rung | 7 | 7/2 |

- **Same surface** (`partner_horizon`): the meridian surface of the partner's horizon carries the metric of the rung's inner horizon,
  and turns at its angular velocity (`partner_omega`).
- **Different temperature** (`partner_cold`): the partner has `κ = 0`, the rung's inner horizon `κ₋ = (D − 2)/D`.
- **The planes** (`partner_axis`): in the count `spinAxis D = (D − 1)/2`, half-integers allowed, the whole planes are the dimension's
  value less `½` and the rung's value plus `½`. The value `7/2` belongs to the dimension `8` and to the rung `8`, two different holes.
- Even `D`, equal spins and the extremal hole only.

## The triple of the hole, and Beal

The extremal hole with equal spins in `2k + 4` dimensions carries `k`, its `k + 1` planes and `a²/R² = 2k + 1`, and
`k + (k + 1) = 2k + 1` (`hole_triple`).

| dimension | triple | triangle | coprime `a^k + b^(k+1) = c^(2k+1)` |
|---|---|---|---|
| 6 | 1, 2, 3 | spherical | `7 + 1² = 2³` |
| 8, the cell | 2, 3, 5 | spherical, area `−π/15` | `654² + 127³ = 19⁵` |
| 10 | 3, 4, 7 | hyperbolic | none, by Beal |
| 12 and above | 4, 5, 9, … | hyperbolic | none, by Beal |

- From dimension 8 on, "the dimension is 8", "all three are prime", "the triangle is spherical" and "there is a coprime solution" are the
  same statement (`cell_tfae`). Beal is `OAI.NumberTheory.Beal.conjecture`, proved in the tree.
- `2, 3, 5` are the orders above 1 of the 120 unit icosians modulo `±1`, and `2·3·5 = 30` is the order of the Coxeter element of `E₈`
  (`cell_icosahedral`).
- The hole gives three numbers; that they are the exponents of the equation is a reading. The next section is a route from the cell to
  `2, 3, 5` that does not use it.

## The horizon equation as a map, and the cell's way to 2, 3, 5

In `z = r²/a²` the horizon equation, squared, is `(1 + z)^(2k+2)/z = μ²a²/(a²)^(2k+2)`: a map of the sphere of degree `2k + 2` with
three branch values, `0` (order `2k + 2`), `∞` (order `2k + 1`) and the extremal hole (order `2`).

| dimension | triangle | extremal value | invariant and conjugates |
|---|---|---|---|
| 6 | (2, 3, 4), octahedral | `2⁸/3³` | `−1`, spherical |
| 8, the cell | (2, 5, 6) | `6⁶/5⁵`, primes 2, 3, 5 | `φ`; `−φ⁻¹`: arithmetic |
| 10 and above | (2, 7, 8), … | `8⁸/7⁷`, … | another conjugate is positive: not arithmetic |

The way from the cell:
1. The horizon map gives the triangle `(2, 5, 6)` (**Lean**).
2. Its invariant is the golden ratio and the conjugate is negative (**Lean**, `cell_kappa`), so the triangle group is arithmetic, over
   `ℚ(√5)` (**cited**, Takeuchi 1977), and the cell is the only such hole from dimension 8 on (**Lean**, `cell_only_arithmetic`, for the
   conjugate that decides it).
3. Its quaternion algebra is `(φ − 3, 3φ)` (**cited**, Takeuchi), ramified at one real place and at `3` only (**Sage**, every place;
   **Lean**, the real places, `3` and `√5`). The area of a maximal order's norm-one group is `8π/15`, that of `(3, 5, 5)`, which has
   index 2 in `(2, 5, 6)` (**Sage**).
4. Exchanging the split real place and `3` gives the algebra ramified at both real places and nowhere else: the icosians'
   (**Sage** for the discriminants; the exchange is Čerednik–Drinfeld, over a totally real field Boutot–Zink, **cited**). At `3` the
   icosahedral group turns the ten neighbours transitively, with stabiliser `S₃` (**Sage**).
5. The unit icosians have the rotation orders `2, 3, 5` (**Lean**, `RH.IcosianCorners`), and their invariants satisfy
   `T² + H³ = 1728f⁵` (**Lean**, `klein_icosahedral`): the orders as exponents. The same identity, with the forms scaled, is OpenAI's
   `OAI.NumberTheory.Beal.Edwards.syzygy` (`Ports/OpenaiErh/OAI/NumberTheory/Beal/Edwards/Klein.lean`), used there for the signature
   `(3, 4, 5)`; both are kept (Tom: "Keep both"). The 10-dimensional hole's triple `(3, 4, 7)` is the signature of Beal's
   `Klein.finite347` (`Beal/Klein/`).

Steps 2 to 4 hold for the cell alone. The two cited theorems are not in Lean; stating and proving them for this group is the open step.

## The rotations, and the gap

In `ℍ[K, t − 3, 3t]`, `t² = t + 1` (`CellRotations.lean`; `scratch/cell_rotations.sage`, `scratch/rotation_coeffs.sage`):

| element | coordinates | norm | relation | angle at `t = φ` |
|---|---|---|---|---|
| `g` | `(t + i)/2` | 1 | `g⁵ = −1` | `π/5` |
| `h` | `3/2 + ((9t+3)/10) i + ((t+2)/5) k` | 3 | `h⁶ = −27` | `π/6` |
| `gh` | | 3 | `(gh)² = −3` | `π/2` |
| `c = h − 1` | | 1 | `c³ = −1` | |
| `g' = hgh⁻¹` | `t/2 + ((6t+7)/10) i + ½ j + ((3t+1)/10) k` | 1 | `g'⁵ = −1`, `gg'c = −1` | |

- `1, g, h, gh` multiply among themselves over `ℤ[t]` (`g_sq`, `h_sq'`, `hg`); their trace form has determinant `−(3φ)²` (Sage only).
- **The gap.** `RH.BoostRotation` reads a step of degree `q + 1` as a boost (the vacuum, `2√q cosh η`) against rotations (matter,
  `2√q cos θ`), the gap being their lag. `h` is matter at `q = 3` with `θ = π/6`: lag `2√3(cosh η₃ − cos(π/6)) = 1`, above the floor
  `(√3 − 1)²`, decay `3/4` per step (`h_gap`). `g` has norm 1: its lag `2 − φ = 2(1 − cos(π/5))` is `φ⁻²`, the Yang–Mills deficit of
  `YangMills.GoldenTree.goldenWeight` (`g_lag`). `3` is also the prime where the algebra ramifies (`HorizonMap.golden_not_square_mod_three`).
- The fixed points of `g`, `h`, `gh` in the upper half-plane form a triangle with angles `π/5`, `π/6`, `π/2` (Sage, 30 digits).
- **Not proved:** that `g` and `h` generate a discrete group with exactly these relations (Poincaré's polygon theorem), and that its
  algebra is `(φ − 3, 3φ)` (Takeuchi). Read as matter of a Hecke step, `h` sits at one `q`; a Hecke operator on the triangle group's
  Shimura curve, which would make all its eigenvalues such rotations, is not built.

## The Hecke operator at 3

At `3` the cell's algebra is ramified. Exchanging that place with its split real place gives the icosians (Čerednik–Drinfeld, cited),
where `3` is unramified with residue field `𝔽₉`, so the operator at `3` has degree `10` (`IcosianHecke.lean`; `scratch/icosian_t3.sage`,
`scratch/icosian_t3_data.sage`, data in `scratch/icosian_t3_data.json`).

- **The neighbours** are `1 + u` for ten units `u` of trace 1, the sixth roots of unity: norm `3`, pairwise inequivalent (kernel-checked).
  That they are all of them (`1200 = 120 · 10` icosians of norm 3) is Eichler's count, enumerated in Sage. The cell's `h = 1 + c` has the
  same form, `1 + ζ₆`, which is why it turns by `π/6`.
- **The levels.** The first prime levels with matter are `31`, `41`, `61` (levels `11`, `19`, `29`, `59` have one class). The classes are
  the orbits of the 120 units on `P¹(𝔽_p)`, and the counts are the same from every point of a class (kernel-checked):

| level | classes (points) | `T₃` | matter | LMFDB form, `a` at the prime of norm 9 |
|---|---|---|---|---|
| 31 | 20, 12 | `[[7,3],[5,5]]` | `2` | `2.2.5.1-31.1-a`: `2` |
| 41 | 30, 12 | `[[6,4],[10,0]]` | `−4` | `2.2.5.1-41.1-a`: `−4` |
| 61 | 30, 20, 12 | `[[4,4,2],[6,1,3],[5,5,0]]` | `−√5φ`, `−√5/φ` (`x² + 5x + 5`) | `2.2.5.1-61.1-a`: `−e/2 − 3`, `e² + 2e − 4 = 0`, the same |

- **The gap.** Each level is a `YangMills.HalfStepFamily` at `q = 9` with Ramanujan's bound proved (`ramanujan31`, `41`, `61`), so through
  `RH.HeckeTouch` every matter eigenvalue is `6 cos θ` at a real angle and stays at least `(√9 − 1)² = 4` below the vacuum's touch
  (`gap31`, `gap41`, `gap61`). The level-31 matter turns by `arccos(1/3)`, the level-41 by `arccos(−2/3)`.
- **The bound for every level at once** is Ramanujan for Hilbert modular forms of parallel weight 2 over `ℚ(√5)` (Blasius), the input
  `RH.TowerDoors` takes as cited. Here it is proved level by level; at every level it is the named input of `IcoLevel.gap` (next section).

## The Hecke operator at 3 at every level

`IcosianLevels.lean` (Tom: "Build the Hecke operator at every level"). The witnesses come from `scratch/icosian_levels.py`, with output
in `scratch/icosian_levels.out` and tables in `scratch/icosian_levels_tables.json`.

- **A level, for any ring.** `IcoLevel R` is:
  - a finite commutative ring `R` in which `2` and `3` are units;
  - an `r` with `r² = r + 1`;
  - a splitting of Hamilton's quaternions into `M₂(R)` (a `QuaternionAlgebra.Basis`).

  The icosians' doubled coordinates `a + bφ ↦ a + b r` reduce to matrices, multiplicatively at every level (`red_mulRaw`, one ring
  identity using `r² = r + 1`). The classes are the orbits of the 120 units and the scalars on the unimodular vectors of `R²`, the
  cone over `P¹(R)`. A class's mass is its number of vectors: `|R^×|` times its number of points of `P¹`.
- **What the kernel checks once, for all levels.** No level's numbers enter.
  - The units and the neighbours are invertible (`inv_check`).
  - Every neighbour times a unit is a unit times a neighbour, and for each unit this permutes the ten (`perm_check`: 1200 products,
    witnesses `sigTab` and `vuTab`).
  - Every neighbour squared is three times a unit: `(1 + u)² = 3u`, since `u² = u − 1` (`back_check`). So each neighbour is its own
    reverse step, and `τ` is the identity.
- **The family.** `HalfSteps.family` is abstract: it holds for any group acting on a finite set with generators and `q + 1` elements
  satisfying those three facts.
  - The count into a class is the same from every point of a class (`cnt_eq`, by closure induction over the generators).
  - There are `q + 1` from each point (`cnt_sum`).
  - `size i · T_ij = size j · T_ji` (`pairs_comm`): `(x, a) ↦ (A a • x, τ a)` is a bijection from the pairs from `i` into `j` onto
    the pairs from `j` into `i`.

  `IcoLevel.family` is a `YangMills.HalfStepFamily` at `q = 9` for every level.
- **Which levels.**
  - `exists_fieldLevel`: every finite field of characteristic not 2 or 3 with a root of `x² = x + 1`. The splitting uses
    `a² + b² = −1`, from Mathlib's `CharP.sq_add_sq`.
  - `exists_level`: every prime `p ≠ 2, 3` has one, the splitting field of `x² − x − 1` over `𝔽_p`.
  - `IcoLevel.prod`: two levels give a level over the product ring. With the Chinese remainder theorem (cited), that covers every
    squarefree level prime to 6.
  - `IcoLevel.one`: the level 1.
  - `levels_computed`: `φ ↦ 13, 7, 18` modulo `31, 41, 61` are levels.
- **The gap at every level** (`IcoLevel.gap`). Under `L.family.Ramanujan`, every matter eigenvalue is `6 cos θ` and stays `4` below
  the vacuum's touch.
  - The bound is the named input at every level. It is the Riemann hypothesis for the level's curve over `𝔽₉`, through
    Eichler–Shimura (below), in place of Blasius.
  - It is proved at 31, 41 and 61 (`IcosianHecke`).
  - The record's every-level bound, `RH.FLTRamanujan.Levels.ramanujan_every_level`, is the one over `ℚ` (supersingular places), not
    this one.
  - **What the RH and GRH proofs in the tree give it** (searched 2026-12-23).
    - `RH.riemann_hypothesis` gives the record's `RH.Companion.RamanujanBound`, through `rh_iff_ramanujanBound`
      (`Vendor/Whole/Nov19/BoundGivesHeat.lean`). That bound is `W(T_p v) ≤ 4p·W(v)` on ζ's windows at every prime, the shape of
      `HalfStepFamily.Ramanujan`, but on ζ's Weil form rather than on a level's classes. No door in the tree carries it to a
      family's `Ramanujan`. Searched: every theorem concluding `.Ramanujan`; they are certificates at fixed levels, `level23_two`,
      the 167 levels, and the doors below.
    - `RH.generalized_riemann_hypothesis` (grh-compact's `New.grh`, `Ports/GrhCompact`) is the non-vanishing of Dirichlet `L`
      right of `½`. Its port has Galois representations for eigenforms on definite unitary groups, with the Hecke polynomial
      killing Frobenius (`sphericalCompat_std`, `Lib/GaloisRep/Main/SphericalAllRanks.lean`). It also has a trace formula on
      definite groups and Stepanov's count of zeros. It has no bound on the size of Frobenius or Hecke eigenvalues. Searched
      `Ports/GrhCompact` for Ramanujan, Deligne, Petersson, purity, tempered, and Weil or Hasse bound: they appear only in
      citations, the one `√q` norm is a Gauss sum's, and `IsWeilPair` is Weil-group bookkeeping.
    - **The same statement.** `HalfStepFamily.Ramanujan` at `q` is `PairWithin q` (`|q^ρ + q^{1−ρ}|² ≤ 4q`,
      `RH.BoundGivesHeat`) on the family's Satake exponents, `λ = q^ρ + q^{1−ρ}`. `rh_iff_pairsWithin` puts the same predicate on
      ζ's zeros. The exponents of the forms at `3` are the Frobenius eigenvalues of the level's curve over `𝔽₉`, so the family's
      bound is the Riemann hypothesis for that curve's zeta function.
    - **That RH is proved in the tree**, on the standard axioms (printed 2026-12-23):
      - `WeilConjectures.weil_conjectures_curves` (`Vendor/P2M`): for every smooth projective geometrically irreducible curve over
        a finite field `k`, the zeta function is rational and `‖α‖ = |k|^{1/2}`;
      - `WeilConjectures.hasse_elliptic_curve`: the same for every elliptic curve, over every finite field, `𝔽₉` included.
    - **The door**: `RH.FLTRamanujan.ramanujan_of_eichlerShimura_weil` gives `Ramanujan` for any `HalfStepFamily`, so for
      `IcoLevel.family`. It takes three inputs:
      - Frobenius `σ` with `σ² − Tσ + q = 0` (Eichler–Shimura);
      - `P(σ) = 0` for a `P` with roots of norm `√q` (Weil, the theorem above);
      - the transfer of `T`'s polynomial relations to the family's counts.
    - **The door is built** (`IcosianCurve.lean`). `exists_weilPoly` turns `weil_conjectures_curves` into a polynomial for
      Frobenius: the zeta numerator `Q` (`IsLPoly`) has a monic reverse with roots of norm `√|k|`.
      `IcoLevel.ramanujan_of_curve` and `IcoLevel.gap_of_curve` then give, at every level, the bound and the gap from a curve
      over a field of nine elements, with three inputs on an abelian group with `σ` onto and `T`:
      - `hfrob`: the reverse of the curve's zeta numerator kills `σ`;
      - `hES`: `σ² − Tσ + 9 = 0`;
      - `htransfer`: `T`'s integer polynomial relations hold for the level's counts on the mass-zero vectors.

      All on the standard axioms.
    - **The door's inputs in the record** (searched 2026-12-23, Tom: "Build the Shimura curve inputs i thought we had this").
      Patterns: Shimura curve, ShimuraCurve, Čerednik / Cerednik / Drinfeld, Ribet, character group, toric part, Jacobian, JZero,
      Pic0, Eichler–Shimura, congruence relation, Hilbert modular, icosian with curve. Searched every `*.lean` outside `.lake`,
      the three DAG graphs, `docs/`, `paper/`, `LIVE_PROOF.md` and the plan NOTES. No Shimura curve over `ℚ(√5)` is in the record.
      What is there:
      - *Over `ℚ`*, the whole chain:
        - Eichler–Shimura on `Pic⁰` of the modular curve mod `ℓ` (`Vendor/FLT`, `heckeFibreGeomLevelPic0_eq_add`;
          `RH.MixedEichlerShimura`);
        - Čerednik–Drinfeld's matching of the classes of a definite algebra over `ℚ` with the supersingular places
          (`RH.CdData`, `RH.CdBalance`, `RH.OggShtuka`, `RH.DeuringBridge`);
        - Ramanujan at every prime level, given the FLT tree's statements (`RH.GluedGenus.ramanujan_ssGenus`,
          `RH.FLTRamanujan.Levels.ramanujan_every_level`).
      - *grh-compact* (`Ports/GrhCompact/Lib/Shimura`, `Lib/GaloisRep`):
        - unitary Shimura varieties `GU(1, n−1)` over CM fields, with integral Kuga–Sato models and the Eichler–Shimura congruence
          relation at split places (`exists_model`, `congruence_step`; no parity condition);
        - the transfer of definite eigensystems onto them, for odd `n` only (`exists_occursInWeight`, `Odd a`);
        - Galois representations for eigenforms on definite `U(n)` of every rank, with the Hecke polynomial killing Frobenius
          (`sphericalCompat_std`, standard axioms, printed 2026-12-23), but no bound on Frobenius's eigenvalues (no purity).

        The icosians' norm-one group is `SU(2)` of the standard definite hermitian form over `ℚ(√5, i)`, which is even rank.
      - *The base-change route, built 2026-11-21* (Tom: "I thought I did this a couple days ago"; missed by the search above, which
        had no "base change" pattern). It is `YangMills.IcosianBaseChange` in
        `intake/raw/ym_gap_wick_2026-12-14/YMGap/IcosianBaseChange.lean`, not in the built tree. Only `IcosianTower` was moved,
        to `Vendor/Whole/Nov21/IcosianTower`.
        - Its idea: at an inert prime level `(p)` the icosian operator on a form that is a base change from `ℚ` is `B(p)² − 2ℓ`,
          with its bound from the `ℚ` family's.
        - Proved there: `rung_two` (Ramanujan at `q` gives `‖(B² − 2q)u‖² ≤ 4q²‖u‖²`) and `icosian_rung_of_weil`.
        - Its curve is `X₀(p)` over `ℚ`. Its `WeilEveryLevel` is the `ℚ` bound (`ramanujan_every_level`, FLT inputs).
        - Open there: that the icosian operator of level `(p)` on the base change is `B(p)² − 2ℓ` (base change with
          Jacquet–Langlands).
        - It does not reach forms that are not base changes, which include those of the split-prime levels `31`, `41`, `61`.
        `RH.GluedGenus.transfer_rank8` does the same kind of transfer for ℤ-lattice genera over imaginary quadratic fields.
    - **Open between them** is Eichler–Shimura at `3` for a Shimura curve over `ℚ(√5)` whose Jacobian carries the level's forms,
      with the icosian classes of the level carried into it (Čerednik–Drinfeld at a second prime `𝔭 ∤ 3𝔫`, Ribet). The cell's
      algebra `(φ − 3, 3φ)` exchanges at `3` itself, which is bad reduction at the Hecke prime. The `ℚ` version of the same chain
      stops at the same place: `X₀(q)` mod `ℓ` as a scheme, `EichlerShimuraPointCountLe`, `JZeroReduction`.
- **Not done:**
  - Prime-power levels `𝔭ⁿ`. A level over `O/𝔭ⁿ` needs the splitting lifted (Hensel); the generic family applies once one is given.
  - Levels divisible by 2 or 3. There the operator at 3 is not this one.
  - That the generic family at 31, 41, 61 is `fam31`, `fam41`, `fam61`: the same orbits, counted on vectors instead of points.
  - That the classes are the Eichler classes and the family is the Brandt matrix (`RH.LevelJoin`, cited).
  - `RH.TowerDoors`' icosian Iwasawa tower built from these levels. It needs the prime powers and the degeneracy maps.

## Matches

| Paper | In the Lean | Theorem |
|---|---|---|
| Total curvature of the ergosurface `T_S = 4π√(1 − (a/M)²)` (PNL 19) | `8π r₊κ₊`; on a rung `4πκ₋ = 4π(D − 2)/D` (`foldKerr_kappa`); `4π T_R/T_L` (`KerrCFT`), so `4π S_R/S_L` (`photon_right_left`) | `ergo_totalCurvature`; `ergoCurvature_kappa`, `ergoCurvature_rung`, `ergoCurvature_temps`, `ergoCurvature_photon` |
| Cone deficit at each pole (PNL 22) | over `4π`: `1/(q + 1)`, the photon's cost (`photon_cost`, `average_entropyL_ratio`) | `ergo_cone`; `poleDeficit_photon`, `curvature_add_deficits` |
| The horizon embeds in 3-space for `a/M ≤ √3/2` (PNL p. 7) | the photon rung `D = 4`, `q = 3`; `√3/2` is `temp_ratio_ads4` | `horizon_embeds_iff`, `horizon_embeds_rung_iff`, `horizon_embeds_prime_iff` |
| Horizon curvature (PNL 16), at the pole | `4(D − 4)/((D − 1)D²)`, so it is `≤ 0` exactly for `D ≤ 4`, the bound in `rh_iff_corner` | `gaussK_horizon`, `tendsto_gaussK_horizon_rung`, `rh_iff_horizon_curvature` |
| Horizon area `8πm²(1 + √(1 − A²))` (PNL 8, AL 13) | `RH.FabricEntropy.area` | `horizonArea_eq` |
| Horizon detector `Q₂` (AL 12) | at `r = μ/2` its numerator is Hecke's `μ² − λμ + q` | `detectH_hole`, `detectH_hole_eq_zero_iff` |
| Ergosurface detector `Q₁` (AL 11) | the same polynomial with `q cos²θ` for `q` | `detectE_hole_eq_zero_iff` |
| Weyl invariant `W₁ = 48m²/(r + ia cos θ)⁶` (AL A.2) | at the horizon's pole, `W₁(κ₊ + iΩ₊)³ = 3/(4M r₊⁶)`, with `complex_surface_gravity` | `weyl_pole` |
| Ergosurface `r = M + √(M² − a² cos²θ)` (PNL 10) | matter's own hole: the two ergosurfaces meet exactly at the Satake angle; the real-angle side of `ergo_touch` | `matter_ergosurfaces_meet_iff` |

`rh_iff_horizon_curvature` is `rh_iff_corner` with `D ≤ 4` rewritten as a sign of curvature. It restates that theorem and proves nothing new
about zeros. What is new is that the boundary `D = 4` is also the Queen's threshold.

Measured in passing: the ergosurface's polar curvature changes sign at `a/M = 0.524544` (PNL: about 0.525), `q ≈ 12.457`, so it
is negative on the photon's hole for the primes up to 11 and positive from 13.

## In the papers, not in the Lean before this folder

Searched `*.lean` outside `.lake` for Kretschmann, Weyl invariant / scalar / tensor, Gauss–Bonnet, conical, deficit, Ricci-flat,
total curvature, ergosurface. Not found for these holes: a metric or any curvature; the Weyl invariants and `Q₁, Q₂, Q₃`; the
cone points and their Gauss–Bonnet theorem; the ergosurface's area (PNL 11); mass and spin from one point (AL 15–18); "Kerrness".
`RH.QueensKerr` now has the metric, and from it the total curvatures, the cone, the horizon's curvature and its embedding bound; and
the closed forms of `W₁`, `Q₁` and `Q₂`. Still open: those last three from the metric, the Gauss–Bonnet theorem itself, the ergosurface's area, `Q₃`, mass and spin from one point, "Kerrness".

## In the Lean, not in the papers

The two sheets and the exchange of the horizons, the temperatures, `S₊S₋ = (2πJ)²`, the over-extremal (matter) holes, and the
holes above four dimensions.
