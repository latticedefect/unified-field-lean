# What has to be shown for a theorem of quantum gravity in this tree (2026-12-24)

Tom, 2026-12-24: "can you review the rh-lean we've changed now that RH is proven and we have a lot I want to prove quantum
gravity here what do I need to show unconditionally to do this".

This file is the answer. It rests on three readings made for it, each a file in this folder with every statement quoted at
`file:line` and its own "Not read" list:

- `READ_KERR.md`: the black-hole Lean (Kerr, Myers–Perry, horizons, thermodynamics, the arithmetic join).
- `READ_BILLIARD.md`: Hartnoll–Yang's billiard, the waves and their `L`-functions, the cosmology modules.
- `READ_THESIS.md`: what the thesis claims about gravity and what its Lean states.

Read by me directly: `docs/ARCHITECTURE.md`, `docs/TRUST.md`, `dag/STATE.md` §0–§3 and §6 and its gravity rows,
`dag/YM_MAP.md` §8, `dag/plans/2026-12-23_{physics_maths_diagnostic, missing_joins, priorities}.md`,
`paper/quantum_gravity_2026-11-22.md`, `billiard_bound/NOTES.md`, `FinalCheck.lean` and the root's chain of `Solutions/`,
`ErgoMetric.lean` (the definition of `kerr`), `Existence.lean` (`exists_wave`), `WaveCount.lean` (`exists_heckeWave_seq`),
`FabricEntropy.lean` (`area`, `cardy`), the outline of `intake/raw/openai_knp/CKSBondiPenrose.lean`, and the pinned
Mathlib's `Geometry/Manifold`. The three readings were made by agents reading signatures, not proofs; I checked five of
their quotations against the Lean and all five matched. Nothing was built or rerun.

## Correction (2026-12-24, same day): A is on disk

The first version of this file said Einstein's equations, Christoffel symbols and curvature were "not a statement anywhere
in the built tree". That came from greps that left out `.lake` and from never opening two files they did return. Tom:
"we should have A in the repo if you actually fucking searched". Searched again over every directory on disk with no
exclusion (`rg --no-ignore --hidden`, the Lean and then the notes, Sage and Python, by Christoffel, Ricci, Riemann tensor,
Einstein, curvature, Kerr–Schild, Schwarzschild, vacuum, metric jet, Levi-Civita, geodesic). What is there:

| What | Where | What it states |
|---|---|---|
| Christoffel symbols, the Riemann tensor and the Gauss curvature of a metric in coordinates | OpenAI's `OAI.SmoothLocal.Geometry`: `.lake/ym_gap/OAI/Geometry/IsometricImmersion/{Calculus/CoordinateDerivatives, Metric, Metrics/WarpedMetric}.lean`, copy in `intake/raw/plans_2026-11-17/ym_gap_newer/OAI/` | `coordPartial`, `MetricField`, `inverseMetric`, `christoffel`, `covHessian`, `riemann`, `gaussianCurvature`, for `Coord := Fin 2 → ℝ`; `christoffel_warpedMetric`, `riemann_warpedMetric_0101`, `gaussianCurvature_warpedMetric` computed from the definitions. Dimension 2 |
| The half-plane's curvature from the Riemann tensor, Gauss–Bonnet, geodesics, the `¼` bound | Tom's `LadderGap.lean` (1,343 lines): `.lake/ym_gap/YMGap/`, `intake/raw/ym_gap_wick_2026-12-14/YMGap/`, `intake/raw/plans_2026-11-17/ym_gap_newer/` | `gaussianCurvature_hyperbolic` (`:707`, curvature `−κ` at every point), `halfPlane_pullback` (`:748`), `halfPlane_curvature` (`:618`, Liouville), `gaussBonnet_triangle` (`:956`, area `π/6 − θ`), `vertical_isGeodesic`, `circle_isGeodesic` (`:1254`, `:1267`), `mckean_halfplane` (`:495`), `rpow_eigen` (`:373`) |
| **Kerr solves the vacuum equations, exactly** | the thesis: `intake/raw/thesis_other/04_substrate/sage/queens_kerr_radial_vacuum_derivation_2026_09_12.sage`, output `_out/…json` (20 exact checks, all pass), note `04_substrate/QUEENS_KERR_CELL_DERIVATION_2026-09-12.md` (Theorem 1) | over `ℚ(r, a, c, h, h′, h″)`, `c = cos θ`: the metric, its inverse, every Christoffel symbol and all ten Ricci components of the Kerr ansatz with a free radial `h(r)`; Ricci scalar `h″/Σ`; every component vanishes when `h = Cr`; the Kretschmann invariant. Exact Sage, not Lean |
| The Ricci tensor, scalar curvature and constraint densities of a 3-metric; a Schwarzschild spacetime form | OpenAI's `intake/raw/openai_knp/CKSBondiPenrose.lean` | `MetricJet`, `gamma`, `ricci`, `scalar`, `energy`, `momentum`, `advancedMetric`; its two theorems are `sorry` |
| The Ricci curvature of a compact gauge group | `.lake/ym_gap/YMGap/RicciFlow.lean` | `ricci G := G.casimir / 4`, `ricciForm_eq`, `ricci_pos` |
| Einstein's equations from lattice elasticity, in prose | `docs/DERIVATION_CHAIN_CLEAN.md` §9.2–§9.4 | the metric as a window-alignment field; the weak-field Schwarzschild limit |

So A1's definitions exist in dimension 2 with a worked method, and A2 exists as an exact computation. What is still not
found, after the full search: the same definitions for a 4-dimensional metric in Lean, and a Lean theorem that a
spacetime metric solves the vacuum equations. §0 item 2 and rows A1, A2, B2 below are corrected to this.

## 0. In short

1. **The gravity Lean is already unconditional in the usual sense, and that is not what is missing.** The Kerr, billiard
   and cosmology modules read here contain no `sorry` and no `axiom`, their committed axiom outputs are the standard three, and few of
   their theorems take a named open statement as a hypothesis (§5 lists those that do). What is missing is that no
   statement in them is about gravity's law. Every gravity object is defined by the closed formula for its answer, with
   the paper cited in a docstring, and almost every join to arithmetic is an identity of one quadratic that holds for all
   real parameters.
2. **Einstein's equations for a spacetime are not yet a Lean statement, and their pieces are on disk** (the correction
   above). Christoffel symbols, the Riemann tensor and curvature are defined in coordinates in dimension 2 and used for the
   half-plane; the Kerr ansatz's Ricci tensor is computed exactly in Sage and vanishes for `h = Cr`. No Lean theorem says
   `kerr` or any 4-dimensional metric solves the vacuum equations. Mathlib at the pin has covariant derivatives and
   torsion, and no Levi-Civita connection and no curvature.
3. **There is no target.** RH had Mathlib's `RiemannHypothesis`, Yang–Mills has OpenAI's `JointExistence`
   (`Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean:186`), BSD has `weakBSD`. No declaration in the repository states what a
   quantum theory of gravity is. The first thing to produce is that statement (§2).
4. **What the tree does prove about a quantised gravitational system is the spectral problem of the billiard**: infinitely
   many orthogonal odd Hecke waves on the table, each on `Re s = ½`, each with an `L`-function that has an Euler product,
   an entire completion and a functional equation, with no hypothesis (`READ_BILLIARD.md` §2–§3). The table, the wave
   equation and the bounce map it concerns are definitions; nothing derives them from Einstein's equations, and it is one
   point of space.
5. **So the list has three parts** (§3): classical gravity as Lean statements (A); the billiard made into a theorem that
   starts from Einstein's equations and is complete as a quantum theory (B); the theory of the whole metric, of which
   nothing is in the tree or the thesis Lean (C). §4 is what the proved RH, GRH and Yang–Mills existence give toward it,
   and §5 the named arithmetic hypotheses still inside existing joins.

A Lean proof can show that a mathematically defined quantum theory exists, that its classical limit is general
relativity, and what numbers it gives. Whether nature is that theory is settled by measurement, not by a kernel.

## 1. Review: the state of the tree

- **The two roots.** `FinalCheck.lean` guards `#print axioms` of `RH.riemann_hypothesis` and
  `RH.generalized_riemann_hypothesis` at `[propext, Classical.choice, Quot.sound]`. Its build output
  (`.lake/build/lib/lean/FinalCheck.olean`) is dated 2026-12-14 13:58, the run `dag/STATE.md` §1 records. I did not rerun
  it: another session's build was running (28 `lake`/`lean` processes).
- **The chain under the RH root**: the root, then `RH.zeta_ne_zero_of_half_lt_re`, then
  `RH.Stitch.riemannHypothesis_of_widen_core` on `widen_core`, closed through `widen_core_ge_three` by OpenAI's ERH as
  ported in the tree. The GRH root is the term `New.grh`.
- **Text that no longer matches the Lean** (not edited: touching these files rebuilds everything above the root):
  - the headers of `Solutions/S_RH_riemann_hypothesis.lean` and `Solutions/S_RH_zeta_ne_zero_of_half_lt_re.lean` still say
    "the open leaf" and "carries sorryAx";
  - the docstring of `Theorems/Thm_RH_zeta_ne_zero_of_half_lt_re.lean` still says "The open leaf … Tier Conjecture";
  - `docs/ARCHITECTURE.md` gives the repository "one job", RH, and describes branches, gates and sealing;
  - `dag/STATE.md` is headed 2026-11-13 and its §4 and §10 contradict §1 (the diagnostic's §2.6 lists this).
- **Open statements.** 454 files of `Theorems/` still end in `sorry` (statements off the roots' path).
- **BSD.** `WeakBSD` is a named hypothesis of `RH.BsdRank`; the port stopped at 6,049 of 14,688 modules.
- **Yang–Mills.** OpenAI's existence theorem is being ported by another session: `openai_ym_port/build_log.tsv` has 2,317
  rows marked built of a cone of 9,492. The 4D gap at weak coupling is open (`SmallBox`, `WordLossContraction`,
  `dag/YM_MAP.md` §8).
- **The working tree** has 6,827 entries in `git status --short`, most of them untracked files of other sessions
  (`Vendor/FLT/Definitions/…`). I left them alone.
- **A stale note, corrected in this commit**: `billiard_bound/NOTES.md` said one wave is proved and that the `λ_p` are not
  tied to the Fourier coefficients. Since `HartnollAdelic/WaveCount.lean` and `WaveLOne.lean` both are proved.

## 2. The target

Three checks make a statement of this tree unconditional. The gravity modules pass the first two today and fail the third.

1. Its Lean type has no hypothesis that is a named open statement.
2. `#print axioms` prints the three standard axioms.
3. Each physical object in it is defined by its law (a metric, a field equation, an operator built from them), not by
   the closed formula for the answer. No tool checks this one; `docs/TRUST.md` says so ("That a statement means what its
   name and prose say").

A root for gravity would have the shape of `JointExistence`: there exists a theory with listed properties, and the
properties are the content. Two sizes, both on objects the tree already names:

- **Root I, one point of space.** *The quantisation of Einstein's vacuum equations near a spacelike singularity, in the
  spatially homogeneous case, is the Laplacian on `L²` of the table with zero on the walls; it is self-adjoint with a
  complete orthonormal basis of Hecke waves on `Re s = ½`, counted by Weyl's law; and its high-energy states follow the
  classical bounces.* This is quantum cosmology: two of the metric's degrees of freedom. Every theorem the tree has on the
  subject is a clause of it. Items A1 and B1–B6 below are the rest.
- **Root II, the field.** *There is a quantum theory of the whole metric in 3 + 1 dimensions whose classical limit is
  Einstein's equations, with Newton's constant fixed by the theory.* This is what "quantum gravity" means without
  qualification. Items C1–C7.

Outside status, searched today: I found no Lean statement and no published construction of a quantum theory of gravity
in four dimensions. The nearest formal work is a Lean construction of the free scalar field in four Euclidean dimensions
([arXiv:2603.15770](https://arxiv.org/abs/2603.15770)). From memory, not checked today: in two and three dimensions the
literature has mathematically defined theories (Liouville, Turaev–Viro). None of that is in the tree.

## 3. The statements to show

"Has" is what the Lean states today; "Missing" is the statement that is absent. Where the mathematics is a theorem of the
literature I name it, from memory and not checked today.

### A. Classical gravity as Lean statements

| # | Statement | Has | Missing |
|---|---|---|---|
| A1 | Einstein's equations: for a metric given by its components on an open set of `ℝ⁴`, the Christoffel symbols, Ricci tensor and Einstein tensor, and `Ric = Λ g` as a `Prop` | in dimension 2: `OAI.SmoothLocal.Geometry.{coordPartial, MetricField, inverseMetric, christoffel, riemann, gaussianCurvature}` with the warped metric worked through, and `LadderGap.gaussianCurvature_hyperbolic` on them. In dimension 3 at a point: `CKSBondiPenrose.lean:157–222` (`MetricJet`, `gamma`, `ricci`, `scalar`, `energy`, `momentum`) | the same definitions with `Fin n` in place of `Fin 2`, the contraction to Ricci, and the `Prop` |
| A2 | `kerr` solves the vacuum equations; so does `myersPerry` | the exact computation: `queens_kerr_radial_vacuum_derivation_2026_09_12.sage` gives the inverse metric, every Christoffel symbol and all ten Ricci components in the chart `(t, r, c = cos θ, φ)`, where everything is a rational function, and they vanish for `h = Cr` (20 exact checks). `RH.QueensKerr.kerr` (`ErgoMetric.lean:35`) is the same metric as a quadratic form at a point. `scratch/mp8_vacuum.py` checks Myers–Perry by finite differences | the Lean theorem: A1's Ricci tensor applied to `kerr`, each component closed by the Sage certificate's identity. The same for `myersPerry` |
| A3 | The horizon quantities derived from the metric: the horizon as the surface where a Killing field is null, `κ` from that field, the area as the integral of the induced metric, and the first law for independent `δM`, `δJ` | derived from `kerr` today: the induced metric and Gauss curvature of the horizon and the ergosurface, their total curvature, `∂_t` null on the ergosurface. By closed formula: `kp`, `km`, `hawkT`, `area`, `tL`, `tR`, the photon orbit (`kerrHorizon`, `Def_U64_KerrOrbits.lean`). `first_law_high` holds along the one curve `M = D/4`, `a = √(D−1)/2` | `κ`, area and `Ω_H` as theorems about `kerr`; the first law in two variables |
| A4 | Dynamics on the hole: the wave equation of `kerr`, its separation, and geodesics (the photon orbit from the geodesic equation) | none: no wave, Klein–Gordon, Teukolsky or geodesic equation on a hole (`READ_KERR.md` §3) | all of it. The diagnostic's §2.3 names the one that joins the two halves of the record: the near-region wave operator of `kerr` is the `SL(2,ℝ)` Casimir with the temperatures `tL`, `tR`, which would make `s(1 − s)` come out of the metric |

### B. Root I: the billiard as a theorem about Einstein's equations

| # | Statement | Has | Missing |
|---|---|---|---|
| B1 | From A1 to the table: the Kasner metric with exponents `kasner u` solves the vacuum equations and the constraint forces `∑p = ∑p² = 1`; the homogeneous (Bianchi IX) equations are a particle in `(β₁, β₂, β₃)` with the DeWitt form and three walls; a bounce sends `u` to `u − 1` | `kasner_sum`, `kasner_sum_sq` (algebra on the defined exponents); `beta_dewitt` (`β₁β₂ + β₂β₃ + β₃β₁ = s²`); the walls of the defined `β` are the walls of the table (`β₁_eq_zero_iff` …, `ae3_walls`); `bkl_kasner`. The table, `kasner`, `bkl` and `β` are each a `def` | every arrow from the equations: the metric ansatz, the constraint, the reduction, the bounce law (Taub's solution) |
| B2 | The classical flow: the billiard flow on the table, its ergodicity, and that solutions of B1 follow it toward the singularity | `gaussMap_measurePreserving` (invariance only), `bkl_era_gauss`, `bkl_cycle`, `levy_mean_zeta`; in `LadderGap.lean` the half-plane's geodesics (`vertical_isGeodesic`, `circle_isGeodesic`), its curvature and the area of the `(2,3,n)` triangle (`gaussBonnet_triangle`). The flow is not defined; ergodicity and mixing are not stated | the flow, ergodicity of the Gauss map, the approach theorem. For the homogeneous case the literature has theorems (Ringström 2001; Béguin 2010; Liebscher and others 2011; Reiterer–Trubowitz 2010) |
| B3 | The Wheeler–DeWitt equation: the quantised constraint of B1 with its time variable, and the table problem as its spatial part | the spatial eigenvalue problem only. "Wheeler–DeWitt" occurs in docstrings; `turok_eq6_wdw` is algebra on `s(1 − s)` | the operator, the choice of ordering as a definition, the separation |
| B4 | Completeness: the Laplacian on `H = L²(tile, dx dy/y²)` with zero on the walls is self-adjoint, its Hecke waves are a complete orthonormal basis, their eigenvalues tend to infinity by Weyl's law | `exists_heckeWave_seq` (infinitely many pairwise orthogonal Hecke waves), `wave_on_half_line` (`Re s = ½`, `(Im s)² ≥ 4π² − ¼`), `Hop_isSymmetric`, `norm_Hop_le`, `Pop_compact`. Not stated: that the `s_j` are distinct or unbounded, completeness, Weyl's law; the even waves; `hypLap_eisensteinE` | self-adjointness, the basis, the count (Selberg's Weyl law in the literature); the even sector with its Eisenstein series if the physics keeps it |
| B5 | Evolution and probability: a conserved positive inner product on solutions of B3 and a unitary evolution in the time variable | nothing (`READ_BILLIARD.md` §2.5) | all of it |
| B6 | The classical limit: the waves' mass equidistributes on the table as `Im s → ∞`, or a trace formula ties the `s_j` to the closed orbits (`bkl_cycle`, lengths `2 log μ`), or Mayer's determinant ties them to the transfer operator | `TraceData.Trace` is a `Prop` taken as hypothesis; `mayer` is a pointwise sum with `mayer_const_zero`, `mayer_one_gauss`; no determinant; `bounce_strip` sets three facts side by side and derives none from another | one of the three as a theorem (in the literature: Lindenstrauss and Soundararajan for equidistribution, Selberg, Mayer 1991) |
| B7 | The named inputs inside the wave theorems | `wave_adelic` takes `(lam p).re ^ 2 < 4 * p`; `ramanujan_iff_symTrivial` reduces it to `SymTrivial` at every `k`, proved at `k = 1`. Nothing is stated about the zeros of a wave's `L`-function beyond the central zero `lambda_one` | Ramanujan–Petersson for the waves (not a theorem of the literature; the notes cite Kim–Sarnak's `7/64`); the wave's `L`-function on its line. The tree's GRH is for Dirichlet, Dedekind, Hecke-character and Artin `L`-functions, not for these |

### C. Root II: the whole metric

| # | Statement | Has | Missing |
|---|---|---|---|
| C1 | More than one point of space: the points coupled through the spatial-gradient terms of the constraint, and the statement that the coupling drops out near the singularity | none. No module has two points (`READ_BILLIARD.md` §7); the `ℍ³` and `ℍ⁵` modules have groups and Hecke operators and no Laplacian, table or wave | the coupled system and the decoupling theorem |
| C2 | The construction: a state space and dynamics for the metric, or the thesis's discrete substrate with a continuum limit that is a metric | none in Lean. The thesis's own list of what is needed (`READ_THESIS.md` §5): a continuum tensor geometry with conserved stress and Bianchi identities; a coupled cell action with a propagating band and a causal metric; the map from the 15-cell operator to `(g, T)`. Its own negatives: no Hecke-equivariant `15 → 8 → 4` reduction exists over `ℚ(√5)`; the `q = 7` channel fails the local Einstein test; the one `Λ` computed from the graph is negative | the construction |
| C3 | The classical limit is A1, with Newton's constant determined | the thesis's action contains the Einstein term by insertion ("rather than deriving it from the graph"); `α_G = (25/27)φ⁻²¹⁴` is "a numerical postdiction", and its Lean is `214 = 2 * 107`, `5² = 25`, `3³ = 27` | the limit theorem and `G` from it |
| C4 | The weak field: the linearisation about flat space is a massless spin-2 field with two polarisations, and Newton's law | `RH.DoubleCopy.gravity q lam := lam ^ 2 - 2 * q` with rapidity-doubling identities; no field, amplitude or propagator | the linearised equations (classical, from A1) and their quantisation |
| C5 | Entropy from a count: the number of states of C2 for a hole is `exp(A/4)` with A3's area | `cardy_eq_area` equates two closed formulas; the thesis's `bekenstein_eq_inverse_sigma1` states `4 = 4` and says it "does NOT claim a derivation". No microstate count | the count |
| C6 | Hawking radiation: the two Bogoliubov relations derived from a quantum field on A2's background | `planck_of_bogoliubov` takes them as hypotheses `A − B = 1`, `A = e^{2πy} B`; `hawkingLaw` is a Boltzmann weight by definition | the field and the derivation (in the literature for Schwarzschild: Fredenhagen–Haag 1990) |
| C7 | Matter and the unification: Yang–Mills on a dynamical metric, and a theorem that carries a Brandt or Hecke object into a four-dimensional theory | OpenAI's `JointExistence` is on fixed flat `Spacetime := EuclideanSpace ℝ (Fin 4)`. `dag/YM_MAP.md`: "no theorem in either repository maps a Brandt object into a 4D gauge theory". `plancherel_ne_wilson` is a theorem against the simplest such map | the map |

## 4. What the proved theorems give toward this

- **RH and GRH.** The statements on holes and horizons that took `RiemannHypothesis` are theorems: `RH.RootFill` (46),
  `RH.ErhFill` (5), `RH.KerrOfRH.kerrPicture`, and `bounce_strip` puts the zeros of `ζ` at half the touch. They are about
  `ζ` in the hole's coordinates. They do not reach B7: no theorem in the tree puts the zeros of a `GL₂` form's
  `L`-function (a wave, or `Δ`) on a line.
- **Yang–Mills existence.** It is the one place in the record where a quantum field theory with infinitely many degrees
  of freedom in four dimensions is constructed: a lattice law, a scaling limit, Wightman's axioms from reconstruction.
  That is the template for C2, and its `ChallengeSpec` is the template for the target of §2. Its spacetime is fixed and
  flat, so it supplies the method and not the metric.
- **The billiard** supplies most of the clauses of Root I after B1, and it derives its half line from a symmetric
  operator and one positivity bound, with no input from `ζ`.
- **The one quadratic** (`X² − λX + q` read as Hecke factor, Kerr horizon, anti-de Sitter horizon, Friedmann turning
  points, de Sitter potential) is proved in every reading. Each reading is an identity for all real parameters
  (`READ_KERR.md` §5.1), so it becomes a statement about gravity when the gravity side is derived by A2–A4 or B1, and not
  before.
- **BSD, abc, Beal, Schanuel**: no statement of the tree joins them to a gravitational law. The joins that exist are to
  the quadratic (`frey_hole_inversion`, `HoleTriple`).

## 5. Named hypotheses still inside existing joins

These are what "unconditionally" removes from theorems the tree already has. None of them supplies A, B1–B6 or C.

| Input | Where it is taken | State |
|---|---|---|
| Ramanujan at every prime level | `HYLevel.hy_level_pages` (`hram`), `IcoLevel.gap` (`L.family.Ramanujan`), the touch gap and boost statements at each level | 16 of the Fermat tree's inputs are still statements only; their proofs are upstream at our pin (`missing_joins` §1; Tom's "Statements only", 2026-11-19) |
| Eichler–Shimura, Jacquet–Langlands at level `N` | `IcoLevel.gap_of_curve` (`hES`), Hartnoll–Yang at level `N` | open here; the gauge reduction to the class set is not built |
| `DeligneDelta`, `CountCL` | the rank-16 and rank-24 rungs | open here |
| Ramanujan–Petersson for the waves | `wave_adelic`, `Unterberger84`, `SymTrivial` | B7 |
| Selberg's trace formula, Mayer's determinant | `TraceData.Trace`, the horn files | B6 |
| `WeakBSD` | `RH.BsdRank` | port at 6,049 of 14,688 |
| the 4D gap | `SmallBox`, `WordLossContraction` | open |

## 6. Where to start, and what it would prove

The shortest path to a theorem whose hypotheses mention Einstein's equations and whose conclusion is arithmetic is
**A1, then A2, then B1**, with B3 and B4 after it. Finished, that chain says: *the quantised vacuum equations near a
homogeneous singularity have as their states the odd Hecke waves of level one, on `Re s = ½`, each with an Euler product
and a functional equation.* That is Hartnoll–Yang's statement as a theorem, and it would be the first join in the record
with a law of gravity on one side. Its real content is B1 (the reduction from the equations) and B4 (completeness); A1
and A2 are definitions and one long calculation.

It would be Root I. Root II's real content is C1–C3, and nothing in the tree or the thesis Lean has started on them.

## 7. Not done, not read

- Nothing was built; `FinalCheck` was not rerun; no axiom output was regenerated.
- No Lean was written. Nothing is filed in `dag/backlog.tsv` or `dag/STATE.md`: no work was started.
- The readings read signatures and definitions, not proofs. Their "Not read" lists are long and exact; the largest gaps
  are thesis Chapters 11 and 12 (emergent general relativity, cosmology and gravity), which are not in this repository,
  about 9,300 of the 11,774 lines of Chapter 4, and most of `FrontierDeSitter`'s lattice files.
- The three readings were made before the full search of the correction above. They searched with `.lake` left out, so
  where one of them says a definition is absent, the correction at the top of this file is what holds.
- The literature attributions in §2 and §3 are from memory.
