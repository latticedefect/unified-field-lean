# Unified Field Lean

Number theory and physics, and the theorems that join them, as one Lean proposition.

[Overview](#overview) · [Hypothesis](#the-hypothesis) · [In pictures](#the-write-up-in-pictures) · [Main results](#main-results) · [By subject](#results-by-subject) · [Organisation](#how-the-project-is-organised) · [Open problems](#open-problems-and-work-in-progress) · [Verifying](#verifying-a-result) · [Credits](#credits)

**In full:** [every milestone](docs/record/milestones.md) · [where each statement stands](docs/record/standing.md) · [the record by subject](docs/record/README.md) · [the notebook](https://latticedefect.github.io/unified-field-lean/notebook.html) · [the overview](https://latticedefect.github.io/unified-field-lean/overview.html)

**New here, or asking an AI about this repository?** Start with [AGENTS.md](AGENTS.md). It includes an MCP server that answers questions about the project without a clone.

## Overview

**Near a cosmological singularity, general relativity becomes number theory.** Three theorems of this repository say how:

- The quantum states of a vacuum universe near its singularity are the Hecke–Maass forms.
- The surface those states live on has its resonances at the nontrivial zeros of `ζ`, under the change of variable `ρ ↦ (ρ − 1)/2`.
- The Hecke operator `T_p` is the sum over the degree-`p` covers of a solution of Einstein's equations.

The reason is classical. Near a spacelike singularity, Einstein's vacuum equations for a homogeneous universe reduce to a billiard in the hyperbolic plane, inside a fundamental domain of `PGL₂(ℤ)`: the billiard of Belinski, Khalatnikov and Lifshitz. That domain is half of the modular surface `PSL₂(ℤ)\ℍ` of number theory, and quantising the billiard gives the Hecke–Maass forms that vanish on its walls. This repository proves the whole chain, from Einstein's equations to a complete basis of quantum states, as one Lean theorem.

The project starts there and goes in three directions.

- **Physics.** From one point of space to a circle of points, where a quantum lattice has Einstein's vacuum equations as its classical limit. Also exact black holes, and lattice Yang–Mills theory at strong coupling.
- **Number theory.** Consequences of the Riemann hypothesis, of the rank part of the Birch and Swinnerton-Dyer conjecture and of the abc conjecture, all of which others have proved in Lean. Also classical theorems on modular forms, formalised here.
- **Connections.** More theorems of the kind above, in which an object of one subject is an object of the other.

**One proposition.** Most of the main results of all three are a single Lean proposition, [`Theory`](Vendor/Whole/Jan01/OneTheory/Theory.lean), proved with no hypothesis. Its build fails unless the proof depends only on Lean's three standard axioms. It has four parts:

- `Numbers`: thirty-eight theorems of number theory, among them the Riemann hypothesis and its forms for Dirichlet `L`-functions and for every number field, Artin's and Dedekind's conjectures, the rank of every elliptic curve over `ℚ` and its parity, Fermat, abc over every number field, Mordell–Weil, the densest packings in 8 and 24 dimensions, Ramanujan's bound at every level, Selberg's theorem, twin primes and prime tuples over `𝔽_q[t]`, and the local Riemann hypothesis of every elliptic curve over `ℚ` at every prime.
- `Physics`: the results in physics, themselves one theorem, [`physics`](Physics.lean).
- `Bridges`: twenty-nine theorems that join the two subjects, most of the [connections](#connections) below among them.
- `Accepted`: seven statements that follow from Lean proofs not compiled here, each as an implication from the statements it uses.

Each part quotes theorems proved elsewhere in the repository. What `Theory` adds is that all of them, and the bridges between them, sit in one statement under one axiom check.

The goal is one theory in the full sense, with each subject derived from the other. The [open problems](#open-problems-and-work-in-progress) list what remains.

Every result below links to its Lean statement, so the exact claim can be read and the proof rebuilt. Proved means checked by Lean's kernel, depending only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## The hypothesis

*This section is a hypothesis about nature. The theorems cited under it are proved. That nature is built this way is not.*

**Space-time is made of rotating black holes in higher dimensions. They fit together as self-dual lattices only in dimensions divisible by eight: 8, 16, 24, 32. The four dimensions we see are the shadow of the first of these with a direction of time added, the lattice `E₈ ⊕ U`, and mass is the part of a light-like charge that lies outside the four.**

1. **The dimensions.** An even self-dual lattice exists only in a dimension divisible by 8 ([`rank_dvd_eight`](Vendor/Whole/Dec24/WittSixteen/RankEight/ThetaN.lean)). There is one in dimension 8, two in 16 and twenty-four in 24 ([`mordellRank8`](Vendor/Whole/Dec24/WittEight/Mordell.lean), [`wittRank16`](Vendor/Whole/Dec24/WittSixteen/Witt.lean), [`niemeier`](Vendor/Whole/Dec24/NiemeierClasses/NiemeierTheorem.lean)). `E₈` and the Barnes–Wall lattices of dimensions 16 and 32 are one lattice, doubled ([`doubling_ladder`](Vendor/Whole/Dec27/DoublingLadder/Ladder.lean)).
2. **Each lattice is a family of black holes.** At every prime `p`, the number of `p`-neighbours of a lattice of dimension `n` is the trace of Frobenius on a Galois representation. Its eigenvalues pair off as the two horizon radii of rotating black holes: `n/2` of them, one extremal and the rest below extremality ([`global_holes`](Vendor/Whole/Dec18/TurokCmHartnollMp/GlobalHoles.lean) in dimension 8, [`ladder_holes`](Vendor/Whole/Dec18/TurokCmHartnollMp/LadderHoles.lean) in 16, 24 and 32). The number below extremality, `n/2 − 1`, is the number of rotation planes of a Myers–Perry black hole in `n` dimensions, which solves Einstein's vacuum equations ([`spin_vertex_myersPerry`](Vendor/Whole/Dec24/PlaneJoins/CascadeSpins.lean)).
3. **A hole is built plane by plane.** Each rotation plane of a Myers–Perry hole is an SU(2) plaquette `U`, and the surface gravity is a sum over the planes, `κr + ½ = Σ (½ tr U)²`. Gluing on one more plaquette gives the hole in two more dimensions ([`temperature_is_plaquettes`](Vendor/Whole/Dec25/WeakCoupling/GluedHole.lean), [`glue_plane`](Vendor/Whole/Dec25/WeakCoupling/GluedHole.lean)).
4. **Space-time is the four-dimensional shadow of `E₈ ⊕ U`.** An even self-dual lattice with one direction of time and a null vector cannot have dimension three to nine, and in ten it is `E₈ ⊕ U` ([`ten_or_more`](Vendor/Whole/Jan01/LightVortex/Forced.lean), [`perfect_ten`](Vendor/Whole/Jan01/LightVortex/Forced.lean)). Its Coxeter symmetry acts as a Lorentz transformation on a four-dimensional Minkowski subspace, cut at an irrational slope: the subspace contains no lattice point, and distinct lattice points have distinct shadows ([`the_shadow`](Vendor/Whole/Jan01/LightVortex/Shadow.lean)). A null lattice vector has a timelike shadow, whose interval is the squared length of the part of the vector outside the subspace ([`shade_split`](Vendor/Whole/Jan01/LightVortex/Shadow.lean)). The smaller that mass, the greater the energy: the squared mass `M²` and the energy `t` of the shadow satisfy `κ ≤ t⁴ (M²/3)³` with one `κ > 0`, so below any energy there is a least mass ([`mass_costs_energy`](Vendor/Whole/Jan01/LightVortex/ChargeNorm.lean), [`least_mass`](Vendor/Whole/Jan01/LightVortex/ChargeNorm.lean)). Among subspaces of this kind, only the four-dimensional one has both gravitational waves and a unique vacuum ([`leaf_dimension`](Vendor/Whole/Jan01/LightVortex/Leaf.lean)). On the Coxeter plane of `E₈` itself, the 240 roots project to eight lengths, thirty roots each, and the second is `φ` times the first ([`e8_masses`](Vendor/Whole/Jan01/LightVortex/Masses.lean), [`golden_mass`](Vendor/Whole/Jan01/LightVortex/Masses.lean)). These are the mass ratios of Zamolodchikov's `E₈` field theory, a result cited and not proved here; the first two were observed in a magnet with the ratio `φ` (Coldea and others, 2010).
5. **The primes act on that space-time.** For an elliptic curve over `𝔽_p`, Frobenius acts on Minkowski space as a boost of rapidity `log p` and a rotation by its angle ([`curve_moves`](Vendor/Whole/Jan01/LightVortex/FourSpace.lean)). All the primes act on the same four dimensions, and different integers act differently ([`carry_injective`](Vendor/Whole/Jan01/LightVortex/FourSpace.lean)). Near a singularity the quantum states of the universe are the Hecke–Maass forms ([`RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean)).

**Not proved:** that nature is made of such holes, that its charges are this lattice, and that space-time is this subspace. The strength of light is derived from four premises about light and matter, `1/α = 137.0359991494…` ([`alpha_chain`](Vendor/Whole/Jan01/OneLagrangian/Derivation.lean)); the premises are not proved. No particle mass is derived yet. The squared shadow masses of the 240 null vectors of lowest energy were computed: the largest is less than 30 times the least, where the squared masses of the known particles span a factor above `10¹¹`. So these are not the known particle masses. The subspace is Boyle and Mygdalas's construction.

## The write-up in pictures

An illustrated account, with interactive figures, is on the project website. It was written quickly. It is easier to follow than this page and less careful, so where the two differ, this page and the Lean are right.

| Page | What it shows |
|---|---|
| [The whole story](https://latticedefect.github.io/unified-field-lean/story.html) | the project on one page |
| [Quantum gravity](https://latticedefect.github.io/unified-field-lean/roots.html) | the first two results under Physics below, with three-dimensional figures |
| [Could gravity have been different?](https://latticedefect.github.io/unified-field-lean/einsteinlaw.html) | Einstein's tensor from symmetry |
| [The Yang–Mills gap](https://latticedefect.github.io/unified-field-lean/yangmills.html) | where the mass gap is proved, and what weak coupling needs |
| [The wave on the modular surface](https://latticedefect.github.io/unified-field-lean/surfacewave.html) | the zeros of `ζ` as a spectrum, and Selberg's theorem |
| [Birch and Swinnerton-Dyer](https://latticedefect.github.io/unified-field-lean/bsd.html) | ranks of elliptic curves, and congruent numbers |
| [Hartnoll and Yang](https://latticedefect.github.io/unified-field-lean/hartnoll.html) | the singularity as a billiard, and its quantum states |
| [The gallery](https://latticedefect.github.io/unified-field-lean/gallery.html) | figures, each tied to a theorem |

## Main results

Each row gives a theorem, its scope and its Lean statement. A dagger † marks a step that uses a result not compiled in this repository, and the scope says which. [Results in full](docs/RESULTS.md) has the complete statements and about a hundred further results.

### Physics

| Theorem | Scope | Lean |
|---|---|---|
| **Quantum states near a singularity are Hecke–Maass forms.** The vacuum Bianchi IX equations reduce to the billiard on `PGL₂(ℤ)\ℍ`. The odd Hecke–Maass forms are a complete basis for its Wheeler–DeWitt equation, with unitary evolution, and they obey Weyl's law with an explicit error. | Homogeneous universes: one point of space | [`RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean)<br>[`table_weyl_law`](Vendor/Whole/Dec24/GravityLaw/WeylLaw/OnTable.lean) |
| **Einstein's vacuum equations are the classical limit of a quantum lattice.** As `ħ → 0`, its states follow every periodic Gowdy vacuum metric, and only vacuum metrics. With only bounded energy assumed, the limit has null radiation as its source. | Metrics that depend on time and one direction of space, inside one fundamental domain. The vacuum case needs states with the energy of the metric's waves and zero total momentum | [`rootIIVacuum`](Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean)<br>[`rootII_light`](Vendor/Whole/Dec31/RipplesLight/RootIILight.lean) |
| **Symmetry forces Einstein's tensor.** In four dimensions, a Lorentz-equivariant law that is a 3-form in the frame and the curvature is `α(Ric − ½Rg) + λg`. Linearity in the curvature is proved, not assumed. | The constants `α` and `λ` stay free | [`natural_einstein`](Vendor/Whole/Jan01/FromSymmetry/FluxEmpty.lean) |
| **SU(N) lattice Yang–Mills theory has a mass gap and confines, at strong coupling.** In four dimensions, for every `N ≥ 2`: a spectral gap uniform in the volume, and Wilson's area law. | Gap: `β ≤ 11/25` for SU(2), `β < N²/40` for `N ≥ 3`. Area law: `β < N²/24`. Weak coupling and the continuum are open | [`gap_ranges`](Vendor/Whole/Dec31/CurvatureGap/Gap.lean)<br>[`wilson_loop_area`](Vendor/Whole/Dec31/CurvatureGap/Loop.lean) |
| **Exact black holes, and Hawking radiation.** The Kerr metric solves Einstein's vacuum equations, and so do the Myers–Perry metrics, its analogues in every higher even dimension, with any spins. Kerr's horizon radiates at temperature `κ/2π`, with Planck's spectrum for scalar quanta and Fermi's for massless quanta of spin ½, and it obeys the first law. | Free fields on a fixed background; Kerr below extremality | [`kerr_isVacuum`](Vendor/Whole/Dec24/GravityLaw/KerrVacuum/Vacuum.lean)<br>[`mpMetric_isVacuum`](Vendor/Whole/Dec24/GravityLaw/MyersPerryVacuum/Vacuum.lean)<br>[`hawking_metric`](Vendor/Whole/Dec24/GravityLaw/Bogoliubov.lean)<br>[`first_law_of_metric`](Vendor/Whole/Dec24/GravityLaw/Horizon.lean)<br>[`hole_spin_half`](Vendor/Whole/Jan01/Pauli/Hole.lean) |
| **Dirac's and Maxwell's equations from one action.** On a four-dimensional lattice, one action is stationary in the electron field exactly when Dirac's equation holds, and in the phases of light exactly when Maxwell's equation holds with the electron's current as its source. As the spacing tends to zero the second becomes `∂_ν F_μν = j_μ`, up to the coupling. | Classical fields, with time as one of four Euclidean directions. The coupling is put in | [`dirac_of_action`](Vendor/Whole/Jan01/OneLagrangian/Action.lean)<br>[`maxwell_of_action`](Vendor/Whole/Jan01/OneLagrangian/Action.lean)<br>[`maxwell`](Vendor/Whole/Jan01/OneLagrangian/Limit.lean) |
| **The gravitational waves of two bodies, and the orbit that pays for them.** From Einstein's first-order equations with two Newtonian bodies on Kepler's circle as the source: the quadrupole formula, and the energy carried off, `(32/5)(m₀m₁)²(m₀ + m₁)/r⁵`. The part of their own field that is odd in time pulls them together at the rate that this energy asks, `r(t) = r₀(1 − t/S)^{1/4}` with `S = 5r₀⁴/(256 m₀m₁(m₀ + m₁))`. | First order in the field and wide circular orbits, with explicit orders of error. Not the merger | [`pair_quadrupole`](Vendor/Whole/Jan01/PairWaves/Pair.lean)<br>[`pair_loss`](Vendor/Whole/Jan01/PairWaves/EnergyLoss.lean)<br>[`bodies_spiral`](Vendor/Whole/Jan01/PairWaves/Spiral.lean) |
| **Black holes at rest.** Any number of black holes at rest on a line is an exact solution of Einstein's vacuum equations off the axis. None stays there by itself, and the force between two is exactly `m₀m₁/(d² − (m₀ + m₁)²)`. Bodies with as much charge as mass rest anywhere with nothing between them, as an exact solution of Einstein's and Maxwell's equations. | The force is read off the angle round the axis between the holes. Weyl's and Majumdar and Papapetrou's solutions, formalised here | [`holes_empty`](Vendor/Whole/Jan01/ShrinkingPair/TwoHoles.lean)<br>[`two_push`](Vendor/Whole/Jan01/ShrinkingPair/TwoHoles.lean)<br>[`balanced_bodies`](Vendor/Whole/Jan01/ShrinkingPair/Balanced.lean) |

### Number theory

| Theorem | Scope | Lean |
|---|---|---|
| **Congruent numbers.** Every squarefree `n ≡ 5, 6, 7 (mod 8)` is the area of a right triangle with rational sides. | No hypothesis. Uses OpenAI's rank theorem; the implication is due to Stephens (1975) | [`isCongruent_of_mod_eight`](Vendor/Whole/Dec25/CongruentNumbers/SixModEight.lean) |
| **The rank of an elliptic curve.** The sign of the functional equation of `L(E, s)` is `(−1)^rank`. The Birch–Swinnerton-Dyer asymptotic `∏_{p ≤ x} N_p/p ~ C (log x)^rank` holds exactly when `Σ_{n ≤ x} Λ_E(n)/√n = o(√x log x)`. | Every elliptic curve over `ℚ`. Uses OpenAI's rank theorem. Whether the asymptotic holds is open | [`sign_eq_neg_one_pow_rank`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean)<br>[`deepRHCentre_iff_conrad`](Vendor/Whole/Jan01/CurveSatoTate/Law.lean) |
| **The zeros of `ζ` as a spectrum.** The eigenvalues of the Lax–Phillips generator of the modular surface are exactly `(ρ − 1)/2`, for `ρ` the nontrivial zeros. | Holds without the Riemann hypothesis, which becomes: every eigenvalue has real part `−¼` | [`surface_isEigen_iff_zeta`](Vendor/Whole/Dec30/WaveSystem/ModularSpectrum.lean) |
| **Selberg's theorem.** Even Hecke–Maass forms exist, and there are infinitely many even cusp forms: at least `cT² − CT log T − 1` below height `T`. | Level one | [`even_waves`](Vendor/Whole/Dec30/WaveSystem/Bump/Selberg.lean)<br>[`even_cusp_count`](Vendor/Whole/Dec30/WaveSystem/TrackL4/Count.lean) |
| **Supersingular curves at every prime level.** For their Hecke operators: the Jacquet–Langlands correspondence with `S₂(Γ₀(p))`, Ramanujan's bound, Serre's equidistribution law and Eichler's trace formula. | Weight 2. Classical theorems, formalised here on Anthropic's Fermat library | [`brandt_hecke_exact_every_level`](Vendor/Whole/Dec29/RHPhysics/HeckeLattice.lean)<br>[`ramanujan_every_level`](Vendor/Whole/Dec23/FltInputs/EveryLevel.lean)<br>[`serreMoments_supersingular`](Vendor/Whole/Dec27/PastExtremal/EntryMult.lean)<br>[`eichler_trace_formula`](Vendor/Whole/Jan01/EichlerTrace/Assembly.lean) |
| **Primes in arithmetic progressions.** A square-root error term with one constant for every modulus; the Bombieri–Vinogradov theorem; and infinitely many pairs of primes at most 246 apart. † | From the Riemann hypothesis for Dirichlet `L`-functions. † The last step is Polymath's theorem, in AxiomMath's Lean proof | [`psiAP_bound_uniform`](Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean)<br>[`bombieriVinogradov`](Vendor/Whole/Jan01/BoundedGaps/BV.lean)<br>[`prime_gap_le_246`](Vendor/Whole/Jan01/BoundedGaps/Gaps.lean) |
| **abc over imaginary quadratic fields,** uniformly in the field, with error `A(1 + log \|disc F\|)^201`. | A second proof, independent of Alpöge's for all number fields | [`relativeAbc_imagQuadratic_201`](Vendor/Whole/Dec25/NumberFieldAbc/OnePlaceProbes.lean) |
| **Twin primes and ranks.** The parity input of the twin prime problem holds: `μ(m² − 1)` averages to zero. † It says that the Frey curves `y² = x(x − n)(x + 2)` have even rank as often as odd, counted with the sign `(−2/n)`. † | Not a proof of the twin prime conjecture. † Uses OpenAI's two-point Chowla theorem and the classical formula for local root numbers | [`twinParityZ`](Vendor/Whole/Jan01/TwinParity/Close.lean)<br>[`twin_parity_nodes`](Vendor/Whole/Dec30/FreyChain/Chain.lean)<br>[`frey_ranks_average`](Vendor/Whole/Jan01/TwinParity/Joins.lean) |
| **Prime tuples over `𝔽_q[t]`** (Bary-Soroker's theorem). For `m` distinct shifts of degree less than `n`, the number of monic `f` of degree `n` with every `f + hᵢ` irreducible is `qⁿ/nᵐ`, with an explicit error of order `q^{n − ½}`. This is the Hardy–Littlewood count for polynomials. | Every degree `n ≥ 2`, in characteristic greater than `n` | [`prime_tuples_every_degree`](Vendor/Whole/Jan01/PrimeTuples/Assembly.lean) |
| **Theta series on `Γ₀(N)`** (Schoeneberg's theorem). The theta series of an even integral lattice of even rank `n` transforms as a modular form of weight `n/2` on `Γ₀(N)`, with the quadratic character of `(−1)^{n/2} \|L*/L\|`. The same holds with harmonic coefficients. | Every even rank. A classical theorem, formalised here | [`theta_multiplier`](Vendor/Whole/Jan01/LevelTheta/Multiplier.lean)<br>[`theta_multiplierP`](Vendor/Whole/Jan01/LevelTheta/Harmonic.lean) |
| **Symmetric powers.** Every symmetric power of an odd Hecke–Maass form is a cusp form on `GL_{m+1}` over `ℚ`. † | Level one. † Uses theorems of constantterm/gln | [`wave_powers`](Vendor/Whole/Dec31/WavePowers/WavePowers.lean) |
| **Rankin–Selberg zeros.** For any two odd Hecke–Maass forms, `L^S(s, ψ₁ × ψ₂)` has all its zeros in `Re s > 0` on the line `Re s = ½`. † The step proved here has no hypothesis: every cuspidal representation of `GL_n`, `n ≥ 2`, over a number field in constantterm/gln's Lean is one in OpenAI's, with the same Satake parameters. | Level one. † Uses OpenAI's grand Riemann hypothesis for `GL_n` and theorems of constantterm/gln, both proved in Lean and not compiled here | [`wave_pair`](Vendor/Whole/Jan01/CuspBridge/WaveRS.lean)<br>[`globalRep_cusp_of`](Vendor/Whole/Jan01/CuspBridge/Irred.lean)<br>[`satakeMatch_unique`](Vendor/Whole/Jan01/CuspBridge/SatakeUnique.lean) |
| **Prime pairs at almost every gap.** `Σ_{h ≤ x} (Σ_{n ≤ x − h} Λ(n)Λ(n + h) − 𝔖(h)(x − h))² ≤ C x^{11/4} log¹⁶ x`, with `𝔖(h)` the Hardy–Littlewood constant. So all but `C x^{3/4} log¹⁶ x` of the even `h ≤ x/2` are differences of two primes up to `x`. | From the proved Riemann hypothesis for Dirichlet `L`-functions. It says nothing about one given gap | [`almost_every_gap`](Vendor/Whole/Jan01/AlmostEveryGap/Assembly.lean)<br>[`prime_pairs_almost_every_gap`](Vendor/Whole/Jan01/AlmostEveryGap/Assembly.lean) |
| **Selberg's eigenvalue conjecture.** Every nonzero Maass cusp form of weight 0 on `Γ₀(N)` has a real eigenvalue `λ ≥ ¼`. † | Every level `N` and every character. † Uses a theorem of constantterm/gln | [`selberg_quarter`](Vendor/Whole/Jan01/GLnSelberg/Quarter.lean) |
| **Erdős problems on squarefree and powerful values.** For irreducible `f ∈ ℤ[X]` of degree `k > 3` with no fixed `(k − 2)`-th power divisor, `f(n)` is `(k − 2)`-power-free infinitely often, and `n⁴ + 2` is squarefree infinitely often (978 (ii), (iii)). The moments of the gaps between squarefree numbers converge for every exponent (145), and the gaps are `≪ s_n^ε` (208 (i)). The powerful part of a product of consecutive integers is at most `n^{2+o(1)}` (367 (i), 935 (i), (iii)). † | In Formal Conjectures' words. † Uses OpenAI's power-free values, Alpöge's explicit abc consequences, and the tree's abc with the abc implications Formal Conjectures cites | [`erdos_978_parts_ii`](Vendor/Whole/Jan01/PowerFreeValues/Erdos978.lean)<br>[`erdos_145`](Vendor/Whole/Jan01/AbcErdos/SquarefreeGaps.lean)<br>[`erdos_367_parts_i`](Vendor/Whole/Jan01/AbcErdos/PowerfulParts.lean) |
| **Twin Frey curves on half the odd numbers.** At least `X/4 − O(√X)` odd `n ≤ X` have `n(n + 2)` squarefree, and at each of them the twin parity `μ(n)μ(n + 2)` is `±1` and is the product of the node signs of `y² = x(x − n)(x + 2)`. | No hypothesis | [`twin_nodes_count`](Vendor/Whole/Jan01/TwinSquarefree/Join.lean) |

### Connections

```mermaid
flowchart LR
  RH["<b>Proved by others</b><br/>Riemann hypothesis and its extensions"]
  FLT["<b>Proved by others</b><br/>Modular curves, from the Fermat library"]
  BSD["<b>Proved by others</b><br/>Birch–Swinnerton-Dyer rank part; abc over ℚ"]

  HM["<b>Number theory</b><br/>Hecke–Maass forms and the modular surface, with the zeros of ζ"]
  RAM["<b>Number theory</b><br/>Ramanujan's bound at every prime level"]
  CN["<b>Number theory</b><br/>Elliptic curves: ranks, congruent numbers, Frobenius angles"]
  OL["<b>Physics</b><br/>One-link law of lattice gauge theory"]

  B9["<b>Physics</b><br/>Quantum states near the singularity"]
  GOW["<b>Physics</b><br/>Einstein's equations from a quantum lattice, ħ → 0"]
  YM2["<b>Physics</b><br/>SU(2) Yang–Mills in two dimensions"]
  GAP["<b>Physics</b><br/>SU(N) mass gap in four dimensions, strong coupling"]
  SHA["<b>Physics</b><br/>Four dimensions as a shadow of E₈"]

  NS["<b>Open</b><br/>Quantum gravity with no symmetry"]
  WC["<b>Open</b><br/>Weak coupling and the continuum"]

  RH --> HM
  FLT --> RAM
  HM ===|A| B9
  HM ===|B| GOW
  HM ===|"C †"| YM2
  RAM ===|D| GAP
  HM ===|E| SHA
  GOW -.-> NS
  GAP -.-> WC
  BSD --> CN
  CN ===|F| OL

  classDef input fill:#e8eef7,stroke:#4a6fa5,color:#111
  classDef nt fill:#e6f4ea,stroke:#2e7d32,color:#111
  classDef ph fill:#fff4e0,stroke:#b26a00,color:#111
  classDef open fill:#fdecea,stroke:#c62828,color:#111,stroke-dasharray:4 3
  class BSD,RH,FLT input
  class CN,HM,RAM nt
  class B9,GOW,YM2,GAP,SHA,OL ph
  class NS,WC open
```

Arrows run from a result to what is built on it; dotted arrows lead to what is open. The thick lines A to F are theorems that join number theory to physics. G is in the table and not drawn.

| | Theorem | Scope | Lean |
|---|---|---|---|
| **A** | The quantum states near the singularity are the odd Hecke–Maass forms: the first result under Physics. | One point of space | [`RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean) |
| **B** | **Hecke operators are sums over covers.** The degree-`p` covers of a Gowdy solution of Einstein's equations are again solutions, and the sum of a wave over them is the Hecke operator `T_p`. | Every prime `p` | [`cover_isGowdySolution`](Vendor/Whole/Dec24/GravityLaw/HoleCover.lean)<br>[`coverOp_eq_heckeOp`](Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean) |
| **C** | **Hecke eigenvalues give a Yang–Mills area law.** Averaged over the primes with Wilson's weight, the eigenvalues of distinct Hecke–Maass forms give Wilson's area law for SU(2), at every coupling. † | Two dimensions. † Uses theorems of constantterm/gln | [`area_law_from_the_billiard`](Vendor/Whole/Dec31/DistinctWaves/Waves.lean) |
| **D** | **One spectral condition.** An operator, normalised so that its top eigenvalue is `q + 1`, satisfies it when every other eigenvalue has `λ² ≤ 4q`, that is, `λ = √q · tr U` for some `U` in SU(2). It holds for the supersingular Hecke operators at every level (Ramanujan's bound), for every elliptic curve over `ℚ` at every prime (Hasse's bound), for `Δ` (Deligne's bound) and for the Hecke–Maass forms. † The four-dimensional lattice satisfies it strictly at strong coupling, and the open Yang–Mills gap is exactly this condition at every coupling. | Each case has its own proof. None follows from another. † `Δ` and the Hecke–Maass forms use theorems of constantterm/gln | [`every_level_root`](Vendor/Whole/Dec27/PastExtremal/Root.lean)<br>[`curve_strictRoot`](Vendor/Whole/Jan01/OneTheory/CurveRoot.lean)<br>[`band_iff_link`](Vendor/Whole/Jan01/OneTheory/CurveRoot.lean)<br>[`everywhere`](Vendor/Whole/Jan01/OneTheory/Everywhere.lean)<br>[`open_gap_iff`](Vendor/Whole/Jan01/OneTheory/Everywhere.lean) |
| **E** | **Four dimensions as a shadow.** Minkowski space lies in the ten dimensions of the lattice `E₈ ⊕ U`, with its own metric, and the projection onto it forgets nothing: one light ray in it determines every continuous function on the ten-torus, and distinct lattice points have distinct shadows. Nonzero null lattice vectors have timelike shadows. Counted by energy, the null vectors that meet a fixed one once have the zeta function `240 ζ(s) ζ(s − 3)`, and `n` is prime exactly if `240(n³ + 1)` of them have energy `n`; their shadows are as many, all in one light cone. The lattice is forced: an even self-dual lattice with one time direction and a null vector has dimension `2 (mod 8)`, and in dimension ten it is `E₈ ⊕ U`. | No hypothesis. The construction is Boyle and Mygdalas's; that space-time is this shadow is their proposal, not a theorem | [`the_shadow`](Vendor/Whole/Jan01/LightVortex/Shadow.lean)<br>[`shadows_count_primes`](Vendor/Whole/Jan01/LightVortex/TimeCount.lean)<br>[`light_zeta`](Vendor/Whole/Jan01/LightVortex/TimeCount.lean)<br>[`forced_shadow`](Vendor/Whole/Jan01/LightVortex/Forced.lean) |
| **F** | **Frobenius angles sample a lattice gauge law.** For every elliptic curve over `ℚ`, the Frobenius angles at the primes, weighted by Wilson's weight, converge to the one-link law of the curve's angle group, at every coupling. | One link. Uses the equidistribution of Frobenius angles in OpenAI's rank proof | [`curve_wilson`](Vendor/Whole/Jan01/CurveSatoTate/Curves.lean) |
| **G** | **Horizons of higher-dimensional black holes.** For any finite set of primes there is a vacuum Myers–Perry black hole whose horizon angular velocities are proportional to their logarithms. There is another whose ten angular velocities are the coordinates of a null vector of `E₈ ⊕ U`. In both, the horizon flow is dense in its torus. | Dimension `2n + 2` for `n` primes, and 22 for `E₈ ⊕ U` | [`height_spacetime`](Vendor/Whole/Jan01/LightVortex/OneClock.lean)<br>[`ray_hole`](Vendor/Whole/Jan01/LightVortex/Leaf.lean) |

`Theory` has more bridges than these. The rest are on [the results page](docs/RESULTS.md#number-theory-and-physics-together).

## Results by subject

The results behind the tables above, in more detail and with the rest of their theorems. The twelve subjects, and their order, are those of [the architecture](docs/ARCHITECTURE.md#by-subject). Each has its mathematics, its physics, and between them the joins, where number theory and physics meet: theorems in which an object of the one is an object of the other.

### The idea

**One quadratic at each prime.** At a prime `q` take `X² − λX + q`. Its two roots are the two Frobenius roots at `q`, the two sides `q^s` and
`q^(1−s)` of an Euler factor, and twice the two horizons of a spinning black hole of mass `λ/4` and spin `√q/2`. The inequality `λ² ≤ 4q` is
Ramanujan's bound, Hasse's bound, "the hole does not have two horizons", "the mode is inside the light cone" and "the zero lies on `Re s = ½`", all at
once. Each reading is a theorem. They show one algebra behind several subjects. They do not say that a lattice is a black hole.

**One step.** At each prime there is a step that sends a lattice to its neighbours, or a supersingular curve to the curves one isogeny away. One state
is left alone by every step, the uniform one, and it plays the part of the vacuum and of light. Everything else is matter, and what counts is how much a
step shrinks it. On the networks of curves that is Ramanujan's bound. For a lattice gauge theory it is the mass gap. For the zeta function it is that the
zeros lie on the line. After adding one plane to the lattice, the step at `p` is a Lorentz boost of rapidity `log p` ([`RH.D16Rung.map_nbrIso`](Vendor/Whole/Dec24/D16Rung/Rank18.lean)).

**One balance.** A shtuka is the object behind the Langlands correspondence over function fields: a bundle changed at a few points, the change balanced,
with Frobenius acting on it. For all of ℚ at once we know of no published definition. The candidate here is a lattice changed at one prime, balanced in
degree with infinity as a place, with a Frobenius equation. Read on the loops of the primes, the balance says that the lattice comes back to its place: each change at a prime is
a turn of the loops, infinity is the flow that runs along them, and when the change is balanced the two cancel on every loop at once ([`RH.MeetIntegers.ArakelovTime.balancedInf_seat`](Vendor/Whole/Dec31/MeetIntegers/Arakelov.lean)).
Three of the big proofs end on this one quantity, the arithmetic degree of a lattice: the flag in Beal, the common quotient in the rank of an elliptic curve, and Frey's lattice in abc, where Szpiro's inequality is a bound on it
([`RH.MeetIntegers.IntegerLegs.flag_arakelov`](Vendor/Whole/Dec31/MeetIntegers/IntegerLegs.lean), `quot_arakelov`, `frey_arakelov`). For the zeros of `ζ` the product formula that OpenAI's proof runs on is, over `ℚ`, a bound by the same quantity: what a tensor loses at the primes is at most minus the degree of the line through it, on any number of sites and over every number field ([`RH.ZerosBalance.zeros_arakelov`](Vendor/Whole/Jan01/ZerosBalance/ZerosBalance.lean), `RH.ZerosBalance.Fields.zeros_arakelov_field`, `field_balance`). And it is the law of a charge: put the legs and infinity on a network, one arrow from each leg to infinity, and the balance is Gauss's law there, the law the tree proves for colour and for the momentum of a Gowdy universe ([`RH.ZerosBalance.Gauss.one_law`](Vendor/Whole/Jan01/ZerosBalance/Gauss.lean)). What each leg changes is carried along its arrow to infinity. On the Hecke network the degree of the lattices is the potential: Kneser's steps need nothing from infinity, while each supersingular step loses `2 log q` at its prime, no potential on the classes accounts for it, and infinity carries exactly that flux ([`RH.ZerosBalance.Hecke.no_finite_potential`](Vendor/Whole/Jan01/ZerosBalance/Hecke.lean), `supersingular_loops`). At `11`, where there are two supersingular curves, the network is built as lattices: two classes of ideals and the six ideals of norm `2` between them, and the finite losses have no potential on the two classes ([`RH.ZerosBalance.Eleven.eleven`](Vendor/Whole/Jan01/ZerosBalance/Eleven.lean)). Those six are all the ideals of norm `2` between the classes ([`exhaustive`](Vendor/Whole/Jan01/ZerosBalance/Exhaust.lean)), and the two classes are the curves `j = 1728` and `j = 0`: the arrows are FLT's `2`-isogenies between them ([`classes_are_curves`](Vendor/Whole/Jan01/ZerosBalance/Curves.lean)). At `3` the same holds with eight arrows, and the matching found at `2` carries it ([`classes_are_curves3`](Vendor/Whole/Jan01/ZerosBalance/ThreeCurves.lean)). And `O` is the endomorphism ring of the curve `j = 1728` ([`end_eq_O`](Vendor/Whole/Jan01/ZerosBalance/Deuring.lean)), the left order of `I` that of `j = 0` ([`end_eq_leftOrder`](Vendor/Whole/Jan01/ZerosBalance/JZero.lean)).

**One table.** Near a singularity a universe moves as a ball on the modular table `PGL₂(ℤ)\ℍ`. Its quantum states are the Hecke waves of number theory,
and the Hecke operator at `p` is a sum over the covers of degree `p` of a solution of Einstein's equations.

[The dictionary](docs/record/dictionary.md) sets the three languages side by side, one row to an identity, and [the claims](docs/record/claims.md) say
what we think it means, each kept apart from what is proved under it.

[The minor milestones](docs/record/milestones.md#minor-milestones) have about a hundred more.

### Gravity and the waves

From Einstein's equations to the quantum waves near a singularity, black holes, Root I and Root II. [The record](docs/record/gravity.md)

**Math**

*This project's own*

- **The symmetric square of every odd Hecke wave is entire** ([`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`](Vendor/Whole/Dec25/SymSqEntire/Shimura/Proved.lean)).
  [Gravity and the waves](docs/record/gravity.md)

**The joins**

- **The quantum states of a vacuum universe near its singularity are the odd Hecke–Maass forms.** They are a complete basis for the Wheeler–DeWitt equation on the billiard's table, `PGL₂(ℤ)\ℍ`. [`RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean)
- **Hecke operators from Einstein's equations.** A space-time with two commuting symmetries carries a torus. Its covers of degree `p` are again solutions of Einstein's equations, `log p` earlier in time, and the sum of a wave over them is the Hecke
  operator at `p`. The sum over all covers is the wave times its `L`-function ([`RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp`](Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean), `wave_cover_sum`).
- **The black hole of a prime.** Between its horizons a Kerr black hole is such a space-time, and the shape of its torus traces a path on the modular table ([`RH.GravityLaw.KerrTorus.kerr_interior_torus`](Vendor/Whole/Dec24/GravityLaw/KerrTorus.lean)). For the hole whose horizons are in the ratio `p`, the inner end of the
  path is the degree-`p` cover of the outer end (`inner_horizon_cover_rung`), and the path closes up on a geodesic given by a Pell equation ([`RH.GravityLaw.HoleBilliard.period_eq_arcosh`](Vendor/Whole/Dec24/GravityLaw/HoleBilliard.lean)).
- **An answer to a question of Hartnoll and Yang.** The local factors of an odd Hecke wave never glue to one global character
  ([`RH.BilliardBound.HeckeWave.no_global_character`](Vendor/Whole/Dec22/HartnollAdelic/WaveNoGlue.lean)). [Their page](https://latticedefect.github.io/unified-field-lean/hartnoll.html)
- **For any finite set of primes, a vacuum black hole whose horizon turns at their logarithms.** For distinct primes `p₁, …, pₙ` there is a Myers–Perry metric in `2n + 2` dimensions, a solution of Einstein's vacuum equations, whose `n` horizon angular velocities are `κ log pᵢ`, and whose horizon flow is dense in the torus
  of its angles, returning near every point at arbitrarily late times ([`RH.LightVortex.height_spacetime`](Vendor/Whole/Jan01/LightVortex/OneClock.lean), no hypothesis). It rests on Kronecker's and Weyl's theorems for any number of rates, proved here (`visits`, `time_mean`).
- **The hole of a prime is round in every even dimension.** At fixed mass, the hole that Frobenius glues at a prime in dimension `D = 2c + 2 ≥ 4` is unstable in its size and in nothing else ([`frobenius_round`](Vendor/Whole/Jan01/HoleSheet/Sheet.lean)), while from six dimensions on a hole with one large enough spin flattens without limit (`one_flattens`).

**Physics**

*Quantum gravity*

- **The whole chain**, from Einstein's vacuum equations near a singularity to the billiard on `PGL₂(ℤ)\ℍ` and its complete basis of waves, is one
  theorem of 45 clauses with no hypothesis ([`RH.GravityLaw.Root.RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean)).
- **Root II: quantum lattices of tables and Einstein's equations, in both directions, with no hypothesis** ([`RH.GravityLaw.EinsteinLimit.rootIIJoint`](Vendor/Whole/Dec30/EinsteinLimit/Only.lean)). A Gowdy universe is a circle of points, each a ball on the modular table that
  pulls on its neighbours; its metric has two waves, `P` and `P'`. Quantise the lattice of `⌈ħ^(−1/49)⌉ + 1` such points with Planck's constant `ħ` and no renormalisation. As `ħ → 0`:
  - every periodic Gowdy solution of Einstein's vacuum equations is followed by unit states of bounded energy, for as long as its points stay in one copy of the table (`everySolution_rate`);
  - whatever periodic metric such states follow there solves Einstein's equations for `P` and `P'` (`onlySolutions_rate`). With the evolution frozen this is false (`frozen_onlySolutions_fails`).

  The second direction is a symmetry. Two motions of the half plane, `z ↦ z + s` and `z ↦ e^s z`, move all the points together and leave the lattice unchanged. Their two currents are conserved, and in the limit the two
  conservation laws are Einstein's two equations (`fieldEquations_of_weakLaw`). The lattice does not know the equations for the third function `λ`, among them the momentum constraint, so what is followed need not be a vacuum
  metric (`followed_not_vacuum`).

  **All of Einstein's vacuum equations** ([`RH.GravityLaw.EinsteinLimit.rootIIVacuum`](Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean), no hypothesis). The momentum constraint is a condition on the states. Ask that their energy above the lowest tends to that of the
  metric's waves, so that they carry no ripples the fields do not see, and that their total momentum round the circle tends to zero. Such states follow every Gowdy vacuum metric in the table (`everyVacuum_rate`), and what
  they follow is, with some periodic `λ`, a solution of all of Einstein's vacuum equations (`onlyVacuum_rate`).
- **The continuum of points, for every wave system, with no hypothesis.** At small coupling the circle of tables moves as a free closed string, and its
  renormalised vertex operators `cos(p_v log height / g_n)`, `p_v = 1/(v + 1)`, have the two uniform bounds and, in every limit, the clauses SpeedOne,
  Interacting and Clustering ([`RH.GravityLaw.FreeString.continuumCore`](Vendor/Whole/Dec30/FreeString/Core.lean)). The limit has a Hilbert space with a cyclic vacuum and a unitary evolution
  (`circleExistence`). On constantterm/gln's statements Root I's inputs are then Lindenstrauss's theorem alone (`rootIInputs_iff_area`), and Root II at a fixed `ħ` is
  its Gowdy half (`rootII_iff`, `rootIIRen_iff`). The limit is one massless free field: it has no mass gap (`no_mass_gap`), and its one massless wave is
  the network's light, the wave that is the same at every table (`light_on_tables`, `cm_is_light`).

[The rest of Root II](docs/record/milestones.md#major-milestones): with light as the source, superpositions of universes, and universes that cross the walls of the table.

*General relativity*

- **Gravity's law is Einstein's, from symmetry.** Let a law say a number for each direction of the frame and each three directions of space-time. If it is a form and turns with the Lorentz frame, it is `α (Ric − ½ R g) + λ g` ([`RH.FromSymmetry.natural_einstein`](Vendor/Whole/Jan01/FromSymmetry/FluxEmpty.lean)), and if it reads the curvature at all, it is zero exactly if `Ric = c g` (`natural_empty`).
  That it is linear in the curvature, the `−½` and conservation are results, not assumptions. And only in four dimensions can empty space carry a wave while every such law, built from responses of any order, has one empty space among those of constant curvature ([`RH.CascadeBoxes.only_four_all`](Vendor/Whole/Dec31/CascadeBoxes/OnlyFourAll.lean)).
- **The Kerr metric solves Einstein's vacuum equations** ([`RH.GravityLaw.KerrVacuum.kerr_isVacuum`](Vendor/Whole/Dec24/GravityLaw/KerrVacuum/Vacuum.lean)); Hawking's radiation from it, with neither of its
  two relations assumed ([`RH.GravityLaw.Bogoliubov.hawking_metric`](Vendor/Whole/Dec24/GravityLaw/Bogoliubov.lean)); the first law of its horizon, every quantity taken from the metric
  ([`RH.GravityLaw.Horizon.first_law_of_metric`](Vendor/Whole/Dec24/GravityLaw/Horizon.lean)).
- **Ringström's theorem**: the past attractor of every generic vacuum Bianchi IX universe lies in the Mixmaster attractor ([`RH.ColeyProblems.ringstrom`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean));
  the Penrose inequality on the Kerr family, `8πM² ≤ A ≤ 16πM²` ([`RH.ColeyProblems.penrose_kerr`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean)); Christodoulou's irreducible mass
  ([`RH.PenroseProcess.christodoulou`](Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean)); no overspinning of an extremal Kerr hole by scalar waves at first order, and the Newtonian limit of Einstein's
  equations to first order ([`RH.ColeyProblems.no_overspin`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean), `newtonian_limit`).
- **The gravitational waves of two bodies.** With Newton's bodies as the source, Einstein's first-order equations give the quadrupole formula ([`einstein_with_source`](Vendor/Whole/Jan01/PairWaves/Quadrupole.lean), [`pair_quadrupole`](Vendor/Whole/Jan01/PairWaves/Pair.lean)), the energy carried off ([`pair_loss`](Vendor/Whole/Jan01/PairWaves/EnergyLoss.lean)),
  and a tone that rises by the power `11/3` until the orbit ends ([`chirp`](Vendor/Whole/Jan01/PairWaves/Inspiral.lean), `inspiral_ends`). The half of their own field that is odd in time pulls on them by `2/5` of the fifth change of their second moment ([`own_tide`](Vendor/Whole/Jan01/PairWaves/OwnTide.lean)), and under it and Newton's force they spiral in as the energy asks ([`bodies_spiral`](Vendor/Whole/Jan01/PairWaves/Spiral.lean)).
- **Equal bodies in a ring send no quadrupole wave.** Three or more equal bodies have a motion under Newton's force that lasts for ever and sends none in any direction ([`silent_ring`](Vendor/Whole/Jan01/ShrinkingPair/Ring.lean)).
- **Bodies at rest in the exact equations.** For bodies at rest on a line Einstein's vacuum equations are Laplace's equation for Newton's potential and a second function that follows from it ([`weyl_vacuum_iff`](Vendor/Whole/Jan01/ShrinkingPair/Weyl.lean)). Any number of black holes on a line is such a solution ([`holes_empty`](Vendor/Whole/Jan01/ShrinkingPair/TwoHoles.lean)), none of them stays at rest by itself (`nobody_rests`),
  and the force between two is `m₀m₁/(d² − (m₀ + m₁)²)`, Newton's far apart (`two_push`, `newton_far`). With charge it is `(m₀m₁ − q₀q₁)/(d² − (σ₀ + σ₁)²)`, `σ² = m² − q²`, for equal charge on each unit of mass ([`charged_force`](Vendor/Whole/Jan01/ShrinkingPair/ChargedHoles.lean)). At charge equal to mass the bodies rest anywhere, any number of them ([`balanced_bodies`](Vendor/Whole/Jan01/ShrinkingPair/Balanced.lean)).
- **Bodies side by side at the speed of light** do not pull on each other, and any number of them is an exact vacuum solution ([`bodies_empty`](Vendor/Whole/Jan01/ShrinkingPair/SideBySide.lean), `side_by_side`). Space is empty exactly where the force across is a holomorphic function (`empty_iff_holomorphic`).
- **A speed limit takes the flight away and brings in a fall.** With Newton's force and a speed limit `c`, six bodies can fly to infinity in finite time exactly when two bodies almost never fall together, and both mean that `c` is infinite ([`flight_or_fall`](Vendor/Whole/Jan01/ShrinkingPair/PairFalls.lean), `fall_iff_limit`).
- **A charge run backward in time is the opposite charge,** in every metric and every field ([`backward_is_anti`](Vendor/Whole/Jan01/ShrinkingPair/PairMaking.lean)). Near a charged hole a pair costs nothing somewhere outside exactly if the charge times the potential of its edge is more than one rest mass (`free_somewhere_iff`).
- **How often a field makes a pair, and what light must bring.** In a uniform field that pulls an electron of mass `m` with the force `ε`, `ε²/(4π³) · e^(−πm²/ε)` pairs form for each volume and time, in units with `ħ = c = 1` ([`how_often`](Vendor/Whole/Jan01/ShrinkingPair/HowOften.lean)): a wave of Dirac's equation crosses the gap of two rest masses with an exact chance ([`electron_chance`](Vendor/Whole/Jan01/ShrinkingPair/ElectronWave.lean)), and the waves in a box are counted by Riemann–Roch on the whole numbers (`across_sum`). Light makes a pair at a nucleus of mass `M` at rest exactly if it brings `2m + 2m²/M` ([`light_pays_iff`](Vendor/Whole/Jan01/ShrinkingPair/LightPays.lean)). In the field of a hole with as much charge as mass the number is exact too, for a particle without spin, and goes to this law for a large hole ([`hole_makes`](Vendor/Whole/Jan01/ShrinkingPair/Throat.lean), `flat_limit`). For an electron it is exact as well, from Dirac's operator in the metric ([`hole_makes_electrons`](Vendor/Whole/Jan01/ShrinkingPair/ElectronHole.lean)), and added up over all the ways its wave can turn a large hole makes as many pairs for each volume and time as the uniform field ([`same_rate`](Vendor/Whole/Jan01/ShrinkingPair/HoleCount.lean)). [The note](paper/how_often_pairs_form_2027-01-02.md)
- **Einstein's static universe.** A closed universe at rest needs matter ([`static_iff`](Vendor/Whole/Jan01/MatterFlow/Rest.lean), `rest_needs_matter`), and a change of its size runs away at the rate `√Λ` for dust and `2√(Λ/3)` for radiation (`dust_runs`, `radiation_runs`). Einstein's equations with a fluid and the flow of space with the same source share one force ([`one_force_with_matter`](Vendor/Whole/Jan01/MatterFlow/OneForce.lean)).
- **A horizon is a viscous fluid.** Raychaudhuri's equation along it is the energy balance of a fluid with shear viscosity `1/16π` ([`horizon_fluid`](Vendor/Whole/Jan01/HorizonFluid/HorizonFluid.lean)), and with the entropy a quarter of the area `η/s = 1/4π` (`eta_over_s`).
- **One number through gravity, heat and a field.** A law of gravity that is a form and turns with the frame has one number `Λ`. An observer in its empty space is warm at `T` exactly if `Λ = 12π²T²`, and an `SU(2)` field at rest holds up a universe at rest exactly if `e² = 64π³GT²` ([`one_thread`](Vendor/Whole/Jan01/OneThread/Thread.lean)).
- **Matter falls freely because Einstein's equation holds.** In any dimension and exactly, each grain of a smooth stream of dust that solves Einstein's equation goes along a geodesic ([`grain_geodesic`](Vendor/Whole/Jan01/MatterFalls/FreeFall.lean)) and a stream of light goes along light rays (`light_goes_straight`). With pressure the push is its slope, Euler's equation (`pressure_pushes`), and two kinds of matter that trade energy have one gravitational strength (`weigh_alike`).
- **A round star in Einstein's equations.** For a fluid at rest they are three equations in the distance from the centre ([`star_iff`](Vendor/Whole/Jan01/MatterFalls/Star.lean)), the balance of Tolman, Oppenheimer and Volkoff among them (`balance`). The star's mass is the integral of its density (`star_mass`), less than what its parts weigh (`lighter`), and without pressure none stands (`no_dust_star`).
- **A scalar field can hold up almost any universe.** Near each moment where light is drawn together, every homogeneous universe solves Einstein's equations with one field and some potential for it as the source, for a while and with any `Λ` ([`every_universe`](Vendor/Whole/Jan01/MatterFalls/Scalar.lean)).
- **Every orbit round a black hole, and the drift of Mercury.** A body that turns at a closest and a farthest distance `p/(1 + e)` and `p/(1 − e)` from a hole without spin is back at its closest exactly after whole laps, and a lap is `2π/agm(√(1 − (6 + 2e)μ), √(1 − (6 − 2e)μ))`, `μ = M/p`, a whole turn over Gauss's mean ([`every_lap`](Vendor/Whole/Jan01/PairWaves/Laps.lean)). So the closest point moves on in each lap by at least `6πμ`, and by at most `6πμ + 64πμ²` for `μ ≤ 1/16` (`lap_lower`, `lap_upper`). With Mercury's measured numbers that is `42.98` seconds of arc in a hundred years (`mercury`).
- **Two bodies with the first correction to Newton's law.** In its usual form the correction has five numbers, and two demands fix them all: a light body moves as it does round a hole, and the centre of the energy goes straight ([`forced`](Vendor/Whole/Jan01/PairWaves/PairLaw.lean)). Then to first order the closest point moves on by the same amount in each lap however the mass is shared ([`bodies_drift`](Vendor/Whole/Jan01/PairWaves/PairMotion.lean)), and in the tide of their own field the two still spiral in as the energy of their wave asks: over all but the last part of the fall they keep within one fixed length of `r₀(1 − t/S)^{1/4}`, from however far they start (`two_bodies_spiral`). Einstein's equations give the same law, which is the next entry.
- **The law of two bodies, from Einstein's equations.** One order beyond Newton, Einstein's vacuum equations for slow bodies are three linear equations of Newton's kind ([`beyond_newton`](Vendor/Whole/Jan01/PairWaves/BeyondNewton.lean)), and any number of bodies on any smooth paths solve them ([`bodies_vacuum`](Vendor/Whole/Jan01/PairWaves/BodyField.lean)). The one number left free for each body is fixed by its being a hole that goes by in the field of the others ([`mass_fixed`](Vendor/Whole/Jan01/PairWaves/FromEinstein.lean)). Each of two bodies then moves as a light body in the field of the other exactly when it obeys the action with the five numbers `3/2, −7/2, −1/2, 0, 1/2`, on every path (`from_einstein`; Lorentz and Droste, and Einstein, Infeld and Hoffmann). Put in: the form of the metric. That a body with a field of its own moves as a light one does is the next entry.
- **A body with a field of its own falls freely, because Einstein's equations hold outside it.** Let a small body add its own field, to the first order in its mass, to the metric of all the others. Nothing is said of the body itself, which may be a hole. If Einstein's vacuum equations go on to hold outside it, its path is a geodesic of the metric of the others ([`body_geodesic`](Vendor/Whole/Jan01/PairWaves/FreeBody.lean)): its momentum is a flux through a shell round it, and the field equations keep that flux ([`balance`](Vendor/Whole/Jan01/PairWaves/Momentum.lean)). In the field of a second slow body its acceleration is then that of the action above, up to what is smaller than the first correction ([`own_field_law`](Vendor/Whole/Jan01/PairWaves/OwnFieldLaw.lean)). Put in: that the body has no spin and no shape, and the form of the second body's metric. Einstein, Infeld and Hoffmann (1938), and Gralla and Wald (2008) for a body that shrinks.
- **A falling body keeps its spin, and is Euler's top.** By the same equations outside a small body, its angular momentum is a flux through a shell round it ([`spin_flux`](Vendor/Whole/Jan01/PairWaves/SpinRead.lean)), and it does not change for one who falls freely with the body ([`spin_kept`](Vendor/Whole/Jan01/PairWaves/SpinKept.lean)). Falling bodies that turn as one piece are therefore Euler's tops, all of them and no others, whatever the field of the others ([`falls_iff`](Vendor/Whole/Jan01/PairWaves/FallingTop.lean)), and a body with three different moments turns over in its fall as a tennis racket does (`falling_turns_over`). Left out: the turning of a body with a shape by the tide of the others, and the push on a spin.
- **A magnetic field in a closed universe.** Maxwell's equations for a field along one side make it turn between magnetic and electric for ever, with a strength that never changes ([`maxwell_iff`](Vendor/Whole/Jan01/MatterFlow/Light.lean), `strength_kept`). Such a universe can stand still out of round: for every two sizes `e^a < e^{a'}` of the side along the field and the sides across it there is an exact solution of Einstein's and Maxwell's equations, with a fluid and a `Λ` ([`out_of_round_rests`](Vendor/Whole/Jan01/MatterFlow/OutOfRound.lean)). Under the flow of space with the field as its source a round universe runs for all time, and it comes back to round exactly when the field is weak, `qφ₀² < e^{2a}` ([`every_round_start`](Vendor/Whole/Jan01/MatterFlow/ForAllTime.lean)).
- **A magnetic field and three different sides.** Under the flow of space with a field along one side, every closed homogeneous universe ends in one of three ways: round, with the squares of its sides in the ratio `1 : 2 : 2`, or crushed along the field ([`three_endings`](Vendor/Whole/Jan01/MatterFlow/Uneven.lean)). The two sides across the field always draw together (`across_meet`), and from every shape each of the three endings happens for some strength of the field ([`every_shape`](Vendor/Whole/Jan01/MatterFlow/EveryShape.lean)).
- **One strength of the field decides how the universe ends.** For any three sides there is one number `f > 0`: every flow from them with a field along the first side ends round exactly when the field is weaker than `f`, with the squares of its sides in the ratio `1 : 2 : 2` exactly when it is `f`, and crushed exactly when it is stronger ([`critical_field`](Vendor/Whole/Jan01/MatterFlow/OneField.lean)). The value of `f` for three different sides is not given.

*The forces*

- The radiation of a closed universe can be an `SU(2)` field: near every moment of every closed universe with radiation, at every nonzero coupling, there is a classical field that solves Yang–Mills on
  the moving metric and whose stress is that radiation, and the field obeys Friedmann's own equation ([`RH.GaugeUniverse.every_universe_has_a_field`](Vendor/Whole/Dec31/GaugeUniverse/Coupled.lean), `field_is_universe`). The order of the steps is that of
  [emad-ii/physics](https://github.com/emad-ii/physics). [Its page](https://latticedefect.github.io/unified-field-lean/gaugeuniverse.html).

### Gauge theory and the mass gap

The four-dimensional lattice: where the gap is proved, what weak coupling needs, confinement. [The record](docs/record/gauge-theory.md)

**Math**

- **The flux code of the four-dimensional lattice** is a stabilizer code of distance `L²`, over every field. [`face_code_distance`](Vendor/Whole/Jan01/DensityStitch/FaceStabilizer.lean)

**The joins**

- **A prime is a plaquette of SU(2).** Give the plaquette the square of the prime's weight, with total one: `(1 − 1/q)/det(1 − q^{−1/2}u)²`. Going round the prime `n + 1` times is then an area of `n + 1` plaquettes, in every spin ([`RH.PrimePlaquette.returns_are_area`](Vendor/Whole/Dec31/PrimePlaquette/PrimePlaquette.lean)), so a loop in the plane obeys the area law with string tension
  `½ log q` for each half unit of spin, and no coupling is matched (`exact_tension`). The prime's own weight has an area law too, with `log(k + 1)` more at spin `k/2` (`return_tension`). The network of degree `q + 1` is the prime with the centre's sign forgotten (`network_is_even_half`). Two dimensions only. [Its page](https://latticedefect.github.io/unified-field-lean/plaquette.html).
- **Frobenius angles sample a lattice gauge law.** For every elliptic curve over `ℚ`, the Frobenius angles, weighted by Wilson's weight, converge to the one-link law of the curve's angle group, at every coupling. [`curve_wilson`](Vendor/Whole/Jan01/CurveSatoTate/Curves.lean)
- **At each volume the lattice satisfies the one statement at every coupling.** For every SU(N), every side and every `β ≥ 0` there is a `q > 1` with every state above the vacuum strictly in the band ([`volume_root`](Vendor/Whole/Jan01/VolumeRoot/VolumeRoot.lean)). One `q` for all volumes is the mass gap.
- **The mass gap says that the vacuum has no bottleneck.** At every coupling `β ≥ 0` the gap uniform in the volume holds exactly when one `h > 0` serves every large volume: from any set of at most half the vacuum's weight, one step leaves with at least the share `h` ([`uniformGap_iff_noBottleneck`](Vendor/Whole/Jan01/Bottleneck/Lattice.lean)). This is Cheeger's inequality and its converse, proved on any measurable space. So there is no bottleneck in the ranges where the gap is proved ([`noBottleneck_ranges`](Vendor/Whole/Jan01/Bottleneck/Ranges.lean)). It is an equivalence, and gives no gap at a new coupling.
- **The steps of the SU(3) crystal are speeds of Hecke's kind.** In the smallest crystal with flux a mode of strength `s` moves in one step by `(√q − 1)/(√q + 1)`, with `q = (4 + s)/(4 − s)` ([`step_is_speed`](Vendor/Whole/Jan01/CrystalMorph/Shtuka.lean)).

**Physics**

*The forces*

- **A mass gap on the four-dimensional lattice, the same in every large volume, with explicit ranges and no hypothesis**: SU(2) for `β ≤ 11/25`, SU(3)
  for `β < 9/40`, every SU(N) with `N ≥ 4` for `β < N²/40` ([`RH.PatchWide.uniformGap_wide`](Vendor/Whole/Dec29/PatchWide/Gap.lean), [`RH.CurvatureGap.gap_ranges`](Vendor/Whole/Dec31/CurvatureGap/Gap.lean)). The group is curved, and a link forgets its neighbours as long as its curvature, `N/2`, beats the pull on it, `20β/N`, counted over its six plaquettes and the fourteen links it is compared through. So at any fixed `β`, however large, the gap holds for every large enough `N` (`gap_every_coupling`; still strong coupling in 't Hooft's sense, `g²N > 80`),
  and below the same bound far links are nearly independent, in every region and with any boundary (`mix_curvature`). Gaps at strong coupling have been known in
  principle since Osterwalder and Seiler (1978); here one is checked by machine, uniform in the volume, with the range of couplings explicit; the size of the gap is not computed. Weak coupling and the
  continuum, which the Millennium problem asks for, are open. In two dimensions the gap holds at every coupling ([`RH.TwoDTransfer.uniformGap2D`](Vendor/Whole/Dec24/TwoDTransfer/WilsonSlice.lean)). At
  weak coupling, on a fixed twisted torus with one unit of 't Hooft flux, SU(2) has one gap for every long side ([`RH.TwistedTorus.twisted_torus_gap`](Vendor/Whole/Dec29/TwistedTorus/Gap.lean)).
- **Two-dimensional rotors: a mass gap at every coupling, and Lee–Yang.**
  - Rotors with three or more components on the torus `(ℤ/L)²`, coupled between neighbours by `β`, at zero field: for every `β ≥ 0` the two-point
   function decays like `A e^{−μ d}`, with `A` and `μ` the same for every `L` ([`RH.RotorGap.rotorGap2D`](Vendor/Whole/Dec23/RotorGap/TorusGap.lean), from the box criterion at every coupling,
   [`RH.RotorGap.smallBox`](Vendor/Whole/Dec23/RotorGap/SmallBox.lean)). Four components is SU(2), the principal chiral model, the two-dimensional model with Yang–Mills' asymptotic freedom.
  - The Lee–Yang theorem for rotors with any number of components ([`RH.RotorLeeYang.leeYangRotors`](Vendor/Whole/Dec23/RotorLeeYang/RotorProof.lean)), and all sixteen theorems and corollaries of
   D'Ambrosio's paper on it, arXiv:2612.05780, as the paper states them (`Solution.answer`).
  - The Lee–Yang circle for every Hecke operator: with one fugacity at every class, every zero of the partition function is on `|z| = 1`
   ([`RH.HeckeLeeYang.leeYang_circle`](Vendor/Whole/Dec14/HeckeLeeYang/HeckeLeeYang.lean)).
- **Wilson's area law for every SU(N) with `N ≥ 2` and `β < N²/24`, with its constants:** `|⟨W(R × T)⟩| ≤ (N^{3/2}/(N²/(4β) − 5)^R)^T`, `W` the trace over `N`, for every
  `R` up to half the lattice's side ([`RH.CurvatureGap.wilson_loop_area`](Vendor/Whole/Dec31/CurvatureGap/Loop.lean); the theorem of Cao, Nissim and Sheffield, 2025, here in Lean). From the tree's code of fluxes, for much
  smaller `β`: [`RH.ToricCode.wilson_area_strong_su`](Vendor/Whole/Dec25/ToricCode/CentreArea.lean).
- **From every coupling the coarse gauge theory confines.** Double the lattice spacing often enough and the blocked SU(2) theory has a gap and an area
  law, whatever coupling it started from (`mk_uniformGapW`, `blocked_flux_area`). The comparison with the fine lattice is the open step.
  [Gauge theory](docs/record/gauge-theory.md)
- **The smallest SU(3) crystal with flux has a gap at weak coupling.** Each phase of the centre has one level on top, and every other level is at most `θ` times it, for every `θ > (2 − √3)²`, once the coupling is weak enough ([`phase_gap`](Vendor/Whole/Jan01/CrystalStep/PhaseGap.lean)). One site in each layer of time.
- **Gluons with flux are folded light.** The levels of an SU(3) field with one unit of flux are those of light on a box three times as wide ([`folded_light`](Vendor/Whole/Jan01/FoldedLight/Fold.lean)), and Wilson's action is that light's action at `β/9`, with one changed product ([`wilson_folded`](Vendor/Whole/Jan01/FoldedLight/Action.lean)).
- **Time reflection takes `θ` to `−θ`** in the Wilson law, so the angles it allows are `0` and `π` ([`wilson_theta_reflects`](Vendor/Whole/Jan01/StrongCP/StrongCP.lean), `theta_cp_points`).

### Networks of curves, and Hecke waves

The supersingular networks, the one statement for both targets, the quaternion walks, the modular surface. [The record](docs/record/networks-and-waves.md)

**Math**

*This project's own*

- **The spectrum of the modular surface, its even part.** The square-integrable functions are the constants, those with no constant term, and one copy of `L²(ℝ₊)` on
  which the Laplacian is multiplication by `¼ + t²`, through the Eisenstein series on `Re s = ½` ([`RH.WaveSystem.continuous_spectrum`](Vendor/Whole/Dec30/WaveSystem/ContinuousSpectrum.lean); the Laplacian on a dense
  family). On that copy the wave equation `u″ = −(Δ − ¼)u` is solved by a unitary group that carries a profile along the cusp, and keeps its energy
  ([`RH.WaveSystem.TrackF1.wave_equation`](Vendor/Whole/Dec30/WaveSystem/TrackF1/WaveEq.lean), `dAlembert`, `energy_norm`). In its energy space the group is a plain shift on a line, in one picture for what comes in along
  the cusp and in another for what goes out, and what comes in goes out changed by the factor `φ(½ + it)`, `φ(s) = ξ(2s − 1)/ξ(2s)`, and by nothing else
  ([`RH.WaveSystem.TrackF2.transRep_wave`](Vendor/Whole/Dec30/WaveSystem/TrackF2/TransRep.lean), `inRep_inData`, `outRep_inData`). Built from the cusp waves alone, its Lax–Phillips system has as eigenvalues exactly
  `ρ/2 − ½`, one for each nontrivial zero `ρ` of `ζ`, so the Riemann hypothesis is the statement that every mode dies at the one rate `e^{−τ/4}`
  ([`RH.WaveSystem.surface_isEigen_iff_zeta`](Vendor/Whole/Dec30/WaveSystem/ModularSpectrum.lean), `surface_rh_iff_vertical`). It is the continuous half of Roelcke and Selberg's theorem, with Lax and Phillips' wave on it.
  Every tone sits at half the inner-horizon depth of the Kerr hole of the photon's rung, and the lattice generator's resonances are the same tones moved by `½`
  ([`RH.WaveSystem.surface_spectrum_inner_depth`](Vendor/Whole/Dec30/WaveSystem/Wired.lean), `surface_isEigen_iff_res`). The even cusp part splits into finite-dimensional eigenspaces of smooth even functions,
  each holding an even Hecke–Maaß wave that does not let its mass escape up the cusp ([`RH.WaveSystem.TrackJ1.cusp_eigenspaces_dense`](Vendor/Whole/Dec30/WaveSystem/TrackJ1/Spectral.lean),
  [`RH.WaveSystem.TrackK2.evenWave_of_eigenvalue`](Vendor/Whole/Dec30/WaveSystem/TrackK2/Exists.lean)); and **they are infinitely many: the even cusp forms span a space of dimension at least
  `c T² − C T log T` below `T`, Selberg's count, proved here**, and **even Hecke–Maaß waves exist, with no hypothesis** ([`RH.WaveSystem.TrackL4.even_cusp_count`](Vendor/Whole/Dec30/WaveSystem/TrackL4/Count.lean), `cusp_infinite`,
  [`RH.WaveSystem.Bump.even_waves`](Vendor/Whole/Dec30/WaveSystem/Bump/Selberg.lean)). The 167 network with Serre's ray as its
  horn has the same theorem, its tones exactly the zeros of its echo inside the disc ([`RH.WaveSystem.TrackJ2.modularSpectrum_167`](Vendor/Whole/Dec30/WaveSystem/TrackJ2/Spectrum167.lean)).
- **Jacquet–Langlands for the supersingular networks**: at every prime level `p` and every prime `ℓ ≠ p`, each eigenvalue of the network's Hecke step on
  a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` ([`RH.Physics.brandt_hecke_exact_every_level`](Vendor/Whole/Dec29/RHPhysics/HeckeLattice.lean)); and it is `α + ᾱ` with `|α| = √ℓ`, `α`
  a root of an integer polynomial that a Frobenius at `ℓ` satisfies on torsion of `J₀(p)` (`frobenius_trace_every_level`). On Anthropic's Fermat
  library. At 167 the match is one to one: fourteen patterns on the fifteen curves are the fourteen cusp forms, at every prime but 167 at once ([`RH.JL167.jl167_joint`](Vendor/Whole/Dec31/JL167/AllPrimes.lean)).
- **An elliptic curve of prime conductor as one eigenvector at every prime.** Let `dim S₂(Γ₀(p)) = 1`, as at `p = 11, 17, 19`, and let `E/ℚ` have conductor `p`. One vector of sum zero on the supersingular points in characteristic `p` is an eigenvector of the Hecke step at every prime `ℓ ≠ p`, with eigenvalue
  `ℓ + 1 − #E(𝔽_ℓ)` ([`RH.CurveFluid.curve_speeds`](Vendor/Whole/Jan01/CurveFluid/Eigen.lean), `speeds_eleven`, `speeds_seventeen`, `speeds_nineteen`), from Jacquet–Langlands on these networks and OpenAI's modularity. In the kinetic model on the network, with these speeds, the viscosity at `ℓ` is a constant times `(ℓ + 1)/#E(𝔽_ℓ)` (`curve_fluid`).
- **Selberg's eigenvalue conjecture, at every level and character.** Every nonzero Maass cusp form of weight 0 on `Γ₀(N)` has `λ` real and `λ ≥ ¼`, on constantterm/gln's theorem ([`selberg_quarter`](Vendor/Whole/Jan01/GLnSelberg/Quarter.lean)).
- **Spanning trees of the supersingular networks.** At every prime level `p` and prime `ℓ ≠ p`, the `ℓ`-isogeny network of the `h` classes has between `(√ℓ − 1)^{2(h−1)}` and `(√ℓ + 1)^{2(h−1)}` of them, summed over their roots ([`trees_every_level`](Vendor/Whole/Jan01/HoleNetwork/Trees.lean)). At 167 Mazur's 83 divides their number ([`mazur_counts_trees`](Vendor/Whole/Jan01/NetworkTrees/Trees167.lean)).
- **Supersingular curves across a pair of primes.** From `p` to `p + 4`, both prime, there is one more; from `p` to `p + 2` as many if `p ≡ 5 (mod 12)` and one fewer if `p ≡ 11` ([`cousin_places`](Vendor/Whole/Jan01/Frobenius163/PlaceStepsJoin.lean), `twin_places`).
- **Two primes with `Tr B(64) = 144`.** Among all primes from 5 on they are 167 and 431 ([`cavity_primes`](Vendor/Whole/Jan01/CavityPrimes/Count.lean)).
- **The roots of `E₈` pick the level 167.** Among all primes `p ≥ 5`, the count `6 tr B(2)² − 4h` of the supersingular network at `p`, with `h` its number of curves, is 240, the number of roots of `E₈`, only at `p = 167` ([`e8_roots_fix_the_level`](Vendor/Whole/Jan02/E8Level/Level.lean)), by Eichler's trace formula at every level. Of the thesis's other two readings, `tr B(3)² = 72` holds exactly at 167 and 179, and `tr B(5)² + 1 = 137`, from `p = 7` on, exactly at 167 and 191 ([`readings_at_167`](Vendor/Whole/Jan02/E8Level/Readings.lean)). These are counts. No map from the walks to the roots is known, and the 6 and the 4 are the thesis's.

*Classical theorems*

- **Eichler's trace formula at prime level.** For every prime `p ≥ 5` and every `m ≥ 1`, the returning steps of size `m` on the network of level `p`, each curve weighed by its symmetries, number `Σ H_p(4m − s²)` over the whole `s` with `s² ≤ 4m`: a count on a network, and a sum of class numbers ([`RH.EichlerTrace.eichler_trace_formula`](Vendor/Whole/Jan01/EichlerTrace/Assembly.lean), no hypothesis).
  So the trace of the step at every prime, and of its square, is known without the network (`brandt_trace`, `brandt_trace_sq`), and so is the number of curves (`card_classSet`). On the way: Eichler's embedding theorem for every quadratic order, and his mass formula. On Anthropic's Fermat library.

**The joins**

- **One quadratic and one step at each prime, as identities.** The roots of `X² − λX + q` are the Frobenius roots at `q`, the two sides of an Euler factor
  and the horizons of a Kerr hole, and `λ² ≤ 4q` is Ramanujan's bound, Hasse's bound and a zero on `Re s = ½`. The step at each prime moves a lattice to
  its neighbours; how much it shrinks everything but the uniform state is Ramanujan's bound on the networks of curves, the mass gap in gauge theory, and
  the critical line for `ζ`. Proved on it:
  - the supersingular networks spread out by Serre's law at every prime `ℓ`, and obey Ramanujan's bound at every prime level
   ([`RH.PastExtremal.EntryMult.serreMoments_supersingular`](Vendor/Whole/Dec27/PastExtremal/EntryMult.lean), [`RH.PastExtremal.every_level_root`](Vendor/Whole/Dec27/PastExtremal/Root.lean));
  - one root for both targets: every state above the vacuum is past extremal, which is Ramanujan's bound for the waves and the mass gap for the
   lattice ([`RH.PastExtremal.rp_iff_root`](Vendor/Whole/Dec27/PastExtremal/Root.lean), `uniformGap_iff_root`);
  - the rank of an elliptic curve over ℚ is read off the densities at the primes: their product vanishes at the centre to order `rank + 1`, and the
   ground state of all of them is at `σ = ½` ([`RH.DensityFabric.curve_density_product`](Vendor/Whole/Dec28/DensityFabric/AllPrimes.lean), `ground_state_at_critical_line`).
- **One root for the two targets.** Ask that no state of a step other than its vacuum have two horizons. For the networks of curves that is proved.
  For the waves it is Ramanujan's bound, and in its strict form for the lattice it is the mass gap (`rp_iff_root`, `uniformGap_iff_root`).
  [Networks and waves](docs/record/networks-and-waves.md)
- **Every tone of a supersingular network is a universe.** At every odd prime level, each eigenvalue `λ` of the step at 2 on a vector of sum zero is a radiation universe of Boyle and Turok with `K = λ/√2`. Ramanujan's bound, `K² ≤ 4`, says that it never turns back. The eigenvalue 3 of the constant vector has `K > 2`, and its universe recollapses. [`modes_are_twisted_universes`](Vendor/Whole/Dec31/OneLoop/UniverseTransfer.lean), [`photon_recollapses`](Vendor/Whole/Dec31/OneLoop/UniverseTransfer.lean)
- **Hurwitz quaternions and modular forms of level 2.** For every `n ≥ 1`, the sum of the character of `Symⁿ` over the Hurwitz quaternions of norm `m` is 24 times the sum of the `m`-th coefficients of the normalised eigenforms of weight `n + 2` on `Γ₀(2)`. [`eichler_link`](Vendor/Whole/Dec25/EichlerLink/Link.lean)
- **Hohenberg and Kohn's theorem on a supersingular network.** Every mode of the network but the constant one is an eigenvalue `2√ℓ cos θ_k` of `T_ℓ` on `S₂(Γ₀(p))`, at every prime level `p` and prime `ℓ ≠ p` ([`modes_are_cusp_forms_every_level`](Vendor/Whole/Jan01/DensityShtuka/Forms.lean)). Give it as its density Poisson's kernel turned to `θ_k`. The mean of these, the Kohn–Sham density of all the modes, at one radius `0 < r < 1` fixes the share of every Satake root `e^{±iθ_k}` among them ([`hohenberg_kohn_family`](Vendor/Whole/Jan01/DensityShtuka/Family.lean)): two networks with one density have the same roots in the same proportions. Its first moment is the trace of the network less the constant mode's `ℓ + 1`, up to a known factor ([`first_moment`](Vendor/Whole/Jan01/DensityShtuka/Shtuka.lean)).
- **The walk on supersingular curves slows by a time dilation, at every prime level.** One step at `ℓ` leaves of a function of weighted mean zero at most the share `1 − v²` of its weighted square, `v = (ℓ − 1)/(ℓ + 1)`, with no hypothesis ([`supersingular_dilation`](Vendor/Whole/Jan01/PrimeSpeeds/Joins.lean)). On a Gowdy universe one step of Hecke's walk is the mean over its `p + 1` covers, which are universes again (`universe_step`).
- **The trace of a supersingular Hecke matrix is a sum of class numbers.** At every prime `p ≥ 5` and prime `ℓ ≠ p` it is `Σ_{s² ≤ 4ℓ} H_p(4ℓ − s²)` ([`trace_is_class_numbers`](Vendor/Whole/Jan01/DensityShtuka/ClassNumbers.lean)), so the first moment of the Kohn–Sham density above is read off class numbers (`first_moment_is_class_numbers`).
- **So is the trace of its square.** `tr T_ℓ² = Σ_{s² ≤ 4ℓ²} H_p(4ℓ² − s²) + ℓ Σ_{s² ≤ 4} H_p(4 − s²)` on the supersingular curves ([`trace_sq_is_class_numbers`](Vendor/Whole/Jan01/DensityShtuka/SecondMoment.lean)), and it gives the second harmonic of the Kohn–Sham density (`second_moment_is_class_numbers`).
- **The finite part of a Hecke step comes from no potential.** On the `ℓ`-Hecke network of supersingular curves, at every prime `p` and `ℓ ≠ p`, every arrow loses degree at its finite leg, so no function on the curves has these losses as its differences ([`no_finite_potential`](Vendor/Whole/Jan01/ZerosBalance/Network.lean)). With infinity as a leg the degree is one (`ss_network`).

**Physics**

- **Bell's inequality on the network at 167.** Two copies of the golden plane `ker(B² + B − I)` of its step at 2 carry two spins ½ and their entangled state. The CHSH value there is `2√2`, the most that quantum mechanics allows. [`chsh_golden`](Vendor/Whole/Jan01/ThesisCh11/Bell.lean)

### Primes and the zeta function

What the proved Riemann hypotheses give, the other forms of the statement, pairs of primes. [The record](docs/record/primes-and-zeta.md)

**Math**

*Conjectures that are theorems here*

- **Conditional theorems made unconditional.** Primes in every arithmetic progression with square-root error and one constant for every modulus
  ([`RH.PrimesInAP.psiAP_bound_uniform`](Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean)); the same in every number field, `|ψ_K(x) − x| ≤ C √x log² x` ([`RH.NFExplicit.psiBoundK_all`](Vendor/Whole/Dec26/NFExplicit/RieszVonKoch.lean)); square-root cancellation in the Frobenius traces of every elliptic curve over ℚ
  ([`RH.CurveExplicit.curve_trace_sum_bound`](Vendor/Whole/Dec26/CurveExplicit/CurvePrimeSum.lean)); Mills' theorem, with Mills' constant ([`RH.FormalConjectures.mills_exists`](Vendor/Whole/Dec29/FormalConjectures/Mills.lean), `mills_exists_least`); and
  Formal Conjectures' Fermat–Catalan, Darmon–Granville, Beal, Erdős 393 and Erdős 977 for factorials, word for word as they state them
  (`Vendor/Whole/Dec29/FormalConjectures/`).

*This project's own*

- **The parity barrier of the twin prime problem is the parity of a rank.** Over `𝔽_q[t]` the parity input is a theorem in degree 2: for every `h ≠ 0` the monic
  quadratics have `Σ μ(f) μ(f + h) = −q`, two-point Chowla ([`RH.TwinPrime.chowla_quadratic`](Vendor/Whole/Dec30/TwinPrime/ParityInput.lean)). Over `ℚ`, `μ(n) μ(n + 2)` is exactly the product of the local signs
  at the nodes of the twin Frey curve `y² = x(x − n)(x + 2)`, one for each prime of `n(n + 2)` ([`RH.FreyChain.twin_parity_nodes`](Vendor/Whole/Dec30/FreyChain/Chain.lean)), and the sign of that curve's
  `L`-function is `(−1)^rank`, by OpenAI's modularity and weakBSD ([`RH.FreyChain.twinFrey_sign`](Vendor/Whole/Dec30/FreyChain/TwinFrey.lean)). With the local root numbers, whose sign at each node is the Atkin–Lehner relation
  proved in OpenAI's modularity (`OAI.NumberTheory.RankCircuits.XL.DL.euler`, compiled here) and whose product over the level with the factor at 2 is a named
  statement checked with PARI on 1,936 curves, `μ(n) μ(n + 2) = −(−2/n)(−1)^rank E_n(ℚ)`, so the parity input over `ℚ` is the statement that these ranks are even as often as odd
  ([`RH.FreyChain.twin_parity_rank`](Vendor/Whole/Dec30/FreyChain/Chain.lean), `twinParityZ_iff_ranks`). The tree's Frey stitch builds the same curve, `freyAB n 2`, the sheet-swap quotient at `−2/n`,
  and its two Fricke signs at the twin level agree ([`RH.TwinPrime.twinFrey_sheet`](Vendor/Whole/Dec30/TwinPrime/TwinFrey.lean), `two_fricke_signs` with [`RH.FreyChain.chi8_mul_chi8'`](Vendor/Whole/Dec30/FreyChain/Chain.lean)). At a twin prime pair `p`, `p + 2` the parity is forced: `(−1)^rank E_p(ℚ) = −(−2/p)`,
  fixed by `p mod 8` ([`RH.TwinPrime.twin_prime_rank_parity`](Vendor/Whole/Dec30/TwinPrime/TwinForced.lean)). The average of
  those signs is zero on OpenAI's two-point Chowla theorem, which is not compiled here ([`RH.TwinParity.twinParityZ`](Vendor/Whole/Jan01/TwinParity/Close.lean)).
- **Prime pairs at almost every gap.** With the Hardy–Littlewood constant, in mean square over the gaps, from the proved Riemann hypothesis for Dirichlet `L`-functions ([`almost_every_gap`](Vendor/Whole/Jan01/AlmostEveryGap/Assembly.lean)). The pair count at the gap `h` is the `h`-th harmonic of the primes' interference pattern `|Σ Λ(n)e(nα)|²` ([`harmonic_eq`](Vendor/Whole/Jan01/AlmostEveryGap/Fringes.lean)).
- **Every number field as a gas of the primes.** At every `Re s > ½` its Euler product over the primes up to `x`, renormalised as the primes' own, converges, and at `s = 1` the limit is the class number formula ([`field_gas`](Vendor/Whole/Jan01/GasCharge/NumberField.lean), `field_gas_at_one`). Every cyclotomic field is one neutral gas and the charged gases of its other characters ([`cyclotomic_gases`](Vendor/Whole/Jan01/GasCharge/Cyclotomic.lean)).
- **Lerch's formula.** For `0 < a < 1` the derivative of Hurwitz's zeta function at `s = 0` is `log Γ(a) − ½ log 2π` ([`lerch_formula`](Vendor/Whole/Jan01/LerchPort/OddJoin.lean)), ported from OpenAI's regularised determinant and joined to Mathlib's `hurwitzZeta`. With it, `L'(0, χ₄) = log(Γ(¼)²/(2π√2))` ([`odd_four`](Vendor/Whole/Jan01/LerchPort/OddValues.lean)).
- **At least `X/4 − 3/4 − 2√(X + 2)` odd `n ≤ X` have `n(n + 2)` squarefree** ([`twin_squarefree_count`](Vendor/Whole/Jan01/TwinSquarefree/Count.lean)), so the chain of twin Frey curves above holds on infinitely many of them (`twin_nodes_infinite`).
- **Half the whole numbers have an even number of prime factors,** and the even less the odd up to `N` are at most `C N^{½ + ε}` for every `ε > 0` ([`count_sqrt`](Vendor/Whole/Jan01/PrimeSpeeds/Count.lean), `half`; Landau's theorem, from the proved Riemann hypothesis). With the weight `1/n²` even leads by seven tenths to three, and the lead is the product of the speeds `(p² − 1)/(p² + 1)` of all the primes ([`seven_tenths`](Vendor/Whole/Jan01/PrimeSpeeds/Parity.lean), `speeds_are_parity`).

*Classical theorems*

- **For every number field `K`, the completed Dedekind zeta function** has Hecke's functional equation, from Alpöge's proof
  ([`RH.InputJoins.DedekindFE.completedDedekind_one_sub`](Vendor/Whole/Dec25/InputJoins/DedekindFE.lean)); on it, the explicit formula of `ζ_K` and Weil's positivity at every level
  (`explicit_formula_field`, `weil_nonneg_field`).
- **Every Jensen polynomial of `Ξ` has only real zeros**, Pólya's form of the Riemann hypothesis, from OpenAI's proof
  ([`RH.JensenHyperbolic.jensen_hyperbolic`](Vendor/Whole/Dec24/JensenHyperbolic/Polya.lean)). De Bruijn's strip theorem of 1950: if the zeros of `H_{t₀}` lie in `|Im z| ≤ δ`, then `H_t` has only
  real zeros for `t ≥ t₀ + δ²/2` ([`RH.DeBruijnStrip.deBruijnStrip`](Vendor/Whole/Dec24/DeBruijnStrip/StripTheorem.lean)). With the Riemann hypothesis every zero of `H_t` is real for `t ≥ 0`, and
  for every `t < 0` some zero is not, by Rodgers and Tao's theorem, ported from Prove2me ([`RH.HeatPull.landed`](Vendor/Whole/Dec30/HeatPull/HeatPull.lean), `no_margin`).
- **Two-point Chowla over `𝔽_q[t]` in every degree.** For odd `q ≥ 256n²`, `n ≥ 2` and every shift `h ≠ 0` of degree below `n`, `|Σ μ(f) μ(f + h)| ≤ 32n(⌊√q⌋ + 1)q^{n−1} + 24n²q^{n−1}` over the monic `f` of degree `n` ([`RH.ChowlaAll.chowla_two_point`](Vendor/Whole/Jan01/ChowlaAll/Chowla.lean)): Carmon and Rudnick's theorem with other constants. Over `ℤ` it is a theorem of OpenAI's, cited and not compiled here.
- **Prime tuples over `𝔽_q[t]` in every odd characteristic, and in characteristic 2.** The count `qⁿ/nᵐ` of the main table with no condition between the degree and the characteristic: for odd `q` from degree 2 ([`prime_tuples_odd`](Vendor/Whole/Jan01/PrimeTuples/DirAssembly.lean)), for even `q` from degree 3 ([`prime_tuples_char_two`](Vendor/Whole/Jan01/PrimeTuples/AssemblyTwo.lean)).
- **Infinitely many twin primes over every `𝔽_q[t]` with `q ≥ 7`.** For every constant `c` there are monic `f` of every large degree with `f` and `f + c` irreducible ([`twinPrimeStatementFq`](Vendor/Whole/Jan01/TwinFq/Infinite.lean)).
- **No Landau–Siegel zero.** One `c > 0` keeps every real zero `β` of every real primitive character mod `q` at `(1 − β) log q ≥ c`, from the proved Riemann hypothesis for Dirichlet `L`-functions, in the words of OpenAI's statement ([`exists_absolute_real_zero_gap`](Vendor/Whole/Jan01/ChallengeJoins/Zeros.lean)).
- **`n⁴ + 2` is squarefree infinitely often,** and Erdős's problem 978 (ii), on OpenAI's theorem on power-free values of polynomials ([`erdos_978_parts_iii`](Vendor/Whole/Jan01/PowerFreeValues/Erdos978.lean), `erdos_978_parts_ii`).

**The joins**

- **The twin prime parity is a mean over the epochs of a closed universe.** `μ(m² − 1)` averages to zero exactly when the rank signs of the billiard's epochs at `u = n/2` do. † Uses the classical formula for local root numbers. [`twinParityZ_iff_epochs`](Vendor/Whole/Dec31/SpinningTop/TwinEpochs.lean)
- **An echo of period `log p` and the Euler factor.** On a ray where each period `L` multiplies the remaining affine time by `e^{−kL}`, as in the self-similar echoes of vacuum gravitational collapse, the remaining length is one period times `(1 − e^{−kL})⁻¹`. At `L = log p` this is the Euler factor `(1 − p^{−k})⁻¹`. [`echo_is_prime`](Vendor/Whole/Jan01/IslandJoins/EchoFactor.lean)

**Physics**

- **Thermal states.** A clock with given energies has one equilibrium state at most. For the energies `log n` it exists exactly for `β > 1`, with partition function `ζ(β)`. [`kms_iff`](Vendor/Whole/Dec31/ThermalFlow/Thermal.lean), [`primes_kms`](Vendor/Whole/Dec31/ThermalFlow/Levels.lean)

### Elliptic curves, abc and the arithmetic theorems

Rank, congruent numbers, abc and Beal, Ogg and Deuring, class numbers and `τ`. [The record](docs/record/arithmetic.md)

**Math**

*Conjectures that are theorems here*

- **Every squarefree `n ≡ 5, 6 or 7 mod 8` is a congruent number**, the area of a right triangle with rational sides
  ([`RH.CongruentNumber.isCongruent_of_mod_eight`](Vendor/Whole/Dec25/CongruentNumbers/SixModEight.lean)), and a positive `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`
  ([`RH.CongruentNumber.isCongruent_iff_curveL_eq_zero`](Vendor/Whole/Dec25/CongruentNumbers/Tunnell.lean)), the direction that needed Birch and Swinnerton-Dyer included; in each class `1, 2, 3 mod 8`
  an infinite family is not congruent, every prime `p ≡ 3 mod 8` among them ([`RH.CongruentNumber.not_isCongruent_prime`](Vendor/Whole/Dec25/CongruentNumbers/Genocchi.lean)). The congruent number problem
  is one of the oldest in number theory. Stephens (1975) showed that the first statement follows from Birch and Swinnerton-Dyer; with OpenAI's proof
  of its rank statement compiled in the same build, both hold outright.
- **Conjectures about elliptic curves over ℚ that are theorems here.** The parity of the rank: the sign of the functional equation is `(−1)^rank`
  ([`RH.DensityFunctional.sign_eq_neg_one_pow_rank`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean)); `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite (`curveL_one_ne_zero_iff_finite`); Szpiro's and
  Hall's conjectures and Lang's lower bound for the height, from abc and Alpöge's implications ([`RH.FourRows.szpiro_of_abc`](Vendor/Whole/Dec24/FourRows/FourRows.lean), `hall_of_abc`,
  `lang_of_abc`). The zeta function of every elliptic curve over ℚ, built from its point counts, has its zeros on `Re s = ½` and `3/2` and its poles on
  `Re s = 1`, of order `rank + 1` at `s = 1`, and one more simple pole at `s = 2`, which the statement as Baez gives it leaves out
  ([`RH.CurveZeta.zeros_on_lines`](Vendor/Whole/Dec25/CurveZeta/HasseWeil.lean), `pole_one`, `pole_two`).
  One constant `C` bounds the integral points of every curve `y² = x³ + Ax + B` with no prime `p` such that `p⁴ ∣ A` and `p⁶ ∣ B`: at most
  `C^{1 + rank}`, from OpenAI's abc and Alpöge's projects 05 and 10, and at most `C^{1 + r}` with `r` the order of `L(E, s)` at `s = 1`, with OpenAI's
  rank statement ([`RH.FourRows.integralPoints_le_of_abc`](Vendor/Whole/Dec24/FourRows/FourRows.lean), [`RH.InputJoins.MordellWeilInput.integralPoints_le_order_bsd`](Vendor/Whole/Dec25/InputJoins/MordellWeilInputOrder.lean)).
  Strong BSD: `L(E, s)` has an entire continuation whose order at `1` is the rank and whose leading coefficient there is not zero, with no hypothesis
  ([`RH.FiveProved.strongBSD_order_clause`](Vendor/Whole/Dec30/FiveProved/StrongBSDOrder.lean)); the value of that coefficient, `Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`, is proved: OpenAI's `strong_bsd`, accepted by the comparator, whose source is now in the
  tree (`Ports/OpenaiErh/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean`) and is cited here as [`RH.StrongBSD.StrongBSD`](Vendor/Whole/Dec29/StrongBSD/Statement.lean): everything resting on it is proved.
- **Birch and Swinnerton-Dyer for abelian varieties over number fields,** on OpenAI's theorem: the order of `L(A, s)` at `s = 1` is the rank of `A`, and `Ш` is finite ([`rank_eq_order`](Vendor/Whole/Jan01/NumberFieldBSD/Uses.lean), `sha_finite`).

*This project's own*

- **abc over the imaginary quadratic fields, by a second proof.** For every `ε > 0` there is one `A` such that
  `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log |disc F|)^201` for every imaginary quadratic field `F` and every `x ≠ 0, 1` in it
  ([`RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`](Vendor/Whole/Dec25/NumberFieldAbc/OnePlaceProbes.lean)), and the same over every field with one infinite place (`relativeAbc_onePlace_201`). OpenAI's
  method for ℚ is rebuilt here over the integers of the field, with no hypothesis, independently of Alpöge's proof. Szpiro's inequality for the Frey
  curve of every coprime `A + B = C` has an explicit constant: `log |Δ| ≤ (6 + ε) Σ_{p ∣ ABC} log p + log K` with `K = 16 · cutoff(ε/6)⁶`, from
  OpenAI's effective abc ([`RH.AbcEffective.frey_szpiro_legs_effective`](Vendor/Whole/Dec14/AbcEffective/AbcEffective.lean)).
- **`τ`'s tower over every `𝔽_{pⁿ}`** (Ihara's theorem): `Σ_{(A,B) ∈ 𝔽_{pⁿ}²} h₁₀(a_{A,B}, pⁿ) = (pⁿ − 1)(−1 − γ₁ⁿ − γ₂ⁿ)` with
  `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹`, at every prime `p ≥ 5`, from point counts and class numbers alone: Popa and Zagier's tiling at every level
  gives Kronecker–Hurwitz and Eichler–Selberg for `τ(n)` at every `n`, the Hurwitz relation `H(p²N) + (−N/p)H(N) + pH(N/p²) = (p + 1)H(N)`
  moves the supersingular traces down two levels, and Deuring's count is exact over every `𝔽_q` ([`RH.TowerShape.towerLefschetz`](Vendor/Whole/Dec29/TowerShape/Proved.lean), `towerShape`,
  [`RH.EichlerSelbergLevel.tau_level`](Vendor/Whole/Dec29/EichlerSelbergLevel/TauLevel.lean), `classSum_zero_level`, [`RH.HurwitzP2.hurwitzH_p2`](Vendor/Whole/Dec29/HurwitzP2/Relation.lean)).
- **The Frobenius at 167 is `−2 + √−163`.** On the curve `y² = x³ + 87x + 54` over `𝔽₁₆₇`, which has 171 affine points, the Frobenius `φ` satisfies `φ² + 4φ + 167 = 0`, so `φ + 2` is a square root of `−163` ([`frobenius_equation`](Vendor/Whole/Jan01/Frobenius163/Frob167Deuring.lean), `sqrt_neg_163`), and the curve lifts with it to characteristic zero by Deuring's theorem (`frobenius_lifts`).

*Classical theorems*

- **Deuring's theorem at every prime `p`**: over an algebraic closure of `𝔽_p`, the endomorphism ring of every supersingular elliptic curve is a maximal
  order of a definite quaternion algebra ramified exactly at `p`; on Anthropic's Fermat library ([`RH.FltInputs.OggShtuka.deuringEnd_every_prime`](Vendor/Whole/Dec23/FltInputs/Applied.lean)).
- **Ogg's theorem**: the supersingular `j`-invariants all lie in `𝔽_p` exactly at the primes dividing the order of the Monster ([`RH.OggTheorem.ogg`](Vendor/Whole/Dec24/OggTheorem/OggJoins.lean)).
- **The Chowla–Selberg formula.** For an imaginary quadratic field of discriminant `−d`, `d > 4`, the product over the ideal classes of `4π√d · Im τ · |η(τ)|⁴` is `∏ Γ(a/d)^{χ(a)}`, `a` from 1 to `d − 1` ([`prod_eta`](Vendor/Whole/Jan02/GammaPeriods/ChowlaSelberg.lean)), at the level 167 too (`prod_eta_167`). On the way, `L(0, χ) = h` ([`LFunction_zero`](Vendor/Whole/Jan02/GammaPeriods/ZeroOne.lean)). Chowla and Selberg (1967); here from Alpöge's formula at `s = 1` and the two functional equations.

**The joins**

- **Frobenius as a Lorentz transformation.** For a Frobenius eigenvalue `α = √p e^{iθ}` of an elliptic curve over `𝔽_p`, `diag(α, α⁻¹)` acts on Minkowski space as a boost of rapidity `log p` and a rotation by `2θ`. [`curve_moves`](Vendor/Whole/Jan01/LightVortex/FourSpace.lean)
- **Frobenius as a Kerr horizon.** For every elliptic curve over `𝔽_p` there is a Kerr metric whose horizon flow, for the time `log p/κ`, is that Lorentz transformation. Its shape is `(a/M)² = (2θ)²/(log² p + (2θ)²)`. The time is put in. [`curve_kerr`](Vendor/Whole/Jan01/LightVortex/FourJoins.lean), [`kerr_shape`](Vendor/Whole/Jan01/LightVortex/FourJoins.lean)
- **The tennis racket theorem and Frobenius.** The free motion of a rigid body with integer moments of inertia `a < b < c` lies on an elliptic curve. There is an `N`, depending only on `a`, `b`, `c`, such that at every prime `ℓ ≡ −1 (mod 4N)` not dividing the angular velocity, the sign of Frobenius on the curve of a steady rotation is `+1` about the middle axis, the unstable one, and `−1` about the other two. For a body in general motion, `ℓ + 1 − a_ℓ = 4(M − a cos θ)` in the Kerr metric with `M = (ℓ + 1)/4`, `a = √ℓ/2`, whose horizons are at `ℓ/2` and `½`. [`frobenius_reads_stability`](Vendor/Whole/Dec31/SpinningTop/Primes.lean), [`handle_is_kerr`](Vendor/Whole/Dec31/SpinningTop/HandleKerr.lean)
- **Frobenius with trace 0 is a falling body's turning over.** Each body with three different moments that turns over as it falls has one time `T` such that, for every prime `p` and every elliptic curve over `𝔽_p` with trace 0, Frobenius, as a Lorentz transformation, takes the body's spin to its spin a time `T` later, stretched by a boost of rapidity `log p` ([`frobenius_turns_over`](Vendor/Whole/Jan01/PairWaves/RacketFrobenius.lean)). The curve is any one with trace 0, not the body's own.
- **A rank for every rational epoch of the billiard.** The epoch `u` of the BKL map has the curve `y² = x(x − 1)(x + u)`. For rational `u ≠ 0, −1`, the order of vanishing of its `L`-function at 1 is its rank. [`epoch_order_eq_rank`](Vendor/Whole/Dec25/PictureJoins/EpochCurve.lean)
- **Lehmer's conjecture as flatness.** Give `Δ` at the prime `p` the universe of Boyle and Turok with `K = τ(p)/p^{11/2}`, where `K = 3κ/√(λr)` measures the spatial curvature. It is spatially flat exactly when `τ(p) = 0`, so Lehmer's conjecture says that none is flat. None is for `p < 3.96 × 10¹⁴`. [`lehmer_iff_never_flat`](Vendor/Whole/Jan01/DeltaUniverse/Flat.lean)

**Physics**

- **A spinning body held by a partner.** Alone, a rigid body does not stay in rotation about its middle axis. Coupled to a partner held in a fast enough steady rotation, it does, for all time and in the full nonlinear motion. [`racket_in_field_stable`](Vendor/Whole/Dec31/SpinningTop/CasimirStability.lean)

### Hodge classes, Frobenius and purity

The Weil conjectures and what they give, Hodge classes, synthetic cohomology, `GL_n`. [The record](docs/record/hodge-and-frobenius.md)

**Math**

*This project's own*

- **One space for the primes and the zeros.** Complete the test functions of the line of `ℤ` for Weil's form. Then the form is a squared length, translation is a unitary flow, and its eigenvalues are exactly the zeros of `ζ`. The same length is a sum over the zeros and a sum over the returns of the line to the loops of the primes ([`RH.MeetIntegers.one_space_both`](Vendor/Whole/Dec31/MeetIntegers/Both.lean)).
  Every Dirichlet `L`-function has such a space, and at each level one flow holds them all ([`RH.MeetIntegers.LevelSpace.joint_eigen_iff`](Vendor/Whole/Dec31/MeetIntegers/LevelSpace.lean)). It is built with the proved Riemann hypothesis and does not prove it again. [See it](https://latticedefect.github.io/unified-field-lean/themap.html).

*Classical theorems*

- **Deligne's bound** `|τ(p)| ≤ 2p^{11/2}` at every prime, in two proved halves joined at the tower identity: Weil II on the surface
  `{4A³ + 27B² ≠ 0}` for the weight-0 `Sym¹⁰` of the universal curve's monodromy puts the one eigenvalue that could break the bound in odd
  cohomology, where it is at most `p^{13/2}` ([`RH.RamanujanTau.deligneBound_of_towerLefschetz`](Vendor/Whole/Dec29/RamanujanTau/Deligne.lean), on AxiomMath's Weil II), and the tower is the
  theorem above. The two halves cannot yet share one Lean environment: the AxiomWeil port and the grh-compact and FLT files define twenty of
  the same names. Each step is recomputed on [the τ page](https://latticedefect.github.io/unified-field-lean/tau.html).
- **The Riemann hypothesis for every smooth proper geometrically irreducible variety over a finite field**, in every dimension, and Lang–Weil with
  the Betti numbers as its constant, from AxiomMath's Weil conjectures ([`RH.WeilRH.riemannHypothesis`](Vendor/Whole/Dec29/WeilRH/WeilRH.lean), `langWeil`).

**The joins**

- **The primes of `ℚ(√−7)` fill SU(3).** On constantterm/gln's theorems and Loeffler's published form: through that form of weight (3, 3) their eigenvalues are spread like those of a random matrix of SU(3), and with Wilson's weight they sample its plaquette at every coupling ([`RH.SU3Form.loeffler_image`](Vendor/Whole/Dec31/SU3Form/Full.lean), `loeffler_wilson`).
- **Hecke–Maass forms sample a lattice gauge law.** The Frobenius angles of any odd Hecke–Maass form, weighted by Wilson's weight, converge to the one-link law of SU(2) at every coupling. † [`wilson_of_wave`](Vendor/Whole/Dec29/GLnGalois/LatticeParameter.lean)

**Physics**

- **Wilson's area law for SU(2) in two dimensions, from Hecke eigenvalues.** Averaged over the primes with Wilson's weight, the eigenvalues of distinct Hecke–Maass forms give the area law at every coupling. † On constantterm/gln's theorems. [`area_law_from_the_billiard`](Vendor/Whole/Dec31/DistinctWaves/Waves.lean)

### The step and the shtuka over ℚ

The one object: a lattice changed at a prime, its quadratic, its charge, and one object over all places. [The record](docs/record/the-step.md)

**Math**

- **Shtukas over `ℚ`.** A candidate definition, satisfied at ranks 2, 4 and 8 by `ℤ²`, `D₄` and `E₈`. [`doubling_run`](Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean)

**The joins**

- **Hecke polynomials and Kerr horizons.** For `λ² ≥ 4q`, the roots of `x² − λx + q` are twice the horizon radii of the Kerr metric with `M = λ/4`, `a = √q/2`. For `λ² ≤ 4q`, Ramanujan's bound, they are complex conjugates. [`hole_frobenius`](Vendor/Whole/Dec13/RhoDelta/Fabric.lean)
- **Kneser neighbours as boosts.** Two `p`-neighbouring even lattices become one lattice after a hyperbolic plane is added. [`map_nbrIso`](Vendor/Whole/Dec24/D16Rung/Rank18.lean)
- **Every rational speed is one combination of prime boosts.** With `(n − 1)/(n + 1)` for the speed of `n`, each rational speed below light's is that of `∏ p^{f(p)}` for exactly one choice of exponents ([`rational_speed`](Vendor/Whole/Jan01/PrimeSpeeds/Speeds.lean)), the speeds `(p² − 1)/(p² + 1)` of all the primes multiply to `2/5` (`prime_speeds`), which is the speed of the even levels of the primes' Grassmannian over its odd ones ([`levels_two_fifths`](Vendor/Whole/Jan01/PrimeSpeeds/Levels.lean)), and in `ℚ(√5)` the golden ratio is the one more boost beside the primes of `ℤ[φ]` ([`golden_speed`](Vendor/Whole/Jan01/PrimeSpeeds/Golden.lean)).
- **Hecke's operator is a walk at the speed of the prime.** `T_p/(p + 1)`, used `n` times, is the walk that steps to one of the `p + 1` covers with equal chance ([`hecke_walk`](Vendor/Whole/Jan01/PrimeSpeeds/Network.lean)). Its mean distance over `n` tends to `v = (p − 1)/(p + 1)` (`hecke_speed`), and Ramanujan's bound `|λ| ≤ 2√p` says that one step leaves of a wave at most its time dilation, `√(1 − v²)` (`ramanujan_iff_dilation`).
- **A pair of primes is a shtuka with two simple legs.** For an even gap `h` and `n ≥ 2` prime to `h`, `n` and `n + h` are both prime exactly when the Frey modification of `n + h = n + h` has two legs off the primes of `h`, each simple ([`pair_iff_two_simple_legs`](Vendor/Whole/Jan01/AlmostEveryGap/FreyLegs.lean)). There is one at almost every even gap (`frey_legs_almost_every_gap`), and for odd `n` with `n(n + 2)` squarefree the twin parity `μ(n)μ(n + 2)` is `(−1)` to the number of legs off 2 (`sign_eq_legs`).

**Physics**

- **Gravity as the double copy of electromagnetism, on the step at a prime.** The classical double copy, cited and not proved here, doubles the rapidity. On the step at `q` this takes the eigenvalue `λ` to `λ² − 2q`, which is `T_{q²} − q`. Gravity's step then decays faster than the electromagnetic one, and its gap is at least `(q − 1)²`. [`gravity_eq_hecke`](Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean), [`gravity_decays_faster`](Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean), [`gravity_gap_ge`](Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean)

### Lattices, codes and sphere packing

Even unimodular lattices, their neighbours, codes, E₈ and Leech, icosians. [The record](docs/record/lattices-and-codes.md)

**Math**

*Classical theorems*

- **The even unimodular lattices of rank 8, 16 and 24**: one, two and twenty-four ([`RH.WittEight.mordellRank8`](Vendor/Whole/Dec24/WittEight/Mordell.lean), [`RH.WittSixteen.wittRank16`](Vendor/Whole/Dec24/WittSixteen/Witt.lean),
  [`RH.NiemeierClasses.niemeier`](Vendor/Whole/Dec24/NiemeierClasses/NiemeierTheorem.lean)); the Leech lattice's 196560 shortest vectors in their three shapes ([`RH.LeechLattice.leechMin_ncard`](Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean)); Reed–Muller
  duality and minimum weight for every `r` and `m`, and Turyn's construction of the Golay code ([`RH.CodeDescent.rm_dual`](Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean), `rm_minWeight`,
  [`RH.Turyn.golay_from_tensor`](Vendor/Whole/Dec14/Turyn/Turyn.lean)).
- **Hermite's bounds in dimensions 8 and 24**, and who reaches them: every lattice in `ℝ⁸` has a vector `v ≠ 0` with `|v|⁸ ≤ 16 · covol`, every lattice in
  `ℝ²⁴` one with `|v|²⁴ ≤ 2²⁴ · covol`; at covolume 1 every nonzero vector has length at least `√2` only in `E₈`, and at least `2` only in the Leech
  lattice, up to isometry. The centres of every periodic packing of the best density in `ℝ²⁴` are one translate of a rotated, scaled Leech lattice. On
  Math Inc's packing proofs ([`RH.HermiteJoin.hermite_eight`](Vendor/Whole/Dec30/HermiteJoin/Hermite.lean), `hermite_twentyFour`, `e8_extremal_iff`, `min_two_iff_leech`, `optimal_centers_lattice`).
- **Binary codes below the McEliece–Rodemich–Rumsey–Welch bound, and kissing numbers below `2^(0.39661 n)`, from OpenAI's proof, compiled whole.** For every
  `0 < δ < ½` the rate of binary codes of relative distance `δ` is strictly below the linear-programming bound of 1977
  (`MetricCodes.Johnson.main_binary_theorem`), and for all large `n` the kissing number in dimension `n` is at most `2^(0.39661 n)`, below Kabatiansky and
  Levenshtein's exponent of 1978 (`MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published`). OpenAI's *Ten Advances*
  (2026), ported to this pin: 12 modules, 5,283 theorems, no `sorry`. [Its page](https://latticedefect.github.io/unified-field-lean/codebound.html).
- **`E₈` from the seven-colouring of the hexagonal tiling.** The colours that meet at the corners are the squares modulo 7 and their shifts. With a parity digit they span the code whose lattice is `E₈`. [`corners_give_e8`](Vendor/Whole/Jan01/PlaneSeven/Joins.lean)
- **Two supersingular curves and their rings.** In characteristic 167 the endomorphism ring of `y² = x³ − 35x − 98` is the lattice of one cell of the network `B₂(167)`, and its Frobenius is `±π` in it, with `π² = −167` ([`cell_twelve_is_cm7`](Vendor/Whole/Jan01/PlaneSeven/CellCurve.lean), [`frobenius_is_pi`](Vendor/Whole/Jan01/PlaneSeven/FrobeniusShtuka.lean)). In characteristic 197 that of `y² = x³ + 4x² + 2x` is a maximal order of the algebra `(−2, −197)` ([`cm8_is_cell197`](Vendor/Whole/Jan01/PlaneSeven/Cell197.lean)).
- **No theta series of an even unimodular lattice of rank 24 is an eigenform of `T₂`** ([`not_eigen_rank24`](Vendor/Whole/Jan01/ThetaNotEigen/ThetaNotEigen.lean)).
- **Eight from a finite return.** Take `n > 4` numbers, change the signs of two and reflect in the average, again and again: the motion comes back exactly when `n = 8` ([`pair_returns_iff`](Vendor/Whole/Jan01/EightReflection/FiniteReturn.lean)). With one sign changed it never does (`one_never`).
- **The same curve at 263.** In characteristic 263 the endomorphism ring of `y² = x³ + 4x² + 2x` is a maximal order of the algebra `(−2, −263)`, and its Frobenius is `±π` in it, with `π² = −263` ([`cm8_is_cell263`](Vendor/Whole/Jan01/PlaneSeven/Cell263.lean), `frobenius263_is_pi`).
- **The same curve at 167 and at 349.** In characteristic 167 the endomorphism ring of `y² = x³ + 4x² + 2x` is a maximal order of `(−2, −167)` ([`cm8_is_cell_fourteen`](Vendor/Whole/Jan01/PlaneSeven/Cell14.lean)), and it is cell 14 of the network `B₂(167)` (`is_cell_fourteen`). In characteristic 349 it is a maximal order of `(−2, −349)` ([`cm8_is_cell349`](Vendor/Whole/Jan01/PlaneSeven/Cell349.lean)). At both its Frobenius is `±π`, `π² = −p` (`frobenius_cell_fourteen_is_pi`, `frobenius349_is_pi`). So one curve over `ℚ` has a known ring at 167, 197, 263 and 349.
- **The ring of `y² = x³ − x` at every prime `p ≡ 3 (mod 4)`, `p ≥ 7`.** In characteristic `p` the endomorphism ring of every curve with `j = 1728` is one explicit maximal order of `(−1, −p)`, which contains the quarter turn and Frobenius ([`end_eq_Lam1`](Vendor/Whole/Jan01/ZerosBalance/Inert.lean)).
- **A star of an even number of directions never tells ahead from behind.** For `n` directions evenly round a point every odd moment `Σ_j cos(θ + 2πj/n)^k` is zero if `n` is even ([`odd_vanish`](Vendor/Whole/Jan01/PrimeSpeeds/Star.lean)), and for odd `n` the first that is not is the `n`-th, `n cos(nθ)/2^{n−1}` (`odd_first`).

**The joins**

- **Even self-dual lattices as families of black holes.** At every prime `p`, the number of `p`-neighbours of an even self-dual lattice of dimension `n` is the trace of Frobenius on a Galois representation. Its eigenvalues pair off as the two horizon radii of rotating black holes: `n/2` of them, one extremal and the rest below extremality. The number below extremality, `n/2 − 1`, is the number of rotation planes of a Myers–Perry black hole in `n` dimensions. [`global_holes`](Vendor/Whole/Dec18/TurokCmHartnollMp/GlobalHoles.lean) in dimension 8, [`ladder_holes`](Vendor/Whole/Dec18/TurokCmHartnollMp/LadderHoles.lean) in 16, 24 and 32, [`spin_vertex_myersPerry`](Vendor/Whole/Dec24/PlaneJoins/CascadeSpins.lean)
- **Four dimensions as a shadow.** Minkowski space in the ten dimensions of `E₈ ⊕ U`: one light ray in it determines every continuous function on the ten-torus, distinct lattice points have distinct shadows, and nonzero null lattice vectors have timelike ones. Of the null vectors that meet a fixed one once, `240(n³ + 1)` have energy `n` exactly if `n` is prime, and their shadows are as many. An even self-dual lattice of dimension ten with one time direction and a null vector is this one. [`the_shadow`](Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`prime_iff_shell`](Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`shadow_euler`](Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`shadows_count_primes`](Vendor/Whole/Jan01/LightVortex/TimeCount.lean), [`forced_shadow`](Vendor/Whole/Jan01/LightVortex/Forced.lean)
- **The eight lengths of `E₈`.** On the Coxeter plane, the 240 roots project to eight lengths, thirty roots each, and the second is `φ` times the first. These are the mass ratios of Zamolodchikov's `E₈` field theory, a result cited and not proved here; the first two were observed in a magnet with the ratio `φ` (Coldea and others, 2010). [`e8_masses`](Vendor/Whole/Jan01/LightVortex/Masses.lean), [`golden_mass`](Vendor/Whole/Jan01/LightVortex/Masses.lean)

**Physics**

- **Mass on the shadow.** A null vector of `E₈ ⊕ U` has a timelike shadow in the four-dimensional subspace, whose interval is the squared length of the part of the vector outside it. The squared mass `M²` and the energy `t` of the shadow satisfy `κ ≤ t⁴ (M²/3)³` with one `κ > 0`, so below any energy there is a least mass. Among subspaces of this kind, only the four-dimensional one has both gravitational waves and a unique vacuum. [`shade_split`](Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`mass_costs_energy`](Vendor/Whole/Jan01/LightVortex/ChargeNorm.lean), [`least_mass`](Vendor/Whole/Jan01/LightVortex/ChargeNorm.lean), [`leaf_dimension`](Vendor/Whole/Jan01/LightVortex/Leaf.lean)

### Positive geometry

The amplituhedron, the cosmohedron, the positive Grassmannian. [The record](docs/record/positive-geometry.md)

**Math**

- **The cluster algebra of the Grassmannian `Gr(3, 8)` is of type `E₈`.** Six mutations take its rectangle seed to one whose Cartan companion is the Cartan matrix of `E₈`. [`gr38_typeE8`](Vendor/Whole/Dec26/GrassmannCluster/GrassmannE8.lean)

**The joins**

- **The amplituhedron's sign flips and the perfect codes.** The flips of every word of 8 signs are one Hamming codeword with at most one flip changed, in exactly one way. For 24 signs they are one Golay codeword with at most three changed. [`eight_signs`](Vendor/Whole/Dec29/AmplituhedronCodes/FlipTiling.lean), [`twentyfour_signs`](Vendor/Whole/Dec29/AmplituhedronCodes/FlipTiling.lean)
- **The amplituhedron of a segment is the space of speeds.** With the ends of the segment at the two light rays its brackets are `1 + v` and `1 − v`, so a point is positive exactly when `|v| < 1` ([`positive_iff`](Vendor/Whole/Jan01/PrimeSpeeds/Segment.lean)), and its canonical form `2/(1 − v²)` is the differential of the logarithm of the Doppler factor, twice the rapidity (`canonical_form`, `canonical_coordinate`).

**Physics**

- **The amplituhedron and the cosmohedron.** At `m = 4` every generic point of the amplituhedron has exactly `k` sign flips, and the faces of the cosmohedron are the nested subdivisions of a polygon. [`flips_four`](Vendor/Whole/Dec28/ArkaniHamed/FlipCount.lean), [`cosmohedron_faces`](Vendor/Whole/Dec25/PositiveGeometry/Cosmohedron.lean)

### The Collatz map

Loops and escaping orbits. The conjecture is open in both halves. [The record](docs/record/collatz.md)

**Math**

- **The Collatz map** has no cycle with one or two runs of odd steps except the trivial one: theorems of Steiner and Simons. [`steiner`](Vendor/Whole/Dec27/Collatz/OneRunSteiner.lean), [`tworun_simons`](Vendor/Whole/Dec27/Collatz/TwoRunSimons.lean)

**The joins**

- **A Collatz cycle is a closed orbit of the billiard.** Read its odd and even steps as the two shears of the modular group, and a cycle of `K` steps, `m` of them odd, is a closed orbit of the BKL billiard. As a knot in the three-sphere it links the trefoil `2m − K` times. [`collatz_cycle_link`](Vendor/Whole/Dec29/CollatzKnot/CollatzKnot.lean), [`collatz_cycle_ghys`](Vendor/Whole/Dec29/CollatzKnot/CollatzKnot.lean)

**Physics**

- **Ghys's theorem for the BKL billiard.** A closed orbit, as a knot in the three-sphere, links the trefoil by the alternating sum of its era lengths. [`ghys`](Vendor/Whole/Dec29/GhysLink/Ghys.lean)

### Dirac's operator, the electron, the strength of light

Dirac's matrices on the golden plane at 167, masses, colour.

**Math**

*Matter*

- **The mathematics of the thesis: one network at 167, and `E₈`.** `α⁻¹` is derived: the equation `1/α = 137 + (the steps on the network at 167) + δ` has exactly one solution, `137.0359991494…`, between CODATA's values of 2018 and 2022 ([`RH.OneLagrangian.light_between`](Vendor/Whole/Jan01/OneLagrangian/Between.lean)). `δ` is a hop among the 240 roots of `E₈` times one step of matter's filled sea (`RH.CuspDressing.delta_from_roots`). With the eight digits of the thesis's table of corners for `δ` it is `137.035999084`, on the value of 2018 ([`RH.AlphaNetwork.alpha_from_network`](Vendor/Whole/Dec31/AlphaNetwork/FromNetwork.lean)). The whole derivation is one theorem, from its premises to the number ([`RH.OneLagrangian.alpha_chain`](Vendor/Whole/Jan01/OneLagrangian/Derivation.lean)). The premises: a site has the network at 167 inside, where a step costs light what a way out does; matter goes by the roots; its hop comes with one step of its whole sea, on one walk; and `δ` stands beside the 137. Why they hold is open, and so is which invariant stands at which corner of the table. The form of `δ` was found by a search with the needed size known, so the agreement with the measured values does not test it; a new measurement does. The turns of the octonions that hold one unit still are exactly `su(3)` ([`RH.ThesisCh8.Sept.stab_eq_su3`](Vendor/Whole/Dec31/ThesisCh8/Su3Stab.lean)).
  `E₈`'s 240 roots hold one family of the Standard Model, each member once with its charges, three times over ([`RH.ThesisCh8.gen16_roots`](Vendor/Whole/Dec30/ThesisCh8/Generations.lean), `one_generation`), and a quark's charge must come in thirds, because `E₈` is family, colour, left and right glued by one code ([`RH.FourColours.matter_glue`](Vendor/Whole/Jan01/FourColours/Frame.lean), `charge_forced`). The nearest-neighbour hop on the face-centred cubic lattice is Dirac's operator ([`RH.ThesisDirac.hop_is_dirac`](Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean)), and the lattice Laplacian differs from the continuum's by `O(a²)` ([`RH.ThesisCh10.Continuum.symbol_rate`](Vendor/Whole/Dec31/ThesisCh10/Continuum.lean)). That nature is built on these is the thesis's reading. No particle's mass is derived yet.

**The joins**

- **The electron's constants around a hole and modular forms of odd weight.** Separate Dirac's equation around a hole without spin. The constants that occur for bounded solutions are, up to sign, the exponents at infinity of the holomorphic forms of odd weight. [`electron_values_eq_exponents`](Vendor/Whole/Dec31/CarterHecke/CarterHecke.lean)
- **The last term of the equation for `α` is a Hecke tower.** `δ = (1/240) ∏ S_k⁻²` over the 14 cusp modes `k` at 167, `S_k` the sum of the tower `T_{2^m}` on the mode with the weight `240^{−m}` ([`delta_is_tower`](Vendor/Whole/Jan01/TowerStitch/AlphaTower.lean)), and the weight is the chance of one root of `E₈` ([`weight_is_root_chance`](Vendor/Whole/Jan01/TowerStitch/Saddle.lean)).
- **The level of that equation is the one the roots of `E₈` pick.** Take any prime `p ≥ 5` whose network has `6 tr B(2)² − 4h` equal to the number of roots of `E₈`. Then `p = 167`, and the derivation above gives its one solution, `137.0359991494…` ([`alpha_at_root_level`](Vendor/Whole/Jan02/E8Level/Alpha.lean)). The network in the derivation is the tree's matrix `B₂(167)`, which has the counts of that level (`tree_has_the_levels_counts`); that it is the same network is not proved.
- **The equation for `α` on cusp forms.** It can be written with `T₂` on `S₂(Γ₀(167))` alone: `δ = (1/240) det(1 − zT₂ + 2z²)²` at `z = 1/240` ([`delta_is_forms`](Vendor/Whole/Jan01/CuspDressing/CuspForms.lean), `alpha_on_forms`). Its solution is an algebraic number of degree 16 ([`headline_degree`](Vendor/Whole/Jan01/CuspDressing/Degree.lean)).
- **A curve of the network at 167 acts on `E₈`.** The ring `ℤ⟨i, π⟩` of `y² = x³ − x` in characteristic 167 acts on the lattice by octonions ([`curve_and_roots`](Vendor/Whole/Jan01/CuspDressing/CurveOnRoots.lean)), and its quarter turn permutes the 240 roots (`turn_roots`). The network's three steps at 2 are maps of `E₈` into itself that lengthen every vector by `√2`, and they count as `B₂(167)` does once curves with one ring are put together ([`network_walks`](Vendor/Whole/Jan01/CuspDressing/NetworkOnE8.lean)). Neither is special to 167.
- **Light can carry 137 of the 144 patterns of a cell.** Seven are dark to the light of the action ([`light_137`](Vendor/Whole/Jan01/OneLagrangian/Cell.lean)).
- **The octonions' SU(3) in `E₈`.** The symmetries of the octonions have the roots of `E₈`'s `G₂` ([`octonion_roots`](Vendor/Whole/Jan01/WhichColour/Octonion.lean)). A symmetry of `E₈` exchanges the SU(3) of the families with that of colour ([`exchange_frame`](Vendor/Whole/Jan01/WhichColour/Exchange.lean)), and the electric charge tells the two apart (`charge_tells`).
- **The sunrise diagram is the modular curve `X₁(6)`.** The equal-mass sunrise of quantum field theory is a family of elliptic curves with a point of order 6, singular exactly at `p² = 0, m², 9m²`, and Laporta's four-loop curve is its quotient by a 2-isogeny ([`sunrise_is_X1_6`](Vendor/Whole/Jan01/Sunrise/Sunrise.lean)).

**Physics**

*Matter*

- **Schrödinger's equation from hopping on the face-centred cubic lattice, with the error.** Let `ψ` be a `C⁴` solution of `i ∂_t ψ = −(1/2m) ∇²ψ + Vψ` in a periodic box, `V` any real potential, which may depend on time. A particle that hops between
  the twelve nearest neighbours on `n³` points, in the same potential and from the same start, stays within `C t/n²` of `ψ` in root mean square for `0 ≤ t ≤ T`, with one `C` for every `n` ([`RH.SchrodingerJoin.lattice_follows`](Vendor/Whole/Jan01/SchrodingerJoin/Box.lean)). In all of space, with no potential, a packet `φ` at the spacing `a` stays within
  `|t| a²/(16m) ∫ |k|⁴ |φ|` at every point (`hop_to_schrodinger`). In the box the smooth solution is assumed to exist.
- **Schrödinger's equation from Dirac's.** A free packet with `γ⁰Φ = Φ`, moved by Dirac's equation with the speed of light `c` and with the phase `e^{−imc²t}` removed, is within `C (1 + |t|)/c` of Schrödinger's packet with the same mass and start, with one `C` for every `c ≥ 1`
  ([`RH.SchrodingerJoin.dirac_to_schrodinger`](Vendor/Whole/Jan01/SchrodingerJoin/Slow.lean)). The limit is classical (Foldy and Wouthuysen, 1950).
- **In `E₈`'s coupling the charged leptons have the masses of the down quarks, and measurement says otherwise.** One root of `SO(10)` takes the anti-down quark to the electron and leaves the neutral Higgs fields of the 27 alone. So for all their values the two mass matrices are transposes of each other up to signs, and the six
  charged leptons have the six masses of the down quarks ([`RH.Leptons.electron_is_down`](Vendor/Whole/Jan01/Leptons/Relation.lean), `same_levels`). Of the seven couplings that `SU(3) × SO(10)` allows, all the masses agree for every Higgs value exactly when two have the same size (`agree_iff`), and the product of the six always agrees (`product_stays`). Measured masses do not
  agree, so these Higgs fields alone do not give them. Of the fifteen neutral leptons at least three stay massless for all Higgs values (`three_massless`), while at least two of nature's three neutrinos have mass.
- **Dirac's and Maxwell's equations from one action.** On a four-dimensional lattice whose sites have 24 neighbours, take the electron's hopping term and a cost for the phase round each triangle. The action is stationary in the electron field exactly when Dirac's equation holds, and in the phases exactly when Maxwell's equation holds with the electron's current as its source. Charge is therefore conserved. As the spacing tends to zero the second becomes `∂_ν F_μν = j_μ`, up to the coupling. A classical charge in the same potential obeys the Lorentz force, and two charges obey Coulomb's law. The coupling is put in. [`dirac_of_action`](Vendor/Whole/Jan01/OneLagrangian/Action.lean), [`maxwell_of_action`](Vendor/Whole/Jan01/OneLagrangian/Action.lean), [`maxwell`](Vendor/Whole/Jan01/OneLagrangian/Limit.lean), [`lorentz`](Vendor/Whole/Jan01/OneLagrangian/Charge.lean), [`coulomb`](Vendor/Whole/Jan01/OneLagrangian/Alpha.lean)
- **Einstein's weak equation from the same action.** Let the lengths of the lattice vary too. The one action then gives Dirac's equation at the sites, Maxwell's on the angles and, for the lengths, the curvature balanced by what light and the electron press on it ([`sites_of_whole`](Vendor/Whole/Jan01/OneAction/Whole.lean), `angles_of_whole`, `lengths_of_whole`). For light alone that is `Ric − ½R = (3κ/2a)T`, for weak fields and long waves ([`light_curves`](Vendor/Whole/Jan01/OneAction/EinsteinMaxwell.lean)).
- **Light is massless exactly when empty space has no electric charge.** With any number of Higgs pairs filling empty space, the mixture of the SU(2) and hypercharge fields that is light costs nothing exactly if every pair is neutral ([`light_free_iff`](Vendor/Whole/Jan01/WeakMasses/Masses.lean)). Then the other three are heavy, `m_W² = g²v²/4` and `m_Z² = (g² + g'²)v²/4` (`masses`), so `m_W² = m_Z² cos²θ`, and `⅝ m_Z²` where the couplings are one (`ratio_one_coupling`). Of the ten states of `E₈` that are not matter exactly two are neutral, one in each Higgs pair (`e8_neutral`). The strengths and the size of the filling are put in.
- **The gauge group read from a warm state.** Put quanta that exclude each other on five places, three of one energy and two of another. At every temperature the turns of determinant one that keep the state are `S(U(3) × U(2))` ([`warm_group`](Vendor/Whole/Jan01/WeakMasses/WarmGroup.lean)), and hypercharge is computed from the state alone (`charge_from_warmth`).
- **The electron's magnetic moment: the graphs with one to six vacuum bubbles, in closed form.** The one-loop integral with `n` vacuum-polarisation bubbles on its photon is Schwinger's `½` for `n = 0`, `119/36 − 2ζ(2)` for `n = 1` and `151849/40824 + (32/63)ζ(3) − 4ζ(4)` for `n = 3`, Laporta's set 17 ([`chain_zero`](Vendor/Whole/Jan01/BubbleChain/Chain.lean), [`chain_one`](Vendor/Whole/Jan01/BubbleChain/One.lean), [`chain_three`](Vendor/Whole/Jan01/BubbleChain/Chains.lean)); `n = 2, 4, 5, 6` are rational combinations of `1` and `ζ(2), …, ζ(7)` too (`chain_two`, `chain_four`, `chain_five`, `chain_six`).
- **The family of bubble graphs has no sum.** The graph with `n` vacuum bubbles is the mean of the `n`-th power of how far `1/α` has run at the kick ([`chain_running`](Vendor/Whole/Jan01/BubbleChain/Running.lean)), it lies between `e^{−10/3} n!/(2·6ⁿ)` and `n!/(2·6ⁿ)` (`chain_ge`, `chain_le`), and the series `Σ chainₙ xⁿ` converges for no `x ≠ 0` (`family_diverges`).
- **How the bubble graphs grow, and Planck's integral.** The graph with `n` bubbles, divided by `n!/(2·6ⁿ)`, tends to `e^{−10/3}` ([`chain_sharp`](Vendor/Whole/Jan01/BubbleChain/Growth.lean)), the lower bound above. The integral behind its zeta values is that of Planck's law of radiation: `∫₀¹ (−log u)ᵏ/(1 − u) du = ∫₀^∞ xᵏ/(eˣ − 1) dx = k! ζ(k + 1)` ([`log_is_planck`](Vendor/Whole/Jan01/BubbleChain/Planck.lean), `planck_moment`).

### The road to the Riemann hypothesis, October and November

The project's own attack on RH, before it was closed in December: the Weil form and its levels, the widening step, Lee–Yang, the Brandt towers, kernel certificates, and what was ruled out. Nothing waits for it, and much of it is used by the subjects above. [Its folders and routes](docs/ARCHITECTURE.md#the-road-to-the-riemann-hypothesis-october-and-november)

**Math**

*Classical theorems*

- **Hardy's theorem**: infinitely many zeros of `ζ` on the critical line ([`RH.Hardy.hardy_zeta`](Theorems/Thm_RH_Hardy_hardy_zeta.lean)).

**The joins**

- **The term of a prime in the Euler product is a Kerr black hole.** In the November explicit formula, the term of `p` at the angle `θ` is `(r₋ − a cos θ)/(M − a cos θ)` for the hole with `M = (p + 1)/4` and `a = √p/2`. [`euler_term_kerr`](Vendor/Whole/Nov16/Bootstrap.lean)

**Physics**

- **The hole of a prime.** The Kerr hole with `M = (p + 1)/4` and `a = √p/2` has its horizons at `p/2` and `½`, in the ratio `p`. [`rung_horizons`](Vendor/Whole/Nov16/Bootstrap.lean)

## How the project is organised

[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) is the full map. It shows what rests on what, with the Lean theorem on each arrow, and then goes through each subject with its main theorems and folders. Its subjects, in short:

| Subject | What it covers | Record |
|---|---|---|
| [Gravity](docs/ARCHITECTURE.md#gravity-and-the-waves) | the cosmological billiard and its quantisation; Gowdy space-times and the quantum lattice; Kerr, Myers–Perry and Hawking radiation | [gravity](docs/record/gravity.md) |
| [Gauge theory](docs/ARCHITECTURE.md#gauge-theory-and-the-mass-gap) | lattice Yang–Mills theory: where the gap is proved, what weak coupling needs, confinement | [gauge theory](docs/record/gauge-theory.md) |
| [Supersingular curves and Hecke–Maass forms](docs/ARCHITECTURE.md#networks-of-curves-and-hecke-waves) | Hecke operators on supersingular curves, quaternion orders, the spectrum of the modular surface | [networks and waves](docs/record/networks-and-waves.md) |
| [Primes and `ζ`](docs/ARCHITECTURE.md#primes-and-the-zeta-function) | consequences of the Riemann hypothesis, its equivalent forms, pairs of primes | [primes and zeta](docs/record/primes-and-zeta.md) |
| [Elliptic curves and abc](docs/ARCHITECTURE.md#elliptic-curves-abc-and-the-arithmetic-theorems) | ranks, congruent numbers, abc and Beal, Ogg and Deuring, class numbers and `τ` | [arithmetic](docs/record/arithmetic.md) |
| [Hodge classes and Frobenius](docs/ARCHITECTURE.md#hodge-classes-frobenius-and-purity) | consequences of the Weil conjectures, Hodge classes, `GL_n` | [Hodge and Frobenius](docs/record/hodge-and-frobenius.md) |
| [Lattices and codes](docs/ARCHITECTURE.md#lattices-codes-and-sphere-packing) | even unimodular lattices, `E₈` and the Leech lattice, sphere packing, codes | [lattices and codes](docs/record/lattices-and-codes.md) |
| [Shtukas over `ℚ`](docs/ARCHITECTURE.md#the-step-and-the-shtuka-over-ℚ) | a definition of a shtuka over `ℚ`: a lattice modified at a prime and balanced at infinity | [the step](docs/record/the-step.md) |
| [Positive geometry](docs/ARCHITECTURE.md#positive-geometry) | the amplituhedron, the cosmohedron, the positive Grassmannian | [positive geometry](docs/record/positive-geometry.md) |
| [The Collatz map](docs/ARCHITECTURE.md#the-collatz-map) | cycles with few runs of odd steps. The conjecture itself is open | [Collatz](docs/record/collatz.md) |
| [A lattice model of matter](docs/ARCHITECTURE.md#diracs-operator-the-electron-the-strength-of-light) | Dirac's and Schrödinger's equations from a lattice, and one Standard Model family in `E₈`. That nature is built this way is the hypothesis of the author's thesis | [results](docs/RESULTS.md#a-model-of-matter) |
| [Earlier work on the Riemann hypothesis](docs/ARCHITECTURE.md#the-road-to-the-riemann-hypothesis-october-and-november) | the project's own approach, from October and November 2026: Weil's quadratic form, Lee–Yang theorems. Much of it is used by the subjects above | |

In numbers: about 1.9 million lines of Lean in 7,500 files under `Vendor/Whole`, with some 99,000 theorems and lemmas, and a further 67,000 files of proofs by others under `Ports`.

| Path | Contents |
|---|---|
| [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) | the full map, and every folder by subject |
| [docs/RESULTS.md](docs/RESULTS.md) | the main theorems in full, and further results one line each |
| [docs/record/](docs/record/README.md) | every result by subject, in long form |
| [Theory.lean](Vendor/Whole/Jan01/OneTheory/Theory.lean) | the main results of number theory, physics and the bridges as one proposition |
| [Physics.lean](Physics.lean) | the main physics results as one theorem, with the open statements under it |
| [LIVE_PROOF.md](LIVE_PROOF.md) | the gravity and Yang–Mills arguments, link by link |
| [Vendor/Whole/](Vendor/Whole) | the working Lean, by date and subject |
| [Theorems/](Theorems), [Solutions/](Solutions), [Definitions/](Definitions) | the first phase: statements, proofs and definitions |
| [Ports/](Ports) | proofs by others, adapted to this version of Lean and Mathlib |
| [dag/viewer/](dag/viewer/) | the source of the website |
| [docs/notes/](docs/notes/README.md) | seven notes, each one place in the picture, written out |
| [LIVE_PROOF.md](LIVE_PROOF.md), [dag/STATE.md](dag/STATE.md) | the two targets link by link, gravity and Yang–Mills, and the project's working map |
| [dag/plans/2026-12-25_big_picture.md](dag/plans/2026-12-25_big_picture.md) | the long account, body of work by body of work |
| `compute/`, `Certificates/` | computations, and the data the kernel checks |
| `intake/` | working notes and copies of outside sources |

## Open problems and work in progress

**Open problems**

- **Yang–Mills at weak coupling, and the continuum limit.** This is the part the Millennium problem asks for. The gap reduces to one inequality on one box whose side grows with `β` ([`SmallBox`](Vendor/Whole/Dec23/OneBox/OneBox.lean)). It is also exactly the spectral condition of connection D for the lattice at every coupling ([`open_gap_iff`](Vendor/Whole/Jan01/OneTheory/Everywhere.lean)).
- **Quantum gravity beyond these symmetries.** Metrics with no symmetry, and the limit of infinitely many points at a fixed `ħ`.
- **Deriving one side from the other.** A Hecke operator inside four-dimensional Wilson theory, and quantum gauge fields on a quantum metric. Connection D above is a shared form, not a derivation.
- **Shtukas over `ℚ` above rank 8.** The definition here is satisfied at ranks 2, 4 and 8 ([`doubling_run`](Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean)). At rank 16 it waits on Lehmer's question, whether `τ(p)` is ever zero ([`shtuka_picture_of_published`](Vendor/Whole/Dec30/TreeStitch/ChenevierLannes.lean)) †.
- **The mass of any particle** from the lattice model of matter.

**The open problems in more detail**

1. **The coupling has to run with the scale.** The Yang–Mills gap at weak coupling comes down to one inequality on one box whose side grows with `β`
   ([`RH.OneBox.SmallBox`](Vendor/Whole/Dec23/OneBox/OneBox.lean)). The quantised metric at a fixed `ħ` is open at the same place: its renormalisation has to run to zero as the points are refined, no faster
   than `1/n²` (`core_window`). With `ħ → 0` and ever more points together it is a theorem (`rootIIJoint`).
2. **The waves' classical limit** (`RootIInputs`). The continuum of points is proved. The classical limit is Lindenstrauss's published theorem, stated here by name; Ramanujan's bound and
   the zeros on their line are proved in constantterm/gln, which Andrew Sutherland's comparator accepted on 30 December ([`RH.GLnWaves.ramanujan_of_gln`](Vendor/Whole/Dec29/GLnWaves/Join.lean),
   `waveZerosOnLine_of_gln`).
3. **A Hecke object in Wilson's theory.** The walks of the shtuka have their gap from Ramanujan's bound. The step from the walks to the lattice is open.
4. **The object above rank 8**, as one object over all primes and infinity. At rank 16 the walk between the two lattices, `CountCL`, is Chenevier and Lannes's published theorem, the Ikeda lift of `Δ` read on lattices; with gln's Deligne bound and representation the whole picture there waits on Lehmer ([`RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published`](Vendor/Whole/Dec30/TreeStitch/ChenevierLannes.lean)).
5. **Gravity past one direction.** Root II covers the vacuum metrics that depend on time and one direction, while their points stay in one copy of the table; all of Einstein's vacuum equations are there (`rootIIVacuum`). On
   the lattice relabelled together both halves hold across the walls too, with all of the vacuum equations ([`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`](Vendor/Whole/Jan01/UnfoldedMomentum/JointVac.lean)), and for the two waves on the walls as well ([`RH.GravityLaw.OnTheWall.rootIIAllWalls`](Vendor/Whole/Jan01/OnTheWall/AllWalls.lean)). Open: the momentum constraint along a wall, and metrics with no symmetry.
6. **One structure under the two sets of proofs.** OpenAI's and Alpöge's proofs both price tensors. Every cold price of the first gives a price of the
   second ([`RH.PictureJoins.toFlat`](Vendor/Whole/Dec25/PictureJoins/PriceMap.lean)). The way back is open.

**Work in progress**

- The leading coefficient in the Birch and Swinnerton-Dyer conjecture. It is OpenAI's theorem. Its source is in this repository, and about 12,000 of its modules are still to compile here.
- Twin primes over `𝔽_q[t]` at a fixed `q`, in every degree: the theorem of Sawin and Shusterman, by Lichtman's proof. It rests here on two statements about Frobenius eigenvalues, `ClassCohomology` and `ArrangementCohomology` ([`twinCount_of_cohomology`](Vendor/Whole/Jan01/TwinEveryDegree/ClassAssembly.lean)), for `q` a power of an odd prime `p` with `q > (600 e p)²`, `e` Euler's number.
- Deligne's bound for `τ` as one Lean theorem. Its two halves are proved, in two environments whose libraries define some of the same names.
- The theorems of constantterm/gln are not yet compiled here. Until they are, results that use them carry a †.
- The momentum constraint for metrics that lie along a wall of the fundamental domain.
- Review by outside experts.

[The full list](docs/record/open.md) names every open statement in Lean.

## Verifying a result

With [elan](https://github.com/leanprover/elan) installed:

```bash
git clone --depth 1 https://github.com/latticedefect/unified-field-lean.git
cd unified-field-lean
lake exe cache get
lake build +FinalCheck
```

[FinalCheck.lean](FinalCheck.lean) compiles only if both Riemann hypothesis theorems rest on the three standard axioms and nothing else. The first build compiles about 2,100 modules besides Mathlib.

To check the main results together, build `Vendor.Whole.Jan01.OneTheory.Theory`. It compiles only if `Theory` is proved on the three standard axioms. One Lean process needs about 19 GB of memory.

To check another result, follow its link, build that module, and run `#print axioms` on the theorem's full name. For Birch and Swinnerton-Dyer, build `Vendor.Whole.Dec24.DensityFunctional.Axioms.WeakBSDProof`: 14,697 modules, with about 15 GB of memory for one Lean process.

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.lean](lakefile.lean).

The project's own theorems are checked by Lean and have not yet been reviewed by outside experts. Corrections and questions are welcome as [issues](https://github.com/latticedefect/unified-field-lean/issues).

## Credits

This project builds on the formal proofs below. All are compiled here unless the table says otherwise.

| Theorem | Lean | Proof by |
|---|---|---|
| The Riemann hypothesis, Mathlib's `RiemannHypothesis` | [`riemann_hypothesis`](Theorems/Thm_RH_riemann_hypothesis.lean) | OpenAI |
| The Riemann hypothesis for Dirichlet `L`-functions | [`generalized_riemann_hypothesis`](Theorems/Thm_RH_generalized_riemann_hypothesis.lean) | grh-compact, after Levent Alpöge |
| The same for every number field; Artin's and Dedekind's conjectures | [`erh`](Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean), [`artinHolomorphy`](Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean), [`dedekindConjecture`](Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean) | Levent Alpöge |
| Birch and Swinnerton-Dyer, rank part, for every `E/ℚ` | [`weakBSD_rat`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean) | OpenAI |
| The Riemann hypothesis for `L(E, s)`, every `E/ℚ` | [`curveL_zero_re_eq_one`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean) | OpenAI |
| abc, Beal's conjecture, Fermat's Last Theorem | [`conjecture`](Vendor/Whole/Dec14/AbcRow/AbcWire.lean), `OAI.NumberTheory.Beal.conjecture`, [`fermatLastTheorem`](Vendor/Whole/Dec14/BealBridge/BealBridge.lean) | OpenAI |
| abc over every number field | [`uniformImpl`](Vendor/Whole/Dec25/AlpogeP05Bridge/LogMax.lean) | Levent Alpöge |
| The Weil conjectures, in every dimension | `LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`, [`weilConjectures`](Vendor/Whole/Dec28/WeilDischarge/WeilDischarge.lean) | AxiomMath |
| The Weil conjectures for curves | [`weil_conjectures_curves`](Theorems/Thm_RH_P2M_WeilConjectures_weil_conjectures_curves.lean) | Idealson, on Prove2me |
| Mordell–Weil over every number field | `WeierstrassCurve.Affine.fg_point_of_numberField`, [`mordellWeil_canon`](Vendor/Whole/Dec19/MordellWeil/RankDoor.lean) | Michael Stoll |
| `E₈` and the Leech lattice are the densest packings in dimensions 8 and 24 | [`spherePackingConstant_eight`](Vendor/Whole/Dec24/PackingJoins/Viazovska.lean), [`spherePackingConstant_twentyFour`](Vendor/Whole/Dec24/PackingJoins/LeechOptimal.lean) | Math Inc, after Viazovska, and Cohn, Kumar, Miller, Radchenko and Viazovska |
| Binary codes below the 1977 linear-programming bound, and kissing numbers below `2^(0.39661 n)` | `MetricCodes.Johnson.main_binary_theorem`, `…eventually_kissingNumber_lt_published` | OpenAI |
| Six bodies under Newton's gravity can fly to infinity in less than a second, and almost every motion lasts for ever exactly up to five | [`six_fly_off`](Vendor/Whole/Jan01/ShrinkingPair/SixFly.lean), [`lasts_iff`](Vendor/Whole/Jan01/ShrinkingPair/SixFly.lean) | OpenAI |
| The Riemann hypothesis fails in the Selberg class | `SelbergZeros.not_selbergGRH` | A. Henriksson |
| Yang–Mills theory exists on `ℝ⁴` | lattice and statement compiled here ([`wilsonAction_eq`](Vendor/Whole/Dec24/OpenaiLawBridge/Lattice.lean)); the proof is its own package | OpenAI |
| The leading coefficient in Birch and Swinnerton-Dyer | source here, build deferred ([`StrongBSD`](Vendor/Whole/Dec29/StrongBSD/Statement.lean)) | OpenAI |
| Primes at most 246 apart, infinitely often, from Bombieri–Vinogradov | stated here ([`AxiomGap246`](Vendor/Whole/Jan01/BoundedGaps/Defs.lean)), not built | AxiomMath, after Maynard and Polymath |
| Ramanujan's bound and the zeros on the line for `GL_n` | stated here ([`ramanujan_of_gln`](Vendor/Whole/Dec29/GLnWaves/Join.lean), [`waveZerosOnLine_of_gln`](Vendor/Whole/Dec29/GLnWaves/Join.lean)), not built | constantterm/gln |

[Every statement and its status](docs/record/standing.md) also covers OpenAI's recent theorems on cosmic censorship and Navier–Stokes, which are stated here and not compiled.

**The sources**

- [openai/math](https://github.com/openai/math): the extended Riemann hypothesis, abc, Beal, and Birch and Swinnerton-Dyer; and, as statements, cosmic censorship, the N-body problem, Navier–Stokes and the Hecke characters
- [yang-mills-group/YM](https://github.com/yang-mills-group/YM): the package of OpenAI's Yang–Mills submission
- [grh-compact](https://github.com/lsernau/grh-lean): the generalised Riemann hypothesis
- Levent Alpöge's proofs, in the [edition published with Andrew Sutherland's report](https://math.mit.edu/~drew/alpoge-anon-claude/)
- [Fermat's Last Theorem](https://github.com/anthropics/fermats-last-theorem) by Anthropic
- [AxiomMath/Weil](https://github.com/AxiomMath/Weil) and [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks): the Weil conjectures, compiled here (`Ports/AxiomWeil`, 19,587 modules)
- [Prove2me](https://github.com/prove2me/prove2me_workspace): the workspace layout (`Theorems/`, `Solutions/`, `Definitions/`)
- [Mathlib](https://github.com/leanprover-community/mathlib4) and the Lean community

The project also builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and on the [Prove2me](https://github.com/prove2me/prove2me_workspace) workspace layout. [ATTRIBUTION.md](ATTRIBUTION.md) gives the source, commit and licence of each.
