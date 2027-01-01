# Unified Field Lean

Number theory and physics, and the theorems that join them, as one Lean proposition.

[Overview](#overview) · [Hypothesis](#the-hypothesis) · [In pictures](#the-write-up-in-pictures) · [Main results](#main-results) · [Organisation](#how-the-project-is-organised) · [Open problems](#open-problems-and-work-in-progress) · [Verifying](#verifying-a-result) · [Credits](#credits)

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

- `Numbers`: twenty theorems of number theory, among them the Riemann hypothesis and its form for Dirichlet `L`-functions, the rank of every elliptic curve over `ℚ` and its parity, congruent numbers, abc, Ramanujan's bound at every level, and Selberg's theorem.
- `Physics`: the results in physics, themselves one theorem, [`physics`](Physics.lean).
- `Bridges`: twenty theorems that join the two subjects, most of the [connections](#connections) below among them.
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

**Not proved:** that nature is made of such holes, that its charges are this lattice, that space-time is this subspace, and any measured number. No particle mass or coupling constant is derived. The squared shadow masses of the 240 null vectors of lowest energy were computed: the largest is less than 30 times the least, where the squared masses of the known particles span a factor above `10¹¹`. So these are not the known particle masses. The subspace is Boyle and Mygdalas's construction.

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

## Open problems and work in progress

**Open problems**

- **Yang–Mills at weak coupling, and the continuum limit.** This is the part the Millennium problem asks for. The gap reduces to one inequality on one box whose side grows with `β` ([`SmallBox`](Vendor/Whole/Dec23/OneBox/OneBox.lean)). It is also exactly the spectral condition of connection D for the lattice at every coupling ([`open_gap_iff`](Vendor/Whole/Jan01/OneTheory/Everywhere.lean)).
- **Quantum gravity beyond these symmetries.** Metrics with no symmetry, and the limit of infinitely many points at a fixed `ħ`.
- **Deriving one side from the other.** A Hecke operator inside four-dimensional Wilson theory, and quantum gauge fields on a quantum metric. Connection D above is a shared form, not a derivation.
- **Shtukas over `ℚ` above rank 8.** The definition here is satisfied at ranks 2, 4 and 8 ([`doubling_run`](Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean)). At rank 16 it waits on Lehmer's question, whether `τ(p)` is ever zero ([`shtuka_picture_of_published`](Vendor/Whole/Dec30/TreeStitch/ChenevierLannes.lean)) †.
- **The mass of any particle** from the lattice model of matter.

**Work in progress**

- The leading coefficient in the Birch and Swinnerton-Dyer conjecture. It is OpenAI's theorem. Its source is in this repository, and about 12,000 of its modules are still to compile here.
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

To check the main results together, build `Vendor.Whole.Jan01.OneTheory.Theory`. It compiles only if `Theory` is proved on the three standard axioms. One Lean process needs about 17 GB of memory.

To check another result, follow its link, build that module, and run `#print axioms` on the theorem's full name. For Birch and Swinnerton-Dyer, build `Vendor.Whole.Dec24.DensityFunctional.Axioms.WeakBSDProof`: 14,697 modules, with about 15 GB of memory for one Lean process.

The project's own theorems are checked by Lean and have not yet been reviewed by outside experts. Corrections and questions are welcome as [issues](https://github.com/latticedefect/unified-field-lean/issues).

## Credits

This project builds on the formal proofs below. All are compiled here unless the table says otherwise.

| Theorem | Lean | Proof by |
|---|---|---|
| The Riemann hypothesis | [`riemann_hypothesis`](Theorems/Thm_RH_riemann_hypothesis.lean) | OpenAI |
| The Riemann hypothesis for Dirichlet `L`-functions | [`generalized_riemann_hypothesis`](Theorems/Thm_RH_generalized_riemann_hypothesis.lean) | grh-compact, after Levent Alpöge |
| The same for every number field; Artin's and Dedekind's conjectures | [`erh`](Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean), [`artinHolomorphy`](Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean), [`dedekindConjecture`](Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean) | Levent Alpöge |
| Birch and Swinnerton-Dyer, rank part, for every `E/ℚ` | [`weakBSD_rat`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean) | OpenAI |
| The Riemann hypothesis for `L(E, s)`, every `E/ℚ` | [`curveL_zero_re_eq_one`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean) | OpenAI |
| abc, Beal's conjecture, Fermat's Last Theorem | [`conjecture`](Vendor/Whole/Dec14/AbcRow/AbcWire.lean), `OAI.NumberTheory.Beal.conjecture`, [`fermatLastTheorem`](Vendor/Whole/Dec14/BealBridge/BealBridge.lean) | OpenAI |
| abc over every number field | [`uniformImpl`](Vendor/Whole/Dec25/AlpogeP05Bridge/LogMax.lean) | Levent Alpöge |
| The Weil conjectures, in every dimension | [`weilConjectures`](Vendor/Whole/Dec28/WeilDischarge/WeilDischarge.lean) | AxiomMath |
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

The project also builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and on the [Prove2me](https://github.com/prove2me/prove2me_workspace) workspace layout. [ATTRIBUTION.md](ATTRIBUTION.md) gives the source, commit and licence of each.
