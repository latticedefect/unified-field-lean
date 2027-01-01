# Unified Field Lean

Theorems in number theory, general relativity and lattice gauge theory, and theorems that connect them, checked in Lean 4.

Near its singularity, a homogeneous vacuum universe reduces to a billiard on the modular domain `PGL₂(ℤ)\ℍ`, and its quantum states there are the Hecke–Maass forms of number theory. This repository proves that, and works outward from it in both directions: toward quantum gravity and gauge theory, and toward `ζ`, elliptic curves and Hecke operators. The aim is one theory of both. What is proved so far, and what is not, is set out below.

It is built on Lean proofs, [by others](#proofs-by-others), of the Riemann hypothesis and its extensions, the rank part of Birch and Swinnerton-Dyer, abc, Beal's conjecture, Fermat's Last Theorem and the Weil conjectures, all compiled here.

[Main theorems](#main-theorems) · [Map](#how-it-connects) · [Proofs by others](#proofs-by-others) · [Milestones](#milestones) · [Open problems](#open-problems) · [Check it yourself](#check-it-yourself) · [Where things are](#where-things-are) · [Website](https://latticedefect.github.io/unified-field-lean/overview.html)

## Main theorems

### Physics

1. **The quantum states of a vacuum universe near its singularity are Hecke–Maass forms.** The vacuum Bianchi IX equations reduce to the BKL billiard on `PGL₂(ℤ)\ℍ`. The Wheeler–DeWitt equation there has the odd Hecke–Maass forms as a complete basis of states, with unitary evolution.<br>
   *Scope:* homogeneous universes, that is, one point of space. [`RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean)

2. **Einstein's vacuum equations are the classical limit of a quantum lattice.** As `ħ → 0`, states of the lattice follow every periodic Gowdy vacuum metric, and every metric they follow is a vacuum metric.<br>
   *Scope:* metrics that depend on time and one direction, inside one fundamental domain; states with the energy of the metric's waves and total momentum zero. [`rootIIVacuum`](Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean)

3. **In four dimensions, symmetry alone forces Einstein's tensor.** A Lorentz-equivariant law that is a 3-form in the frame and the curvature is `α(Ric − ½Rg) + λg`. Linearity in the curvature is a conclusion, not an assumption.<br>
   *Scope:* the form of the law. The constants `α` and `λ` are not determined. [`natural_einstein`](Vendor/Whole/Jan01/FromSymmetry/FluxEmpty.lean)

4. **At strong coupling, four-dimensional SU(N) lattice Yang–Mills theory has a mass gap, uniform in the volume, for every `N ≥ 2`.** The ranges are explicit: `β ≤ 11/25` for SU(2), `β < 9/40` for SU(3), and `β < N²/40` for `N ≥ 4`.<br>
   *Scope:* these couplings. Weak coupling and the continuum, which the Millennium problem asks for, are open. [`gap_ranges`](Vendor/Whole/Dec31/CurvatureGap/Gap.lean)

5. **Hawking radiation from a rotating black hole.** The Kerr metric solves Einstein's vacuum equations, its horizon emits with Planck's spectrum at temperature `κ/2π`, and it obeys the first law. The angular velocity and the surface gravity are read off the metric.<br>
   *Scope:* a free field on a fixed background, below extremality. [`kerr_isVacuum`](Vendor/Whole/Dec24/GravityLaw/KerrVacuum/Vacuum.lean), [`hawking_metric`](Vendor/Whole/Dec24/GravityLaw/Bogoliubov.lean), [`first_law_of_metric`](Vendor/Whole/Dec24/GravityLaw/Horizon.lean)

### Number theory

6. **Every squarefree `n ≡ 5, 6, 7 (mod 8)` is a congruent number,** the area of a right triangle with rational sides.<br>
   *Scope:* every such `n`, with no hypothesis. It rests on OpenAI's proof of the rank part of Birch and Swinnerton-Dyer; that the one implies the other is due to Stephens (1975). [`isCongruent_of_mod_eight`](Vendor/Whole/Dec25/CongruentNumbers/SixModEight.lean)

7. **The parity of the rank.** The sign of the functional equation of `L(E, s)` is `(−1)^rank`, for every elliptic curve `E` over `ℚ`.<br>
   *Scope:* every `E/ℚ`, from the same proof. [`sign_eq_neg_one_pow_rank`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean)

8. **The nontrivial zeros of `ζ` are the spectrum of the modular surface.** The Lax–Phillips generator has eigenvalues exactly `(ρ − 1)/2`, one for each nontrivial zero `ρ`.<br>
   *Scope:* this restates the Riemann hypothesis as a spectral condition. It is not another proof of it. [`surface_isEigen_iff_zeta`](Vendor/Whole/Dec30/WaveSystem/ModularSpectrum.lean)

9. **Selberg's theorem: even Hecke–Maass forms exist, and there are infinitely many even cusp forms.** At least `cT² − CT log T − 1` of them lie below height `T`.<br>
   *Scope:* level one; a lower bound with some `c > 0`. [`even_waves`](Vendor/Whole/Dec30/WaveSystem/Bump/Selberg.lean), [`even_cusp_count`](Vendor/Whole/Dec30/WaveSystem/TrackL4/Count.lean)

10. **Ramanujan's bound at every prime level.** For primes `ℓ ≠ p`, every eigenvalue of the Hecke operator at `ℓ` on the supersingular curves in characteristic `p`, except `ℓ + 1`, has size at most `2√ℓ`.<br>
    *Scope:* prime level, weight 2. A classical theorem, here in Lean on Anthropic's Fermat library. [`ramanujan_every_level`](Vendor/Whole/Dec23/FltInputs/EveryLevel.lean)

11. **Primes in arithmetic progressions with square-root error, with one constant for every modulus.** The Bombieri–Vinogradov theorem follows, and with it infinitely many pairs of primes at most 246 apart.<br>
    *Scope:* from the proved Riemann hypothesis for Dirichlet `L`-functions. The last step, to 246, is AxiomMath's Lean proof of Polymath's theorem, stated here by name and not built. [`psiAP_bound_uniform`](Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean), [`bombieriVinogradov`](Vendor/Whole/Jan01/BoundedGaps/BV.lean), [`prime_gap_le_246`](Vendor/Whole/Jan01/BoundedGaps/Gaps.lean)

12. **abc holds over every imaginary quadratic field, uniformly in the field.** The error term is `A(1 + log |disc F|)^201`, with one `A` for each `ε`.<br>
    *Scope:* a second proof, by OpenAI's method for `ℚ` rebuilt over these fields, independent of Alpöge's proof for all number fields. [`relativeAbc_imagQuadratic_201`](Vendor/Whole/Dec25/NumberFieldAbc/OnePlaceProbes.lean)

### Joining the two

13. **Hecke operators are sums over covers of solutions of Einstein's equations.** A space-time with two commuting symmetries carries a torus. Its degree-`p` covers are again solutions, and the sum of a wave over them is the Hecke operator `T_p`.<br>
    *Scope:* Gowdy metrics, at every prime `p`. [`cover_isGowdySolution`](Vendor/Whole/Dec24/GravityLaw/HoleCover.lean), [`coverOp_eq_heckeOp`](Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean)

14. **Hecke eigenvalues give the area law of Yang–Mills theory.** Averaged over the primes with Wilson's weight, the eigenvalues of distinct Hecke–Maass forms give Wilson's area law for SU(2), at every coupling.<br>
    *Scope:* two dimensions. It rests on theorems of constantterm/gln, proved in Lean and stated here by name. [`area_law_from_the_billiard`](Vendor/Whole/Dec31/DistinctWaves/Waves.lean)

Each uses only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. Two take a named input proved in Lean elsewhere: the step to 246 in 11, and 14. The others take none. The main results in physics are also collected in one theorem, [`physics`](Physics.lean).

## How it connects

```mermaid
flowchart LR
  RH["<b>Proved by others</b><br/>Riemann hypothesis and its extensions"]
  FLT["<b>Proved by others</b><br/>Modular curves, from the Fermat library"]
  BSD["<b>Proved by others</b><br/>Birch–Swinnerton-Dyer rank part; abc over ℚ"]

  HM["<b>Number theory</b><br/>Hecke–Maass forms and the modular surface, with the zeros of ζ"]
  RAM["<b>Number theory</b><br/>Ramanujan's bound at every prime level"]
  CN["<b>Number theory</b><br/>Congruent numbers, parity of ranks, abc over quadratic fields"]

  B9["<b>Physics</b><br/>Quantum states near the singularity"]
  GOW["<b>Physics</b><br/>Einstein's equations from a quantum lattice, ħ → 0"]
  YM2["<b>Physics</b><br/>SU(2) Yang–Mills in two dimensions"]
  GAP["<b>Physics</b><br/>SU(N) mass gap in four dimensions, strong coupling"]

  NS["<b>Open</b><br/>Quantum gravity with no symmetry"]
  WC["<b>Open</b><br/>Weak coupling and the continuum"]

  RH --> HM
  FLT --> RAM
  HM ===|A| B9
  HM ===|B| GOW
  HM ===|"C †"| YM2
  RAM ===|D| GAP
  GOW -.-> NS
  GAP -.-> WC
  BSD --> CN

  classDef input fill:#e8eef7,stroke:#4a6fa5,color:#111
  classDef nt fill:#e6f4ea,stroke:#2e7d32,color:#111
  classDef ph fill:#fff4e0,stroke:#b26a00,color:#111
  classDef open fill:#fdecea,stroke:#c62828,color:#111,stroke-dasharray:4 3
  class BSD,RH,FLT input
  class CN,HM,RAM nt
  class B9,GOW,YM2,GAP ph
  class NS,WC open
```

Arrows run from a result to what is built on it, and dotted arrows lead to what is open. The thick lines are the theorems that join number theory to physics:

| | The join | Lean |
|---|---|---|
| **A** | The quantum states near the singularity are the odd Hecke–Maass forms. | [`RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean) |
| **B** | The sum over degree-`p` covers of a solution of Einstein's equations is the Hecke operator `T_p`. | [`coverOp_eq_heckeOp`](Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean) |
| **C** | Averages of Hecke eigenvalues over the primes give the area law of two-dimensional SU(2) Yang–Mills, at every coupling. † | [`area_law_from_the_billiard`](Vendor/Whole/Dec31/DistinctWaves/Waves.lean) |
| **D** | Ramanujan's bound and the lattice mass gap have one form: every eigenvalue of an operator, except the top one, satisfies `λ² ≤ 4q`, strictly for the gap. Each side is proved separately; neither is derived from the other. | [`every_level_root`](Vendor/Whole/Dec27/PastExtremal/Root.lean), [`uniformGap_iff_root`](Vendor/Whole/Dec27/PastExtremal/Root.lean) |

† rests on theorems of constantterm/gln, which are proved in Lean and stated here by name, but not built here.

[The full map](docs/ARCHITECTURE.md) has every arrow with its theorem. [The dictionary](docs/record/dictionary.md) lists the identities one by one.

## Proofs by others

This project builds on these. All are compiled here unless the table says otherwise.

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
| The Riemann hypothesis fails in the Selberg class | `SelbergZeros.not_selbergGRH` | A. Henriksson |
| Yang–Mills theory exists on `ℝ⁴` | lattice and statement compiled here ([`wilsonAction_eq`](Vendor/Whole/Dec24/OpenaiLawBridge/Lattice.lean)); the proof is its own package | OpenAI |
| The leading coefficient in Birch and Swinnerton-Dyer | source here, build deferred ([`StrongBSD`](Vendor/Whole/Dec29/StrongBSD/Statement.lean)) | OpenAI |
| Primes at most 246 apart, infinitely often, from Bombieri–Vinogradov | stated here ([`AxiomGap246`](Vendor/Whole/Jan01/BoundedGaps/Defs.lean)), not built | AxiomMath, after Maynard and Polymath |
| Ramanujan's bound and the zeros on the line for `GL_n` | stated here ([`ramanujan_of_gln`](Vendor/Whole/Dec29/GLnWaves/Join.lean), [`waveZerosOnLine_of_gln`](Vendor/Whole/Dec29/GLnWaves/Join.lean)), not built | constantterm/gln |

[Every statement and its status](docs/record/standing.md), including OpenAI's recent theorems on cosmic censorship, Navier–Stokes and the N-body problem, which are stated here and not built.

## Milestones

Beyond the main theorems, largest first in each list. [The full record](docs/record/milestones.md) has the details and about a hundred more.

### More in number theory

- **Congruent numbers.** `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`, and no prime `p ≡ 3 (mod 8)` is. [`isCongruent_iff_curveL_eq_zero`](Vendor/Whole/Dec25/CongruentNumbers/Tunnell.lean), [`not_isCongruent_prime`](Vendor/Whole/Dec25/CongruentNumbers/Genocchi.lean)
- **`L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite,** for every `E/ℚ`. [`curveL_one_ne_zero_iff_finite`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean)
- **Jacquet–Langlands** for supersingular curves at every prime level, and one to one at level 167. [`brandt_hecke_exact_every_level`](Vendor/Whole/Dec29/RHPhysics/HeckeLattice.lean), [`jl167_joint`](Vendor/Whole/Dec31/JL167/AllPrimes.lean)
- **Eichler's trace formula** at every prime level `p ≥ 5`. [`eichler_trace_formula`](Vendor/Whole/Jan01/EichlerTrace/Assembly.lean)
- **Primes in number fields.** `|ψ_K(x) − x| ≤ C √x log² x` for every number field `K`. [`psiBoundK_all`](Vendor/Whole/Dec26/NFExplicit/RieszVonKoch.lean)
- **Twin primes.** `μ(n) μ(n + 2)` is the product of the local signs of a Frey curve at its odd nodes, and the sign of its `L`-function is `(−1)^rank`. [`twin_parity_nodes`](Vendor/Whole/Dec30/FreyChain/Chain.lean), [`twinFrey_sign`](Vendor/Whole/Dec30/FreyChain/TwinFrey.lean)
- **Szpiro's and Hall's conjectures, and Lang's height bound,** from abc. [`szpiro_of_abc`](Vendor/Whole/Dec24/FourRows/FourRows.lean), [`hall_of_abc`](Vendor/Whole/Dec24/FourRows/FourRows.lean), [`lang_of_abc`](Vendor/Whole/Dec24/FourRows/FourRows.lean)
- **Integral points.** At most `C^{1 + rank}` on every minimal curve `y² = x³ + Ax + B`, with one `C`. [`integralPoints_le_of_abc`](Vendor/Whole/Dec24/FourRows/FourRows.lean)
- **The symmetric square `L`-function** of every odd Hecke–Maass form is entire. [`symSqEntire`](Vendor/Whole/Dec25/SymSqEntire/Shimura/Proved.lean)
- **Deligne's bound** `|τ(p)| ≤ 2p^{11/2}`, in two proved halves that do not yet share one Lean environment. [`towerLefschetz`](Vendor/Whole/Dec29/TowerShape/Proved.lean), [`deligneBound_of_towerLefschetz`](Vendor/Whole/Dec29/RamanujanTau/Deligne.lean)
- **The Riemann hypothesis and Lang–Weil** for every smooth proper geometrically irreducible variety over a finite field. [`riemannHypothesis`](Vendor/Whole/Dec29/WeilRH/WeilRH.lean), [`langWeil`](Vendor/Whole/Dec29/WeilRH/WeilRH.lean)
- **A Hilbert space for Weil's form.** Translation acts on it unitarily, and its eigenvalues are exactly the zeros of `ζ`. It uses the Riemann hypothesis. [`one_space_both`](Vendor/Whole/Dec31/MeetIntegers/Both.lean)
- **The zeta function of every elliptic curve over `ℚ`:** its zeros lie on `Re s = ½` and `3/2`, and its pole at `1` has order `rank + 1`. [`zeros_on_lines`](Vendor/Whole/Dec25/CurveZeta/HasseWeil.lean), [`pole_one`](Vendor/Whole/Dec25/CurveZeta/HasseWeil.lean)
- **Deuring's theorem** at every prime: supersingular endomorphism rings are maximal orders. [`deuringEnd_every_prime`](Vendor/Whole/Dec23/FltInputs/Applied.lean)
- **Ogg's theorem:** all supersingular `j`-invariants lie in `𝔽_p` exactly when `p` divides the order of the Monster. [`ogg`](Vendor/Whole/Dec24/OggTheorem/OggJoins.lean)
- **Serre's equidistribution law** for the supersingular isogeny graphs, at every prime. [`serreMoments_supersingular`](Vendor/Whole/Dec27/PastExtremal/EntryMult.lean)
- **Hodge classes** on powers of an elliptic curve come from divisors, in the exterior-algebra model of cohomology. [`hodge_classes_generated_by_divisors_all`](Vendor/Whole/Dec27/CMTorus/HodgeInv.lean)
- **Even unimodular lattices** of rank 8, 16 and 24: one, two and twenty-four. [`mordellRank8`](Vendor/Whole/Dec24/WittEight/Mordell.lean), [`wittRank16`](Vendor/Whole/Dec24/WittSixteen/Witt.lean), [`niemeier`](Vendor/Whole/Dec24/NiemeierClasses/NiemeierTheorem.lean)
- **Hermite's bounds in dimensions 8 and 24,** attained only by `E₈` and the Leech lattice. [`e8_extremal_iff`](Vendor/Whole/Dec30/HermiteJoin/E8Unique.lean), [`min_two_iff_leech`](Vendor/Whole/Dec30/HermiteJoin/Hermite.lean)
- **Hecke's functional equation** for the Dedekind zeta function of every number field. [`completedDedekind_one_sub`](Vendor/Whole/Dec25/InputJoins/DedekindFE.lean)
- **Jensen polynomials** of `Ξ` have only real zeros, and the zeros of `H_t` are all real exactly for `t ≥ 0`. [`jensen_hyperbolic`](Vendor/Whole/Dec24/JensenHyperbolic/Polya.lean), [`landed`](Vendor/Whole/Dec30/HeatPull/HeatPull.lean), [`no_margin`](Vendor/Whole/Dec30/HeatPull/HeatPull.lean)
- **Hardy's theorem:** infinitely many zeros of `ζ` lie on the critical line. [`hardy_zeta`](Theorems/Thm_RH_Hardy_hardy_zeta.lean)
- **Two-point Chowla over `𝔽_q[t]`** in every degree `n ≥ 2`, for odd `q ≥ 256n²`. [`chowla_two_point`](Vendor/Whole/Jan01/ChowlaAll/Chowla.lean)
- **Mills' theorem,** and Fermat–Catalan and Darmon–Granville as Formal Conjectures states them. [`mills_exists`](Vendor/Whole/Dec29/FormalConjectures/Mills.lean), [folder](Vendor/Whole/Dec29/FormalConjectures)
- **Shtukas over `ℚ`.** A candidate definition, satisfied at ranks 2, 4 and 8 by `ℤ²`, `D₄` and `E₈`. [`doubling_run`](Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean)

### More in physics

- **Wilson's area law** for every SU(N), `N ≥ 2`, at `β < N²/24`, with explicit constants: the theorem of Cao, Nissim and Sheffield. [`wilson_loop_area`](Vendor/Whole/Dec31/CurvatureGap/Loop.lean)
- **The Gowdy lattice with no condition on the states but bounded energy:** the limit is Einstein's equations with null radiation as the source. [`rootII_light`](Vendor/Whole/Dec31/RipplesLight/RootIILight.lean)
- **The Gowdy lattice across the walls** of the fundamental domain, with all of the vacuum equations. [`rootIIVacuumUnfolded`](Vendor/Whole/Jan01/UnfoldedMomentum/JointVac.lean)
- **Superpositions.** States that follow different metrics become orthogonal as `ħ → 0`, and a superposition follows their mixture, with weights `|aᵢ|²`. [`superposition`](Vendor/Whole/Dec31/UniverseMix/UniverseMix.lean)
- **The continuum limit of the circle at small coupling** is a free massless field, with a vacuum and a unitary evolution. [`continuumCore`](Vendor/Whole/Dec30/FreeString/Core.lean), [`circleExistence`](Vendor/Whole/Dec30/FreeString/Theory.lean)
- **Two-dimensional rotors** with three or more components decay exponentially at every coupling, uniformly in the volume. [`rotorGap2D`](Vendor/Whole/Dec23/RotorGap/TorusGap.lean)
- **Yang–Mills in two dimensions** has a gap at every coupling. In four, SU(2) has one at weak coupling on a fixed twisted torus. [`uniformGap2D`](Vendor/Whole/Dec24/TwoDTransfer/WilsonSlice.lean), [`twisted_torus_gap`](Vendor/Whole/Dec29/TwistedTorus/Gap.lean)
- **Blocked SU(2)** has a gap and an area law from every starting coupling, after enough blocking steps. The comparison with the fine lattice is open. [`mk_uniformGapW`](Vendor/Whole/Dec25/WeakCoupling/BlockGap.lean), [`blocked_flux_area`](Vendor/Whole/Dec25/WeakCoupling/BlockedArea.lean)
- **Carter's constant** from the Walker–Penrose twistor, and the separation of Dirac's equation around a Kerr hole. [`carter_const_of_twistor`](Vendor/Whole/Dec26/DiracTwistor/WalkerPenrose.lean), [`dirac_separation`](Vendor/Whole/Dec26/DiracTwistor/DiracSeparation.lean)
- **Ringström's theorem:** the past attractor of generic vacuum Bianchi IX solutions lies in the Mixmaster attractor. [`ringstrom`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean)
- **Lee–Yang** for rotors with any number of components, and for every Hecke operator. [`leeYangRotors`](Vendor/Whole/Dec23/RotorLeeYang/RotorProof.lean), [`leeYang_circle`](Vendor/Whole/Dec14/HeckeLeeYang/HeckeLeeYang.lean)
- **Four dimensions.** Among dimensions `n ≥ 3`, only in four do vacuum curvature waves exist while every law of Lovelock type has a unique vacuum of constant curvature. [`only_four_all`](Vendor/Whole/Dec31/CascadeBoxes/OnlyFourAll.lean)
- **Radiation as a gauge field.** Near each moment, the radiation of a closed Friedmann universe is a classical SU(2) field solving Yang–Mills on the moving metric. [`every_universe_has_a_field`](Vendor/Whole/Dec31/GaugeUniverse/Coupled.lean)
- **Dirac's operator on a lattice:** nearest-neighbour hopping on the face-centred cubic lattice, with one massless mode. [`hop_is_dirac`](Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean), [`one_massless_wave`](Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean)
- **Schrödinger's equation from the same lattice,** in any real potential, with error `C t/n²`; and from Dirac's equation, with error `C(1 + |t|)/c`. [`lattice_follows`](Vendor/Whole/Jan01/SchrodingerJoin/Box.lean), [`dirac_to_schrodinger`](Vendor/Whole/Jan01/SchrodingerJoin/Slow.lean)
- **On the Kerr family:** the Penrose inequality, and no overspinning by scalar waves at first order. [`penrose_kerr`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean), [`no_overspin`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean)

### Number theory and physics together

These are identities between formulas. They show one algebra behind several subjects; they do not say that a lattice is a black hole.

- **Hecke polynomials and Kerr horizons.** For `λ² ≥ 4q`, the roots of `x² − λx + q` are twice the horizon radii of the Kerr metric with `M = λ/4`, `a = √q/2`. For `λ² ≤ 4q`, Ramanujan's bound, they are complex conjugates. [`hole_frobenius`](Vendor/Whole/Dec13/RhoDelta/Fabric.lean)
- **SU(3) from a number field.** The Hecke eigenvalues of Loeffler's form over `ℚ(√−7)` sample the SU(3) one-plaquette law at every coupling. † [`loeffler_wilson`](Vendor/Whole/Dec31/SU3Form/Full.lean)
- **Euler factors as plaquettes.** With the normalised square of the Euler factor at `q` as weight, two-dimensional SU(2) has string tension exactly `½ log q` for each half unit of spin. [`exact_tension`](Vendor/Whole/Dec31/PrimePlaquette/PrimePlaquette.lean)
- **Frobenius as a Lorentz transformation.** For a Frobenius eigenvalue `α = √p e^{iθ}` of an elliptic curve over `𝔽_p`, `diag(α, α⁻¹)` acts on Minkowski space as a boost of rapidity `log p` and a rotation by `2θ`. [`curve_moves`](Vendor/Whole/Jan01/LightVortex/FourSpace.lean)
- **Kneser neighbours as boosts.** Two `p`-neighbouring even lattices become one lattice after a hyperbolic plane is added. [`map_nbrIso`](Vendor/Whole/Dec24/D16Rung/Rank18.lean)
- **The torus between Kerr's horizons.** When the horizon radii are in the ratio `p`, so are the angular velocities. The path of the torus's shape in `PGL₂(ℤ)\ℍ` tends to a closed one, whose period comes from a Pell equation. [`inner_horizon_cover_rung`](Vendor/Whole/Dec24/GravityLaw/KerrTorus.lean), [`period_eq_arcosh`](Vendor/Whole/Dec24/GravityLaw/HoleBilliard.lean)
- **Myers–Perry metrics and primes.** For any finite set of primes there is a vacuum black hole whose horizon angular velocities are proportional to their logarithms, with dense horizon flow. [`height_spacetime`](Vendor/Whole/Jan01/LightVortex/OneClock.lean)
- **A question of Hartnoll and Yang.** The local factors of an odd Hecke–Maass form never glue to one global character. [`no_global_character`](Vendor/Whole/Dec22/HartnollAdelic/WaveNoGlue.lean)

### A model of matter

This part is different in kind. The statements are theorems about a lattice and a graph. That nature is built on them is the hypothesis of the author's thesis, and it is not established.

- **One Standard Model family in the roots of `E₈`,** in three copies, each member with its charges. [`gen16_roots`](Vendor/Whole/Dec30/ThesisCh8/Generations.lean), [`one_generation`](Vendor/Whole/Dec30/ThesisCh8/Generations.lean)
- **Charges in thirds.** In `E₈`, any additive charge that is whole on the colourless roots takes values in thirds, fixed by colour. [`charge_forced`](Vendor/Whole/Jan01/FourColours/Frame.lean)
- **Where it fails.** `E₈`'s own coupling gives the charged leptons the masses of the down quarks. Measured masses differ. [`electron_is_down`](Vendor/Whole/Jan01/Leptons/Relation.lean)
- **A fixed point near `α⁻¹`.** An equation built from the supersingular graph at 167 has the one fixed point `137.0359990839999978500…`. CODATA gave `137.035999084(21)` in 2018 and `137.035999177(21)` in 2022. Why the graph's invariants enter as they do is not derived. [`alpha_from_network`](Vendor/Whole/Dec31/AlphaNetwork/FromNetwork.lean)

## Open problems

- **The Yang–Mills gap at weak coupling, and the continuum limit.** The gap comes down to one inequality on one box whose side grows with `β`. [`SmallBox`](Vendor/Whole/Dec23/OneBox/OneBox.lean)
- **Quantum gravity beyond these symmetries:** metrics with no symmetry, and the limit of infinitely many points at a fixed `ħ`.
- **A derivation of one side from the other:** a Hecke operator inside four-dimensional Wilson theory, and quantum gauge fields on a quantum metric.
- **Shtukas over `ℚ` above rank 8.** At rank 16 the picture waits on Lehmer's question, whether `τ(p)` is ever zero. † [`shtuka_picture_of_published`](Vendor/Whole/Dec30/TreeStitch/ChenevierLannes.lean)
- **The mass of any particle** from the model above.

[The full list](docs/record/open.md) names every open statement in Lean. [LIVE_PROOF.md](LIVE_PROOF.md) goes through the gravity and Yang–Mills chains link by link.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
git clone --depth 1 https://github.com/latticedefect/unified-field-lean.git
cd unified-field-lean
lake exe cache get
lake build +FinalCheck
```

[FinalCheck.lean](FinalCheck.lean) compiles only if both Riemann hypothesis theorems rest on the three standard axioms and nothing else. The first build compiles about 2,100 modules besides Mathlib.

To check another result, follow its link, build that module, and run `#print axioms` on the theorem's full name. For Birch and Swinnerton-Dyer, build `Vendor.Whole.Dec24.DensityFunctional.Axioms.WeakBSDProof`: 14,697 modules, with about 15 GB of memory for one Lean process.

Most of the project's own theorems have been checked by Lean and not yet reviewed by outside experts. Corrections and questions are welcome as [issues](https://github.com/latticedefect/unified-field-lean/issues).

## Where things are

| Path | What it holds |
|---|---|
| [Physics.lean](Physics.lean) | the main results in physics as one theorem, and what is open |
| [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) | the full map, and every folder by subject |
| [docs/record/](docs/record/README.md) | every result by subject, with its Lean names |
| [Vendor/Whole/](Vendor/Whole) | this project's Lean, by date and subject |
| [Theorems/](Theorems), [Solutions/](Solutions), [Definitions/](Definitions) | the first phase: statements, proofs and definitions |
| [Ports/](Ports) | proofs by others, adapted to this Lean and Mathlib |
| [compute/](compute), [Certificates/](Certificates) | computations, and the data the kernel checks |
| [dag/viewer/](dag/viewer/) | the source of [the website](https://latticedefect.github.io/unified-field-lean/overview.html) |

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.lean](lakefile.lean).

**Built on** [Mathlib](https://github.com/leanprover-community/mathlib4), [openai/math](https://github.com/openai/math), [yang-mills-group/YM](https://github.com/yang-mills-group/YM), [grh-compact](https://github.com/lsernau/grh-lean), [Levent Alpöge's proofs](https://math.mit.edu/~drew/alpoge-anon-claude/), Anthropic's [Fermat's Last Theorem](https://github.com/anthropics/fermats-last-theorem), [AxiomMath/Weil](https://github.com/AxiomMath/Weil) and [Stacks](https://github.com/AxiomMath/Stacks), and the [Prove2me](https://github.com/prove2me/prove2me_workspace) workspace. [ATTRIBUTION.md](ATTRIBUTION.md) gives the commit, licence and location of each.
