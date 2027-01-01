# Results

[The front page](../README.md) has the short version. This page has the main theorems in full, then further results, one line each. [The record](record/README.md) has the long form of everything, by subject. The main results are also one Lean proposition, [`Theory`](../Vendor/Whole/Jan01/OneTheory/Theory.lean).

[Main theorems](#main-theorems) · [Further results](#further-results): [number theory](#more-in-number-theory), [physics](#more-in-physics), [the two together](#number-theory-and-physics-together), [a model of matter](#a-model-of-matter)

## Main theorems

Each has its claim, its scope, and links to the Lean. All use only Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. A dagger † marks a step that uses a result not compiled in this repository.

### Physics

1. **The quantum states of a vacuum universe near its singularity are Hecke–Maass forms.** The vacuum Bianchi IX equations reduce to the BKL billiard on `PGL₂(ℤ)\ℍ`. There the odd Hecke–Maass forms are a complete basis for the Wheeler–DeWitt equation, with unitary evolution. Up to height `T ≥ 1` there are `T²/24` of them, within `23 T^{5/3}`, and none of their mass escapes into the cusp.<br>
   *Scope:* homogeneous universes, that is, one point of space. [`RootI`](../Vendor/Whole/Dec24/GravityLaw/Root/Path.lean), [`table_weyl_law`](../Vendor/Whole/Dec24/GravityLaw/WeylLaw/OnTable.lean), [`noEscape`](../Vendor/Whole/Dec25/NoEscape/Join.lean)

2. **Einstein's vacuum equations are the classical limit of a quantum lattice.** As `ħ → 0`, its states follow every periodic Gowdy vacuum metric, and only vacuum metrics. With no condition but bounded energy, the limit is Einstein's equations with null radiation as the source.<br>
   *Scope:* metrics in time and one direction, inside one fundamental domain. In the vacuum case, states with the energy of the metric's waves and zero total momentum. [`rootIIVacuum`](../Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean), [`rootII_light`](../Vendor/Whole/Dec31/RipplesLight/RootIILight.lean)

3. **In four dimensions, symmetry alone forces Einstein's tensor.** A Lorentz-equivariant law that is a 3-form in the frame and the curvature is `α(Ric − ½Rg) + λg`. That it is linear in the curvature is proved, not assumed.<br>
   *Scope:* the constants `α` and `λ` stay free. [`natural_einstein`](../Vendor/Whole/Jan01/FromSymmetry/FluxEmpty.lean)

4. **At strong coupling, SU(N) lattice Yang–Mills theory in four dimensions has a mass gap and confines, for every `N ≥ 2`.**
   - Mass gap, uniform in the volume: `β ≤ 11/25` for SU(2), `β < 9/40` for SU(3), `β < N²/40` for `N ≥ 4`. [`gap_ranges`](../Vendor/Whole/Dec31/CurvatureGap/Gap.lean)
   - Area law for Wilson loops: `β < N²/24`, the theorem of Cao, Nissim and Sheffield. [`wilson_loop_area`](../Vendor/Whole/Dec31/CurvatureGap/Loop.lean)
   - No zeros of the partition function in a strip around the couplings of the gap, for all large boxes. [`noZeros_ranges`](../Vendor/Whole/Dec31/CurvatureGap/MixStrip.lean)
   - As `β → 0`, for `N ≥ 3`: string tension `E(β)` and lightest glueball mass `4E(β)`, to leading order. [`string_two_sides`](../Vendor/Whole/Dec27/ColourClimb/StringAllN.lean), [`mass_four_links`](../Vendor/Whole/Dec27/ColourOrbits/ColourMass.lean)

   *Scope:* strong coupling. Weak coupling and the continuum, which the Millennium problem asks for, are open.

5. **Exact black holes, and the temperature of horizons.**
   - Kerr, Kerr with a cosmological constant of either sign, and Myers–Perry in every even dimension from four all solve Einstein's equations. [`kerr_isVacuum`](../Vendor/Whole/Dec24/GravityLaw/KerrVacuum/Vacuum.lean), [`isEinstein_turning`](../Vendor/Whole/Jan01/TurningLambda/Hole.lean), [`mpMetric_isVacuum`](../Vendor/Whole/Dec24/GravityLaw/MyersPerryVacuum/Vacuum.lean)
   - Kerr's horizon radiates at `κ/2π`, with Planck's spectrum for scalar quanta and Fermi's for massless quanta of spin ½, and it obeys the first law. [`hawking_metric`](../Vendor/Whole/Dec24/GravityLaw/Bogoliubov.lean), [`first_law_of_metric`](../Vendor/Whole/Dec24/GravityLaw/Horizon.lean), [`hole_spin_half`](../Vendor/Whole/Jan01/Pauli/Hole.lean)
   - Kerr has no scalar mode of real frequency, apart from `0` and `mΩ₊`, which are not covered. [`hole_noMode_all`](../Vendor/Whole/Dec24/GravityLaw/Greybody/ModeStability.lean)
   - An observer in de Sitter space sees the temperature `H/2π`, for every mass and dimension. [`observer_warm`](../Vendor/Whole/Jan01/SphereField/Observer.lean)

   *Scope:* free fields on a fixed background; Kerr below extremality.

### Number theory

6. **Every squarefree `n ≡ 5, 6, 7 (mod 8)` is a congruent number,** the area of a right triangle with rational sides.<br>
   *Scope:* no hypothesis. It uses OpenAI's rank theorem; that the one implies the other is due to Stephens (1975). [`isCongruent_of_mod_eight`](../Vendor/Whole/Dec25/CongruentNumbers/SixModEight.lean)

7. **The sign of the functional equation of `L(E, s)` is `(−1)^rank`, for every elliptic curve over `ℚ`.** And if `∏_{p ≤ x} N_p/p` grows like `C (log x)^r`, the original form of Birch and Swinnerton-Dyer, then `r` is the rank (Goldfeld).<br>
   *Scope:* both use OpenAI's rank theorem. The product grows so exactly when `Σ_{n ≤ x} Λ_E(n)/√n = o(√x log x)`; whether it does is open. [`sign_eq_neg_one_pow_rank`](../Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean), [`deepRHCentre_exponent`](../Vendor/Whole/Jan01/DeepCentre/CentreJoin.lean), [`deepRHCentre_iff_conrad`](../Vendor/Whole/Jan01/CurveSatoTate/Law.lean)

8. **The nontrivial zeros of `ζ` are the spectrum of the modular surface.** The eigenvalues of its Lax–Phillips generator are exactly `(ρ − 1)/2`.<br>
   *Scope:* a restatement of the Riemann hypothesis, not another proof of it. [`surface_isEigen_iff_zeta`](../Vendor/Whole/Dec30/WaveSystem/ModularSpectrum.lean)

9. **Even Hecke–Maass forms exist, and there are infinitely many even cusp forms** (Selberg). At least `cT² − CT log T − 1` lie below height `T`.<br>
   *Scope:* level one, for some `c > 0`. [`even_waves`](../Vendor/Whole/Dec30/WaveSystem/Bump/Selberg.lean), [`even_cusp_count`](../Vendor/Whole/Dec30/WaveSystem/TrackL4/Count.lean)

10. **Supersingular curves and modular forms, at every prime level `p`.** For the Hecke operator at `ℓ ≠ p` on the supersingular curves in characteristic `p`:
    - its eigenvalues on vectors of sum zero are eigenvalues of `T_ℓ` on `S₂(Γ₀(p))` (Jacquet–Langlands), of size at most `2√ℓ` (Ramanujan); [`brandt_hecke_exact_every_level`](../Vendor/Whole/Dec29/RHPhysics/HeckeLattice.lean), [`ramanujan_every_level`](../Vendor/Whole/Dec23/FltInputs/EveryLevel.lean)
    - as `p` grows they follow Serre's law; [`serreMoments_supersingular`](../Vendor/Whole/Dec27/PastExtremal/EntryMult.lean)
    - for `p ≥ 5` its trace is a sum of class numbers (Eichler). [`eichler_trace_formula`](../Vendor/Whole/Jan01/EichlerTrace/Assembly.lean)

    *Scope:* weight 2. Classical theorems, here in Lean on Anthropic's Fermat library.

11. **Primes in arithmetic progressions, with one constant for every modulus.** The error is of square-root size, and the least prime `p ≡ a (mod Q)` is at most `K (φ(Q)(1 + log(Q + 1)))²`. Bombieri–Vinogradov follows, and then infinitely many pairs of primes at most 246 apart. †<br>
    *Scope:* from the proved Riemann hypothesis for Dirichlet `L`-functions. † The step to 246 is Polymath's theorem, in AxiomMath's Lean proof. [`psiAP_bound_uniform`](../Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean), [`least_prime_AP_sharp`](../Vendor/Whole/Dec26/PrimesInAP/LeastPrimeSharp.lean), [`bombieriVinogradov`](../Vendor/Whole/Jan01/BoundedGaps/BV.lean), [`prime_gap_le_246`](../Vendor/Whole/Jan01/BoundedGaps/Gaps.lean)

12. **abc holds over every imaginary quadratic field, uniformly in the field,** with error `A(1 + log |disc F|)^201`, one `A` for each `ε`.<br>
    *Scope:* a second proof, by OpenAI's method for `ℚ`, independent of Alpöge's for all number fields. [`relativeAbc_imagQuadratic_201`](../Vendor/Whole/Dec25/NumberFieldAbc/OnePlaceProbes.lean)

13. **The parity input of the twin prime problem holds, and it is a statement about ranks.** `μ(m² − 1)` averages to zero. † For odd `n` with `n(n + 2)` squarefree, `μ(n) μ(n + 2)` is the product of the local signs of the Frey curve `y² = x(x − n)(x + 2)` at its odd nodes, so these curves have even rank as often as odd, counted with the sign `(−2/n)`. †<br>
    *Scope:* not a proof of the twin prime conjecture. † Uses OpenAI's two-point Chowla theorem and the classical formula for local root numbers, neither compiled here. [`twinParityZ`](../Vendor/Whole/Jan01/TwinParity/Close.lean), [`twin_parity_nodes`](../Vendor/Whole/Dec30/FreyChain/Chain.lean), [`twinFrey_sign`](../Vendor/Whole/Dec30/FreyChain/TwinFrey.lean), [`frey_ranks_average`](../Vendor/Whole/Jan01/TwinParity/Joins.lean)

14. **Every symmetric power of an odd Hecke–Maass form is a cusp form** on `GL_{m+1}` over `ℚ`, unramified at every prime. †<br>
    *Scope:* level one. † Uses theorems of constantterm/gln, proved in Lean. [`wave_powers`](../Vendor/Whole/Dec31/WavePowers/WavePowers.lean)

### Joining the two

15. **Hecke operators are sums over covers of solutions of Einstein's equations.** A space-time with two commuting symmetries carries a torus. Its degree-`p` covers are again solutions, and the sum of a wave over them is `T_p`.<br>
    *Scope:* Gowdy metrics, at every prime `p`. [`cover_isGowdySolution`](../Vendor/Whole/Dec24/GravityLaw/HoleCover.lean), [`coverOp_eq_heckeOp`](../Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean)

16. **Hecke eigenvalues give the area law of Yang–Mills theory.** Averaged over the primes with Wilson's weight, the eigenvalues of distinct Hecke–Maass forms give Wilson's area law for SU(2), at every coupling. †<br>
    *Scope:* two dimensions. † Uses theorems of constantterm/gln, as in 14. [`area_law_from_the_billiard`](../Vendor/Whole/Dec31/DistinctWaves/Waves.lean)

The main results in physics are also one theorem, [`physics`](../Physics.lean).

## Further results

Beyond the main theorems, largest first in each list. [The milestones](record/milestones.md) have the details, and about a hundred more.

### More in number theory

- **Congruent numbers.** `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`, and no prime `p ≡ 3 (mod 8)` is. [`isCongruent_iff_curveL_eq_zero`](../Vendor/Whole/Dec25/CongruentNumbers/Tunnell.lean), [`not_isCongruent_prime`](../Vendor/Whole/Dec25/CongruentNumbers/Genocchi.lean)
- **Theta series on `Γ₀(N)`** (Schoeneberg's theorem). The theta series of an even integral lattice of even rank `n` transforms as a modular form of weight `n/2` on `Γ₀(N)`, with the quadratic character of `(−1)^{n/2} |L*/L|`; the same with harmonic coefficients. At level 167 it gives eleven linearly independent forms of weight 3. [`theta_multiplier`](../Vendor/Whole/Jan01/LevelTheta/Multiplier.lean), [`theta_multiplierP`](../Vendor/Whole/Jan01/LevelTheta/Harmonic.lean), [`independent_167`](../Vendor/Whole/Jan01/LevelTheta/Independence.lean)
- **The symmetric square of an elliptic curve.** The prime number theorem for `Sym² E`, for every elliptic curve over `ℚ`, from the equidistribution of Frobenius angles in OpenAI's rank proof. [`symSquarePNT`](../Vendor/Whole/Jan01/CurveSatoTate/Law.lean)
- **`L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite,** for every `E/ℚ`. [`curveL_one_ne_zero_iff_finite`](../Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean)
- **Artin's primitive root conjecture.** Hooley's hypothesis, the one analytic input of his 1967 proof, holds for every integer `a`. Others have combined the two in Lean ([Palomar registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000073)); that proof is not built here. [`hooleyHypothesis`](../Vendor/Whole/Dec29/FormalConjectures/Hooley.lean)
- **Primes in number fields.** `|ψ_K(x) − x| ≤ C √x log² x` for every number field `K`. [`psiBoundK_all`](../Vendor/Whole/Dec26/NFExplicit/RieszVonKoch.lean)
- **Szpiro's and Hall's conjectures, and Lang's height bound,** from abc. [`szpiro_of_abc`](../Vendor/Whole/Dec24/FourRows/FourRows.lean), [`hall_of_abc`](../Vendor/Whole/Dec24/FourRows/FourRows.lean), [`lang_of_abc`](../Vendor/Whole/Dec24/FourRows/FourRows.lean)
- **Integral points.** At most `C^{1 + rank}` on every minimal curve `y² = x³ + Ax + B`, with one `C`. [`integralPoints_le_of_abc`](../Vendor/Whole/Dec24/FourRows/FourRows.lean)
- **The Eisenstein series of the modular surface,** continued to the plane, with its functional equation. [`eisCont_functional`](../Vendor/Whole/Dec30/WaveSystem/EisensteinLine.lean)
- **The supersingular Hecke matrix at every level.** On the supersingular points of `X₀(N)` in characteristic `q ∤ N`, the Hecke correspondence at a prime `ℓ ∤ qN` takes `(E, C)` to the points `(E/D, C)`, one for each subgroup `D` of order `ℓ`. So its matrix is the Hecke matrix on the right ideal classes of the Eichler order of level `N`. [`geomFibreCount`](../Vendor/Whole/Jan01/FibreCount/EveryLevel.lean), [`ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet`](../Vendor/Whole/Jan01/FibreCount/EveryLevel.lean)
- **Level 167.** The supersingular curves and the cusp forms of weight 2 match one to one, at every prime but 167 at once. [`jl167_joint`](../Vendor/Whole/Dec31/JL167/AllPrimes.lean)
- **The symmetric square `L`-function** of every odd Hecke–Maass form is entire. [`symSqEntire`](../Vendor/Whole/Dec25/SymSqEntire/Shimura/Proved.lean)
- **Deligne's bound** `|τ(p)| ≤ 2p^{11/2}`, in two proved halves that do not yet share one Lean environment. [`towerLefschetz`](../Vendor/Whole/Dec29/TowerShape/Proved.lean), [`deligneBound_of_towerLefschetz`](../Vendor/Whole/Dec29/RamanujanTau/Deligne.lean)
- **The Riemann hypothesis and Lang–Weil** for every smooth proper geometrically irreducible variety over a finite field. [`riemannHypothesis`](../Vendor/Whole/Dec29/WeilRH/WeilRH.lean), [`langWeil`](../Vendor/Whole/Dec29/WeilRH/WeilRH.lean)
- **Dirichlet `L`-functions on the critical line.** For every primitive `χ` and `ε > 0`, `|ψ₀(x, χ)| ≤ ε √x log x` outside a set of finite logarithmic measure. [`deepRH_almost_every_primitive`](../Vendor/Whole/Dec31/DeepLine/AlmostDeep.lean)
- **Weil's quadratic form** has a positive lowest value in every bounded window, and it tends to zero as the window grows. [`weil_gap`](../Vendor/Whole/Dec31/WeilGap/Gap.lean)
- **A Hilbert space for Weil's form.** Translation acts on it unitarily, and its eigenvalues are exactly the zeros of `ζ`. It uses the Riemann hypothesis. [`one_space_both`](../Vendor/Whole/Dec31/MeetIntegers/Both.lean)
- **The zeta function of every elliptic curve over `ℚ`:** its zeros lie on `Re s = ½` and `3/2`, and its pole at `1` has order `rank + 1`. [`zeros_on_lines`](../Vendor/Whole/Dec25/CurveZeta/HasseWeil.lean), [`pole_one`](../Vendor/Whole/Dec25/CurveZeta/HasseWeil.lean)
- **Deuring's theorem** at every prime: supersingular endomorphism rings are maximal orders. [`deuringEnd_every_prime`](../Vendor/Whole/Dec23/FltInputs/Applied.lean)
- **Ogg's theorem:** all supersingular `j`-invariants lie in `𝔽_p` exactly when `p` divides the order of the Monster. [`ogg`](../Vendor/Whole/Dec24/OggTheorem/OggJoins.lean)
- **Hodge classes** on powers of an elliptic curve come from divisors, in the exterior-algebra model of cohomology. [`hodge_classes_generated_by_divisors_all`](../Vendor/Whole/Dec27/CMTorus/HodgeInv.lean)
- **Even unimodular lattices** of rank 8, 16 and 24: one, two and twenty-four. [`mordellRank8`](../Vendor/Whole/Dec24/WittEight/Mordell.lean), [`wittRank16`](../Vendor/Whole/Dec24/WittSixteen/Witt.lean), [`niemeier`](../Vendor/Whole/Dec24/NiemeierClasses/NiemeierTheorem.lean)
- **Hermite's bounds in dimensions 8 and 24,** attained only by `E₈` and the Leech lattice. [`e8_extremal_iff`](../Vendor/Whole/Dec30/HermiteJoin/E8Unique.lean), [`min_two_iff_leech`](../Vendor/Whole/Dec30/HermiteJoin/Hermite.lean)
- **Hecke's functional equation** for the Dedekind zeta function of every number field. [`completedDedekind_one_sub`](../Vendor/Whole/Dec25/InputJoins/DedekindFE.lean)
- **Jensen polynomials** of `Ξ` have only real zeros, and the zeros of `H_t` are all real exactly for `t ≥ 0`. [`jensen_hyperbolic`](../Vendor/Whole/Dec24/JensenHyperbolic/Polya.lean), [`landed`](../Vendor/Whole/Dec30/HeatPull/HeatPull.lean), [`no_margin`](../Vendor/Whole/Dec30/HeatPull/HeatPull.lean)
- **Hardy's theorem:** infinitely many zeros of `ζ` lie on the critical line. [`hardy_zeta`](../Theorems/Thm_RH_Hardy_hardy_zeta.lean)
- **Weil's and Li's criteria** hold, in the form Formal Conjectures states them. [`weil_positivity`](../Vendor/Whole/Jan01/Supplied/Supplied.lean), [`li_positivity`](../Vendor/Whole/Jan01/Supplied/Supplied.lean)
- **Lehmer's question below `3.96 × 10¹⁴`.** `τ(p) ≠ 0` for every prime `p < 396156469247999`, from congruences alone. [`lehmer_lt_396156469247999`](../Vendor/Whole/Dec24/LehmerClasses/ClassesKolberg.lean)
- **Two-point Chowla over `𝔽_q[t]`** in every degree `n ≥ 2`, for odd `q ≥ 256n²`. [`chowla_two_point`](../Vendor/Whole/Jan01/ChowlaAll/Chowla.lean) The same at any number of shifts, for odd `q ≥ 64(k + 1)²n²`. [`chowla_many`](../Vendor/Whole/Jan01/ChowlaMany/Many.lean)
- **The Collatz map** has no cycle with one or two runs of odd steps except the trivial one: theorems of Steiner and Simons. [`steiner`](../Vendor/Whole/Dec27/Collatz/OneRunSteiner.lean), [`tworun_simons`](../Vendor/Whole/Dec27/Collatz/TwoRunSimons.lean)
- **Mills' theorem,** and Fermat–Catalan and Darmon–Granville as Formal Conjectures states them. [`mills_exists`](../Vendor/Whole/Dec29/FormalConjectures/Mills.lean), [folder](../Vendor/Whole/Dec29/FormalConjectures)
- **Shtukas over `ℚ`.** A candidate definition, satisfied at ranks 2, 4 and 8 by `ℤ²`, `D₄` and `E₈`. [`doubling_run`](../Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean)

### More in physics

- **The Gowdy lattice across the walls** of the fundamental domain, with all of the vacuum equations. [`rootIIVacuumUnfolded`](../Vendor/Whole/Jan01/UnfoldedMomentum/JointVac.lean)
- **Superpositions.** States that follow different metrics become orthogonal as `ħ → 0`, and a superposition follows their mixture, with weights `|aᵢ|²`. [`superposition`](../Vendor/Whole/Dec31/UniverseMix/UniverseMix.lean)
- **The continuum limit of the circle at small coupling** is a free massless field, with a vacuum and a unitary evolution. [`continuumCore`](../Vendor/Whole/Dec30/FreeString/Core.lean), [`circleExistence`](../Vendor/Whole/Dec30/FreeString/Theory.lean)
- **Two-dimensional rotors** with three or more components decay exponentially at every coupling, uniformly in the volume. [`rotorGap2D`](../Vendor/Whole/Dec23/RotorGap/TorusGap.lean)
- **Yang–Mills in two dimensions** has a gap at every coupling. In four, SU(2) has one at weak coupling on a fixed twisted torus. [`uniformGap2D`](../Vendor/Whole/Dec24/TwoDTransfer/WilsonSlice.lean), [`twisted_torus_gap`](../Vendor/Whole/Dec29/TwistedTorus/Gap.lean)
- **Blocked SU(2)** has a gap and an area law from every starting coupling, after enough blocking steps. The comparison with the fine lattice is open. [`mk_uniformGapW`](../Vendor/Whole/Dec25/WeakCoupling/BlockGap.lean), [`blocked_flux_area`](../Vendor/Whole/Dec25/WeakCoupling/BlockedArea.lean)
- **Carter's constant** from the Walker–Penrose twistor, and the separation of Dirac's equation around a Kerr hole. [`carter_const_of_twistor`](../Vendor/Whole/Dec26/DiracTwistor/WalkerPenrose.lean), [`dirac_separation`](../Vendor/Whole/Dec26/DiracTwistor/DiracSeparation.lean)
- **The amplituhedron and the cosmohedron.** At `m = 4` every generic point of the amplituhedron has exactly `k` sign flips, and the faces of the cosmohedron are the nested subdivisions of a polygon. [`flips_four`](../Vendor/Whole/Dec28/ArkaniHamed/FlipCount.lean), [`cosmohedron_faces`](../Vendor/Whole/Dec25/PositiveGeometry/Cosmohedron.lean)
- **Ghys's theorem for the BKL billiard.** A closed orbit, as a knot in the three-sphere, links the trefoil by the alternating sum of its era lengths. [`ghys`](../Vendor/Whole/Dec29/GhysLink/Ghys.lean)
- **Ringström's theorem:** the past attractor of generic vacuum Bianchi IX solutions lies in the Mixmaster attractor. [`ringstrom`](../Vendor/Whole/Dec25/ColeyProblems/Gravity.lean)
- **With torsion allowed, empty space has none.** Take two Lorentz-equivariant laws that are forms in the frame, one reading the curvature and one the torsion. On every space-time with a metric connection, both vanish exactly when the connection is the Levi-Civita connection and `Ric = c g`, for one constant `c`. [`cartan_empty`](../Vendor/Whole/Jan01/TorsionForms/Cartan.lean)
- **Dust with spin bounces.** In a homogeneous universe of dust whose spin is the source of the torsion, the volume never falls below `2πG|w|²/M` and the curvature never exceeds `12M²/|w|²`, for mass `M` and spin `w` in unit volume. [`spin_turns`](../Vendor/Whole/Jan01/TorsionForms/Turns.lean)
- **Newton's law from Einstein's equations, and Kepler's third law.** Away from the bodies, the field of `N` point masses solves the vacuum equations to first order, and a slow test body in it has the acceleration of the Newtonian `N`-body problem. Two bodies circle each other at separation `r` and angular velocity `Ω` exactly when `Ω² r³ = m₀ + m₁`. [`einstein_gives_the_pull`](../Vendor/Whole/Jan01/ShrinkingPair/Einstein.lean), [`kepler_third`](../Vendor/Whole/Jan01/ShrinkingPair/Einstein.lean)
- **Five and six Newtonian bodies.** For `N` point masses in space, a set of initial conditions of positive volume escapes to infinity in finite time exactly when `N ≥ 6`, and almost every collision-free initial condition has a solution for all time exactly when `N ≤ 5`. OpenAI's theorems, compiled here. [`escape_iff_six`](../Vendor/Whole/Jan01/ShrinkingPair/SixFly.lean), [`lasts_iff`](../Vendor/Whole/Jan01/ShrinkingPair/SixFly.lean)
- **A second law** for the quantum Gowdy lattice started in a thermal state. [`gowdy_second_law`](../Vendor/Whole/Dec31/LatticeWork/Work.lean)
- **Thermal states.** A clock with given energies has one equilibrium state at most. For the energies `log n` it exists exactly for `β > 1`, with partition function `ζ(β)`. [`kms_iff`](../Vendor/Whole/Dec31/ThermalFlow/Thermal.lean), [`primes_kms`](../Vendor/Whole/Dec31/ThermalFlow/Levels.lean)
- **Pauli's exclusion principle.** If every exchange of identical particles multiplies the wave function by a number, that number is `+1` for every exchange or `−1` for every exchange. In the second case no two particles share a state. [`two_kinds`](../Vendor/Whole/Jan01/Pauli/Exclusion.lean), [`no_two_in_state`](../Vendor/Whole/Jan01/Pauli/Exclusion.lean)
- **Fermi's law.** In thermal equilibrium, quanta that exclude each other fill a state of energy `ε` to `1/(e^{βε} + 1)`. [`shy_filled`](../Vendor/Whole/Jan01/Pauli/Warm.lean)
- **A massive, charged Dirac field at a Kerr horizon.** Every solution of the radial equations, for any rest mass and charge, tends at the horizon to an ingoing and an outgoing free wave of frequency `ω − kΩ₊ + α r₊/(r₊² + a²)`. The rest mass does not enter. A wave packet of that frequency at the horizon is occupied to `1/(e^{ω̂/T} + 1)`, with `T = κ/2π`. [`electron_at_horizon`](../Vendor/Whole/Jan01/Pauli/Electron.lean), [`electron_number`](../Vendor/Whole/Jan01/Pauli/Electron.lean)
- **No fixed network for the four-dimensional lattice.** No finite family of Hecke half-steps is the time step of four-dimensional SU(N) lattice theory on tori of unbounded side, at any coupling. A negative result: it closes one route to the gap. [`no_fixed_network_su`](../Vendor/Whole/Jan01/FixedNetwork/NoFixedNetwork.lean)
- **One SU(3) link at every coupling.** On functions of mean zero, one link step of SU(3) contracts by the factor `⟨Re tr U⟩/3 < 1`, at every `β ≥ 0`, and the factor is attained. This is not a mass gap. [`one_quark_su3`](../Vendor/Whole/Jan01/QuarkFirst/EveryCoupling.lean)
- **Lee–Yang** for rotors with any number of components, and for every Hecke operator. [`leeYangRotors`](../Vendor/Whole/Dec23/RotorLeeYang/RotorProof.lean), [`leeYang_circle`](../Vendor/Whole/Dec14/HeckeLeeYang/HeckeLeeYang.lean)
- **Four dimensions.** Among dimensions `n ≥ 3`, only in four do vacuum curvature waves exist while every law of Lovelock type has a unique vacuum of constant curvature. [`only_four_all`](../Vendor/Whole/Dec31/CascadeBoxes/OnlyFourAll.lean)
- **Radiation as a gauge field.** Near each moment, the radiation of a closed Friedmann universe is a classical SU(2) field solving Yang–Mills on the moving metric. [`every_universe_has_a_field`](../Vendor/Whole/Dec31/GaugeUniverse/Coupled.lean)
- **Dirac's operator on a lattice:** nearest-neighbour hopping on the face-centred cubic lattice, with one massless mode. [`hop_is_dirac`](../Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean), [`one_massless_wave`](../Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean)
- **Schrödinger's equation from the same lattice,** in any real potential, with error `C t/n²`; and from Dirac's equation, with error `C(1 + |t|)/c`. [`lattice_follows`](../Vendor/Whole/Jan01/SchrodingerJoin/Box.lean), [`dirac_to_schrodinger`](../Vendor/Whole/Jan01/SchrodingerJoin/Slow.lean)
- **Moving spheres look round:** Penrose's theorem of 1959. [`ball_stays_round`](../Vendor/Whole/Dec25/PenroseSky/Sky.lean)
- **On the Kerr family:** the Penrose inequality, and no overspinning by scalar waves at first order. [`penrose_kerr`](../Vendor/Whole/Dec25/ColeyProblems/Gravity.lean), [`no_overspin`](../Vendor/Whole/Dec25/ColeyProblems/Gravity.lean)

### Number theory and physics together

These are theorems that identify formulas of the two subjects. That nature is built this way is [the hypothesis](../README.md#the-hypothesis), and they do not prove it.

- **Hecke polynomials and Kerr horizons.** For `λ² ≥ 4q`, the roots of `x² − λx + q` are twice the horizon radii of the Kerr metric with `M = λ/4`, `a = √q/2`. For `λ² ≤ 4q`, Ramanujan's bound, they are complex conjugates. [`hole_frobenius`](../Vendor/Whole/Dec13/RhoDelta/Fabric.lean)
- **One spectral condition.** Normalise an operator so that its top eigenvalue is `q + 1`, and call it a root when every other eigenvalue satisfies `λ² ≤ 4q`, that is, `λ = √q · tr U` for some `U` in SU(2). The supersingular Hecke operators are roots at every level, and every elliptic curve over `ℚ` is one at every prime, strictly. `Δ` is a root exactly when Deligne's bound holds, and the Hecke–Maass forms exactly when Ramanujan's bound does; both hold. † The four-dimensional SU(N) lattice is a strict root at strong coupling, and the open mass gap is exactly that it is one at every coupling. In the Kerr metric of the line above, the top eigenvalue has its horizons at `q/2` and `½`, and a strict root has none. † On constantterm/gln. [`four_instances`](../Vendor/Whole/Jan01/OneTheory/CurveRoot.lean), [`band_iff_link`](../Vendor/Whole/Jan01/OneTheory/CurveRoot.lean), [`curve_no_horizon`](../Vendor/Whole/Jan01/OneTheory/CurveRoot.lean), [`delta_root_iff`](../Vendor/Whole/Jan01/OneTheory/DeltaRoot.lean), [`everywhere`](../Vendor/Whole/Jan01/OneTheory/Everywhere.lean), [`open_gap_iff`](../Vendor/Whole/Jan01/OneTheory/Everywhere.lean)
- **SU(3) from a number field.** The Hecke eigenvalues of Loeffler's form over `ℚ(√−7)` sample the SU(3) one-plaquette law at every coupling. † [`loeffler_wilson`](../Vendor/Whole/Dec31/SU3Form/Full.lean)
- **Euler factors as plaquettes.** With the normalised square of the Euler factor at `q` as weight, two-dimensional SU(2) has string tension exactly `½ log q` for each half unit of spin. [`exact_tension`](../Vendor/Whole/Dec31/PrimePlaquette/PrimePlaquette.lean)
- **Frobenius as a Lorentz transformation.** For a Frobenius eigenvalue `α = √p e^{iθ}` of an elliptic curve over `𝔽_p`, `diag(α, α⁻¹)` acts on Minkowski space as a boost of rapidity `log p` and a rotation by `2θ`. [`curve_moves`](../Vendor/Whole/Jan01/LightVortex/FourSpace.lean)
- **Frobenius as a Kerr horizon.** For every elliptic curve over `𝔽_p` there is a Kerr metric whose horizon flow, for the time `log p/κ`, is that Lorentz transformation. Its shape is `(a/M)² = (2θ)²/(log² p + (2θ)²)`. The time is put in. [`curve_kerr`](../Vendor/Whole/Jan01/LightVortex/FourJoins.lean), [`kerr_shape`](../Vendor/Whole/Jan01/LightVortex/FourJoins.lean)
- **Four dimensions as a shadow.** Minkowski space in the ten dimensions of `E₈ ⊕ U`: one light ray in it determines every continuous function on the ten-torus, distinct lattice points have distinct shadows, and nonzero null lattice vectors have timelike ones. Of the null vectors that meet a fixed one once, `240(n³ + 1)` have energy `n` exactly if `n` is prime, and their shadows are as many. An even self-dual lattice of dimension ten with one time direction and a null vector is this one. [`the_shadow`](../Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`prime_iff_shell`](../Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`shadow_euler`](../Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`shadows_count_primes`](../Vendor/Whole/Jan01/LightVortex/TimeCount.lean), [`forced_shadow`](../Vendor/Whole/Jan01/LightVortex/Forced.lean)
- **Kneser neighbours as boosts.** Two `p`-neighbouring even lattices become one lattice after a hyperbolic plane is added. [`map_nbrIso`](../Vendor/Whole/Dec24/D16Rung/Rank18.lean)
- **The torus between Kerr's horizons.** When the horizon radii are in the ratio `p`, so are the angular velocities. The path of the torus's shape in `PGL₂(ℤ)\ℍ` tends to a closed one, whose period comes from a Pell equation. [`inner_horizon_cover_rung`](../Vendor/Whole/Dec24/GravityLaw/KerrTorus.lean), [`period_eq_arcosh`](../Vendor/Whole/Dec24/GravityLaw/HoleBilliard.lean)
- **Myers–Perry metrics and primes.** For any finite set of primes there is a vacuum black hole whose horizon angular velocities are proportional to their logarithms, with dense horizon flow. [`height_spacetime`](../Vendor/Whole/Jan01/LightVortex/OneClock.lean) The same holds for `E₈ ⊕ U`: the ten coordinates of a null vector of its Minkowski subspace are the horizon angular velocities of a vacuum Myers–Perry black hole in 22 dimensions, whose horizon flow is dense in the ten-torus. [`ray_hole`](../Vendor/Whole/Jan01/LightVortex/Leaf.lean)
- **Even self-dual lattices as families of black holes.** At every prime `p`, the number of `p`-neighbours of an even self-dual lattice of dimension `n` is the trace of Frobenius on a Galois representation. Its eigenvalues pair off as the two horizon radii of rotating black holes: `n/2` of them, one extremal and the rest below extremality. The number below extremality, `n/2 − 1`, is the number of rotation planes of a Myers–Perry black hole in `n` dimensions. [`global_holes`](../Vendor/Whole/Dec18/TurokCmHartnollMp/GlobalHoles.lean) in dimension 8, [`ladder_holes`](../Vendor/Whole/Dec18/TurokCmHartnollMp/LadderHoles.lean) in 16, 24 and 32, [`spin_vertex_myersPerry`](../Vendor/Whole/Dec24/PlaneJoins/CascadeSpins.lean)
- **Myers–Perry black holes from SU(2) plaquettes.** Each rotation plane of a Myers–Perry hole is an SU(2) plaquette `U`, and the surface gravity is a sum over the planes, `κr + ½ = Σ (½ tr U)²`. One more plaquette gives the hole in two more dimensions. [`temperature_is_plaquettes`](../Vendor/Whole/Dec25/WeakCoupling/GluedHole.lean), [`glue_plane`](../Vendor/Whole/Dec25/WeakCoupling/GluedHole.lean)
- **Mass on the shadow.** A null vector of `E₈ ⊕ U` has a timelike shadow in the four-dimensional subspace, whose interval is the squared length of the part of the vector outside it. The squared mass `M²` and the energy `t` of the shadow satisfy `κ ≤ t⁴ (M²/3)³` with one `κ > 0`, so below any energy there is a least mass. Among subspaces of this kind, only the four-dimensional one has both gravitational waves and a unique vacuum. [`shade_split`](../Vendor/Whole/Jan01/LightVortex/Shadow.lean), [`mass_costs_energy`](../Vendor/Whole/Jan01/LightVortex/ChargeNorm.lean), [`least_mass`](../Vendor/Whole/Jan01/LightVortex/ChargeNorm.lean), [`leaf_dimension`](../Vendor/Whole/Jan01/LightVortex/Leaf.lean)
- **The eight lengths of `E₈`.** On the Coxeter plane, the 240 roots project to eight lengths, thirty roots each, and the second is `φ` times the first. These are the mass ratios of Zamolodchikov's `E₈` field theory, a result cited and not proved here; the first two were observed in a magnet with the ratio `φ` (Coldea and others, 2010). [`e8_masses`](../Vendor/Whole/Jan01/LightVortex/Masses.lean), [`golden_mass`](../Vendor/Whole/Jan01/LightVortex/Masses.lean)
- **Frobenius angles sample a lattice gauge law.** For every elliptic curve over `ℚ`, the Frobenius angles, weighted by Wilson's weight, converge to the one-link law of the curve's angle group, at every coupling. [`curve_wilson`](../Vendor/Whole/Jan01/CurveSatoTate/Curves.lean)
- **Hurwitz quaternions and modular forms of level 2.** For every `n ≥ 1`, the sum of the character of `Symⁿ` over the Hurwitz quaternions of norm `m` is 24 times the sum of the `m`-th coefficients of the normalised eigenforms of weight `n + 2` on `Γ₀(2)`. [`eichler_link`](../Vendor/Whole/Dec25/EichlerLink/Link.lean)
- **A question of Hartnoll and Yang.** The local factors of an odd Hecke–Maass form never glue to one global character. [`no_global_character`](../Vendor/Whole/Dec22/HartnollAdelic/WaveNoGlue.lean)

### A model of matter

This part is different in kind. The statements are theorems about a lattice and a graph. That nature is built on them is the hypothesis of the author's thesis, and it is not established.

- **One Standard Model family in the roots of `E₈`,** in three copies, each member with its charges. [`gen16_roots`](../Vendor/Whole/Dec30/ThesisCh8/Generations.lean), [`one_generation`](../Vendor/Whole/Dec30/ThesisCh8/Generations.lean)
- **Charges in thirds.** In `E₈`, any additive charge that is whole on the colourless roots takes values in thirds, fixed by colour. [`charge_forced`](../Vendor/Whole/Jan01/FourColours/Frame.lean)
- **Where it fails.** `E₈`'s own coupling gives the charged leptons the masses of the down quarks. Measured masses differ. [`electron_is_down`](../Vendor/Whole/Jan01/Leptons/Relation.lean)
- **The electron as a resonance.** A mode that goes round the three colours in `N` cells, each adding the phase `2π/143`, has mass `√3 · m · |sin(2πN/429)|`. It is massless exactly when 429 divides `N`. At `N = 428`, one cell short, the mass is `√3 · m · sin(2π/429) < m/39`, and the pair of modes obeys Dirac's equation with it. The phase per cell and the scale `m` are put in, and rounds of 214 and 215 cells are lighter still. [`light_closes`](../Vendor/Whole/Jan01/LightVortex/Resonance.lean), [`electron_misses`](../Vendor/Whole/Jan01/LightVortex/Resonance.lean), [`electron_is_dirac`](../Vendor/Whole/Jan01/LightVortex/Resonance.lean)
- **A formula for the electron's mass.** The thesis has `m = m_Pl φ^{−107} √(25/27)`. Here 107 is `2 tr B² + tr B` for the supersingular graph at 197, and 27 is the absolute determinant of the graph at 167. It is `0.031 %` from the measured value, whose error is `0.0011 %`. That it is the electron's mass is not derived. [`depth_is_197`](../Vendor/Whole/Jan01/Pauli/Rung.lean), [`vac_det`](../Vendor/Whole/Jan01/Pauli/Vacuum.lean), [`vacMass_zero`](../Vendor/Whole/Jan01/Pauli/Vacuum.lean)
- **A fixed point near `α⁻¹`.** An equation built from the supersingular graph at 167 has the one fixed point `137.0359990839999978500…`. CODATA gave `137.035999084(21)` in 2018 and `137.035999177(21)` in 2022. Why the graph's invariants enter as they do is not derived. [`alpha_from_network`](../Vendor/Whole/Dec31/AlphaNetwork/FromNetwork.lean)

