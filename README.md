# Unified Field Lean

**Number theory and physics as one theory, in kernel-checked Lean 4.**

There is new mathematics here, checked by Lean's kernel. Some of it is theorems that were conjectures until their inputs were proved, and are derived here. Some is this project's own. Some is classical theorems proved here in Lean. It is built on Lean proofs by others of the
Riemann hypothesis and its extensions, abc, Beal's conjecture, the rank statement of Birch and Swinnerton-Dyer and the existence of four-dimensional Yang–Mills theory; they are [named below](#proved-by-others-compiled-here).

**On this page:** [The idea](#the-idea) · [Mathematics](#mathematics) · [Physics](#physics) · [What is open](#what-is-open) · [Check it yourself](#check-it-yourself) · [Where things are](#where-things-are) · [Built on](#built-on)

**In full:** [every milestone](docs/record/milestones.md) · [where each statement stands](docs/record/standing.md) · [the record by subject](docs/record/README.md) · [the notebook](https://latticedefect.github.io/unified-field-lean/notebook.html) · [the overview](https://latticedefect.github.io/unified-field-lean/overview.html)

## The idea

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
([`RH.MeetIntegers.IntegerLegs.flag_arakelov`](Vendor/Whole/Dec31/MeetIntegers/IntegerLegs.lean), `quot_arakelov`, `frey_arakelov`). The last step for the zeros of `ζ` is a price on tensors, and is not joined to them.

**One table.** Near a singularity a universe moves as a ball on the modular table `PGL₂(ℤ)\ℍ`. Its quantum states are the Hecke waves of number theory,
and the Hecke operator at `p` is a sum over the covers of degree `p` of a solution of Einstein's equations.

[The dictionary](docs/record/dictionary.md) sets the three languages side by side, one row to an identity, and [the claims](docs/record/claims.md) say
what we think it means, each kept apart from what is proved under it.

## Mathematics

### Conjectures that are theorems here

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
- **Conditional theorems made unconditional.** Primes in every arithmetic progression with square-root error and one constant for every modulus
  ([`RH.PrimesInAP.psiAP_bound_uniform`](Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean)); the same in every number field, `|ψ_K(x) − x| ≤ C √x log² x` ([`RH.NFExplicit.psiBoundK_all`](Vendor/Whole/Dec26/NFExplicit/RieszVonKoch.lean)); square-root cancellation in the Frobenius traces of every elliptic curve over ℚ
  ([`RH.CurveExplicit.curve_trace_sum_bound`](Vendor/Whole/Dec26/CurveExplicit/CurvePrimeSum.lean)); Mills' theorem, with Mills' constant ([`RH.FormalConjectures.mills_exists`](Vendor/Whole/Dec29/FormalConjectures/Mills.lean), `mills_exists_least`); and
  Formal Conjectures' Fermat–Catalan, Darmon–Granville, Beal, Erdős 393 and Erdős 977 for factorials, word for word as they state them
  (`Vendor/Whole/Dec29/FormalConjectures/`).

### This project's own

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
- **One space for the primes and the zeros.** Complete the test functions of the line of `ℤ` for Weil's form. Then the form is a squared length, translation is a unitary flow, and its eigenvalues are exactly the zeros of `ζ`. The same length is a sum over the zeros and a sum over the returns of the line to the loops of the primes ([`RH.MeetIntegers.one_space_both`](Vendor/Whole/Dec31/MeetIntegers/Both.lean)).
  Every Dirichlet `L`-function has such a space, and at each level one flow holds them all ([`RH.MeetIntegers.LevelSpace.joint_eigen_iff`](Vendor/Whole/Dec31/MeetIntegers/LevelSpace.lean)). It is built with the proved Riemann hypothesis and does not prove it again. [See it](https://latticedefect.github.io/unified-field-lean/themap.html).
- **The parity barrier of the twin prime problem is the parity of a rank.** Over `𝔽_q[t]` the parity input is a theorem in degree 2: for every `h ≠ 0` the monic
  quadratics have `Σ μ(f) μ(f + h) = −q`, two-point Chowla ([`RH.TwinPrime.chowla_quadratic`](Vendor/Whole/Dec30/TwinPrime/ParityInput.lean)). Over `ℚ`, `μ(n) μ(n + 2)` is exactly the product of the local signs
  at the nodes of the twin Frey curve `y² = x(x − n)(x + 2)`, one for each prime of `n(n + 2)` ([`RH.FreyChain.twin_parity_nodes`](Vendor/Whole/Dec30/FreyChain/Chain.lean)), and the sign of that curve's
  `L`-function is `(−1)^rank`, by OpenAI's modularity and weakBSD ([`RH.FreyChain.twinFrey_sign`](Vendor/Whole/Dec30/FreyChain/TwinFrey.lean)). With the local root numbers, whose sign at each node is the Atkin–Lehner relation
  proved in OpenAI's modularity (`OAI.NumberTheory.RankCircuits.XL.DL.euler`, compiled here) and whose product over the level with the factor at 2 is a named
  statement checked with PARI on 1,936 curves, `μ(n) μ(n + 2) = −(−2/n)(−1)^rank E_n(ℚ)`, so the parity input over `ℚ` is the statement that these ranks are even as often as odd
  ([`RH.FreyChain.twin_parity_rank`](Vendor/Whole/Dec30/FreyChain/Chain.lean), `twinParityZ_iff_ranks`). The tree's Frey stitch builds the same curve, `freyAB n 2`, the sheet-swap quotient at `−2/n`,
  and its two Fricke signs at the twin level agree ([`RH.TwinPrime.twinFrey_sheet`](Vendor/Whole/Dec30/TwinPrime/TwinFrey.lean), `two_fricke_signs` with [`RH.FreyChain.chi8_mul_chi8'`](Vendor/Whole/Dec30/FreyChain/Chain.lean)). At a twin prime pair `p`, `p + 2` the parity is forced: `(−1)^rank E_p(ℚ) = −(−2/p)`,
  fixed by `p mod 8` ([`RH.TwinPrime.twin_prime_rank_parity`](Vendor/Whole/Dec30/TwinPrime/TwinForced.lean)). The average of
  those signs is the one input left.
- **abc over the imaginary quadratic fields, by a second proof.** For every `ε > 0` there is one `A` such that
  `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log |disc F|)^201` for every imaginary quadratic field `F` and every `x ≠ 0, 1` in it
  ([`RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`](Vendor/Whole/Dec25/NumberFieldAbc/OnePlaceProbes.lean)), and the same over every field with one infinite place (`relativeAbc_onePlace_201`). OpenAI's
  method for ℚ is rebuilt here over the integers of the field, with no hypothesis, independently of Alpöge's proof. Szpiro's inequality for the Frey
  curve of every coprime `A + B = C` has an explicit constant: `log |Δ| ≤ (6 + ε) Σ_{p ∣ ABC} log p + log K` with `K = 16 · cutoff(ε/6)⁶`, from
  OpenAI's effective abc ([`RH.AbcEffective.frey_szpiro_legs_effective`](Vendor/Whole/Dec14/AbcEffective/AbcEffective.lean)).
- **Jacquet–Langlands for the supersingular networks**: at every prime level `p` and every prime `ℓ ≠ p`, each eigenvalue of the network's Hecke step on
  a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` ([`RH.Physics.brandt_hecke_exact_every_level`](Vendor/Whole/Dec29/RHPhysics/HeckeLattice.lean)); and it is `α + ᾱ` with `|α| = √ℓ`, `α`
  a root of an integer polynomial that a Frobenius at `ℓ` satisfies on torsion of `J₀(p)` (`frobenius_trace_every_level`). On Anthropic's Fermat
  library. At 167 the match is one to one: fourteen patterns on the fifteen curves are the fourteen cusp forms, at every prime but 167 at once ([`RH.JL167.jl167_joint`](Vendor/Whole/Dec31/JL167/AllPrimes.lean)).
- **`τ`'s tower over every `𝔽_{pⁿ}`** (Ihara's theorem): `Σ_{(A,B) ∈ 𝔽_{pⁿ}²} h₁₀(a_{A,B}, pⁿ) = (pⁿ − 1)(−1 − γ₁ⁿ − γ₂ⁿ)` with
  `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹`, at every prime `p ≥ 5`, from point counts and class numbers alone: Popa and Zagier's tiling at every level
  gives Kronecker–Hurwitz and Eichler–Selberg for `τ(n)` at every `n`, the Hurwitz relation `H(p²N) + (−N/p)H(N) + pH(N/p²) = (p + 1)H(N)`
  moves the supersingular traces down two levels, and Deuring's count is exact over every `𝔽_q` ([`RH.TowerShape.towerLefschetz`](Vendor/Whole/Dec29/TowerShape/Proved.lean), `towerShape`,
  [`RH.EichlerSelbergLevel.tau_level`](Vendor/Whole/Dec29/EichlerSelbergLevel/TauLevel.lean), `classSum_zero_level`, [`RH.HurwitzP2.hurwitzH_p2`](Vendor/Whole/Dec29/HurwitzP2/Relation.lean)).
- **The symmetric square of every odd Hecke wave is entire** ([`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`](Vendor/Whole/Dec25/SymSqEntire/Shimura/Proved.lean)).
  [Gravity and the waves](docs/record/gravity.md)
- **An elliptic curve of prime conductor as one eigenvector at every prime.** Let `dim S₂(Γ₀(p)) = 1`, as at `p = 11, 17, 19`, and let `E/ℚ` have conductor `p`. One vector of sum zero on the supersingular points in characteristic `p` is an eigenvector of the Hecke step at every prime `ℓ ≠ p`, with eigenvalue
  `ℓ + 1 − #E(𝔽_ℓ)` ([`RH.CurveFluid.curve_speeds`](Vendor/Whole/Jan01/CurveFluid/Eigen.lean), `speeds_eleven`, `speeds_seventeen`, `speeds_nineteen`), from Jacquet–Langlands on these networks and OpenAI's modularity. In the kinetic model on the network, with these speeds, the viscosity at `ℓ` is a constant times `(ℓ + 1)/#E(𝔽_ℓ)` (`curve_fluid`).

### Classical theorems

- **Eichler's trace formula at prime level.** For every prime `p ≥ 5` and every `m ≥ 1`, the returning steps of size `m` on the network of level `p`, each curve weighed by its symmetries, number `Σ H_p(4m − s²)` over the whole `s` with `s² ≤ 4m`: a count on a network, and a sum of class numbers ([`RH.EichlerTrace.eichler_trace_formula`](Vendor/Whole/Jan01/EichlerTrace/Assembly.lean), no hypothesis).
  So the trace of the step at every prime, and of its square, is known without the network (`brandt_trace`, `brandt_trace_sq`), and so is the number of curves (`card_classSet`). On the way: Eichler's embedding theorem for every quadratic order, and his mass formula. On Anthropic's Fermat library.
- **Deligne's bound** `|τ(p)| ≤ 2p^{11/2}` at every prime, in two proved halves joined at the tower identity: Weil II on the surface
  `{4A³ + 27B² ≠ 0}` for the weight-0 `Sym¹⁰` of the universal curve's monodromy puts the one eigenvalue that could break the bound in odd
  cohomology, where it is at most `p^{13/2}` ([`RH.RamanujanTau.deligneBound_of_towerLefschetz`](Vendor/Whole/Dec29/RamanujanTau/Deligne.lean), on AxiomMath's Weil II), and the tower is the
  theorem above. The two halves cannot yet share one Lean environment: the AxiomWeil port and the grh-compact and FLT files define twenty of
  the same names. Each step is recomputed on [the τ page](https://latticedefect.github.io/unified-field-lean/tau.html).
- **Deuring's theorem at every prime `p`**: over an algebraic closure of `𝔽_p`, the endomorphism ring of every supersingular elliptic curve is a maximal
  order of a definite quaternion algebra ramified exactly at `p`; on Anthropic's Fermat library ([`RH.FltInputs.OggShtuka.deuringEnd_every_prime`](Vendor/Whole/Dec23/FltInputs/Applied.lean)).
- **Ogg's theorem**: the supersingular `j`-invariants all lie in `𝔽_p` exactly at the primes dividing the order of the Monster ([`RH.OggTheorem.ogg`](Vendor/Whole/Dec24/OggTheorem/OggJoins.lean)).
- **Hardy's theorem**: infinitely many zeros of `ζ` on the critical line ([`RH.Hardy.hardy_zeta`](Theorems/Thm_RH_Hardy_hardy_zeta.lean)).
- **The even unimodular lattices of rank 8, 16 and 24**: one, two and twenty-four ([`RH.WittEight.mordellRank8`](Vendor/Whole/Dec24/WittEight/Mordell.lean), [`RH.WittSixteen.wittRank16`](Vendor/Whole/Dec24/WittSixteen/Witt.lean),
  [`RH.NiemeierClasses.niemeier`](Vendor/Whole/Dec24/NiemeierClasses/NiemeierTheorem.lean)); the Leech lattice's 196560 shortest vectors in their three shapes ([`RH.LeechLattice.leechMin_ncard`](Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean)); Reed–Muller
  duality and minimum weight for every `r` and `m`, and Turyn's construction of the Golay code ([`RH.CodeDescent.rm_dual`](Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean), `rm_minWeight`,
  [`RH.Turyn.golay_from_tensor`](Vendor/Whole/Dec14/Turyn/Turyn.lean)).
- **Hermite's bounds in dimensions 8 and 24**, and who reaches them: every lattice in `ℝ⁸` has a vector `v ≠ 0` with `|v|⁸ ≤ 16 · covol`, every lattice in
  `ℝ²⁴` one with `|v|²⁴ ≤ 2²⁴ · covol`; at covolume 1 every nonzero vector has length at least `√2` only in `E₈`, and at least `2` only in the Leech
  lattice, up to isometry. The centres of every periodic packing of the best density in `ℝ²⁴` are one translate of a rotated, scaled Leech lattice. On
  Math Inc's packing proofs ([`RH.HermiteJoin.hermite_eight`](Vendor/Whole/Dec30/HermiteJoin/Hermite.lean), `hermite_twentyFour`, `e8_extremal_iff`, `min_two_iff_leech`, `optimal_centers_lattice`).
- **For every number field `K`, the completed Dedekind zeta function** has Hecke's functional equation, from Alpöge's proof
  ([`RH.InputJoins.DedekindFE.completedDedekind_one_sub`](Vendor/Whole/Dec25/InputJoins/DedekindFE.lean)); on it, the explicit formula of `ζ_K` and Weil's positivity at every level
  (`explicit_formula_field`, `weil_nonneg_field`).
- **Every Jensen polynomial of `Ξ` has only real zeros**, Pólya's form of the Riemann hypothesis, from OpenAI's proof
  ([`RH.JensenHyperbolic.jensen_hyperbolic`](Vendor/Whole/Dec24/JensenHyperbolic/Polya.lean)). De Bruijn's strip theorem of 1950: if the zeros of `H_{t₀}` lie in `|Im z| ≤ δ`, then `H_t` has only
  real zeros for `t ≥ t₀ + δ²/2` ([`RH.DeBruijnStrip.deBruijnStrip`](Vendor/Whole/Dec24/DeBruijnStrip/StripTheorem.lean)). With the Riemann hypothesis every zero of `H_t` is real for `t ≥ 0`, and
  for every `t < 0` some zero is not, by Rodgers and Tao's theorem, ported from Prove2me ([`RH.HeatPull.landed`](Vendor/Whole/Dec30/HeatPull/HeatPull.lean), `no_margin`).
- **The Riemann hypothesis for every smooth proper geometrically irreducible variety over a finite field**, in every dimension, and Lang–Weil with
  the Betti numbers as its constant, from AxiomMath's Weil conjectures ([`RH.WeilRH.riemannHypothesis`](Vendor/Whole/Dec29/WeilRH/WeilRH.lean), `langWeil`).
- **Binary codes below the McEliece–Rodemich–Rumsey–Welch bound, and kissing numbers below `2^(0.39661 n)`, from OpenAI's proof, compiled whole.** For every
  `0 < δ < ½` the rate of binary codes of relative distance `δ` is strictly below the linear-programming bound of 1977
  (`MetricCodes.Johnson.main_binary_theorem`), and for all large `n` the kissing number in dimension `n` is at most `2^(0.39661 n)`, below Kabatiansky and
  Levenshtein's exponent of 1978 (`MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published`). OpenAI's *Ten Advances*
  (2026), ported to this pin: 12 modules, 5,283 theorems, no `sorry`. [Its page](https://latticedefect.github.io/unified-field-lean/codebound.html).
- **Two-point Chowla over `𝔽_q[t]` in every degree.** For odd `q ≥ 256n²`, `n ≥ 2` and every shift `h ≠ 0` of degree below `n`, `|Σ μ(f) μ(f + h)| ≤ 32n(⌊√q⌋ + 1)q^{n−1} + 24n²q^{n−1}` over the monic `f` of degree `n` ([`RH.ChowlaAll.chowla_two_point`](Vendor/Whole/Jan01/ChowlaAll/Chowla.lean)): Carmon and Rudnick's theorem with other constants. Over `ℤ` it stays open.

[The minor milestones](docs/record/milestones.md#minor-milestones) have about a hundred more.

### Proved by others, compiled here

| Statement | Lean name | Whose proof |
|---|---|---|
| The Riemann hypothesis, Mathlib's `RiemannHypothesis` | [`RH.riemann_hypothesis`](Theorems/Thm_RH_riemann_hypothesis.lean) | OpenAI |
| The same for Dirichlet `L`-functions, no zero right of `½` | [`RH.generalized_riemann_hypothesis`](Theorems/Thm_RH_generalized_riemann_hypothesis.lean) | grh-compact, after Levent Alpöge |
| The same for every number field, and Artin's conjecture | [`RH.AlpogePortErh.erh`](Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean), [`RH.AlpogePortTargets.artinHolomorphy`](Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean) | Levent Alpöge |
| The abc conjecture, Beal's conjecture, and with it Fermat's Last Theorem | [`RH.AbcRow.conjecture`](Vendor/Whole/Dec14/AbcRow/AbcWire.lean), `OAI.NumberTheory.Beal.conjecture`, [`RH.BealBridge.fermatLastTheorem`](Vendor/Whole/Dec14/BealBridge/BealBridge.lean) | OpenAI |
| abc over every number field, uniform in the discriminant | [`RH.AlpogeP05Bridge.uniformImpl`](Vendor/Whole/Dec25/AlpogeP05Bridge/LogMax.lean) | Levent Alpöge |
| Birch and Swinnerton-Dyer, the rank statement, for every elliptic curve over ℚ | [`RH.DensityFunctional.weakBSD_rat`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean) | OpenAI |
| The Riemann hypothesis for `L(E, s)`, every elliptic curve over ℚ: every zero with `Re s > 0` is on `Re s = 1` | [`RH.DensityFunctional.curveL_zero_re_eq_one`](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean) | OpenAI |
| The Weil conjectures, every dimension: smooth proper geometrically irreducible varieties over a finite field | `LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`, [`RH.WeilDischarge.weilConjectures`](Vendor/Whole/Dec28/WeilDischarge/WeilDischarge.lean) | AxiomMath (Grothendieck, Deligne, Laumon) |
| Dedekind's conjecture: for number fields `k ⊆ K`, `ζ_K/ζ_k` is entire; and for `K`, `M` with compositum `KM`, so is `ζ_{KM} ζ_{K∩M}/(ζ_K ζ_M)` | [`RH.AlpogePortTargets.dedekindConjecture`](Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean) | Levent Alpöge |
| The Weil conjectures for smooth projective curves over a finite field | [`RH.P2M.WeilConjectures.weil_conjectures_curves`](Theorems/Thm_RH_P2M_WeilConjectures_weil_conjectures_curves.lean) | Idealson, on Prove2me |
| Mordell–Weil: the points of an elliptic curve over a number field are finitely generated; over ℚ, the canonical height is positive off torsion | `WeierstrassCurve.Affine.fg_point_of_numberField`, [`RH.MordellWeil.mordellWeil_canon`](Vendor/Whole/Dec19/MordellWeil/RankDoor.lean) | Michael Stoll |
| The Riemann hypothesis fails in the Selberg class: one of its functions has a zero in the strip off the line | `SelbergZeros.not_selbergGRH` | A. Henriksson |
| `E₈` and the Leech lattice are the densest sphere packings in dimensions 8 and 24 | [`RH.PackingJoins.spherePackingConstant_eight`](Vendor/Whole/Dec24/PackingJoins/Viazovska.lean), `spherePackingConstant_twentyFour` | Math Inc, after Viazovska, and Cohn, Kumar, Miller, Radchenko and Viazovska |
| Binary codes: for every `0 < δ < ½`, the rate of binary codes of relative distance `δ` is strictly below the bound of McEliece, Rodemich, Rumsey and Welch (1977), the linear-programming bound that stood for almost fifty years | `MetricCodes.Johnson.main_binary_theorem`, `MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published` | OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (2026) |

## Physics

[Physics.lean](Physics.lean) states the main results below as one theorem ([`RH.FrontPage.physics`](Physics.lean)), and what is open under it.

### Quantum gravity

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

### General relativity

- **Gravity's law is Einstein's, from symmetry.** Let a law say a number for each direction of the frame and each three directions of space-time. If it is a form and turns with the Lorentz frame, it is `α (Ric − ½ R g) + λ g` ([`RH.FromSymmetry.natural_einstein`](Vendor/Whole/Jan01/FromSymmetry/FluxEmpty.lean)), and if it reads the curvature at all, it is zero exactly if `Ric = c g` (`natural_empty`).
  That it is linear in the curvature, the `−½` and conservation are results, not assumptions. And only in four dimensions can empty space carry a wave while every such law, built from responses of any order, has one empty space among those of constant curvature ([`RH.CascadeBoxes.only_four_all`](Vendor/Whole/Dec31/CascadeBoxes/OnlyFourAll.lean)).
- **The Kerr metric solves Einstein's vacuum equations** ([`RH.GravityLaw.KerrVacuum.kerr_isVacuum`](Vendor/Whole/Dec24/GravityLaw/KerrVacuum/Vacuum.lean)); Hawking's radiation from it, with neither of its
  two relations assumed ([`RH.GravityLaw.Bogoliubov.hawking_metric`](Vendor/Whole/Dec24/GravityLaw/Bogoliubov.lean)); the first law of its horizon, every quantity taken from the metric
  ([`RH.GravityLaw.Horizon.first_law_of_metric`](Vendor/Whole/Dec24/GravityLaw/Horizon.lean)).
- **Ringström's theorem**: the past attractor of every generic vacuum Bianchi IX universe lies in the Mixmaster attractor ([`RH.ColeyProblems.ringstrom`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean));
  the Penrose inequality on the Kerr family, `8πM² ≤ A ≤ 16πM²` ([`RH.ColeyProblems.penrose_kerr`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean)); Christodoulou's irreducible mass
  ([`RH.PenroseProcess.christodoulou`](Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean)); no overspinning of an extremal Kerr hole by scalar waves at first order, and the Newtonian limit of Einstein's
  equations to first order ([`RH.ColeyProblems.no_overspin`](Vendor/Whole/Dec25/ColeyProblems/Gravity.lean), `newtonian_limit`).

### The forces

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
- The radiation of a closed universe can be an `SU(2)` field: near every moment of every closed universe with radiation, at every nonzero coupling, there is a classical field that solves Yang–Mills on
  the moving metric and whose stress is that radiation, and the field obeys Friedmann's own equation ([`RH.GaugeUniverse.every_universe_has_a_field`](Vendor/Whole/Dec31/GaugeUniverse/Coupled.lean), `field_is_universe`). The order of the steps is that of
  [emad-ii/physics](https://github.com/emad-ii/physics). [Its page](https://latticedefect.github.io/unified-field-lean/gaugeuniverse.html).

### Matter

- **The mathematics of the thesis: one network at 167, and `E₈`.** `α⁻¹` is derived from the table of the network, the unique fixed point `137.0359990839999978500…` ([`RH.AlphaNetwork.alpha_from_network`](Vendor/Whole/Dec31/AlphaNetwork/FromNetwork.lean)); which invariant stands at which corner is open. The turns of the octonions that hold one unit still are exactly `su(3)` ([`RH.ThesisCh8.Sept.stab_eq_su3`](Vendor/Whole/Dec31/ThesisCh8/Su3Stab.lean)).
  `E₈`'s 240 roots hold one family of the Standard Model, each member once with its charges, three times over ([`RH.ThesisCh8.gen16_roots`](Vendor/Whole/Dec30/ThesisCh8/Generations.lean), `one_generation`), and a quark's charge must come in thirds, because `E₈` is family, colour, left and right glued by one code ([`RH.FourColours.matter_glue`](Vendor/Whole/Jan01/FourColours/Frame.lean), `charge_forced`). The nearest-neighbour hop on the face-centred cubic lattice is Dirac's operator ([`RH.ThesisDirac.hop_is_dirac`](Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean)), and the lattice Laplacian differs from the continuum's by `O(a²)` ([`RH.ThesisCh10.Continuum.symbol_rate`](Vendor/Whole/Dec31/ThesisCh10/Continuum.lean)). That nature is built on these is the thesis's reading. No particle's mass is derived yet.
- **Schrödinger's equation from hopping on the face-centred cubic lattice, with the error.** Let `ψ` be a `C⁴` solution of `i ∂_t ψ = −(1/2m) ∇²ψ + Vψ` in a periodic box, `V` any real potential, which may depend on time. A particle that hops between
  the twelve nearest neighbours on `n³` points, in the same potential and from the same start, stays within `C t/n²` of `ψ` in root mean square for `0 ≤ t ≤ T`, with one `C` for every `n` ([`RH.SchrodingerJoin.lattice_follows`](Vendor/Whole/Jan01/SchrodingerJoin/Box.lean)). In all of space, with no potential, a packet `φ` at the spacing `a` stays within
  `|t| a²/(16m) ∫ |k|⁴ |φ|` at every point (`hop_to_schrodinger`). In the box the smooth solution is assumed to exist.
- **Schrödinger's equation from Dirac's.** A free packet with `γ⁰Φ = Φ`, moved by Dirac's equation with the speed of light `c` and with the phase `e^{−imc²t}` removed, is within `C (1 + |t|)/c` of Schrödinger's packet with the same mass and start, with one `C` for every `c ≥ 1`
  ([`RH.SchrodingerJoin.dirac_to_schrodinger`](Vendor/Whole/Jan01/SchrodingerJoin/Slow.lean)). The limit is classical (Foldy and Wouthuysen, 1950).
- **In `E₈`'s coupling the charged leptons have the masses of the down quarks, and measurement says otherwise.** One root of `SO(10)` takes the anti-down quark to the electron and leaves the neutral Higgs fields of the 27 alone. So for all their values the two mass matrices are transposes of each other up to signs, and the six
  charged leptons have the six masses of the down quarks ([`RH.Leptons.electron_is_down`](Vendor/Whole/Jan01/Leptons/Relation.lean), `same_levels`). Of the seven couplings that `SU(3) × SO(10)` allows, all the masses agree for every Higgs value exactly when two have the same size (`agree_iff`), and the product of the six always agrees (`product_stays`). Measured masses do not
  agree, so these Higgs fields alone do not give them. Of the fifteen neutral leptons at least three stay massless for all Higgs values (`three_massless`), while at least two of nature's three neutrinos have mass.

### Where number theory and physics meet

- **Hecke operators from Einstein's equations.** A space-time with two commuting symmetries carries a torus. Its covers of degree `p` are again solutions of Einstein's equations, `log p` earlier in time, and the sum of a wave over them is the Hecke
  operator at `p`. The sum over all covers is the wave times its `L`-function ([`RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp`](Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean), `wave_cover_sum`).
- **The black hole of a prime.** Between its horizons a Kerr black hole is such a space-time, and the shape of its torus traces a path on the modular table ([`RH.GravityLaw.KerrTorus.kerr_interior_torus`](Vendor/Whole/Dec24/GravityLaw/KerrTorus.lean)). For the hole whose horizons are in the ratio `p`, the inner end of the
  path is the degree-`p` cover of the outer end (`inner_horizon_cover_rung`), and the path closes up on a geodesic given by a Pell equation ([`RH.GravityLaw.HoleBilliard.period_eq_arcosh`](Vendor/Whole/Dec24/GravityLaw/HoleBilliard.lean)).
- **One root for the two targets.** Ask that no state of a step other than its vacuum have two horizons. For the networks of curves that is proved.
  For the waves it is Ramanujan's bound, and in its strict form for the lattice it is the mass gap (`rp_iff_root`, `uniformGap_iff_root`).
  [Networks and waves](docs/record/networks-and-waves.md)
- **A prime is a plaquette of SU(2).** Give the plaquette the square of the prime's weight, with total one: `(1 − 1/q)/det(1 − q^{−1/2}u)²`. Going round the prime `n + 1` times is then an area of `n + 1` plaquettes, in every spin ([`RH.PrimePlaquette.returns_are_area`](Vendor/Whole/Dec31/PrimePlaquette/PrimePlaquette.lean)), so a loop in the plane obeys the area law with string tension
  `½ log q` for each half unit of spin, and no coupling is matched (`exact_tension`). The prime's own weight has an area law too, with `log(k + 1)` more at spin `k/2` (`return_tension`). The network of degree `q + 1` is the prime with the centre's sign forgotten (`network_is_even_half`). Two dimensions only. [Its page](https://latticedefect.github.io/unified-field-lean/plaquette.html).
- **The primes of `ℚ(√−7)` fill SU(3).** On constantterm/gln's theorems and Loeffler's published form: through that form of weight (3, 3) their eigenvalues are spread like those of a random matrix of SU(3), and with Wilson's weight they sample its plaquette at every coupling ([`RH.SU3Form.loeffler_image`](Vendor/Whole/Dec31/SU3Form/Full.lean), `loeffler_wilson`).
- **An answer to a question of Hartnoll and Yang.** The local factors of an odd Hecke wave never glue to one global character
  ([`RH.BilliardBound.HeckeWave.no_global_character`](Vendor/Whole/Dec22/HartnollAdelic/WaveNoGlue.lean)). [Their page](https://latticedefect.github.io/unified-field-lean/hartnoll.html)
- **For any finite set of primes, a vacuum black hole whose horizon turns at their logarithms.** For distinct primes `p₁, …, pₙ` there is a Myers–Perry metric in `2n + 2` dimensions, a solution of Einstein's vacuum equations, whose `n` horizon angular velocities are `κ log pᵢ`, and whose horizon flow is dense in the torus
  of its angles, returning near every point at arbitrarily late times ([`RH.LightVortex.height_spacetime`](Vendor/Whole/Jan01/LightVortex/OneClock.lean), no hypothesis). It rests on Kronecker's and Weyl's theorems for any number of rates, proved here (`visits`, `time_mean`).

## What is open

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

[The full list](docs/record/open.md) names every open statement in Lean. [LIVE_PROOF.md](LIVE_PROOF.md) goes through the gravity and Yang–Mills chains
link by link.

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Lean's version manager. The repository is large, so take a shallow clone:

```bash
git clone --depth 1 https://github.com/latticedefect/unified-field-lean.git
cd unified-field-lean
lake exe cache get
lake build +FinalCheck
```

[FinalCheck.lean](FinalCheck.lean) compiles only if both Riemann hypothesis theorems rest on the three standard axioms and nothing else. The first build
compiles about 2,100 modules besides Mathlib.

To check another result, build its module and run `#print axioms` on its name. For Birch and Swinnerton-Dyer, build
`Vendor.Whole.Dec24.DensityFunctional.Axioms.WeakBSDProof`, which prints the axioms of the rank statement. It compiles OpenAI's whole rank proof, 14,697
modules, with what it rests on, and one Lean process needs about 15 GB of memory.

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.lean](lakefile.lean).

## Where things are

| Path | What it holds |
|---|---|
| [Physics.lean](Physics.lean) | physics on one page: what a world is, the headline theorems as one statement, and what is open |
| [docs/record/](docs/record/README.md) | the record: every result by subject, the dictionary, the claims, the theorems with their Lean names, the open list. New results are written there |
| [docs/notes/](docs/notes/README.md) | seven notes, each one place in the picture, written out |
| [dag/viewer/](dag/viewer/) | the site, live at [latticedefect.github.io/unified-field-lean](https://latticedefect.github.io/unified-field-lean/overview.html); the overview lists every page |
| [LIVE_PROOF.md](LIVE_PROOF.md), [dag/STATE.md](dag/STATE.md) | the two targets link by link, gravity and Yang–Mills, and the project's working map |
| [dag/plans/2026-12-25_big_picture.md](dag/plans/2026-12-25_big_picture.md) | the long account, body of work by body of work |
| `Vendor/Whole/` | the working Lean, by date and subject |
| `Theorems/`, `Solutions/`, `Definitions/` | the statements of the first phase, both roots among them, their proofs, and the definitions they use |
| `Ports/` | proofs by others, repaired for this project's Lean and Mathlib versions |
| `compute/`, `Certificates/` | computations, and the data the kernel checks |
| `intake/` | working notes and copies of outside sources |

## Built on

- [openai/math](https://github.com/openai/math): the extended Riemann hypothesis, abc, Beal, and Birch and Swinnerton-Dyer; and, as statements, cosmic censorship, the N-body problem, Navier–Stokes and the Hecke characters
- [yang-mills-group/YM](https://github.com/yang-mills-group/YM): the package of OpenAI's Yang–Mills submission
- [grh-compact](https://github.com/lsernau/grh-lean): the generalised Riemann hypothesis
- Levent Alpöge's proofs, in the [edition published with Andrew Sutherland's report](https://math.mit.edu/~drew/alpoge-anon-claude/)
- [Fermat's Last Theorem](https://github.com/anthropics/fermats-last-theorem) by Anthropic
- [AxiomMath/Weil](https://github.com/AxiomMath/Weil) and [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks): the Weil conjectures, compiled here (`Ports/AxiomWeil`, 19,587 modules)
- [Prove2me](https://github.com/prove2me/prove2me_workspace): the workspace layout (`Theorems/`, `Solutions/`, `Definitions/`)
- [Mathlib](https://github.com/leanprover-community/mathlib4) and the Lean community

[ATTRIBUTION.md](ATTRIBUTION.md) gives the commit, licence and location of each, and names the other libraries used.
