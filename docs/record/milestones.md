# The milestones

[The front page](../../README.md) is the short version. New milestones are written here, and only the largest change the front page.

## Milestones

### Major milestones

**The thirty-two, by subject.** *Physics as a whole*: 27, 32. *Gravity*: 4, 20, 21, 24, 25, 28. *The forces*: 2, 3. *Matter*: 31. *The zeros and the primes*: 8, 15, 18, 19, 22, 23, 30. *Elliptic curves and abc*: 1, 5, 7, 12, 14. *Networks and modular forms*: 6, 9, 10, 11, 13, 29. *Lattices and codes*: 16, 17, 26.

1. **Every squarefree `n ≡ 5, 6 or 7 mod 8` is a congruent number**, the area of a right triangle with rational sides
   (`RH.CongruentNumber.isCongruent_of_mod_eight`), and a positive `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`
   (`RH.CongruentNumber.isCongruent_iff_curveL_eq_zero`), the direction that needed Birch and Swinnerton-Dyer included; in each class `1, 2, 3 mod 8`
   an infinite family is not congruent, every prime `p ≡ 3 mod 8` among them (`RH.CongruentNumber.not_isCongruent_prime`). The congruent number problem
   is one of the oldest in number theory. Stephens (1975) showed that the first statement follows from Birch and Swinnerton-Dyer; with OpenAI's proof
   of its rank statement compiled in the same build, both hold outright.
2. **A mass gap on the four-dimensional lattice, the same in every large volume, with explicit ranges and no hypothesis**: SU(2) for `β ≤ 11/25`, SU(3)
   for `β < 9/40`, every SU(N) with `N ≥ 4` for `β < N²/40` (`RH.PatchWide.uniformGap_wide`, `RH.CurvatureGap.gap_ranges`). The group is curved, and a link forgets its neighbours as long as its curvature, `N/2`, beats the pull on it, `20β/N`, counted over its six plaquettes and the fourteen links it is compared through. So at any fixed `β`, however large, the gap holds for every large enough `N` (`gap_every_coupling`; still strong coupling in 't Hooft's sense, `g²N > 80`),
   and below the same bound far links are nearly independent, in every region and with any boundary (`mix_curvature`). Gaps at strong coupling have been known in
   principle since Osterwalder and Seiler (1978); here one is checked by machine, uniform in the volume, with the range of couplings explicit; the size of the gap is not computed. Weak coupling and the
   continuum, which the Millennium problem asks for, are open. In two dimensions the gap holds at every coupling (`RH.TwoDTransfer.uniformGap2D`). At
   weak coupling, on a fixed twisted torus with one unit of 't Hooft flux, SU(2) has one gap for every long side (`RH.TwistedTorus.twisted_torus_gap`).
3. **Two-dimensional rotors: a mass gap at every coupling, and Lee–Yang.**
   - Rotors with three or more components on the torus `(ℤ/L)²`, coupled between neighbours by `β`, at zero field: for every `β ≥ 0` the two-point
     function decays like `A e^{−μ d}`, with `A` and `μ` the same for every `L` (`RH.RotorGap.rotorGap2D`, from the box criterion at every coupling,
     `RH.RotorGap.smallBox`). Four components is SU(2), the principal chiral model, the two-dimensional model with Yang–Mills' asymptotic freedom.
   - The Lee–Yang theorem for rotors with any number of components (`RH.RotorLeeYang.leeYangRotors`), and all sixteen theorems and corollaries of
     D'Ambrosio's paper on it, arXiv:2612.05780, as the paper states them (`Solution.answer`).
   - The Lee–Yang circle for every Hecke operator: with one fugacity at every class, every zero of the partition function is on `|z| = 1`
     (`RH.HeckeLeeYang.leeYang_circle`).
4. **The whole chain**, from Einstein's vacuum equations near a singularity to the billiard on `PGL₂(ℤ)\ℍ` and its complete basis of waves, is one
   theorem of 45 clauses with no hypothesis (`RH.GravityLaw.Root.RootI`).
5. **Conjectures about elliptic curves over ℚ that are theorems here.** The parity of the rank: the sign of the functional equation is `(−1)^rank`
   (`RH.DensityFunctional.sign_eq_neg_one_pow_rank`); `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite (`curveL_one_ne_zero_iff_finite`); Szpiro's and
   Hall's conjectures and Lang's lower bound for the height, from abc and Alpöge's implications (`RH.FourRows.szpiro_of_abc`, `hall_of_abc`,
   `lang_of_abc`). The zeta function of every elliptic curve over ℚ, built from its point counts, has its zeros on `Re s = ½` and `3/2` and its poles on
   `Re s = 1`, of order `rank + 1` at `s = 1`, and one more simple pole at `s = 2`, which the statement as Baez gives it leaves out
   (`RH.CurveZeta.zeros_on_lines`, `pole_one`, `pole_two`).
   One constant `C` bounds the integral points of every curve `y² = x³ + Ax + B` with no prime `p` such that `p⁴ ∣ A` and `p⁶ ∣ B`: at most
   `C^{1 + rank}`, from OpenAI's abc and Alpöge's projects 05 and 10, and at most `C^{1 + r}` with `r` the order of `L(E, s)` at `s = 1`, with OpenAI's
   rank statement (`RH.FourRows.integralPoints_le_of_abc`, `RH.InputJoins.MordellWeilInput.integralPoints_le_order_bsd`).
   Strong BSD: `L(E, s)` has an entire continuation whose order at `1` is the rank and whose leading coefficient there is not zero, with no hypothesis
   (`RH.FiveProved.strongBSD_order_clause`); the value of that coefficient, `Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`, is proved: OpenAI's `strong_bsd`, accepted by the comparator, whose source is now in the
   tree (`Ports/OpenaiErh/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean`) and is cited here as `RH.StrongBSD.StrongBSD`: everything resting on it is proved.
6. **One quadratic and one step at each prime, as identities.** The roots of `X² − λX + q` are the Frobenius roots at `q`, the two sides of an Euler factor
   and the horizons of a Kerr hole, and `λ² ≤ 4q` is Ramanujan's bound, Hasse's bound and a zero on `Re s = ½`. The step at each prime moves a lattice to
   its neighbours; how much it shrinks everything but the uniform state is Ramanujan's bound on the networks of curves, the mass gap in gauge theory, and
   the critical line for `ζ`. Proved on it:
   - the supersingular networks spread out by Serre's law at every prime `ℓ`, and obey Ramanujan's bound at every prime level
     (`RH.PastExtremal.EntryMult.serreMoments_supersingular`, `RH.PastExtremal.every_level_root`);
   - one root for both targets: every state above the vacuum is past extremal, which is Ramanujan's bound for the waves and the mass gap for the
     lattice (`RH.PastExtremal.rp_iff_root`, `uniformGap_iff_root`);
   - the rank of an elliptic curve over ℚ is read off the densities at the primes: their product vanishes at the centre to order `rank + 1`, and the
     ground state of all of them is at `σ = ½` (`RH.DensityFabric.curve_density_product`, `ground_state_at_critical_line`).
7. **abc over the imaginary quadratic fields, by a second proof.** For every `ε > 0` there is one `A` such that
   `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log |disc F|)^201` for every imaginary quadratic field `F` and every `x ≠ 0, 1` in it
   (`RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`), and the same over every field with one infinite place (`relativeAbc_onePlace_201`). OpenAI's
   method for ℚ is rebuilt here over the integers of the field, with no hypothesis, independently of Alpöge's proof. Szpiro's inequality for the Frey
   curve of every coprime `A + B = C` has an explicit constant: `log |Δ| ≤ (6 + ε) Σ_{p ∣ ABC} log p + log K` with `K = 16 · cutoff(ε/6)⁶`, from
   OpenAI's effective abc (`RH.AbcEffective.frey_szpiro_legs_effective`).
8. **Conditional theorems made unconditional.** Primes in every arithmetic progression with square-root error and one constant for every modulus
   (`RH.PrimesInAP.psiAP_bound_uniform`); the same in every number field, `|ψ_K(x) − x| ≤ C √x log² x` (`RH.NFExplicit.psiBoundK_all`); square-root cancellation in the Frobenius traces of every elliptic curve over ℚ
   (`RH.CurveExplicit.curve_trace_sum_bound`); Mills' theorem, with Mills' constant (`RH.FormalConjectures.mills_exists`, `mills_exists_least`); and
   Formal Conjectures' Fermat–Catalan, Darmon–Granville, Beal, Erdős 393 and Erdős 977 for factorials, word for word as they state them
   (`Vendor/Whole/Dec29/FormalConjectures/`).
9. **The Riemann hypothesis for every smooth proper geometrically irreducible variety over a finite field**, in every dimension, and Lang–Weil with
   the Betti numbers as its constant, from AxiomMath's Weil conjectures (`RH.WeilRH.riemannHypothesis`, `langWeil`).
10. **`τ`'s tower over every `𝔽_{pⁿ}`** (Ihara's theorem): `Σ_{(A,B) ∈ 𝔽_{pⁿ}²} h₁₀(a_{A,B}, pⁿ) = (pⁿ − 1)(−1 − γ₁ⁿ − γ₂ⁿ)` with
   `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹`, at every prime `p ≥ 5`, from point counts and class numbers alone: Popa and Zagier's tiling at every level
   gives Kronecker–Hurwitz and Eichler–Selberg for `τ(n)` at every `n`, the Hurwitz relation `H(p²N) + (−N/p)H(N) + pH(N/p²) = (p + 1)H(N)`
   moves the supersingular traces down two levels, and Deuring's count is exact over every `𝔽_q` (`RH.TowerShape.towerLefschetz`, `towerShape`,
   `RH.EichlerSelbergLevel.tau_level`, `classSum_zero_level`, `RH.HurwitzP2.hurwitzH_p2`).
11. **Deligne's bound** `|τ(p)| ≤ 2p^{11/2}` at every prime, in two proved halves joined at the tower identity: Weil II on the surface
   `{4A³ + 27B² ≠ 0}` for the weight-0 `Sym¹⁰` of the universal curve's monodromy puts the one eigenvalue that could break the bound in odd
   cohomology, where it is at most `p^{13/2}` (`RH.RamanujanTau.deligneBound_of_towerLefschetz`, on AxiomMath's Weil II), and the tower is the
   theorem above. The two halves cannot yet share one Lean environment: the AxiomWeil port and the grh-compact and FLT files define twenty of
   the same names. Each step is recomputed on [the τ page](https://latticedefect.github.io/unified-field-lean/tau.html).
12. **Deuring's theorem at every prime `p`**: over an algebraic closure of `𝔽_p`, the endomorphism ring of every supersingular elliptic curve is a maximal
   order of a definite quaternion algebra ramified exactly at `p`; on Anthropic's Fermat library (`RH.FltInputs.OggShtuka.deuringEnd_every_prime`).
13. **Jacquet–Langlands for the supersingular networks**: at every prime level `p` and every prime `ℓ ≠ p`, each eigenvalue of the network's Hecke step on
   a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` (`RH.Physics.brandt_hecke_exact_every_level`); and it is `α + ᾱ` with `|α| = √ℓ`, `α`
   a root of an integer polynomial that a Frobenius at `ℓ` satisfies on torsion of `J₀(p)` (`frobenius_trace_every_level`). On Anthropic's Fermat
   library. At 167 the match is one to one: fourteen patterns on the fifteen curves are the fourteen cusp forms, at every prime but 167 at once (`RH.JL167.jl167_joint`).
14. **Ogg's theorem**: the supersingular `j`-invariants all lie in `𝔽_p` exactly at the primes dividing the order of the Monster (`RH.OggTheorem.ogg`).
15. **Hardy's theorem**: infinitely many zeros of `ζ` on the critical line (`RH.Hardy.hardy_zeta`).
16. **The even unimodular lattices of rank 8, 16 and 24**: one, two and twenty-four (`RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`,
   `RH.NiemeierClasses.niemeier`); the Leech lattice's 196560 shortest vectors in their three shapes (`RH.LeechLattice.leechMin_ncard`); Reed–Muller
   duality and minimum weight for every `r` and `m`, and Turyn's construction of the Golay code (`RH.CodeDescent.rm_dual`, `rm_minWeight`,
   `RH.Turyn.golay_from_tensor`).
17. **Hermite's bounds in dimensions 8 and 24**, and who reaches them: every lattice in `ℝ⁸` has a vector `v ≠ 0` with `|v|⁸ ≤ 16 · covol`, every lattice in
   `ℝ²⁴` one with `|v|²⁴ ≤ 2²⁴ · covol`; at covolume 1 every nonzero vector has length at least `√2` only in `E₈`, and at least `2` only in the Leech
   lattice, up to isometry. The centres of every periodic packing of the best density in `ℝ²⁴` are one translate of a rotated, scaled Leech lattice. On
   Math Inc's packing proofs (`RH.HermiteJoin.hermite_eight`, `hermite_twentyFour`, `e8_extremal_iff`, `min_two_iff_leech`, `optimal_centers_lattice`).
18. **For every number field `K`, the completed Dedekind zeta function** has Hecke's functional equation, from Alpöge's proof
   (`RH.InputJoins.DedekindFE.completedDedekind_one_sub`); on it, the explicit formula of `ζ_K` and Weil's positivity at every level
   (`explicit_formula_field`, `weil_nonneg_field`).
19. **Every Jensen polynomial of `Ξ` has only real zeros**, Pólya's form of the Riemann hypothesis, from OpenAI's proof
   (`RH.JensenHyperbolic.jensen_hyperbolic`). De Bruijn's strip theorem of 1950: if the zeros of `H_{t₀}` lie in `|Im z| ≤ δ`, then `H_t` has only
   real zeros for `t ≥ t₀ + δ²/2` (`RH.DeBruijnStrip.deBruijnStrip`). With the Riemann hypothesis every zero of `H_t` is real for `t ≥ 0`, and
   for every `t < 0` some zero is not, by Rodgers and Tao's theorem, ported from Prove2me (`RH.HeatPull.landed`, `no_margin`).
20. **The Kerr metric solves Einstein's vacuum equations** (`RH.GravityLaw.KerrVacuum.kerr_isVacuum`); Hawking's radiation from it, with neither of its
   two relations assumed (`RH.GravityLaw.Bogoliubov.hawking_metric`); the first law of its horizon, every quantity taken from the metric
   (`RH.GravityLaw.Horizon.first_law_of_metric`).
21. **Ringström's theorem**: the past attractor of every generic vacuum Bianchi IX universe lies in the Mixmaster attractor (`RH.ColeyProblems.ringstrom`);
   the Penrose inequality on the Kerr family, `8πM² ≤ A ≤ 16πM²` (`RH.ColeyProblems.penrose_kerr`); Christodoulou's irreducible mass
   (`RH.PenroseProcess.christodoulou`); no overspinning of an extremal Kerr hole by scalar waves at first order, and the Newtonian limit of Einstein's
   equations to first order (`RH.ColeyProblems.no_overspin`, `newtonian_limit`).
22. **The spectrum of the modular surface, its even part.** The square-integrable functions are the constants, those with no constant term, and one copy of `L²(ℝ₊)` on
   which the Laplacian is multiplication by `¼ + t²`, through the Eisenstein series on `Re s = ½` (`RH.WaveSystem.continuous_spectrum`; the Laplacian on a dense
   family). On that copy the wave equation `u″ = −(Δ − ¼)u` is solved by a unitary group that carries a profile along the cusp, and keeps its energy
   (`RH.WaveSystem.TrackF1.wave_equation`, `dAlembert`, `energy_norm`). In its energy space the group is a plain shift on a line, in one picture for what comes in along
   the cusp and in another for what goes out, and what comes in goes out changed by the factor `φ(½ + it)`, `φ(s) = ξ(2s − 1)/ξ(2s)`, and by nothing else
   (`RH.WaveSystem.TrackF2.transRep_wave`, `inRep_inData`, `outRep_inData`). Built from the cusp waves alone, its Lax–Phillips system has as eigenvalues exactly
   `ρ/2 − ½`, one for each nontrivial zero `ρ` of `ζ`, so the Riemann hypothesis is the statement that every mode dies at the one rate `e^{−τ/4}`
   (`RH.WaveSystem.surface_isEigen_iff_zeta`, `surface_rh_iff_vertical`). It is the continuous half of Roelcke and Selberg's theorem, with Lax and Phillips' wave on it.
   Every tone sits at half the inner-horizon depth of the Kerr hole of the photon's rung, and the lattice generator's resonances are the same tones moved by `½`
   (`RH.WaveSystem.surface_spectrum_inner_depth`, `surface_isEigen_iff_res`). The even cusp part splits into finite-dimensional eigenspaces of smooth even functions,
   each holding an even Hecke–Maaß wave that does not let its mass escape up the cusp (`RH.WaveSystem.TrackJ1.cusp_eigenspaces_dense`,
   `RH.WaveSystem.TrackK2.evenWave_of_eigenvalue`); and **they are infinitely many: the even cusp forms span a space of dimension at least
   `c T² − C T log T` below `T`, Selberg's count, proved here**, and **even Hecke–Maaß waves exist, with no hypothesis** (`RH.WaveSystem.TrackL4.even_cusp_count`, `cusp_infinite`,
   `RH.WaveSystem.Bump.even_waves`). The 167 network with Serre's ray as its
   horn has the same theorem, its tones exactly the zeros of its echo inside the disc (`RH.WaveSystem.TrackJ2.modularSpectrum_167`).
23. **The parity barrier of the twin prime problem is the parity of a rank.** Over `𝔽_q[t]` the parity input is a theorem in degree 2: for every `h ≠ 0` the monic
   quadratics have `Σ μ(f) μ(f + h) = −q`, two-point Chowla (`RH.TwinPrime.chowla_quadratic`). Over `ℚ`, `μ(n) μ(n + 2)` is exactly the product of the local signs
   at the nodes of the twin Frey curve `y² = x(x − n)(x + 2)`, one for each prime of `n(n + 2)` (`RH.FreyChain.twin_parity_nodes`), and the sign of that curve's
   `L`-function is `(−1)^rank`, by OpenAI's modularity and weakBSD (`RH.FreyChain.twinFrey_sign`). With the local root numbers, whose sign at each node is the Atkin–Lehner relation
   proved in OpenAI's modularity (`OAI.NumberTheory.RankCircuits.XL.DL.euler`, compiled here) and whose product over the level with the factor at 2 is a named
   statement checked with PARI on 1,936 curves, `μ(n) μ(n + 2) = −(−2/n)(−1)^rank E_n(ℚ)`, so the parity input over `ℚ` is the statement that these ranks are even as often as odd
   (`RH.FreyChain.twin_parity_rank`, `twinParityZ_iff_ranks`). The tree's Frey stitch builds the same curve, `freyAB n 2`, the sheet-swap quotient at `−2/n`,
   and its two Fricke signs at the twin level agree (`RH.TwinPrime.twinFrey_sheet`, `two_fricke_signs` with `RH.FreyChain.chi8_mul_chi8'`). At a twin prime pair `p`, `p + 2` the parity is forced: `(−1)^rank E_p(ℚ) = −(−2/p)`,
   fixed by `p mod 8` (`RH.TwinPrime.twin_prime_rank_parity`). The average of
   those signs is the one input left.
24. **The continuum of points, for every wave system, with no hypothesis.** At small coupling the circle of tables moves as a free closed string, and its
   renormalised vertex operators `cos(p_v log height / g_n)`, `p_v = 1/(v + 1)`, have the two uniform bounds and, in every limit, the clauses SpeedOne,
   Interacting and Clustering (`RH.GravityLaw.FreeString.continuumCore`). The limit has a Hilbert space with a cyclic vacuum and a unitary evolution
   (`circleExistence`). On constantterm/gln's statements Root I's inputs are then Lindenstrauss's theorem alone (`rootIInputs_iff_area`), and Root II at a fixed `ħ` is
   its Gowdy half (`rootII_iff`, `rootIIRen_iff`). The limit is one massless free field: it has no mass gap (`no_mass_gap`), and its one massless wave is
   the network's light, the wave that is the same at every table (`light_on_tables`, `cm_is_light`).
25. **Root II: quantum lattices of tables and Einstein's equations, in both directions, with no hypothesis** (`RH.GravityLaw.EinsteinLimit.rootIIJoint`). A Gowdy universe is a circle of points, each a ball on the modular table that
   pulls on its neighbours; its metric has two waves, `P` and `P'`. Quantise the lattice of `⌈ħ^(−1/49)⌉ + 1` such points with Planck's constant `ħ` and no renormalisation. As `ħ → 0`:
   - every periodic Gowdy solution of Einstein's vacuum equations is followed by unit states of bounded energy, for as long as its points stay in one copy of the table (`everySolution_rate`);
   - whatever periodic metric such states follow there solves Einstein's equations for `P` and `P'` (`onlySolutions_rate`). With the evolution frozen this is false (`frozen_onlySolutions_fails`).

   The second direction is a symmetry. Two motions of the half plane, `z ↦ z + s` and `z ↦ e^s z`, move all the points together and leave the lattice unchanged. Their two currents are conserved, and in the limit the two
   conservation laws are Einstein's two equations (`fieldEquations_of_weakLaw`). The lattice does not know the equations for the third function `λ`, among them the momentum constraint, so what is followed need not be a vacuum
   metric (`followed_not_vacuum`).

   **All of Einstein's vacuum equations** (`RH.GravityLaw.EinsteinLimit.rootIIVacuum`, no hypothesis). The momentum constraint is a condition on the states. Ask that their energy above the lowest tends to that of the
   metric's waves, so that they carry no ripples the fields do not see, and that their total momentum round the circle tends to zero. Such states follow every Gowdy vacuum metric in the table (`everyVacuum_rate`), and what
   they follow is, with some periodic `λ`, a solution of all of Einstein's vacuum equations (`onlyVacuum_rate`).

   **With light in it, and no condition on the states** (`RH.RipplesLight.rootII_light`, no hypothesis). Let streams of light run round the circle, one each way. Then the metrics that states of bounded energy follow inside the table are exactly the Gowdy metrics that solve
   Einstein's equations with this light as the source. The light carries the momentum that the metric's waves lack (`light_momentum`, `light_least`), and it moves on its rays as a consequence of the equations (`gowdy_light_iff`).

   **Superpositions of universes are mixtures** (`RH.UniverseMix.superposition`, `rootII_mix`, no hypothesis). States that follow two different metrics become orthogonal as `ħ → 0` (`RH.UniverseMix.orthogonal`), and a superposition of them shows in every field the mean over the metrics with the weights
   `|aᵢ|²`, the phases gone. Every finite probability on vacuum metrics in the table is followed by one pure state for each `ħ`. Which universe is found is not said.
   The converse holds too: the finite mixtures that states of bounded energy can follow in the table, their fields known together, are exactly those of metrics that solve Einstein's equations with light, each of positive weight by itself and not on average
   (`RH.GravityLaw.MixConverse.rootII_mixtures`, `only_mix`, no hypothesis). [Its page](https://latticedefect.github.io/unified-field-lean/universelight.html).

   **Empty space can add up to light** (`RH.ExactRipple.ripples_become_light`, no hypothesis; the example is OpenAI's). There are plane gravitational waves, each an exact solution for empty space, that ripple `N` times as fast and `1/N` as high. As `N` grows they converge to a space that is not
   empty: it has a beam of light in it, with the energy the ripples had. On the Gowdy circle the energy of small free ripples falls as light's does, whatever their length (`forced_le`). Both are classical. For the quantum lattice itself: the energy its states have beyond the universe
   they follow never grows, and never falls faster than `e^{−2t}`, so ripples that are absent at one time are absent at all times (`RH.GravityLaw.EinsteinLimit.Fw.ripple_between`, `Fw.no_ripple_iff`). And it falls exactly as light's does, by `e^{−t}`, if at one time no energy has escaped from the
   states, that is, if no vanishing part of them carries a finite energy away (`Fw.ripple_light`). None escapes after that: what is there later is what was there before, redshifted (`Fw.transmission`). And there are such states, with any energy: they follow a universe that stands still, where every field sees
   nothing move, and carry ripples that get faster and lower as `ħ → 0` and fade exactly as light does (`ripples_exist`, no hypothesis). That the light in `rootII_light` is these ripples, place by place, is open. [Watch it](https://latticedefect.github.io/unified-field-lean/universelight.html#rip-s).

   **Across the walls** (`RH.GravityLaw.UnfoldedLimit.unfolded_follows`, no hypothesis). The walls of the table are marks of the labels on the torus, and gravity has one set of labels for all of space (`RH.LatticeWork.axes_fixed`). Take the lattice whose
   points are relabelled together, and not each by itself. On as many points as before it follows every periodic Gowdy vacuum metric, whatever walls it crosses, as long as at no time a relabelling leaves the whole universe as it is
   (`everySolutionU`). Every metric inside one copy of the table is such a one (`moves_of_inTable`), and a vacuum metric that crosses the wall `|z| = 1` is followed (`wavy_followed`). The converse holds
   too: the states have bounded energy, and what such states follow solves Einstein's equations for its two waves, whatever walls it crosses, if no open piece of space and time lies on them (`RH.GravityLaw.UnfoldedOnly.rootIIUnfolded`, no hypothesis).
   The proof needs no list of the table's waves. The conservation laws come from moving one point of space and comparing two energies (`RH.GravityLaw.UnfoldedOnly.law`). The fields cannot tell one copy of the table from another, and the energy makes up for it: neighbours stay close, so a whole arc of space sits in one copy (`one_copy`).
   **All of Einstein's vacuum equations hold there too** (`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`, no hypothesis). States with the energy of the metric's two waves and no momentum round the circle follow every vacuum universe, and only vacuum universes, whatever walls they cross (`everyVacuumU`, `onlyVacuumU`).
   The momentum is made of steps and gradients, and these turn together when all of space is relabelled, so no copy of the table has to be chosen. In this theorem the universes may touch the walls only in a null set of space and time.
   **And on a wall** (`RH.GravityLaw.OnTheWall.rootIIAllWalls`, no hypothesis): whatever states of bounded energy follow solves the equations for the two waves, with no condition on the walls. A wall is a straight line, and a universe on it moves along it. Polarised universes are followed too, if at no moment they are the same all round the circle (`polarised_followed`).
   Not proved on this lattice: the momentum constraint for universes along a wall, and that the universes are followed which at some moment a relabelling leaves as they are, Kasner's among them.
26. **Binary codes below the McEliece–Rodemich–Rumsey–Welch bound, and kissing numbers below `2^(0.39661 n)`, from OpenAI's proof, compiled whole.** For every
   `0 < δ < ½` the rate of binary codes of relative distance `δ` is strictly below the linear-programming bound of 1977
   (`MetricCodes.Johnson.main_binary_theorem`), and for all large `n` the kissing number in dimension `n` is at most `2^(0.39661 n)`, below Kabatiansky and
   Levenshtein's exponent of 1978 (`MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published`). OpenAI's *Ten Advances*
   (2026), ported to this pin: 12 modules, 5,283 theorems, no `sorry`. [Its page](https://latticedefect.github.io/unified-field-lean/codebound.html).
27. **Physics on one page.** [Physics.lean](../../Physics.lean) says what a quantum world is, and then proves as one theorem with no hypothesis (`RH.FrontPage.physics`): laws that hold in every such world, the gas of the primes and the quantum lattice of gravity among them;
   that gravity's law is Einstein's; the Kerr hole and its warmth; quantum gravity at one point and on a circle, across the walls and along them; the mass gap and confinement at strong coupling; and the zeros of `ζ`, on their line and as the tones of the modular surface. What is open stands under it, by name.
28. **Gravity's law is Einstein's, from symmetry.** Let a law say a number for each direction of the frame and each three directions of space-time. If it is a form and turns with the Lorentz frame, it is `α (Ric − ½ R g) + λ g` (`RH.FromSymmetry.natural_einstein`), and if it reads the curvature at all, it is zero exactly if `Ric = c g` (`natural_empty`).
   That it is linear in the curvature, the `−½` and conservation are results, not assumptions. And only in four dimensions can empty space carry a wave while every such law, built from responses of any order, has one empty space among those of constant curvature (`RH.CascadeBoxes.only_four_all`).
29. **Eichler's trace formula at prime level.** For every prime `p ≥ 5` and every `m ≥ 1`, the returning steps of size `m` on the network of level `p`, each curve weighed by its symmetries, number `Σ H_p(4m − s²)` over the whole `s` with `s² ≤ 4m`: a count on a network, and a sum of class numbers (`RH.EichlerTrace.eichler_trace_formula`, no hypothesis).
   So the trace of the step at every prime, and of its square, is known without the network (`brandt_trace`, `brandt_trace_sq`), and so is the number of curves (`card_classSet`). On the way: Eichler's embedding theorem for every quadratic order, and his mass formula. On Anthropic's Fermat library.
30. **One space for the primes and the zeros.** Complete the test functions of the line of `ℤ` for Weil's form. Then the form is a squared length, translation is a unitary flow, and its eigenvalues are exactly the zeros of `ζ`. The same length is a sum over the zeros and a sum over the returns of the line to the loops of the primes (`RH.MeetIntegers.one_space_both`).
   Every Dirichlet `L`-function has such a space, and at each level one flow holds them all (`RH.MeetIntegers.LevelSpace.joint_eigen_iff`). It is built with the proved Riemann hypothesis and does not prove it again. [See it](https://latticedefect.github.io/unified-field-lean/themap.html).
31. **The mathematics of the thesis: one network at 167, and `E₈`.** `α⁻¹` is derived: the equation `1/α = 137 + (the steps on the network at 167) + δ` has exactly one solution, `137.0359991494…`, between CODATA's values of 2018 and 2022 (`RH.OneLagrangian.light_between`). `δ` is a hop among the 240 roots of `E₈` times one step of matter's filled sea (`RH.CuspDressing.delta_from_roots`). With the eight digits of the thesis's table of corners for `δ` it is `137.035999084`, on the value of 2018 (`RH.AlphaNetwork.alpha_from_network`). The whole derivation is one theorem, from its premises to the number (`RH.OneLagrangian.alpha_chain`). The premises: a site has the network at 167 inside, where a step costs light what a way out does; matter goes by the roots; its hop comes with one step of its whole sea, on one walk; and `δ` stands beside the 137. Why they hold is open, and so is which invariant stands at which corner of the table. The form of `δ` was found by a search with the needed size known, so the agreement with the measured values does not test it; a new measurement does. The turns of the octonions that hold one unit still are exactly `su(3)` (`RH.ThesisCh8.Sept.stab_eq_su3`).
   `E₈`'s 240 roots hold one family of the Standard Model, each member once with its charges, three times over (`RH.ThesisCh8.gen16_roots`, `one_generation`), and a quark's charge must come in thirds, because `E₈` is family, colour, left and right glued by one code (`RH.FourColours.matter_glue`, `charge_forced`). A hop between twelve neighbours is Dirac's equation (`RH.ThesisDirac.hop_is_dirac`), and the
   crystal hides itself at the rate `a²` (`RH.ThesisCh10.Continuum.symbol_rate`). That nature is built on these is the thesis's reading. No particle's mass is derived yet. [Nine questions](https://latticedefect.github.io/unified-field-lean/story.html#mat-s).

32. **The shadow: four dimensions keep everything of ten, and their points count the primes.** Space-time of four dimensions lies in the ten of the lattice `E₈ ⊕ U` with its own metric; one ray of light in it fixes every continuous function of the ten,
   different lattice points have different shadows, and what is light in the ten has a mass in the four (`RH.LightVortex.the_shadow`, no hypothesis). In the four-dimensional shadow of `E₈`, `n` is prime exactly if `240(n³ + 1)` points have the number `2n`, and
   the zeta function is `240 · 2^(−s) ζ(s) ζ(s − 3)` (`prime_iff_shell`, `shadow_zeta`). At every prime Frobenius moves the four dimensions as the horizon of a Kerr hole does (`curve_kerr`). In real time the light of energy `n` casts `240(n³ + 1)` massive shadows, all one way in time, exactly if `n` is prime (`shadows_count_primes`). And a lattice of charges that is even, self-dual, with one time and some light is this one in ten dimensions, the least allowed past two (`forced_shadow`, `ten_or_more`). The leaf is Boyle and Mygdalas's construction; that nature is this shadow is for experiment, not proved.

### Minor milestones

- **Yang–Mills on the lattice.**
   - Ginibre's inequality for the `ℤ/2` gauge theory at every coupling; and the twist's free energy on a fixed box, at most logarithmic in `β` for SU(2) and
     growing like `2β` times the transverse area for the centre (`RH.CentreHeat.ginibre`, `RH.TwistCost.twist_cost_su2`, `twist_cost_centre`).
   - On every torus `(ℤ/L)⁴`, `L ≥ 2`, at every `β ≥ 0`, SU(2)'s electric flux is a trace in the space of states twisted by the magnetic flux:
     `∑_{m_t} (−1)^{k·m_t} Z[m_s, m_t] ≥ 0` for each of the 64 't Hooft twists, in every slicing (`RH.CentreDuality.duality`, `dualityAll`), and with it the
     hard twists weigh no more than the soft ones on average (`RH.CentreDuality.twisted_hard_le_soft`).
   - At strong coupling the lightest glueball weighs four links for every SU(N), and the confining string one quark link per unit of length, from both
     sides, with one `β₀` for every `N ≥ 3` (`RH.ClosedLine.FullStep.mass_four_links`, `RH.ColourClimb.string_two_sides`, `tension_all_N`).
   - From every
     coupling the blocked SU(2) theory has a gap, an area law for the flux and an area law between two static charges (`RH.WeakCoupling.mk_uniformGapW`,
     `blocked_flux_area`, `blocked_charges`); the comparison with the fine lattice is open.
   - **At weak coupling, what tells the two flux states of a twisted box apart is tunnelling.** On a fixed twisted box of SU(2) the states with and without electric flux weigh the same at one loop, and their difference is at most `e^{−βδ}`, `δ > 0`
     (`RH.OneLoop.sectors_one_loop`, `tunnelling`). So no determinant can see it. The rate is a number: for a box `t × a × l × l`, `δ = 2tal²/P²` will do, `P` the largest product of two sides, which is 2 on every cube
     however large (`RH.ClogBox.Z1_explicit`). From the other side there are at least `½ t e^{−2βl²}` such passages (`swaps_two_sided`). Between the two lies the step still missing at weak coupling: how their number changes when the box doubles (`RH.SwapGrowth.thickness_decides`). What a determinant does see, each wave of a box of side `l`, is a boost of rapidity at least `log(1 + 2/l)` (`mode_rapidity`), a
     bound that goes to nothing in a large box.
   - On a self-similar fabric of SU(2) links, sixteen plaquettes
     to a doubling, the Migdal–Kadanoff step is exact, and at every coupling the partition function forgets its edge, with an area law
     (`RH.FractalFabric.cell_exact`, `forgets_all`, `area_law`). Light may be turned by any angle, the gluons of SU(2) only by a half turn
     (`RH.FreeTurns.light_free`, `su2_free_iff`). On the fabric the SU(2) flux string is the parity of the clogs, and its cost grows with its area at
     every coupling (`RH.ClogString.string_is_parity`, `string_area`).
   - **No zeros near the real couplings.** The partition function of Wilson's lattice theory has no zeros in a strip round the real couplings: for every
     `B < 1/18` one width serves `|Re β| ≤ B` for every SU(N) and every volume (`RH.GapStrip.strip_sites`), and as far as the gap is proved (every `B < 11/25`
     for SU(2), `9/40` for SU(3), `N²/40` for `N ≥ 4`) there is a width for `−1/20 ≤ Re β ≤ B` in every large box `a × (2a)³` and `(2a)⁴` (`RH.GapToStrip.noZeros_su2`, `RH.CurvatureGap.noZeros_ranges`).
   - **Crossed flux.** Two crossed units of SU(2) flux on `(ℤ/L)⁴`, with action `1 − ½ Re tr` at each face, cost a least action between `2` and `π²` for
     every `L`, and it tends to `π²` as `L → ∞` (`RH.Clog.clog_between`, `RH.ClogLimit.clog_limit`). It does not fall when the block doubles, and it
     is at least `π² − K/L^{1/4}` with one `K` for every `L` (`RH.SwapGrowth.price_mono`, `price_rate`).
   - **Wilson's area law for every SU(N) with `N ≥ 2` and `β < N²/24`, with its constants:** `|⟨W(R × T)⟩| ≤ (N^{3/2}/(N²/(4β) − 5)^R)^T`, `W` the trace over `N`, for every
     `R` up to half the lattice's side (`RH.CurvatureGap.wilson_loop_area`; the theorem of Cao, Nissim and Sheffield, 2025, here in Lean). From the tree's code of fluxes, for much
     smaller `β`: `RH.ToricCode.wilson_area_strong_su`.
   - **Poincaré's inequality with one share for every slab of the lattice**, every SU(N) with `β < N²/40`: the spread of any quantity is at most a fixed multiple of
     the sum of its variances link by link (`RH.CurvatureGap.poincare_every_box`).
   - **The primes sample Wilson's plaquette.** On constantterm/gln's Sato–Tate theorem, for a geometric Galois representation whose algebraic group is `SL(N)` each unramified prime away from `ℓ`
     gives a plaquette in SU(N), and weighted by Wilson's weight they sample the one-plaquette law at every `β ≥ 0` (`RH.GLnSatoTate.wilson_of_law`). It is one plaquette, and does not move the gap.
   - **A prime is a plaquette of SU(2).** Give the plaquette the square of the prime's weight, with total one: `(1 − 1/q)/det(1 − q^{−1/2}u)²`. Going round the prime `n + 1` times is then an area of `n + 1` plaquettes, in every spin (`RH.PrimePlaquette.returns_are_area`), so a loop in the plane obeys the area law with string tension
     `½ log q` for each half unit of spin, and no coupling is matched (`exact_tension`). The prime's own weight has an area law too, with `log(k + 1)` more at spin `k/2` (`return_tension`). The network of degree `q + 1` is the prime with the centre's sign forgotten (`network_is_even_half`). Two dimensions only. [Its page](https://latticedefect.github.io/unified-field-lean/plaquette.html).
   - **SU(3) turns into SU(2) when one colour is held.** With a holding force `κ` the lattice of `SU(N + 1)` at `β` moves continuously to that of `SU(N)` at `βN/(N + 1)` as `κ → ∞` (`RH.ColourMorph.morph_end`). With the colour held hard enough SU(3) has a gap in every large volume for
     `β ≤ 33/50`, and SU(2) at every `β` (`gap_held`, `gap_held_two`). Letting the colour go is open.
   - **Wegner's duality on the four-dimensional torus:** the `ℤ/2` gauge theory at `β` is a sum over closed surfaces, each face weighing `tanh β` (`RH.FabricDuality.gauge_tanh`).
   - **Two-dimensional SU(2) Yang–Mills is `ζ`.** The area transform of the continuum torus is `Γ(s) ζ(2s)` (`RH.YangMillsTheta.mellin_ymTorus`), so the
     Riemann hypothesis is a statement about it, and about every genus `g` (`riemannHypothesis_iff_ymTorus`, `riemannHypothesis_iff_genus`). For `g ≥ 2`,
     `ζ(2g − 2)` is the limit of the partition function at zero area and the density of the flat connections
     (`RH.FlatConnections.zeta_from_flat_connections`).
   - **The smallest `SU(3)` crystal with flux has a gap at weak coupling, in each phase of the centre.** One site in each layer of time: one level on top, and every other at most `θ` times it, for every `θ > (2 − √3)²` once the coupling is weak enough
     (`RH.CrystalStep.phase_gap`). The top levels of the phases meet as the coupling goes to zero (`levels_meet`).
   - **Gluons with flux are folded light.** An `SU(3)` field with one unit of flux has the levels of light on a box three times as wide (`RH.FoldedLight.folded_light`), and Wilson's action is that light's action at `β/9` with one changed product (`wilson_folded`).
- **Hecke waves: the quantum states of a universe near its singularity.**
   - A space-time with two commuting symmetries carries a torus; its covers of degree `p` are again solutions of Einstein's equations, `log p` earlier in
     time, and summing a wave over them is the Hecke operator at `p`; over all covers it is the wave times its `L`-function
     (`RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp`, `wave_cover_sum`).
   - **Why gravity adds the covers up.** In the time `log p` the torus can pass to `p + 1` covers, and number theory adds them with equal weights. Gravity forces that: a rule on the covers whose result does not depend on how the torus is labelled, the same change of labels at every point, is a multiple of the Hecke operator at `p`
     (`RH.LatticeWork.hecke_forced`, `gravity_forces_hecke`). Over the time `log N` the sky of the long waves closes by `N`, as Penrose's boost does, and so does the light cone (`penrose_clock`).
   - Quantum unique ergodicity for the billiard's waves forces the symmetric square's integrals on the critical line to tend to zero (`RH.QueEisenstein.que_forces_symSq`), and its Eisenstein part follows from Lindenstrauss's published theorem
     (`eisensteinPartR_of_lindenstrauss`).
   - The Laplacian of the modular table has a complete basis of Hecke waves, all with `Re s = ½` (`RH.GravityLaw.WaveBasis.exists_waveBasis`), counted by
     Weyl's law with an explicit error (`RH.GravityLaw.WeylLaw.table_weyl_law`); odd Hecke–Maass waves exist (`RH.BilliardBound.exists_hecke_wave`), and
     none has the `L`-function of a pair of shifted zeta functions (`RH.BilliardBound.HeckeWave.no_eisenstein`).
   - No zero of a wave's `L`-function on the edge of its strip (`RH.GravityLaw.Root.waveEdge`); no mass escapes into the cusp, uniformly, Soundararajan's
     theorem (`RH.GravityLaw.NoEscapeProof.noEscape`); the completed symmetric-square `L`-function of every odd wave is entire, by Shimura's integral
     (`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`), with Gauss's sign of the quadratic Gauss sum at every odd prime on the way (`gaussSign`).
   - The local factors of an odd wave never glue to one global character, an answer to a question of Hartnoll and Yang
     (`RH.BilliardBound.HeckeWave.no_global_character`).
   - A wave that satisfies Ramanujan's bound is fixed by its densities at the primes, as a molecule by its density of electrons
     (`RH.DensityFunctional.hohenberg_kohn`).
   - For each odd Hecke wave, the zeros of its `L`-function in the strip are on the line exactly when its prime sums satisfy
     `Σ_{k ≤ n} Λ_ψ(k) = O(n^{½+ε})` for every `ε > 0` (`RH.WaveExplicit.onLine_iff_primeSum`).
   - The Hecke operators commute with the Hamiltonian of the unfolded lattice, at every coupling `ε ≥ 0`, for every number of points and every prime
     (`RH.HeckeUnfolded.heckeU_commutes`).
   - The Eisenstein series of the modular surface, continued to the plane: `E(z, s) = φ(s) E(z, 1 − s)` wherever `Λ(2s)` and `Λ(2 − 2s)` are not zero;
     `Λ(2s)E` is an eigenfunction of the Laplacian with the value `s(1 − s)` at every `s ≠ 0, 1`; and the Maass–Selberg relation holds at every height `T ≥ 1`, for
     `s` and `t` with real part above `½` and positive imaginary part (`RH.WaveSystem.eisCont_functional`, `lap1_eisStar_all`, `maassSelbergRealisation`).
   - Twin primes on the waves: with `p = m − h` and `q = m + h` prime, every odd Hecke wave has `b(p) b(q) = b(m² − h²)`, so a twin pair is read one below
     the square of the number between (`RH.TwinLink.wave_rung_link`, `wave_twin_link`).
   - **Hohenberg and Kohn's theorem on a supersingular network.** At every prime level the Kohn–Sham density of the network's modes, at one radius, fixes the share of every Satake root among them (`RH.DensityShtuka.hohenberg_kohn_family`), and each mode is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`
     (`modes_are_cusp_forms_every_level`).
- **Light, heat and the horizon.**
   - **A black hole's last light is the whole hole.** Light that a falling body sends from the distance `ε` outside the horizon of a Kerr hole, along the hole's own outgoing rays, arrives later by `(1/κ) log(1/ε)`, and its bearing goes round at the rate `Ω` of the horizon. Together `ε e^{−iφ}` fades as `e^{−(κ + iΩ)u}`, and the one complex number `κ + iΩ` gives back
     the horizon, `r₊ = 1/(2|κ + iΩ|)`, the mass and the spin (`RH.LateHorizon.last_light`, `seen`, `hole_from_light`, no hypothesis). Flashes scaled at the edge arrive as even ticks; at the hole with horizons `p` and `1`, scaled by `p`, the tick is `2p log p / tanh(½ log p)` (`even_ticks`, `prime_ticks`).
     The question is OpenAI's, who prove it for a hole that is forming. [Its page](https://latticedefect.github.io/unified-field-lean/lastlight.html).
   - **Time fixes heat.** A system in balance with its own motion at the temperature `1/β` is in the thermal state, and in no other, and there is one exactly when its partition function is finite (`RH.ThermalFlow.kms_iff`, for states with weights on the levels). The quantum lattice of gravity has one at every temperature, at each value of the coupling (`gravity_kms`). The gas of the
     primes, with the energies `log n`, has one only below the temperature 1, and there its partition function is `ζ(β)` (`primes_kms`).
   - **One clock for gravity and the primes.** In the time `log n` gravity's light cones narrow by `n`, and `log n` is the energy of the `n`th state of the gas of the primes: the `β`th powers of the narrowings add up to `ζ(β)`, for `β > 1` (`RH.LatticeWork.gas_is_cone`, `one_clock`).
   - **Steps of Emad Mostaque's CASCADE**, as theorems with no hypothesis. Among them: no finite number of contacts with warm bodies brings a finite system with no empty level to zero temperature (`RH.CascadeBoxes.third_law`, `never_cold`); the vacuum of a universe expanding at the rate `H`, seen in free fall, is warm at `H/2π` and at no other temperature, if the field's
     vacuum depends only on the distance between two moments, is analytic where a vacuum is, and grows without bound as the moments meet (`balanced_iff`; the shape of space gives the same number by itself, `RH.DeSitterHole.deSitter_temperature`); a free field on a sphere of any dimension, of any positive mass, looks the same in a mirror, which is what lets it become a quantum field in time, and a second mass makes a ghost of it (`sphere_positive`, `sphere_one_pole`); curvature at a point of space-time is twenty numbers, ten of them in empty space (`twenty`, `vacuum_ten`); what commutes with hypercharge in `SU(5)` is the gauge group of the Standard Model, its three factors divided by six
     elements (`commutes_iff`, `six`); and among the equations made of Lovelock's first two tensors, in three dimensions or more, only in four does empty space both carry waves and have a single form among the spaces of constant curvature (`only_four`, and `only_four_all` for responses of any order that never use a direction twice).
     And the past of one observer does not fix the future: flat space and a space with a gravitational wave on its way are the same in all of an observer's past, both solve Einstein's equations everywhere, and they part when the wave arrives (`one_observer`). In empty space the change of curvature in time is fixed by its changes in
     space (`evolution`). And there what one observer sees of the curvature at a point, its tides and its twists, is all of it (`tides`).
   - **One propagator.** Feynman's propagator on a line of points, the Green's function of the trees of the primes at `q = 1`, and the one-loop determinant of the twisted box are one resolvent (`RH.Propagator.line_green`, `tree_one_kernel`, `jacobi`). Turn its mass into an angle and it is the propagator in real time (`feynman_real_time`). On a network it has Ihara's determinant, and on the supersingular networks of the step at 2, at every odd prime level, every mode but the even one has the same mass, `½ log 2` for each step (`network_det`, `mode_mass_every_level`).
   - **A short life blurs an energy by at least half a quantum.** For a state whose amplitude is zero outside an interval of time of length `L`, the spread of its energy times `L` is at least `πħ = h/2`, and the lowest tone of the interval attains it (`RH.EnergyTime.half_quantum`, `half_quantum_sharp`).
   - **How far light gets in the first moments of a closed universe is set by a spinning hole.** Near the singularity a universe passes through eras, in each of which two of its three sides are nearly equal, and light runs round the third.
     Add up the angle it covers over the directions in which the universe can come in, against twice the rate at which the third side shrinks. For a deep era, with the third wall far away, that tends to `π / sinh |x|`, `x` the logarithm of the ratio of the two sides (`RH.LightTravel.era_average`). That is `π Ω/κ` of the Kerr hole
     whose horizons have the square of that ratio: how fast the hole turns, over how hot it is (`era_average_hole`). In the table's own distance its sine transform is `π² tanh(πr)`, the function that counts the modular table's waves (`mean_light_sine`). The
     table's classical light and its quantum notes give one function; why is not known.
   - There is no bound on that light: for every angle some closed vacuum universe with three different sides lets light cover more (`RH.LightTravel.exists_generic_far`). Whether in one such universe it covers infinitely much is Brehm's question, and open.
   - **Spin turns heat into time.** Light leaving a Kerr horizon runs along a spiral, and in complex time it comes back after one period, `4πr₊ (sin θ + i cos θ)` with `sin θ = a/M`: imaginary for a hole at rest, which is its temperature, and
     real at full spin, where the hole is cold (`RH.HoleComplexTime.kerr_complex_period`). In any number of planes of spin one imaginary step gives Boltzmann's factor, the rates of turning as chemical potentials (`one_shift_all_planes`).
   - **The shell where space is dragged at the speed of light remembers the gap between the horizons.** The curvature of Kerr's ergosurface, read off the metric, adds up to `4π √(1 − (a/M)²)`: `4π` times the difference of the two horizons over their
     sum, nothing at full spin. The horizon's own adds up to `4π` at every spin (`RH.QueensKerr.ergo_totalCurvature`, `horizon_totalCurvature`).
   - **Penrose's collapse of the wave function has a distance in it.** He proposes that a body in two places at once settles after `ħ/E`, `E` the gravitational energy of the difference. For bodies with a size, `E` is positive
     for any two different arrangements of masses, and `√E` obeys the triangle inequality, so the rate is the square of a distance (`RH.PenroseCollapse.energy_pos`, `energy_triangle`). A body no smaller than its Schwarzschild radius takes longer than `ħ/mc²`
     (`slower_than_compton`). That nature does this is his proposal, and not a theorem.
   - **A horizon is a viscous fluid.** Raychaudhuri's equation along it is the energy balance of a fluid with shear viscosity `1/16π` and bulk viscosity `−1/16π`, and no other numbers will do (`RH.HorizonFluid.horizon_fluid`, `viscosities_unique`; Damour). With the entropy a quarter of the area, `η/s = 1/4π`
     (`eta_over_s`).
- **Lattices that grow by one rule.**
   - **Scattering particles and the ladder from `E₈` to Leech.** The cluster algebra of the Grassmannian `Gr(3, 8)` is of type `E₈`: six mutations carry its seed to `E₈`'s diagram, with the lattice's 240 roots (`RH.GrassmannCluster.gr38_typeE8`, `gr38_lattice`).
     Six more particles always add the same piece, `E₈` and two hyperbolic planes, to the lattice read off the seed (`penta_split`, `ladder_step`). So `Gr(3, 14)` carries the lattice of an elliptic K3 surface (`frame_chi2`), and `Gr(3, 20)` the
     Leech lattice with four planes (`rung_chi3_leech`).
   - **At rank 32, no roots means one count.** Even unimodular lattices of rank 32 with no roots are far too many to list, and all have the same number of vectors of every length: 146,880 of the shortest (`RH.ThetaEveryRank.rootless32`).
   - **Eichler's link, for every spin and every norm.** Let the Hurwitz quaternions of norm `m` turn a particle of spin `n/2`, `n ≥ 1`, and add up the traces: the sum is 24 times the sum of the `m`-th coefficients of Hecke eigenforms of weight `n + 2` and level 2, one
     form for each state that the 24 units leave alone (`RH.EichlerLink.eichler_link`).
- **On OpenAI's strong Birch and Swinnerton-Dyer and their Cassels–Tate pairing**, both proved by OpenAI in Lean and stated here word for word, so
  every theorem below is proved; building their 11,978 modules here, every source on disk, is a deferred build step, not an open input.
   - The order of Ш is read off the `L`-function: the leading coefficient of `L(E, s)` at `s = 1`, times the torsion squared, over the period, the
     regulator and the Tamagawa numbers, none of which vanishes (`RH.StrongBSD.sha_eq`, `bsdQuotient_factors_ne_zero`); two curves with the same
     `L`-series have the same rank and the same quotient `Ω R |Ш| ∏ c_p / |T|²`, though not always the same Ш (`RH.StrongBSD.sha_from_lseries`).
   - The densities at the primes fix that quotient: their product has the leading coefficient `2 · Ω R |Ш| ∏ c_p / (|T|² G(1))` at the centre
     (`RH.StrongBSD.density_leading`, `leading_curveL`).
   - Ш is a double, `Ш ≅ M × M`, and its order a square `|e| · |m|`, the two sectors of a toric code, from the alternating perfect pairing
     (`RH.StrongBSD.sha_double`, `sha_card_eq_sq`, `sector_sizes`).
   - For every abelian variety `A` over every number field the order of `L(A, s)` at `s = 1` is the rank, and Ш is finite (`RH.NumberFieldBSD.rank_eq_order`, `sha_finite`, on OpenAI's theorem over number fields).
- **On OpenAI's release of 31 December.** Five theorems proved in OpenAI's Lean (`openai/math` at `a2bbc6fd79ca`), stated here word for word. What this tree adds is the joins.
   - **Cosmic censorship fails in vacuum.** For an open set of smooth, asymptotically flat data, gravity alone makes singularities where the curvature is unbounded, every event can be seen from infinity, and the space-time
     extends smoothly past the edge of what the data determine: weak and strong censorship fail together (`RH.VacuumCollapse.CosmicCensorship.CosmicCensorshipFails`; `RH.VacuumCensorship.weak_fails`, `strong_fails`). Joined here with
     no hypothesis: OpenAI's Ricci tensor and curvature scalar are this tree's (`ricci_eq`, `k_eq_kretschmann`), and Kerr's metric is vacuum in their language (`kerr_in_their_language`). The failure is not that of a hole spun too fast: there
     a ray of light lasts for ever and the curvature on it stays bounded, here a ray ends and the curvature on it does not (`two_failures`). A ray whose metric repeats like an echo has a finite length left, and its curvature is a power of that length times something that comes back at each echo (`RH.EchoRay.finite_length`, `curvature_is_periodic`).
   - **Simon's N-body problem is settled.** With two to five bodies almost every start moves for ever under Newton's gravity; with six or more, whatever their masses, a set of starts of positive volume flies apart to infinity in
     a finite time (`RH.ShrinkingPair.six_fly_off`, `simon_is_false`, `painleve`, `lasts_iff`). OpenAI's whole proof, 1,328 modules, is compiled here, so nothing in it is a hypothesis.
     Proved here for any number of bodies, with no hypothesis: every motion lasts for ever, ends in a collision or flies off to infinity (`every_start`); what pays for a flight is a pair that closes to zero (`pair_closes`), so a horizon stops it (`horizon_stops_it`).
   - **Navier–Stokes breaks down at every viscosity.** For every `ν > 0` some smooth, rapidly decaying, divergence-free flow on `ℝ³` has no smooth solution of bounded energy for all time, with no force applied
     (`RH.FluidBreakdown.breakdown_every_viscosity`), so Fefferman's statement (A) is false (`not_navierStokesA_openai`).
   - **The zeros of every unitary Hecke `L`-function in the strip are on the line**, over every number field, characters of infinite order included (`RH.HeckeLine.HeckeRiemannHypothesis`). At the trivial character it is the Riemann hypothesis for the
     field's zeta function, which the tree already has (`dedekind_line`).
   - **The `L`-functions of every smooth proper variety over a number field**, of pure dimension, the bad primes included: in degree `m` every zero with `Re s > m/2` is on `Re s = (m + 1)/2` (`RH.VarietyZeros.variety_zeros`). OpenAI's Hasse–Weil theorem
     puts the zeros of the completed function there (`RH.VarietyZeros.Challenges.Hasse.HasseWeil`); proved here, that nothing is lost in passing to `L` itself.
- **Classical theorems in the kernel, number theory.**
   - **Two-point Chowla over `𝔽_q[t]` in every degree.** For odd `q ≥ 256n²`, `n ≥ 2` and every shift `h ≠ 0` of degree below `n`, `|Σ μ(f) μ(f + h)| ≤ 32n(⌊√q⌋ + 1)q^{n−1} + 24n²q^{n−1}` over the monic `f` of degree `n` (`RH.ChowlaAll.chowla_two_point`): Carmon and Rudnick's theorem with other constants. Over `ℤ` it stays open.
   - **When a Frobenius angle is a rational multiple of `π`.** For an elliptic curve over `𝔽_p`, `p ≥ 5`, exactly when the curve is supersingular (`RH.LightVortex.prime_torus`, `curve_return`). For Ramanujan's `Δ`, with Deligne's bound, no angle is one exactly if Lehmer's conjecture holds (`lehmer_iff_never_closes`).
   - **An elliptic curve of prime conductor as one eigenvector at every prime.** Let `dim S₂(Γ₀(p)) = 1`, as at `p = 11, 17, 19`, and let `E/ℚ` have conductor `p`. One vector of sum zero on the supersingular points in characteristic `p` is an eigenvector of the Hecke step at every prime `ℓ ≠ p`, with eigenvalue
     `ℓ + 1 − #E(𝔽_ℓ)` (`RH.CurveFluid.curve_speeds`, `speeds_eleven`, `speeds_seventeen`, `speeds_nineteen`), from Jacquet–Langlands on these networks and OpenAI's modularity. In the kinetic model on the network, with these speeds, the viscosity at `ℓ` is a constant times `(ℓ + 1)/#E(𝔽_ℓ)` (`curve_fluid`).
   - **The rank from the point counts.** For every `E/ℚ` the numbers `(ℓ + 1 − #E(𝔽_ℓ))/√ℓ`, at all but finitely many primes of good reduction, are densities whose continued excess has residue `−rank E(ℚ)` at `s = 1` (`RH.CurveFluid.rank_of_counts`, on OpenAI's `weakBSD`).
   - **The coin of the critical line pays every flip it owes.** On the line Riemann's completed function is a real number, zero exactly at the zeros of `ζ` there (`RH.CoinDoor.coin_eq`, `coin_eq_zero_iff`). The Riemann hypothesis is the statement that up to every height it has as many zeros as the whole strip (`rh_iff_coin_pays`), and with the proved hypothesis it has
     (`RH.CoinPays.coin_pays`). The bound on `ζ`'s Hecke step at any one prime says the same (`RH.CoinLatch.coin_pays_iff_ramanujanAt`). That every zero is a change of sign is open. [Toss it](https://latticedefect.github.io/unified-field-lean/coin.html).
   - **Birch and Swinnerton-Dyer's product at the centre.** If `∏_{p ≤ x} N_p/p` grows like `C (log x)^r`, then `r` is the rank, for every elliptic curve over ℚ (`RH.DeepCentre.deepRHCentre_exponent`, Goldfeld's theorem, no hypothesis). That it does grow so is Kuo and Murty's condition, given the prime number theorem for the symmetric square (`deepRHCentre_iff`).
     Under it, the truncated explicit formula with its error, for every such curve (`explicitFormula_curve`).
   - **Lehmer's conjecture is that no universe of `Δ` is flat.** At each prime Ramanujan's `Δ` is a universe of Boyle and Turok's kind that never turns back, strictly (`RH.DeltaUniverse.K_sq_lt_four`, `delta_twisted`), and `τ(p) = 0` would make it flat (`lehmer_iff_never_flat`). Below `3.96 × 10¹⁴` none is (`never_flat_below`).
   - **An Euler factor is the field of one charge.** On the three-sphere, a prime's factor is the field of a charge at one point, felt at the class of Frobenius (`RH.SphereWaves.euler_charge`, `charge_harmonic`); the functional equation is the inversion in the sphere (`kelvin`), and the poles on the critical line are the times at which light from that point arrives (`pole_is_arrival`).
   - **The shtuka moves between two balanced lattices.** Both ends of every modification of `E₈` and its powers are semistable, of the same slope `−½ log 2` (`RH.MeetIntegers.Semistable.rungAll_semistable`).
   - **The twelve matter tones of 167 have no formula in roots**: the Galois group of their polynomial is the whole of `S₁₂` (`RH.DedekindGalois.Qb.galois_S12`).
   - **Deep RH, a proof with one cited input: Conrad's condition** `ψ₀(x, χ) = o(√x log x)`. Given it, the Euler products of every Dirichlet character but the trivial one converge at every point of the critical line (`RH.DeepLine.CharJoin.deepRHChar_iff`); everything else in the proof is in Lean with no hypothesis, and the condition is exactly what is needed.
     For a primitive character it does not mention the height, so one point decides the whole line: where `L ≠ 0`, the product converges at one such point only if it converges at all of them (`RH.DeepLine.DeepEquiv.sharpEuler_iff_psiLittleO_primitive`). Averaged over `[x, 2x]`, the log of the product converges at each such point with no input (`RH.DeepLine.EulerLog.avgEulerLog_tendsto_primitive`).
     And the condition itself holds for almost every `x`. For every primitive Dirichlet character `χ` and every `ε > 0`, the `x` at which `|ψ₀(x, χ)| > ε √x log x` have finite logarithmic measure (`RH.DeepLine.AlmostDeep.deepRH_almost_every_primitive`, no hypothesis). That there are none from some `x` on is what the
     convergence of the Euler products on the critical line comes to, for all these characters at once (`RH.DeepLine.DeepEquiv.deepRH_iff`), and it is open. On the way, a truncated explicit formula with its error (`explicitFormulaQuarter`).
     At a zero on the line the products converge too, to `0` (`eulerProd_converges_at_zero`). The condition would follow from one bound: that the `2k`-th moments of `ψ₀(χ, u)/√u` over `[X, X²]` grow no faster than a bell curve's at `k = ⌊log X⌋`. From it the products converge on the whole line (`RH.DeepLine.CharJoin.deepRHChar_of_subGaussian`). At `k = 1` it is proved (`moment_one_le`); at `log X` it is open.
     [In the gas's words](https://latticedefect.github.io/unified-field-lean/primongas.html#line-s).
   - **The counts of one short step give every zero.** On the line of the primes take a smooth step that lasts a time `a`, as short as you like, and count what the line returns after exactly `n` of them, the place at infinity included. The count is `μⁿ + νⁿ − Σ_ρ m_ρ Â(ρ)ⁿ`, the shape of a point count on a curve over `𝔽_{qⁿ}`
     (`RH.ShortCounts.count_law`). For a well chosen step the counts from `n = 2` on determine every `Â(ρ)` with the multiplicity of `ρ` (`short_counts`, no hypothesis), though the first `log 2/a` of them see no prime (`before_the_first_prime`). The statement is OpenAI's, for their curve. [Its page](https://latticedefect.github.io/unified-field-lean/shortsteps.html).
   - **One space for the primes and the zeros.** Complete the test functions of the line of `ℤ` for Weil's form: the form is a squared length, the translation of the line is a unitary flow on the space, and its eigenvalues are exactly the zeros of `ζ`. The same length is a sum over the zeros, each with
     its multiplicity, and a sum over the returns of the line to the loops of the primes, with the poles and the infinite place (`RH.MeetIntegers.one_space_both`, `eigen_iff`, `geometric_side`). The space is built with the proved Riemann hypothesis; it does not prove it again. It is a quaternionic space: an operator `J` with `J² = −1` commutes with the flow and carries an eigenvector at the height `γ` to one at `−γ`, as the functional equation pairs the zeros, and the sign is `−1` because no zero is real
     (`RH.MeetIntegers.Quaternion.quat_quat`, `quat_turn`, `quat_eigen`).
     Every other Dirichlet `L`-function has such a space: its zeros are exactly the eigenvalues of a unitary flow, and a mirror takes the space of `χ` to that of `χ̄`, and the zero at `l` to the one at `−l` (`RH.MeetIntegers.DirichletZeros.eigen_iff`, `conjc_eigen`). All the characters of one level fit in one space, where the numbers prime to the level tell the characters apart and time tells the zeros apart (`RH.MeetIntegers.LevelSpace.joint_eigen_iff`).
     The time of that flow is an arithmetic degree: on the loop of a prime `p` the point at time `t` has Arakelov degree `−t`, up to whole turns of `log p`, and a shtuka's two lattices share one whose degree is lower by one turn for each leg (`RH.MeetIntegers.ArakelovTime.degree_is_time`, `rung_degree`, no hypothesis). constantterm/gln measure the
     loops of their flow the same way: on the line, their length of a loop is this period, `log p` (`RH.MeetIntegers.GLnFlow.hasLength_point_iff`).
     The degree adds up with nothing lost: for two sublattices of finite index, the degrees of their sum and their intersection have the same total as their own (`RH.MeetIntegers.HNLattice.arDeg_sup_add_inf`), so these sublattices form a Harder–Narasimhan lattice in gln's sense (`fullSubHN`).
     Riemann–Roch for the integers can be read along the flow: count the points of a comb of spacing `e^t` with a Gaussian weight, and those of the comb of spacing `e^{−t}`, and the logarithms of the two counts differ by exactly `t`, at every time (`RH.MeetIntegers.ArakelovDegrees.rr_flow`).
     A point of the flow is a set of primes: with none it is a line, with one a loop, and with two or more it comes back as near as you like and never closes (`free_iff`, `loop_iff`, `dense_iff`).
     And the tones of the modular surface are the eigenvalues of one self-adjoint operator, moved and halved, `−¼ + it/2` (`RH.GLnRoots.surface_isEigen_iff_operator`, no hypothesis).
   - **Fifteen curves and fourteen modular forms have the same tones, at every prime.** The steps at the primes join the fifteen supersingular curves in characteristic 167 into networks. Fourteen patterns on the curves keep their shape under every one of these steps, and each
     is one cusp form of weight 2 and level 167: at every prime `q ≠ 167` the pattern and the form have the same number (`RH.JL167.jl167_joint`). So the characteristic polynomial of Hecke's operator `T_q` on the forms, times `X − (q + 1)`, is that of the step at `q`
     (`jl167_every_prime`, no hypothesis). Agreement at each prime by itself does not say that the partners are the same at every prime; the proof settles it with the mixtures `T_q + k T₂`, for every whole `k`. At 2 the polynomial is `X² + X − 1` times one of degree 12 (`jl167_charpoly_explicit`). [Its page](https://latticedefect.github.io/unified-field-lean/jl167.html).
     At every level `Lp`, `p` a prime not dividing `L`, each real tone of the corresponding network, the even one aside, is a tone of the forms of that level (`RH.JLEveryLevel.jl_every_level_real`, no hypothesis); how often each occurs is not said.
   - **The golden form at 167 has a partner of weight 3/2**, in the thesis's table of its first thousand coefficients, whole numbers of `ℤ[φ]`. On that table Lean checks Hecke's relations at 3, 5, 7, 11 and 13, with the golden form's own eigenvalues, and that the coefficient of `n` is zero whenever `−n` is not a square mod 167
     (`RH.ThesisCh7.Kohnen.hecke_3`, `inert_zero`, `golden_values_conj`). The golden patterns on the fifteen curves are exactly those that Frobenius turns over, and at those five primes they and this form have one set of Hecke coefficients (`H167.h167`). One sign of the printed chapter is corrected: `c(67) = −φ²` (`c67_correction`).
   - **The golden ratio leaves no remainder at 167.** Divide each level's polynomial by `X² + X − 1`. At 167 nothing is left. At 197, 263 and 349 there remain `−93X + 59`, `−392X − 419` and `−59456X + 36688` (`RH.ThesisCh7.Spectral.golden_remainders`).
   - **Seven networks in one table.** At seven prime levels from 23 to 349 the characteristic polynomial of the step at 2, its determinant and the signs of all its eigenvalues are in Lean. At 167 it is `(T − 3)(T² + T − 1)` times one of degree 12, eight tones up and seven down (`RH.ThesisCh4.CharPoly.charpoly_eq`, `Signatures.krein_ladder`).
   - **The links of the network ring as well.** Of the patterns on the 42 links of the step at 2, 29 come from the curves at their ends. Thirteen are new, and add up to nothing at every curve: six currents, which change sign when a link is walked the other way, and seven tensions, which do not (`RH.EdgeModes.net167_split`). For any connected
     network that is not bipartite the counts follow from its numbers of curves, links and self-reversed loops (`RH.EdgeModes.EdgeData.flip_split`, no hypothesis), and every supersingular network is such a network, at every prime level and every step: Ramanujan's bound leaves room for nothing else (`ss_connected`, `ss_nonBipartite`, `split_every_level`). The links are the supersingular points of the modular curve `X₀(ℓ)`, turning one round is the Fricke involution, and at every pair of primes the two signs on the new patterns differ by one less than the number of links it leaves alone (`fricke_split`). The new modular forms of level `334 = 2 · 167` are thirteen too (`RH.JLEveryLevel.split_334`), and in Sage their Atkin–Lehner signs are seven and six. That the patterns are those
     forms, one by one, is not proved. [Watch them](https://latticedefect.github.io/unified-field-lean/jl167.html#link-s).
   - **One prime decides.** On the supersingular network of any prime level, take a common state of the steps at two primes. If it obeys Ramanujan's bound at one it obeys it at the other, and if not it has the vacuum's value, `ℓ + 1`, at both (`RH.OnePrimeDecides.every_level`, no hypothesis). For the lattice of Yang and Mills at weak coupling
     nothing like this is known: there, "nothing in between" is what the mass gap says.
   - **The mass of a network is a twelfth of one turn.** The supersingular curves at `p`, each weighed by one over its symmetries (`±1` counted once), add up to Eichler's mass, `(p − 1)/12 = (1/12) ∫₀^{log p} e^s ds`: one trip round the loop of the prime, with `1/12 = −ζ(−1)` (`RH.DatedLeg.mass_is_a_turn`, `mass_is_zeta_turn`).
   - **Every tone of a network is a universe.** Boyle and Turok's universe grows by the rule `a'² = a⁴ − K a² + 1`, and the right side is the characteristic polynomial of the two-by-two matrix that carries a wave one step along a network. So a tone `λ` of the step at 2 is the universe with `K = λ/√2`. At every odd prime level, Ramanujan's bound says that every tone but the even one
     is a universe that never turns back (off the edge `K² = 4`), and the even tone is one that collapses again (`RH.Propagator.potential_det`, `modes_are_twisted_universes`, `photon_recollapses`, no hypothesis). The half-width `½ log q` plays two parts: it is how fast the even tone boosts, and the mass of every tone inside the bound (`rapidity_is_mass`). [Play them](https://latticedefect.github.io/unified-field-lean/jl167.html#uni-s).
   - **Two waves with the same loudness are one wave.** Two odd waves of the billiard with the same `|a_p|` at almost every prime are multiples of each other (`RH.DistinctWaves.apart_of_not_proportional`).
   - **The primes of `ℚ(√−7)` fill SU(3).** Through Loeffler's form of weight (3, 3) their eigenvalues are spread like those of a random matrix of SU(3), and with Wilson's weight they sample its plaquette at every coupling (`RH.SU3Form.loeffler_image`, `loeffler_wilson`).
   - **The modular group, made commutative, is a clock of twelve hours**, `ℤ/12`, read by the character of `η²` (`RH.ThesisCh6.EtaCharacter.abelianization_SL2Z`).
   - **`α⁻¹` from the network at 167.** `β = 137 + Tr[B(β − B)⁻¹]`, with `B` the step at 2, has one solution above 3, `137.0318670267…`, an algebraic integer of degree exactly 16 (`RH.ThesisCh6.Open.geometry_fixed_point`, `Degree16.geometry_degree`); the other fifteen roots are held one in each gap of the spectrum (`InterlaceAlpha.alpha_interlace`). With the thesis's table of corners the
     fixed point is `137.0359990839999978500…` (`RH.AlphaNetwork.alpha_from_network`), and with `δ` from matter's sea `137.0359991494…` (`RH.OneLagrangian.light_between`). Which invariant sits at which corner is open.
   - **At 167 the network bends the other way as the step grows.** Ollivier's curvature measures whether neighbours have closer neighbours. On the tree's tables at 167 its mean over the edges is `−10/57`, `−1/32`, `−1/45` for the steps at 2, 3 and 5, and `+1/6` for the step at 7, each exact
     (`RH.ThesisCh7.Ollivier.means`).
   - Ramanujan's and Kolberg's congruences for `τ`, from Ramanujan's differential equations; with them Lehmer's `τ(p) ≠ 0` at every prime outside three
     residue classes modulo `151653648384000`, and at every prime below `3.96 × 10¹⁴`, with no value of `τ` computed (`RH.LehmerClasses.tauZ_kolberg_mod`,
     `tau_ne_zero_of_not_inResidualClasses16384`, `lehmer_lt_396156469247999`).
   - The smoothed prime number theorem that constantterm/gln's flow rests on, left unproved in their file, is proved here from this tree's Riemann hypothesis: seen from far along the line of `log p`, the primes weighted by `log p / p` look like a smooth line (`RH.MeetIntegers.GLnPrimes.primeNumbers`).
   - Braids of three strands, with the full twist forgotten, are the modular group: the kernel of `B₃ → PSL₂(ℤ)` is the centre of `B₃` (`RH.ThesisCh7.BraidKernel.kernel_iff_centre`, `centre_iff`).
   - A real number is a whole number exactly when every antisymmetric power of that many copies has a size that is not negative. The golden ratio fails at the third (`RH.WholeCounts.whole_iff`, `phi_three`), so, by Deligne's theorem on such categories, it cannot count copies of anything that is exchanged by permutations.
   - Mertens' second and third theorems, with the constant `γ` (`RH.MertensProd.mertens_second`, `mertens_log`).
   - Weil's point count `#E(𝔽_{pⁿ}) = pⁿ + 1 − αⁿ − βⁿ` for every `n`, with no bound of Hasse's assumed (`RH.CurveZeta.count_eq`); Jacobi's count of the
     sums of four squares, through the Hurwitz order (`RH.DLadder.Four.jacobi_four_squares`).
   - Deuring's count of elliptic curves over `𝔽_p` by trace, `(p − 1)/2 · H(4p − t²)` models of trace `t`, and the Kronecker–Hurwitz relation
     `Σ H(4p − t²) = 2p`, at every prime `p ≥ 5`; from counting curves alone, the Eichler–Selberg relations in weights 4 and 6; and
     Eichler–Selberg for `τ` at every prime, from the periods of `Δ`, with `τ`'s first floor, the `Sym¹⁰` Lefschetz sum over the curves over `𝔽_p`,
     equal to `(p − 1)(−1 − τ(p))` at every `p ≥ 5` (`RH.DeuringCount.deuringCount_proved`, `khPrime`, `classRelation_two_proved`,
     `classRelation_four_proved`, `RH.EichlerSelberg.eichlerSelberg12`, `RH.EichlerSelberg.towerOne`).
   - **Frobenius is one object, however it is measured.** For an elliptic curve over `𝔽_p` the trace from degrees, the trace on the `ℓ`-adic Tate module and the count of points are one number, `a_p` (`RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius`,
     `trace_frobenius_tateModule`); and over every finite field the Frobenius roots on `H¹`, in AxiomMath's Weil conjectures, are those of `x² − ax + q` from the point count (`RH.WeilModel.weil_H1_curveRoots`).
   - The supersingular curves over `𝔽_{pⁿ}`, `n` even and `p ≥ 5`: every supersingular `j` is already there, and the trace satisfies `a² = 0`, `q` or `4q` (`RH.SupersingularQ.card_ssJ_of_even`, `trace_sq_of_even`).
   - Weil's explicit formula on windows for the `L`-functions of real primitive characters, and with GRH proved, Weil's positivity at every level for `ℚ(i)`, `ℚ(√−3)` and the golden field `ℚ(√5)`
     (`RH.FieldWeilLevels.explicit_formula_chi`, `pfLevelK`, `pfLevelE`, `pfLevelG`).
   - `τ` counts on the Leech lattice's pieces: at every odd `n`, `τ(n) ≡ σ₁₁(n) − 600 C(n) mod 2¹¹`, where `C(n)` counts the vectors of `ℤ²⁴` of norm `4n` that are odd and positive on eight fixed places and even elsewhere
     (`RH.ShellTwoAdic.tau_octad_mod2048`).
   - The two classes in Tunnell's count for congruent numbers differ by a Hecke eigenvector at every odd prime up to 17, with nothing assumed (`RH.TwoClassGenus.genusHeckeEigen_le_seventeen`).
   - Steiner's and Simons's theorems: no Collatz loop with one or two runs of odd steps (`RH.Collatz.steiner`, `RH.Collatz.tworun_simons`); a cycle with
     `r` runs has fewer than `(8·10¹³ · 3^r (r + 1))²` steps (`RH.Collatz.runs_cycle_bound`); the Collatz steps are Lorentz boosts of Penrose's sky
     sharing the light ray of the cusp (`RH.CollatzWindow.evenLorentz_sky`, `oddLorentz_sky`); and the
     kernel checks that every number up to a million reaches 1, so no nontrivial cycle has fewer than 2966 odd steps (`RH.CollatzWindow.verified_million`,
     `cycles_million`).
   - Ghys's theorem for the cosmological billiard: a closed orbit, as a knot in the three-sphere, links the trefoil by the alternating sum of its eras'
     lengths, the Rademacher function of its matrix (`RH.GhysLink.ghys`, `RH.DedekindSum.ghys_dedekind`). Along the same orbit, a cycle of a universe's bounces, the discriminant `Δ` goes round zero by that number: the
     epochs of the eras, added and subtracted in turn (`RH.EraKnot.era_knot`).
   - An explicit lower bound for a linear form in two logarithms: `|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)` with `L = max(41, ⌈log max(b₁, b₂)⌉)`, for
     all `b₁, b₂ ≥ 1`, by Laurent's interpolation determinants (`RH.TwoLogs.twoLog_lower`).
   - The Collatz conjecture is exactly two statements: no cycle but `1 → 2 → 1`, and no divergent orbit (`RH.Collatz.collatz_iff`). Every cycle of `K`
     steps, `m` of them odd, other than `1 → 2 → 1` gone round once, has `2^K − 3^m ≥ 7` (`RH.CollatzTable.nontrivial_cycle_gap_ge_seven`).
     The sum `3^m + (2^K − 3^m) = 2^K` that a cycle would carry gives an elliptic curve, one of the epochs of the closed universe, and its Euler factor is known at every prime where it is bad: for `K ≥ 5` a handle at 2, and the sign `(−1/ℓ)` at each odd prime `ℓ` of the gap
     (`RH.SpinningTop.collatz_two`, `collatz_gap`, `collatz_three`). It rules out no cycle.
   - Deuring's criterion for the discriminants `−7` and `−28`, in both directions: over an algebraically closed field of characteristic `p ≠ 2, 7`, an
     elliptic curve with `j = −3375` or `j = 16581375` has no point of order `p` exactly when `−7` is not a square mod `p`
     (`RH.OggShtuka.deuring_criterion_neg3375`, `deuring_criterion_16581375`).
   - For every prime `p ≡ 7 mod 8`, an even unimodular lattice of rank `p + 1`, from the extended quadratic residue code
     (`RH.PrimeLadder.qr_evenUnimodular`).
   - How far the shells of `E₈` are from round is Ramanujan's `τ`. For every orthogonal projection of `ℝ⁸`, take each vector's squared length kept, less
     that lost, over the whole. Its mean fourth power on shell `n` differs from the sphere's by `τ(n)/(n⁴σ₃(n))` times the same difference on the 240
     roots; in the sixth power the coefficients of `ΔE₄` join it, and in the eighth those of `ΔE₆` and `ΔE₈` too (`RH.DimensionVelocity.mean_departure`,
     `mean_six`, `mean_eight`). For `n ≥ 1`, shell `n` is a spherical 11-design exactly when `τ(n) = 0` (`e8Shell_isDesign_eleven_iff`).
   - The 196560 shortest vectors of the Leech lattice are a spherical 11-design and not a 12-design (`RH.LeechDesigns.minQ_isDesign_iff`). On the shell
     `|v|² = 2m` the sums of `(a · v)¹²`, `a` isotropic, all vanish exactly when the coefficient of `q^m` in `Δ²` is zero (`isIsoDesign_twelve_iff`), and it
     is odd at every `m = 2k²` with `k` odd (`odd_d2Z_iff`).
   - The linear-programming bound for energy (Cohn and Kumar): if `𝓕f ≥ 0` and `Re f(x) ≤ p(|x|)` off `0`, every periodic configuration of density `ρ` in `ℝ^d`
     has energy per point at least `ρ 𝓕f(0) − f(0)` for the potential `p` (`RH.EnergyLP.energy_ge`).
   - The Klein quartic `x³y + y³z + z³x = 0` has `p + 1` points over `𝔽_p` at every prime `p ≢ 1 mod 7`, and `p + 1 + 3s` with `4p = s² + 7b²` at every
     prime `p ≡ 1 mod 7` (`RH.KleinCount.kleinCount_of_not_one`, `kleinCount_jacobi`).
   - A regular pentagon cut into four congruent connected parts: one part, the same turned by 144°, reflected, and both
     (`RH.PentagonFour.pentagon_four_connected`). The part is a union of 493 convex polygons, in 171 regions that meet only at points. The cut is this
     project's; that these motions cut the pentagon into four is dtq1997's, and a connected cut was found first at github.com/cat-state/pent.
   - Von Koch's theorem for every curve over `𝔽_q`: the least common multiple of the effective divisors of degree at most `n` has degree
     `Σ_{m ≤ n} (q^m + 1) + O(q^{n/2})` (`RH.FFAllCurves.lcmDegPlaces_bound`).
   - The gap of the step at `ℓ` on the supersingular networks is at least `(√ℓ − 1)²` at every prime level, and that is its greatest lower bound over all levels
     (`RH.ThesisCh9.gap_floor_isGLB`).
   - One eigenform for all primes: the supersingular networks' steps at any two primes `ℓ, ℓ' ≠ p` commute, at every prime level `p`; and when `X₀(p)`
     has genus at least one there is one vector of sum zero that is an eigenvector of all of them. Its eigenvalues `c_ℓ` are algebraic integers in one
     number field, real with `c_ℓ² ≤ 4ℓ`, so every zero of `1 − c_ℓ ℓ^{−s} + ℓ^{1−2s}` is on `Re s = ½` (`RH.BrandtCommute.ss_hecke_comm_every_level`,
     `eigenform_every_level`, `local_rh_every_level`). On Anthropic's Fermat library.
   - The icosians, the ring made by the 120 units of the 600-cell, have `120 σ_K(ν)` elements of reduced norm `ν` at every totally positive `ν` of `ℤ[φ]`, with
     `σ_K(ν) = ∏ (1 + N𝔭 + ⋯ + N𝔭^e)` over the prime ideals of `(ν)` in `K = ℚ(√5)`: `120 (Nπ + 1)` at a prime `π`. So every shell of `E₈` is a sum of golden divisor
     sums, `2σ₃(n) = Σ σ_K(n + bφ)` over the totally positive `n + bφ` (`RH.GoldenLadder.count_tp`, `e8_shell_golden`, `RH.IcosianPrimes.every_prime`). On the shell of
     squared length `2F_{2m}`, `m ≥ 1`, the vectors whose Galois conjugate, as an icosian, has squared length below `1/φ` are counted too: 17,280 at `m = 5`
     (`odd_rung_all`, `even_rung_all`). Over the ideals of `K` the counts have the Dirichlet series `120 ζ_K(s) ζ_K(s − 1)` (`lseries_icosian_ideals`).
   - The zeta function of `ℚ(√5)` at 2 is `2π⁴/(75√5)`, and `L(2, χ₅) = 4π²/(25√5)` (`RH.GoldenLadder.dedekindZeta_two`, `LFunction_chi5_two`). Over the ideals of
     norm at most `X` the golden divisor sums add up to `(2π⁴ log φ/375) X²` asymptotically (`tendsto_sigma_partial`).
   - `E₈`'s Coxeter element, which has order 30, is `x ↦ ζ x ω` on the icosians after a change of simple roots: a fifth turn `ζ` on the left and the Hurwitz sixth
     turn `ω` on the right (`RH.TwinLink.coxeter_is_turn`, `coxeter_thirty`). Every one of the twelve icosians that turn by 72° is such a `ζ` (`twelve_frames`), and
     every exponent of `E₈`, the `m < 30` prime to 30, is 1 or a prime (`exponents_prime`).
   - Cohn's theorem of 1964: the only square Fibonacci numbers are 0, 1 and 144, at every index; the only square Lucas numbers are 1 and 4
     (`RH.FibSquares.fib_isSquare_iff`, `lucas_isSquare_iff`).
   - The supersingular network at a prime `p` has one node exactly when it has no wave, exactly when `p − 1` divides 12, exactly at `p = 2, 3, 5, 7, 13`; the first wave is at 11 (`RH.RootTriangle.one_node_tfae`, `first_wave`).
     At `2, 3, 5` the lattice `E₈` has a turn of that order, a power of its Coxeter element, that fixes no vector but 0 (`e8_cyclotomic`, `e8_fixes_nothing`).
     The same five primes are the prime Coxeter numbers of the Niemeier lattices, the even unimodular lattices of rank 24 (`prime_coxeter`, `niemeier_silent`).
     And the five quaternion orders at these primes have 24, 12, 6, 4 and 2 units, `24/(p − 1)` each time (`units_five`, `units_thirteen`, `all_turns`), which is also the number of blocks in the lattice.
   - Deuring at those five primes: the quaternion orders are the endomorphism rings of supersingular curves, at 5, 7 and 13 of the one curve there is, and the units are its endomorphisms of norm 1 (`RH.RootTriangle.deuring_five`, `deuring_seven`,
     `deuring_thirteen`). Wherever the golden ratio lies in `𝔽_p`, `p ≠ 5`, the network has a wave (`golden_has_wave`).
   - In characteristic 2 and 3 every supersingular curve has `j = 0`, with the Hurwitz order as its endomorphism ring at 2, and twelve endomorphisms of norm 1 at 3 (`RH.RootTriangle.ss_j_zero_two`, `deuring_two_j`, `deuring_three_j`).
   - The 240 of the Casimir force's `π²/240` is `2/ζ(−3)`, the number of roots of `E₈`, and the largest number dividing `p⁴ − 1` for every prime `p` other than 2, 3, 5 (`RH.RootTriangle.casimir_is_zeta`, `casimir_is_e8`, `casimir_is_two_three_five`). The force itself is not derived.
   - Lehmer's number `1.17628…` is the Mahler measure of Lehmer's polynomial, whose other roots are its inverse and points of the unit circle, and it is the Mahler measure of the Coxeter element of `E₁₀` (`RH.LehmerMahler.mahler_lehmer`, `lehmer_roots`,
     `coxStar_mahler`, `lehmerNumber_bounds`). That no smaller measure above 1 exists is Lehmer's question, and open here.
   - A Collatz cycle of `K` steps, `m` of them odd, is a closed orbit of the billiard, and as a knot it links the trefoil `2m − K` times (`RH.CollatzKnot.collatz_cycle_link`, `collatz_cycle_ghys`).
   - Weil's bound for cubic sums in characteristic 2: `(Σ_x χ(f(x)))² ≤ 4q` over `𝔽_q`, `q = 2ⁿ`, for every cubic `f` (`RH.WeilSums.cubic_sum_sq_le`).
   - The Hamming, binary Golay and ternary Golay codes and the tetracode are perfect (`RH.AmplituhedronCodes.ham7_perfect`, `golay23_perfect`, `RH.PerfectCodes.golay11_perfect`, `tetracode_perfect`); the toric code is a stabilizer code with two logical qubits
     (`RH.SymplecticCodes.toric_two_logical`).
   - **Every symmetric power of a universe's wave is one wave.** For every odd wave of the billiard and every `m` there is one cusp form on `GL_{m+1}` over `ℚ`, unramified at every prime, with the roots `e^{iθ_p(2k − m)}` made from the wave's own angle `θ_p` (`RH.WavePowers.wave_powers`, on constantterm/gln's theorems,
     named here and not built). What keeps it from splitting into smaller ones is a theorem on representations with no hypothesis (`sym_simple`).
     More than powers: take any number of odd waves, and anything at all that can be observed of their links. At every prime its value is the Hecke eigenvalue of one automorphic form with no bad prime (`RH.GLnGalois.waves_lift_trace`, on the same theorems).
     Two waves that are not multiples of each other also multiply to one: every power of the first times every power of the second is one cusp form, on `GL₄` for the waves themselves (`RH.WavePowers.wave_products`, `wave_times_wave`, on the same theorems). A wave times itself is not one.
   - On constantterm/gln's theorems: every symmetric power of an elliptic curve over a number field has an entire completed `L`-function with its functional equation and every zero on `Re s = ½` (`RH.GLnHasseWeil.curve_symPow_zeros`, for the curve's Galois
     representation with Hasse's bound); and the tones of the modular surface are eigenvalues of one unitary flow (`surface_isEigen_iff_flow`).
   - Hecke angles at different primes are independent: for distinct primes `pⱼ` and integers `tⱼ` with `tⱼ² ≤ 4pⱼ^{mⱼ}` and `pⱼ^{mⱼ} ∤ tⱼ²`, the angles
     `arccos(tⱼ/(2√(pⱼ^{mⱼ})))` and `π` are linearly independent over ℚ (`RH.PhaseIndependence.heckeAngles_linearIndependent`).
   - Twin primes in `𝔽_q[t]`, `q` odd: exactly `q(q − 2 + χ(−1))/4` monic quadratics `f` have `f` and `f + 1` both irreducible, `χ` the quadratic
     character of `𝔽_q` (`RH.TwinPrime.card_twin_quadratic`); and Pellet's formula, `μ(f) = (−1)^{deg f} χ(disc f)` for every monic `f`
     (`RH.TwinPrime.pellet`). Exact counts too for monic cubics, `q` prime to 6, and for monic quartics, `q ≡ 3 mod 4`
     (`RH.TwinPrime.CubicTorus.nine_card_twin_cubic_two`, `RH.TwinPrime.CubicChar.nine_card_twin_cubic_one`,
     `RH.TwinPrime.Quartic.sixteen_card_twin_quartic`).
   - `dim S_k(Γ₀(2)) = ⌊k/4⌋ − 1` for every even `k ≥ 4`; what does not come from level one has the dimension of the binary forms of degree `k − 2`
     fixed by the 24 Hurwitz units (`RH.EichlerNew.dimGammaZeroTwo`, `finrank_eq_new_add_old`).
   - `|Aut(E₈ ⊕ E₈)| = 2 · 696729600²` and `|Aut(D₁₆⁺)| = 2¹⁵ · 16!` (`RH.WittRoots.autE8E8`, `autD16`).
   - The zeros of `ζ` as a level set of the Leech lattice: in `0 < Re s < 1` the ratio of the lattice's Epstein zeta function to `L(s, Δ)` equals
     `−65520/691` only on `Re s = ½`; for the Barnes–Wall lattice of rank 32 and `L(s, E₄Δ)` the value is `−16320/3617`
     (`RH.SixteenEuler.leechLockOnLine`, `bwLockOnLine`).
   - **Prime pairs at almost every gap, with the Hardy–Littlewood constant.** `Σ_{h ≤ x} (Σ_{n ≤ x − h} Λ(n)Λ(n + h) − 𝔖(h)(x − h))² ≤ C x^{11/4} log¹⁶ x`, from the proved Riemann hypothesis for Dirichlet `L`-functions, so all but `C x^{3/4} log¹⁶ x` of the even
     `h ≤ x/2` are differences of two primes up to `x` (`RH.AlmostEveryGap.almost_every_gap`, `prime_pairs_almost_every_gap`).
   - **Selberg's `λ ≥ ¼` at every level and character**, for every Maass cusp form of weight 0 on `Γ₀(N)`, on constantterm/gln's theorem (`RH.GLnGalois.Congruence.selberg_quarter`).
   - **Prime tuples over `𝔽_q[t]` in every characteristic** (Bary-Soroker): the count `qⁿ/nᵐ` with a square-root error, from degree 2 for odd `q` and from degree 3 for even `q` (`RH.PrimeTuples.prime_tuples_odd`, `prime_tuples_char_two`). And infinitely many twin primes `f`, `f + c` over every
     `𝔽_q[t]` with `q ≥ 7`, for every constant `c` (`RH.TwinFq.twinPrimeStatementFq`).
   - **Spanning trees of the supersingular isogeny networks.** At every prime level `p` and prime `ℓ ≠ p` the network of the `h` classes has between `(√ℓ − 1)^{2(h−1)}` and `(√ℓ + 1)^{2(h−1)}` of them, summed over their roots (`RH.HoleNetwork.trees_every_level`), and the numerator of its mass divides
     their number (`RH.NetworkTrees.trees_every_level`), on Kirchhoff's theorem (`matrix_tree`).
   - **No Landau–Siegel zero:** one `c > 0` with `(1 − β) log q ≥ c` for every real zero `β` of every real primitive character mod `q`, in the words of OpenAI's statement (`RH.ChallengeJoins.exists_absolute_real_zero_gap`).
- **Classical theorems in the kernel, physics.**
   - **For any finite set of primes, a vacuum black hole whose horizon turns at their logarithms.** For distinct primes `p₁, …, pₙ` there is a Myers–Perry metric in `2n + 2` dimensions, a solution of Einstein's vacuum equations, whose `n` horizon angular velocities are `κ log pᵢ`, and whose horizon flow is dense in the torus
     of its angles, returning near every point at arbitrarily late times (`RH.LightVortex.height_spacetime`, no hypothesis). It rests on Kronecker's and Weyl's theorems for any number of rates, proved here (`visits`, `time_mean`).
   - **Light of one hand on the three-sphere is a steady fluid flow.** A mode of light with `curl V = ±nV` solves the Navier–Stokes equations on the three-sphere for all time, with amplitude `e^{−ν(n² − κ)t}` (`RH.LightVortex.hand_steady`, `light_flow`); two modes of opposite hand and the same frequency need not be steady (`hands_push`).
   - **In `E₈`'s coupling the charged leptons have the masses of the down quarks, and measurement says otherwise.** One root of `SO(10)` takes the anti-down quark to the electron and leaves the neutral Higgs fields of the 27 alone. So for all their values the two mass matrices are transposes of each other up to signs, and the six
     charged leptons have the six masses of the down quarks (`RH.Leptons.electron_is_down`, `same_levels`). Of the seven couplings that `SU(3) × SO(10)` allows, all the masses agree for every Higgs value exactly when two have the same size (`agree_iff`), and the product of the six always agrees (`product_stays`). Measured masses do not
     agree, so these Higgs fields alone do not give them. Of the fifteen neutral leptons at least three stay massless for all Higgs values (`three_massless`), while at least two of nature's three neutrinos have mass.
   - **Schrödinger's equation from hopping on the face-centred cubic lattice, with the error.** Let `ψ` be a `C⁴` solution of `i ∂_t ψ = −(1/2m) ∇²ψ + Vψ` in a periodic box, `V` any real potential, which may depend on time. A particle that hops between
     the twelve nearest neighbours on `n³` points, in the same potential and from the same start, stays within `C t/n²` of `ψ` in root mean square for `0 ≤ t ≤ T`, with one `C` for every `n` (`RH.SchrodingerJoin.lattice_follows`). In all of space, with no potential, a packet `φ` at the spacing `a` stays within
     `|t| a²/(16m) ∫ |k|⁴ |φ|` at every point (`hop_to_schrodinger`). In the box the smooth solution is assumed to exist.
   - **Schrödinger's equation from Dirac's.** A free packet with `γ⁰Φ = Φ`, moved by Dirac's equation with the speed of light `c` and with the phase `e^{−imc²t}` removed, is within `C (1 + |t|)/c` of Schrödinger's packet with the same mass and start, with one `C` for every `c ≥ 1`
     (`RH.SchrodingerJoin.dirac_to_schrodinger`). The limit is classical (Foldy and Wouthuysen, 1950).
   - **Where time gets a direction.** In a quantum world with its energies one by one everything that can be measured comes back, so nothing settles that was not still (`RH.CascadeScout.mean_returns`, `settles_iff`), and forgetting when one looks gives no arrow either, in gravity's quantum lattice at a fixed coupling (`RH.Friction.gravity_no_arrow`).
     Quanta that forget at each hop do settle (`hops_settle`), and together they are a viscous fluid whose viscosity is the memory of the hops (`kinetic_limit`). On the supersingular networks Ramanujan's bound is a bound on that viscosity, at every prime level (`viscosity_every_level_free`).
   - **One free constant.** In Einstein's equation `Λ` is constant exactly if matter is conserved, and the same metric leaves one number free between the two (`RH.OneConstant.constant_iff`, `one_constant`). Light has no trace, and so reads it: `Λ = R/4` (`light_reads`). The horizon of a universe has the entropy `A/4`, by the first law and its temperature (`UniverseHorizon.lean`).
   - **On a space with no edge a source has a field only if it sums to zero** (`RH.ClosedSums.field_iff`, `no_lone_source`), and a closed slice holds quarks only by multiples of `N` (`su_colour`).
   - **Massless waves on the three-sphere.** At the frequency `ν` the waves of spin `s` number `ν² − s²` for each hand, whatever the spin (`RH.SphereWaves.spin_count_freq`), a gravitational wave's `ν² − 4` (`graviton_count`).
   - **Through a wall.** A wave that meets a barrier on a lattice is thrown back or gets through, and nothing is lost (`RH.Barrier.unitarity`); what gets through falls by a fixed factor for each layer (`tunnel_rate`).
   - **How an outcome becomes a record.** A second body that is told the outcome reads a system out completely exactly if its states do not overlap (`RH.OneConstant.record_iff`), and many that are told a little do it together (`many_copies`). Two readers then never differ (`agree`). Which outcome one of them sees is not answered.
   - **One up quark without mass, and two alike.** As long as `E₈`'s family symmetry keeps the coupling, the up quarks have squared masses `0, m², m²`, whatever the Higgs fields do (`RH.FourColours.up_quarks`). Three different ones need that symmetry broken in the coupling itself.
   - Mode stability of the Kerr black hole below extremality for scalar waves, at every real frequency other than `0` and `mΩ₊`
     (`RH.GravityLaw.Greybody.hole_noMode_all`).
   - Penrose's theorem of 1959: a moving sphere still looks round, because a change of observer moves the sky by a Möbius map
     (`RH.PenroseSky.ball_stays_round`).
   - Boyle and Turok's universe over complex time is twisted exactly when it never turns; its gravitational entropy has a first law; a closed universe
     of radiation and dark energy never turns back exactly when the radiation's entropy exceeds a fixed power of de Sitter's
     (`RH.TwistedTime.twisted_iff_never_turns`, `RH.TwistedTime.first_law`, `RH.RadiationEntropy.never_turns_iff_radiation`).
   - Kerr's theorem and Penrose's contour integrals: twistor functions give shear-free congruences and massless fields of every spin, and on the Kerr hole
     the field is the spinor along its light (`RH.PenroseTwistor.kerr_theorem`, `RH.DiracTwistor.every_spin`, `kerr_spinor`).
   - Carter's constant of Kerr's hole from its twistor, on the full metric with mass and spin (Walker and Penrose), and Dirac's equation separated round the
     hole with the electron's constant the square root of Carter's (`RH.DiracTwistor.carter_const_of_twistor`, `dirac_separation`, `holeSymb_sq`); Carter's
     constant enters the radial motion multiplied by Hecke's quadratic (`RH.CarterHecke.carter_frobenius`). [Its page](https://latticedefect.github.io/unified-field-lean/carter.html).
   - Every Ricci flow of a closed homogeneous universe with three distinct faces is, near each time, a Möbius image of one modular solution of Halphen's
     system, and it lives less than `3/(2R(0))` (`RH.HalphenFlow.every_universe_modular`, `universe_life`).
   - Penrose's aeons on an elliptic curve: the epochs of the crossover `a ↦ −1/a` are the rational points of the aeon curve, infinitely many exactly
     when its `L(E, 1) = 0` (`RH.AeonCurve.curveL_one_eq_zero_iff_infinite`).
   - A closed line with a tension breathes in steps of `8πσ` (`RH.ClosedLine.breathing`); in Turok's four-derivative field the Ward identity protects
     the perfect square (`RH.GhostField.ward_protects_square`).
   - The modes of light and of a Weyl fermion on the three-sphere, counted from their field equations: `2((l + 1)² − 1)` and `2((l + 3/2)² − ¼)`
     (`RH.RadiationEntropy.light_count`, `fermion_count`).
   - A de Sitter minimum of an eleven-field potential of M-theory, located by interval certificates (`RH.ReferenceWell.exists_deSitter_minimum`).
   - Turok's free boundary condition holds for a Kasner power law exactly when `p = 0` or `Σ pᵢ > 1`, so it fails at every epoch of the BKL billiard
     (`RH.FreeBoundary.kasner_free_iff`, `epoch_not_free`); the BKL map reproduces Hartnoll and Zhiboedov's Table 1 of the veiled singularity from its
     second row (`RH.VeiledTable.table_one`).
   - Gauss's linking integral of two closed curves is a whole number, also with corners; it jumps by one when the curves cross cleanly, and it is half the
     signed crossings of a drawing; any two circles of Hopf's fibration link once (`RH.HopfLink.gauss_whole`, `RH.HopfLink.Crossing.jump`,
     `RH.HopfLink.crossing_half`, `RH.HopfLink.hopf_linked`).
   - Every point of the amplituhedron has exactly `k` sign flips, for `m = 2` and `m = 4`, and so do its dual twistors (`RH.ArkaniHamedJoin.flips_two`,
     `flips_four`, `RH.AmplituhedronParity.consecutiveFlips`).
   - The Tomboulis–Yaffe inequality for every gauge group with a scalar centre element (`YangMills.KanazawaEndgame.tomboulis_yaffe`); the published
     closing step fails for the quaternion group, and the proof here stops one doubling earlier.
   - Boyle and Turok's elliptic moduli of 2021 and 2022 for one universe of radiation, curvature and dark energy are one Landen step apart, and their
     Legendre curves are 2-isogenous (`RH.LandenJoin.universe_landen`).
   - A universe that bounces: with `M, S > 0` its volume `V = S/M + 6πGMt²` never reaches zero, and with shear or without it solves Einstein's equations
     for a perfect fluid at rest of density `M/V − S₀/V²` and pressure `−S₀/V²` (`RH.TorsionBounce.sheared_einstein`).
   - **The tennis racket is a node, and Frobenius reads it.** A free body is a Frey curve, `A + B = C` with a term to each axis, and a steady spin is a node of it. For whole moments
     `0 < a < b < c`, at every prime `ℓ ≡ −1` modulo a number made from the moments and not dividing the spin, Frobenius's sign is `+1` for the middle axis, the one that flips, and `−1` for the two stable ones
     (`RH.SpinningTop.frobenius_reads_stability`). Every vacuum Bianchi II bounce is such a flip (`bounce_is_flip`); in the limit at its singularity a closed vacuum universe with growing volume and no two sides equal keeps one
     root, three numbers of sum zero, and each bounce reverses one of them (`einstein_row`). The body with moments `1, 2, 3` started at `(1, 8, 2)` passes through infinitely many rational spins (`top_123_motion`).
     The racket is also a qubit: its three half-turns act on the Bloch sphere as the Pauli matrices do, and the curve's three points of order 2 add by the same table (`RH.SpinningTop.Qubit.pauli_conj_bloch`, `twoTors_add`). With the cycle of the axes they make
     exactly the 24 Hurwitz units (`hurwitz_from_racket`). And the same turns act inside OpenAI's proof of the rank: its circuits are filled by sums of four squares, a sum of four squares is the norm of a quaternion, and every whole-number turn of the racket
     carries a circuit to a circuit (`racket_turns_circuits`). The proof uses one circuit; what the others are good for is not known.
     **A moving body hides its axis.** At a prime that sees the body spin steadily about its middle axis, the curve's Euler factor carries the racket's sign. At a prime that sees it move, only the size of its angular momentum is left (`RH.SpinningTop.factor_mid_steady`, `factor_mid_moving`).
     **What a bounce does to the primes.** Near its singularity a closed universe is, at each epoch, two whole numbers `P > Q`, and has an elliptic curve, `y² = x(x − 1)(x + P/Q)`. One bounce inside an era closes the crossing at every odd prime of `P + Q`, makes a split one at every odd prime of `P`, and opens one at every odd prime
     of `P − Q`. The curve's Euler factor is known at every prime where it is bad, 2 included (`RH.SpinningTop.bounce_moves_holes`, `era_end_moves_holes`, `epoch_ap`, no hypothesis).
     In the prices that prove the Riemann hypothesis here, turning one racket costs nothing, and entangling two costs exactly one wire: the gate that does it turns one racket over when the other says so (`racket_circuit_free`, `two_rackets_bell`).
     **Two tops, and one decides for the other.** Couple two round tops through the upright parts of their spins. Each then turns at a rate set by the other, and after a quarter period the second has turned a quarter turn, one way if the first is upright and the other way if it is upside down: the two outcomes are a half-turn apart (`RH.SpinningTop.Qubit.coupled_unique`,
     `coupled_controlled_halfTurn`). On two quantum spins the same coupling for a quarter turn is the controlled NOT, up to gates on each spin, at the price of one wire (`ising_quarter`, `cz_to_cnot`, `ising_cost`). With heat in place of time it is Ising's magnet for two spins, whose zeros Lee and Yang put on
     a circle (`coupled_leeYang`); at an imaginary temperature its weights are the gate's (`boltzmann_imaginary`).
     The gate survives unequal moments, if each top is even about the coupled axis (`axisym_controlled_halfTurn`). And when the first top is a racket, each of its flips reverses the coupling the second one feels (`flip_reverses_coupling`).
     Two rackets can also hold each other still. A racket spun about its middle axis cannot keep that spin alone. Beside a partner that spins on the same axis, past a threshold, it stays near that axis for all time, under the full equations of motion
     (`free_flip_unstable`, `racket_in_field_stable`). Two rackets past both thresholds stop each other's flip, to first order (`mutual_stop`).
     [Its page](https://latticedefect.github.io/unified-field-lean/racket.html).
   - The radiation of a closed universe can be an `SU(2)` field: near every moment of every closed universe with radiation, at every nonzero coupling, there is a classical field that solves Yang–Mills on
     the moving metric and whose stress is that radiation, and the field obeys Friedmann's own equation (`RH.GaugeUniverse.every_universe_has_a_field`, `field_is_universe`). The order of the steps is that of
     [emad-ii/physics](https://github.com/emad-ii/physics). [Its page](https://latticedefect.github.io/unified-field-lean/gaugeuniverse.html).
   - The static hole with a cosmological constant of either sign, in every dimension (`RH.DeSitterHole.isEinstein_hole`), and no other: one number, the mass, is all the freedom a static round space has (`lapse_forced`). In four dimensions with `Λ > 0` there is room outside the hole exactly when `27 M² H² < 1`,
     and then there are two horizons, one on each side of `r = 3M`, the hole's the hotter (`static_iff`, `two_horizons`, `hole_is_hotter`); empty de Sitter space has the temperature `H/2π` (`deSitter_temperature`).
   - The work identity for the quantum lattice of tables started warm: the mean of `e^{−W/ϑ}` over its evolution is the ratio of the partition functions (`RH.LatticeWork.gowdy_work_identity`, Jarzynski's identity on this
     lattice). Toward the singularity the mean work is at most zero and at least the change of the free energy (`gowdy_second_law`).
   - Dirac's operator as a hop between the 12 nearest neighbours of the face-centred cubic lattice, with Wilson's term: one massless electron, gauge symmetry
     with a unitary matrix on every link, and Dirac's equation in a field as the lattice gets fine (`RH.ThesisDirac.hop_is_dirac`, `one_massless_wave`,
     `linkHop_gauge`, `minimal_coupling`).
   - **The gravitational waves of two bodies.** With Newton's bodies on Kepler's circle as the source, Einstein's first-order equations give the quadrupole formula, and the energy carried off is `(32/5)(m₀m₁)²(m₀ + m₁)/r⁵`, each with one constant in the error for every orbit
     (`RH.PairWaves.einstein_with_source`, `pair_quadrupole`, `pair_loss`). The part of their own field that is odd in time has no source and pulls them together at the rate this energy asks, for the whole fall of a wide circle but its last part (`ownOdd_vacuum`, `own_tide`, `bodies_spiral`).
   - **Black holes at rest in Einstein's exact equations.** Any number of them on a line is a solution off the axis, none stays at rest by itself, and the force between two is `m₀m₁/(d² − (m₀ + m₁)²)` (`RH.ShrinkingPair.TwoHoles.holes_empty`, `nobody_rests`, `two_push`).
     With charge equal to mass any number of bodies rest anywhere, with nothing between them (`RH.ShrinkingPair.Balanced.balanced_bodies`, Majumdar and Papapetrou's solution).
   - **How often an electric field makes an electron and a positron:** `ε²/(4π³) · e^(−πm²/ε)` for each volume and time in a uniform field of force `ε` (`RH.ShrinkingPair.HowOften.how_often`), Schwinger's and Nikishov's formula, from Dirac's equation by the exact
     crossing of two levels (`OneWave.chance`, `ElectronWave.electron_chance`). The waves are counted by the Riemann–Roch theorem on the whole numbers (`across_sum`).
   - **Einstein's static universe and its instability.** A closed universe at rest needs matter (`RH.MatterFlow.static_iff`, `rest_needs_matter`), and a change of its size runs away at the rate `√Λ` for dust and `2√(Λ/3)` for radiation (`dust_runs`, `radiation_runs`).
   - **Dirac's, Maxwell's and Einstein's weak equations from one action**, on the lattice whose sites have 24 neighbours: vary the electron, light and the lengths (`RH.OneAction.sites_of_whole`, `angles_of_whole`, `lengths_of_whole`, `light_curves`).
   - **The equal-mass sunrise diagram is the curve of `X₁(6)`**, singular exactly at its Landau points `p² = 0, m², 9m²`, and Laporta's four-loop curve is its quotient by a 2-isogeny (`RH.Sunrise.sunrise_is_X1_6`).
   - **Matter falls freely because Einstein's equation holds**, exactly and in any dimension: dust along geodesics, light along light rays (`RH.MatterFalls.grain_geodesic`, `light_goes_straight`). A round star obeys the equation of Tolman, Oppenheimer and Volkoff, its mass is the integral of its density and less
     than its parts weigh, and without pressure none stands (`star_iff`, `balance`, `star_mass`, `lighter`, `no_dust_star`).
   - **Light is massless exactly when what fills empty space has no electric charge**, for any number of Higgs pairs, and then `m_W² = g²v²/4` and `m_Z² = (g² + g'²)v²/4` (`RH.WeakMasses.light_free_iff`, `masses`; Glashow, Weinberg and Salam).
- **One quadratic and one step at each prime: the other identities.**
   - Weil's form is the networks' energy, and the Riemann hypothesis is a bound on one potential of the primes (`RH.SerreLaw.rh_iff_network`);
   - Connes's Weil distribution is the stationary Weil form of the Levinson door (`RH.FormalConjectures.phi_autocorr_eq_weilS`), and Formal
     Conjectures' Li and Weil criteria are doors with neither direction using the proof of the Riemann hypothesis (`li_criterion_door`,
     `weil_positivity_criterion_door`);
   - `ℤ²`, `D₄`, `E₈` and the Barnes–Wall lattices in 16 and 32 dimensions are one lattice doubled four times (`RH.DoublingLadder.doubling_ladder`);
   - a black hole in anti-de Sitter space held at a temperature remembers its phase exactly on the band between Ramanujan's bound and the trivial
     eigenvalue (`RH.Hysteresis.band_eq`);
   - that hole as it gets hot, for `d > 2`: pressure over energy density tends to `1/(d − 1)` and the sound speed to `1/√(d − 1)`; the square of the sound
     speed is positive exactly where the hole sits at a minimum of its free energy (`RH.HotHole.eos_hot`, `sound_speed_hot`, `soundSq_pos_iff_well`);
   - the black hole of a prime, the Kerr hole of mass `λ/4` and spin `√q/2`, has the step's thermodynamics: Cardy's entropy is a quarter of its horizon
     area, and the entropies of its two horizons multiply to `(2πJ)²` because the two Frobenius roots multiply to `q` (`RH.FabricEntropy.cardy_eq_area`,
     `entropy_product`); for the photon's hole, `2π` times its two Kerr/CFT temperatures are `cosh` and `sinh` of the step's rapidity
     (`RH.KerrCFT.photon_temps`); the horizon equation of the anti-de Sitter hole is a Hecke factor in every dimension, with a first law in every
     dimension (`RH.HorizonHecke.horizon_is_hecke_factor`, `RH.HawkingRungs.first_law_high`); its gas of primes condenses exactly on the edges of the
     band (`RH.Hysteresis.gas_condenses_at_barrier`, `onset_in_band_iff`), and the gas's neutral channel is a Bose gas of photons
     (`RH.DensityFabric.neutral_is_bose`);
   - heat, entropy, the gap and the area law are one inequality: Gibbs's inequality for the quantised lattice at every number of points, with the
     partition function the gap is read from, and the lattice's first law, the flip being the energy (`RH.GravityLaw.RootIILimit.flipEntropy_le`,
     `thermZ_eq`, `gowdy_first_law`);
   - Serre's ray of `GL₂(𝔽_q[t])`: a wave sent down it comes back with the factor `ξ(2s − 1)/ξ(2s)` of the function field `𝔽_q(t)`, of size one on `Re s = ½`, as an
     Eisenstein series on the modular surface comes back with `φ(s)` (`RH.OpenEnd.ray_zeta`, `rayPhi_unit`, `two_echoes`);
   - the walk between `E₈ ⊕ E₈` and `D₁₆⁺` has one vacuum and a gap at every prime (`RH.D16Rung.massGap_lattices_every_prime`); its count is
     Chenevier and Lannes's published eigenvalue, the Ikeda lift of `Δ` read on lattices, and with it and constantterm/gln fifteen of the sixteen
     fields of the shtuka picture at rank 16 hold with no Lehmer hypothesis, Lehmer entering only the phases of `Δ`
     (`RH.TreeStitch.ChenevierLannes.mu16_eq_chenevierLannes`, `RH.TreeStitch.PictureButPhases.picture_but_phases_of_published`); at every rank `8k`
     and every prime, the numerator of Siegel's mass divides the cusp determinant of every balanced shtuka (`RH.ShtukaMassLaw.shtuka_mass_law`); three
     copies of `E₈` glued by the fivefold turn give an even unimodular rootless lattice of rank 24, isometric to Turyn's Leech lattice
     (`RH.InversionPath.leech_from_fivefold_turn`, `RH.LeechIsometry.gluings_isometric`);
   - `Re s = ½` exactly when the mode at `p` is inside the light cone (`RH.LightCone.re_half_iff_confined`); boost and twist are one phase at both
     horizons of every Kerr hole, `(κ + iΩ) · 2r = tanh y + i sech y` (`RH.KerrPhase.complex_surface_gravity_rap`);
   - the torus of a Gowdy universe carries the lattice whose Epstein zeta function it is, the interior of a Kerr hole is a Gowdy universe, and the hole of
     each prime is a closed orbit of the modular table whose period determines the prime (`RH.TorusJoins.torusEpstein_gowdy`, `hole_torus`,
     `hole_orbit`, `period_injective`);
   - the throat: the Jacobi tower converges to it (`RH.JacobiThroat.jacobi_throat`); at every rank `n` it is the Fourier transform of
     `|Γ(n/4 + it/2)|²`, its gap is the strip `n/2`, and it is the sum of its residues (`RH.ThroatNodes.throatN_spectral_exp`, `gap_eq_strip`,
     `throat_is_residue_sum`); over the even unimodular lattices of rank 24 the throat is smallest exactly at Leech, the one rootless lattice by the
     tree's Niemeier theorem (`RH.ThroatNodes.leech_throat_lt_code`, `lat_throat_minimal_iff_leech`, `conway_leech`); the modular `S` law acts on the
     throat's cells as the Hadamard transform, Kramers–Wannier duality (`RH.ThroatLattice.cell_hadamard`, ym_gap's Villain `τ ↔ 1/τ`); over the `E₈`
     code the throat is the theta function of `E₈`, the four coloured crystals at the time `e^{2a} + e^{2b}` (`RH.ThroatLattice.throat_e8_theta`);
   - at low temperature Leech is the throat's minimum over every lattice of covolume 1 in `ℝ²⁴`, not only the even ones, and the only one, with a threshold
     that depends on the lattice (`RH.HermiteJoin.leech_throat_cold_iff`);
   - Frobenius as a measurement: reading the outcome of Frobenius on the supersingular curves in characteristic `p`, `ρ ↦ ½(ρ + WρW)`, changes no state
     exactly when `p` divides the order of the Monster, from Ogg's theorem (`RH.MeasurementFrobenius.readout_trivial_iff_monster`); and any two symmetric
     involutions that anticommute obey `⟨Z⟩² + ⟨X⟩² ≤ 1` in every real unit state (`anticomm_uncertainty`);
   - on the golden plane of the 15-class network at 167, where the step at 2 has the eigenvalues `1/φ` and `−φ`, the plane times a spin carries Dirac's
     matrices; every real matrix that commutes with the step acts there as `a + bγ⁵`, so none joins the two chiralities, and the same step split by a
     colouring of the classes is a quarter turn that does (`RH.ThesisDirac.gold_eq`, `hecke_on_hands`, `colour_turns`);
   - weighted by the thesis's three colours, the step at 2 has on that plane the parts `−1/(2√5)`, `1/(4√5)` and `1/(4√5)` along Dirac's mass term, which cancel
     (`RH.ThesisDirac.mass_of_field`, `three_cancel`);
   - the thesis looks for the electron's mass in the steps between that plane and the 13 waves that Frobenius leaves as they are. The step at 2 has none there;
     with the weights `x, y, z` on the three colours it has `x − z`, and the way out and back gives a part along Dirac's mass term, at the energy `−½` where the
     two chiralities meet exactly `−152525/(4809476 √5) (x − z)²`, beside `((x + z)/2 − y)/(2√5)` on the plane itself. What would make the weights differ is
     open (`RH.ThesisDirac.step_no_crossing`, `electron_equation`, `mass_both`, `mass_where_hands_meet`, `no_mass_curve`);
   - weights on the bonds from the shape of the network: Ollivier's curvature is `1/3` on the middle one of the three bonds that plane sees and `−1/3` on the outer
     two. After one step `h` of the Ricci flow, with the network in every site of a finite lattice and Dirac's hop between the sites, no energy on that plane is nearer
     to `−½ + h/6` than `2h/(3√5)`, for any weights that are the same both ways, and the bound is reached. That `γ⁵` is matched once, before the flow, is put in
     (`RH.ThesisDirac.curvature_middle`, `curvature_outer`, `curvature_gap`, `curvature_gap_reached`). The gap stays with Wilson's term of the mass's sign and links in
     any `U(n)`, at every spacing (`gap_in_every_field`);
   - on the rung `D = 4s > 2` of the fold ladder the boost share of the Kerr hole passes `½` exactly at `s = 1`, where the anti-de Sitter hole becomes the stable
     phase; and for `s ≥ ¼` the Polyakov loop's mass squared, `2√(4s − 1)(1 − s)`, is largest exactly at `s = ½` (`RH.HalfBoost.threshold_s`, `RH.ConfinedPeak.closed_form`, `peak`);
   - the pentagon's turn and the pentagram's: `|2 + e^{2πi/5}|² · |2 + e^{4πi/5}|² = 11`, and the icosians of squared length 11, one step of each kind and a unit,
     number `120 · 12 · 12 = 17,280` (`RH.TwinLink.turns_eleven`, `RH.SeedShell.norm_eleven_ncard`);
   - free theories whose charges form a lattice of covolume 1, with `Δ = |x|²/2`: some charged state has `Δ ≤ 1` for `c = 4` and `Δ ≤ 2` for `c = 12`, and none lies
     below that bound exactly for `E₈` and for Leech, up to isometry (`RH.HermiteJoin.twin_gap_four`, `twin_extremal_four`, `twin_gap_twelve`, `twin_extremal_twelve`);
   - the price of a qubit circuit, in the prices of the proof of the Riemann hypothesis: one-qubit gates are free, a two-qubit gate costs at most one
     wire, and `m` disjoint Bell pairs cost exactly `m` wires (`RH.CircuitPrice.price_layer_le`, `price_two_le`, `RH.CircuitPrice.Pairs.price_bells`);
   - OpenAI's and Alpöge's proofs charge the same price: the width of OpenAI's flat tensors is Alpöge's `w844658` (`RH.PictureJoins.width_eq_w844658`);
   - at every prime level the supersingular Hecke family's Ihara factors change their winding only at `σ = 0`, `½` and `1`, with no hypothesis; opened at one
     cell a network leaks every non-real resonance at `Re s ≤ ½`, on the line exactly for its cusp-form modes, and the modular surface's echo is lossless across
     the line with every resonance on `Re s = ¼` (`RH.OpenEnd.WindingEveryLevel.every_level_walls`, `RH.OpenEnd.CuspForms.every_level_cusp_forms`,
     `RH.OpenEnd.ArithmeticEcho.echo_mirror`, `modular_resonance`);
   - on every lattice where the Cohn–Elkies bound is tight the minimal vectors carry all the dilation, `N r f′(r) = −d f(0)`, with `E₈` (`240 √2 g′(√2) = −8`)
     and Leech (`196560 · 2 f′(2) = −24`) as its instances (`RH.KissingSlope.kissing_law`, `e8_euler`, `leech_euler`);
   - `E₈`'s three-fold screw is Eisenstein: `(1 − C¹⁰)(1 − C²⁰) = 3`, `|det(1 − C¹⁰)| = 81 = 3⁴`, and on the icosians `1 − C¹⁰` is `x ↦ x(1 + ω)`
     (`RH.TwinLink.screw_norm`, `screw_det`, `screw_icosian`); the ways between the network's cells carry the matter's stress tensor and a metric that light
     feels (`RH.ThesisDirac.load_is_stress`, `light_loads`);
   - triality on `E₈` turns two hexagonal planes by 120° and holds two still, and carried to the planes of colour it keeps all four colour charges of every vector (`RH.RootTriangle.triality_on_planes`, `triC_keeps_charge`);
   - `E₈`'s four colours are family, colour, left and right, and the electric charge reads only the last two: left minus right is colour, so a quark has thirds (`RH.FourColours.matter_glue`, `charge_colour`, `charge_forced`, join 810);
   - the three families of matter in `E₈` have one coupling: whatever `SU(3) × E₆` keeps is one number times `E₈`'s bracket (`RH.FamilyCoupling.one_coupling`), and with any Higgs values in the three families, for one Higgs charge at a time,
     it gives the squared masses `0, m², m²` (`masses`). Three levels of a turn are also a spinning hole: every Kerr hole that turns, short of the fastest, is exactly one such turn, and its mass and spin are read off the two parts (`every_hole`, `hand_is_spin`). That coupling is the rotation part of a turn; three different masses need the other part too (`massMatrix_vol`, `three_masses_iff`). The measured masses are not of the form `0, m², m²`;
   - on the lattice with 24 neighbours Regge's curvature of a link is one sum over its neighbours (`RH.WaysJoins.regge_is_wayCurv`), and Einstein's weak equation holds way by way on the Hurwitz quaternions of any one norm exactly when it holds as a tensor equation
     (`einstein_on_star`);
   - started warm and carried by its evolution, in either direction of time, the quantum lattice of tables never has less thermal entropy at its energy than it began with (`RH.LatticeWork.gowdy_entropy_rises`);
   - the gas of primes and the Weil form, on windows with no moment at the poles, have one cutoff: the size of the box for the one is the highest energy for the other (`RH.PrimonGas.weilForm_eq_energy`, `box_sets_cutoff`);
   - the triangulations of a polygon that the amplituhedron uses are finite subtrees of the tree of `PSL₂(ℤ)` (`RH.DefectJoin.count_eq_cusps`); and what the Ricci flow sheds from a supersingular network is symmetric under Frobenius at every prime level
     (`RH.RicciMirror.ricci_mirror_supplied`);
   - the opening of a Myers–Perry hole is a vortex resonance: at fixed mass its free energy curves like the stretching theorem's pencil `r²‖y‖² − ‖b P y‖²`,
     the spin stretching the spin differences against the horizon radius, and the crossing theorem of the vortex and the gap gives its count of unstable
     directions, `1` up to `b² = r²` and `n` past it (`RH.HoleStretch.bend_eq_pencil`, `count_by_crossing`);
   - Wilson loops of the four-dimensional lattice are bounded by a power of the share of a hole's energy the Penrose process can mine, at every coupling,
     for every gauge group whose centre contains `−1` (`RH.PenroseProcess.wilson_le_mined'`);
   - the golden curve's twists `y² = −d·P(x)` have no rational point at `d = 43, 67, 83, 131, 227`, while at `139` there is a point over `ℚ₁₃₉`
     (`RH.GoldenTwists.no_rat_point_43`, `no_rat_point_67`, `no_rat_point_83`, `no_rat_point_131`, `no_rat_point_227`, `local_point_139`).

The large inputs are others' proofs, credited in [Where it stands](standing.md#where-it-stands) and [Built on](../../ATTRIBUTION.md); the argument, the statements and the joins
are this project's. Its own theorems have been checked by Lean and by nobody else.

## What is new here

- **Two, three, five, and the five silent primes.** The derivation chain's triangle `2² + (√5)² = 3²` is the pair `φ²`, `φ⁻²`. The primes with `p − 1` dividing `12`, `2, 3, 5, 7, 13`, are exactly the prime levels whose network of curves has one node and no wave, the prime Coxeter numbers of the Niemeier lattices, and the primes of the five class-number-one quaternion algebras; with Deuring proved, the one node at each is a curve whose ring has `24, 12, 6, 4, 2` units (`RH.RootTriangle.one_node_tfae`, `niemeier_silent`, `all_turns`, `deuring_five`). [Two, three, five](silent-primes.md)
- **One root for the two targets.** Ask that no state of a step other than its vacuum have two horizons. For the networks of curves that is proved.
  For the waves it is Ramanujan's bound, and in its strict form for the lattice it is the mass gap (`rp_iff_root`, `uniformGap_iff_root`).
  [Networks and waves](networks-and-waves.md)
- **Einstein's equations are two conservation laws of a quantum lattice.** A circle of quantum tables conserves the two currents of the half plane, and a state of bounded energy can move only where they are conserved.
  As `ħ → 0` that leaves the solutions of Einstein's equations for the two waves of a Gowdy universe, and every such solution inside the table is reached (`RH.GravityLaw.EinsteinLimit.follow_field`).
  The last of Einstein's equations, the momentum constraint, is a condition on the states: with it they follow the vacuum metrics and nothing else (`rootIIVacuum`).
  [Gravity and the waves](gravity.md#root-ii-is-a-theorem)
- **The primon gas has a thermodynamic limit right of the critical line, and charge cancels its divergence.** The gas with one species per prime has
  partition function `ζ`; right of the line its whole divergence is the density of species, and subtracting it leaves a nonzero limit (the record's
  deep Riemann hypothesis for `ζ`, `RH.PrimonGas.deepRHZeta`, `boson_gas`). Give the species the charges of a Dirichlet character and nothing has to be
  subtracted: the bare Euler product tends to `L(s, χ)` (`charged_gas`). Classical from RH and GRH; new in Lean, with the record's two open statements
  closed. [Its page](https://latticedefect.github.io/unified-field-lean/primongas.html)
- **The Weil form is gapped in every box and massless in infinite volume.** With RH its bottom over windows of the box `[−L, L]` is positive at every
  level and tends to zero, at most `C x² e^{−πx/(2e⁶)}`; what gaps the box is the count of distinct zeros (`RH.WeilGap.weil_gap`, `bottom_le_exp`).
  [Its page](https://latticedefect.github.io/unified-field-lean/weilgap.html)
- **Hysteresis measures a gap.** A black hole in anti-de Sitter space held at a temperature remembers its phase exactly on the band between Ramanujan's
  bound and the trivial eigenvalue (`RH.Hysteresis.band_eq`). [Its page](https://latticedefect.github.io/unified-field-lean/hysteresis.html)
- **The rank of an elliptic curve is read off densities.** The densities at the primes determine a wave that satisfies Ramanujan's bound, as the density
  of electrons determines a molecule, and for an elliptic curve over ℚ the excess of its densities has residue minus the rank
  (`RH.DensityFunctional.hohenberg_kohn`, `RH.DensityFabric.rank_density_curve_frobenius`).
  [Its page](https://latticedefect.github.io/unified-field-lean/density.html)
- **From every coupling the coarse gauge theory confines.** Double the lattice spacing often enough and the blocked SU(2) theory has a gap and an area
  law, whatever coupling it started from (`mk_uniformGapW`, `blocked_flux_area`). The comparison with the fine lattice is the open step.
  [Gauge theory](gauge-theory.md)
- **The gluons of SU(2) turn only by a half turn, and light by any angle** (`light_free`, `su2_free_iff`). It is a difference between light and gluons,
  and not yet a gap. [Gauge theory](gauge-theory.md)
- **An answer to a question of Hartnoll and Yang.** The local factors of an odd Hecke wave never glue to one global character
  (`RH.BilliardBound.HeckeWave.no_global_character`). [Their page](https://latticedefect.github.io/unified-field-lean/hartnoll.html)
- **The symmetric square of every odd Hecke wave is entire** (`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`).
  [Gravity and the waves](gravity.md)
- **Ogg's theorem.** The supersingular `j`-invariants all lie in `𝔽_p` exactly at the primes that divide the order of the Monster
  (`RH.OggTheorem.ogg`). [Arithmetic](arithmetic.md)
- **The amplituhedron, the cosmohedron and the wavefunction of every tree diagram**, as definitions, with theorems on their dimensions, faces and
  residues. [Positive geometry](positive-geometry.md)
- **No second Collatz loop with one or two runs of odd steps** (`RH.Collatz.steiner`, `RH.Collatz.tworun_simons`), Steiner's and Simons's theorems in the
  kernel. [Collatz](collatz.md)

[The record](README.md) has every result, by subject, with its Lean names and what each one leaves open.
