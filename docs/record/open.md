# What is open

Each item is a named Lean statement that is not a theorem, or what is left around one that has just been proved.

[The record](README.md) · [The front page](../../README.md)

## What we are proving

- **That the theorems are one.** Each join is a Lean theorem saying that an object of one proof is an object of another.
  Among those written: the walk on supersingular curves has a gap in the Yang–Mills transfer operator's own definition, at
  every prime level (`RH.PictureJoins.brandt_hasRatio_every_level_supplied`); the inner horizon of a prime's hole turns at the
  Wilson factor of that prime's coupling (`inner_omega_eq_wilson`); the curve of the Schwarzschild epoch, the congruent-number
  curve and the auxiliary curve of OpenAI's rank proof are one curve (`schwarzschild_epoch_eq_cn_one`, `aux_weier_eq_cn_one`);
  the rank of an elliptic curve, and the central order of a Hecke wave that satisfies Ramanujan's bound, are the same residue
  of the densities at the primes (`RH.DensityFunctional.rank_residue`, `wave_rank_residue`).
- **Quantum gravity at one point of space.** The chain from Einstein's equations to the Hecke waves is a theorem of 45
  clauses (`RH.GravityLaw.Root.RootI`). Since 26 December the square of the energy is the table's Laplacian less a quarter on every state
  (`generator_sq`), and the walls are a clause (`RootI_quantised`). Of its four inputs (`RootIInputs`) Ramanujan's bound and the zeros for the waves are proved in constantterm/gln's accepted Lean
  (`RH.GLnWaves.ramanujan_of_gln`, `waveZerosOnLine_of_gln`), and the classical limit is Lindenstrauss's published theorem. The continuum of points on a circle
  is a theorem since 30 December (`RH.GravityLaw.FreeString.continuumCore`): a free string, of which light survives
  (`light_on_tables`). The escape of mass is a theorem (`noEscape`), and so is the
  symmetric square (`symSqEntire`).
- **The Yang–Mills mass gap.** OpenAI proved existence. Proved here: a gap uniform in the volume for SU(2) up to
  `β = 11/25`, for SU(3) below `9/40` and for every SU(N) with `N ≥ 4` below `N²/40` (`RH.PatchWide.uniformGap_wide`,
  `RH.CurvatureGap.gap_ranges`), an area law for every SU(N) below `N²/24` (`wilson_loop_area`), a gap and an area law for the blocked theory from every coupling
  (`mk_uniformGapW`, `blocked_flux_area`), and a gap at every coupling in two dimensions. Open: the gap at weak coupling,
  where OpenAI's theory lives.
- **Quantum gravity along a circle of points: proved, as `ħ → 0`.** The quantum lattice follows every vacuum universe of Gowdy's kind in the table and nothing else (`RH.GravityLaw.EinsteinLimit.rootIIVacuum`), and the same across the walls
  (`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`). Open: a fixed `ħ`, the momentum constraint along a wall, and metrics with no symmetry. The earlier form, at a fixed `ħ` with the points taken to infinity first
  (`RH.GravityLaw.Root.RootII`), is not proved; proved is what it forces. The renormalisation runs in a window, the gap closes like `1/n`, the heat is unbounded
  (`core_window`); with insertions as steep as the window allows it still runs to zero at every time
  (`Z_zero_normalised`); the lattice has a first law, and its temperature, entropy and heat satisfy Gibbs's inequality
  with the partition function of the gap (`gowdy_first_law`, `flipEntropy_le`).

[LIVE_PROOF.md](../../LIVE_PROOF.md) lists every link of the gravity and Yang–Mills chains, with its Lean name if it
is proved and what it needs if it is open.

## The list

This is the frontier of the picture, in its own terms. Each item is a named Lean statement that is not yet a theorem,
or what is left around one that has just been proved. The fuller account, with what each independent check found, is
in [LIVE_PROOF.md](../../LIVE_PROOF.md) and in the record of the joins,
[dag/plans/2026-12-23_missing_joins.md](../../dag/plans/2026-12-23_missing_joins.md).

**1. The coupling has to run with the scale.** The two targets are open at the same place. In the picture's own
variable the scale is the rapidity `η = ½ log q` of the step: the continuum is `η → 0`, and the gap is proved for
large `η`.

- **Yang–Mills at weak coupling.** The gap is proved for SU(2) up to `β = 11/25`, for SU(3) below `9/40` and for every SU(N) with `N ≥ 4` below `N²/40` (`RH.CurvatureGap.gap_ranges`, by the curvature of the group,
  past the range of Shen, Zhu and Zhu's theorem of 2023), so at every fixed `β` for every large enough `N` (`gap_every_coupling`).
  Beyond that it is one of three equivalent-looking statements, none proved: one box whose side grows with `β`
  (`RH.OneBox.SmallBox`; the side is at least `(β/(80(2 log β + 58)))^{1/4}`), one doubling of scale along the block
  flow (`OneStepAbove`), or the finite-size correction to the free energy on a torus of side at most `exp(cβ)`
  (`SmallExcess`). That correction is bounded by a constant, uniformly in `β`, on such a torus, from Alpöge and
  Sussman's cube bound on their partition function, which is ours at `SU(N)`
  (`RH.CubeExcess.Theirs.cubeZ_su_eq_boxZ`), taken as a named hypothesis (`boundedExcess_of_theirs`); what is open is
  the constant below `1/1280` (`window_of_passage`); below it, the gap comes with one mass per block of their passage
  scale (`RH.CubeExcess.gap_of_passage`). After it, the transport of the gap along the family of OpenAI's
  construction. At SU(3) both are one statement about one torus alone at its own coupling, that time slices half a period
  apart are independent (`RH.OneTorusChain.ChainOpen₃`; it gives a gap in physical units on every large torus, `chain_su3`). Of the target's fields the gap asks for one, the decay of the semigroup: the Hamiltonian's gap and the
  positivity of the mass follow from it (`hamiltonian_mass_gap_of`, `Δ_pos_of`), and the lattice fields hold for the
  action density (`actionObs_lattice_fields`). One route is closed: the Polyakov-gap statement of the compactified
  three-dimensional model is false as stated (`not_latticePolyakovGap1`). Towards it, proved: a wall twist passes
  through a block as flux, and what leaks is a commutator whose loss along its colour is half the square of its turn
  (`wall_after_blocking`, `shrink_eq_half_turn_sq`); a box that passes the gap's test has `β < 256 L₀⁸`, a power where
  an exponential is expected (`box_side_ge`); two turns of different colour leave the third, a floor for one pair of
  links (`two_turns_third`, `two_turn_floor`); the noise of the frames, which stopped ym_gap's rotor route in
  November, is free to undo (`decode_free`) and costs the whole cell when it is not (`undecoded_cost`). Computed, not
  proved: after decoding, what each step takes out of the coupling, less light's own share, is 0.04 to 0.05 at every
  side from 3 to 8 (`CleanAgain.lean`).
- **The area law at weak coupling**: that the cost of a centre vortex falls with the area of its cross-section
  (`VortexArea`), with the no-flux half (`NoFluxDecay`). At strong coupling it is a theorem for every SU(N), and for the
  blocked SU(2) theory it is a theorem from every coupling (`blocked_flux_area`). What is missing is the comparison back
  to the fine lattice: a bound on the ratio of the two partition functions, where there are bounds from above on each.
- **The quantised whole metric** (`RH.GravityLaw.Root.RootII`). The limit of the lattices exists along subsequences
  under one uniform bound (`UniformTimes`). A limit field forces the lattice's gap to close like `1/n`, so the
  renormalisation has to run with the number of points: to zero, and no faster than `1/n²` (`core_window`). The average
  over the circle has to be treated apart, because the normalisation of the window leaves no limit field for an
  observable bounded below by a positive constant (`not_hasFields_scaled`); treated apart (`RootIISplit`), it leaves
  one quantity open, a heat of the made states growing at least like `1/(ħZ)` (`split_no_small_heat`). The form with
  the steep fields tied to the plain ones by `1/√Z` is refuted (`not_rootIISplitTied`); which fields carry the
  classical limit is open. No field is proved or refuted inside that window, and the statement that allows it
  (`RootIIRen`) is not known to be satisfiable. Open inside it: `UniformSpeed`, the causal clauses (`LatticeCausal`;
  the energy half is proved, `gowdy_energy_le`, and the commutators do not follow from it), the decoupling for the
  fields (`UniformDecoupling`). At one time nothing is open (`RH.GravityLaw.FreeString.circleExistence`), so Root II is its Gowdy half (`rootIIRen_iff`).
  **Since 30 December the target is `RH.GravityLaw.EinsteinLimit.RootIIJoint`**, with `ħ → 0` and the number of points growing together; the forms above are its earlier ones. The lattice is proved to follow every Gowdy solution of
  Einstein's equations in the table on `⌈ħ^(−1/49)⌉` points, by states of bounded energy, and what such states follow solves the field equations for `P` and `P'`: **`RootIIJoint` is a theorem, `rootIIJoint`, with no hypothesis (31 December).** The lattice also follows wave maps that break the momentum constraint (`follows_nonzero_flux`): it is a condition on the states. With the energy of the states that of the metric's waves and their total momentum zero, they follow every vacuum metric in the table and only vacuum metrics: **`rootIIVacuum`, no hypothesis (31 December).** On the lattice whose points are relabelled together, every periodic Gowdy vacuum metric that no relabelling leaves as a whole unchanged at any time is followed across the walls too by states of bounded energy, and what such states follow solves the field equations for `P` and `P'`, across any walls, if no open piece of space and time lies on them: **`RH.GravityLaw.UnfoldedOnly.rootIIUnfolded`, no hypothesis (31 December).** With the energy of the waves and momentum zero over every stretch of time it is all of the vacuum equations there too: **`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`, no hypothesis (1 January 2027).** On the walls themselves the two field equations hold with no condition (`RH.GravityLaw.OnTheWall.rootIIAllWalls`). Open: on that lattice the momentum constraint along a wall, and following the metrics that a relabelling fixes as a whole at some time (Kasner's); a fixed `ħ`; metrics with no symmetry.

**2. The waves.**

- **Ramanujan's bound and the zeros on the line, proved elsewhere** (`RamanujanPetersson`, `WaveZerosOnLine`). The checks of the joins
  found that nearly every form of these two in the tree is the statement itself reworded. One route to the zeros is
  not: the symmetric cube with a bound on the first layer of the prime sum (`waveZerosOnLine_of_triality`), both named
  inputs. A proof needs an object not yet tied to a wave: a functorial lift, a Dedekind factor, or a group that
  contains the wave's angles. Since 2026-12-29 both follow from constantterm/gln's theorem on Maass forms, proved in its
  accepted Lean (`RH.GLnWaves.ramanujan_of_gln`, `waveZerosOnLine_of_gln`): the billiard's wave is proved to be that
  form (`isEigenform`) with the same completed `L`-function (`completed_eq`). Its 129,496 files are not compiled here; on 2026-12-30 Andrew Sutherland's comparator accepted it at the commit read here
  (`math.mit.edu/~drew/gln`: standard axioms, no `sorry`), so both are proved, and claimed here; only the build is deferred.
  The group that contains the angles is their Langlands group, on the same accepted theorems: each wave is a two-dimensional
  representation of one group, angles at the primes and energy at infinity (`RH.GLnGalois.wave_langlands`).
- **The symmetric square** (`SymSqEntire`), the first step of the first of those routes. It is exactly the vanishing
  of the Rankin–Selberg integral at the zeros of `ξ` (`symSqEntire_iff_rankinDivisible`). It is **proved**
  (2026-12-25, `RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`, `Vendor/Whole/Dec25/SymSqEntire/Shimura/`): the
  completed symmetric-square `L`-function of every odd Hecke wave of the table is entire, by Shimura's integral in the
  Maass case, with Gauss's sign of the quadratic Gauss sum at every odd prime proved on the way (`gaussSign`). Three
  independent checks of the whole chain confirmed it. It gives no bound, and no theorem uses it beyond the list of
  open inputs.
- **The classical limit**: Lindenstrauss's theorem, as the one statement `VagueLimitsAreArea`. Soundararajan's half is
  proved (`noEscape`). On Lindenstrauss's route the estimate behind Hecke recurrence is proved for the waves
  themselves: two consecutive Hecke spheres around any point hold a fixed share of `|ψ(z)|²`, for every
  `|λ_p| < p + 1` (`RH.QUE.wave_pair_spread`, `wave_ball_spread`, from the conserved energy of the sphere sums,
  `sphere_energy`); and the engine of the entropy bound: the pretrace formula twisted by Hecke operators and the
  amplified inequality `|h(s_j)|² (Σ_{p∈P} p/4)² |ψ_j(z)|² ≤ ‖A‖²` with the Bourgain–Lindenstrauss amplifier
  (`twisted_pretrace`, `amplified_BL`), its right side a sum over Hecke returns. The kernel tuned to a wave has the
  local Weyl size: the tree's kernel at the origin is `(1/4π) ∫ h(r) r tanh(πr) dr`, and every wave has
  `|ψ_j(a)|² ≤ C |Im s_j|` at the points at distance `ε` from the walls (`RH.QUE.kinv_zero_spec`, `local_weyl_table`),
  the bound the amplifier has to beat; the count of Hecke returns is left. The microlocal lift, the entropy and the
  classification are stated in Lean (`MicrolocalLift`, `BourgainLindenstrauss`, `MeasureRigidity`) and not proved.
- **The Sato–Tate law** for one wave over all primes: under Ramanujan's bound for the wave the first two moments hold,
  and the moments `k ≥ 3` follow from constantterm/gln: all of them and the law hold for every wave (`RH.GLnGalois.satoTate_of_gln`),
  proved, since Andrew Sutherland's comparator accepted constantterm/gln on 30 December; named here only until its build.
- **At level 2**, for the walk on SU(2): Deligne's bound in weight 3 and above (`FormsRamanujan`), and two statements
  for the full correspondence (`MultOne`, `EichlerBasisAt2`). The bound is proved, on constantterm/gln's accepted theorems (named here until
  its build), and with it everything the tree derives from it for the walk (`RH.GLnGalois.formsRamanujan_of_gln`, `hurwitzWalk_of_gln`).
- **The deep form at the centre of `L(E, s)`** (`RH.DensityFabric.DeepRHCentre`): Birch and Swinnerton-Dyer's original
  `∏_{p ≤ x} N_p/p ~ C (log x)^r`. The Riemann hypothesis for `L(E, s)` is proved (`curveL_zero_re_eq_one`); with it this
  is the error term `ψ_E(x) = o(√x log x)`, one log beyond. Mertens' product `∏(1 − 1/p) ~ e^{−γ}/log x` is proved
  (`RH.MertensProd.mertens_product`, `RH.DensityFabric.mertensProduct_holds`), so with the deep form alone the truncated
  product of a curve's densities at the centre falls like `(log x)^{−(rank + 1)}` (`curve_density_centre_deep`). Since 2027-01-01: if the asymptotic
  holds, its exponent is the rank (`RH.DeepCentre.deepRHCentre_exponent`, Goldfeld, proved), and it is Kuo–Murty's condition with nothing else assumed: the prime number
  theorem for the symmetric square is proved, from the Frobenius law inside OpenAI's rank proof (`RH.CurveSatoTate.symSquarePNT`,
  `deepRHCentre_iff_conrad`, join 843). What is open is that condition.

**3. Where the two targets meet.**

- **A Hecke object in Wilson's theory.** The walks of the shtuka have a gap from Ramanujan's bound; the step from the
  walks to the four-dimensional lattice is open, and the nine class inputs once offered for it carry no number theory
  (they are `DescentDecay`). In the theory with Hurwitz plaquettes a loop of width one carries a Hecke eigenvalue;
  nothing wider does.
  Since 2026-12-29, on constantterm/gln's accepted theorems, each wave's Frobenius elements are `SU(2)` links with `tr = a_p`, and the
  primes weighted by `e^{β a_p}` sample the one-link Wilson law at every coupling (`RH.GLnGalois.wilson_of_wave`); for `SU(N)` only its
  principal `SU(2)` (`principal_of_wave`). For every elliptic curve over ℚ, with no hypothesis, the primes sample the one-link law of the
  curve's angle group in log windows (`RH.CurveSatoTate.curve_wilson`, join 847); that the group is `SU(2)` for a curve without complex multiplication is not proved.
  `SU(3)` itself needs a form on `GL_3` with full group. constantterm/gln classify (induced, adjoint, full) but construct none, and
  Feit's rank-12 genus over `ℤ[ω]` has only pieces of dimension 1, 2 and 4. Loeffler's weight-`(3,3)` form on the rank-3 genus over
  `ℚ(√−7)` is full. That genus has two classes, `O_E³` and the Jacobian of Klein's quartic, and the form's normalised Frobenius classes
  lie in `SU(3)` (joins record §356). Their equidistribution on `SU(3)` is a case of constantterm/gln's Sato–Tate theorem, which holds for every geometric Galois
  representation of every rank (`RH.GLnSatoTate.wilson_of_law`, for every `SU(N)`, 2026-12-31, join 625); and since 2026-12-31 the form's group is proved to be all of `SU(3)` (`RH.SU3Form.loeffler_image`, `loeffler_wilson`, join 637), on those theorems and Loeffler's published form. As a named hypothesis (`SatoTateSU3`) it had made
  the classes sample the one-plaquette law of the `SU(3)` lattice theory, and the plaquette energy becomes a limit of the form's Hecke
  eigenvalues (`RH.LoefflerSU3.wilson_of_loeffler`, `energy_of_loeffler`, join 363).
- **Yang–Mills on a dynamical metric**: the statement in which the two targets are one. Classical and with one symmetric field it is proved: the radiation of
  every closed universe is an `SU(2)` field (`RH.GaugeUniverse.isGaugeUniverse_iff`, `every_universe_has_a_field`, join 642). The quantum theory is untouched.
- **The heat of the lattice and the thermodynamics of the holes.** Joined since 2026-12-25 by Gibbs's inequality on
  the lattice itself (`flipEntropy_le`). For levels thermal at one time and carried by the evolution, the thermal entropy at the
  energy they then have does not fall, in either direction of time (`RH.LatticeWork.gowdy_entropy_rises`, join 671). Open: that the evolved state is thermal, and any statement uniform in the
  number of points. The free lattice says which one to ask for: the flips and their entropy are uniform and the heat
  is not (`flips_not_heat`), and on the table a bound on the entropy does not bound the heat (`entropy_not_heat`).

**4. The object above rank 8.**

- The glue above rank 8 as one object over all primes and infinity (`RH.GlobalShtuka.GlobalShtuka`, a candidate
  definition; two hypotheses, `CountCL` and `DeligneDelta`, remained in its rank-16 picture; `CountCL` is Chenevier and Lannes's published Théorème V.2.2 (`RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published`), so what is left at rank 16 is Lehmer's `τ(p) ≠ 0`. `CountCL` is equivalent
  to the Hecke relation of one Siegel form, `SchottkyEigen`; with constantterm/gln's accepted theorems `CountCL` is
  the only one, `RH.GLnGalois.rank16_of_gln`; that repository was accepted by Sutherland's comparator on 2026-12-30, so `DeligneDelta`
  is proved elsewhere). Its rank-`8k` table `photonGenus` is proved not to be
  the genus of any lattices (`photonGenus_not_genus`), so above rank 24 the table of the actual lattices is still to
  be built. Since 2026-12-31 it has any finite set of primes as the legs of one modification (`RH.EveryLeg`, join 627); above rank 8 the counts of those legs in the genus are a hypothesis.
- That the rank-`8·4ⁿ` tower is the Barnes–Wall tower.
- The amplituhedron's canonical form for planes, `k ≥ 2` (for `k = 1`, `m = 4` it is defined and positive at the
  moment points, `canonical4_pos`); the wavefunction from the blown-up cosmohedron by the recipe of arXiv:2412.19881, (34)-(35),
  for every polygon (it is not the cosmohedron's own canonical form); for a tree diagram, the integral over the dual cone of the
  cosmological polytope (arXiv:2611.41424, (12)) as the tree's `Diagram.psi`.

**5. Between the two sets of proofs.**

- OpenAI's price and Alpöge's price as one structure (one direction is a theorem, `toFlat`), and their two product
  formulas as one statement.
- OpenAI's route to abc over number fields, now that Alpöge's proof is in the tree: its one step `NFProbes` at fields
  with several infinite places, where one improved block no longer gives a gain at every place. At one infinite place
  it is proved with the power 201 (`probesOnePlace_201`); the power 1 by that route would need probes other than
  OpenAI's forms.
- Proved in Alpöge's Lean, not built at this pin, so what rests on them is claimed as proved:
  Zilber–Pink (`ChebotarevOfBundle`, `ZilberPinkOfInput`; the bundle itself is proved), Serre's uniformity
  (`freyAB_full` takes `SerreUniformityRatAbove`), and Szpiro over the rationals (`szpiro_freyAB` takes
  `OverRationals`).
- `TunnellNeighbours p S` at every odd prime `p > 17`, which with `tunnell_difference` gives `GenusHeckeEigen` there;
  one certificate per prime is found by search, so the open part is a uniform argument.
- Not open, to be compiled: strong Birch and Swinnerton-Dyer over ℚ is a theorem in OpenAI's Lean, whose build here is deferred. What uses it, with their
  Cassels–Tate pairing on Ш, is proved and claimed here (`RH.StrongBSD.StrongBSD`, `CasselsTatePairing`).
- Not open, to be joined: Deligne's bound for `τ` from the Weil side is proved at every prime `p ≥ 5` in two halves. The tower
  identity is a theorem (`RH.TowerShape.towerLefschetz`), and from it Weil II on the surface `{4A³ + 27B² ≠ 0}` gives
  `|τ(p)| ≤ 2p^{11/2}` (`RH.RamanujanTau.ramanujan_tau_of_towerLefschetz`). The two rest on ports that define twenty of the same
  names, so Lean cannot load both and print one theorem until the names are told apart.
- The special-value formula behind Tunnell's criterion (`GenusRatioFormula`): the central values of the twists of
  `y² = x³ − x` as squares of the difference between two ternary lattices. With it, congruent numbers are decided by a
  finite count.
- A curve over ℚ of rank 33. A computation, not Lean (`scripts/rank33/`): the family behind the rank-32 record has a
  generic Mordell–Weil lattice of rank 17 and determinant 1152, recovered with 17 integral sections, and the record's
  32 points are those 17 and 15 more of its own fibre. Elkies' sieve over the fibres was calibrated, putting the two
  known rank-32 fibres at z = 8.2 and 9.1 over the primes to 10⁶ against at most 3.8 for 2000 random fibres, and then
  stopped in favour of a derivation: base change along a double cover branched at the roots of a quadratic `f` gives
  rank `17 + r_f` over `ℚ(s)`, `r_f` the rank of the quadratic twist over `ℚ(T)` (at most 20), so `r_f ≥ 16` gives
  rank 33 over `ℚ(s)`, and Silverman's specialization theorem then gives infinitely many curves of rank 33 over `ℚ`.
  Computed: the hole code of `L/2L` and the sections of the twists, grouped by `f` (`twist_*` in the same folder);
  every one of the 41,583 hole quadratics adds exactly one, and Rosen–Silverman over 223,028 small twists adds none
  (mean 0.00, sd 0.06), so this base change gives 18, not 34. Active holes do not predict rank, the full 2-descents on
  the record were stopped with no output, and all runs stopped on 26 December
  (`intake/raw/plans_2026-12-25/rank33_search/NOTES.md`).
- Mazur and Ribet's statement (`MazurRibet`); the end of the Fermat route does not need it, since OpenAI's Beal proof
  gives it in the tree.
- Not open: the `L`-functions of a variety in every degree, with factors at the bad primes. OpenAI proved Hasse–Weil in Lean for every smooth proper variety over a number field (31 December 2026; named
  here, not built), and the zeros of each `L` with `Re s > m/2` are on `Re s = (m + 1)/2` (`RH.VarietyZeros.variety_zeros`). Left: that `L(E, s)` as the tree defines it is the case of a curve in degree 1;
  and the count of points on a singular cubic (`pⁿ − a_pⁿ` nonsingular ones over `𝔽_{pⁿ}`) is not the motive's factor: it would add `∏_{p | N} (1 − p^{−s})`, zeros on `Re s = 0` only.
  The symmetric powers of an elliptic curve have their zeros on the line on constantterm/gln's theorem (`RH.GLnHasseWeil.curve_symPow_zeros`).
- Schanuel's theorem is proved in OpenAI's Lean (`OAI.NumberTheory.Transcendence.schanuel`). That proof is not compiled here, so in this tree it is a
  named statement (`RH.PhaseIndependence.OAISchanuel`), and three consequences follow from it (`RH.FourRows.schanuel_root`): logarithms of
  algebraic numbers that are independent over ℚ are algebraically independent, and so are `e` and `π`, and `π` with the logarithms of the primes.
- **A mass from the network.** `α⁻¹ = 137.0359991494…` is derived from the network at 167 and matter's sea on the roots of `E₈`, and it is the strength of Maxwell's equation in the action on the 24 ways if the open waves of a cell hold one unit (`RH.OneLagrangian.light_between`, join 905); with the thesis's table of corners for the last term it is `137.0359990839999978500…` (`RH.AlphaNetwork.alpha_from_network`, `alpha_of_waves`). The 137 are the patterns of a cell that this light can carry (`light_137`, join 897). That they hold one unit is that no light is lost, and the sharing is that of one photon with the most room (`alpha_most_room`, join 901). The network is inside the cell and not among its ways (`not_among_the_ways`, `out_or_inside`, join 902). From its premises to the number it is one theorem, `RH.OneLagrangian.alpha_chain` (join 965). Open, its premises: why a site has a network inside whose walks of six steps are as many as the patterns of its cell, and why a step there costs light what a way out does; why matter goes by the roots, with its sea on `D₄`'s ways (join 904); why its hop comes with one step of the whole sea, on one walk; why `δ` stands beside the 137. Open besides: why each invariant stands at its corner of that table, and the mass of any particle.
  While `E₈`'s family symmetry keeps the coupling the up quarks have squared masses `0, m², m²` (`RH.FourColours.up_quarks`), so it has to be broken in the coupling itself.
- The coupling of light, without the corner table. The equation `β = 137 + Tr[B (β − B)⁻¹] + 1/240` at level 167 says the inverse coupling is a
  bare value plus the mean number of steps of walkers who pay the coupling at every step; it has one solution,
  `137.036032 < β < 137.036033`, which is not the measured `137.035999177(21)`, and every `β > 3` is the dressed value
  of exactly one bare value, so the walks select none (`steps_is_mean`, `light_at_167`, `not_measured`,
  `every_coupling`).
