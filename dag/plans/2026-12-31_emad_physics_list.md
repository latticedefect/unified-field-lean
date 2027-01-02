# emad-ii/physics beside our tree: the list

Tom, 2026-12-31: "look at this and see what we can mine", "don't we have this? you didn't serach well", "keep reading both please", "you can make a list of things".

Source: https://github.com/emad-ii/physics at `d4ce3d181` (Emad Mostaque; Lean 4.35.0). Read: `CASCADE.md`, `Musings.md`, the five files of `docs/`, and the statements of most of its Lean files (some lists were cut short); not every proof.
No `sorry` and no declared `axiom` by text search; its CI passes on that commit; not built here. Its headline ("one consistent inference entails one law") uses the inference only to say that something exists. The content is in the six equations and the files below.

Marks: **[have]** ours says it, or more · **[join]** both halves exist, the join does not · **[new]** not found here after a search by object · **[leave]** true, no use seen here.
"Not found" is the result of a search on 2026-12-31, not a proof of absence.

## A. The one that touches an open row

1. **[done 2026-12-31: `Vendor/Whole/Dec31/GaugeUniverse/`, `RH.GaugeUniverse`, join 642] A gauge field that holds up a closed universe.** Their `YangMills.reduction`, `GaugePulse.solves`, `StaticCylinder.compatible`, `ExpandingCylinder.rigidity`. An SU(2) field `Aᵢ = a γᵢ`, the same at every point of the three-sphere, obeys `a'' + 4a(a − 1)(2a − 1) = 0`. Its stress is isotropic, and it solves Einstein's equation with `Λ` on a closed universe.
   - Ours: `RH.GravityLaw.Friedmann.einstein_iff_turning`, `static_universe_iff`, `static_universe_iff_extremal` (`Dec24/GravityLaw/Friedmann.lean`). The matter there is a radiation fluid `ρ₀/a⁴` with no field named.
   - The join (now in Lean, for every closed universe): put `φ = 2a − 1`. Then `φ'' = −2φ(φ² − 1)`, a double well, and `E = φ'² + (φ² − 1)²` is constant. So the field is radiation with `κρ₀ = 3E/2` in their normalisation. Every closed universe of ours (`K = 1`) with that radiation constant is then a solution of the Einstein–Yang–Mills equations.
   - Check: their static solution has `Λ = 3/2`, `κρ₀ = 3/2`, radius 1. Our condition `(3K)² = 4Λ·8πGρ₀` reads `9 = 9`, and `static_value` gives `c² = 1`. By `static_universe_iff_extremal` it is the extremal hole. Their expanding solution `a² = 1 + e^{√2 t}` satisfies our constraint.
   - Where it goes: `LIVE_PROOF.md` C7, "the half of C7 on a dynamical metric is untouched". This would be a first theorem there. It is classical, with one symmetric field: it says nothing of the quantum theory or the gap, and C7 stays open.
   - Work: the left-invariant frame of the three-sphere in our chart (`chart K`), the field's stress equal to `radiation a 1 ρ₀`, then `einstein_iff_constraint` for a universe that moves and `einstein_iff` for the static one.

## B. Short joins

2. **[done 2026-12-31: `RH.ThesisCh8.charges_cancel`, in `Generations.lean`] Charges cancel on our own generation.** Theirs: `Determination` (linear and cubic charge traces), `Gauge` (`3/8`). Ours: `RH.ThesisCh8.gen16`, `t3`, `hyp`, with the charges proved, no sum over them found. Computed on our `gen16`: `∑Y = 0`, `∑Y³ = 0`, `∑Y T₃² = 0`, `∑Y` over the triplets `= 0`, `∑T₃²/∑Q² = 3/8`. Four `decide`s.
3. **[done, `RH.CascadeBoxes.sphere_one_pole`] No second pole.** Theirs: `smooth_closed_selection`. If `1/P(−Δ)` is reflection positive, `P` has degree 1. Ours: `RH.TurokRecent.two_pole`, `GhostField.krein_index`, `born_negative`, `LogConvexGap`. Also ours: `RH.TurokRecent.ghost_pole` (the two poles come with opposite signs), and reflection positivity makes a correlator log-convex (`Dec18/SethWilsonNotes/Seth/YMCentre/Reflection/ConnectedSliceRP.lean`, `connSliceCorr_logConvex`). Missing: the one statement joining them.
4. **[have] An exact gravitational wave.** Theirs: `VacuumWave`, `ds² = η + [A(u)(x² − y²) + 2B(u)xy] du²` is vacuum for any `A`, `B`. Ours: the Gowdy metrics are exact gravitational waves (`wavy_isVacuum`; all of them followed by the quantum lattice, `everyVacuum_rate`). Theirs is the case of constant `k` of `ricci_ks_eq_zero`, where the hypotheses come down to `□H = 0`. Also `planeWave_vacuum_iff`, `spin_two`, `waves_focus_as_matter`, `waves_part`. Nothing to write. (First marked as missing; corrected the same day.)
5. **[done, `RH.CascadeBoxes.one_observer`] What one observer cannot know.** Theirs: `VacuumWave.branching`, two vacuum solutions equal along an observer's whole past and different after. Ours: the domain of dependence in `HoleLimit.lean`. Our Kerr–Schild theorem is enough to build it on; the statement itself was not found here.
6. **[have] The trace-free half of Einstein's equation.** Theirs: `Backreaction.coupled`, `FixedLambda.matter`, and the nine null measurements. Ours, `Dec30/WaysJoins/LightEinstein.lean:100`: a source is conserved and Einstein's equation holds along every light direction, exactly when the whole equation holds with some constant `Λ`; on the 24 ways, `ThesisDirac/WaysEinstein.lean:345`. With `schur`, `covDiv_einstein`, `source_conserved`.

## C. New here

7. **[done, `RH.CascadeBoxes.only_four_all`, `RH.TorsionForms.only_four_lorentz`] Only in dimension four do the allowed curvature equations share one vacuum set.** `uniform_uniqueVacuum`, `uniform_only_four`. From five on a quadratic curvature term gives a second one. Dimensions 1 to 3 fall out partly by how the class is defined. Ours on four, different statements: `dimension_pull`, `third_is_einstein`. Nothing open here needs it.
8. **[done on our lattice, `RH.LeadJoins.gravity_not_counted`, `counts_iff`] Constant in time is not thermal.** `StationaryCoherence`: a stationary state with every occupation table equal to the thermal one, which is not thermal. The two arrangements `{2,5,7,8}` and `{3,4,6,9}` have one energy, 28, and the coherence between them is not seen by counting. Ours: `gibbs_le`, `gibbs_eq_iff` (the thermal law is the one of largest entropy), about laws of levels and not states.
9. **[leave: needs his spectrum] One- and two-mode fluctuations fix the thermal state**, given all symmetries of the evolution. `ThermalReconstruction`. The step is arithmetic: every sum of three gaps is again a gap.
10. **[done 2026-12-31: `Vendor/Whole/Dec31/DeSitterHole/`, `RH.DeSitterHole.isEinstein_hole`, `two_horizons`, join 665] The Λ > 0 hole as a metric.** `Gravity` (Kottler, and with charge). Ours: its radial function for either sign (`TurokRecent.mirror_radial`), and the metric for negative `Λ` (`AdsHole.isEinstein_hole`). Repeating `AdsHole` with `−r²/L²` should give it.
11. **[done, `RH.LeadJoins.across_iff`] The duality form of Einstein's equation.** `PatchConnection.dual_iff`: the trace-free part vanishes exactly when turning the internal plane and turning the spacetime plane agree. Ours has self-dual holes (`SelfDualKerr`), not this equivalence.

## C2. From the files not read the first time (Tom, 2026-12-31: "anything else we should be getting from it")

22. **[done 2026-12-31: `Vendor/Whole/Dec31/FamilyCoupling/`, `RH.FamilyCoupling.one_coupling`, `masses`, join 649] The three families have one coupling, and it is antisymmetric in the families.** Theirs: `Reflection/Identifications.rigidity`, `Reflection/Consequences.automatic`, `uniform`. A cubic coupling of the 81 = (27, 3) roots that the neutral `A₂ × E₆` keeps is one number times E₈'s own sign, it changes sign when two entries are exchanged, and each root couples to 20.
    - Checked on **our** split (`Generations.lean`: the outside `A₂` on coordinates 0, 1, 2), by computer first: 1,620 ordered triples with `x + y + z = 0`; exactly 1 invariant coupling, no contradictions; 20 partners for each root.
    - What follows (now in Lean, `masses`): the coupling of families `a, b` through a Higgs value `v_c` is `ε_abc v_c`. An antisymmetric 3 × 3 matrix has determinant 0 and the values `0, ±|v|`: one family without mass and two of equal size. So E₈'s own coupling cannot give the measured masses; what does must break this symmetry. That bears on chapter 8's masses.
    - Ours: `gen16`, `gen10`, `singlet_root`, `charges_cancel`. No cubic coupling, by any name searched.
23. **[done 2026-12-31: `Vendor/Whole/Dec31/LatticeWork/Work.lean`, `RH.LatticeWork.gowdy_work_identity`, join 670; the converse for every final spectrum is his only] The work identity (Jarzynski), as an equivalence.** Theirs: `Statistics.jarzynski_iff`: `⟨e^{−βW}⟩ = Z'/Z` for every final spectrum exactly when the columns of the transition matrix sum to one. Ours: the first law and Gibbs's inequality (`GibbsSum`), and for the lowest state what the running coupling can give, at most the drop of the lowest energy (`RootIILimit/HeatDrop.lean`, `heat_ceiling`, `sudden_heat`); unitary gives rows and columns summing to one for finite matrices (`RHLinalg.normSqMatrix_mem_doublyStochastic_of_unitary`). The identity above zero temperature was missing and is now there.
24. **[done, `LeadJoins/Collisions.lean`] What collisions keep.** Theirs: `KineticFlow.invariants`, `equilibrium`: collisions balance exactly when the log odds are `a + b · energy`. Ours: `gibbs_eq_iff`, from the side of entropy.
25. **[done, `RH.CascadeBoxes.sphere_positive`] Free field on the sphere is reflection positive.** Theirs: `Spectrum.reflection_positive`, every dimension from 2. Ours: reflection positivity of the lattice (`OpenaiLawBridge`). It is the positive half of item 3.
26. **[have] Newton's law, Smarr's formula, the first law of the hole.** Ours: `Linearised/Newton`, `Horizon.smarr_of_metric`, `first_law_of_metric`, with spin. Theirs adds error bounds for the slow limit, and that the first law forces `S = A/4G + C`.
27. **[Schrödinger done 2027-01-01 for our lattice and our Dirac operator, `RH.SchrodingerJoin`, join 819; the rest leave] Schrödinger as the limit `c → ∞`, viscosity from a two-speed gas, the width 8 forced by an integral reflection**: proved, no use seen here.

## D. We have it

12. **[have] Constant `Λ`**: `RH.GravityLaw.Identities.schur`, every dimension from 3.
13. **[have] Modes of the three-sphere**: `modes_count`, `modes_frequency` (their "shift" 2 on the four-sphere is the same conformal coupling `R/6`), `light_count`, `weyl_count` (lowest Weyl frequency `3/2`), with completeness (`Dec28/RadiationEntropy`). Ours has light and the gas as well.
14. **[have] Finitely many directions fix a symmetric tensor**: `RH.ThesisDirac.quad_inj`, on the 24 ways of the lattice. Theirs: nine boosted observers and one at rest.
15. **[have] First law, Bose and Fermi gases**: `gas_first_law`, `gasEntropy_boltzmann`, `hasDerivAt_gS`.
16. **[have] Two polarisations of helicity ±2**: `spin_two`.
17. **[have] Three families in E₈**: `RH.ThesisCh8.gen16_roots`. Theirs is the same kind of split, `A₂ × E₆`, 81 = 3 × 27, with the `A₂` placed elsewhere (checked on the 240 roots).
18. **[have] Thermal vacuum of an accelerated observer**: `Bogoliubov/Rindler.unruh`. The de Sitter form `T = H/2π` was not searched to the end.

## E. Leave

19. **[leave] `P/Q² = A/4`**: `4π` over `(2/r)²`, an identity of units. Their `no_area` and `HorizonModes.fixed_clock` prove that their occupation tables have no area law at a fixed temperature.
20. **[leave] Fourteen events, nine hidden coordinates, the pulse**: proved, and particular to their eight modes.
21. **[leave] The entailment theorem and the 128 first entries**: about how the six equations are packaged.

## Order

1 and 2 are done. 4 and 10 are repeats of files we have. 3 and 5 as they are wanted. 7, 8, 9, 11 only if something here comes to need them.

## C3. From the files read on 2027-01-01 (Tom: "I feel there is more to explore in the cascade repo")

Read: the newer `Musings.md` and the docstrings of about 60 Lean files that no list named; statements and headlines, not every proof. His last two commits change the guides only.

28. **[done 2027-01-01, `RH.EightReflection`, join 791: his mirror is a root of our E₈ on three colours and time; the two fours are two counts] Why eight, and why two routes give four.** Theirs: `Reflection/Return.closed_iff`, `first_order`: the mirror of the average keeps the half-spin lattice only at width 8, and 8 = (3 + 1)·2. He asks why this agrees with "only in four". Ours: `RH.ColourTime.eight`: three colours and time, each with a sign; `only_four_all`, `across_iff`. Folder `Jan01/EightReflection/`.
29. **[done 2027-01-01, `RH.ClosedSums`, join 796] What a closed universe cannot hold.** Theirs: `Waves.feedback`, `Feedback`, `MassivePair`. Ours: `total_flux_zero`, `rootIIVacuumUnfolded`, `SliceGaussLaw`, `no_net_flux`. Folder `Jan01/ClosedSums/`.
30. **[done 2027-01-01, `RH.ClosedSums.reads_weyl`, `same_hole`, join 796] The mass is in the ten numbers Ricci does not see.** Theirs: `MassReading.static`, `Horizons.horizon_reading`. Ours: `vacuum_ten`, `hands_curvature`, `hand_values`. Same folder.
31. **[done 2027-01-01, `RH.FromSymmetry.natural_einstein`, join 803] Einstein's equation from naturality alone.** Theirs: `Physics/Cartan/` (7 files): a response that commutes with restriction to fewer directions is a polynomial, and Lorentz symmetry then leaves Einstein's equation and zero torsion. Ours, `only_four_all`, starts from responses that are already forms; his start is wider.
32. **[done 2027-01-01, `RH.Friction.kinetic_limit`, `viscosity_every_level_free`, join 809] Friction from exchange.** Theirs: `Transport.slow_branch`, `kinetic_limit`, `ResolvedTransport.taylor_green`: two streams that exchange quanta give a slow mode with a viscosity. Ours: the vortex files, `Collisions.lean`.
33. **[done 2027-01-01, `RH.OneConstant.one_constant`, `light_reads`, join 808] Two stress laws with one constant between them, and the trace that fixes it.** `FixedLambda`, `Backreaction`. Ours: `schur`, `einstein_from_light`.
34. **[done 2027-01-01, `RH.OneConstant`, join 808; the table of answers is in `Jan01/OneConstant/NOTES.md`] His open questions that our theorems may answer**: a quantum state of geometry (Root I, Root II); what one observer can recover (`one_observer`); which entropy goes with the vacuum's temperature (`entropy_forced`, `area_is_shannon`).
35. **[done 2027-01-01, `RH.CascadeScout`, join 795] Scout**: every file of his that no list named, read whole against our tree. Folder `Jan01/CascadeScout/`.

### What the scout found, real and missing (2027-01-01; statements checked in `Jan01/CascadeScout/NOTES.md`)
36. **[done 2027-01-01, `RH.FourColours.matter_glue`, `charge_colour`, join 810] The four colours of E₈ are family, colour, left and right**: electric charge is the colour digit over three (`e8_glue` with `gen16`; `3Q ≡` colour digit, checked on the 240 roots). With it: breaking E₆ to SO(10) frees the numbers of the one coupling (7 in place of 1, `seven_couplings`; the scout's 16 was for a finite group) and not its shape.
37. **[done 2027-01-01, `RH.SphereWaves`, join 811] Waves on the three-sphere**: the static gauge field of `GaugeUniverse` is the connection of the two lowest waves; fourteen of the 24 ways see everything up to the quadrupole and thirteen never do; the graviton's count `ν² − 4`; the Euler factor of a prime as light in a closed universe.

## C4. The third round (Tom, 2027-01-01: "keep mining the cascade repo")

His repository has one newer commit than the copy read (`09ff338`): guides only. What is left is of two kinds: folders the scout read by docstring only, about 35,000 lines, now to be read whole; and the open ends of our own results on his leads. Each item is one folder read whole and one open end closed on our objects.

38. **[done 2027-01-01, `RH.TwoWorlds.gravity_apart_iff`, `primes_are_a_gas`, join 824] Worlds side by side, and a world of many quanta.** His `Physics/Thermal`, `Physics/Quantum`, `Physics/Inference`. Ours has systems side by side: `prodBasis`, `tensorU`, `manyFlow` (`ManyPoints/{Product, FreeEvolution}.lean`), and the gas of primes (`@primongas`). Open end: joining them to `RH.FrontPage.World`, and when a coupled warm state is a product.
39. **[done 2027-01-01, `RH.TorsionForms.spin_bounce`, `cartan_empty`, `only_four_lorentz`, join 836] Torsion, and forms in any dimension.** His `Physics/Cartan`, `Physics/Dimension`, `Physics/Frame`. Ours has torsion (Tom: "we have torsion"): `RH.TorsionBounce` (`Dec29/TorsionBounce`, the universe that spin turns round, its term put in as a fluid), `christoffel_unique` (`BianchiNine/Frame.lean`), `spinConn` and `t_torsion` (`Dec26/DiracTwistor`). Open ends: that term from the law itself, torsion fixed by spin and zero without it; a form in `n` dimensions is a sum of responses of orders up to `(n − 1)/2`, so that `only_four_all` stands on symmetry alone.
40. **[done 2027-01-01, `RH.SphereField.observer_warm`, `closed_universe`, join 825] The free field on the sphere.** His `Physics/Scalar`, `Physics/Spinor`, `Physics/Analysis`. Ours has the temperature `H/2π` (`RH.CascadeBoxes.balanced_iff`, `temperature`) and the positivity (`sphere_positive`, `sphere_one_pole`). Open end: the Hilbert space and the clock between them, heat balance in our sense, and whether it is one of our worlds.
41. **[done 2027-01-01, `RH.Leptons.electron_is_down`, `same_levels`, join 820] What his thirty cascade files hold for our E₈.** His `Physics/Cascade`, `Reflection`, `Determination`. Open ends of join 810: the charged leptons and their partners; what a neutral Higgs value can do for down quarks and leptons at once.
42. **[done 2027-01-01, `RH.TurningLambda.isEinstein_turning`, `sum_entropies`, join 827] A turning hole with `Λ`.** His `Derivations/` on holes, tides and moving observers (`Horizon*`, `GravityFlow`, `RelativeFlow`, `Curvature*`, `Tidal*`, `Trace*`), `Limits`. Open end of join 808: Kerr with `Λ`, that it solves the equations, its horizons, and the entropies with spin.
43. **[done 2027-01-01 at levels 11, 17, 19, `RH.CurveFluid.curve_fluid`, join 821] One curve, all primes, one fluid.** Open end of join 809: the eigenvector of the supersingular networks that belongs to a curve, the same at every prime, and the product of its viscosities as the product of Birch and Swinnerton-Dyer. His `Derivations/{Transport, KineticFlow, CollisionOrbit, BeatSpectrum, BeatMass, AdvectedFlow, ResolvedTransport}`.

## C5. The fourth round (Tom, 2027-01-01: "keep mining the cascade repo")

His repository is at `09ff338`, guides only since the copy read; no new Lean. About 38 of his files were named in none of our notes. Their statements and docstrings were read now, not every proof.

44. **[done 2027-01-01, `RH.Pauli.shy_filled`, `hole_spin_half`, join 849] Fermi's law and a hole's radiation of massless spin ½.** His `ThermalProbe`, `ThermalTrace` (occupations of eight modes). Ours had the law as a definition and the hole's spin ½ with two hypotheses.
45. **[have] Tides in every frame fix the curvature; the mass from them without a direction.** `TidalScan`, `TidalOrbit`. Ours: `Dec31/CascadeBoxes/TwentyNumbers.lean`, `RH.ClosedSums.reads_weyl`.
46. **[have] A plane wave with any profile; only four dimensions; the closed universe with radiation.** `WaveSymbol`, `OneVacuum`, `ScaleRigidity`, `Cylinder`, `SourceEvolution`. Ours: `wave_vacuum`, `only_four_lorentz`, `RH.GaugeUniverse`, `Friedmann`.
47. **[leave] His eight modes and one doublet**: `GaugeFeedback`, `BeforeProjection`, `AmbientOrbit`, `Doublet*`, `Hidden*`, `Signed*`, `ChargedFlow`, `RotatedPair`, `SlotOrbit`, `Coherence`, `ClockProjection`, `InverseSource`, `StepSix*`, `ThermalGeometry`, `FibreDynamics`, `ModeReading`, `ConnectionIdentity`, `Joint`, `CrossChecks`, `BeforeReading`, `HiddenAlgebra`, `Bridge/Carriers`.
48. **[leave, small] The motion of the whole fluid cannot be read from relative velocities**: `FluidProjection`, a vortex with a drift.

## C6. The fifth round: his subjects against our front page (Tom, 2027-01-01: "keep mining the cascade repo", "so wire them up")

His `main` is still at `09ff338` (seven open pull requests and the branch `challenge/cascade` hold new Lean: see the last section of `2026-12-31_emad_structure_map.md`). His table of subjects was set beside `Physics.lean`. On it and not on our page: Maxwell's equations, charge conservation, the Lorentz force, the third law; Newton, Kepler and Friedmann; the charges of one family. We had all of them, in different folders.

49. **[done 2027-01-01, `RH.OneLagrangian`, join 879] Light, charge and force.** His start from a spin equation on the three-sphere (`Cascade/Maxwell`) and from Hamilton's equations (`Limits.trajectory_iff`), in two places. Ours from one action on the 24 ways, and on the front page.
50. **[done 2027-01-01] The third law on the front page**: `RH.CascadeBoxes.third_law`.
51. **[done 2027-01-01, on the front page] Newton, Kepler, Friedmann and the charges**: `RH.ShrinkingPair.einstein_gives_the_pull`, `kepler_third` (join 846), `RH.GravityLaw.Friedmann.einstein_iff_turning`, `RH.FourColours.charge_forced`, `RH.ThesisCh8.charges_cancel`.

## C7. The seventh round: his open pull requests (Tom, 2027-01-01: "now mine his open branches")

Read: pull requests 4 to 11 and the branch `challenge/cascade`, statements and docstrings of every new Lean file, not every proof, not built here. Searched here by object before marking. Marks as above.

52. **[done, `RH.MatterFalls.grain_geodesic`, `light_goes_straight`, `pressure_pushes`, `law_falls`, join 951] Matter falls freely because Einstein's equation holds, exactly.** `DustMotion` (PR 10). Ours has it to first order only (`newton_acceleration`, `einstein_gives_the_pull`). Target: any dimension, dust, light and a fluid with pressure, and from the law `Φ` of `OneThread`.
53. **[done, `RH.MatterFalls.weigh_alike`, join 951] One coupling for all matter that trades energy.** `CommonCoupling`, `MassExchange`. Ours has the conservation (`source_conserved`, `constant_iff`).
54. **[done, `RH.WeakMasses.masses`, `light_free_iff`, join 951] The masses of `W` and `Z`, and light without one.** `ElectroweakMass`. Ours has the charges of `E₈`'s two Higgs doublets (`gen10`, `exotics`) and `SU(2)` on the torus (`HiggsTorus`). Target: any number of doublets.
55. **[done, `RH.MatterFalls.every_universe`, `carries_iff`, join 951] A scalar field that holds up a universe.** `MassCosmos`, `StablePotential`: one potential made for one solution. Target: which universes a scalar can hold up at all.
56. **[done, `RH.MatterFalls.star_mass`, `lighter`, and the other two equations, `star_iff`, `balance`, join 951] The mass of a star is what is inside it, and less than its parts.** `ActiveMass`. Ours has the outside (`isEinstein_hole`, `lapse_forced`).
57. **[done, `RH.WeakMasses.warm_group`, `charge_from_warmth`, join 951] The gauge group is the symmetry of a warm state.** `BeforeProjection.ThermalGauge` (`challenge/cascade`). Ours has the group as what commutes with hypercharge (`commutes_iff`) and Fermi's law (`shy_filled`).
58. **[done, `RH.EightReflection.pair_returns_iff`, join 951] Eight from a finite return.** PR 7 (by mxcl): a pair reversed and the mirror of the average come back only at width eight. Ours: `keeps_iff`, from the lattice.
59. **[have] One mass from three readings.** PR 5, `any_three`. Ours: `Leptons/OneMass.lean`.
60. **[have] The horizons of a hole with `Λ`, three cases.** PR 4, `horizons`. Ours: `static_iff`, `two_horizons`, `RH.TurningLambda.three_horizons_iff`.
61. **[have] Bell's inequality broken.** PR 10, `VacuumBell`, `1 + √2` in the field's vacuum. Ours: `2√2`, `chsh_golden`, in an entangled state on the network at 167. In the vacuum of a field: not here, and no use seen yet.
62. **[have] Only four, for spacetimes of any dimension.** PR 11: the public statement no longer types the spacetime as `ℝ⁴`. This closes the gap of `DimCheck.type_fixes_dimension` (`checks_2027-01-01/`), which holds for `main` and `challenge/cascade`. Ours: `only_four_lorentz`.
63. **[leave] His limits of his own law** (PR 10, `docs/Necessity.md`, `docs/SharedMass.md`): family masses, the mixing angle and the scalar's dependence are free. Same for ours: `RH.FamilyCoupling`, `FourColours`.
64. **[leave] His eight modes and signed kernel**: `FamilyTrace`, `KineticNormalization`, `BeatCalibration`, `ScalarPulse`, `ScalarFluctuation`, `RadialFreedom`, `MassResponse`, `SharedDoublet`; the score's other metrics and the rank 59 of PR 4; the shorter proofs of PR 8; the scope review of PR 6.
