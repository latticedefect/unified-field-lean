# Reader D: fresh_start 41–50 and notes_summary.md against the tree of 2027-01-01

Read whole: the eleven notes, LOOKED_AT.md, LIVE_PROOF §2 and its status list. Statements below were opened in the Lean source; nothing was built.
Paths are relative to /Users/tomblackburn/Developer/unified-field-lean. `VW` = `Vendor/Whole`.
"[gln]" = rests on a named statement from constantterm/gln (accepted Lean, not built here). "[OpenAI]" = rests on OpenAI's named statement.

## 1. Claims

### The Yang–Mills gap (41, 43, 45, 46 §8.3)

| note:line | claim | status | Lean, path:line | why |
|---|---|---|---|---|
| 41:94, 43:71, 45:186 | `(q+1) − 2√q = (√q − 1)² > 0` is the gap of the q-isogeny operator | IN LEAN | `RH.ThesisCh9.tower_gap` VW/Dec30/ThesisCh9/GapFloor.lean:180; `RH.PastExtremal.every_level_root` VW/Dec27/PastExtremal/Root.lean:144 | Every prime level, every prime ℓ, no hypothesis. Stronger than the note: `(√ℓ−1)²` is the greatest lower bound over all levels, not only a bound |
| 41:88–98, 43:76, 45:337 | the Yang–Mills gap is a corollary of Deligne | IN LEAN, CORRECTED | `RH.PastExtremal.uniformGap_iff_root` VW/Dec27/PastExtremal/Root.lean:230; `RH.OneTheory.open_gap_iff` VW/Jan01/OneTheory/Everywhere.lean:68; `RH.VolumeRoot.exchange_fails` VW/Jan01/VolumeRoot/VolumeRoot.lean:128 | The gap of the 4D lattice **is equivalent** to the same inequality (`hole² < 4q` above the vacuum) at one `q > 1` for all large volumes. So the form is right. It does not follow from Deligne: `exchange_fails` has steps that are each a strict root and share no `q` |
| 41:97, 45:80 | q = 3 is SU(3), gap 0.536 | REFUTED (as an identification) | `RH.HeckeAngleLaw` (December item 10: the angle law is SU(2) at every q). Where SU(3) does occur: `RH.SU3Form.loeffler_image`, `loeffler_wilson` VW/Dec31/SU3Form/Full.lean:175, 273 [gln + Loeffler's published form] | SU(3) is the group of a rank-3 form over ℚ(√−7), whose primes sample Wilson's one-plaquette law of SU(3) at every β |
| 43:204–210 | open theorem: as p → ∞ the q-isogeny theory converges to continuum SU(3) on ℝ⁴ with the gap inherited | IN LEAN, CORRECTED | `RH.SerreLaw.traceLimit_supersingular` VW/Dec28/SerreLaw/Joins.lean:85; `tower_gap` GapFloor.lean:180; `RH.ThesisCh9.pair_decouple` Joint.lean:42 | The p → ∞ limit is now computed. The normalised traces tend to those of the (ℓ+1)-regular tree, the gap tends down to exactly `(√ℓ−1)²`, and two primes become independent. There is no ℝ⁴ and no gauge field in that limit |
| 45:213–227 | the gap 0.536 is independent of a, so it survives a → 0 | REFUTED | `RH.ThesisCh9.root_q_tendsto_one` VW/Dec30/ThesisCh9/RootFrame.lean:150; `prime_root_mass` :133 | A gap fixed per lattice step is a mass ∝ 1/a. Roots whose states have ratio → 1, as a continuum limit needs, force q → 1, not q = 3 |
| same | (repair) let one Hecke step span b lattice steps | IN LEAN, hypothesis carries the gap | `RH.ThesisCh9.blocked_root_two` Blocked.lean:91; `rootTime_bounded_iff` BlockedRunning.lean:100 | Given `UniformGap`, a block with `bδ > log(3/2√2)` is a strict root at q = 2. The block time stays bounded in physical units iff the physical gap stays positive. It restates the open input |
| 41:132–134, 45 (existence on a lattice) | the gauge theory has Δ > 0 | IN LEAN for the 4D Wilson lattice at strong coupling | `RH.CurvatureGap.gap_ranges` VW/Dec31/CurvatureGap/Gap.lean:64; SU(2) `RH.PatchWide.uniformGap_wide` VW/Dec29/PatchWide/Gap.lean:269 | See section 3 |
| 45:136–150 (OS-3) | reflection positivity | IN LEAN on the lattice; the limit is open | `RH.OpenaiLawBridge.wilsonExpectation_reflection_nonneg` VW/Dec24/OpenaiLawBridge/Slice.lean:331 | On Wilson's lattice at every β ≥ 0, not from the Brandt masses. The Brandt version is a one-point model (`reflection_167`, VW/Dec31/ThesisCh9/Continuum.lean) |
| 45:162–173 (OS-5) | the gap gives exponential clustering | IN LEAN | `RH.TransferCluster.uniformGap_cluster` VW/Dec24/TransferCluster/VacuumCluster.lean:127 | Uniform in the volume, in Euclidean time, from `UniformGap` |
| 45:177–186 (OS-6) | unique vacuum from Perron–Frobenius | IN LEAN | `HasRatio` inside `gap_ranges`; networks: `RH.ClosedSums.family_joined` VW/Jan01/ClosedSums/Networks.lean:75 | |
| 45:121–134 (OS-2) | E₈'s 7-design gives Euclidean invariance to degree 7, and full invariance in the limit "is known" | IN LEAN, CORRECTED | `RH.WaysJoins.e8Shell_isDesign_seven` VW/Dec30/WaysJoins/RoundEinstein.lean:50; `RH.DimensionVelocity.e8Shell_isDesign_iff` VW/Dec29/DimensionVelocity/LehmerDesigns.lean:344 | Every shell of E₈ is a 7-design; the n-th is an 8-design iff τ(n) = 0. So the first breaking of roundness is Ramanujan's τ. Nothing in the tree turns this into covariance of a limit |
| 45:152–160 (OS-4) | symmetry because traces are cyclic | NO CONTENT | – | Cyclic is not symmetric |
| 46:453–455 | Wilson's area law is open at field level | IN LEAN at strong coupling | `RH.CurvatureGap.wilson_loop_area` VW/Dec31/CurvatureGap/Loop.lean:458 | Every SU(N), N ≥ 2, 0 < β < N²/24, explicit constant. New since December |
| 46:387–398 | colour-neutral states must fill one of 7 blocked modes, so there is a gap | NO CONTENT | – | Rests on the blocking, refuted below |
| 46:216–220 (§4) | time along the body diagonal; the slices are close-packed FCC layers | IN LEAN in 4D; the "+1 mode" is not | `RH.CrystalStep.layer_fcc` VW/Jan01/CrystalStep/Vacua.lean:52; `twelve_steps` :68; `wave_decay` Waves.lean | ℤ⁴ with time along (1,1,1,1): each layer is the FCC crystal with its twelve neighbours, and with SU(3) flux no small gluon wave runs free. No theorem has a seventh blocked mode |
| 43:278, 48:336–347 | Ihara's zeta is the Kazakov–Migdal partition function | IN LEAN for the determinant; the integral is NEW, PROVABLE (N3) | `RH.IharaKM.gKM_det_eq_ihara_vendored`, `gKM_unitary_vendored` Vendor/Nov11/IharaKM.lean:370, 399 | The ch. 10 list (item 160, 01-01) says the partition-function identity is not in the tree |
| 43:304–315, 45:22 | Λ_QCD = 212.6 MeV from Tr B₂² = 50, Tr B₃² = 72 | COINCIDENCE | `RH.Thesis.Framework.YangMills.trBSquared_readings` VW/Dec31/ThesisCh9/Condensates.lean:58 (the traces only) | The traces are theorems. No theorem makes 1/√trace a coupling |

### Glueballs, leptons, integers (41, 42, 44)

| note:line | claim | status | Lean, path:line | why |
|---|---|---|---|---|
| 41:42–51 | m = N·Λ, N ∈ {7, 8, 11, 12} | COINCIDENCE | `glueball_integers` Condensates.lean:171 (distinctness only) | The one proved glueball mass is next |
| 41:61–63 | a glueball is a closed walk of the lattice | IN LEAN, CORRECTED | `RH.ColourOrbits.mass_four_links`, `mass_su3` VW/Dec27/ColourOrbits/ColourMass.lean:243, 264; SU(2): `RH.ClosedLine.FullStep.mass_four_links` VW/Dec27/ClosedLine/FullStep.lean:272 | At strong coupling, in every large volume, the lightest state weighs `−4 log(quarkLink N β)` up to 1 ± ε: four quark links round one plaquette. The proved integer is 4. Leading order, small β not explicit |
| 41:65–71, 41:156 | crystallographic restriction: 5-fold cannot tile 3D | IN LEAN | `RH.ThesisCh9.crystallographic_restriction` VW/Dec30/ThesisCh9/Tiling.lean:103; `tiling_pairs` VW/Dec31/ThesisCh9/Gap.lean:185 | New since December. Orders 1, 2, 3, 4, 6; the note's "exactly three" omits 3-fold |
| 41:73–82 | the three phases give the three glueballs | COINCIDENCE | – | No map from rotation order to J^PC |
| 41:100 | top cusp value of T₃ at 167 is 3.365 < 2√3 | IN LEAN (the bound) | `four_condensates_gapped` VW/Dec31/ThesisCh9/Gap.lean:90 | 3.365 itself is a measured number |
| 41:173–188, 42:31–49 | 17 = 12 + 6 − 1 ties τ and the 0⁺⁺ glueball; 11 ties μ and 2⁺⁺ | COINCIDENCE | `RH.LightVortex.three_leptons` VW/Jan01/LightVortex/Leak.lean:143 (144/13 and 305/18 as depths) | Its docstring: B = 13, 18 are read off the masses. On the glueball side 16.858 is a logarithm of 8Λ/mₑ. Nothing joins them |
| 42:57–61, notes_summary:301–327 | leptons are cavities with depths 144/13 and 305/18 | IN LEAN as a leak law, speculative as physics | `RH.LightVortex.leak_many` Leak.lean:55; `three_leptons` :143; `electron_never_leaks` :156 | A wave of an opened network loses `½ − Re s = −½ log_q(1 − f)`, f its share at the exits. The chain's depth is `B − 1 − k/B`. That a lepton is such a cavity is put in; the muon comes out 0.125 % light |
| 42:101–105 | three generations are three rungs | COINCIDENCE | – | The tree's three families are E₈ ⊃ SU(3) × E₆ (VW/Dec31/FamilyCoupling), no rung count |
| 44:38–52 | β₀ = (11/3)C_A is the gluon's own loop | IN LEAN | `RH.CellDefect.cell_running`, `glue_parts`, `spin_rule` VW/Dec28/CellDefect/Cell.lean:200, 205, 236; `slope_from_cell` Running.lean:27; `RH.SwapGrowth.jitter_gain` VW/Dec30/SwapGrowth/Jitter.lean:281 | `∫₀¹ (4 − 2x(1−x)) dx = 4 − 1/3 = 11/3`: defect less screening for the two gluons going round; `11C/24π² = (C/8π²)·∫`. Independently the jitter of a swap at a doubling tends to `2^{11/3}`. That these sums are the field theory's is the physics input, and the docstrings say so |
| 44:137–140 | the 11/3 has no derivation in the framework | ANSWERED by the row above | same | New since December |
| 44:77–105 | 11 = matter prime = Coxeter exponent = L₅ = glueball = muon depth, one integer | COINCIDENCE | `orbit_b_sums` Condensates.lean:228 (p₃ = 11 at 167); `RH.ZetaLadder.eleven_eq_weight_sub_one` VW/Dec14/ZetaLadder/ZetaLadder.lean:625 | 11 is 3 × 11/3; for SU(2) the coefficient is 22/3. No other 11 moves with N |

### The harmonic cap (46)

| note:line | claim | status | Lean, path:line | why |
|---|---|---|---|---|
| 46:90–97 | Σ(2l+1) = (L+1)², so 144 modes means l ≤ 11 | IN LEAN | `harmonic_cap` Condensates.lean:113 | |
| 46:105–116 | F_n = m² only at 0, 1, 2, 12; k² is Fibonacci only at k = 12 | IN LEAN | `RH.FibSquares.square_closure` VW/Dec30/FibSquares/FibSquares.lean:464 | Cohn's theorem proved for every n. New since December. "Only d = 3" needs the kissing number 12 to occur only there (already item 18 of dag/plans/2027-01-01_derivation_chain_work_list.md) |
| 46:103 | NB₆ = 144 | REFUTED (December) | `RH.GapSurvival.trace_heckeMat_split` VW/Dec14/GapSurvival/GapSurvival.lean:817 | 144 is Tr T₆₄; the non-backtracking count is 106 |
| 46:139–184 | A₂g + A₂u occurs 6 times in Y_l, l ≤ 11 | IN LEAN | `a2_count` Condensates.lean:145 | Computed from characters. New since December |
| 46:34–37, 186–190, 410 | those six vanish on the {110} faces, so they are blocked | REFUTED; NEW, PROVABLE (N1) | – (ch. 9 list item 75 has it as a reading) | The note's own table gives χ(A₂u; σ_d) = **+1**, and 47:291 says so too. The four odd ones (l = 3, 7, 9, 11) are symmetric in the mirrors: xyz is 1 at (1,1,1). Checked exactly for all six: only l = 6, 10 vanish on the mirrors, and none vanishes on the actual face x + y = 1 |
| 46:198–224, 47:96 | 6 + 1 = 7 blocked, so b = 7 is a theorem | REFUTED by the row above | `blocked_and_matter` Condensates.lean:151 (arithmetic) | The count would be 2, not 6 |
| 46:236–257 | 11 and 7 are one count, l_max = β₀ | COINCIDENCE | – | β₀ depends on N and N_f, the cap on neither |
| 46:277–311 | 1001√137/10368 | COINCIDENCE | `harmonic_cap_arith` Condensates.lean:159 | |

### Navier–Stokes and the photon (47)

| note:line | claim | status | Lean, path:line | why |
|---|---|---|---|---|
| 47:279–312, 327 | the photon is what a smooth Navier–Stokes solution looks like; it does not cascade | IN LEAN, CORRECTED | `RH.LightVortex.hand_steady`, `light_flow`, `same_field`, `hands_push` VW/Jan01/LightVortex/SteadyLight.lean:105, 122, 138, 197 | On S³ one hand of light is a Beltrami field: its acceleration is a gradient. `e^{−ν(n²−κ)t}V` solves Navier–Stokes for all time and `cos(nη)V` is light, the same V. Two hands at n = 3 are not steady: no pressure holds them. The reason is one helicity, not T₁u nor Leech |
| same, in flat space | a transverse plane wave has no cascade in ℝ³ | NEW, PROVABLE (N2) | – | `(u·∇)u = 0` identically because the wave is transverse |
| 47:120–130, 444 | 3D Navier–Stokes blows up | IN LEAN for some data [OpenAI] | `RH.FluidBreakdown.breakdown_every_viscosity`, `not_navierStokesA_openai` VW/Dec31/FluidBreakdown/FluidBreakdown.lean:290, 304 | At every ν > 0 some divergence-free Schwartz datum has no smooth bounded-energy solution. New since December |
| 47:122, 358, 445 | blow-up is generic and comes at l = 11 | NO CONTENT | – | "Generic" is not in the tree (their stable open ball is listed there as not taken). ℝ³ has no cap in l |
| 47:225, 443 | smooth Navier–Stokes in 24D Leech for all time | NO CONTENT | – | No equation is defined |
| 47:151–170 | Leech has no norm-2 vectors | IN LEAN | `RH.LeechLattice.leech_no_roots` (used at VW/Dec30/LeechDesigns/Venkov.lean:64) | |
| 47:172–186 | Leech is rounder | IN LEAN, in exact form | `RH.LeechDesigns.minQ_isDesign_iff` VW/Dec30/LeechDesigns/Design.lean:231 | The 196560 vectors are a t-design iff t ≤ 11. New since December. Co₀'s transitivity: not found (searched Co₀, Conway, transitive) |
| 47:35, 197 | Θ_Leech is a Hecke eigenform | REFUTED; NEW, PROVABLE (N4) | `RH.ZetaLadder.leech_two_ladder` ZetaLadder.lean:604; `RH.LadderRing.coefficient_196884_vendored` Vendor/Nov03/LadderRing.lean:300 (1, 0, 196560) | T₂ sends the q¹ coefficient 0 to 196560 |
| 47:236–256, 48:367 | 196560 = 240·7·9·13 with the 9 open | IN LEAN, CORRECTED | `leech_two_ladder` ZetaLadder.lean:604; `RH.NiemeierClasses.rL_shell_two24` VW/Dec24/NiemeierClasses/GolayCode.lean:231 | 196560 = (65520/691)(1 + 2¹¹ − τ(2)), and r(2) + 24 r(1) = 196560 for every even unimodular rank-24 lattice. The 9 needs no reading |

### ζ, Monster, RH (48, 49, 50)

| note:line | claim | status | Lean, path:line | why |
|---|---|---|---|---|
| 48:81–97 | 1/ζ(−n) at n = 1, 3, 5, 7, 9 | IN LEAN (December) | `RH.ZetaLadder.riemannZeta_neg_odd_values`, `regular_iff_no_cuspForm` ZetaLadder.lean:160, 482 | |
| 48:187–197 | the ladder resumes with −12 at n = 17 | REFUTED | `zetaNeg_eq_neg_twelfth_iff` ZetaLadder.lean:435 | −1/12 occurs only at weights 2 and 14, so n = 1, 13. ζ(−17) = −43867/14364 |
| 48:147–171 | 11 is special because 691 enters at n = 11 | COINCIDENCE | `eleven_eq_weight_sub_one` ZetaLadder.lean:625 | 11 = 12 − 1; its primality plays no part |
| 48:215–261, 50:39–41, 124 | the framework primes, 167, 197, 263, 349 included, are Monster-like | REFUTED for 167, 197, 263, 349 | `RH.OggTheorem.ogg` VW/Dec24/OggTheorem/OggJoins.lean:47; `ogg_not_monster` OggApplied.lean:51 | Ogg is now a theorem with no hypothesis. Off the 15 primes Frobenius has a −1 vector, and 167 carries one. 2…17 are in the list |
| 48:227–230 | Ogg's 15 primes are the Monster's, and it is unexplained | IN LEAN, with a reading | `RH.MeasurementFrobenius.readout_trivial_iff_monster` VW/Dec30/MeasurementFrobenius/MeasurementFrobenius.lean:168; `RH.InterferenceStitch.frobenius_keeps_iff_monster` VW/Jan01/InterferenceStitch/Frobenius.lean:29 | Measuring Frobenius disturbs no state exactly at the 15 primes |
| 48:276–279, 49:147–155 | 196884 = 196883 + 1; dim V♮₂ = 196883, next 21296876 | IN LEAN, CORRECTED | `coefficient_196884_vendored` LadderRing.lean:300; `lowCoeffs_jNum` Vendor/FLT/P2M/Sol/S_ModularCurve_coeff_jNum_le_six.lean:211 | The graded dimensions are 196884 and 21493760; the note's numbers are irreducible dimensions. No moonshine module in the tree |
| 48:290–332, 49:112–126, 50:60–68 | graph-RH at 167, and at every prime | IN LEAN | `RH.BrandtCommute.local_rh_every_level` VW/Dec30/BrandtCommute/LocalRH.lean:56 | At every prime level with more than one class, **one** vector is an eigenvector of every B(ℓ), and at each ℓ every root of `1 − c ℓ^{−s} + ℓ ℓ^{−2s}` has Re s = ½. No hypothesis |
| 48:449–468, 50:149–152 | the adelic lift: from local graph-RH to a global L-function | IN LEAN [gln], for L(f, s), not ζ | `RH.Physics.brandt_adelic_exact` VW/Dec29/RHPhysics/HeckeLattice.lean:396 | Every cusp eigenvalue of B(ℓ) is a newform's, whose completed L-function has its Euler product and all zeros on Re s = ½. The zeros come from gln's theorem, not from the local bounds |
| 49:133–178 | B̂ = ⊗_p B_q(p) on V♮ has the zeros of ζ as its spectrum | NO CONTENT as defined; the aim is IN LEAN another way | `RH.WaveSystem.surface_isEigen_iff_zeta` VW/Dec30/WaveSystem/ModularSpectrum.lean:65; `RH.GLnRoots.surface_isEigen_iff_operator` VW/Dec31/GLnRoots/ZeroFlow.lean:108 | A tensor product has products of eigenvalues and no Hecke action on V♮ is given. The concrete space and generator are the wave equation on the modular surface: eigenvalues exactly ρ/2 − ½, no hypothesis |
| 49:328–340 | one self-adjoint operator from the lattice levels | IN LEAN [gln] | `RH.LatticeHP.lattice_hilbert_polya` VW/Dec30/LatticeHP/LatticeHP.lean:180 | Zeros of every level's L-function; built on the zeros once known |
| 49:254–289 | Hartnoll–Yang's waves are the level-167 newforms, whose zeros lift to ζ's | IN LEAN, CORRECTED | `RH.GravityLaw.Root.RootI`; `hy_level_waves` VW/Dec24/GravityLaw/WaveRamanujan/Door.lean:169 (takes Ramanujan–Petersson) | The states are odd Hecke–Maass waves of level one. The 167 forms are weight 2 and are not these waves |
| 49:490–492 | RH follows from local graph-RH at every prime | REFUTED as an argument | LIVE_PROOF §4: RH is proved through OpenAI's ERH port | Local bounds do not place global zeros |
| 50:72–93, 146 | the same bound 2√q at d = 16 and 24 | REFUTED; IN LEAN, CORRECTED | `RH.RapidityPause.step_eigen` VW/Dec25/RapidityPause/MilnorStep.lean:31; `RH.ShtukaFamily.massGap_every_dimension` VW/Dec13/ShtukaRungs/ShtukaFamily.lean:621; `RH.Rank16Joins.rank16_hasRatio` VW/Dec25/Rank16Joins/GenusRatio.lean:297; `RH.GrassmannLevels.rank24_two_eigen_bound` VW/Dec25/GrassmannLevels/ShtukaConnected.lean:498 | Rank 16 at p = 2: valency 32895, second eigenvalue 1800 > 2√32894 ≈ 363. What holds at every rung is a gap, photon count less eigenvalue, with Deligne's bound on τ inside a block |
| 50:95 | projections preserve the critical line | NO CONTENT | – | No map is defined |
| 50:158–169 | classical RH is outside the claim | superseded | `RH.riemann_hypothesis` | |

### notes_summary.md

| note:line | claim | status | Lean, path:line | why |
|---|---|---|---|---|
| 27–31, 193 | α is a leak rate | IN LEAN for the leak law; the reading of α is not | `RH.LightVortex.leak_many` Leak.lean:55 | Exact leak of an opened network. No theorem makes 137 the unblocked modes of 144 |
| 120–165 | renormalization is the Banach iteration, finite by Deligne | IN LEAN (December), CORRECTED | `RH.GapSurvival.alpha_fixed_point_167` GapSurvival.lean:1286 | Finite because β is above the vacuum value 3 |
| 242–253, 309–312, 377 | each FCC shell is φ times the last | REFUTED for FCC; IN LEAN for E₈ | `fcc_shells` VW/Dec30/ThesisCh9/Checks.lean:127; `RH.GoldenLadder.scale_count` VW/Dec30/GoldenLadder/Lengths.lean:151; `odd_rung_all` EveryNorm.lean:215; `prime_rung` EverySplit.lean:197 | FCC radii are √n, ratio → 1. In E₈ as the icosians multiplication by φᵏ does carry shells to shells: the golden window on shell F(2m), m odd, holds 120·∏ points over the factorisation of L_m, 120(p+1)² when L_m = p is prime |
| 275–291 | FCC cumulative counts 12, 18, 42, 54, 78, …, 248, …, 428 | IN LEAN to 248; readings COINCIDENCE | `fcc_cumulative` Checks.lean:132 | 248 is shell 12 and 428 is shell 17 (checked). Not Lie dimensions |
| 343–355 | Lucas numbers are the golden pair's power sums | IN LEAN | `orbit_b_sums` Condensates.lean:228; loop form `RH.OpenEnd.phase_rounds`, `shells_golden` VW/Dec30/OpenEnd/Shells.lean:97, 209 | |
| 380, 403–407 | one Banach step is one φ-shell | REFUTED (December) | `off_phase` Shells.lean:145 | The listed shell coefficients do not follow their own phase law either |
| 385 | α_G = φ^(−214) | COINCIDENCE | – | |

## 2. New and provable (none built)

- **N1. An A₂ mode of odd degree is not blocked.** `f : ℝ³ → ℝ` with `f (r v) = χ_{A₂}(r) f v` for r in the rotation group O and `f (−v) = (−1)^l f v`. Then `f (σ v) = (−1)^{l+1} f v` for each diagonal mirror σ. So f vanishes on all six mirrors when l is even; for l odd `xyz` is a witness that it need not. With `a2_count`: of the six modes up to l = 11 the two even ones vanish there and the four odd ones do not. Rests on `a2_count`.
- **N2. The travelling photon in ℝ³.** For `k ε : E3` with `⟪k, ε⟫ = 0`, `u t x = (e^{−ν‖k‖²t} cos⟪k,x⟫) • ε` and `p = 0`: `divergence (u t) x = 0`, and `∂ₜuᵢ + Σⱼ uⱼ ∂ⱼuᵢ = ν · lap uᵢ − pd i p` for all t, x, i. For k, ε ≠ 0 it is not `IsNavierStokesSolution` (infinite energy), so nothing contradicts `breakdown_every_viscosity`. Rests on `pd`, `lap`, `divergence` (VW/Dec25/ColeyProblems/Statements.lean:50–57). Second step: for smooth V with `curl V = κV`, `div V = 0`, `e^{−νκ²t}V` with `p = −½‖u‖²`, the flat form of `light_flow`.
- **N3. Ihara's zeta as a partition function with the links held.** For a finite graph with real orthogonal K×K links and q with `1 − q² > 0` and `kmMass G q − qA` positive definite: `∫ e^{−½ φᵀ(M − qA)φ} dφ = (2π)^{K n_V/2} (1 − q²)^{K(n_E − n_V)/2} det(1 − qW)^{−1/2}`. Rests on `RH.TwistedTorus.gauss_form` (VW/Dec29/TwistedTorus/Gauss.lean:72) and `gKM_det_eq_ihara_vendored`. The Haar integral over the links is not in it.
- **N4. In rank 24 no theta series is a Hecke eigenform.** For L even unimodular of rank 24, Θ_L is not an eigenvector of T₂, because the constant term 1 forces the eigenvalue `1 + 2¹¹ = 2049`, the q¹ term then asks `r(2) = 2049 r(1)`, and `r(2) + 24 r(1) = 196560` gives `2073 r(1) = 196560`, which has no integer solution (r(1) = 65520/691). In ranks 8 and 16 the weight has no cusp form and Θ_L always is one. Rests on `RH.NiemeierClasses.rL_shell_two24` (GolayCode.lean:231).

## 3. What the lattice gap theorem gives each Yang–Mills note, and what it does not

`RH.CurvatureGap.gap_ranges`, no hypothesis. On the 4D Wilson lattice there is one ratio e^{−δ}, δ > 0, for every side L ≥ L₀: SU(2) at 0 ≤ β ≤ 11/25, SU(3) at 0 ≤ β < 9/40, SU(N ≥ 4) at 0 ≤ β < N²/40. With β = 2N/g², SU(3) needs g² > 26.7.

| note | given | not given |
|---|---|---|
| 41 | §3, Δ > 0 for SU(3), on the real lattice and not on the isogeny graph; the lightest mass at small β (`mass_su3`: four quark links) | any β ≥ 9/40; any mass in MeV; 7, 8, 11, 12; J^PC |
| 43 | §6.2 on the lattice: reflection positivity at every β ≥ 0, unique vacuum and clustering in the range | §3.1, §3.3, §6.1: a → 0. The one-box criterion fails on every fixed box as β → ∞ (SU(2): `fixed_box_fails`, VW/Dec25/YmChainJoins/FixedBox.lean:415; 2 ≤ N ≤ 12, so SU(3): `fixed_box_fails_N`, RateBox.lean:468), so the box must grow |
| 44 | the slope 11C/24π², as an integral | that the lattice coupling runs at that rate all the way down |
| 45 | OS-3, OS-5, OS-6 as lattice statements in the range | OS-1 and OS-2, the limit itself, "the gap survives": the transport along OpenAI's family (LIVE_PROOF §2, links 5 and 6) |
| 46 | the area law it lists as open, for β < N²/24 | the 7 blocked modes as the cause |

Weak coupling as it stands: a gap on a torus of fixed size with one unit of flux (`RH.TwistedTorus.twisted_torus_gap`, VW/Dec29/TwistedTorus/Gap.lean:457). Open: the step from side l to 2l.

## 4. One line per file

- 41: Δ > 0 is a theorem for the SU(3) lattice at β < 9/40, and equivalent to a Deligne-shaped bound at one q; the four glueball masses are coincidence.
- 42: numerology, as in December; 144/13 and 305/18 now sit in a proved leak law, as a guide only.
- 43: its open theorem (p → ∞) is now answered: the limit is the regular tree with gap exactly (√ℓ − 1)², not ℝ⁴.
- 44: split the verdict: 11/3 = 4 − 1/3 is in Lean; the six elevens are coincidence.
- 45: Step 5 refuted; three OS axioms hold on the lattice in the proved range; the limit is open.
- 46: the cap, Cohn's theorem and the A₂ count are theorems; the blocking is false for four of the six modes.
- 47: the photon half is right, for one helicity, and in Lean since 1 January; blow-up is a theorem for some data; the Leech half has no content.
- 48: ladder as in December, with n = 17 wrong; graph-RH is in Lean at every level; Ogg is a theorem and excludes 167.
- 49: the V♮ operator has no definition; the modular surface does what it wanted.
- 50: right at every prime of the weight-2 networks; wrong at ranks 16 and 24.
- notes_summary: the leak law is real; φ-scaled shells are false for FCC and true for E₈'s icosians.

## 5. Searches behind "not found"

`scripts/search_tree.sh` and `rg` over Vendor, Ports, Theorems, Definitions, docs, dag for: crystallographic restriction; glueball; Navier–Stokes, Beltrami, plane wave, shear; A₂u, σ_d, mirror plane, octahedral, blocked mode; Leech with eigenform, 65520/691; kissingNumber 1–4; Co₀, Conway, transitive; 7-design; Hilbert–Pólya, adelic, moonshine, Monster, 196884, Ogg; Kazakov, Matsuura, Gaussian with PosDef; 11/3; Stab G₂ SU(3) (a named classical statement, VW/Dec31/ThesisCh5/Quick.lean:176). Exact checks in python3 with fractions: the six A₂ harmonics on mirrors and faces, ζ(−13), ζ(−17), FCC shells to 19, T₂ on Θ_Leech, rank 16 at p = 2.
