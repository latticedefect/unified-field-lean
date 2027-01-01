# Reader E: notes 51, 52, 53, 54, 55, notes_fano_feynman.md, against the tree on 2027-01-01

All six read whole. Paths are under TREE/Vendor/Whole/ unless they start with `.lake`. Every Lean statement cited was opened. No builds run.
"nf" = notes_fano_feynman.md. Exact arithmetic checks: found/chk.py.

## (1) Claims

### The cell
| note:line | claim | status | Lean / search | why |
|---|---|---|---|---|
| 51:37-43, 55:50-58 | equal-spin Myers–Perry cell in d = 8 is an exact vacuum hole; r₊/a = 1/√5 at extremality | IN LEAN | `RH.GravityLaw.MyersPerryVacuum.cell_isVacuum` Dec24/GravityLaw/MyersPerryVacuum.lean:43; `myersPerry_solution` :62; extremal point in every even dimension `RH.QueensKerr.deriv_horizonMap_eq_zero_iff` Dec23/QueensKerr/HorizonMap.lean:68, `partner_extremal` RungDimension.lean:103 | spins √5 r₀, mass 216 r₀⁵, all orders, where the note had 1.2e-7. a² = (2k+1)R², d = 2k+4, is the note's a² = (d−3)r² |
| 51:42, 53:149, 54:25, 55:55 | the cell is golden "only at d = 8" | IN LEAN, CORRECTED | `RH.QueensKerr.cell_kappa` HorizonMap.lean:141, `cell_only_arithmetic` :172 | 1/√(d−3) at d = 8 only brings √5. The exact statement: the horizon map branches to orders (2, 5, 6), that triangle's invariant is φ with conjugate −1/φ, and among d ≥ 8 only k = 2 has that conjugate negative. That this means "arithmetic triangle group" is Takeuchi, cited in the file |
| 51:46 | horizon shadow ξ/a = 6/5 | IN LEAN (as Ω) | `RH.QueensKerr.mpOmega` Dec23/QueensKerr/MyersPerryErgo.lean:168 | (r₊²+a²)/a² = 6/5 is 1/(aΩ_H); "backbone geometry Z_B/S" is a label |
| 51:48-51, 53:108-130 | 3 spins = 3 colours = 3 Miller planes | IN LEAN, CORRECTED | `RH.LightVortex.planes_turn_iff` Jan01/LightVortex/Triangle.lean:63; `RH.PlaneJoins.spin_vertex_myersPerry` Dec24/PlaneJoins/CascadeSpins.lean:171 | the 3-cycle of planes commutes with the spin rates iff the three rates are equal. Spins 3, 7, 11, 15 are plane counts. That a colour is a plane stays a reading |
| 51:105-108, nf:257 | spins {3,7,11} = {n_c, b, β₀}; 24D ends the tower | COINCIDENCE for the labels | `spin_vertex_planes` CascadeSpins.lean:137 has 15 at rank 32 too | nothing joins 11 planes to β₀ |
| 51:43, 51:236, 53:154 | CP³ multiplicities 1, 15, 84, 300; 15 = H(167) | counts IN LEAN, join COINCIDENCE | `dim1`, `dim2`, `dim3` Dec31/ThesisCh5/FrameworkPorts.lean:165-167 | dims of the SU(4) irreps (k,0,k). H = 15 also at 173 and 181 (`hss_173_181` Dec31/ThesisCh5/Quick.lean) |
| 51:55-62 | 60480 A₂ triangles; \|α+β+γ\|² = 12 | IN LEAN (count) | `RH.ThesisCh4.RootGraph.common_neighbours` Dec31/ThesisCh4/RootGraph2.lean:111 (27 common neighbours, from the 4-design), `plaquette_from_roots` FrameworkJoins3.lean:274 | 240·56·27/6. 12 = 3·2+2·3, no link to the FCC kissing number |
| 51:73-88, 51:649, 54:39-41 | jitterbug; 8 rigid triangles; one cycle is 2π; the flip is spin ½ | IN LEAN, CORRECTED | `RH.Jitterbug.tri_equilateral` Dec14/Jitterbug/Jitterbug.lean:207; `turn_phase`, `one_frequency`, `quarter_and_half` Dec26/JitterbugPhase/JitterbugPhase.lean:121, 163, 168 | the six axes are a point of Gr(3,6) moved by e^{θJ}, J² = −1. The cell is back at θ = π, where the phase is −1, and the frame only at 2π. That is a double cover. Nothing gives ħ |
| 51:118, 53:138 | Elser–Sloane shells 24, 24, 144, 24, 24 | IN LEAN | Jan01/ThesisCh12/Moments.lean:180 | populations of a·b classes. "3D shadow is FCC" not found |
| 51:88 | cuboctahedron = Higgs saddle | NO CONTENT | `RH.JitterbugPhase.resonance` Dec26/JitterbugPhase/Resonance.lean:94 is a different true statement | the product of the six consecutive minors vanishes (for t ≥ 0) only at t = 1 |

### Light and mass
| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 54:47 | 429 cells close the phase (light), 428 miss by 2π/143 (electron); the miss is the mass | IN LEAN (model) | `RH.LightVortex.light_closes` Jan01/LightVortex/Resonance.lean:45, `light_is_least` :60, `electron_misses` :75, `electron_is_dirac` :87; `RH.TurnCost.mass_of_phase` Dec30/MassRule/TurnCost.lean:323 | mass √3·m·sin(2πN/429); zero iff 429 ∣ N. The phase 2π/143 per cell and the scale m are put in |
| 51:165-170 | massless when the three colours balance; mass = broken colour balance | REFUTED | `RH.MassRule.light_iff` Dec30/MassRule/MassRule.lean:130, `rest_iff` :222, `balanced_is_rest` :258, `one_colour_is_light` :266 | on the crystal: light iff all steps are one colour; 143+143+143 is a body at rest |
| 51:175-179 | defect binds iff V > 1/√q | IN LEAN, CORRECTED (Dec) | `RH.TreeTrapping.bound_state_iff` Dec14/TreeTrapping/TreeTrapping.lean:407 | threshold (q−1)/√q; equal to 1/√q only at q = 2 |
| 53:305-313, nf:72 | photon / electron / quark propagators 1/(β−λ) on the graph, masses by sector | IN LEAN, CORRECTED | `RH.Propagator.network_det` Dec31/OneLoop/NetworkMass.lean:53, `mode_mass_every_level` :73 | poles are Ihara roots. Every photon-free mode at every odd prime level has the same mass ½ log 2 and differs only by its angle, so sectors are not told apart by mass |
| 51:367-377, 54:149 | m_μ = m_e φ^{144/13}, m_τ = m_e φ^{305/18} | NO CONTENT as prediction | `RH.LightVortex.three_leptons` Jan01/LightVortex/Leak.lean:143 | arithmetic of B−1−k/B; the file says B is read off the masses |
| 51:380-387 | Koide √2 = Hashimoto √2 | COINCIDENCE (Dec refuted) | `RH.FamilyCoupling.koide_iff` Dec31/FamilyCoupling/Broken.lean:219 | Koide iff a² = 2\|μ\|²; no Hecke root in it |
| 51:110, 51:1001, 54:221 | three generations; no fourth since E₈ has no ninth exponent | IN LEAN, CORRECTED | `reset` Jan01/LightVortex/Twist.lean:188; `dimension_is_wave` ThreeLeptons.lean:121 | phases of light in 8k dimensions repeat mod 3; 32 is 8 again. That leptons are these is put in |

### Octonions, Fano, colour, E₈
| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 51:452, 53:62-84, 55:71 | Der(𝕆) = G₂, dim 14 | IN LEAN (dimension) | `RH.ThesisCh8.Sept.finrank_der` Dec31/ThesisCh8/DerOct.lean:267 | derivations of the tree's octonion product |
| 51:455, 53:94-106, 55:74 | SU(3)_C = Stab_{G₂}(e₇) | IN LEAN (Lie algebra) | `RH.ThesisCh8.Sept.stab_eq_su3` Dec31/ThesisCh8/Su3Stab.lean:283 | derivations killing e₇ = trace-zero anti-Hermitian maps commuting with e₇· |
| 51:455 | choice of time axis is forced | IN LEAN, CORRECTED | `RH.ThesisCh8.hurwitz_lines_meet_at_time` Dec30/ThesisCh8/Octonion.lean:87 | the algebra selects no unit; the 240 integral octonions do: the three lines carrying 24 units meet only at e₇ |
| 51:462, 53:59, nf:293 | 168 non-associative triples = \|Aut Fano\| = 167+1 | both 168s IN LEAN; 167+1 COINCIDENCE | `assoc_counts` Octonion.lean:103; `aut168` Dec31/ThesisCh8/FanoAut.lean:53 | two counts, no map between them |
| 51:472 | 248 = (52,1)+(1,14)+(26,7) | IN LEAN (characters) | `RH.ThesisCh8.Sept.branching` Dec31/ThesisCh8/F4G2.lean:99 | weights on the torus; the subgroup itself not built |
| 51:486-489 | 240 = 72 + 6 + 162 | IN LEAN | `RH.ExceptionalSplits.neutral_card`, `colour_card`, `matter_card` Jan01/ExceptionalSplits/E8Colour.lean:273, 279, 360 | 162 = 81 + 81 by triality |
| 51:200, 53:140 | M₄(E₈) = 144 for each root | IN LEAN | `RH.ThesisCh8.fourth_moment` Dec30/ThesisCh8/Roots.lean:77 | 2·16+112 |
| 51:200, 54:65 | NB₆(167) = 144 = M₄(E₈) "bridge formula" | COINCIDENCE | `cavity_lock` Dec31/ThesisCh5/VacuumPrime.lean:77 (Tr T₆₄ = 144, 117, 159, 141) | nothing joins the trace to the moment; true NB₆ is 83 (`two_counts` Dec31/ThesisCh10/Ihara.lean:166) |
| 51:520-537 | weight-4 theta bridge, T₃, T₅, T₇ traces 11, 34, 83 on dim 26 | PARTLY IN LEAN | `RH.LevelTheta.weight_four_traces` Jan01/LevelTheta/Orders167.lean:235 | traces −2, −2, 8, −2 on the whole 41 from 15 explicit lattices; the 15+26 split is not built. "F₄(26)" is only a dimension |
| 51:491-494 | 11 CM forms of weight 3 from Cl(ℚ(√−167)) | IN LEAN | `weight_three_167` Jan01/LevelTheta/Binary.lean:248, `independent_167` Independence.lean:407 | so the CM part has dimension ≥ 11. 27 not proved |
| 51:932-937 | 196560 = 240·7·9·13, 9 = h^∨(F₄) | COINCIDENCE | `leech_65520` CascadeSpins.lean:446 | 3·65520, the 3 from (1+2¹¹−τ(2))/691 |
| 51:938 | all 15 Ogg primes "framework identified" | COINCIDENCE | `RH.OggTheorem.ogg` is the real theorem | labels |

### The network at 167
| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 51:223, 55:118 | charpoly B₂(167) = (T−3)(T²+T−1)Q_b is that of T₂ on S₂(Γ₀(167)), all primes | IN LEAN | `RH.JL167.jl167_every_prime` Dec31/JL167/AllPrimes.lean:432 | Jacquet–Langlands at 167 for every q ≠ 167 |
| 51:249, 55:124 | Gal(Q_b) = S₁₂ | IN LEAN | `RH.DedekindGalois.Qb.galois_S12` Dec31/DedekindGalois/QbGalois.lean:532 | |
| 51:184-206, 55:101-112 | six conditions hold at 167, not 163; 167 "forced" | conditions IN LEAN; "forced" not | `vacuum_prime_conditions` VacuumPrime.lean:85 | 167 is separated from 163, 173, 181 by conditions chosen for it. NB₆ there is Tr T₆₄ |
| 55:130-147 | Ihara zeta = product of Euler factors at 2; poles on \|u\| = 1/√2 | IN LEAN, every odd prime level | `RH.FltInputs.ihara_rh_every_level` Dec23/FltInputs/IharaEveryLevel.lean:14; `bass_change` Ihara.lean:41 | December had 167 |
| 52:54-66, 52:231-240, 55:223 | N₊ = 13 bosonic, N₋ = 2 | IN LEAN; 52:235 WRONG | `fricke_fixed` Dec31/ThesisCh4/Cascade.lean:135, `fricke_minus` Spectrum167.lean:40 | 13 already contains the photon: 15 = 13 + 2, not 13 + 2 + 1. Q_b(2) = F₇ = h(−263) = 13 coincide |
| 51:393-405, 55:206 | both special curves supersingular iff p ≡ 11 mod 12 ("Dirac resonance") | IN LEAN as count; Dirac part NO CONTENT | `supersingular_count` Dec31/ThesisCh5/Quick.lean:63, `hss_mod_twelve` | `chiralCount` is a table, not an operator |
| 51:267, 55:156-166 | Γ_eff saddle = Banach equation; unique; 122 = 137 − 15 | IN LEAN | `saddle_exists_unique` Dec31/ThesisCh10/Action.lean:150; `RH.AlphaNetwork.alpha_from_network` Dec31/AlphaNetwork/FromNetwork.lean:78 | the saddle is a maximum. Which invariant sits in which slot is a reading. α speculative |
| 54:103, 55:181 | convergence because of Deligne, ratio 2√2/137 | REFUTED (Dec) | photon 3 is the largest eigenvalue | ratio 3/137; Deligne not used |
| 55:166-179 | Taylor coefficients of Γ_eff are the SM Lagrangian | NO CONTENT | a true lattice Lagrangian is `lattice_lagrangian` Dec31/ThesisCh10/Spacetime.lean:188 | |
| 51:666-690, 53:364-376 | Yang–Mills gap from Deligne at q = 3 | REFUTED as a reduction (Dec) | one-point floor `tower_floor` Dec31/ThesisCh9/Continuum.lean:37; 4D gap `RH.PatchWide.uniformGap_wide` Dec29/PatchWide/Gap.lean:269, `RH.CurvatureGap.gap_ranges` Dec31/CurvatureGap/Gap.lean:64 | the 4D lattice gap at strong coupling is proved another way |
| 51:692-712, 51:750-770 | glueballs N·Λ, N ∈ {7,8,11,12}; lepton–glueball duality | COINCIDENCE | searched glueball, duality; commit 502f71877 records that no theorem joins them | |
| 51:725, 53:358 | β₀ = 11 = matter prime | COINCIDENCE | | (11/3)·3; 11 = 12 − 1 |

### Quantum mechanics and the continuum
| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 51:635-640, 55:212 | U = e^{−iBt} unitary; Born conserved | IN LEAN | `RH.ThesisCh11.flip_unitary`, `flip_born` Jan01/ThesisCh11/Closes.lean:82, 97 | in the mass pairing, all t |
| 51:643, 55:216 | conservation = unitarity = Ramanujan | REFUTED | `weighted_unitary` Closes.lean:38 | hypotheses are reality and detailed balance only; no eigenvalue bound enters |
| 51:641, 51:910, 55:215 | Born = round trip = reflection positivity | first IN LEAN, second CORRECTED | `round_trip` Jan01/ThesisCh11/QM.lean:61; `gram_posSemidef` :107 | OS positivity is P^{2k} = (P^k)ᵀP^k for symmetric P; B₂ needs mass weights |
| 51:609-627, 55:195, nf:62 | hop on FCC is Dirac; light cone; doublers lift; κ_c = 1/24; E(k) = 12 − 4k² | IN LEAN, CORRECTED | `hop_is_dirac`, `light_cone`, `zeros_of_hop`, `one_massless_wave` Dec30/ThesisDirac/FccDirac.lean:355, 101, 208, 290; `symbol_rate` Dec31/ThesisCh10/Continuum.lean:94 | error a²k⁴/8 proved; any r > 0 works, r = 3 not selected. On the network κ_c = 1/3 |
| 51:740, nf:174 | Lorentz/Euclid invariance from the E₈ 7-design | IN LEAN, CORRECTED | `ways_four` Spacetime.lean:82 | what is exact is the 4-design of the 24 steps in four dimensions: fourth-order artefact is round. FCC alone is not. Euclidean only |
| 51:649, 55:221 | R(2π) = −1 | IN LEAN | `one_round_flips` Twist.lean:57, `triangle_six` Triangle.lean:42 | |
| 51:593 | time's arrow from Sakaguchi lag 2π/3 | third-turn IN LEAN, arrow not | `RH.TurnHand.third_turn` Dec30/MassRule/TurnHand.lean:287; `gravity_no_arrow`, `fold_no_arrow` Jan01/FrictionJoin/Arrow.lean:104, 93 | |
| 51:918 | η/s = 1/4π as IR limit of 144 | IN LEAN as another law | `RH.Friction.viscosity_bounds`, `family_bounds` Jan01/FrictionJoin/Streams.lean:210, Networks.lean:66 | the networks have a viscosity bounded by Ramanujan; no 1/4π |
| 51:914 | Bekenstein ¼ = 1/Tr B₂ | COINCIDENCE | `bekenstein_eq_inverse_sigma1` is `rfl` | |
| 51:1002 | θ_QCD = 0 exactly, by inversion | AS STATED NOT DERIVED; corrected form NEW, PROVABLE (N1) | searched strong CP, theta angle/vacuum/term, topological charge, axion, in Lean and notes. On Tom's list, dag/plans/2027-01-01_derivation_chain_work_list.md item 12, unbuilt | reflection allows θ = 0 and π |

### Loops
| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 53:251-283, 54:199 | Schwinger α/2π: α × ½ (orbit-a dimension) × 1/π (jitterbug) | IN LEAN, CORRECTED | `RH.RunningElectron.wobble_at_rest` Dec26/ScratchAlpha/Wobble.lean:150, `wobble` :153; `RH.SpinSlip.slip_at_rest` Dec29/SpinSlip/SpinSlip.lean:171; `RH.JitterbugPhase.electron_on_rung` Dec26/JitterbugPhase/LightRung.lean:154 | the ½ is a parameter integral (the one-loop vertex is put in), not dim orbit-a. "Phase lost per round" is right: the slip is exactly α radians per round |
| 52:16-24, 52:182, 54:205 | C₅ = −3C₄ + 2/13 | COINCIDENCE | `c5_window` Dec31/ThesisCh9/QED.lean:101 | 17 small fractions land in the window |
| 52:143-152 | loop hierarchy by class numbers 12, 6, 2 | distances IN LEAN, hierarchy COINCIDENCE | `loop_hierarchy_distances` QED.lean:80 | |
| 51:438, 52:111 | C₄ = −φC₃ to 0.05 % | COINCIDENCE | searched petermann, laporta, picard, cubic fourfold | |
| 55:259-275 | C₂ = 197/144 + … as framework integers | COINCIDENCE | | |
| 55:246, nf:124 | Picard–Fuchs order, primes of leading coefficients | IN LEAN, CORRECTED | `cross_loop_forced` QED.lean:95 | primes below 2n, forced by the degree |
| nf:107-113 | spanning trees of the network, by cofactors of its Laplacian | adjugate IN LEAN; tree count NEW, PROVABLE (N2) | `RH.ShtukaMassLaw.cuspDet_eq_const_mul` Dec14/ShtukaMassLaw/ShtukaMassLaw.lean:193; searched spanning tree, Kirchhoff, matrix-tree, sandpile, arborescence in tree and Mathlib pin | |
| nf:58, 90, 95 | loop momentum, s,t,u = Miller planes, Feynman parameters = jitterbug weights | NO CONTENT | searched mandelstam, symanzik, feynman | |
| nf:209-260, 309 | Fano drawing = projected 8D Kerr cell; circle = horizon mode | NO CONTENT | `RH.PlaneSeven.corners_are_fano` is another Fano theorem | the drawing's circle is a choice of picture |

### φ-shells and the thermal rung
| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 54:65, 54:163-177 | Lucas numbers are the power sums of the golden pair; 144 = F₁₂ the only square | IN LEAN, CORRECTED (sign) | `golden_odd_traces` QM.lean:143 (tr Aᵏ = (−1)ᵏL_k); `RH.FibSquares.fib_isSquare_iff` Dec30/FibSquares/FibSquares.lean:420 | odd powers carry a minus |
| 54:153 | thermal rung φ^{−47}, 47 = L₈ | 47 IN LEAN, "thermal" NO CONTENT | `sigma4_and_L8` Jan01/ThesisCh12/Numbers.lean:64; `RH.ThermalFlow.kms_iff` Dec31/ThermalFlow/Thermal.lean:234 has no φ | nothing joins 47 to a temperature |
| 54:139-141 | cumulative FCC shells 12, 18, 42, 54, 78, …, 248 trace the exceptional algebras | counts IN LEAN, join COINCIDENCE | `fcc_shells`, `fcc_cumulative` Dec30/ThesisCh9/Checks.lean:127, 132 | 86, 134, 140, 176, 200, 224 are in the list too. 248 is the 12th shell |
| 54:105-113, 54:145 | renormalization = Banach iteration = φ-shells | REFUTED (Dec) | | contraction has nothing to do with φ |
| 54:151, 51:846, 51:1117 | α_G = φ^{−214}; factor 2 from the double copy | arithmetic IN LEAN, reading open | `depth_is_197`, `rung_sq` Jan01/Pauli/Rung.lean:33, 60; `planck_from_alphaG` Numbers.lean:117 (the relation is its hypothesis) | now with 25/27: 107 = 2Tr B²+Tr B at 197. Doubling of rapidity: `RH.DoubleCopy.gravity_vacuum` Dec14/DoubleCopy/DoubleCopy.lean:53 |
| 54:23 | 5-fold symmetry forbidden in 3D | IN LEAN | `RH.ThesisCh9.crystallographic_restriction` Dec30/ThesisCh9/Tiling.lean:103 | |
| 51:410-436, 51:990-1005, 55:283-310 | hadron, boson masses 0.000 ppm; α_s = 1/√72; sin²θ_W = 34/147; 95.66 GeV; r = 25/729; a_τ | COINCIDENCE | | eight digits solved for per particle; not judged further |

## NEW, PROVABLE
N1. Strong CP, corrected. Let μ be the normalised Wilson law on `Configuration g l` (l = 2L), R = `reflectConfig`, Q bounded measurable
with Q∘R = −Q. Then (i) ∫Q dμ = 0; (ii) Z(θ) = ∫e^{iθQ}dμ is real and Z(−θ) = Z(θ); (iii) Z(θ) ≤ 1, equal iff θQ ∈ 2πℤ μ-a.e.;
(iv) F ↦ ∫F e^{iθQ}dμ is R-invariant on bounded F iff sin(θQ) = 0 μ-a.e., so for integer Q taking ±1 with positive mass iff θ ∈ πℤ.
Rests on `wilsonEnergy_reflectConfig` (.lake/ym_gap/YMGap/TimeReflection.lean:178) and `measurePreserving_reflectionSplit`
(ReflectionSplit.lean:81). To be supplied: R preserves product Haar. A lattice topological charge is not in the tree; the theorem is for any odd Q.

N2. Matrix-tree for a gluing. B : ι → ι → ℤ with row sums N, j a class:
`(cuspOp N B).adjugate j j = Σ_f Π_{i≠j} B i (f i)`, f over maps {i ≠ j} → ι all of whose orbits reach j. With `cuspDet_eq_const_mul`
and `cusp_value_two` (90387), at 167: trees rooted at j number 1089·m_j, m = mass167, and 90387 = 83·1089. Then 83 ∣ 90387
(`eisenstein_dvd_two`) is a statement about a number of trees. Checked: minors are 3267, 6534 (13 times), 2178; formula checked on random 5×5.

N3. One line: `RH.JitterbugPhase.magnet (−α/4) = RH.SpinSlip.magnet α`. Schwinger's term is a turn of the jitterbug by −α/4. α is an input.
From `angle_magnet` and `angle_at_rest`. `electron_on_rung` itself needs 0 ≤ θ ≤ π; past g = 2 it is `past_the_edge`.

N4. (on Tom's list, level-N theta plan step 8) the 41-dimensional degree-2 harmonic Brandt module at 167 splits 15 + 26 under the flip, with
T₃, T₅, T₇ traces 11, 34, 83 on the 26, hence −13, −26, −85 on the 15. Rests on Orders167.lean.

## (2) One line per file
- 51: the structural half is now Lean (cell, G₂ ⊃ SU(3), E₈ splits, S₁₂, Jacquet–Langlands, flips, FCC Dirac); masses, glueballs and QED ladder stay coincidences.
- 52: coincidence, as in December (`c5_window`); also a counting slip, 15 = 13 + 2.
- 53: the octonion chain up to SU(3) is Lean; the step to Schwinger is not, but Schwinger's term has its own Lean.
- 54: shells refuted, as in December; the 429/428 phase-closure paragraph is now Lean, and its colour-balance form in 51 is refuted.
- 55: an assembly; its network, Galois, flip and Dirac steps are now theorems, its Lagrangian and mass steps are not.
- notes_fano_feynman: mostly reading; the lattice dispersion, propagator and network determinant are Lean; the spanning-tree remark is the one unbuilt piece.
