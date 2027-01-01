# Reader B: fresh_start 11–34 against the tree, 2027-01-01

All 24 notes read whole. Lean paths are under `Vendor/Whole/` unless a full path is given; every theorem named was opened and its statement read, except those marked (todo), which are quoted from the
chapter to-do lists. "Named input" = the theorem takes that statement as a hypothesis.
Own checks (exact arithmetic, read-only on the tree): `/private/tmp/claude-501/s/508739689635/scratchpad/readerB/{w4,nb6,ss}.py`.

## 1. Claims

### Theta, weight 4, weight 3 (11, 12, 19 §8, 22, 23)
| note | claim | status | Lean / search | why |
|---|---|---|---|---|
| 11:8–22, 12:65–73, 19:127 | degree-2 harmonic theta of the 15 lattices at 167 has weight 4 | IN LEAN | `RH.LevelTheta.theta_multiplierP` Jan01/LevelTheta/Harmonic.lean:225; lattices `Gz`, `units_eq` Orders167.lean:218 | general law: even lattice of rank 2k at level N, harmonic degree ν gives weight k+ν on Γ₀(N). The 15 Gram matrices are in the file and their unit counts are the Eichler weights |
| 11:14–18 | its span is the 26, and it excludes the 15 | NEW, PROVABLE (N1) | open in Orders167.lean docstring ("Not here … the split 41 = 15 + 26") and `dag/plans/2027-01-01_level_N_theta_plan.md` step 8 | the span claim itself is not proved; the dimensions follow from the lattices: dim 41, Frobenius trace −11 |
| 11:18, 12:20, 19:130, 22:142 | 26 = the 26 of F₄, 14 = G₂, so E₈ = F₄×G₂ | COINCIDENCE | `RH.LevelTheta.weight_four_traces` Orders167.lean:235 has the real traces | 26 = (41 + h(−167))/2. At 263 the same count is 65 = 26 + 39, with the 26 on the other sign. The chapter's own correction (ch5 todo item 132) is Galois group S₂₆, no F₄ action |
| 23:200, 12:54 | level 167 weight-4 orbits 15 (traces −7, −13), 26 (5, 11) | IN LEAN, in sum | `weight_four_traces`: −2, −2, 8, −2 at p = 2, 3, 5, 7 | −7+5 = −2, −13+11 = −2. Separate traces not in Lean |
| 19:135, 22:242–258, 23:201 | 11 CM forms of weight 3, character χ₋₁₆₇, from the 11 forms of discriminant −167 | IN LEAN | `RH.LevelTheta.weight_three_167` Binary.lean:248; `independent_167` Independence.lean:407; list `F167` :386 | modularity and linear independence of the eleven. The full 27 = 11 + 16 is not in Lean (no dimension formula with character) |
| 22:255, 23:95 | 15 = 11 rational + 4 conjugate | IN LEAN | `card_frob167_fixed` Vendor/Nov01/Connect167.lean:251; `fricke_fixed_hurwitz` Dec31/ThesisCh4/Cascade.lean:142 | |
| 12:57–59 | 8 CM blocks, Σh = 19 | NO CONTENT | searched `class_numbers`, CM | 19 > 11: the blocks overlap, so the sum counts nothing |
| 11:74–95, 12:83, 20:91, 23:147 | rootful Borcherds Weyl vectors; the entries 5, 6 mark 167 against 163 | COINCIDENCE | no Borcherds product in the Lean (searched Borcherds, weilrep, reflective) | the 167-only list at pole order 2 is {5,6,18,22,31,38,57,59}; choosing 5 and 6 out of it is a selection |
| 11:27, 12:45 | no holomorphic reflective product, the obstruction 14 | NO CONTENT here | not in Lean | a leading coefficient 14 and dim G₂ are two numbers |
| 23:166–186, 380–388 | the degree-12 orbit is absent from the vector-valued input; character rejected | NO CONTENT for the tree | not in Lean | a trivial-character form cannot sit in a χ₁₆₇ space; correct, and it closes that route only |
| 22:171–194 | mod-7 image PGL(2,7) ⊃ 168 = the coloured roots | COINCIDENCE | `card_GL32`, Aut(Fano) in Dec31/ThesisCh8/FanoAut.lean | the note says large image is generic. The bijection it was for is dropped in note 37 |
| 22:169, 23:93 | Gal(Q_b) = S₁₂ | IN LEAN | `RH.DedekindGalois.Qb.galois_S12` Dec31/DedekindGalois/QbGalois.lean:532 | proved; its docstring corrects the argument by cycle types |
| 22:138–155, 19:223 | Der(𝕆) dim 14, stabiliser dim 8, 7 = 1+3+3̄ | IN LEAN | `finrank_der` Dec31/ThesisCh8/DerOct.lean:267, `finrank_stab` :295; `colour_frame` Dec30/ThesisCh8/Octonion.lean | |
| 22:152, 19:223 | the alignment e_time ↔ [111] is forced | REFUTED | ch8 todo item 4 | G₂ is transitive on the imaginary units, so the stabiliser singles out no direction |
| 22:205 | isogeny graph has chromatic number 3, classes 7+6+2 | NEW, PROVABLE (small) | searched chromatic, Coloring: only PlaneSeven. Core planes: `miller_independent` Dec31/ThesisCh4/Spectrum167.lean:70 | finite check. Graph has loops, so it must be stated without them. Sizes 7, 6, 2 mean nothing |
| 22:229–238 | colour-hop entries 14, 15 = dim G₂, H | COINCIDENCE | — | depends on the colouring chosen |
| 19:143 | Q_b(φ) = −18 + 8√5 = −h(E₇) + rank(E₈)√5 | COINCIDENCE | checked by hand: true | arithmetic true, reading chance |
| 19:224 | ℤ₆ = centre of the Standard Model group | IN LEAN | `smMap_ker` Dec31/CascadeBoxes/GaugeGroup.lean:93, `six` :109 | kernel of SU(3)×SU(2)×U(1) → the group is z⁶ = 1 |

### α (15, 17, 18, 19 §9, 20, 21, 22, 24)
| note | claim | status | Lean | why |
|---|---|---|---|---|
| 15:11, 20:82, 22:13, 24:13 | α⁻¹ = 137 + Tr[B(β−B)⁻¹] + δ, one fixed point, 137.035999084 | IN LEAN | `RH.AlphaNetwork.alpha_from_network` Dec31/AlphaNetwork/FromNetwork.lean:72 | since 31 December S = 5, base 240 and the corner values are read off B₂(167) in the statement. Which invariant sits at which corner stays a choice |
| 15:36, 24:58 | resolvent = closed-walk series | IN LEAN | `RH.AlphaDigits.resolvent_hasSum` Dec14/AlphaDigits | |
| 21:128–141, 22:52–57, 24:32–42 | sectors 3/134, −135/18905, wild log-derivative | IN LEAN | `golden_closed`, `wild_logDeriv`, `resolvent_sectors`, `at_137`, `resolvent_137` Dec31/ThesisCh6/Sectors.lean:147, 218, 229, 239, 245 | exactly the note's formulas |
| 24:237, 19:176 | is there an action whose stationary point is α⁻¹? Γ = −z + log P + (122+δ) log z | IN LEAN | `RH.ThesisCh6.action_minimum` Dec31/ThesisCh6/Wires.lean:68 | the fixed point is the strict minimum of the free energy on b > 3 (bare ≥ 15). The note's open question is answered |
| 15:49, 20:75, 24:123 | A·c = rhs unique, det −768, sum 32, norm² 24404 | IN LEAN | `digit_system` Wires.lean:77 | |
| 24:154 | 137 = 15 + 77 + 45 | IN LEAN | same | |
| 24:139–147 | the first five base-240 digits are confirmed by CODATA, non-circular | REFUTED | `alpha_from_network` docstring; own check | the 2018 error bar fixes about three digits. CODATA 2022 reads [1, −2, 17, 60, 55]: two digits agree |
| 24:164 | δ is no resolvent of an integer matrix (e₂ = 3/2) | NEW, PROVABLE (small) | ch6 todo item 168: missing. Near: `delta_not_occupation` Dec31/ThesisCh6/Occupation.lean:40 | Newton: p₁ = 1, p₂ = −2 give e₂ = 3/2 |
| 24:119 | 240 = E₈ root count = 1/ζ(−7) | IN LEAN | `zeta_minus_seven` Dec31/ThesisCh6/Open.lean:231; `D4_167_eq_roots_E8` FrameworkAlpha.lean:108 | |
| 15:43, 20:51, 24, 25:57 | NB₆ = 144 is the count of non-backtracking 6-walks | IN LEAN, CORRECTED | `cavity_by_sector` Sectors.lean:126 | it is Tr T₆₄ = 127 + 4 + 13. The non-backtracking count is 106 (December) |
| 20:45, 20:54, 25:58 | 144 = E₈ central shell = fourth moment = cavity, one number | COINCIDENCE | `fourth_moment` Dec30/ThesisCh8/Roots.lean:77 (moment) | three counts with one value, no map (ch6 todo item 28). The sixth moment is 240, as note 20 says at :54, not 144 |
| 20:45 | 240 roots split 24, 24, 144, 24, 24 under [I, φI] | NEW, PROVABLE (N3) | ch4 todo item 65 open; no Lean for Elser–Sloane in Vendor | counts checked |
| 17:24–34, 18:57 | α is the chance to emit a photon, 137 channels | NO CONTENT | — | a reading |
| 17:60–75 | right-hand sides as walk counts on gauge and matter graphs | COINCIDENCE, in part true | `photon_five` Dec31/ThesisCh6/Open.lean (3⁵) | 3⁵ and 5⁴ are counts per start on a 3- and a 5-regular graph, for any such graph |
| 21:84–104 | automorphism orders {2,4,6}; no order 5; loops at cells 0, 12, 14 | IN LEAN | `w_census` Dec14/Exchange167/Exchange167.lean:97; `no_order_five_quaternion_Q` Theorems/Thm_RH_Connect_OrderLadder_…:28; `loop_support` Dec31/ThesisCh4/Leftovers.lean (todo) | but loops {0,12,14} are not the enhanced cells {0,11}: note 21:93 is REFUTED there |
| 21:109–122, 203 | s₁ = 4 = 3 + 1 from discriminants −4, −7, −8 (open: derive it) | IN LEAN | `RH.EichlerTrace.brandt_trace` Jan01/EichlerTrace/Assembly.lean:115, `eichler_trace_formula` :99 | Eichler's formula at every prime level p ≥ 5, no hypothesis. The note's open item is closed |
| 19:309, 24:240, 29:150 | derive B₂(167) from the Kerr cell | open, no candidate map | — | `no_fixed_network_su3` Jan01/FixedNetwork/NoFixedNetwork.lean:304 closes another door: no fixed finite network is the time step of the 4D SU(3) lattice |
| 19:51, 19:206, 19:233 | R(0) = −Tr B⁻¹ = 12 | IN LEAN | `RH.Pauli.vacuum_trace` Jan01/Pauli/Vacuum.lean:45 | `vac⁻¹.trace = −12`. That 12 is the kissing number is chance |
| 19:96 | det B₂(167) = ±27 | IN LEAN | `vac_det` Jan01/Pauli/Vacuum.lean:50 | −27. "= dim J₃(𝕆)" is chance (71 and 113 have it too, thesis ch7) |
| 15:57, 16:20 | 137.5° golden angle | settled in the note | — | retracted there |

### 163 against 167 (12 §3, 21, 25, 26 §3)
| note | claim | status | Lean | why |
|---|---|---|---|---|
| 25:29–49 | the side by side: mod 12, class number 11 / 1, golden, genus 14 / 13, 144 / 117 | IN LEAN | `RH.ThesisCh5.VacuumPrime.vacuum_prime_conditions` Dec31/ThesisCh5/VacuumPrime.lean:85; `cavity_lock` :77 (144, 117, 159, 141) | |
| 25:114–141, 26:70 | Tr T₆₄ = 144 at 167 alone | REFUTED | own check, two ways; thesis ch7 line 167 already names {167, 431} | 431 has trace 144 too and is 11 mod 12. Its golden space is 0 |
| same | 144 and a golden sector: 167 alone | NEW, PROVABLE (N2) | `eichler_trace_formula` | complete for all primes, since the trace is at least (p−1)/12 |
| 12:138 | 163 too wild, past the √2 bound | REFUTED (December) | `ramanujan_every_level` Dec23/FltInputs/EveryLevel.lean:21 | every level is inside the bound |

### Time, chirality, quasicrystal (13, 14, 19 §9½)
| note | claim | status | Lean | why |
|---|---|---|---|---|
| 14:133–160, 19:83 | n-fold tiles iff 2cos(2π/n) ∈ ℤ; 5 → 1/φ, 8 → √2 | IN LEAN | `RH.ThesisCh9.crystallographic_restriction` Dec30/ThesisCh9/Tiling.lean:103; `crystallographic` Jan01/ThesisCh11/Tables.lean:112 | exactly the note's table. "5 is matter, √2 is Koide" is a reading |
| 14:110–126 | the stacking is achiral; the spin supplies the hand | IN LEAN, CORRECTED | `RH.TurnHand.crystal_no_mass` Dec30/MassRule/TurnHand.lean:85; `every_turn` :227; `mass_is_rate` :248; `third_turn` :287; `node_mass` :333 | the crystal turns fairly both ways; a turn weight is a fair part plus a rotation about the time axis at Ω = −√3 Im μ, odd in the phase. What it gives is a mass, not an arrow |
| 13:22–30, 14:97 | spins at cos² = 1/3 to [111], sum along [111]; 120° | IN LEAN | `axis_cos_sq`, `diag_cos_sq` Dec31/ThesisCh4/SmallItems.lean:50, 53; `RH.ColourTime.charge_turn` Dec27/ColourTime/ColourTime.lean:272 | triality turns the colour charge by 120° and fixes the time roots |
| 13:38, 14:78 | Ω(0.2) = −0.596, Ω(0.4) = −1.16, set by the asymmetry of B | IN PART, NEW (N4) | Kuramoto in Lean: `orbit_kuramoto` Dec24/PrimeLayer/PrimeLayer.lean:332, `rotating_kuramoto` WaveClocks.lean:344 (a density, not the network) | the numbers are −3 sin α. Only the row sum enters, so the asymmetry is not used |
| 13:42, 14:81 | ‖B − Bᵀ‖ ≠ 0 is an arrow | REFUTED (December) | `RH.Exchange167.photon_two` and detailed balance | weights 2 and 3 only |
| 14:14, 14:166 | a turning hole gives a quasicrystal in time | IN LEAN, CORRECTED | `RH.HoleQuasicrystal.closes` Dec25/HoleQuasicrystal/HoleQuasicrystal.lean:144, `never_closes` :164, `golden_hole` :282 | Myers–Perry horizon: commensurate rates close, golden rates never close and repeat at every scale φⁿ. The equal-spin cell is therefore the crystal |
| 13:51, 14:168 | 167 flows, 163 is frozen | NO CONTENT | — | no theorem ties the golden factor to a hole's rates |
| 13:35, 14:64 | no simple 3-regular graph on 15 vertices | NEW, PROVABLE (trivial) | `multigraph` Dec31/ThesisCh5/Quick.lean:219 has the loops | 45 is odd |

### The Kerr cell and the tower (18, 20, 21, 22 §9, 27, 28, 29, 30)
| note | claim | status | Lean | why |
|---|---|---|---|---|
| 20:27–34, 22:283 | the 8D cell is Ricci flat (numerically 10⁻⁷) | IN LEAN | `RH.GravityLaw.MyersPerryVacuum.cell_isVacuum` Dec24/GravityLaw/MyersPerryVacuum.lean:43 | exact; for every number of spins `myersPerry_solution` :62 |
| 18:29, 21:173, 22:291 | r₊/a = 1/√(d−3), golden only at d = 8 | IN LEAN | `golden_extremality_iff` Dec31/ThesisCh4/Substrate.lean:69; `hole_triple` Dec23/QueensKerr/HoleTriple.lean:42; `cell_tfae` :137 | for d ≥ 8 even the cell is also singled out by three primes 2, 3, 5 and a spherical triangle |
| 18:30–35, 29:88–98, 30:46 | spins 3, 7, 11, 15 and 4, 8, 12 | IN LEAN | `spin_vertex_myersPerry` Dec24/PlaneJoins/CascadeSpins.lean:171; `spin_axis_tower` Dec31/ThesisCh4/FrameworkJoins2.lean:336 | rotation planes of vacuum holes in dimension n and n+2. Labels n_c, b, β₀ are chance |
| 18:36, 52, 19:45 | 15 = H(167) = 15 spins at 32D = SU(4) adjoint = 720/48 | COINCIDENCE | CP³ spectrum not in Lean (searched) | four fifteens, no map |
| 18:20, 19:91, 29:80, 30:48 | three generations are the rungs 8, 16, 24 | IN LEAN as a cycle; the reading is put in | `RH.LightVortex.every_lattice_has_a_rung` Jan01/LightVortex/Twist.lean:183; `reset` :188; `rung_is_colour` :206 | light on an even self-dual lattice of 8k dimensions turns by ω^{2k}: 8, 16, 24 differ, 24 closes, 32 is 8 again. The file says no fourth lepton is excluded |
| 19:274, 27:36 | the cascade stops at 24, so no fourth generation | REFUTED | same, `reset` | 32 repeats 8 |
| 27:153–171, 29:82 | the Leech lattice has no roots | IN LEAN | `optimal_iff_rootless` Dec24/PackingJoins/NiemeierOptimal.lean:250; 196560 `leechMin_ncard` Dec14/LeechLattice/LeechLattice.lean:1408 | "gravity strips the roots" is a reading |
| 19:99, 27:157 | 196560 = 3·240·273 | COINCIDENCE; the 3 explained | `leech_65520` CascadeSpins.lean:446 | the 3 comes from 1 + 2¹¹ − τ(2) = 3·691 |
| 27:44–60, 29:117 | Ogg: genus X₀(p)⁺ = 0 exactly at the 15 primes | IN LEAN, CORRECTED | `RH.OggTheorem.ogg` Dec24/OggTheorem/OggJoins.lean:47 | Frobenius fixes every supersingular point iff p divides the Monster's order. So "no Frobenius-odd wave", not "no golden sector": 23 is on the list and has a golden pair |
| 27:118 | genus = dim G₂, F₄, E₆, E₇ ladder | COINCIDENCE | — | E₈ is missed |
| 28:88–95, 29:141 | plaquette = regular tetrahedron | IN LEAN | `plaquette_gram` Dec31/ThesisCh4/Leftovers.lean (todo item 50, in part) | three roots at inner product 1 |
| 28:95, 30:42 | laminated descent 2, 6, 12, 24, 240, 4320, 196560 | IN LEAN | `ladder_grounded` Dec31/ThesisCh4/FrameworkJoins2.lean:219 | counts on the tree's lattices |
| 20:35, 22:290 | shadow ξ/a = 6/5 | NOT IN LEAN | searched shadow, impact parameter | equals 1/(aΩ) with Ω = 5/(6a) from `mpOmega`; that it is the shadow's edge is not proved |
| 29:64, 30:34 | E₈ = 4 ∥ + 4 ⊥, two 600-cells | IN LEAN | `two_shells` Dec31/ThesisCh4/H4Items.lean:36 | each root has both parts |
| 16:58–63, 21:167 | h = 30 for both, H₄ exponents inside E₈'s, ×7 swaps | IN LEAN | `h4_exponents` Dec31/ThesisCh4/Cascade.lean:260 | |
| 19:249 | E₈ mass ratio φ (cobalt niobate) | IN LEAN | `golden_mass` Jan01/LightVortex/Masses.lean:249, `e8_masses` :245 | lengths of the shadows of the roots |

### Jitterbug, shear, elasticity, mass and gravity (15, 16, 19 §3, 26, 28, 29, 31, 33)
| note | claim | status | Lean | why |
|---|---|---|---|---|
| 16:28–35, 21:32 | the cell's stages and twists | IN LEAN | `RH.JitterbugPhase.five_stages` Dec26/JitterbugPhase/JitterbugPhase.lean:176; `golden_iff` Dec14/Jitterbug/Jitterbug.lean:252 | |
| 26:16, 57, 28:70 | EM is the shear (twist) of the jitterbug | IN LEAN, as a phase | `all_shear` JitterbugPhase.lean:127; `glue_is_wilson` LightRung.lean:51; `ring_is_light` :87 | the motion is all shear and is one phase; cells glued by their overlap carry Wilson's U(1) weight; a ring of them is light's torus |
| 16:72, 19:73, 26:31 | the jitterbug is compression = gravity | REFUTED | `all_shear` | the rate is perpendicular to the cell: no stretch inside its three dimensions |
| 26:38, 32:85 | gravity against EM is a stiffness ratio φ⁻²¹⁴ | IN LEAN, CORRECTED | `RH.ThesisCh12.Stiffness.electron_rung` Jan01/ThesisCh12/Stiffness.lean:55; `golden_stiffness` Dec30/ShannonGravity/LatticeStiffness.lean:186 | on the gravity lattice shear over squeeze at the golden hole of rung 107 is φ⁻²¹⁴. In proper length the two are equal (`proper_equal`): the ratio is the unit of shear. Shear is the soft one |
| 33:84 | why the squaring, 107 → 214? | IN LEAN | same | the square in the metric (dx² + dy²)/y² |
| 33:40, 33:60 | α_G = (25/27) φ⁻²¹⁴, m_e = m_Pl φ⁻¹⁰⁷ √(25/27) | IN LEAN as identities; the value is a reading, 0.03 % off | `rung_coupling` Jan01/Pauli/Rung.lean:65; `electron_is_a_wave` Jan01/LightVortex/Wave.lean:65 | `rungMass` is defined to be that number. Measured mass ratio 0.031 % away, error of G 0.0011 %: not exact |
| 33:88 | 107 = 2·53 + 1 = 2σ₂ + σ₁ at 197 | IN LEAN | `depth_is_197` Rung.lean:33 | a count of closed walks. Why the depth is this count is open |
| 33:31–34 | muon at 11, tau at 17 on the same ladder | REFUTED as integers | `leptons_miss` Wave.lean:101 (docstring: 144/13, 305/18) | exponents 11.08, 16.94 |
| 33:25–55 | orbit-a at 167 is the source of both branches | COINCIDENCE | golden wave lives on the Möbius ring: `gold_hops` Wave.lean | the networks at 197, 263, 349 have no golden factor |
| 33:45, 31:27 | superposition collapses by locking on one state | NOT SUPPORTED | `not_one_universe` Dec31/UniverseMix/UniverseMix.lean:298 | a superposition of universes follows their mixture, weights the squared sizes; nothing selects one |
| 31:88–98 | Penrose's E_G, τ = ħ/E_G | IN LEAN | `two_places` Dec25/PenroseCollapse/Collapse.lean:314; `slower_than_compton` :377; `place_cost` :438 | with size 2M the cost of two places is M(1 − 1/√(1+(d/2M)²)); R₀ of the note gets a value by choice, not derived |
| 31:52–67 | 8D cap: division algebras, zero divisors beyond | PARTLY | dimensions `cayley_dickson_dims` Dec31/ThesisCh8/FrameworkGauge.lean (todo); Hurwitz's theorem not in Lean (searched) | classical; the quantum boundary is a reading |
| 31:117 | ħ as a turn | NO CONTENT in the note | tree: `half_quantum` Dec31/EnergyTime/EnergyTime.lean:80 (spread × time ≥ πħ, sharp) | the thread is empty in the note |
| 26:140–150 | α⁻¹ = shear channels; 1844/144 | COINCIDENCE | — | 144 is a Hecke trace, 1844 a walk count |
| 26:163–169 | 14 cusp modes on |μ| = √2 | IN LEAN | `ramanujan_two` Dec14/GapSurvival/GapSurvival.lean:107; `cusp_ihara_circle` (todo) | December |
| 12:99–117 | Koide's √2 is the Hashimoto √2 | REFUTED; the right statement is IN LEAN | `RH.FamilyCoupling.koide_iff` Dec31/FamilyCoupling/Broken.lean:219, `koide_of_contacts` :241 | Koide holds iff a² = 2|μ|²; it follows when a², |μ|² are the shares 6/12 and 3/12 of the twelve contacts, which are hypotheses |
| 29:66–71, 29:102–107 | quantum mechanics is the perpendicular space | NO CONTENT | — | |
| 19:281 | finite π, C₅/C₄ = −3 | NO CONTENT here | — | physics predictions |

### Loop quantum gravity and Immirzi (32, 34): read properly
| note | claim | status | Lean | why |
|---|---|---|---|---|
| 34:28–33 | one bit per cell, N cells: A/4 = N log 2, giving γ = ln 2/(π√3) | REFUTED as an equality for Kerr holes with algebraic data | `RH.ShannonGravity.area_ne_log` Dec30/ShannonGravity/ShannonGravity.lean:338 (named input OAISchanuel); `photon_two` :366, no hypothesis | A/4 is never the logarithm of a whole number, so never N log 2. At the prime 2, A/4 = 3π/2. The formula for γ can hold only to leading order |
| same | the right form | IN LEAN | `qubits_carry_area_iff` :357; `code_iff` Jan01/CompressionJoin/Squeeze.lean:215 | N qubits carry the entropy A/4 iff A/4 < N log 2 |
| 34:50–58 | open: a count of horizon states that gives A/4 | IN LEAN, another way, no γ | `RH.StateCount.holeCount_ge` Dec30/ShannonGravity/StateCount.lean:508, `holeCount_lt` :501 | states of one free field each way up to 6M⁴ and 6(M⁴ − J²): log count < A/4 and ≥ (1−ε)A/4 for large M, all spins. The two levels are put in |
| 34:53 | use 1+2+12 as degeneracies in Meissner's condition | NO CONTENT | — | no areas are assigned to the three sectors anywhere, so no equation |
| 34:46 | all-spin value 0.274 | checked | — | 0.27407 |
| 32:31–33 | a vertex carries the invariants of its spins; closure = Gauss | IN LEAN for SU(2) fluxes | `RH.CubeGlue.triple` Dec23/CubeGlue/CubeFlux.lean:562; `four_cubes` :455 | three fluxes meet in one way iff the sum is even and the triangle inequality holds: the vertex rule of a spin network, on the lattice. Penrose's loop value: `loop_penrose` Dec25/PenroseTiles/PenroseTiles.lean:100 |
| 32:42–49 | flat cell at t = 1 is non-generic | IN LEAN in another form; the face statement NEW (N5) | `resonance` Dec26/JitterbugPhase/Resonance.lean:94 | the product of the six poles, (1 − t⁶)³, vanishes for t ≥ 0 only at the cuboctahedron |
| 32:51–53 | faces are bipartite 8, 6 | NEW, PROVABLE (small) | ch4 todo item 53 "bipartite faces open" | every edge lies between a triangle and a square |
| 32:58 | Σ Aₙn = 0 for the cell | trivial | — | the cell is centrally symmetric |
| 32:72–77, 29:45 | Regge deficit = b | settled in the note | — | |
| 32:112 | no Immirzi parameter in the framework | TRUE | `rhoStar` Dec24/RapidityFreeze/RapidityFreeze.lean:304 | critical density 3/(8πGΔ), no γ; Δ is the cell |
| (32:99–105) | loop cosmology's bounce | IN LEAN | `row_rotation` :343, `rotation_rate_neg` :361, `frozen_friedmann` :328 | H²Δ = y(1−y) for the rotation (loop cosmology, bounces) beside y(1−y)² for the boost (freezes). The step p gives the boost with rapidity log p (`glue_rule` :1145) |
| 32:125 | is B₂(167) Ramanujan? | IN LEAN, every level | `ramanujan_every_level` | |
| 32:16, 110 | fixed lattice against background independence | sharpened | `no_fixed_network_su3` | a fixed finite network cannot be the 4D theory's time step |

## 2. One line per file
- 11: the theta law is in Lean in general; the 26 is (41 + 11)/2 and its split is the best open theorem here. F₄ and the Borcherds 5, 6 are chance.
- 12: a summary of 07–11; Koide now has its own theorem with named shares; the rest as in 11 and 25.
- 13: geometry in Lean; the clock's rate is −3 sin α; 167 flows / 163 frozen has no content.
- 14: crystallographic restriction, achiral stacking, turn from the spin, quasicrystal of a horizon: all in Lean in corrected form.
- 15: α's map in Lean; the jitterbug as its cause is a reading.
- 16: twists, H₄ inside E₈, ×7: in Lean. The 137° is withdrawn in the note.
- 17: readings on top of the α system; nothing new.
- 18: the cell and the spins in Lean; four fifteens are chance; three rungs of light are a cycle in Lean.
- 19: compendium; its exact parts are in Lean (−Tr B⁻¹ = 12, det, ℤ₆, E₈ masses, action); labels are chance.
- 20: Ricci-flat cell exact in Lean; five shells open; 144 = 144 is chance.
- 21: sector formulas and the trace by class numbers in Lean; loops are not on the enhanced cells.
- 22: S₁₂, Der(𝕆), sectors, eleven forms in Lean; the 168 bridge is dropped.
- 23: records a closed route (additive lift); its weight-4 traces agree with the tree's.
- 24: in Lean, the action too; the "five digits confirmed" claim fails.
- 25: the table is in Lean; uniqueness of 144 fails at 431 and is repaired by the golden sector.
- 26: shear = light in Lean as a phase; the stiffness ratio in Lean on the gravity lattice; α as a modulus is not.
- 27: Ogg in Lean, as Frobenius and not as golden.
- 28: cell in Lean; angle claims withdrawn in the note.
- 29: synthesis of 25–28; nothing beyond them.
- 30: a chart; consistent with the tree apart from roots "only at 8D" (E₈³ and D₁₆⁺ have them).
- 31: Penrose's energy in Lean; the seam at 8 and "gravity collapses" have no theorem.
- 32: three things to keep: the vertex rule, the bounce row, the non-generic cell.
- 33: now a theorem about the lattice and a wave, with the physical value a reading 0.03 % off.
- 34: the bit count is refuted as an equality; the tree has a count without γ.

## 3. New, provable
**N1. The split 41 = 15 + 26.** For the fifteen orders `Gz i` let V_i be the trace-zero part fixed by conjugation with the units. Σ dim V_i = 13·3 + 1 + 1 = 41. Frobenius swaps (4 6)(7 8) and acts on
each of the 11 other V_i by conjugation with π_i, π_i² = −167, with trace −1 each. So its trace is −11 and its eigenspaces have dimensions 15 and 26. At weight 2 the same 11 gives 13 + 2.
Checked exactly on `Gz`: dimension 41, eleven orders with such π_i, trace −11. Corollary that explains note 11: class 0 has the units ±1, ±i, V₀ has dimension 1 and sign −1, so theta series of the lattices
joining class 0 to the others see only the 26-dimensional side. Rests on `units_eq`, `coord_sq_le` / `complete` (box for norm 167), `w_census`, `card_frob167_fixed`. The multiplication of the orders is not in
Orders167.lean and is needed for the units' action at classes 0 and 11; the trace −1 at the other nine needs only the inner product.
**N2. Tr T₆₄ = 144.** For a prime p ≥ 5, `eichlerSumP p 64 = 144` iff p = 167 or p = 431, and at 431 the golden space is zero. Proof: the terms s = ±16 give (p−1)/12, all terms are ≥ 0, so p ≤ 1729;
then a finite check with class numbers up to 256. The tree identifies `grossTrace` with the trace of the Hecke matrix only at ℓ and ℓ² (`brandt_trace`, `brandt_trace_sq`), so as a statement on Tr T₆₄ it also needs the step ℓ² → ℓ⁶. Rests on `eichler_trace_formula`, `hurwitzP`, and `noGolden_of_inv` (Nov20/LevelJoin/Phi4Cert.lean:80). Checked for all primes to 1739, and at 431 on the isogeny graph itself (37 curves, 21 rational).
**N3. Five shells.** For a root (u, v) of E₈, |u + φv|² is φ⁻², 2, φ² + 1, 2φ², φ⁴ for 24, 24, 144, 24, 24 roots; the 144 are those with |u| = |v|, u·v = 0. Counted exactly. On `e8RootsDbl`; closes ch4 item 65.
**N4. The clock of the network.** For the step matrix B at any prime level with row sums q+1, θ_i(t) = θ₀ − (q+1)K sin α · t solves θ_i' = K Σ_j B_ij sin(θ_j − θ_i − α); small differences in a wave of B with value λ
decay at K cos α (q + 1 − λ) ≥ K cos α (√q − 1)². Rests on `photon_every_level` Dec31/ThesisCh8/Photon.lean:36 and `ramanujan_every_level`.
**N5. The square faces.** The four contacts (1, ±t, 0), (t, 0, ±1) lie in one plane iff t = 0 or t = 1 (determinant 4t(1 − t)). On `RH.Jitterbug.P`.
