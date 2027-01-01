# Reader A: fresh_start 00–10, important, todo, todo_insight, against the tree on 2027-01-01

Read whole: 00_complete_journey, 01_dimensional_reduction, 01_next_steps, 01_night_work_plan, 02, 03, 04, 05, 06, 07, 08, 09, 10, important, todo, todo_insight.
V = `Vendor/Whole`. Notes are cited by number and line. "Checked" = exact or double-precision arithmetic in python3 on the 240 roots, on the tree's Brandt certificates, or on class numbers; not Lean.
Statements were opened and read. Nothing was built, so "proved" means the file's statement, not a fresh axiom print.

## (1) Claims

### E₈ and its projections

| note | claim | status | Lean, or what was searched | why |
|---|---|---|---|---|
| 00:417, 525; 05:34 | `[I \| φI]` sorts the 240 roots into 24, 24, 144, 24, 24 by radius | IN LEAN | `RH.ThesisCh12.Moments.radius_classes` V/Jan01/ThesisCh12/Moments.lean:181; `radius_norm`:190 | exact counts and radii `(8 + φk)/4` |
| 00:407; 05:34; 03:145 | that map is the Elser–Sloane fold, with its "golden shells" | IN LEAN, CORRECTED | `RH.Connect.E8Fold.two_shells_vendored` Vendor/Nov01/E8Fold.lean:703; `RH.ThesisCh4.H4.two_shells` V/Dec31/ThesisCh4/H4Items.lean:36; `FoldShells.shells` V/Dec31/ThesisCh4/FoldShells.lean | the icosian (H₄) fold has two shells of 120, ratio φ². In these coordinates `[I \| φI]` is a golden 4-frame but not the H₄ one. The five classes are `b = −a`, `b = 0`, generic, `a = 0`, `b = a` (checked) |
| 05:311; 04:26 | theorem T5: the self-conjugate shell projects to the 24-cell with its contact graph unchanged | IN LEAN, CORRECTED | `radius_classes` (the class k = 0, 24 roots) | those 24 roots are exactly the ones with last four coordinates 0 (checked), i.e. a D₄ inside E₈, and the map is the identity on them. True, but no projection is at work |
| 04:26, 68; 05:330 | OPEN in the notes: 24-cell → FCC cuboctahedron, "needs a genuine slice" | IN LEAN | `RH.ThesisCh10.Spacetime.fcc_is_space` V/Dec31/ThesisCh10/Spacetime.lean:61 | of the 24 ways `±e_μ ± e_ν`, those with no step in time are exactly the 12 FCC neighbours |
| 00:497, 918, 1078; 01_next:127 | `Σ\|v∥\|²\|v⊥\|² = 960 = 2·480`: the double copy's 2 from Galois conjugation, N(φ) = −1 | REFUTED as an origin; NEW, PROVABLE as an identity | `RH.ThesisCh12.Stencil.mixed_sq` V/Jan01/ThesisCh12/Stencil.lean:83 | for any orthogonal split of rank k + (8 − k) the sum is `12k(8 − k)`; rank 4 gives 192, and the golden frames are scaled by `(1+φ²)(1+ψ²) = 5`, so 960. Checked on random splits, k = 1…5. It is the 4-design property; φ is not used |
| same | where the tree has the double copy | IN LEAN | `RH.DoubleCopy.gravity_eq_hecke` V/Dec14/DoubleCopy/DoubleCopy.lean:49; helicity: V/Dec24/GravityLaw/Linearised/Spin.lean:163 | rapidity doubled; helicity ±2. Nothing joins the E₈ sum to these |
| 00:680; 01:38 | the jitterbug's two icosahedra have norms 2+φ, 3−φ "= the 144 class" | COINCIDENCE | `RH.Jitterbug.norm_of_mem_P` V/Dec14/Jitterbug/Jitterbug.lean:101 | `1 + t²` at `t = φ^{±1}`. Equal numbers; no map from the 12 points to the 144 roots |
| 00:744 | C₃ on three coordinates: 240 = 72 + 168, 72 = 40 + 32 | IN LEAN | `RH.ThesisCh8.colour_split` V/Dec31/ThesisCh8/Counts.lean:34; `neutral_iff_orth` V/Dec30/ThesisCh8/Roots.lean:131 | the fixed 72 are the roots orthogonal to the A₂: E₆ |
| 00:744, 926 | 168 = 3 × 56, "three generations × E₇ fundamental"; the 16 + 16 are matter and antimatter; the 40 are dark | IN LEAN, CORRECTED | `colour_split`; `RH.ExceptionalSplits.matter_eq` V/Jan01/ExceptionalSplits/E8Colour.lean:347; `gen16_roots`, `one_generation` V/Dec30/ThesisCh8/Generations.lean:98, 110 | 168 = 6 + 162, 162 = (27,3) + conjugate. The outside SU(3) does count three generations, and a 16 in each has the Standard Model's charges. The neutral 16 + 16 are roots of E₆, not a generation. "Dark" stays a reading |
| 01:118 | the 168 have Gram spectrum 60², 36⁶ | NEW, PROVABLE (small) | `RH.ThesisCh8.Sept.frame` V/Dec31/ThesisCh8/E8Moments.lean:103 with `neutral_iff_orth` | 60·1 less 24·1 on the 6-space of E₆. So this number already says E₆ × A₂, not E₇ (checked: 36 and 52, −8) |
| 05:187–195, 295 | per-root distribution 1, 56, 126, 56, 1; `M_k = 2·4^k + 112`; M₂ = 144 | IN LEAN | `RH.ThesisCh8.row_sum`, `fourth_moment` V/Dec30/ThesisCh8/Roots.lean:67, 77 | `row_sum` at `F(t) = (t/4)^{2k}` |
| 05:243; 00:77; 01_next:143 | 144 (fourth moment) = 144 (NB₆) = 144 (centre class): the bridge | COINCIDENCE | `RH.ThesisCh8.row_sum`; `NB₆_eq` V/Dec31/ThesisCh4/FrameworkJoins.lean:57 | each 144 is a theorem by itself; nothing joins them. Note 05:243 says so itself |
| 06:57–66 | triples of roots pairwise at inner product 1: 60480, with \|α+β+γ\|² = 12 | IN LEAN (count) | `neighbours_card` V/Dec31/ThesisCh4/RootGraph.lean; `common_neighbours` V/Dec31/ThesisCh4/RootGraph2.lean:111 | 240·56·27/6. `3·2 + 6·1 = 12` is forced. "= 3 Kerr holes = orbit-b" is NO CONTENT |
| 05:197 | E₈ ⊃ F₄ × G₂, 248 = (52,1)+(1,14)+(26,7) | IN LEAN | `RH.ThesisCh8.Sept.branching` V/Dec31/ThesisCh8/F4G2.lean | at the level of characters |
| 00:137 | packing bound sharp in 8 and 24 | IN LEAN | `RH.PackingJoins.spherePackingConstant_eight` | Math Inc's theorem, in the tree |
| 05:209 | 196560 = 3·240·273 | COINCIDENCE | `RH.ThesisCh4.Cascade.tower_counts` V/Dec31/ThesisCh4/Cascade.lean | a factorisation. Searched octonion with Leech, 273: no octonionic count in Lean |

### Kerr cells and dimensions

| note | claim | status | Lean, or what was searched | why |
|---|---|---|---|---|
| 00:318–326; 05:21 | equal-spin extremal hole in d = 8: r₊/a = 1/√5 = 1/(φ + 1/φ) | IN LEAN | `RH.ThesisCh4.extremal_ratio`, `extremal_even`, `golden_extremality_iff` V/Dec31/ThesisCh4/Substrate.lean:38, 55, 69 | `(r₊/a)² = 1/(d − 3)`; 1/5 exactly at d = 8 among d ≥ 4. December: "correct arithmetic, not built" |
| 00:321 | every spin must be on for an extremal hole | NEW, PROVABLE | only the equal-spin case: `extremal_ratio` | a double root of `∏(r²+aᵢ²) − μr^p`, r > 0, gives `Σ 2r²/(r²+aᵢ²) = p`; a zero spin gives a term 2 |
| 00:348–365; 06:30–36; 00:1081–1085 | the 8D horizon is S⁷ → CP³, SU(4), first multiplicity 15 = H(167): "the one genuine lead"; CP⁷, CP¹¹, HP⁵ in 16D, 24D | REFUTED (by dimension) | searched CP³, Fubini, k(k+3): not in Lean | the horizon in d dimensions is S^{d−2}: S⁶ at d = 8 (note 00:1060 says so). S⁷ → CP³ is d = 9. The same slip at 16 and 24 |
| 00:391 | equal-spin cell stable to scalar modes (Hollands–Ishibashi) | NO CONTENT for the tree | searched Hollands, Ishibashi: none | uses the same CP³ spectrum |
| 00:33, 922, 1058 | structural integers of 24D holes are Monster primes | COINCIDENCE | `RH.MeasurementFrobenius.readout_trivial_iff_monster` V/Dec30/MeasurementFrobenius/MeasurementFrobenius.lean:168 is the theorem on those primes | numbers under 72 mostly factor through them |
| 00:57, 137, 958 | 24 = 3·8 so three generations, no fourth | IN LEAN, CORRECTED | `gen16_roots`; `RH.FourColours.three_families` V/Jan01/FourColours/FamilyShape.lean:154 | three comes from the SU(3) outside E₆ in one E₈. The cap at 24 stays refuted |
| 00:618 | time = (1,…,1) → [111] | IN LEAN, CORRECTED | `RH.ColourStack.twelve_neighbours`, `colour_eq_height` V/Dec25/AbcStacking/ColourStack.lean:143, 87 | with [111] as time the 12 contacts are 6 + 3 + 3 and the layers are the colours. That it is time is put in |
| 00:849–853; 01:83 | `n_s² + n_i² = 9`, time dilation as a walk budget | IN LEAN | `RH.ThesisCh11.Tables.time_dilation` V/Jan01/ThesisCh11/Tables.lean:105; `RH.BoostRotation` | the identity; the budget is put in |
| 01:85; 04:35; 05:62, 332 | the Bekenstein 1/4, open | IN LEAN | `RH.LeadJoins.entropy_forced`, `entropy_quarter` V/Jan01/LeadJoins/Entropy.lean:60, 74; `RH.ShannonGravity.area_is_shannon` V/Dec30/ShannonGravity/ShannonGravity.lean:244 | the first law and scaling force S = A/4. Not from mode counting on a 2D sheet |
| 01:82; 00:865 | clocks slow because the cell is compressed along [111] | NO CONTENT | — | a reading; `RH.DeSitterHole`, `RH.DiracTwistor` have the metric statements |

### The jitterbug, springs and defects

| note | claim | status | Lean, or what was searched | why |
|---|---|---|---|---|
| 00:655–680; 01:30–42 | one motion: cuboctahedron, icosahedron, octahedron (12 → 6) | IN LEAN | `RH.Jitterbug.fuller_jitterbug`:1050, `P_zero`:163, `equiangular_iff`:389 V/Dec14/Jitterbug/Jitterbug.lean | both directions: every hinged symmetric screw is similar to P(t) |
| 01:22, 42, 85 | and on to 2D, 1D, a point: 12 → 6 → 2 → 0 | REFUTED for the symmetric motion | `fuller_jitterbug` (2), `tri_equilateral`:207 | the eight triangles stay rigid and every state is some P(t). "= gravity" is NO CONTENT |
| 01:42 | cos 72° = 1/(2φ); five tetrahedra leave 7.356° | IN LEAN | `Phi.i141` V/Dec31/ThesisCh4/PhiIdentities.lean; `RH.PentagonFour` `five_defect`, `cos_five_defect` V/Dec29/PentagonFour/WickDefect.lean:49, 53 | the cosine of the gap is 241/243 |
| 05:140 | five round one frustrates, six tiles | IN LEAN | `RH.PlaneSeven.five_closes`, `six_open`, `sign_law` V/Jan01/PlaneSeven/Closing.lean:36, 40, 44 | five closes up finitely, six goes on for ever |
| 00:686 | the hexagonal [111] layer is only in the cubic phase | IN LEAN (cubic part) | `ColourStack.twelve_neighbours` | six in the layer, three up, three down |
| 00:703 | double-well potential | NO CONTENT | — | the wells are put in |
| 05:54–62 | FCC with central contacts: C₁₁:C₁₂:C₄₄ = 2:1:1, ν = 1/3, **not** the ν = 1/2 of the thesis | NEW, PROVABLE | searched Poisson ratio, elastic, Hooke, Cauchy, stiffness tensor: only `RH.ThesisCh12.Numbers.poisson_incompressible` V/Jan01/ThesisCh12/Numbers.lean:155, the limit K → ∞ | see (3).2. Central springs are never incompressible; on a 4-design in d dimensions ν = 1/(d + 1) |
| 05:56, 301 | `−Tr B₂(167)⁻¹ = 12`, "the Green's function at 0 is the coordination number" | COINCIDENCE | `RH.Thesis.Framework.Brandt.elem167` V/Dec31/ThesisCh4/FrameworkJoins3.lean:189 (324/27) | true at 167. At 163 B₂ is singular; at 23 it is −4/3, at 107 it is 7/6, at 197 −97/39 (checked on the tree's certificates) |
| 05:64–77 | a point defect on the FCC crystal binds only above W_c ≈ 10, not 12 | NEW, PROVABLE, corrected | on trees: `RH.TreeTrapping.bound_state_pos_iff`, `bound_state_iff_green` V/Dec14/TreeTrapping/TreeTrapping.lean:593, 757; FCC: searched Watson, Green's function, Koster, point defect: none | infinite lattice: 1/V_c = ∫ 1/(12 − λ(k)) = 1.344661/12, V_c = 8.924 (checked two ways). 10 is the finite box |
| 05:22, 148–165; todo_insight:13 | mass = a resonance trapped at a defect = orbit-b | NO CONTENT as an identification | `TreeTrapping` has the mechanism | nothing joins a bound state of a defect to the orbit-b eigenvalues |
| 05:87–106 | energy is the flip; ħ per radian; spin ½ is half a flip | IN LEAN, CORRECTED | `RH.Travel.energy_is_flip_rate`, `half_quantum` V/Dec30/ShannonGravity/Travel.lean:346, 352 | one quantum is **h/2** times the flips of a cell per unit time; a round gives (2k+1)h/2 |
| 05:87 | light is the shear, gravity the breathing | IN LEAN, CORRECTED | `RH.ThesisCh12.Stiffness.rung_stiffness`, `proper_equal` V/Jan01/ThesisCh12/Stiffness.lean:45, 65 | two stiffnesses on a ring of tables, equal in proper length. Not EM and gravity |
| 00:789; 01_next:44; 05:46, 111 | photon 143+143+143, electron 142+143+143; the electron a colour defect | REFUTED as a mechanism | `ColourStack` V/Dec25/AbcStacking/ColourStack.lean (header); `one_short` V/Dec31/ThesisCh4/FrameworkJoins.lean:222 is the integer | the electron has no colour, so in that picture it is not a colour defect |

### Colour, charge, confinement

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 00:837 | charge in thirds because colour has three steps | IN LEAN | `RH.FourColours.charge_forced`, `fractional_iff` V/Jan01/FourColours/Frame.lean:268, 221 | any charge that is whole on the E₈ roots without colour is thirds of the colour digit on all of E₈; fractional exactly when coloured |
| 05:106, 118, 134; 00:808 | a 1/3 winding cannot close alone; three, or a pair, can | IN LEAN | `RH.ColourStack.confinement`:262, `baryon_steps`:153, `perfect_is_pair`:249; `RH.ClosedSums.su_colour` V/Jan01/ClosedSums/Colour.lean:143 | defects on a line have a bounded length of fault iff their colours add to 0. The cost per length is put in |
| 05:121, 297; 04:31, 56 | SU(3)_C = Stab_{G₂}(e), dim G₂ = 14 | IN LEAN | `RH.ThesisCh8.Sept.stab_eq_su3` V/Dec31/ThesisCh8/Su3Stab.lean:283; `finrank_der`, `finrank_stab` V/Dec31/ThesisCh8/DerOct.lean:267, 295 | derivations of the octonions killing e₇, as Lie algebras of matrices. That e₇ is time is a reading |
| 05:305 | colour ℤ₃ × spin ℤ₂ = ℤ₆; with conjugation S₃ | IN LEAN (part) | V/Dec31/CascadeBoxes/GaugeGroup.lean (`commutes_iff`, `six`); `Triangle.lean` in V/Jan01/LightVortex | group facts; "why a triplet has spin ½" is open there too |
| 00:826 | cos²([111],[110]) = 2/3, the same 2/3 in QCD and Koide | IN LEAN (the angle) | `RH.ThesisCh7.colour_time_two_thirds` V/Dec30/ThesisCh7/TopPair.lean:128; `diag_cos_sq` V/Dec31/ThesisCh4/SmallItems.lean:53 | QCD's 2/3 is a Casimir; nothing joins it to the angle |
| 08:14, 21 | Koide: Q = 1/3 + ρ²/6, so Q = 2/3 iff ρ = √2 | IN LEAN | `RH.FamilyCoupling.koide_iff`, `same_size`, `koide_of_contacts` V/Dec31/FamilyCoupling/Broken.lean:219, 230, 241 | `a² = 2\|μ\|²`. From the contacts of the crystal with the shares put in |
| 08:75; 09:27–33 | that √2 is the Hashimoto radius √q of B₂(167) | COINCIDENCE (December stands) | `RH.FamilyCoupling` Phase.lean | ρ is an amplitude in units of a mean, √q a norm of Frobenius roots; nothing joins them |
| 08:42; 09:38 | 163 is past the coherence bound | REFUTED (December stands) | `RH.FltInputs.ramanujan_every_level` | every level is on the circle |

### The network at 167

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 01:54; 02:49; 03:28 | charpoly B₂(167) = (T−3)(T²+T−1)Q_b, Gal(Q_b) = S₁₂ | IN LEAN | `charpoly_eq` V/Dec31/ThesisCh4/CharPoly.lean; `RH.DedekindGalois.Qb.galois_S12` V/Dec31/DedekindGalois/QbGalois.lean:532 | new since December |
| 03:137–153; 05:148–165 | two projections: orbit-a is golden and the golden field cannot reach orbit-b | IN LEAN (the algebra) | `RH.ThesisCh12.Closing.qb_golden` V/Jan01/ThesisCh12/Closing.lean:56; `RH.OneRule` `kernel`, `golden_commutant` V/Dec30/OneRule/GoldenPlane.lean:84, 91 | Q_b stays irreducible over ℚ(√5); all that commutes with B₂ is m + nφ on the golden plane. "Vacuum against matter" is a reading |
| 07:36, 86 | 163 has no golden pair; at 167 it lives on the four wild cells 4, 6, 7, 8 | IN LEAN | `vacuum_prime_conditions` V/Dec31/ThesisCh5/VacuumPrime.lean:85; `golden_off_cm` V/Dec31/ThesisCh4/GoldenCore.lean:91; `frob_minus_space_vendored` Vendor/Nov01/BrandtGolden.lean:59 | it is the −1 space of Frobenius |
| 06:85; 07:82 | 15 = 11 rational + 4 conjugate, 11 = h(−167) | IN LEAN | `fricke_fixed`, `fricke_fixed_hurwitz`, `class_numbers` V/Dec31/ThesisCh4/Cascade.lean:135, 142, 152 | fixed cells = H(4p)/2 at seven levels |
| 01:44; 00:932; 04:27 | genus 14 gives 167, 173, 181 and only 167 is 11 mod 12 | IN LEAN at the three; uniqueness NEW, PROVABLE | `genus_167`, `genus_shortlist` V/Dec31/ThesisCh5/VacuumPrime.lean:46, 58 | the note scanned p ≤ 2000. See (3).5 |
| 00:90; 01:44 | 14 vertices of the FCC Voronoi cell = dim G₂ = genus | COINCIDENCE | `voronoi_genus` V/Dec31/ThesisCh5/Quick.lean:139; `voronoi_vertices` V/Dec31/ThesisCh8/Closures.lean:59 | two true counts side by side; note 07:55 retracts it |
| 01:73 | "NB" 4, 20, 18, 38, 60, 144 = (2^{k+1} − 1) + cusp part | IN LEAN (December item 5 stands) | `RH.GapSurvival.trace_heckeMat_split`; `cavity_lock` VacuumPrime.lean:77; `ihara_two` Closing.lean:93 | Hecke traces; the true non-backtracking count at 2 is 5 |
| 01:77 | only 107 and 167 have a "framework" readout | COINCIDENCE | `rung_walks` Cascade.lean:49 | vocabulary |
| 01:100; 02:53 | the constant mode is the forced common eigenvector, "time" | IN LEAN (the mode) | `RH.ThesisCh8.Sept.photon_every_level` V/Dec31/ThesisCh8/Photon.lean:36; `RH.ThesisDirac.only_light` V/Dec30/ThesisDirac/OneWilson.lean:302 | the tree reads it as light, not time |
| 01:98; todo_insight:21 | the gap 3 − 2√2, and that it is a rate | IN LEAN | `RH.BoostRotation.gap_ge`; `RH.ThesisCh9.gap_floor_isGLB` V/Dec30/ThesisCh9/GapFloor.lean:150; `RH.Friction.family_bounds` V/Jan01/FrictionJoin/Networks.lean:66 | the greatest lower bound over the tower, and a bound on a viscosity. No Kuramoto on the network in Lean |
| 02:54 | Tr T₃² = 72, \|det\| = 27, Tr T₂³ = 34 | IN LEAN | `Z_A_mul_Z_B_trace` FrameworkJoins.lean:119; `det_B` V/Dec31/ThesisCh4/Spectrum167.lean:45 | numbers; the readings (1836, α_s) have no theorem |
| 05:210 | 71 and 167 are the twins with \|det B₂\| = 27 | REFUTED as a pair | checked | 113 has \|det\| = 27 as well |
| 06:10–16; 07:17 | α⁻¹ = 137.035999084 from B₂(167) | IN LEAN | `RH.AlphaNetwork.alpha_from_network` V/Dec31/AlphaNetwork/FromNetwork.lean:78 | one fixed point, no outside number. At δ = 0: 137.031875 at 167, 137.009807 at 163 (checked); putting 167's digits into 163 is not a test of 163 |
| 08:69 | 28 cusp poles on \|u\| = 1/√2 | IN LEAN | `ramanujan_every_level`; `RH.HorizonHecke.horizon_is_hecke_factor` | December item 6 |
| 01_next:112 | Ihara zeta of B₂(167) = Hartnoll–Yang's gas | IN LEAN, CORRECTED | `RH.GasCharge.wave_gas_HY` V/Jan01/GasCharge/Wave.lean:549 | the gas runs over all primes for one wave; Ihara's zeta is one prime over all waves. The theorem is for the billiard's waves, and takes Ramanujan's bound at every prime and the wave's zeros on the line as hypotheses (`every_wave_gas`:583 takes them from constantterm/gln's named statements) |
| 02:55 | κ_c = 1/24 | IN LEAN, CORRECTED | `RH.ThesisCh5.hop_photon` V/Dec30/ThesisCh5/Hop.lean:73 | 1/(q + 1): 1/3 on the network, 1/12 on a 12-valent lattice; 1/24 is that in another normalisation |
| 01:54; 04:24 | the network is 't Hooft's mod-p automaton | NO CONTENT | searched cellular automaton: none | commuting steps are real (`RH.BrandtCommute`), the identification is not |
| 02:56 | spectral dimension 8 → 2 | NO CONTENT | searched spectral dimension: none | the ladder is assumed |

### The theta side at level 167

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 02:127; 03:39 | Theorem 1: eleven weight-3 theta series of discriminant −167 span the CM part of S₃(Γ₀(167), χ) | IN LEAN (law and independence); equality open | `RH.LevelTheta.weight_three_167` V/Jan01/LevelTheta/Binary.lean:248; `independent_167` V/Jan01/LevelTheta/Independence.lean:407 | dimension ≥ 11 proved. Equality with the CM part, and the total 27, are not in Lean |
| 02:161; 03:94 | Theorem 3: weight 1 from the same forms | IN LEAN (the law) | `RH.LevelTheta.binary_weight_one` Binary.lean:224 | dim S₁ = 5 not in Lean |
| 02:142; 03:69–90 | Theorem 2: the non-CM part always has an inner twist by χ_p, "a genuine structural fact" | REFUTED as a discovery | searched inner twist, nebentypus: not in Lean | automatic. With nebentypus χ the adjoint of T_ℓ is χ̄(ℓ)T_ℓ, so `ā_ℓ = χ̄(ℓ)a_ℓ` for every newform (Ribet): a_ℓ is imaginary at inert ℓ and the degree is even. 16 = 2·8 is no spinor |
| 02:177; 03:119 | 27 = 1 + 10 + 16 of E₆ | COINCIDENCE | `branching` has E₆'s 27 on roots | at 263, 347, 359 the space has dimension 43, 57, 59 |
| 06:110; 10:10, 31, 48 | S₄(Γ₀(167)) = 41 = 15 + 26 = H(167) + dim F₄(26); "the matter bridge constructed" | REFUTED as F₄; the split is NEW, PROVABLE | traces: `RH.LevelTheta.weight_four_traces` V/Jan01/LevelTheta/Orders167.lean:235 | the two parts are the signs of Fricke: (41 ∓ 11)/2, 11 = h(−167) = fixed cells. Same rule at 23 (1 + 4), 47 (3 + 8), 263 (26 + 39) (checked). See (3).1 |
| 10:24; 08:88 | the obstruction is 14 = dim G₂ | COINCIDENCE | — | 14 is the genus |
| 10:36 | class numbers of 8 CM blocks sum to 19 = m₆ | COINCIDENCE | — | note flags it |
| 03:163; 06:120 | additive lift / Borcherds product | NO CONTENT yet | searched Gritsenko, Borcherds, Maass lift | no statement is made that could be proved |
| 01:106; 02:58 | OpenAI's unit-distance disproof as the prototype | NO CONTENT for the tree | searched unit distance, Golod: not in Lean here; `RH.PlaneSeven` is another problem | nothing joins it to E₈ |

### Numbers

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 00:942–950 | Ω = 13/19, 96/361, 18/361 | COINCIDENCE | `RH.ThesisCh12.Numbers.budget` V/Jan01/ThesisCh12/Numbers.lean:216 | the closure is arithmetic |
| 00:20, 982–988; 01:75 | m = m_e φⁿ, quark formulas, 107, G ∝ φ^{−214} | COINCIDENCE | `RH.ThesisCh12.Stiffness.electron_rung` Stiffness.lean:55 | φ^{−214} is a stiffness ratio at rung 107 there; as G it is 8 % off |
| 00:973, 1119 | 3/13, 13/16, 13/6 | COINCIDENCE | `charges_cancel` Generations.lean:123 | the tree's own weak mixing is 3/8 where the couplings are one |
| 00:1093; 01_night:72 | 12 = 8 + 3 + 1 contacts = gauge bosons | COINCIDENCE | `btv` Numbers.lean:197 | |
| 00:1109 | Re s = ½ = 6/12 | COINCIDENCE | — | |
| 00:163; 00:1085 | k! periodicity; dim Sp(6) = dim E₆ = 78 | COINCIDENCE | — | |
| 00:908; 01_next:147–149 | C₅ ≈ 5.74; 95.66 GeV; Ω_DM/Ω_b | NO CONTENT here | — | not judged |

## (2) One line per file

- **00 complete journey** — colour split, three generations, charge in thirds, d = 8 golden extremality, jitterbug and the FCC slice are in Lean, several corrected; the CP³ horizon is wrong; masses, Ω and Monster primes are coincidence.
- **01 dimensional reduction** — jitterbug, trace ladder, S₁₂, genus in Lean; the fold past the octahedron refuted for the symmetric motion; "jitterbug = gravity" has no content.
- **01 next steps** — a plan; the primon theorem holds for the billiard's waves (`wave_gas_HY`); the 960 note has no double copy in it.
- **01 night work plan** — a plan; its claims are in 00.
- **02 session discoveries** — S₁₂, forced mode, CM theta series in Lean; inner twist automatic.
- **03 CM–E₈ bridge** — Theorem 1 half in Lean (independence), two-projection algebra in Lean, Theorem 2 automatic, E₆ dictionary a coincidence.
- **04 roadmap** — T2, T4, T5 and the 1/4 of T9 are now theorems; T1, T10 and T14 have no statement.
- **05 insights** — the richest: ν = 1/3 and the FCC trapping threshold are real and unbuilt; confinement, flip energy, two projections in Lean; R(0) = 12 a coincidence.
- **06 α chain** — α in Lean from the network; the CP³ lead is wrong; 41 = 15 + 26 is the Fricke split.
- **07 why 167 not 163** — its conditions are in Lean (`vacuum_prime_conditions`); its own retraction of 14 is right.
- **08 Koide** — the algebra in Lean; the identity with √q stays a coincidence.
- **09 letter** — not to be sent as written (December stands): the 163 and "same 2" paragraphs are false.
- **10 T1 status** — the bridge to F₄ is the Fricke split; the degree-2 theta step is right and partly in Lean.
- **important.md** — bookkeeping of 06; no new claim.
- **todo.md** — two pointers; no claim.
- **todo_insight.md** — the gap floor is in Lean; vacuum and matter are a reading.

## (3) New and provable, exact statements

1. **Weight 4 at 167 splits by the class number.** With the fifteen orders `O_i` of `LevelTheta/Orders167`, `V_i` the trace-zero part of `O_i ⊗ ℚ` (dimension 3) and `M = ⊕ V_i^{O_i^×}`: `dim M = 13·3 + 1 + 1 = 41`; the Fricke map has trace `−11` on `M`, so its eigenspaces have dimensions 15 and 26. In general the trace is minus the number of fixed cells: each fixed cell carries √−p ∈ O_i, a half-turn on `V_i` (trace −1), and at j = 1728 and 0 it turns the one kept axis over (trace −1). Rests on `units_eq` Orders167.lean:218, `frob_fixed_eleven` GoldenCore.lean, `fricke_fixed` and `fricke_fixed_hurwitz` Cascade.lean:135, 142. Checked on the tree's own fifteen Gram matrices: a trace-zero vector of norm 167 in the two-sided prime ideal exists in exactly the eleven fixed orders (not in 4, 6, 7, 8), and at the two cells with extra units it is at right angles to their axis. Needed in Lean: those eleven vectors, and the isometry for the two swapped pairs. That `M` is S₄(Γ₀(167)) is Eichler's theorem, not used.
2. **Springs on the jitterbug.** `C_ijkl(t) = Σ_{v ∈ P t} v_i v_j v_k v_l` has `C₁₁₁₁ = 4(1 + t⁴)`, `C₁₁₂₂ = C₁₂₁₂ = 4t²`; for t ≥ 0 it is isotropic iff t = φ^{±1}. Poisson's ratio along an axis, `C₁₂/(C₁₁ + C₁₂) = t²/(1 + t² + t⁴)`, is 1/3 at the cuboctahedron and 1/4 at the icosahedron. In dimension d, central springs on a 4-design have `ν = 1/(d + 1)`: 1/5 for the 24 ways, 1/9 for E₈; never 1/(d − 1). Rests on `RH.Jitterbug.mom_P`:419, `isDesign_five_iff`:489, `RH.ThesisDirac.ways_four` V/Dec30/ThesisDirac/OpenWays.lean:206, `mixed_sq`. It corrects the use made of `poisson_incompressible` (ν = ½) in the derivation chain §9.2.5.
3. **Every split of E₈.** For an orthogonal projection P of rank k on ℝ⁸, `Σ_{roots} |Px|² |(1 − P)x|² = 12 k (8 − k)`. From `mixed_sq` Stencil.lean:83 by summing over two orthonormal frames. Corollary: the 960 of note 00.
4. **A defect in the FCC crystal.** For A the adjacency operator on ℓ²(FCC) and V > 0, `A + V δ₀` has an eigenvalue above 12 iff `V > V_c`, `1/V_c = ∫_{T³} dk / (12 − λ(k))`, and `0 < V_c < 12` strictly (Jensen, as λ has mean 0). Value 8.924. The argument is `bound_state_iff_green`'s with the Fourier symbol of V/Dec31/ThesisCh10/Continuum.lean (`sym`, `symbol_rate`) for the convergence at k = 0.
5. **Genus 14.** For p prime, `ModularCurve.genusFormula p = 14 ↔ p = 167 ∨ p = 173 ∨ p = 181`, and with `p % 12 = 11` only 167. From `psi_prime`, `nu_card` VacuumPrime.lean:38, 41: `p + 1 = 168 + 3ν₂ + 4ν₃`, ν ∈ {0, 2}, so p ∈ {167, 173, 175, 181}.
6. **No extremal hole with a spin off.** If `∏_{i<N}(r² + aᵢ²) − μ r^p` and its derivative vanish at r > 0, with p = 1, or p = 2 and N ≥ 2, then every aᵢ ≠ 0. Extends `extremal_ratio` Substrate.lean:38.
