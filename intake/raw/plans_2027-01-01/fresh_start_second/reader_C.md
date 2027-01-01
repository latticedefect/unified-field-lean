# Reader C: fresh_start 35–40, insights.md, notes.md against the tree (2027-01-01)

All eight files read to the last line. Paths below are under `Vendor/Whole/` unless they start otherwise. "Checked" = python3 (integers, rationals, one rank mod a 61-bit prime), scripts in
`/private/tmp/claude-501/s/508739689635/scratchpad/calcC/` (`wt4.py`, `nb6.py`, `g431.py`). No Lean was built: everything marked NEW is a statement to prove, not a theorem.

## 1. Claims

### The weight-4 bridge ("orbit-b → F₄(26)")

| note | claim | status | Lean / search | why |
|---|---|---|---|---|
| 36:16–53, 37:41, 37:134, notes 5–8 | degree-2 harmonic theta of "the 15 lattices" spans exactly the 26-dim weight-4 orbit, excludes the 15-dim one; `T₃,T₅,T₇` traces 11, 34, 83 | **NEW, PROVABLE, CORRECTED** | data: `RH.LevelTheta.Gz`, `units_eq` Jan01/LevelTheta/Orders167.lean:218, `weight_four_traces` :235 (only the traces −2,−2,8,−2 on all 41); law: `theta_multiplierP` Jan01/LevelTheta/Harmonic.lean:225; eleven: `RH.ThesisCh4.frob_fixed_eleven` Dec31/ThesisCh4/GoldenCore.lean:96. Open in dag/plans/2026-12-31_thesis_ch8 item 132 and plan step 8 | The numbers are right (checked: rank 26, Hecke stable to n = 45, traces of T₂,T₃,T₅,T₇ = 5, 11, 34, 83). The statement is not: the lattices used are the right ideals of ONE order, Sage's, which is the one with `i`, `j = 1728`. Based at `j = 1728` or `j = 0` the rank is 26; based at any of the other 13 classes, or with the fifteen left orders, it is **41 = everything**. At a CM corner the extra unit `u` forces `f(corner)` onto the axis of `u`, and the element π of norm 167 inverts that axis, so a form of the other Fricke sign vanishes there |
| 36:147 | degree 4 (weight 6) fills the whole new space 29 ⊕ 40 = 69: "negative" | NEW, PROVABLE | as above | Same mechanism. Invariants of the order-2 unit in spin 2 have both signs of π, so from `j = 1728` both parts are seen; from `j = 0` only the 40. Dimension 69 and split 40 + 29 come out of the count below |
| 36:16, 36:81, 37:41, notes 10–33 | 26 = dim F₄ fundamental; 14 = dim G₂ obstruction; 15 = H(167) orbit | COINCIDENCE | — | `dim = 13(2l+1) + inv₂ + inv₃`; π is a half-turn, trace `(−1)^l` at each of the 11 classes over 𝔽₁₆₇: weight 2: 15 = 13 + 2; weight 4: 41 = 26 + 15; weight 6: 69 = 40 + 29. 26 = (41 + 11)/2 with 11 = h(−167). No F₄ enters |
| 36:66, 36:121 | `S₃(Γ₀(167),χ)` = 27 = 11 CM + 16 | IN LEAN in part | `RH.LevelTheta.independent_167` Jan01/LevelTheta/Independence.lean:407 (11 independent weight-3 CM thetas); the 16 is not there | gives ≥ 11; no dimension formula with character |
| 37:43–47 | orbit-b's degree-12 field does not contain √5 | NEW, PROVABLE (small) | `RH.DedekindGalois.Qb.galois_S12` Dec31/DedekindGalois/QbGalois.lean:532; searched "no subfield", "primitive", "√5 ∉" | S₁₂ has primitive point stabiliser, so `ℚ(α)` has no proper subfield at all |
| notes 63–86 | S₁₂ of orbit-b | IN LEAN | same | new since December; the "only the Borcherds lift survives" inference is not a theorem |
| 36:63, 37:122, 37:62 | SU(3) = Stab_{G₂}(e₇), dim 14, 8 | IN LEAN | `RH.ThesisCh8.Sept.finrank_der`, `finrank_stab` Dec31/ThesisCh8/DerOct.lean:267, 295; `stab_eq_su3` Dec31/ThesisCh8/Su3Stab.lean:283 | |
| 36:100–130 | 240 = 72 + 6 + 162, 162 = (27,3)+(27̄,3̄) | IN LEAN | `RH.ThesisCh8.Sept.colour_split` Dec31/ThesisCh8/Counts.lean:34; `RH.ExceptionalSplits.matter_card`, `matter_one`, `matter_two` (81 + 81) Jan01/ExceptionalSplits/E8Colour.lean:360, 368, 377 | |
| 36:69, 37:121 | 168 = |Aut Fano| = coloured roots = 12 × 14 join | COINCIDENCE | `aut168` Dec31/ThesisCh8/FanoAut | three counts equal to 168; nothing joins orbit-b's 12 to the roots |
| notes 142–221, insights 2–5 | Weyl vectors, multiplicities summing to 41 | NO CONTENT here | searched "Borcherds" | basis lifts, not of orbit-b; the 41 is a dimension |

### Which prime: 144

| note | claim | status | Lean / search | why |
|---|---|---|---|---|
| insights 16, 20–26, 31, 51, 189–192; 37:61 | `NB₆(p) = Tr T₆₄ = 144` at 167 ALONE, "global" | **REFUTED** | four levels only in Lean: `RH.ThesisCh5.VacuumPrime.cavity_lock` Dec31/ThesisCh5/VacuumPrime.lean:77; the tool: `RH.EichlerTrace.eichler_trace_formula` Jan01/EichlerTrace/Assembly.lean:99 | **431 has it too.** Eichler's sum over all primes 5 ≤ p < 1741 gives exactly {167, 431}, and past that `(p−1)/12 > 144`. Checked a second way on the 37-point graph of `Φ₂` at 431: `Tr T_{2^k}` = 37, 2, 44, 12, 66, 46, 144. Chapter 5 (l. 2113–2121) says 167 alone for p < 400 and then "the unique prime"; chapter 7 (l. 167) has {167, 431} |
| insights 15–17 | genus 14 at 167, 173, 181; genus 14 AND 144 only at 167 | IN LEAN at those levels | `cavity_lock`; `RH.ThesisCh10.Action.genus_fourteen` Dec31/ThesisCh10/Action.lean:391 (arithmetic) | the conjunction survives; 431 has genus 36 and no golden factor (checked) |
| (ch. 5 l. 2116, met on the way) | `NB₆(367) = 361 = 19²` | REFUTED | — | 196 = 14², by the trace formula and by the graph |
| 35:321, 35:1687, insights 36 | 144 = central shell of the Elser–Sloane / H₄ projection | IN LEAN, CORRECTED | `RH.ThesisCh12.Moments.radius_classes` Jan01/ThesisCh12/Moments.lean:181 (24, 24, 144, 24, 24) against `RH.ThesisCh4.FoldShells.shell_values`, `shells` Dec31/ThesisCh4/FoldShells.lean:61, 110 | the five classes are those of `[I | φI]`; the H₄ fold has two shells. So 144 is not an H₄ shell |
| 37:55–58, 40:36 | E₈: {1, 56, 126, 56, 1}; fourth moment 144 | IN LEAN | `RH.ThesisCh8.row_sum` Dec30/ThesisCh8/Roots.lean:67, `fourth_moment` :77; `RH.PackingJoins.e8_isDesign_seven` Dec24/PackingJoins/DesignsGegenbauer.lean:732 | |
| 35:459, 35:983, 37:76 | NB₆ counts non-backtracking closed walks | IN LEAN, CORRECTED | `RH.ThesisCh10.Ihara.two_counts` Dec31/ThesisCh10/Ihara.lean:166 | 144 is `Tr T₆₄`; the closed non-backtracking count is 83 at length 6 (and 144 at length 7) |
| insights 197, 205 | genus = dim of F₄, E₆, E₇ at 631, 941, 1601 | COINCIDENCE | — | genus ≈ p/12 hits most integers |

### Dirac, hopping, the mod-12 table

| note | claim | status | Lean / search | why |
|---|---|---|---|---|
| 38:29–43 | Dirac's operator is the hop to the twelve FCC neighbours | IN LEAN | `RH.ThesisDirac.hop_is_dirac` Dec30/ThesisDirac/FccDirac.lean:355 | exact on plane waves at every spacing |
| 38:47–54 | light cone as a → 0 | IN LEAN | `light_cone` FccDirac.lean:101 | energy → √(m² + k²) |
| 38:53 | Wilson's term lifts the doublers | IN LEAN | `massless_iff` FccDirac.lean:136, `one_massless_wave` :290; in 4D with the network at each site `only_light` Dec30/ThesisDirac/OneWilson.lean:302 | |
| 38:64–75 | A_μ behind W_even; coupling | IN LEAN, CORRECTED | `minimal_coupling` Dec30/ThesisDirac/FccField.lean:149; `RH.OneLagrangian.maxwell_of_action`, `charge_kept` Jan01/OneLagrangian/Action.lean:115, 170 | the field is the phase of a link, not the bivectors of a 4 × 4 block |
| 35:1165, 38:54 | κ_c = 1/24 | arithmetic only | `RH.ThesisCh10.Clifford.wilson_arith` Dec31/ThesisCh10/Clifford.lean | follows from r = 3, which is put in; the graph's own value is 1/3 |
| 38:91–117 | 4, 2, 2, 0 asymmetric-T₂ vertices by p mod 12, "exact, no exceptions 50–700" | **NEW, PROVABLE** | in Lean at four levels only: `asym_four`, `asym_levels` Clifford.lean:39, 151; `chiral_iff` Dec14/Exchange167/Exchange167.lean:199. `chiralCount` Dec31/ThesisCh5/FrameworkPorts.lean:200 is a table written as a definition, and `chiral_at_*` only evaluate it | true at every p ≥ 13 for ordered pairs (checked on the Φ₂ graph at every p < 200 with p ≢ 1 mod 12; at p ≡ 1 all weights are 1, so by `chiral_iff` there is nothing); exceptions 5, 7, 11; the vertex count is 3 at 23 and 47 (54000 ≡ 287496), the pair count still 4 |
| 38:102 | "4 chiral vertices ⇒ full Cl(1,3)" | COINCIDENCE | `antisym_sq` Clifford.lean | two 2 × 2 blocks; the Clifford structure is chosen (ch. 10 items 114, 119) |
| 38:79–87 | p = 11, 37 carry all four γ's | NO CONTENT | — | depends on a basis; not a theorem about the network |
| 35:1160–1162 | signature from c·c, d·d | COINCIDENCE | ch. 10 item 119 | put in by γ⁰ = σx ⊗ I |

### Trapping, mass, the Möbius ring

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 37:98–102 | trap threshold; binding (√2 − 1)²; at V = 3/2 the state sits at 3 | IN LEAN, CORRECTED (December) | `RH.TreeTrapping.threshold_two`, `binding_two`, `vacuum_bound_state_two` Dec14/TreeTrapping/TreeTrapping.lean:636, 703, 697 | 1/√q only at q = 2 |
| 37:115 | lepton = light on a Möbius ring, half-twist = spin ½, and the twist is what gives mass | **IN LEAN** (the mathematics) | `RH.LightVortex.still_wave_iff`, `mobius_spin`, `light_is_matter`, `electron_ring_is_mobius` Jan01/LightVortex/Mobius.lean:72, 104, 139, 203 | massless wave iff the twist is whole; least energy × radius = ½; the 197 wave is a Möbius wave on a ring of five. That the electron is this is a reading |
| 37:95 | √2 = √q = SU(2) root = spin-½ | COINCIDENCE | — | equal at q = 2 only |
| 37:74 | orbit-b × m_p/π = mesons | COINCIDENCE | — | December stands |
| 35:157–188 | mass = imbalance of three colours | algebra IN LEAN | `RH.ThesisCh4.imbalance_energy`, `colour_hop` Dec31/ThesisCh4/Substrate.lean:165, 160 | no mass derived |
| 35:1382–1429 | gravity φ⁻²¹⁴, Λ | COINCIDENCE | — | December stands |
| 35:817–850 | φ-similar shells found the mass base | partly IN LEAN | `RH.LightVortex.electron_is_a_wave` Jan01/LightVortex/Wave.lean:65 | 107 hops = −φ⁻¹⁰⁷, 107 = 2σ₂ + σ₁ at 197; that the amplitude is the mass is a reading; `leptons_miss` :101 |

### α, digits, g−2 (the part December left)

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 35:253, 1848–1881 | α⁻¹ = 137 + Tr[B(β − B)⁻¹] + δ | IN LEAN | `RH.AlphaNetwork.alpha_from_network` Dec31/AlphaNetwork/FromNetwork.lean | all integers now from B₂(167), base included; why each sits at its corner is open |
| 35:228, 235, 280 | "digits are derived: c = A⁻¹·RHS reproduces the arrays, self-validation" | REFUTED as evidence | `RH.ThesisCh7.Particles.digits_forced` Dec31/ThesisCh7/Digits.lean:97; `RH.ThesisCh6.DigitStructure.integer_solution_iff`, `balanced_count` Dec31/ThesisCh6/DigitStructure.lean:57, 125 | `digits_forced` holds for EVERY integer vector c: A is invertible. With six of the eight values fixed 7,645 balanced vectors remain. The content is in the choice of the eight values |
| 35:243–251 | pion, proton, … to 0.000 ppm | COINCIDENCE | constraint values in Digits.lean:74–88 | eight free base-240 digits reach any number to 10⁻¹⁹; the match has no content until the RHS is derived |
| 35:1613–1629 | δ = g(1/240) | IN LEAN | `deltaNet_eq` FromNetwork.lean | a change of notation |
| 35:1639–1655 | g−2 leading digits −53 = −σ₂(197), 134 = σ₄ − 144 | IN LEAN (the integers) | `g2_leading` Digits.lean:251 | the integers are equal; the identification with the moment is not derived |
| 35:1652 | 53 in 197/144 of C₂ | COINCIDENCE | searched 197/144 | 197 = 144 + 53; nothing joins them |
| 35:720, 727, 264 | g−2 equation is a polynomial of degree H(p) + 1 | IN LEAN | `RH.ThesisCh7.Golden.g2_polynomial` Dec31/ThesisCh7/Golden.lean:280 | δ is free: for every target a there is a δ. So no value of a_e, a_μ is predicted |
| 35:1017 | a_τ = 0.00116144 | not derived | searched "tau", item 167 of ch. 7 | rests on setting δ_τ = 0 |
| 35:1761–1814 | the note's own control: g−2 digits not forced | stands | ch. 7 item 166 | the best paragraph of the file |
| 35:1823–1828 | δ is no resolvent: no integer matrix has Tr Mᵏ = c_k | NEW, PROVABLE (small) | searched "power sums", "Newton"; nearest `RH.ThesisCh6.…delta_not_occupation` Dec31/ThesisCh6/Occupation.lean:40 | (Tr M)² ≡ Tr M² mod 2, and 1² ≢ −2 |
| 35:761 | Tr B₃² = 72 | IN LEAN; 1/√72 = α_s COINCIDENCE | `Constants.Z_A_mul_Z_B_trace` | |
| 35:774–783 | H = 17, 23, 29 are E₈ exponents | IN LEAN (numbers), COINCIDENCE | `RH.ThesisCh4.Cascade.class_numbers` Dec31/ThesisCh4/Cascade.lean:152 and neighbours | |
| 35:1015 | C₅/C₄ = −3 | COINCIDENCE | — | no derivation |
| 35:1680–1709 | wobble = perp axis; cosines of digit vectors | NO CONTENT | — | uses [I | φI], not the H₄ fold; angles of digit strings |

### Black holes, fluids, heat

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 35:995, 1111, 40 (8D) | r₊/a = 1/√5 exactly at d = 8 | IN LEAN | `RH.ThesisCh4.extremal_ratio`, `extremal_even`, `golden_extremality_iff` Dec31/ThesisCh4/Substrate.lean:44–69 | equal spins, even d ≥ 4. December: "not built" |
| 35:450–456, 984–1006 | Damour: horizon has η = 1/16π, ζ = −1/16π; η/s = 1/4π | **NEW, PROVABLE** (with Raychaudhuri as the input) | searched viscosity, membrane, KSS, bulk; nearest `RH.PenroseFocusing.penrose_focusing` Dec25/PenroseFocusing/Focusing.lean:83, `RH.…entropy_quarter` Jan01/LeadJoins/Entropy.lean:74, `RH.Friction.viscosity_bounds` | see section 3 |
| 35:986–992 | discrete ratio does not tend to 1/4π | stands (own negative) | — | |
| 35:457–463 | shear = EM, compression = gravity from walk counts | NO CONTENT | — | labels |
| 35:1048–1061 | every mode of Z_p is Bose–Einstein | IN LEAN, CORRECTED | `RH.ThesisCh12.KreinGas.occupation_sign_167`, `never_condense`, `first_pole` Jan01/ThesisCh12/KreinGas.lean:105, 79, 85; photon `RH.DensityFabric…photon_vacuum` Dec28/DensityFabric/PhotonCondensate.lean:99 | for λ < 0 the occupation is negative and −ln(qλ) is not real: 8 modes are Bose, 7 are not. The pole at 1/3 is right |
| 35:1309–1333 | 3 = rotation planes in 8D = colours = space | count IN LEAN, COINCIDENCE | `RH.ShtukaRungs.photon_centre_rotationPlanes` | |
| 35:1097–1129 | rootless ⇒ free ⇒ Ogg | REFUTED (December) | `RH.OggTheorem.ogg` | |
| 35:471–477, 1444–1454 | volumes: cuboctahedron/octahedron = 5, octahedron/tetrahedron = 4 | NEW, PROVABLE (small) | `RH.ThesisCh4.tetra_gram_det` Substrate.lean:117, `RH.Jitterbug.P` Dec14/Jitterbug; searched volume, hull | true |
| 35:476 | "twist up ⟺ volume down" | REFUTED | same | at fixed edge the hull's volume first GROWS from the cuboctahedron (2.3570 → 2.4092 at t(t+1)² = 3, t = 0.8637) and only then falls |
| 35:323–327 | exponents 60 + 60 | IN LEAN | `RH.ThesisCh4.Cascade` Cascade.lean:258 ff.; `RH.TwinLink` CoxeterIcosian | the split is ±1 against ±2 mod 5 |

### Quantum mechanics

| note | claim | status | Lean | why |
|---|---|---|---|---|
| 39:43–52 | e^{−iBt} unitary, Σ|U|² = 1 | IN LEAN | `RH.ThesisCh11.Closes.flip_unitary` Jan01/ThesisCh11/Closes.lean:82; `RH.Thesis.Framework.QuantumMechanics.born_conservation` QM.lean:43 | in the mass pairing. December: "unsupported" |
| 39:21, 52 | conservation = Ramanujan's property | REFUTED | `weighted_unitary` Closes.lean:38 | needs only WB = BᵀW (detailed balance), no bound on eigenvalues |
| 39:49 | |amp|² is the round trip | IN LEAN | `round_trip` QM.lean:61 | U† reversed times U |
| 39:36 | |u| = 1/√2 for the 14 cusp modes | IN LEAN | `RH.ThesisCh10.Ihara.ramanujan_circle_167` Ihara.lean:99; every odd level: `RH.Propagator.mode_mass_every_level` Dec31/OneLoop/NetworkMass.lean:73 | as a probability ½ it is a reading |
| 39:22, 53 | Tr U = Ihara zeta | IN LEAN, CORRECTED | `tailless_split`, `pencil_traces` Jan01/ThesisCh11/Paths.lean:66, 129; `walks_are_orbit_sums` Dec31/ThesisCh5/FlipOrbits.lean:43 | Tr Bᵏ counts all closed walks; the zeta's coefficients are another sequence |
| 39:38, 94 | the qubit is exactly q = 2 | IN LEAN, CORRECTED | `ramanujan_eq_tsirelson_iff`, `ell_not_chsh` Jan01/ThesisCh11/Bounds.lean:56, 66; `chsh_golden` Dec30/MeasurementFrobenius/GoldenBell.lean:256 | 2√ℓ is Bell's quantum bound only at ℓ = 2 |
| 39:66, 72–77 | collapse = Atkin–Lehner | IN LEAN (the channel) | `RH.MeasurementFrobenius.readout_eq_proj` Readout.lean; `readout_trivial_iff_monster` Dec30/MeasurementFrobenius/MeasurementFrobenius.lean:168 | the readout does nothing exactly at the Monster primes. Golden plane is Fricke −1 on the permutation (`fricke_minus` Dec31/ThesisCh4/Spectrum167.lean:40), against 39:73 |
| 39:68 | [x, B] ≠ 0 | IN LEAN | `position_not_commute` QM.lean:278 | |
| 39:59–65, 40:21 | R(2π) = −1 | IN LEAN | `RH.LightVortex.mobius_two_turns` Jan01/LightVortex/Mobius.lean:98 (a wave with half a turn changes sign in one round, returns in two) | ħ as the flip's 2π is a reading |
| insights 342–360 | Diósi–Penrose lifetime ħ/E_G, cutoff R₀ | IN LEAN | `RH.PenroseCollapse.energy_pos`, `two_places`, `two_places_mono`, `slower_than_compton` Dec25/PenroseCollapse/Collapse.lean:278, 314, 337, 377 | proved for any cutoff ε; the note's own test (R₀ ≳ 10⁻¹⁰ m) excludes a Planck-size cell |
| 40:10–23 | the universe is integer arithmetic | NO CONTENT | — | a stance |
| 37:69–85 | Ihara zeta = Lagrangian | IN LEAN, CORRECTED | `RH.ThesisCh10.Ihara.bass_change` Ihara.lean; `RH.ThesisCh10.Action` saddle | the identity is the change of variable; a light-and-matter action is `RH.OneLagrangian` |
| 35 §§A, C–H, K, N–T, R; insights 220–340 | jitterbug cosmology, [111] = time, units | NO CONTENT | — | labels without an equation |

## 2. One line per file

- **35**: a collage; what is mathematics in it is in Lean (α, E₈ counts, r₊/a, g−2 polynomial); the "capstone" has no evidential content (any digits fit an invertible A); its §5 and §6 negatives are sound; the one physical statement not built is Damour's horizon fluid.
- **36**: right numbers, wrong reason; the 26 is the base point `j = 1728`, not F₄. The best nugget of the eight.
- **37**: trapping and the Möbius ring are in Lean; the meson list and 168 = 12 × 14 are not maths.
- **38**: hop = Dirac, light cone, one fermion: in Lean since 30 December; the mod-12 table is a real theorem nobody has stated for all p.
- **39**: nearly all in Lean (ThesisCh11, MeasurementFrobenius); "unitarity = Ramanujan" false.
- **40**: stance; its integers are in the other files.
- **insights.md**: "144 only at 167" is false (431); the Penrose paragraph is in Lean.
- **notes.md**: the 26-dim span, explained under 36; the Borcherds part carries nothing to prove.

## 3. NEW, PROVABLE: exact statements

1. **The split of the weight-(2l+2) Brandt module at 167** (finite linear algebra). `M_l = {f : classes → V_l, f(i) fixed by O_i^×}`, `V_l` spin l; W by the two-sided ideal of norm 167.
   `dim M_0, M_1, M_2 = 15, 41, 69`; `tr W = (−1)^l · 11`; parts (13, 2), (15, 26), (40, 29).
   Lemma (corner): if `u ∈ O_i^×` is not ±1 and `π ∈ O_i` has norm p, trace 0 and `πu = ūπ`, then `f ∈ M_1`, `Wf = f` gives `f(i) = 0`.
   Corollary: the degree-2 thetas based at a corner lie in the W = −1 part (W the ideal of norm 167 acting on classes and fibres; the sign it has on the golden plane at weight 2); equality, 26, is a finite check (done numerically). From any other class, all 41 (Eichler's basis theorem at weight 4). At weight 6 the same count gives 69 = 40 + 29, and from `j = 0` only the 40.
   Rests on: `Orders167` (`Gz`, `units_eq`, `complete`), `theta_multiplierP`, `frob_fixed_eleven`. Needs new data: the ideals `I_i I_j⁻¹` (the tree has the left orders, not the connecting ideals), and the maximality/multiplication that Orders167 says it does not check.
2. **144 at two primes.** For p ≥ 5 prime, Λ maximal in the algebra ramified at p and ∞: `grossTrace Λ 64 = 144 ↔ p = 167 ∨ p = 431`. By `eichler_trace_formula` (m = 64) it is `eichlerSumP p 64 = 144`; `hurwitzP ≥ 0` gives `(p − 1)/12 ≤ 144`; then the primes below 1730. To say it for `Tr p₆(B₂(p))` one needs the norm-2^k recursion at every level (the tree has k ≤ 2: `brandt_trace_sq`); or only the counterexample: a `RH.FillM8.BrandtCert 37` at 431.
3. **The mod-12 table.** For every prime p ≥ 13: `#{(x, y) supersingular : B₂(x,y) ≠ B₂(y,x)} = 2·[p ≡ 2 mod 3] + 2·[p ≡ 3 mod 4]`. `Φ₂(X, 0) = (X − 54000)³`, `Φ₂(X, 1728) = (X − 1728)(X − 287496)²`; 54000 and 54000 − 1728 = 2⁴3³11², 287496 = 2³3³11³, 287496 − 1728 = 2³3⁶7² are units for p ≥ 13. Rests on `RH.PastExtremal.EntryMult.entry_eq_rootMult` Dec27/PastExtremal/EntryMult.lean:267, `ModularCurve.ModularPolynomialData.phi_eq_phiTwo` (Vendor/FLT/Theorems), `RH.FltInputs.Levels.ssHeckeMatrixC_balance` Dec23/FltInputs/Applied.lean:155.
4. **A horizon is a fluid (Damour).** If `θ′ = κθ − θ²/2 − σ² − 8πT`, then with `Σ = −θ/8π`, `P = κ/8π`, `η = 1/16π`, `ζ = −1/16π`: `Σ′ + θΣ = −Pθ + ζθ² + 2ησ² + T`, and these η, ζ are the only constants for which it holds for all data; with entropy ¼ per area `η/s = 1/4π`. Algebra on Raychaudhuri's equation, which stays a hypothesis as in `penrose_focusing` (there with κ = 0 and another normalisation of σ).
5. Small: (a) the jitterbug's volume: 8 tetrahedra `(1 + t³)/6` and 12 of `2t/6`, `V(t) = (4/3)(1 + 3t + t³)`, edge² = 2(t² − t + 1): ratio 5 at t = 1 against t = 0, greatest at fixed edge where `t(t + 1)² = 3`; (b) no integer matrix has `Tr M = 1`, `Tr M² = −2`; (c) `ℚ(α)`, α a root of `Q_b`, has no proper subfield, so √5 ∉ ℚ(α).

## 4. What was searched for the word "absent"

`rg` over Vendor/Whole, Vendor, Theorems, Solutions, intake (Lean) and docs, dag (notes): 54000, 287496, 431, chiralCount, asym, Raychaudhuri, viscosity, membrane, KSS, bulk, volume/hull, 26-dim, 15 + 26, weight-4, harmonic, power sums, Newton, resolvent, subfield, primitive, 197/144, Koide, doubler, hopping, Diósi; docs/ARCHITECTURE.md whole; the work lists of chapters 8, 10, 11 (read), 5, 6, 7, 12 (by item).
`scripts/search_tree.sh` was run with whole sentences, which it treats as one phrase, so its empty answers were not used.
