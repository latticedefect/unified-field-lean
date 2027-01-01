# new-physics/fresh_start, read a second time against the tree (2027-01-01)

Tom: "can you go through the fresh start md … see if they make sense or latch on to the lean it older and speculative work but maybe
some nuggets in there". 87 notes, May–June 2026 (new-physics @ `43fd40e`; the folder has not changed since the first reading on
14 December, `intake/raw/plans_2026-12-14/fresh_start_dig/LOOKED_AT.md`, which gave `AlphaDigits`, `TreeTrapping`, `VertexWalks`,
`ZetaLadder`). Seven readers, every note read whole, every cited statement opened in its file. One row per claim, with note:line
and path:line: `intake/raw/plans_2027-01-01/fresh_start_second/reader_A.md` … `reader_G.md`. Exact checks in `…/checks/`. No Lean
built during the reading. Items 1–3 below were built the same day (joins 887–889); the rest are not yet built.

## The picture

Since 14 December the tree has proved most of the notes' structural claims, usually in a corrected form: the golden 8D cell as a
vacuum solution; colour as the stabiliser of the time unit in the octonions; charge in thirds; confinement of colour on a line; the
hop to the twelve FCC neighbours as Dirac's operator; unitarity of the flips; the Möbius ring as spin ½; light closing at 429 cells;
the stiffness ratio φ⁻²¹⁴ at rung 107; the Yang–Mills gap in the Deligne form; and, in note 77's RH programme, both jaws of the
pincer, T*T and the throat. The December verdicts "not built" and "not relevant" are out of date for about thirty notes.

Five notes carry mathematics that is right and not yet in Lean, and the checks here confirm it. The best is the weight-4 split at
167: it is the open step 8 of `2027-01-01_level_N_theta_plan.md`, and it explains the notes' "26 = F₄". The numerics stay
coincidence: masses to ppm, glueballs, the QED integer readings, φ⁻²¹⁴ as `G`, the Monster-prime labels, 15 = H(167), 168 = 167 + 1,
and NB₆ = 144 = M₄(E₈).

## 1. New and provable, checked here (ranked)

1. **[built: `RH.LevelTheta.Fricke.fricke_split`, `Vendor/Whole/Jan01/LevelTheta/FrickeSplit.lean`, join 887]** **The weight-4 split at 167 is fixed by the class number** (notes 06:110, 10:31, 36:16–53, 51:520, notes.md; readers A, B, C, E
   independently). `dim S₄(Γ₀(167)) = 41` splits under Atkin–Lehner as 26 + 15, with `T₂, T₃, T₅, T₇` traces `5, 11, 34, 83` on the
   26 and `−7, −13, −26, −85` on the 15 (Sage, modular symbols; their sums are the tree's `weight_four_traces` `−2, −2, 8, −2`). The
   reason: on the Brandt side `dim = 13·3 + 1 + 1`, and the norm-`p` element `π ∈ Oᵢ` of each of the 11 Fricke-fixed classes is a
   half-turn on the trace-zero 3-space (trace −1). So `|tr W| = 11 = h(−167)` (`fricke_fixed`) and the parts are `(41 ± 11)/2`. The
   same rule holds at 23 (4 + 1, h = 3), 47 (8 + 3, h = 5) and 263 (39 + 26, h = 13). Weight 2 gives 13 + 2 and weight 6 gives 40 + 29
   (reader C). F₄ has nothing to do with it. Reader C, by exact lattice computation: theta series based at the `j = 1728` or `j = 0`
   order span exactly the 26 (Hecke-stable, traces 5, 11, 34, 83). Based at any other class they span all 41. The corner lemma: an
   extra unit `u` pins `f(i)` to its axis, and `π` reverses that axis. Rests on `LevelTheta/Orders167` (`Gz`, `units_eq`, `complete`),
   `theta_multiplierP`, `frob_fixed_eleven`. It still needs the connecting ideals `IᵢIⱼ⁻¹` and maximality of the fifteen orders,
   which Orders167 does not check.
2. **[built: `RH.CavityPrimes.cavity_primes`, `gross_trace_144`, `cavity_and_genus`, `Vendor/Whole/Jan01/CavityPrimes/`, join 888]** **`Tr T₆₄ = 144` exactly at p = 167 and 431** (insights.md:16–26, 189; 37:61; ch. 5 l.2113 "the unique prime"; readers B, C). For
   a prime `p ≥ 5`, `eichlerSumP p 64 = 144 ↔ p ∈ {167, 431}`. The `s = ±16` terms give `(p − 1)/12 ≤ 144`, so `p ≤ 1729`, and a check
   by Hurwitz class numbers over all primes below 1740 leaves exactly 167 and 431. 431 also checked on its 37-vertex graph:
   `Tr T_{2^k} = 37, 2, 44, 12, 66, 46, 144`. At 431 there is no golden sector and the genus is 36, so the conjunction (genus 14,
   144, golden) picks 167 alone. The thesis ch. 7 l.167 already had {167, 431}. Rests on `RH.EichlerTrace.eichler_trace_formula`
   (`Jan01/EichlerTrace/Assembly.lean:99`). As a statement about Hecke matrices it also needs `ℓ² → ℓ⁶` (the tree has `brandt_trace`,
   `brandt_trace_sq`). A side correction: ch. 5's `N_B6(367) = 361` is wrong; it is 196.
3. **[built: `RH.NetworkTrees.matrix_tree` (Kirchhoff, general), `Level167.trees_167`, `mazur_counts_trees`, `Vendor/Whole/Jan01/NetworkTrees/`, join 889]** **Mazur's 83 as a count of trees** (notes_fano_feynman:107–113; reader E). In the 2-isogeny network at 167 the spanning trees
   rooted at class `j` number `1089·m_j` (m = 3, 6, …, 2, …), in all `90387 = 83·1089`, which is the tree's `cusp_value_two`. So
   `eisenstein_dvd_two` is a statement about trees. Checked exactly; the matrix-tree formula checked on random 5 × 5 gluings. The tree
   has the adjugate form (`RH.ShtukaMassLaw.cuspDet_eq_const_mul`) and one spanning tree for connectivity (ch. 5 `Triple.tree_facts`),
   not the count.
4. **A point defect in the FCC crystal binds above `V_c = 12/W = 8.924`**, with W = 1.3446607 Watson's FCC integral (note 05:64–77;
   reader A). The note's 10 comes from its finite box. It is the crystal form of `RH.TreeTrapping.bound_state_iff_green`.
5. **[built: `RH.JitterbugSprings`, join 894]** **Springs on the jitterbug** (note 05:54–62; reader A). `Σ_{v ∈ P(t)} vᵢvⱼvₖvₗ` has `C₁₁ = 4(1 + t⁴)` and `C₁₂ = C₄₄ = 4t²`, and it
   is isotropic iff `t = φ^{±1}`. Poisson's ratio along an axis is `t²/(1 + t² + t⁴)`: 1/3 at the cuboctahedron, 1/4 at the
   icosahedron. Central springs on a 4-design in `d` dimensions give `1/(d + 1)`, never `1/(d − 1)`. This bears on the derivation
   chain §9.2.5: the FCC crystal with central contacts is not incompressible. Work list line 679 already marks the ν = ½ step
   wrong; this is the actual value.
6. **The mod-12 asymmetry table** (38:91–117; reader C). For every prime `p ≥ 13`, the number of ordered pairs with `B₂(x, y) ≠ B₂(y, x)`
   is `2[p ≡ 2 mod 3] + 2[p ≡ 3 mod 4]` (4 at 167, checked). It comes from `Φ₂(X, 0) = (X − 54000)³`, `Φ₂(X, 1728) = (X − 1728)(X −
   287496)²`, whose differences involve only the primes 2, 3, 5, 7, 11. The tree's `chiralCount` is a lookup table written as a
   definition. Rests on `EntryMult.entry_eq_rootMult`, `phi_eq_phiTwo`, `ssHeckeMatrixC_balance`.
7. **[built: `RH.StrongCP`, join 894]** **Strong CP, corrected** (51:1002; reader E). Reflection does not give `θ = 0`. For any bounded `Q` odd under `reflectConfig`:
   `∫Q dμ = 0`, `Z(θ)` is real and even, `Z(θ) ≤ Z(0)`, and the θ-weighted law is reflection-invariant iff `sin(θQ) = 0` a.e., so
   `θ ∈ {0, π}` for integer `Q`. On ym_gap's `wilsonEnergy_reflectConfig` and `measurePreserving_reflectionSplit`. It still needs
   that `R` preserves product Haar. This is item 12 of the derivation-chain work list, sharpened.
8. **[built: `RH.HorizonFluid`, join 894]** **Damour's horizon fluid** (35:450, 984; reader C). From Raychaudhuri `θ′ = κθ − θ²/2 − σ² − 8πT`, with `Σ = −θ/8π` and
   `P = κ/8π`, the relation `Σ′ + θΣ = −Pθ + ζθ² + 2ησ² + T` holds exactly for `η = 1/16π`, `ζ = −1/16π` and no other constants.
   With `S = A/4` (`entropy_quarter`) this gives `η/s = 1/4π`. Raychaudhuri stays a hypothesis, as in `penrose_focusing`. The tree
   has no viscosity or membrane statement.
9. **[built: `RH.Sunrise.sunrise_is_X1_6`, with Laporta's `C₄` curve as the 2-isogenous quotient, join 917]** **The equal-mass sunrise is the `X₁(6)` family** (57:74, 58:160–168; reader F). `(a+b+c)(ab+bc+ca) = t·abc` maps to `y² = x³ +
   (t² − 6t − 3)x² + 16tx`, with a point `(4t, 4t(t − 1))` of order 6, and at `t = 1` (the electron's shell) the cubic is
   `(a+b)(b+c)(c+a)`. All checked in Sage. This is Bloch–Vanhove's fact. The factor `(t − 1)³(t − 9)` is also the extremal-Kerr
   orbit polynomial `(r² − 6Mr − 3M²)² − 64M³r` (checked), but no map joins the orbit and the loop.
10. **Small ones.**
    - No rank-24 even unimodular theta series is a `T₂` eigenform, since `2073 r(1) = 196560` has no integer solution (D).
    - The A₂ modes at l = 3, 7, 9, 11 do not vanish on the mirrors; only l = 6, 10 do (D). So "6 + 1 = 7 blocked" fails.
    - The genus of X₀(p) is 14 iff `p ∈ {167, 173, 181}` (A; checked for p < 400; the proof uses ν₂, ν₃ ∈ {0, 2}).
    - The Fano plane is realisable only in characteristic 2 (F).
    - The two 168s are one: there is a bijection from automorphisms to non-associating triples, by ordered bases of 𝔽₂³ (F).
    - For every m, the weight-3 words of the Hamming code are the lines of PG(m, 2), with `NNᵀ = (2^m − 2)I + J` (G).
    - Knill–Laflamme for the Hecke algebra of `B₂(167)` forces rank ≤ 1, so the "QEC frame" is empty (G).
    - Every split of E₈: `Σ |Px|²|(1 − P)x|² = 12k(8 − k)`; this gives the notes' 960 (A).
    - su(3) acts on the equal-spin 8D cell by Killing fields (F).
    - `e^{±x/2}/(eˣ − e^{−x}) = ¼(csch ± sech)(x/2)`, joined to HornWick's kernels (G).
    - Kerr circular orbits and marginal stability at every spin (F).
    - The jitterbug's volume is `(4/3)(1 + 3t + t³)` (C).
    - No integer matrix has `Tr M = 1` and `Tr M² = −2` (C).
    - `ℚ(α)` for orbit-b has no proper subfield, since S₁₂ is primitive (C).

## 2. In Lean now, where December had "not built", "not relevant" or "refuted"

| notes | claim | Lean | what the statement says |
|---|---|---|---|
| 00:837, 05:106 | charge in thirds; colour confined | `RH.FourColours.charge_forced`, `fractional_iff` (Jan01/FourColours/Frame.lean:268, 221); `RH.ColourStack.confinement` (Dec25/AbcStacking/ColourStack.lean:262) | a charge whole on the colourless roots is thirds of the colour digit on all of E₈; defects on a line have bounded fault iff their colours sum to 0 (the cost per length is put in) |
| 51:37, 56:31, 35:995 | golden cell `r₊/a = 1/√5` in d = 8 | `RH.GravityLaw.MyersPerryVacuum.cell_isVacuum` (Dec24/GravityLaw/MyersPerryVacuum.lean:43); `RH.QueensKerr.cell_only_arithmetic` (Dec23/QueensKerr/HorizonMap.lean:172); `RH.ThesisCh4.golden_extremality_iff` | the cell solves Einstein's vacuum equations; among d ≥ 8 only d = 8 makes the triangle's conjugate invariant negative |
| 51:455, 53:94, 56:119 | SU(3) = Stab_{G₂}(e₇) | `RH.ThesisCh8.Sept.stab_eq_su3` (Dec31/ThesisCh8/Su3Stab.lean:283) | Lie algebras of matrices over ℚ; the time unit is singled out by the 240 integral octonions (`hurwitz_lines_meet_at_time`), not by the algebra |
| 38:29–54, 51:609 | hopping is Dirac; light cone; doublers lifted | `RH.ThesisDirac.hop_is_dirac`, `light_cone`, `one_massless_wave` (Dec30/ThesisDirac/FccDirac.lean:355, 101, 290) | exact on plane waves; any Wilson `r > 0` works, r = 3 is not selected |
| 39:43, 51:635 | `e^{−iBt}` unitary, Born conserved | `RH.ThesisCh11.flip_unitary`, `flip_born` (Jan01/ThesisCh11/Closes.lean:82, 97) | in the mass pairing, from detailed balance alone, so "unitarity = Ramanujan" is refuted |
| 37:115 | lepton as light on a Möbius ring | `RH.LightVortex.still_wave_iff`, `mobius_spin`, `electron_ring_is_mobius` (Jan01/LightVortex/Mobius.lean:72, 104, 203) | massless iff the twist is whole; least energy × radius = ½. That the electron is this is a reading |
| 54:47 | light closes at 429 cells, the electron misses at 428 | `RH.LightVortex.light_closes`, `electron_misses`, `electron_is_dirac` (Jan01/LightVortex/Resonance.lean:45, 75, 87) | mass `√3·m·sin(2πN/429)`; the phase 2π/143 per cell and `m` are put in |
| 26:38, 33:40 | gravity/EM = stiffness ratio φ⁻²¹⁴, squared from 107 | `RH.ThesisCh12.Stiffness.electron_rung` (Jan01/ThesisCh12/Stiffness.lean:55); `RH.Pauli.depth_is_197` | shear/squeeze on the table at golden rung 107; the square is the hyperbolic metric's; 107 counts walks at 197. As `G` it is a reading, 0.03 % off |
| 24:237 | an action whose minimum is α⁻¹ | `RH.ThesisCh6.action_minimum` (Dec31/ThesisCh6/Wires.lean:68); `RH.AlphaNetwork.alpha_from_network` | the dressed coupling is the one minimum above 3 of `free` |
| 14:110, 14 | achiral stacking, spin gives the hand; time quasicrystal of a spinning hole | `RH.MassRule.TurnHand.crystal_no_mass`, `every_turn` (Dec30/MassRule/TurnHand.lean:85, 227); `RH.HoleQuasicrystal.golden_hole` (Dec25) | the hand is a mass, not an arrow of time |
| 34 | Immirzi from one bit per cell | `RH.ShannonGravity.area_ne_log` (Dec30/ShannonGravity/ShannonGravity.lean:338, on `OAISchanuel`); `photon_two` :366 (no hypothesis); `RH.StateCount.holeCount_ge` | A/4 is never `log W`, so never `N log 2`: refuted as an equality; a count reaching A/4 with no γ exists |
| 32 | loop gravity: vertex rule, bounce, singular cell | `RH.CubeGlue.triple`; `RapidityFreeze.row_rotation`, `frozen_friedmann`; `JitterbugPhase.resonance` | December: not relevant |
| 41–45 | the Yang–Mills gap "from Deligne" | `RH.PastExtremal.uniformGap_iff_root` (Dec27/PastExtremal/Root.lean:230); `RH.VolumeRoot.exchange_fails` (Jan01); `RH.CurvatureGap.gap_ranges` | the 4D gap is equivalent to a Deligne-form bound at one q for all large volumes; a root at each volume does not give it. What the notes wanted at weak coupling and in the continuum stays open |
| 43:204 | open: the p → ∞ limit | `RH.SerreLaw.traceLimit_supersingular`; `RH.ThesisCh9.tower_gap` (Dec30/ThesisCh9/GapFloor.lean:180) | the limit is the regular tree, with gap infimum exactly `(√ℓ − 1)²`; there is no ℝ⁴ in it |
| 44:137 | "11/3 has no derivation" | `RH.CellDefect.glue_parts` (Dec28/CellDefect/Cell.lean:205), `slope_from_cell` | `∫₀¹(4 − 2x(1−x)) dx = 4 − 1/3`; that this is the gluon loop is put in |
| 47:279 | the photon is a smooth Navier–Stokes solution | `RH.LightVortex.light_flow`, `hands_push` (Jan01/LightVortex/SteadyLight.lean:122, 197) | on S³ light of one hand solves Navier–Stokes for all time; two hands are not steady. The reason is helicity, not Leech |
| 49 | a space whose spectrum is ζ's zeros | `RH.WaveSystem.surface_isEigen_iff_zeta` | the modular surface, no hypothesis |
| 77:9–13, 96 | Theorem P, `A = T*T`, "zero slack" | `RH.WeilGap.weil_gap` (Dec31/WeilGap/Gap.lean:74), `bottom_le_exp` (Rate.lean:28); `atomic_zero_side` (Dec24/SorryFill/AtomicZeroSide.lean:107) | bottom > 0 in every box, antitone, → 0, at most `Cx²e^{−πx/2e⁶}`; with RH, `W_x(g) = lim 2Σĝ(γᵢ)²`. "Zero slack" is refuted: the gap is strict in every box |
| 77:86–91 | the throat `1/√cosh x = FT\|Γ(¼+it/2)\|²`; ½(Bose ± Fermi) | `RH.Thesis.Throat.throat_vendored` (Vendor/Nov01/Throat.lean:100); `BKPlancherel.throat_spectral_gamma_vendored`; `RH.HornWick.Arch.archKernel_split`, `archKernel_even_add_odd` (Vendor/Nov03/HornWick.lean:182, 298) | November Lean that December missed; one sign in the note is wrong (the odd kernel is `−ρ(−x)`) |
| 77:42 | Bass; the photon never backtracks | `RH.IharaKM.ihara_bass_vendored` (Vendor/Nov11); `RH.EdgeModes.fricke_split` (Dec31); `RH.CascadeBridge.photon_carries_zeta` | the note drops the factor `(1 − u²)^{E−V}` |
| 77:147 | Aut(BW) = Clifford group | `RH.BW32Clifford.bw32_clifford` (Dec27) | corrected: index 2 in the Clifford group; [24,12,8] is not perfect, [23,12,7] is (`golay23_perfect`) |
| 56:413 | matter modes live in the ergoregion | `RH.ErgoTemp.ergo_outside_iff_ramanujan` (Theorems/…, Nov22) | the content is `λ² ≤ 4p` |
| 02:127, 03:39 | eleven weight-3 CM thetas at 167 | `RH.LevelTheta.weight_three_167`, `independent_167` (Jan01) | dim ≥ 11; the 27 is not proved |
| 00:744 | 240 = 72 + 168, three generations | `RH.ThesisCh8.colour_split`; `gen16_roots`, `one_generation` | 168 = 6 + 162, not 3 × 56 |

## 3. Refuted by the tree's own Lean (beyond December)

- 74, Coxeter exponents against irregular primes: all five positions break, and must: the numerator is ±1 iff `S_k = 0`
  (`ZetaLadder.regular_iff_no_cuspForm`, `breaks_primes`).
- 65, 66, 68, the cross-loop prime law: the primes are forced by the degree (`ThesisCh9.cross_loop_forced`).
- 48:187, the ladder resumes at n = 17: `−1/12` occurs only at n = 1, 13 (`zetaNeg_eq_neg_twelfth_iff`).
- 50, the bound 2√q at ranks 16 and 24: at rank 16 and p = 2 the second eigenvalue is 1800 against 363 (`RapidityPause.step_eigen`).
- 51:165, mass = broken colour balance: balance is a body at rest, and light keeps one colour (`MassRule.light_iff`, `rest_iff`).
- 57:13, 59:15, the Lagrangian as `Σ NB_k uᵏ/k` with 18, 38, 144: Ihara's counts are 10, 13, 83 (`ThesisCh10.Ihara.two_counts`).
- 35:228–280, "the digits are derived": `digits_forced` holds for every integer vector, since A is invertible, and 7645 balanced
  vectors remain with six values fixed (`balanced_count`). The g−2 polynomial has δ free.
- 06, 00:348, "15 from CP³, the one genuine lead": the 8D horizon is S⁶; S⁷ → CP³ belongs to d = 9.
- 02:142, the inner twist as a discovery: it is automatic for every newform with quadratic nebentypus (Ribet).

## 4. Verdicts of 14 December changed

00, 03, 08, 13, 14, 24, 25, 26, 31, 32, 33, 34, 35, 36, 38, 39, 41–47, 49, 50, 51, 53, 54, 55, 56, 57/58 (58's October header
overtakes 57–60), 65, 66, 72, 74, 75, 77, insights.md, notes_fano_feynman. The reasons are in the reader files, section (c) of each.
Kept unchanged: 01 night plan, 04, 07, 09 (the letter, not to be sent as written), 17, 28, 30, 42, 52, 59, 61–64, 67–71, 73, 76.

## Next

Built 2027-01-01: items 1–3 (joins 887–889), their joins (891), items 5, 7, 8, the golden test at 431 and, of item 10, genus 14,
the two 168s and the rank-24 theta series (894). Left: item 6 (the mod-12 table at every `p ≥ 13`), item 4 (the FCC defect
threshold), item 9 (the sunrise), the rest of item 10, and inside items 1–3 the operator `W` at weight 4, `Tr B(64)` as
`Tr p₆(B(2))` at every level, and Eichler's mass on the supersingular places at every level
(`2027-01-01_fresh_start_joins_todo.md`).
