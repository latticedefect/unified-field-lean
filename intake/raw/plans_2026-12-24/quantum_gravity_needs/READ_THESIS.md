# The thesis on gravity and quantum gravity: what it claims, what its Lean states (read 2026-12-24)

Read-only account. No build was run: every statement about Lean is read off the source text, not from a compile.

**Path abbreviations** (all under `/Users/tomblackburn/Developer/rh-lean/`):

| short | path |
|---|---|
| `F/` | `intake/raw/thesis_lean_framework/Framework/` |
| `ch4` | `intake/raw/thesis_other/04_substrate/chapter.md` |
| `ch13` | `intake/raw/thesis_other/13_engagements_open_conclusions/chapter.md` |
| `C12` | `intake/raw/thesis_other/CONNECT_CH12_OPUS_2026-09-07.md` |
| `letter` | `intake/raw/thesis_other/notes/Turok Correspondance/8_letter_to_send.md` |
| `review/` | `intake/raw/thesis_other/review_checks_2026-10-18/` |
| `YMC/` | `intake/raw/thesis_final_2026-11-17/15_self_energy_synthesis/lean/YMClosure/` |
| `RHClose/` | `intake/raw/thesis_rh/lean_rh_final/RHClose/` |

The thesis marks its own sentences with tiers: *[theorem]*, *[computation]*, *[identification]* (a reading), *[open]*. They are kept below.

**One gap governs this document.** The thesis's gravity chapter, `12_cosmology_gravity/chapter.md` (2,006 lines by `C12:26`), is not in this repository, and neither is Chapter 11 (emergent GR, time). `find . -ipath '*12_cosmology*'` (outside `.lake`) returns nothing but `experiments/sage/ch12_cosmology`; `git ls-files | grep 'thesis.*chapter\.md'` returns only chapters 4 and 13. Chapter 12 is therefore reported at second hand, from the passages `C12` quotes with line numbers, and from Lean docstrings that cite it.

## What was read

| file | lines | how |
|---|---|---|
| `paper/quantum_gravity_2026-11-22.md` | 169 | full |
| `paper/physics_2026-11-22.md` | 137 | full |
| `dag/plans/2026-12-23_missing_joins.md` | 197 | §6–7 |
| `dag/plans/2026-12-23_physics_maths_diagnostic.md` | 1,040 | §2.3–2.4 |
| `F/Cascade/{GravityAlphaLink, CosmologicalConstant, GoldenSpectrumGravity, GravitationalFixedPoint}.lean` | 170, 120, 38, 48 | full |
| `F/Alpha/BekensteinAtVacuum.lean`, `F/Riemann/BekensteinEntropy.lean` | 147, 104 | full |
| `F/Substrate/{KerrSchildProfile, TightFrameLorentz, KerrOrbitStructure}.lean` | 143, 98, 182 | full |
| `F/YangMills/ContinuumLimit.lean` | 123 | l. 40–123 |
| about 45 more Lean files of `F/`, `YMC/`, `thesis_final_2026-11-17/lean/` | — | every declaration signature extracted by script; docstring headers of a few |
| `ch4` | 11,774 | sampled: l. 1–30, 70–160, 1458–70, 3735–56, 4380–96, 4450–4500, 5868–90, 6190–6245, 6340–62, 7188–7215, 7425–75, 7690–7706, 8590–8655, 9084–9100, 9554–9870, 10054–10410, 10639–80, 10730–10800, 10865–93, 11014–11196, 11369–11749; the rest by a gravity-word grep |
| `ch13` | 4,069 | sampled: l. 600–686, 3183–3190, 3514–3660, 3717–3875, 3932–4069 |
| `C12` | 342 | most of it (l. 1–~290 and D7) |
| `letter` | 3,971 | sampled: l. 1–104, 1270–1378, 1468–1535, 1627–60, 1731–61, 1823–83, 2015–92, 2393–2419, 3510–3700 |
| `notes/draft_email_turok.md`, `turok_the_ask.md`, `email_turok_final.md`, `turok_send/letter.md`, `letter_gmail.txt`, `8_open_calculations.md` | 91, 116, 42, 16, 14, 46 | full |
| `BLACK_HOLE_SUBSTRATE_MECHANISM_2026-09-06.md` | 135 | full |
| `review/`: `alpha_rhs_test.md`, `class_split_4loop_test.md`, three `prediction_note_*`, `qed_kerr_route_assessment.md`, `null_model_harness/findings.md` | 203, 206, 51, 38, 58, 75, 61 | full |
| `intake/raw/plans_2026-11-16/turok_letter/NOTES.md`; `plans_2026-11-03/sheet_swap/NOTES.md`; `plans_2026-12-18/turok_cm_hartnoll_mp/{NOTES, TUROK_READING, TUROK_RECENT_READING}.md` | 136, 125, … | first full, others in part |
| Sage receipts `04/191`, `04/202`, `11/05, 09, 10, 11, 40, 43, 46, 181` | — | headers; saved output of 11 and 46 |

---

## 1. The thesis's gravity claims

### 1a. What gravity is

| # | claim | where | the thesis's words / tier |
|---|---|---|---|
| G1 | Space is a crystal of extremal eight-dimensional Kerr (Myers–Perry) holes on the E₈ lattice | `ch4:3-6` | "a crystal of extremal 8D Kerr black holes packed on the E₈ lattice"; *[identification]* |
| G2 | Gravity is dimensional reduction 24 → 16 → 8 → 3+1; spacetime is the residue | `ch4:9560, 9575-77`; `ch13:3752-59` | "gravity is the dimension-reducing force"; "the *process that produces* spacetime"; *[identification]* |
| G3 | Gravity is the compression (bulk) mode of the lattice, electromagnetism the shear mode. The motion is the Fuller jitterbug | `ch4:9593-96`; `ch13:600-626` | "gravity is the **compression (bulk) modulus**"; *[identification]* |
| G4 | The driver is a negative bulk viscosity pressing along [111] | `ch4:9571-73` | "Damour bulk-viscosity ζ < 0 press on [111]"; *[identification]* |
| G5 | A world crystal in the line Sakharov → Kleinert → Li, with the lattice fixed to FCC | `ch4:9581-9610, 9648-52` | "The framework *is* a world crystal in this sense"; "physical readings, not derivations" |
| G6 | Matter is a lattice defect; mass is a colour defect, a frozen compression, and gravity couples to it | `ch4:9771-81` | "Mass = a color defect"; *[identification]* |
| G7 | Gravity is the Hecke operator at q = 7 (EM 2, strong 3, weak 5) | `ch13:3748-50, 3779-82`; `ch4:11023-25` | "four Hecke frequencies of one operator B₂(167)"; *[identification/open]* |
| G8 | Gravity is the coupling between the two E₈ shells of the golden projection | `ch4:7693-7705` | "Gravity IS the cross-shell coupling"; *[identification]* |
| G9 | Gravity is the Ollivier–Ricci weight flow on the 15-vertex graph B₂(167), which sheds 3 vertices (15 = 12 + 3) | `ch4:10054-10271` | "tests its proposed gravitational compression"; flow *[computation]*, gravity *[identification]* |
| G10 | (2026-11-22 notes) Gravity is the defect-free pulse 8 → 16 → 24 → 16 → 8 of the lattice rungs | `paper/quantum_gravity_2026-11-22.md:136` | "Gravity is the defect-free pulse"; marked a reading |

The readings G3, G7, G8, G9 and G10 are different objects. `ch4:11139-46` says the flow and the Hecke profile "provide different finite data for the proposed gravitational dictionary".

### 1b. Spacetime, metric, Einstein's equations

| # | claim | where | words / tier |
|---|---|---|---|
| S1 | Space is the FCC cuboctahedral slice; time is the [111] spin axis; the hidden dimensions are the perpendicular golden block | `ch4:8590-8600` | *[identification]* |
| S2 | The 12 FCC directions satisfy Σ n̂n̂ᵀ = 4·I₃, so the weighted form is ‖v‖², the spatial part of an interval c²dt² − ‖v‖²dt² | `letter:65-73`; `F/Substrate/TightFrameLorentz.lean:1-20` | letter: the identity "neither derives Minkowski spacetime nor selects three dimensions". Lean docstring: "exactly the Minkowski metric" |
| S3 | The time dimension is the index 8 − 7 = 1 of B₂(167) | `C12:120` quoting Ch 12:759 | withdrawn as a metric signature at `ch4:11032-36`: "It is not a tangent-space metric signature" (index is −1 at level 263) |
| S4 | c is the row sum 3 of the graph | `ch4:9620`; `F/…/TightFrameLorentz.lean:63` | `ch13:3822`: "The dimensionless row sum three alone is not the measured speed c" |
| S5 | Lapse g₀₀(q) = 1 − Δ(q)/Δ(q_H), Δ(q) = (√q − 1)², a Schwarzschild dictionary | `ch4:11038-46` | "one function, not the full Schwarzschild metric or its field equations" |
| S6 | The flow's fixed point is a discrete Einstein weighting, Ric = Λg with Λ = κ* = −0.2176131078… | `ch4:10646-10669` (Theorem H) | *[theorem]* for fixed point ⇔ constant curvature; *[computation]* for the value. "no closed form is claimed" |
| S7 | An effective action with an Einstein term, S = ∫√−g[(R − 2Λ)/2κ − ½ΣK(∇Φ)² − W + …], giving G_μν + Λg_μν = κT_μν | `ch4:6215-6235`; `letter:2054-2092`; receipt `04_substrate/sage/191_…` (20 symbolic checks) | the Einstein term "is supplied as part of that action" (`ch4:11496-97`); "the energy balance does not derive that term" (`ch4:3743-44`) |
| S8 | Hartnoll's remark that Einstein's equation emerges as an RG flow is identified with the Ricci flow on the graph | `ch4:1458-67` | *[identification]* |
| S9 | The E₈ translation stencil (240 directions) tends to −(Δσ + λ‖∇σ‖²) with O(a²) error for smooth fields | `ch4:11500-18`; receipts 195–196 | *[theorem/computation]*. A scalar operator on a fixed flat background; not a metric |

### 1c. Newton's constant, the Planck scale, Λ, entropy, waves, cosmology

| # | claim | where | words / tier |
|---|---|---|---|
| N1 | α_G = G mₑ²/ħc = (25/27)·φ⁻²¹⁴, with 214 = 2·107 | `ch4:4466-78`; `letter:1731-46` | "a numerical postdiction, not a derivation of Newton's constant" (`letter:1742`) |
| N2 | m_Pl = mₑ φ¹⁰⁷ √(27/25) | `ch4:4469`; `letter:1739` | the same relation as N1, "not independent predictions" |
| N3 | The factor 2 in 2·107 is the double copy (gravity = gauge²); also 214 = 240 − 26 | `ch4:9689-94`; `ch13:3185-88` | `ch4:4455-57`: the amplitude double copy does not "derive a Planck-depth exponent" |
| N4 | The factor 2 is instead the square in the height ĥ(φⁿP) = h₁φ²ⁿ + h₂φ⁻²ⁿ, mass² being the matter-place part | `ch4:4459-78` | *[theorem]* for the height scaling; *[identification]* for mass = height |
| N5 | G/α = 137·φ⁻²¹⁴ (older form) | `ch4:9595-96, 8629` | replaced: off from N1 by 27/25, about 7.97 % (`C12:98-106`; `letter:1748`) |
| L1 | Λ ~ φ⁻²¹⁴; Ω_Λ = 13/19; u_Λ = 5.228×10⁻¹⁰ J/m³ | `F/Cascade/CosmologicalConstant.lean:10-23`; `C12:140, 212` | *identification* for φ⁻²¹⁴; *computation* for 13/19 |
| L2 | The one Λ computed from the graph (S6) is negative; the observed and L1 are positive | `C12:138-142, 281` | "different object"; no relation found between κ* and 13/19 |
| B1 | The 1/4 in S = A/4 is 1/σ₁, σ₁ = Tr B₂(167) = 4; also Tr(core)/Tr(full) = 1/4 after the flow's surgery | `F/Alpha/BekensteinAtVacuum.lean:9-83`; `ch4:10200-14` | "does NOT claim a derivation of S_BH = A/4" |
| B2 | 15 × 2π/ln 2 ≈ 135.97 bits ≈ α⁻¹: α⁻¹ as the information capacity of the vacuum | `ch13:654-685` | *[computation]* for the number, *[identification]* for the reading |
| B3 | Kerr/CFT of the cell: S_BH = 2πJᵢ/√5, cᵢ = (4/5)Jᵢ, Σcᵢ = 12, S = 2π√5 nats ≈ 20.27 bits | `ch4:2130-55, 11697-99` | the Cardy step at d = 8 is "their assumption"; J = 15ħ at identification grade |
| W1 | Gravitational waves are compression phonons of the FCC lattice, at the speed of light | receipt `11_qm_…/sage/11_gravitational_waves_phonons.sage` | output: 1 longitudinal + 2 transverse branches; "longitudinal = gravity" is "the framework's reading". The run prints L and T speeds differing by 50.0 % on the lattice |
| W2 | Graviton vertices are the double copy of walk counts: kinetic 5² = 25, cubic 6² = 36 | receipt `…/43_graviton_amplitudes_double_copy.sage`; `letter:1284` | "a vertex coefficient is not a species count"; the momenta and polarizations are open |
| C1 | The big bang is replaced by a bounce, H² = C(M/a³ − S/a⁶), the seven negative modes supplying the repulsion | `letter:1631-56`; receipt 46 | the bounce is exact for the given equation; the source is *[identification]* |
| C2 | The BTV gravitational fixed point (12, 48, 36, 0) equals counts in the framework | `ch4:9084-9094`; `F/Cascade/GravitationalFixedPoint.lean` | needs "an action and field-content map, not just these matching integers" |
| C3 | n_s = 27/28; r = 25/729; Ω_DM/Ω_b = 16/3; η_B = (65/16)φ⁻⁴⁷ | §4 below | *identification* / postdiction |

---

## 2. The Lean that goes with each claim

Kinds: **(i)** integer or rational identity, the physics only in a comment; **(ii)** a physical quantity defined by a closed formula, with algebra on it; **(iii)** something derived from a stated physical law.

**No declaration of kind (iii) about gravity was found in this material.** The gravity files contain (i), and a few of (ii).

| claim | declaration (signature as written) | kind | comment against statement |
|---|---|---|---|
| G2, G3 | `F/Cascade/GravityAlphaLink.lean:70` `theorem gravity_compression_dims : (8 : Nat) - 4 = 4` | i | docstring: "The 4 compressed dimensions = the perpendicular sector" |
| G3 | `:75` `theorem hierarchy_is_cascade : True := trivial` | — | docstring: "The hierarchy: G/α ∝ (m_e/M_P)²". The statement is `True` |
| G3 | `:135` `theorem total_walks_include_both : True := trivial` | — | the statement is `True` |
| G3 | `:66` `theorem em_backbone : 144 - 7 = (137 : Nat)`; `:113` `theorem equal_coxeter_sums : 1 + 11 + 19 + 29 = 7 + 13 + 17 + (23 : Nat)`; `:131` `theorem shear_walk_count : (144 : Nat) = 144 := rfl` | i | "shear", "compression", "gravity" occur only in comments |
| G2 | `F/Cascade/LaminatedLadder.lean:89` `theorem ladder_strictly_decreasing : laminatedLadder.Pairwise (· > ·)` for the list `[196560, 4320, 240, 24, 12, 6, 2]` (`:79`) | i | `ch4:7210` calls it "the literal content" of gravity reducing dimension. The Lean is about a typed-in list, not lattices |
| G7 | `F/YangMills/MassGapDeligne.lean:88` `theorem massGap_gravity : 0 < (7 : ℝ) + 1 - 2 * Real.sqrt 7` | i (real inequality) | "gravity condensate gap" is the comment |
| G9 | `YMC/RicciFlowSurgery.lean:78` `theorem surgery_decomposition : H167 = coreSize + shedSize` (15, 12, 3 are abbreviations); `:170` `theorem w_entropy_universal : WEntropyMonotone := trivial` | i | no flow is defined there. The 12-vertex core is a Sage computation |
| G9 | `YMC/RicciFlowConvergence.lean:168` `theorem flowStep_lipschitz (dt κ w₁ w₂ : ℝ) : \|flowStep dt κ w₁ - flowStep dt κ w₂\| = \|1 - dt * κ\| * \|w₁ - w₂\|`, with `flowStep dt κ w = w * (1 - dt * κ)` (`:165`) | ii | κ is a constant; the curvature is not recomputed from the weights. `:208` `axiom b167_dead_edge_count` |
| G9 | `RHClose/IharaRicciOperator.lean:41` `def ricciStep (S : InvolutedHeckeTower H p) (q : ℕ) (dt : ℂ) := 1 - dt • heckeLaplacian S q`; `:89` `endpoint_commutes_ricciIter`; `:120` `normalized_ricciStep_eq_markov` | ii | a fixed linear heat step on a Hecke tower. The file says "No Kerr evolution equation is assumed here" |
| S2 | `F/Substrate/TightFrameLorentz.lean:45` `theorem lorentz_cancellation : (3 : ℚ) * 4 / 12 = 1`; `:90` `theorem metric_coefficient (v : ℚ) : (3 : ℚ) / 12 * 4 * v^2 = v^2`; `:95` `theorem spacetime_interval (v : ℚ) : (3 : ℚ)^2 - (3 / 12 * 4 * v^2) = 9 - v^2`; `:30` `theorem tight_frame_scalar : (4 : ℕ) = 4 := rfl` | i | docstring "emergent Minkowski", "exactly the Minkowski metric". The tight-frame sum Σn̂n̂ᵀ is not in the file ("Sage-verified"); there is no metric object |
| S4 | `:64` `theorem eisenstein_is_walk_budget : (3 : ℕ) = 3 := rfl`; `:77` `theorem ramanujan_squared_lt_eisenstein_squared : (8 : ℕ) < 9` | i | docstring: "v < c is Deligne's theorem" |
| S1 | `F/Substrate/SpinAxisTimeGeometry.lean:111` `theorem collective_spin_eq_time : e1 + e2 + e3 = time111`, vectors in `Fin 3 → ℝ` | i (vector identity) | `time111` is the vector (1,1,1) |
| S1 | `F/Relativity/DiracCliffordRep.lean:80-118`, e.g. `theorem fγ0_sq : fγ0 * fγ0 = 1`; `theorem fγ1_fγ0 : fγ1 * fγ0 = -(fγ0 * fγ1)` | matrix theorems | the flat (1,3) Clifford relations for given 4×4 matrices. The one file of a folder named `Relativity` |
| Kerr | `F/Substrate/KerrSchildProfile.lean:34` `noncomputable def phi (r c2 : ℚ) : ℚ := 2 * r / (r ^ 2 + c2)`; `:42` `theorem equatorial_is_schwarzschild (r : ℚ) (hr : r ≠ 0) : phi r 0 = 2 / r`; `:83` `theorem phi_photon_pol : phi 4 1 = 8 / 17` | ii | no metric, null vector or gauge field is defined; g = η + φkk is a closing comment (`:133-141`). `:123` `frame_dragging_polar` states −2/D = −(2/D) |
| Kerr | `F/Substrate/KerrOrbitStructure.lean:109` `theorem photon_sphere_radius_to_three_halves : (8 : Nat) ^ 2 = 4 ^ 3`; `:175` `prograde_retrograde_isco_gap : (9 : Nat) - 1 = 8` | i | the radii {1,2,4,9} are quoted from Bardeen–Press–Teukolsky, not derived |
| Kerr | `F/Substrate/KerrExtremalityGolden.lean:66` `def extremalityDiscriminant (d : Nat) : Nat := d - 3`; `:74` `golden_only_at_d8` | ii | the horizon polynomial it comes from is not in the file |
| N1–N3 | `F/Cascade/GoldenSpectrumGravity.lean:26` `theorem gravity_depth_double_copy : (214 : ℕ) = 2 * n_e` (`n_e : ℕ := 107`); `:29` `theorem alphaG_prefactor_numerator : S ^ 2 = 25`; `:32` `… : n_c ^ 3 = 27` | i | docstring gives α_G = φ⁻²¹⁴·25/27. Neither φ⁻²¹⁴, G, nor a comparison is in any statement |
| N3 | the same identity again: `F/Substrate/CellAmplitudeAnchors.lean:73` `double_copy_gravity_depth : 2 * 107 = 214`; `F/Cascade/CosmologicalConstant.lean:43`; `F/Cascade/F4Web.lean:78`; `F/Cascade/ThermalShellDepth.lean:107`; `F/Substrate/BPSAttractorArithmetic.lean:112`; `F/Alpha/Chapter6.lean:212`; `YMC/RicciFlowConvergence.lean:359` | i | `ch4:4474-77` itself says this "integer theorem" does not "establish physical double copy" |
| L1 | `F/Cascade/CosmologicalConstant.lean:57` `theorem omega_closure : (13 : Nat) + 6 = 19`; `:83` `theorem three_depths : (3 : Nat) * 214 = 642`; `:109` `theorem energy_budget_closure : (247 : Nat) + 96 + 18 = 361` | i | the comment at `:79-82` says 10⁻¹²⁰/10⁻¹³⁴·⁴ is about "the correction factor 25/27". That ratio is about 10¹⁴ (φ⁻⁶⁴² ≈ 10⁻¹³⁴·²) |
| L1 | `:94` `theorem dark_matter_ratio : (16 : Nat) * 3 = 48 ∧ 48 / 3 = 16` | i | comment: "Ω_DM/Ω_b = 16/3" |
| B1 | `F/Alpha/BekensteinAtVacuum.lean:121` `abbrev sigma1_vacuum : Nat := 4`; `:127` `abbrev bekensteinDenominator : Nat := 4`; `:135` `theorem bekenstein_eq_inverse_sigma1 : bekensteinDenominator = sigma1_vacuum` | i | states 4 = 4, both typed in. No area, entropy or temperature |
| B1 | `YMC/RicciFlowSurgery.lean:250` `theorem bekenstein_coefficient : (1 : ℕ) * 4 = sigma_1 * 1` | i | the same |
| B2 | `F/Riemann/BekensteinEntropy.lean:61` `theorem bekenstein_per_cell : True := trivial`; `:65` `theorem capacity_integer : (15 : Nat) * 9 = 135`; `:102` `theorem shared_open_step_is_continuum : True := trivial` | — / i | docstring: 2π/ln 2 ≈ 9.065 bits per cell |
| B3 | `intake/raw/thesis_final_2026-11-17/lean/Framework/Substrate/SpinlessBootstrap.lean:307` `cell_central_charges : (4 / 5 : ℚ) * 5 = 4 ∧ …`; `:116` `theorem hp_temperature_times_area (R G : ℝ) (hR : R ≠ 0) (hG : G ≠ 0) : 1 / (2 * π * R) * (2 * π * R / (4 * G)) = 1 / (4 * G)` | ii | field algebra on formulas with `G` a free nonzero real (also `:102, 106, 110`) |
| C2 | `F/Cascade/GravitationalFixedPoint.lean:31-33` `btv_weyl_count : σ₁.toNat * Z_A = 48`, `btv_ft_scalar_count : n_c * Z_A = 36` | i | the anomaly coefficients are not in Lean |
| light bending | `F/Substrate/SterileRootsDarkMatter.lean:95` `theorem deflection_time_photon_doubling : (19 : Nat) + 19 = 38`; `:99` `poisson_incompressible_denominator : (3 : Nat) - 1 = 2` | i | docstring: "the Einstein deflection factor of 2" |
| C3 | `F/Cascade/SpectralIndex.lean:38,41` `4 * 7 = 28`, `28 - 1 = 27`; `F/Riemann/FalsifiablePredictions.lean:123,126` `S_coplanar ^ 2 = 25`, `3 ^ 6 = 729` | i | n_s and r are comments |
| C1, S5, S6, S7, S9, W1, W2 | none | — | Sage or prose only |

**`RHClose/` sample** (1,013 files by my count; 428 match the wide word list used here, most of them only on "metric", "horizon" or "Planck"-type words). What the matching declarations are:

- `KerrPackingInterference.lean:49` `structure KerrPackingHeckeRealization` — fields `packingStep`, `toBrandt`, `intertwines`, `endpoint_involution`, `endpoint_commutes`: matrices intertwined with Hecke matrices. "Kerr" is the name; the file says it "does not construct that physical shell action".
- `IharaRicciOperator.lean:41, 52, 89, 100, 108, 120` — the heat step above.
- `verification/September20PolyaRicciWindowBridge.lean:32, 46` `polyaGap_of_ricci_window_transfer`, `rh_of_ricci_window_transfer` — RH from two analytic hypotheses on a measure. "Neither input is established here."
- `verification/September20RicciSelbergComparison.lean:132, 149` `ricci_ratio_bound_at_localMax`, `ricci_ratio_global_bound`.
- `LatticeWindowHorizonExcess.lean:156, 159, 168`; `GoldenHorizonWeylShares.lean:24-41`; `ThreeColorHalfClose.lean:89, 119, 168`; `LowerHorizonVariance.lean:136-172`; `PhotonWardCentering.lean:42-188`; `BrandtSerreTrace.lean:167-208`; `WickCovariance.lean:92, 213`: here "horizon" names a weight or cut-off in a trace or variance on the way to RH.
- `verification/September20ModularHodgeFiber.lean:116` `frickeFiberFactor_double_copy`; `KreinThreeColorClose.lean:224` `riemannHypothesis_of_octantDoubleCopy`: "double copy" is a name.

By declaration name and by the files opened, I found no statement about a spacetime in `RHClose/`. The bodies of the remaining matching files were not read.

**Counts** (comments stripped, so only code is counted; `sage` is the external-oracle tactic):

| folder | files | theorems/lemmas | `sorry` | `axiom` declarations | lines with `native_decide` | lines with `sage` | statements of type `True` |
|---|---|---|---|---|---|---|---|
| `F/Alpha` | 10 | 105 | 0 | 0 | 41 | 48 | 0 |
| `F/Bedrock` | 7 | 38 | 0 | 0 | 6 | 20 | 0 |
| `F/Brandt` | 60 | 646 | 0 | 0 | 153 | 288 | 0 |
| `F/Cascade` | 19 | 220 | 0 | 0 | 10 | 161 | 2 |
| `F/NumberTheory` | 11 | 23 | 0 | 16 | 0 | 0 | 11 |
| `F/OrbitPolynomials` | 3 | 14 | 0 | 0 | 1 | 1 | 0 |
| `F/QuantumMechanics` | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `F/Relativity` | 1 | 19 | 0 | 0 | 0 | 0 | 0 |
| `F/Riemann` | 16 | 242 | 0 | 8 | 15 | 145 | 7 |
| `F/Substrate` | 40 | 453 | 0 | 0 | 66 | 285 | 1 |
| `F/Vendored` | 47 | 467 | 1 | 0 | 3 | 0 | 0 |
| `F/YangMills` | 23 | 212 | 1 | 4 | 51 | 95 | 0 |
| `thesis_lean_framework/rh_proof` | 31 | 168 | 0 | 68 | 2 | 0 | 10 |
| `thesis_final_2026-11-17/lean` | 2 | 145 | 0 | 0 | 0 | 0 | 0 |
| `thesis_final_2026-11-17/15_self_energy_synthesis` | 38 | 297 | 1 | 8 | 0 | 0 | 6 |
| `thesis_final_2026-11-17/16_riemann_hypothesis` | 3 | 16 | 0 | 0 | 0 | 0 | 0 |
| `RHClose/` | 1,013 | 13,236 | 8 | 0 | 0 | 0 | 1 |

(The True column is a one-line pattern and can miss multi-line forms, e.g. the three axioms of `F/YangMills/ContinuumLimit.lean:65, 79, 93`, each of type `True`.)

On the `sage` tactic: the module `LeanSage` that defines it is not in the repository (`thesis_final_2026-11-17/NOTES.md:28-30` lists it as not copied), so those files do not compile here as they stand. The thesis's own words (`ch13:3567-69`): "`by sage` oracle attestations must be distinguished from proofs".

---

## 3. Derivations: what was searched for and what was found

Searched trees: `intake/raw/{thesis_lean_framework, thesis_final_2026-11-17, thesis_rh, thesis_other}`, `*.lean`, with `grep -rnIiE '<pattern>'`. "Lines" counts matches, comments included.

| sought in Lean | pattern | lines | found |
|---|---|---|---|
| Einstein's field equations | `einstein` | 8 | none. 5 are the deflection comments of `SterileRootsDarkMatter.lean`; the others are "Bose-Einstein" and "Weinstein–Aronszajn" |
| Einstein–Hilbert action | `einstein.?hilbert\|hilbert.?action\|scalarCurvature\|scalar_curvature\|ricciScalar\|ricci_scalar` | 0 | none |
| Ricci/Riemann tensor, connection | `ricciTensor\|ricci_tensor\|riemannTensor\|riemann_tensor\|christoffel\|leviCivita\|levi_civita` | 0 | none |
| a spacetime metric | `MetricTensor\|metric_tensor\|LorentzianMetric\|PseudoRiemannian\|RiemannianMetric\|minkowskiMatrix\|minkowski` | 7 | comments only |
| lapse, stress-energy, wave equation | `wave ?equation\|dalembert\|box operator\|lapse\|shift vector\|stress.?energy\|energy.?momentum` | all read | "collapse(s)" and the coding-theory "shift vector" of the sphere-packing files; nothing physical |
| metric as limit of a discrete structure | `continuum.?limit`; also `Tendsto\|tendsto` in `F/` | 111; 4 files | no metric limit. `Tendsto` in `F/` occurs only in vendored sphere-packing files |
| Newton's law as a limit | `newton` | 43 | Newton's identities for power sums, "Newton–Hales" kissing numbers, Newton–Cotes quadrature; no law of gravitation |
| spin-2 / linearised equation, gravitons | `graviton\|spin.?2\|lineari[sz]ed\|gravitational.?wave` | 6 | comments, none a wave equation |
| diffeomorphism invariance | `diffeo` | 2 | a change-of-variables comment |
| Regge calculus, spin foams | `regge\|spin.?foam\|deficit.?angle\|EPRL\|simplicial` | 2 | `F/Substrate/JitterbugTwist.lean:33, 52`: the reading of 7 as the Regge deficit 7.356° is "retracted as numerology" |
| double copy of amplitudes | `double.?copy\|kerr.?schild\|colou?r.?kinematic\|jacobi.?identity\|BCJ` | 163 | by declaration name: 2·107 = 214 (several copies), `double_copy_ratio : (24 : ℚ) / 12 = 2`, and the two RH-side names above. No numerators, propagators or amplitudes |
| Friedmann, de Sitter, Hubble | `friedmann\|scaleFactor\|scale_factor\|hubble\|cosmological\|de.?sitter` | 8 | comments |

**The statements named "continuum limit"** are about the Yang–Mills gap, not a metric:
- `F/YangMills/ContinuumLimit.lean:112` `continuum_limit_mass_gap` states `0 < 3 + 1 - 2√3`, `0 < 2 + 1 - 2√2`, and `∀ q : ℕ, 1 < q → 0 < (q : ℝ) + 1 - 2 * Real.sqrt q`. Its docstring says the gap "survives the p → ∞ limit"; the three cited theorems are axioms of type `True`.
- `F/Vendored/YangMillsAtLevel167.lean:210` `ContinuumLimitExists q := ∃ S : Set ℝ, IsKestenMcKayLimit q S`, witnessed by the band itself.
- `YMC/YangMillsMeasure.lean:436` `structure ContinuumQFT` has a field `serre_convergence : True`.

**Outside Lean, in the thesis's Sage and prose:** the Einstein equation is varied from an action that contains R (S7); a worked example "satisfies Einstein's equations with a specified canonical scalar and negative cosmological constant", "not a derivation" (`04_substrate/sage/202_projection_gravity_clock_test.md`); the scalar stencil limit (S9).

**Two negatives the thesis proved about its own route:**
- No Hecke-equivariant 15 → 8 → 4 reduction exists over ℚ(√5): invariant dimensions are {0,1,2,3,12,13,14,15} (`letter:1750-56`; `ch4:11561-66`).
- The q = 7 channel stress fails G₇(v) = α + βT(v,v) at the vertices: "the local scalar Einstein test fails" (`ch4:7428-68`).

**In the built tree, for contrast** (not thesis material; not surveyed here):
- `Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:35` defines the Boyer–Lindquist Kerr metric. `intake/raw/plans_2026-12-23/queens_kerr/NOTES.md:83` says the vacuum equation for the Myers–Perry metric "is not proved in Lean"; it was checked numerically.
- `Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean:30` `def gravity (q lam : ℝ) : ℝ := lam ^ 2 - 2 * q`, with `:33` `(2 * cosh η) ^ 2 - 2 = 2 * cosh (2 * η)`: rapidity doubling as an identity, not amplitudes.
- `grep -i einstein` over `Vendor/Whole`, `Definitions`, `Theorems` gives the "Einstein static universe" condition (3κ)² = 4λr and comments; no field equations.

---

## 4. The numbers

"Lean" says what Lean checks of the arithmetic. "Review" is `review/` (2026-10-18) unless named.

| quantity | formula | Lean | review / the thesis's own verdict |
|---|---|---|---|
| α⁻¹ = 137.035999083999997850… | 137 + δ + Tr[B(β − B)⁻¹], δ = Σcₖ/240ᵏ, B = B₂(167) | `F/`: 144 − 7 = 137; NB₆ = 144 from the matrix (`F/Alpha/Chapter6.lean:59`); an iteration of 137 + 3/(β − 3) (`F/Alpha/ResolventContraction.lean:81`). The full fixed point is in the built tree, `RH.AlphaDigits.alpha_fixed_point` (per the diagnostic §2.4) | "**α⁻¹ is calibrated, not predicted under this rule.**" 4,203 right-hand sides hit CODATA 2018 equally. Pulls: −10⁻⁷σ (CODATA 2018), −4.43σ (2022), +1.41σ (Cs 2018), −11.09σ (Rb 2020), −5.47σ (aₑ 2023) |
| masses (15 particles) | backbone + Σcₖ/240ᵏ, times an anchor | the integer backbones, e.g. 34·54 = 1836, 144 − 11 = 133 | "does not distinguish physics from random targets at any naming level that is not circular. The prime 167 does no work in it." |
| m_μ = 105.659337 MeV | mₑφⁿ, digit-free, b = 144/13, k = 3 | integers only | +9.1 ppm; "The one surviving lead is the muon at p = 0.033" |
| m_τ = 1777.165 MeV (or 1776.852 with digits) | the same, b = 305/18, k = 6 | integers only | "carries no evidence; its value is as a prediction"; +2.6σ from PDG 2024 |
| second scalar 95.62 ± 0.08 GeV | m_H√(7/12) | 7·12 = 84 | "nameable in the thesis's vocabulary whatever its exact mass within that window" |
| C₅ = 5.8906 | −3C₄ + 2/13 | `n_c = 3` | "Ex post"; one of five admissible choices at today's resolution |
| QED series as a test of the Kerr geometry | — | — | "As a test of the Kerr geometry: not worthwhile." |
| open-line C₃/C₂ = −2.62948 | an eigenvalue of B₂(197) | none found | four-loop step off by 9.3 %; family-wise chance between 1.1 % and 8.9 % (provisional) |
| **α_G = 1.75074×10⁻⁴⁵** | (25/27)φ⁻²¹⁴ | 214 = 2·107, 5² = 25, 3³ = 27 | not reviewed. Thesis: −0.061 % from CODATA 2018 (`C12:196`); "a numerical postdiction" (`letter:1742`) |
| m_Pl = 1.221264×10¹⁹ GeV | mₑφ¹⁰⁷√(27/25) | as above | not reviewed; +0.031 % (`C12:197`). "did not succeed" as an exact arithmetic origin (`letter:3541`) |
| Ω_Λ = 13/19 = 0.6842 | a count ratio (247/361) | 13 + 6 = 19; 247 + 96 + 18 = 361 | not reviewed |
| u_Λ = 5.228×10⁻¹⁰ J/m³ | from the length a = ħcπ/m_p | none | not reviewed; −0.43 % (`C12:212`) |
| κ* = −0.2176131078… | Ricci-flow fixed point | none | "not a framework constant" (`ch4:10660`) |
| Ω_DM/Ω_b = 16/3 | — | 16·3 = 48 | not reviewed |
| η_B = 6.115×10⁻¹⁰ | (65/16)φ⁻⁴⁷ | (4·48 + 3)·16 = 65·48 | not reviewed; "postdiction" (`ch13:3863-64`) |
| k_B | (19/17)φ⁻⁴⁷ in eV/K | none | the docstring notes it is "dimensionful, eV/K by unit convention" |
| n_s = 27/28 | 1 − 1/dim SO(8) | 28 = 4·7 | not reviewed; "a postdiction" (`SpectralIndex.lean:25`) |
| r = 25/729 ≈ 0.0343 | S²/n_c⁶ | 5² = 25, 3⁶ = 729 | not reviewed; "I have not derived the tensor spectrum" (`letter:3533`) |
| Σm_ν ≈ 0.06 eV; Δm² ratio 169/5 | — | 13² = 169 | not reviewed; near the minimal normal-ordering sum, whose splittings are measured inputs (`letter:3522`) |
| sin²θ_W = 34/147, corrected to 0.23122 | σ₃/(n_c b²)(1 − δ_W/13) | 147 = 3·7² | not reviewed in this folder. The later `RH.ExchangeCoupling` receipt: "range contains its running, no prime matches" (diagnostic §2.4) |
| PMNS 4/13, 11/20, 2/91; CKM 47/1152, 11/2880, 3/377 | count ratios | denominators; 48·13 = 4·156 | not reviewed |
| Hubble | a "13/12 framework number, epoch mismatch flagged" (`STUB.md:29`) | none | "the 1 open weakness" (`STUB.md:272`); open in `ch13:4028` |
| a = 0.66 fm | ħπ/(m_p c) | none | "a scale assignment" (`ch13:3529`) |

"Not reviewed" was checked by `grep -rniE 'alpha_G|gravit|214|cosmolog|omega|weinberg|sin.?2|mixing|planck|13/19|n_s|25/729'` over `review/` (`*.md`, `*.py`). The hits are the Ω baryon and one error bar "(214)". **The pre-registered review did not test any gravity or cosmology number.** The harness result that every integer below 2,486 is nameable with three terms applies to the vocabulary those numbers use; applying it to them is my remark, not a verdict of the review.

---

## 5. What the thesis itself says is missing for gravity

**The microscopic origin of the Einstein term**
- `letter:3575`: the effective action "includes the Einstein term rather than deriving it from the graph".
- `ch4:11666-67`: inserting it gives "its variational equations, not the microscopic origin of its coefficient".
- `letter:3575`, the fullest list. Still needed:
  - a derivation of the source map, mobility and energy normalization;
  - a depth-to-flow relation;
  - "a continuum tensor geometry with conserved stress and Bianchi identities";
  - a coupled cell action giving a propagating band and a causal metric;
  - the relation between the graph's negative curvature and the positive cosmological fraction.
- `letter:1760`: the relation between depth n and flow time is undetermined. `letter:1832`: at strength α_G the sourced flow run is bitwise identical to the unsourced one, which "exposes the missing conversion".

**The map from the operator to spacetime**
- `ch4:11561-66`: "Construct the dynamical Brandt-to-spacetime reduction", a map (V₁₅, A(τ), T(τ)) ↦ (g, T).
- `ch4:11555-60`: a finite-range covariant kinetic operator; the present one has 172 couplings off the graph.
- `ch4:11019-21`: the data "do not yet construct a spacetime metric, solve its field equations or locate a geometric horizon".
- `ch4:6192-93`: the construction "does not derive 3+1 Lorentzian gravity from E₈".
- `ch4:11653-60`: the acceptance window, neighbour rule, global action limit and Lorentzian evolution of the stencil.

**Newton's constant and the Planck scale**
- `ch4:11728-31`: deriving G from the flow rate "requires a physical time normalization and a source coupling".
- `ch13:625-26`: *[open problem]* "deriving M_P/m_e from the cascade".
- `ch4:9701-02`: which mechanism fixes the Planck-to-hadronic hierarchy "is open".
- `ch4:11707-10`: the Damour ζ < 0 press, quantitatively.
- Receipt `11_qm_…/sage/09`: "The Einstein coupling 8*pi*G is NOT derived here and remains open."

**Quantum gravity as such**
- Receipt `11_qm_…/sage/40`: "the rigorous discrete 3-point graviton S-matrix is OPEN".
- `letter:1272`: Kerr–Schild "does not yet give a double copy of the finite hopping interaction".
- `ch13:3812-13`: photon, Higgs and graviton fields need "their representations and interactions, rather than only the spectral names".
- `ch13:3849-50`: "A squared mass ratio is not a proof that a graviton is a photon travelling out and back."
- `ch4:9641`: the two graviton polarizations are credited to Li's Chronon theory, as a condition "any substrate-gravity must meet".
- `ch4:3752-54`: equal gravitational acceleration of composite matter is not proved.

**Entropy, Λ, bounce, black holes**
- `BekensteinAtVacuum.lean:72-74`: the derivation of S_BH from the substrate "is OPEN".
- `letter:2416`: the thermodynamic step to an area entropy "is not yet supplied by the finite model".
- `ch4:11692`: a microstate count matching the Kerr/CFT entropy.
- `C12:297` (proposed addition): "the sign of the framework's computed Λ".
- `ch13:3945-50`: for the bounce, "microscopic source, scale, boundary action and domain selection remain open".
- `ch4:11151-52`: an intrinsic derivation of the g₀₀ horizon.

**The overall ledger**
- `ch13:3559-61` lists "continuum gravity" among identifications "not established merely by matching dimensions".
- `paper/quantum_gravity_2026-11-22.md:149`: "No physics is derived." And `:158-59`, what would turn it into physics: "a dynamics on the ladder whose stationary states are 8, 16, 24, or a prediction from the cycle".
- `BLACK_HOLE_SUBSTRATE_MECHANISM_2026-09-06.md:129`: no derivation yet that the cell interactions impose the parity selector and the Ricci law together.

**A route marked untried:** `Refs/notes/cct_papers/CCT_extraction.md:178` calls a Regge deficit angle → gravity link "the most promising untapped route" for the elastic moduli. The next line's probe checks numbers only. `Refs/notes/OVERLAP_with_DERIVATION_CHAIN.md:745` says an earlier document, DERIVATION_CHAIN, "has closed-form Schwarzschild … and Kerr … recovered"; that document is not under `intake/raw` (`find -iname 'DERIVATION_CHAIN*'`: none).

---

## 6. The Turok letter

**What is asked.** There are several versions.
- The short email (`notes/turok_send/letter.md`, `letter_gmail.txt`) reports two sign errors in arXiv:2608.12210. It then answers that paper's §5 request for another case of a gravitational identity protecting a flat-space structure, and asks one question: is the 15×15 matrix a finite model of the ghost parity, "and if not, what's missing?"
- The long letter (`8_letter_to_send.md`) asks for "a frank assessment of where the construction breaks" (`:3603`). It puts two points first (`:3601`): whether the finite auxiliary square can support the interacting perfect-square theory, and whether the boundary-and-floor comparison can become a variational statement. Its §11 also asks "What would turn the geometric flow into gravity?" (`:3571`), and Appendix A lists the questions Q1–Q39.
- `turok_the_ask.md` claims more than the letter does. It says the row sum B·1 = 3·1 and Turok's diffeomorphism Ward identity "are the same conservation law" (l. 46–49, *identification*). The letter says constant-mode decoupling alone "leave[s] that question open" (`:3559`).

**The identification proposed.** Turok and Boyle's universe has two sheets exchanged by a → −a through the bang. Tom's counterpart is the level-prime involution U (Atkin–Lehner/Frobenius) on the 15 cells of B₂(167): 13 modes even, 2 odd, the odd pair being the golden eigenvalues {1/φ, −φ}. The letter calls U "*sheet parity*, not a complete CPT operation" and adds that it "does not yet locate a mirror surface in spacetime" (`:309`). Alongside this:
- the scale-factor torus a = α sn(βη, m) and its 2-isogenous quotient (`:1472-1517`);
- the reflected tetrahedral packings as finite analogues of the two black-mirror exteriors (`:1868`, *I*);
- the sign form of signature (8,7) as a candidate ghost parity;
- the BTV field counts 12, 48, 36, 0.

**What the repository's notes call proved, and what a reading.**
- *Proved in Lean, as mathematics* (`turok_cm_hartnoll_mp/TUROK_READING.md`, `plans_2026-11-16/turok_letter/NOTES.md`, `sheet_swap/NOTES.md`):
  - the swap m ↔ 1/m on Turok's modulus is the swap of a Frobenius pair;
  - the quotient of his time torus is 2-isogenous to it (Φ₂ = 0), a T₂ step;
  - `frob167` commutes with B and its odd part is exactly the golden plane (`odd_iff_golden`);
  - B = T₂ on the 15 supersingular j-invariants (`RH.SupersingularJ`);
  - the inertia (8,7), split (7,6) + (1,1) (`inertia_eight_seven`);
  - `sigma_ne_W`: the Galois swap √5 → −√5 is not the involution W, against the thesis's `proof_digest`.
- *A reading*: "**Identified, not proved:** that Turok's two sheets are the two Frobenius-swapped cells, and that his odd scale factor is the golden plane" (`TUROK_READING.md:84-85`); that his ghost parity κ is the sheet swap, and that the black-mirror reflection is the same swap (`TUROK_RECENT_READING.md:218-220`). `sheet_swap/NOTES.md` calls the identification of σ with Turok's swap "a reading (no theorem connects it)".
- The letter reading found that no door's hypothesis in the DAG "is discharged, reduced or partly supplied by the letter". That result is about the RH routes, not about gravity.

---

## Not read

**Not in the repository:** thesis Chapters 1–3, 5–12, 14–16 as text; in particular Chapter 12 (cosmology and gravity), Chapter 11 (time, emergent GR), Chapter 10 (Lagrangian). Receipts `12_cosmology_gravity/sage/*`, the `LeanSage` module, DERIVATION_CHAIN.

**In the repository, not opened or only grepped:**
- `ch4`: about 9,300 of 11,774 lines, including most of §4.1.4c–4.1.4d (Kerr/CFT), §4.1.6, §4.1.9, §4.3.3 (the field-equation receipts 192–194 in full), §4.5.6 and most of §4.6.7–4.6.8. `ch13`: about 3,400 of 4,069 lines, including §13.1.21–13.1.34 (Blacker–Hartnoll, BTZ, 26-dimensional) and §13.2–13.4.
- `letter`: about 3,000 of 3,971 lines (all of §§2–3 bar excerpts, §§7–9, most of §6 and §10, the appendices after Q39). The earlier drafts, the notebooks and `1_their_work/`. My claim summary of the letter leans on `plans_2026-11-16/turok_letter/NOTES.md`, whose authors read every line.
- The outside papers in `Refs/notes/`: "Gravity as the square of Yang–Mills" (1,568 lines), "How-To compute EPRL spin foam amplitudes" (2,140), "Spin foams, Refinement limit and Renormalization" (1,942), "Continuous formulation of the Loop Quantum Gravity phase space" (2,401), "Quasicrystalline Spin Foam with Matter" (884), "Two-Sheeted Universe…" (546). Only their opening lines were seen: they are copies of other authors' papers, not thesis claims. A grep for `spin.?foam|EPRL|loop quantum` over chapters 4 and 13, the `CONNECT_*` files, `STUB.md`, `agents.md` and `notes/` found one line, a fetch log (`agents.md:537`).
- `RHClose/`: two files opened in part and about 25 by declaration name, of 1,013. The rest of `thesis_rh/` only through the greps of section 3.
- `F/`: proofs were not read; about 180 of 239 files were not opened (they entered the counts and greps). `rh_proof/`, the `YMC/` files other than the Ricci, continuum and measure ones: counts and greps only.
- Other `CONNECT_CH*`, `CHEMICAL_*`, `CHECK_*`, `THE_PICTURE_2026-09-06.md`, `OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md` (8,869 lines; its §§12–15 hold the gravity-channel tests), `DIPOLE_INVOLUTION_WEDGE`, the other `04_substrate/*.md` notes (Kerr/Fricke, Queen's–Kerr cell), `notes/jitterbug.md` and the rest of `notes/`: not read, or grep lines only.
- The Sage receipts beyond the ten listed; none was rerun. The `review_checks` folders of other dates.
- The diagnostic outside §2.3–2.4, `dag/STATE.md`, and the gravity modules of the built tree (`QueensKerr`, `KerrCFT`, `FrontierDeSitter`, `BilliardBound`, `HartnollAdelic`): only touched for the contrast in section 3.
