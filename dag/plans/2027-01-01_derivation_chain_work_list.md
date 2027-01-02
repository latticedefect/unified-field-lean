# The derivation chain: every identity, with the tree's Lean, and what to prove next

Tom, 2027-01-01: "you wan to make a list of things from the deriviative chain". `docs/DERIVATION_CHAIN_CLEAN.md` (36,514 lines, January 2026), read
whole in six parts on 2027-01-01, one row per identity, each searched in the whole tree (`scripts/search_tree.sh`, `rg` over Vendor/, Theorems/,
Solutions/, intake/, .lake/ym_gap). The verdicts build on `dag/plans/2026-12-30_derivation_chain_reading.md` (the critical reading of 12-30) and add
what that reading did not have. No Lean was written for this list. Numbers marked *check* were computed in plain Python or mpmath, not in Lean.

**Status.** PROVED: a Lean name in the tree, standard axioms. PARTLY: the names that exist and the one missing step. OPEN: no Lean, the statement to
prove. WRONG: the chain's number or claim is false as written, with the correct value. FIT: a fit to measurement, a numerology or a simulation, not
mathematics; listed so nothing is dropped. All α work is speculative.

**Counts.** About 770 rows: part 1 (lines 1–4530) 86, part 2 (4531–10526) about 130, part 3 (10527–17833) 96, part 4 (17834–25233) about 125,
part 5 (25234–33479) about 121, part 6 (33480–36514) about 120. Already closed in Lean today from the chain: §3 "Measurement = snapping to integers"
(`RH.Snap`, join 770).

## What to prove next, one list from all six parts

Grouped by what they join. Each item names the tree's Lean it builds on.

**A. Measurement, entanglement, the Born rule (continuing `RH.Snap`, the chain's §3, §4.2.6–4.2.8, T.9c.7, App. Q–R).**
1. **[done 2027-01-01: `RH.SchrodingerJoin.phase_mean`, `time_reads`, `time_is_snap`, join 835]** Dephasing gives the Born weights: `ω ≠ 0 → ‖(1/T)∫₀ᵀ e^{iωt}‖ → 0`, so the long-time average of `e^{−iHt}ρe^{iHt}` is ρ's diagonal in H's basis. On
   `snap_diag`, `snapCoeff_norm_lt`, `snap_blurs`.
2. **[the Bell pair: done 2027-01-02, `RH.NightQuantum.NoSignalling.bell_not_product`, `golden_far_reading`, join 1061; the mixture is `RH.Snap.snap_of_int`]** The snapped state is the mixture `Σ ρᵢᵢ |i⟩⟨i|`, and the Bell pair: `Φ⁺` is not a product; the four Bell states are an orthonormal basis of `ℂ²⊗ℂ²`;
   its reduced state is `½·1`, entropy `log 2`. On `RH.MeasurementFrobenius.GoldenBell`, `RH.ThesisCh11.Bell`.
3. **[done 2027-01-02: `RH.NightQuantum.NoSignalling.near_channel`, join 1061]** General no-signalling: `Tr_B((1 ⊗ Φ)ρ) = Tr_B ρ` for every channel Φ on B; with `local_chsh` and `chsh_golden` it refutes App. Q–R's signalling
   and shared-register claims by theorem. Then CKW monogamy.
4. **[looked at 2027-01-02: nothing joins them beyond the bound, `RH.ThesisCh11.Bounds.ramanujan_eq_tsirelson_iff`; every number in the band is a value of some turned frame]** Tsirelson is Ramanujan at `q = 2`: every photon-free eigenvalue of the 2-isogeny network at every odd prime level is a CHSH value `2√2 cos θ` of the
   golden Bell pair; the photon `3 > 2√2` is not (`ihara_rh_every_level`, `chsh_golden`, Mathlib `tsirelson_inequality`).
5. **[done 2027-01-02: `RH.NightQuantum.CrystalCommutator.no_finite_heisenberg`, `crystal_commutator`, join 1062]** No finite-dimensional `XP − PX = c·1` with `c ≠ 0` (trace); on `ℓ²(ℤ)` the lattice commutator is `iħ cos(ap/ħ)`. Corrects T.9c.7 and §0.
6. **[done 2027-01-02: the kernel was there (ym_gap's `ad_eq_one_iff`); with the braid, `RH.NightQuantum.BraidSpinor.full_twist_sign`, join 1068]** The spinor's sign: `ker(SU(2) → SO(3)) = {±1}`, joined to `RH.ThesisCh4.SmallClosures.full_twist_to_SL2` (§3.0.7).

**B. Lattice Maxwell, Dirac, the continuum (§6.2, §8.6.9, §2.3.6, the "Dirac–Maxwell" half of the snap).**
7. **[done 2027-01-02: `RH.NightLight.LatticeLight.cube_closed`, `cell_charge`, `flow_out`, join 1043]** Lattice Bianchi: for link angles θ, the plaquette curvature `F = dθ` sums to `0 (mod 2π)` over every closed cell, `dF = 0`; and a discrete divergence
   theorem `Σ_{∂V} E = Σ_{x∈V} div E`. On `RH.ThesisDirac.flux_stays`, `vortex_felt`, `triangles_are_maxwell`, `minimal_coupling`.
8. **[the plaquette: done 2027-01-02, `RH.NightLight.LatticeLight.plaquette`, join 1043]** The abelian plaquette `Re(1 − e^{i∮A}) = ½a⁴F₁₂² + O(a⁵)`, and the gradient Riemann sum `Σ(φ(x+a) − φ(x))²/a → ∫φ'²`. On `RH.OpenaiLawBridge`,
   `Dec31/CurvatureGap/OneLink`, `RH.GravityLaw.FreeString.continuumCore`.
9. The FCC second moment `Σ_{x∈steps} xᵢxⱼ = 8δᵢⱼ` (the `a²∇²` term), which joins `RH.TurnCost.pow_tendsto_exp`, `many_steps` into lattice → Schrödinger. **[done 2027-01-01: `RH.SchrodingerJoin.twelve`, and lattice → Schrödinger itself, in any potential, `lattice_follows`, `hop_to_schrodinger`, join 819]**
10. **[the current: done 2027-01-01 for every real potential, `RH.SchrodingerJoin.current`, join 819]** The Noether current `∂ₜ|ψ|² + ∂ₓ j = 0` for the free equation, with the chain's sign corrected (§2.9.8b, T.9a); two transverse polarisations of a
    massless vector, `{ε·k = 0}/(ε ∼ ε + λk)` of dimension 2 (§4.3.3).

**C. Colour and the strong force (§3.4, §4.5, §7.1–7.7, §8.1).**
11. The su(3) structure constants `[λa, λb] = 2i f_abc λc` (`f₁₂₃ = 1`, `f₄₅₈ = f₆₇₈ = √3/2`, …) on `RH.ThesisCh8.Sept.gm`, `gm_orth`, `jacobi`.
12. [done 01-01, corrected: `RH.StrongCP.wilson_odd_zero` (odd charges have mean zero), `wilson_theta_reflects` (reflection sends `θ` to `−θ`), `theta_cp_points` (`θ ∈ πℤ`, so `0` and `π`), on ym_gap's vendored lattice; join 894] Strong CP as a theorem: under a reflection-invariant Wilson law, every observable odd under the reflection (the topological charge) has expectation
    zero. On `RH.OpenaiLawBridge` (`reflectConfig`, `wilsonExpectation`), `RH.ThesisCh8.Sept.Oh_facts`.
13. **[done 2027-01-02: `RH.NightLight.Junction.colours_meet`, join 1046]** The Y-junction at 120° (Fermat–Torricelli), beside `RH.ColourStack.pair_energy`, `confinement`; `sin θ + sin(θ+2π/3) + sin(θ+4π/3) = 0` and the
    chain's cross-colour sum in §16.2 is identically zero (its coupling does nothing), on `RH.Stacking.om_cube`.
14. **[done 2027-01-02: `RH.NightMatter.Jarlskog.two_none`, `three_do`, `commutator_det`, join 1029]** Jarlskog: a CP-odd invariant vanishes for two families and not for three, beside `RH.TurnCost.loop_product`.
15. Asymptotic freedom `0 < 33 − 2n ↔ n ≤ 16` (the chain's 49.5 is wrong), beside `RH.ThesisCh8.Sept.betaZero`.

**D. The crystal's own counts (§1–§4, §17.3.5, §18.2).**
16. By `decide` on `RH.ColourStack.steps`: the 4 + 4 + 4 split over the coordinate planes; `12 = 1 + 4 + 7` for two adjacent sites (they share 4); the
    six layer steps are three `±` pairs; no FCC shell has 35 points.
17. **[done 2027-01-02: `RH.NightSpace.CrystalGrowth.shell` for every `k`, join 1069; no ball of 137 or 144, `RH.NightSpace.CrystalBalls.never`, the next join]** The Mackay shells `10k² + 2`, cumulative `1, 13, 55, 147`, for every k (generalising `RH.PlaneJoins.origin_shells`); and no FCC ball about a site
    holds 137 or 144 points (from `RH.ThesisCh9.fcc_shells`), which settles "137 interior plus 7".
18. **[done 2027-01-02 but for the kissing number: `RH.NightSpace.SquareTwelve.a_series`, `square_iff`, join 1071]** Three dimensions: in the layered family `A_d` with `d(d+1)` contacts only `d = 3` closes; `Nat.fib k = k² ↔ k ∈ {0, 1, 12}` from `fib_isSquare_iff`;
    `SpherePacking.kissingNumber 3 = 12` as a named statement (Schütte–van der Waerden).
19. No lattice has both a 4-fold and a 6-fold rotation (corollary of `RH.ThesisCh9.crystallographic_restriction`); `x² + xy + y² ≠ 2` on
    `HexColour.quad`; only 3, 4, 6 tile the plane.

**E. The golden arithmetic, stated exactly (so the wrong numbers cannot come back).**
20. `φ¹² = 161 + 72√5`, `φ²⁷ = (439204 + 196418√5)/2`, `144 − 89φ = −φ⁻¹¹`, `29/8 − (2 + φ) = φ⁻⁶/8`, `ψ = 2cos(3π/5)` (the chain's `2cos(4π/5) = −φ`),
    `1 − 1/φ = 1/φ²` (so `δ_CP = π/φ²` is half the golden angle), `6 − 1/φ² = 4 + φ`, `φ + φ⁻² = 2`, `φ³ + φ⁻³ = 2√5`, `¬ 137 ∣ 144ⁿ`. Beside
    `RH.OpenEnd.GoldenAngle` (`golden_angle_sub`, `pell`, `fib_add_two_phi`), `RH.ThesisCh12.Numbers.lucas_binet`, `two_sub_phi`.
21. `(2 + φ)/(3 − φ) = φ²` on `RH.OpenEnd.breathing_modes`; `v_g = cos(π/N)` on `RH.ThesisCh11.line_dispersion`.
22. **[done 2027-01-02: `RH.NightMatter.GoldenNumbers.cof_is_lucas`, `cof_dvd`, join 1048]** The fractal cofactors are the Lucas sequence `U_n(151, 1008)`: `m ∣ n → cof m ∣ cof n` (why 151 returns), on `RH.OpenEnd.Fractal.cof_sum`.

**F. Zeta, the lattice sum, scattering (Ch. 17).**
23. **[in the tree: `RH.EisensteinTorus` `hasSum_lattice` with `RH.FieldLines.Eisenstein.leta0_ne_zero`]** `Z_Λ = 6ζ·L(χ₋₃)` has no zero with `Re s > ½`: join `RH.EisensteinTorus.hasSum_lattice` / `Leta0` with `RH.riemann_hypothesis` and
    `RH.generalized_riemann_hypothesis` at `χ₋₃`. Replaces the chain's false "L(s, χ₋₃) ≠ 0 in the strip".
24. **[done 2027-01-02: `RH.NightLight.HalfPoint.massless_iff`, `golden_loop`, `mirror_spectrum`, join 1044]** SSH at `σ = ½`: `h = cos(k/2)e^{−ik/2}`, `(φ/2)e^{−iπ/5}` at `k = 2π/5`, with a zero exactly when `σ = ½` (at `k = π`); joins
    `RH.OpenEnd.Winding.ssh_winding` with `Shells.gold_two_cos`. The chiral-symmetry spectrum lemma `{H, Γ} = 0 ⇒ spectrum symmetric`.
25. The impedance `(1 + S)/(1 − S)` is imaginary where `|S| = 1`, applied to the real scattering matrix of `RH.OpenEnd.ArithmeticEcho.echo_mirror` (the
    chain's `ξ(1−s)/ξ(s)` is identically 1).
26. **[in the tree: `RH.Physics.weil_positive`, `RH.FieldWeilLevels` `weilForm_nonneg`, no hypothesis]** Weil positivity stated and derived from the proved RH (the chain calls it "unproven").

**G. Holes, gravity, cosmology (§2.3, §9, Level 10, App. E–F).**
27. **[the ergosphere and the radii: done 2027-01-02, `RH.NightSpace.KerrLandmarks.landmarks`, `ergo_axis`, join 1040]** Kerr at `a = M`: ergosphere `2M` at the equator and `M` at the pole; `dJ/dM = 2M`; `Ω_H = 1/(2M)` (the chain's factor 2). Beside
    `RH.TurnHand.node_rate`, `ErgoTemp.surface_gravity_extremal`.
28. **[done 2027-01-02, in every dimension: `RH.NightSpace.RadialField.radial_space`, join 1041]** Newton's `1/r`: radial harmonic functions on `ℝ³ ∖ 0` are `a + b/r`.
29. `Ω_Λ = 13/19` at level 167 as one statement (`sector_dims`, `self_loops`), and on `RH.GravityLaw.Friedmann` that `Ω_Λ(t)` passes each value of
    `(0, 1)` once, which says what a fixed `13/19` can mean.
30. **[done 2027-01-02, and they are not one projection: `RH.NightMatter.TwoThirds.two_thirds`, join 1030]** Koide and the colour diagonal as one theorem on one crystal: `koide_of_contacts` with `diag_cos_sq` (`8/12 = cos²([110], [111])`).

**H. Fluids (Ch. 18).** The chain's regularity claim (A) is refuted in the tree (`RH.FluidBreakdown.breakdown_every_viscosity`). Still true and
provable: the enstrophy identity `dΩ/dt = −2νP + S` on `RH.ColeyProblems.IsNavierStokesSolution`, and the comparison lemma `Ω' ≤ −aΩ² + bΩ^{3/2} ⇒
Ω ≤ max(Ω(0), (b/a)²)`.

**I. The Yang–Mills gap at weak coupling** (`SmallBox N β` at large β, then its transport along OpenAI's family) is the one real open step behind
§7.6.5 and §7.10.4; the tree's gap holds at strong coupling (`RH.PatchWide.uniformGap_wide`, `RH.CurvatureGap.gap_ranges`).

## New corrections to the chain's text found in this pass

Beyond the 12-30 reading, each with its check in the part tables below: `m_e = M_P φ⁻¹⁰⁷` is 3.9% high, not 0.2%; the mass table's mod-137 column is
false (144 is a unit mod 137); the dark-matter rung `m_e φ⁻⁴⁷` is 76.9 μeV; `428/π = 136.237`; `λ_C ≈ 2πr₃` is off by 10³; `137/144 ≠ 1/137`;
Koide is written wrongly twice (§5.4.1, §5.4.3); `m_e φ¹¹(11/12) = 93` MeV; `v = m_e φ²⁷ · 13/12 = 243` GeV; the value labelled CODATA 2018 is
CODATA 2022; the quark windings of §4.1.3 and §4.4.3 are inconsistent; `857 + 428 − 429 = 856`; the pion formulas give 146.6 and 87.5 MeV; the 26%/74%
colour contacts are 50/50; the plane intersection lines are swapped; `137 · 139 = 138² − 1`; ABC closes after 3 layers, not 7; the Euler form of `F₁₂`
with `2cos(4π/5)` is 0; the muon's deficit `797.5° mod 360° = 77.5°`; `g = 2(1 + α/2π)(3/2)⁻¹ = 1.335`; `L(s, χ₋₃)` has zeros on the line; the §N
hierarchy divides where it multiplies; the neutrino exponents −19.2, −22.9 give eV, not meV; a shared register is a local hidden variable, bounded by 2.

---

## The six part tables, as read

### Part 1

#### docs/DERIVATION_CHAIN_CLEAN.md lines 1–4530: every identity, with the tree's Lean

Read whole, lines 1–4530. Verdicts cite `dag/plans/2026-12-30_derivation_chain_reading.md` ("12-30 reading"). Numbers marked *check* were computed this pass (Python / Sage mpmath, PDG/CODATA inputs), not Lean. All α work is speculative.

| § (line) | the chain's claim (exact formula/words) | tree Lean (names, files) | status | what to prove / note |
|---|---|---|---|---|
| Master formula (26–31, 94–118) | 3 is forced: only d with k_d² a Fibonacci number; 1D 4, 2D 36, 4D 576 are not Fibonacci | `RH.FibSquares.fib_isSquare_iff`, `square_closure` (`Vendor/Whole/Dec30/FibSquares/FibSquares.lean`); `Thermo47.fib_twelve_vendored`, `fib_squares_upto_vendored` (`Vendor/Oct31/ThermoCore.lean`) | PROVED | The number theory is proved: the Fibonacci squares are F₀, F₁, F₂, F₁₂. 12-30 reading: *why* space has to close is not shown. |
| (29, 117, 2723) | 12 = kissing number in 3D, "proven by Hales (1998)" | `cuboct_card`, `cuboct_kissing` (`Theorems/Thm_Thermo47_cuboct_*`: 12 unit vectors, pairwise inner ≤ 1); `RH.ColourStack.twelve_neighbours` | PARTLY | Only the lower bound τ₃ ≥ 12 is in Lean. Missing: `∀ S : Finset (EuclideanSpace ℝ (Fin 3)), (∀ v∈S, ‖v‖=1) → (∀ v w ∈ S, v≠w → ⟪v,w⟫ ≤ 1/2) → S.card ≤ 12`. The attribution is wrong: this is Schütte–van der Waerden (1953); Hales proved the density (Kepler). |
| (31–37, 56–61) | 144 = 12² = F₁₂, 143 = 11·13, 137 = 144 − 7, 107 = 2·54 − 1, 54 = 18·3, 47 = 4·12 − 1 | `Thermo47.phase_cycle_vendored`, `alpha_backbone_vendored`, `forty_seven_cubic_vendored`, `electron_short_vendored`; `RH.Thesis.Framework.Constants.alpha_backbone`, `n_e_forced` (`Vendor/Whole/Dec31/ThesisCh4/FrameworkJoins.lean`) | PROVED | These are arithmetic. As physics they are FIT: nothing derives 54 or 107. |
| (130–151) | m_e = M_P φ^(−107); φ^(−107) = 4.19·10⁻²³ gives 0.512 MeV, "Error 0.2%" | — | WRONG | φ^(−107) = 4.348·10⁻²³, so M_P φ^(−107) = 0.5309 MeV, 3.9% high (*check*). log_φ(M_P/m_e) = 107.079. |
| (64–87) | α⁻¹ = 137, sin²θ_W = 3/13, Ω_Λ = 13/19, m_t/m_H = 100/72, η_B = 4φ^(−47) | arithmetic only | FIT | 3/13 = 0.23077 vs 0.23122 (0.19%); 13/19 = 0.6842; 100/72 = 1.389 vs 1.378 (0.8%); 4φ^(−47) = 6.02·10⁻¹⁰ (*check*). 12-30 reading: Ω_Λ changes with time, so a fixed ratio holds only at one moment. α is speculative. |
| (66, 86) | "G/α ~ φ^(−214)" | — | WRONG | φ^(−214) = 1.891·10⁻⁴⁵ is compared with α_G = (m_e/M_P)² = 1.752·10⁻⁴⁵ (8%, *check*), not with G/α. The label is wrong; the number is a FIT. |
| (70–72) | Δ = (7·143/10368)√137 (ħc/a) = 1.728 GeV; m_H = 72Δ, m_t = 100Δ | — | FIT | With a = 2ℓ_Pφ⁸⁹ = 0.12866 fm, Δ = 1.7332 GeV (*check*). Then 72Δ = 124.8 GeV and 100Δ = 173.3 GeV. |
| Structure 1 (214–218, 447, 2999–3014) | 144ⁿ ≡ 7ⁿ (mod 137) for all n ≥ 1 | `RH.OpenEnd.Fractal.fractal_invariance`, `fractal_dvd`, `cof_spec` (`Vendor/Whole/Dec30/OpenEnd/FractalInvariance.lean`); `ClassicalRH.Confluence.StabilityPillars.fractal_invariance` (intake) | PROVED | — |
| (3019–3027) | cofactors c_n = (144ⁿ − 7ⁿ)/137, c_n = 144c_{n−1} + 7^{n−1}; c₂ = 151, c₃ = 19·31·37, c₄ = 5·151·4157 | `RH.OpenEnd.Fractal.cof_succ`, `cof_sum`, `cof_values`, `twin_151` | PARTLY | 5·151·4157 is not in Lean, and neither is its reason. c_n is the Lucas sequence U_n(151, 1008). Missing: `m ∣ n → cof m ∣ cof n` (strong divisibility, gcd(cof m, cof n) = cof (gcd m n)), which makes 151 = c₂ divide every c_{2k}. |
| (3029–3036) | "Twin primes appear at every fractal level" | — | FIT | Level 1 has no prime factor, and 37 at level 3 is not a twin prime. Small primes are mostly twins, so this carries no weight. |
| (240–253) | stable ⇔ ≡ 0 (mod 137); electron 428·144 = 449·137 + 119; photon 429·144 ≡ 126 | arithmetic is true | WRONG | The document's own example breaks the rule: the electron is stable with residue 119, not 0. 137 is prime, so ℤ/137 is a field (`ZMod.instField`), but the "check-sum" law has no content. |
| Ladder table (697–725), Rule 2a (745) | mod-137 column: n = 214 ≡ 0, n = 47 ≡ 0, n = 11 ≡ 5, n = 17 ≡ 82, …; a rung is occupied iff 144ⁿ ≡ 7ⁿ | `RH.OpenEnd.Fractal.order_68` (`orderOf (144 : ZMod 137) = 68`), `orbit` | WRONG | 144 is a unit mod 137, so no rung is ≡ 0. The true values are 144²¹⁴ ≡ 18, 144⁴⁷ ≡ 128, 144¹¹ ≡ 126, 144¹⁷ ≡ 100 (*check*). Rule 2a holds for every n, so it selects nothing (`fractal_invariance`). Missing one-liner: `¬ 137 ∣ 144 ^ n`. |
| Ladder table masses (699–725) | n = 17 → 1.78 GeV, 26 → 66 GeV, 27 → 107 GeV, 28 → 173 GeV; n = −47 → 64.8 meV dark matter | — | WRONG | m_eφⁿ gives n = 17 → 1.825 GeV, 26 → 138.7 GeV, 27 → 224 GeV, 28 → 363 GeV. m_eφ^(−47) = 76.9 μeV, not 64.8 meV; 64.8 meV sits at rung −33.00 (*check*). |
| Structure 2 (317–336) | m_μ/m_e = φ¹¹, m_τ/m_μ = φ⁶, M_P/m_e = φ²¹⁴; table n: μ 11.08, τ 16.94, W 26.6, H 27.8, top 28.5, Planck 214 | `RH.GoldenLadder` (odd rungs, 12-30 item 3) | WRONG | Measured: W 24.87, H 25.79, t 26.45, M_P/m_e = φ^107.08; 214 is the exponent of the square. φ¹¹ = 199.0 (3.8% low) and φ⁶ = 17.94 (6.7% high) (*check*). μ and τ are right. |
| Structure 3 (347–407, 451) | K_d is stable ⇔ K_d ± 1 are twin primes; only 6 and 12 qualify; "(11, 13) are the last clean twin primes" | `RH.RootTriangle.twins_round_six`, `twins_round_twelve`, `silent_above_five` (`Vendor/Whole/Dec31/RootTriangle/ChainTwins.lean`, join 668) | WRONG | In 8D, K₈ = 240 (proved) sits between the twin primes 239 and 241; 72 (best known in 6D) sits between 71 and 73 (*check*). So the criterion does not single out 3D. What stands is the tree's reading, with its own content: levels 5, 7 and 13 are silent, and 11 carries the first wave. |
| (404) | (29, 31) around 30; (137, 139) around 138 = 2·3·23 | — | FIT | Arithmetic; nothing follows from it. |
| Missing piece 1 (496–526) | δS = 0 ⇔ max_paths ∏ nᵢ/137 | — | OPEN | Ill-posed: W[path] and the phases nᵢ are never defined. The nearest proved lattice action in the tree is Wilson's (YM gap). A statement would have to fix a lattice action and prove its stationary paths are the maximisers of a transmission product. |
| Missing piece 2 (557, 595) | Z = Σ_{n,m} φ^(−n)(137/144)^m e^(−7m/144); target Z = Σ_n Σ_{m≤7} C(7,m) φ^(−n)(137/144)^m e^(−βE₀(1+7n/144)) | — | OPEN | Closed form: `∑' n, φ^(-n:ℤ) = φ^2`, and target Z = (281/144)⁷ e^(−βE₀) / (1 − φ⁻¹e^(−7βE₀/144)) (binomial theorem plus geometric series). "Z_FCC > Z_HCP > Z_BCC" is ill-posed: the BCC blocked count is "?". |
| Missing piece 3 (619–684) | ΔE = 13.6 eV·\|cos120° − cos118°\| = 0.42 eV, λ = 2.94 μm; 64.8 meV → 19.1 μm; (7/144)·13.6 eV → 1.88 μm | — | FIT | The arithmetic is right (cos difference 0.03053, *check*). It is a speculative prediction, and its 64.8 meV contradicts the φ^(−47) rung (76.9 μeV). |
| Waveguide (776) | each step down emits ΔE = m_eφⁿ(1 − 1/φ) = m_eφ^(n−1) | — | WRONG | 1 − 1/φ = φ⁻², so the step is m_eφ^(n−2). Lean-shaped: `1 - goldenRatio⁻¹ = goldenRatio⁻¹ ^ 2`. |
| Resonance condition (812–831) | φ_total = 428·137·(2π/144) ≈ 814.4·2π (electron); 429·137/144 = 815 is an integer, so the photon is massless | — | WRONG | 428·137/144 = 407.19 turns and 429·137/144 = 408.146 turns: neither is an integer (*check*). Since gcd(137, 144) = 1, `144 ∣ N*137 ↔ 144 ∣ N`, so no N near 428 qualifies. The working closure is mod 143 (next row). |
| (2758–2763, 3849–3864) | photon 429 = 3·143 cells, phase 429·2π/143 = 6π closes; electron 428, phase 5.986π; deficit 2.5° | `Thermo47.photon_closure_vendored`; `RH.MassRule.balanced_is_rest`, `one_colour_is_light` (`Vendor/Whole/Dec30/MassRule/MassRule.lean`); `RH.TurnCost.closes_iff`, `mass_of_phase` | PARTLY | The arithmetic holds; 2π/143 = 2.517°. 12-30 reading: on the chain's own crystal the roles come out reversed: 143 + 143 + 143 is a body at rest and light is one colour repeated. |
| Ladder ζ (865, 1727–1746) | ζ_L(s) = Σ g_n φ^(−ns); poles at s = n where a particle exists; residues g_n | — | WRONG | Σ φ^(−ns) is a power series in φ^(−s), periodic with period 2πi/ln φ. For g_n = 1, ζ_L = 1/(φ^s − 1), with poles at 2πik/ln φ and none at the integers. Provable: `ζ_L s + ζ_L (-s) = -1` (this is its functional equation, s ↔ −s, not s ↔ 1 − s). |
| Grand synthesis (1771, 1810) | ζ_L(s) = ∏_{n≥1}(1 − φ^(−ns)(137/144)ⁿ)^(−1) | `dedekindEtaUnit`, `etaProd` (`Vendor/FLT/Definitions/Def_ModularCurve_X0.lean`) | OPEN | This is Euler's partition product: ∏(1 − qⁿ)⁻¹ = Σ p(k) q^k = q^(1/24)/η with q = (137/144)φ^(−s). To prove: that power-series identity in `PowerSeries ℤ`. The "functional equation" is then η's S-transformation; there are no zeros inside \|q\| < 1. |
| Explicit formula (1795) | N(M) = ln(M/m_e)/ln φ + Σ_ρ M^ρ/ρ + O(1) | — | OPEN | True in exact form: for the spectrum m_eφⁿ, ⌊x⌋ = x − ½ − Σ_{k≠0} e^(2πikx)/(2πik), with x = log_φ(M/m_e) and "zeros" ρ_k = 2πik/ln φ, the poles of 1/(φ^s − 1). Lean: the sawtooth Fourier series (Mathlib's Bernoulli-polynomial Fourier series, B₁). |
| Insight 7 (1153–1157) | Z = ∏_{occupied}(1 − e^(−βm_eφⁿ))⁻¹ has the structure of ζ = ∏(1 − p^(−s))⁻¹ | Mathlib `riemannZeta_eulerProduct_tprod`; primon gas `Vendor/Whole/Dec31/PrimonGas/` (`deepRHZeta`, `charged_gas`) | PARTLY | ζ is a Bose partition function exactly when the energies are log p (the primon gas, in the tree). With energies m_eφⁿ the product is a Bose gas but not ζ. The "base change e → φ" is not a map. |
| Insight 1 (892–928) | mirror at ±47; m_dark·m_GUT = m_e² | — | FIT | m_eφ⁴⁷·m_eφ^(−47) = m_e² holds by construction. m_GUT = m_eφ⁴⁷ = 3.4·10⁶ GeV (*check*), far below the usual GUT scale. |
| Insight 2 (939–964) | occupied rungs are prime or twin-adjacent; 47 is a twin prime; the empty rungs are composite | — | WRONG | 47 is not a twin prime: 45 and 49 are composite. 13, 19 and 23 are empty and prime. |
| Insight 3 (975–996) | gaps 11, 6: 11 = F₅ + F₄ = 8 + 3, 6 = F₅; 11/6 ≈ φ + 1/φ² = 1.854 | — | WRONG | F₅ = 5 and 6 is not a Fibonacci number; 11 = L₅. φ + φ⁻² = 2 exactly. Lean-shaped: `goldenRatio + goldenRatio⁻¹ ^ 2 = 2`. |
| Insight 4 (1041–1058) | S = k_B Σ(n_initial − n_current); time = the direction of descent | tree's second law: `RH.LatticeWork.gowdy_second_law`, `gowdy_entropy_rises` | FIT | A definition, not a theorem. The tree proves its second law by another road. |
| Insight 5 (1073–1096) | 262 = 214 + 47 + 1 = 2·131; 131 = 137 − 6; 262 = 2⁸ + 6; "262 = 2 × (K₃² − K₂)"; S_max = 262 ln 2 = 181.6 | — | WRONG | 2(K₃² − K₂) = 276, not 262. The rest is arithmetic (131 is prime). |
| Insight 6 (1110–1134) | 214/47 ≈ φ³(1 + ε); φ³ + 1/φ³ ≈ √20; 214 − 47 = 167 is prime; 214·47 = 2·5029, "5029 prime" | — | WRONG | 5029 = 47·107, not prime. φ³ + φ⁻³ = 2√5 = √20 exactly (F₃√5). Lean-shaped: `goldenRatio^3 + goldenRatio⁻¹^3 = 2 * √5`. |
| Vulnerability 1 (1315–1350) | time = the partial order S₁ < S₂ of valid transitions (each lowers free energy); t = \|{S′ : S₀ → S′}\|·t_P | `arrow_of_time` (`Vendor/Whole/Dec29/CollatzWindow/Boosts.lean`, a different object) | OPEN | Small and true. To prove: if every valid step lowers F, the transitive closure of "valid" is a strict partial order (irreflexive and transitive), because F strictly decreases along every chain. |
| Vulnerability 2 (1388–1431) | θ_total = θ_mass/(1 − θ_mass·coupling) is the geometric series of "gravity gravitating"; Einstein's equations emerge | `RH.GravityLaw.EinsteinLimit.rootIIJoint`, `rootIIVacuum` (the tree's proved lattice → Einstein) | PARTLY | The series identity is Mathlib's `tsum_geometric_of_lt_one`. 12-30 reading §9.2–9.4: GM/r is put in, so Schwarzschild is put in. Root II is the tree's theorem for this claim. |
| (1443–1477) | the 6 in δφ = 6πGM/(c²a(1 − e²)) is K₂; lattice gives 42.94″ per century | — | FIT | GR's 6 comes from the geodesic equation; no lattice computation of 42.94 is given. |
| Vulnerability 3 (1506–1549) | n_shell = ⌊ln(λ/ℓ_P)/ln(12φ)⌋ mod 10 gives α → shell 2, muon → 5, hyperfine → 3–6 | — | WRONG | Compton λ gives 17.37 → 7, not 2; the muon gives 5 and 21 cm gives 6 (*check*). Also λ_C/(12ℓ_P) = 2.0·10²¹, not 2.0·10²². |
| Vulnerability 4 (1583–1601) | c_s = c√(K₂/(K₃ + K₆)) = c/√3; l₁ = π√3·40 ≈ 218 | — | FIT | The arithmetic √(6/18) = 1/√3 holds, but K₆ is undefined and the 40 is put in. |
| (1644–1693) | l_n/l₁ = φⁿ(137/147)^(n−1): l₂/l₁ = 2.440, l₃/l₁ = 3.679 | — | WRONG | The values are right (2.4399, 3.6793, *check*) but the formula gives l₁/l₁ = φ at n = 1, so it is not consistent with itself. As a fit it is two numbers. |
| Rev. 1, 5 (1833, 1876; 2771–2781; 2902–2933) | φ = 2cos(π/5) = e^(iπ/5) + e^(−iπ/5); mⁿ = [2cos(π/5)]ⁿ; "each factor of φ rotates phase by 72°" | Mathlib `Real.cos_pi_div_five`; `RH.OpenEnd.Shells.gold_two_cos`, `gold_euler`, `phase_rounds`, `phase_values` (`Vendor/Whole/Dec30/OpenEnd/Shells.lean`) | PROVED | The identity is proved. Its own slip: T = e^(iπ/5) turns by 36°, not 72°. |
| (2783–2787, 2925–2928) | integer n closes (mod 2π) and is massless; non-integer n is massive; photon n = 3 → 216° "YES" | `RH.InversionPath.golden_root_pow`, `golden_divides_iff` (`Vendor/Whole/Dec24/InversionPath/Degree25.lean`) | WRONG | n·72° closes iff 5 ∣ n (proved), so n = 3 at 216° does not close. The muon's 797.5° and the tau's 1220° are right. |
| §0.2.7 (3194–3212) | T + T† spectrum λ = 2, φ − 1, −φ; A = T + T† = φ | `RH.OpenEnd.Pentagon.plain_spectrum`, `twisted_spectrum`, `plain_det`, `twisted_det` (`Vendor/Whole/Dec30/OpenEnd/Pentagon.lean`) | PROVED | On the five-ring the plain hop gives 2, φ − 1, −φ and the spinor-twisted hop gives φ, 1 − φ, −2. Twisted, n hops of the top wave multiply it by exactly φⁿ (12-30 item 2). |
| (3234–3239) | on the lattice [x, p] = iℏ exactly, "from discrete structure" | — | WRONG | On ℂⁿ no matrices have XP − PX = iℏ·1, because the trace of a commutator is 0; on ℓ²(ℤ), a bounded p is excluded by Wintner–Wielandt. Lean: `¬ ∃ X P : Matrix (Fin n) (Fin n) ℂ, X*P - P*X = (I*ħ) • 1` for n ≥ 1, ħ ≠ 0 (from `Matrix.trace_mul_comm`). |
| Rev. 2 (1846–1854) | 12 = 5 + 7; QCD β₀ = 7; chiral pitch 7π/72 | — | FIT | β₀ = 11 − (2/3)·6 = 7 only at n_f = 6. The pitch claim is wrong (see the Dehn–Niven row). |
| Rev. 3 (1860), (2003), (2804) | σ = ½ = K₂/K₃: "the critical line is 2D interface / 3D bulk" | `RH.riemann_hypothesis` (by another road) | FIT | 6/12 = ½ is a ratio of contact counts. 12-30 reading: no link from that ½ to the critical line. RH itself is proved. |
| Rev. 6, §0.2.4 (3065–3078) | 35 = 5·7 = K₂² − 1; 143 = 11·13 = K₃² − 1; 6 = 143 − 137 | `Thermo47.phase_cycle_vendored`; `RH.TwinLink.wave_twin_link` (join 436); `twins_round_six`, `twins_round_twelve` | PROVED | The arithmetic is in Lean, and the tree's content for the pairs is the silent levels (join 668). "Twin primes = frustration" is FIT. |
| Rev. 9 (1919–1928), (2339) | pentagon 72° − hexagon 60° = +12°, "never −12°", makes time's arrow | `RH.TurnHand.crystal_is_fair`, `crystal_no_mass` (`Vendor/Whole/Dec30/MassRule/TurnHand.lean`) | WRONG | The crystal's mirrors send +12° to −12°: the stacking alone has no hand (proved). The handed turn exists but is put in (`every_turn`). |
| Number web (1980–2008, 2034–2041) | 7 = 12 − 5, 18, 13, 19, 36, 54, 72; n_μ = 144/13, n_τ = 305/18 = (2·144 + 17)/18; 9/8 = (√3)⁴/(√2)⁶ | `RH.Thesis.Framework.Constants.Z_A_mul_Z_B`, `Z_A_mul_Z_B_trace` (72 = tr B₃(167)²), `frustration_eq_b` | PROVED | Arithmetic; 72 gets a Hecke-trace reading in the tree. |
| φ-exponents (2054–2069) | φ^F₁₀, φ^F₁₁, φ^F₁₂ are the scale hierarchy; 17 = K₃ + K₂ − 1 | — | FIT | Only the indices; no derivation. |
| Fib–Lucas (2083–2130) | L_n = F_{n−1} + F_{n+1}; 143 = F₇·L₅; L₇ = 29, L₁₂ = 322 | `RH.LucasDiophantine.lucas_eq_fib` (`Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean`); `Thermo47.lucas_binet_vendored`, `lucas_values_vendored` | PROVED | The values 143 = 13·11 and 29 are `decide`. |
| (2150–2156) | null point at f₀·L₇/F₆ = 29/8: Lucas and Fibonacci modes cancel | — | FIT | 12-30 reading App. O–S: 29/8 ≈ 2 + φ (two rungs side by side); no cancellation is derived. |
| Shell structure (2735–2738, 3837–3846, 2176) | shells 0–2: 1 + 12 + 42 = 55 = F₁₀; shell 3: 92 − 3 = 89; 55 + 89 = 144 | `cuboct_card` (first shell of 12); `RH.ThesisCh9.fcc_shells`, `fcc_cumulative` (distance shells, `Vendor/Whole/Dec30/ThesisCh9/Checks.lean`) | PARTLY | 12, 42, 92 are the cuboctahedral (Mackay) shells 10k² + 2, with cumulative counts 1, 13, 55, 147. Missing: `#{x ∈ FCC : layer x = k} = 10k² + 2` for k ≥ 1, with cumulative (10k³ + 15k² + 11k + 3)/3. So 147 is the third Mackay number (55 + 92), and 55 = F₁₀ is a coincidence of the k = 2 value. |
| §0.2A α (3261–3291) | 147 = "shells 3–9" = 1 + 5 + 13 + 25 + 31 + 35 + 37 = 3·7²; 147 − 10 = 137 | — | WRONG | The sum is 147, but these are not FCC shell counts (the FCC distance shells are 12, 6, 24, 12, 24, 8, 48, …). They also conflict with the Mackay reading of 147 = 1 + 12 + 42 + 92 in the row above. The α reading is speculative. |
| (3294–3312) | α⁻¹ = 137 − (φ − 2/3) − (9/8)φ/12² + … = 137.035999177, "0.000σ" | `RH.AlphaDigits` (shell coefficients), `RH.OpenEnd.Shells.corr` | FIT | 12-30 reading: from the same menu of 1.2·10⁸ choices, 5 sums hit CODATA 2022 within 10⁻¹¹; the terms past 12⁻⁷ are below the measurement error. Speculative. |
| §0.2.2 (2952–2988) | golden angle 360/φ² = 137.5078 ≈ α⁻¹ + σ; correction 0.00776° ≈ 1.06α | `RH.OpenEnd.GoldenAngle.golden_angle_sqrt` (= 540 − 180√5), `golden_angle_sub` (360/φ² − 275/2 = (5/2)φ⁻¹²), `golden_angle_floor` (⌊·⌋ = 137 = F₁₂ − 7), `golden_angle` (Vendor/Whole/Dec30/OpenEnd/GoldenAngle.lean) | PROVED | The exact correction is (5/2)φ⁻¹²; reading it as ≈ α is FIT (speculative). "K₃ = 12 = 72° − 60°" is numerology. |
| §0.2.5 (3106–3121) | arccos(1/3)/π is irrational (Niven); five tetrahedra leave a gap of 7.35° = 7π/72 rad; so α⁻¹ and σ = ½ are exact and zeros cannot move | `RH.TwinNode.tet_irrational`, `gap_irrational`, `tet_never_closes` (`Vendor/Whole/Dec26/TwinNode/PentagonQuasi.lean`); `ClassicalRH.Confluence.StabilityPillars.arccos_third_div_pi_irrational`, `tetrahedral_gap_pos` (intake) | PARTLY | Irrationality is proved. The gap is 7.356° = 0.1284 rad, while 7π/72 is 17.5° (WRONG number; 12-30 reading). "So α and σ are exact" does not follow. |
| §0.2.3 (3045–3048) | the congruence is scale-invariant, so every zero of ζ has σ = ½ | `RH.riemann_hypothesis` (another road) | WRONG | A congruence between integers says nothing about ζ's zeros. RH holds, but not by this argument. |
| (3051–3059) | (7/144)ⁿ = n-loop correction, "this IS perturbation theory" | — | FIT | — |
| §0.2.6 (3150, 3183) | 12 = 1 + 4 + 7: of a site's 12 neighbours, 1 is the partner, 4 are shared, 7 are its own | `RH.ColourStack.twelve_neighbours` (the 6 + 3 + 3 split) | OPEN | True (12-30 reading *check*). To prove: for FCC neighbours x ~ y, #{z ~ x : z ~ y} = 4, so #{z ~ x : z ≠ y, ¬ z ~ y} = 7, by `decide` over `RH.ColourStack.steps`. |
| (3146, 4457) | (1 ∓ α/7) corrections; φ^(1/B) − 1 ≈ 5α | — | FIT | φ^(1/13) − 1 = 0.03771 against 5α = 0.03649: 3.3% off (*check*). |
| Muon (3321–3375) | m_μ = m_eφ^(144/13) (0.125%); full form with four shell terms gives 2 ppb | — | FIT | φ^(144/13) = 206.509; the full form gives 206.76828254 against 206.7682827 (*check*; 12-30 reading: four added terms with chosen coefficients). |
| Lepton rule (3637–3658) | n = (B² − B − k)/B = B − 1 − k/B; μ: B = 13, k = 12 → 144/13; τ: B = 18, k = 1 → 305/18 | — | FIT | The algebra is trivial. μ and τ come out at 0.13% and 0.01%. 12-30 reading §5.2.3A: 1 + 12 + 6 = 19, not 18. |
| (3747–3753) | τ/μ = φ^(305/18 − 144/13) = 16.836 against 16.817 | — | FIT | 0.11% (*check*). |
| (3660–3668) | 144 = 137 + 7, 305 = 2·137 + 31, 649 = 5·137 − 36, 31 = 13 + 18 | — | FIT | Arithmetic; the "twin pairs" attached to them are labels. |
| (3717–3720) | symmetry reduction O_h(48) → D_6h(24) gives a single exit, k = 1 | `RH.ThesisCh9.crystallographic_restriction` | WRONG | D_6h is not a subgroup of O_h: O_h has no proper 6-fold rotation. The hexagonal layer's site group inside O_h is D_3d (order 12). Lean-shaped: no element of SO(3) ∩ O_h has order 6. |
| (3759–3767) | KAM: 144/13 = [11, 13] and 305/18 = [16, 1, 16, 1] are stable orbits | — | WRONG | 305/18 = [16; 1, 17]. KAM favours noble tails of 1s; [11; 13] is the opposite. |
| Fib closure (3827–3832) | F_{n+1}/F_n → φ; 89 = 144/φ "exact in the limit" | Mathlib `Real.tendsto_fib_succ_div_fib_atTop`, `Real.coe_fib_eq` (Binet); `RH.OpenEnd.GoldenAngle.fib_add_two_phi` | PROVED | Exactly, F₁₂ = φF₁₁ + ψ¹¹. |
| (2896–2899) | φ + ψ = 1, φψ = −1, φ − ψ = √5, Fₙ = (φⁿ − ψⁿ)/√5 | Mathlib `gold_add_goldConj`, `gold_mul_goldConj`, `gold_sub_goldConj`, `Real.coe_fib_eq` | PROVED | — |
| (2739) | the reality condition û_{−k} = û_k* makes rank(coupling) = 72 | `RH.Thesis.Framework.Constants.Z_A_mul_Z_B_trace` (72 = tr B₃(167)², a different 72) | OPEN | Ill-defined: 144 complex modes paired by k ↔ −k have 144 real degrees of freedom, not a rank-72 coupling. It needs a definition of the coupling before there is anything to prove. |
| π formula (3923–4011) | π = 2·12¹⁰·143/(A − B√5 − Gap); Gap series matches "to 17 significant figures"; without the Gap, 3.35 ppb | — | FIT | The Gap is defined from π, so this is a Diophantine fit in ℚ(√5). The series matches the true Gap to 1.3·10⁻⁸, about 12 significant figures, not 17 (*check*). N = 2·12¹² − 2·12¹⁰ = [1, B, A, 0, …]₁₂ is right. |
| (3988–3991) | π = 6 arctan(1/√3) | Mathlib (`Real.arctan` at 1/√3 = π/6) | PROVED | — |
| Sin²θ_W (3559–3594) | 2² + 3² = 13; sin²θ_W = 3/13; M_Z/M_W = √(13/10) = 1.140 | — | FIT | 0.19%; but M_Z/M_W is 1.1345 measured, 0.5% off, about 100σ. |
| α_s (3450–3475) | β₀ = 11 − (2/3)n_f with 11 = Z_A − 1 and 2/3 = [111]·[110] squared | `color_time_cos_sq_two_thirds`, `color_sum_eq_two_time`, `color_pairwise_cos_half` (`intake/raw/thesis_lean_framework/Framework/Substrate/SpinAxisTimeGeometry.lean`) | FIT | The geometry (cos² = 2/3) is proved. The identification with β₀'s 2/3 (from T_F = ½) is not. |
| G (3485–3536) | α_G = (m_e/M_P)² = φ^(−214), 7.9%; G = (ħc/m_e²)φ^(−214)[1 + (4 + φ)/Z_A²]^(−2), correction "0.9886" | — | FIT | The bracket is [1 + (4 + φ)/144]^(−2) = 0.9263, not 0.9886 (*check*, a misprint). With 0.9263 the formula gives G to 0.020%, about 9× the error of G (12-30 reading). "107 = n_e − (Z_A + Z_B)/2" is garbled. |
| Koide (4029, 4441) | Q = 2/3 = 8/K₃ | `RH.FamilyCoupling.koide_of_contacts` (`Vendor/Whole/Dec31/FamilyCoupling/Broken.lean`) | PROVED | Proved with two inputs named: contact shares and roots of masses. 12-30 item 1: 12/(3·6) = 2/3; measured 0.6666645 ± 0.0000051. |
| Counting series (4059–4068) | c = (137/96)(1 − α/7)(1 + α/84)(1 + α/5184)(1 + α/16128) gives γ₁ to 10⁻¹¹ | `ClassicalRH.Confluence.CountingConstant.counting_at_one_iff`, `correction_sum_exact`, `denominator_anatomy` (intake thesis_rh) | FIT | c = 1.425722 is the constant that makes the smooth count N_c(γ₁) = 1, i.e. it is fitted to γ₁ (*check*). The true constant is 7/8 (12-30 reading, §17.9B). |
| Riemann zeros = lattice eigenfrequencies (183, 1838) | zeros of ζ are eigenfrequencies of the lattice | `RH.WaveSystem.surface_isEigen_iff_zeta` (`Vendor/Whole/Dec30/WaveSystem/ModularSpectrum.lean`) | PROVED | On the modular surface, not on FCC: the tones are ρ/2 − ½. |
| Dedekind–Weber (2851) | Z_Λ(s) = 6ζ(s)L(s, χ₋₃) for the hexagonal lattice | `RH.TwinObjects.hex_eq_ideals` (hex count = 6 × ideal count of ℚ(√−3)), `residue_three`, `hex_mean` (`Vendor/Whole/Dec25/TwinObjects/IdealCounts.lean`); `L(η₀) = ζ·L(χ₋₃)` (OpenAI bridge, intake) | PARTLY | Missing: for Re s > 1, `∑' (m,n)≠0, (m²+mn+n²)^(-s) = 6 * riemannZeta s * LFunction χ₋₃ s`, from `hex_eq_ideals` and the Dedekind factorisation of ℚ(√−3). |
| Spin flip → cosmology (2170–2259) | 428 = 4·107; [1, 54, 194, 179] sums to 428; 61,632 = 428·144; 369,792 = 61,632·6; per cell 72·ħ/2 | `Thermo47.electron_short_vendored` | FIT | Arithmetic; the physics (inflation at 54) is numerology. |
| (2251, 2335) | CP phase π(1 − 1/φ) = 68.7° per cycle | — | OPEN | π(1 − 1/φ) = π/φ², exactly half the golden angle (68.754°). Lean-shaped: `π * (1 - goldenRatio⁻¹) = (2*π/goldenRatio^2)/2`, which joins to `RH.OpenEnd.GoldenAngle`. |
| (2343–2350) | 80.7/56.7 = 1.42 ≈ √2; (√2)⁴⁷ ≈ 10⁷ | — | FIT | 1.423 and 1.19·10⁷ (*check*). |
| §0.4.2 (2292, 4107–4141) | k_B = ħω_P/φ⁴⁷; ħ/k_B = (T_P/ω_P)·φ⁴⁷ | — | WRONG | ħω_P/φ⁴⁷ is an energy, not energy per kelvin. With T_P := E_P/k_B and ω_P := E_P/ħ, ħ/k_B = T_P/ω_P exactly, so the extra φ⁴⁷ = 6.6·10⁹ is false. 12-30 reading: k_B depends on what a kelvin is. |
| (2280–2289, 4110, 4134) | 47 = 36 + 11 = "K₂² + F₅"; 47 = 6·7 + 5; 47 + 89 + 1 = 137 | `Thermo47.forty_seven_golden_vendored` (47 = φ⁸ + φ⁻⁸), `lucas_values_vendored` (L₈ = 47), `cheb3_values_vendored` (3, 7, 47, 2207); `RH.Thesis.Framework.Constants.L₈_lucas` | PROVED | 47 is the Lucas number L₈. The chain's F₅ is wrong (11 = L₅). |
| (4122–4125) | (5/7)⁴⁷ ≈ 10⁻⁷ and φ^(−47) ≈ 10⁻¹⁰ "both encode" one flow | — | WRONG | 1.36·10⁻⁷ against 1.51·10⁻¹⁰ differ by about 900 (12-30 reading §9.1.4). |
| §0.4.1 (4083–4096) | direct-photon v₂ = v₂(π)(1 − 5/144)(…), "standard QCD predicts zero"; τ_eq = 1/(√(F₄α_s)T) | — | FIT | An empirical fit. The premise is false: hydrodynamics predicts nonzero photon v₂ (the "direct-photon puzzle" is its size). |
| §0.4.3 routes (4160–4192) | a = ħc/(7Λ_QCD) = 0.130 fm; a = 2ℓ_Pφ⁸⁹ = 0.129 fm; BMW 0.131 fm; P < 10⁻¹⁰ | — | FIT | 2ℓ_Pφ⁸⁹ = 0.12866 fm (*check*). BMW's lattice spacing is a simulation parameter the collaboration chose, not a measurement of the vacuum. |
| Bloch (4221–4238) | ω = ω_max\|sin(ka/2)\|, v_g/c = cos(ka/2) | `RH.OpenEnd.Pentagon.lap_det` (x(x² − 5x + 5)², the five-ring Laplacian); lattice light `RH.GravityLaw.FreeString` (`light_on_tables`) | PARTLY | Missing: the 1D nearest-neighbour Laplacian on ℤ/N has eigenvalues 4sin²(πk/N) on e^(2πikn/N), the N-point generalisation of `lap_det`. |
| Comb (4267–4281, 4354) | E_n = n·33.35 MeV = πħc/(143a); "39 exact matches, mean 0.015%" | — | WRONG | 33.35 MeV is right (*check*). As evidence it fails: at n ≥ 60 every energy lies within ±16.7 MeV of a line, so 20 GeV and 33.4 GeV "match" by construction. |
| GRB cutoff (4285–4321) | E_cut = ħc/a = 1.506 GeV, GRB 090926A at 1.4 GeV; two tiers, 144 × 1.5 GeV ≈ 219 GeV | — | WRONG | 12-30 reading §4.3.6: photons of TeV energies are seen, and the document's own limit forbids them. 219 GeV is arithmetic. |
| (4326, 4382) | ρ = 770 MeV against ħc/(2a) = 753; 8 gluons = (35 − 3)/4 | — | FIT | — |
| §0.4.4 (4394, 2830, 2884) | F₄ = 3 is the number of "three perpendicular" colour planes [110], [101], [011] | `color_pairwise_cos_half` (intake SpinAxisTimeGeometry); `RH.ColourStack.baryon_steps`, `up_states` | WRONG | The normals [110] and [101] meet at 60° (cos = ½, proved), not 90°. Three is right. |
| §0.4.5 (4432–4443) | m_μ/m_e = (3/2)·138·(1 − α/7); m_τ/m_μ = (84/5)(1 + α/7); m_p/m_e = 6π⁵; m_π/m_e = 144 + 137 − 8 = 273; m_c = 12m_μ; m_t = m_Hφ^(2/3); m_u = m_eφ³; m_d = (4/3)m_eφ⁴ | `RH.Thesis.Framework.Constants.proton_backbone` (σ₃·54 = 1836), `pion_backbone` (σ₄ − S = 273) — integer readings off B₂(167) | FIT | 0.0077%, 0.003%, 0.0019% (Lenz 1951), 0.05% (π±) (*check*). 12-30 reading: u, s, t inside their errors; c 1σ, b 2σ; the quark "digits" restate the formulas. |
| Measurement (2626–2709) | measurement is the lattice snapping to integer windings; ψ(θ + 2π) = ψ(θ) forces ∮dθ = 2πn; Born rule P(n) = \|c_n\|² as "geometric fit" | `RH.Snap.snap_idem_iff`, `snapCoeff_mem_iff`, `snap_of_int`, `snap_blurs`, `dirac_snap`, `vortex_of_unsnapped` (`Vendor/Whole/Jan01/Snap/Snap.lean`, join 770); `RH.OpenEnd.Winding.wind_root`; measurement entry `@measurement` (Dec30/MeasurementFrobenius) | PARTLY | Snapping is proved: the averaging map is a projection exactly when the windings differ by whole numbers, and it blurs otherwise. The Born rule as "geometric fit" is OPEN and stated nowhere. |
| Step 1–2 (2723–2730, 2395–2406) | extremal Kerr nodes with M = M_P and J = GM²/c = ħ; an ergosphere reflects light perfectly | `RH.TurnHand.node_rate` (J = M², rate 1/2M, `Vendor/Whole/Dec30/MassRule/TurnHand.lean`); `RH.GravityLaw.Greybody.superradiant_iff`, `superradiance_is_penrose_step` | PARTLY | J = G·M_P²/c = ħ follows from M_P² = ħc/G. "Perfect mirror" is WRONG: a Kerr hole absorbs, and it amplifies only the band ω < mΩ_H (`superradiant_iff`). |
| Hamiltonian (3197, 4481) | Ĥ = −(ħc/a)ln φ·(137/144)(3/2); M̂ = m_eφ^n̂ | — | FIT | Definitions, not derivations. |

#### Most provable next

1. `cof m ∣ cof n` for `m ∣ n`, with gcd(cof m, cof n) = cof (gcd m n), in `RH.OpenEnd.Fractal`: c_n is the Lucas sequence U_n(151, 1008). This is the real structure behind the chain's "151 appears again at level 4". It joins `cof_sum` and `RH.LucasDiophantine`.
2. The cuboctahedral (Mackay) shells of FCC: 10k² + 2, cumulative 1, 13, 55, 147. This turns the chain's 55 and 147 into one counted fact. It joins `cuboct_card` and `RH.ThesisCh9.fcc_shells`.
3. `12 = 1 + 4 + 7` on FCC: two neighbours share exactly 4 neighbours. It is a `decide` over `RH.ColourStack.steps`, beside `twelve_neighbours`.
4. Dedekind–Weber: Σ′(m² + mn + n²)^(−s) = 6ζ(s)L(s, χ₋₃), from `RH.TwinObjects.hex_eq_ideals` and the ℚ(√−3) factorisation the tree already uses (`L(η₀) = ζ·L(χ₋₃)`).
5. The chain's "lattice ζ" in exact form: ∏(1 − qⁿ)⁻¹ = Σ p(k)q^k, the inverse of `etaProd`, with the geometric ζ_L = 1/(φ^s − 1) satisfying ζ_L(s) + ζ_L(−s) = −1, and its explicit formula as the sawtooth's Fourier series. This turns §"ultimate goal" into true statements that join `dedekindEtaUnit` and Mathlib's Bernoulli Fourier series.
6. One-line corrections worth fixing in Lean so the wrong numbers cannot come back: `¬ 137 ∣ 144^n` (with `order_68`), `goldenRatio + goldenRatio⁻¹^2 = 2`, `goldenRatio^3 + goldenRatio⁻¹^3 = 2*√5`, `1 - goldenRatio⁻¹ = goldenRatio⁻¹^2`, and the trace argument against a finite [x, p] = iħ.


### Part 2

I read `docs/DERIVATION_CHAIN_CLEAN.md` lines 4531–10526 in full. I also read `dag/plans/2026-12-30_derivation_chain_reading.md` (cited below as **R12-30**) and searched the tree with rg over Vendor/, Theorems/, Solutions/ and .lake/ym_gap. "*check*" means I computed it in plain Python and it is not Lean. All α work is speculative. I wrote no Lean and edited no file.

| § (line) | the chain's claim (exact formula/words) | tree Lean (names, files) | status | what to prove / note |
|---|---|---|---|---|
| 1.1.1 (4551) | 360°/60° = 6, so Z_B = 6; hexagonal packing is the unique optimal 2D packing (Thue, Fejes Tóth) | `RH.ColourStack.twelve_neighbours` (Vendor/Whole/Dec25/AbcStacking/ColourStack.lean): 6 of the 12 steps lie in the layer | PARTLY | The 6 are proved. Thue's theorem is open: no planar packing of unit discs has upper density above π/√12. |
| 1.1.2 (4561) | the six directions pair into 3 channels R, G, B (0↔180, 60↔240, 120↔300) | `ColourStack.twelve_neighbours`, `up_states`, `down_states` | PARTLY | Missing: the 6 in-layer steps of `steps` are exactly 3 pairs `{x, −x}`, by `decide` on `steps.filter (height = 0)`. |
| 1.2.1 (4590) | second-neighbour distance is √3·d in the triangular lattice | `Thermo47.Nhex` = `quad` (Vendor/Whole/Dec25/TwinObjects/HexColour.lean, `nhex_eq_quad`) | PARTLY | Missing: the two smallest positive values of `x² + xy + y²` are 1 and 3. |
| 1.2.3 (4613) | √2 is not a length ratio of the hexagonal lattice | `HexColour.quad`, `quad_mod_three` | OPEN | `∀ x y : ℤ, x² + xy + y² ≠ 2` (2 is inert in ℤ[ω]); one `decide` after a bound, or `quad_mod_three`. |
| 1.2.2 (4601) | 360/108 is not an integer; pentagon diagonal/side = φ | Mathlib `Real.cos_pi_div_five`; used in Vendor/Dec12/Chirality.lean, Vendor/Nov03/GoldenDigamma.lean | PROVED | φ = 2cos(π/5) is Mathlib's. Diagonal/side = 2cos(π/5) follows by the law of sines. |
| 1.3.1 (4628) | only the triangle, square and hexagon tile the plane | — | OPEN | `n ≥ 3 → ((∃ k : ℕ, k·(n−2)·180 = 360·n) ↔ n ∈ {3,4,6})`, i.e. `(n−2) ∣ 2n`. |
| 1.3.2 (4645) | 5, 6, 7 triangles at a vertex give 300°/360°/420°; 5 + 6 + 7 = 18 = Z_A + Z_B | — | FIT | The arithmetic is true. The identification with Z_A + Z_B is numerology. |
| 1.3.3 (4653) | Gauss–Bonnet: total defect 720°, 60° per 5-vertex, so 12 vertices | — | OPEN | Descartes' theorem (total defect 4π for convex polyhedra) is not in Mathlib. The icosahedron count is arithmetic. |
| 1.4.1 (4669) | shells 1, 12, 42, 89; cumulative 1, 13, 55, 144 | `RH.ThesisCh9.fcc_shells` (Vendor/Whole/Dec30/ThesisCh9/Checks.lean) = [12,6,24,12,24,8,48,6,36,…] | PARTLY / WRONG | 1 + 12 + 42 = 55 holds on the FCC lattice with 42 = 6 + 24 + 12 (shells 2–4), read off `fcc_shells`. FCC cumulative counts are 1, 13, 19, 43, 55, 79, 87, 135, 141, 177, … and never 144. The 89 comes from Mackay's 92 minus a chosen 3. |
| 1.4.2 / 3.1.4 (4681, 8510) | F₁₀ + F₁₁ = F₁₂, 55 + 89 = 144 | Mathlib `Nat.fib_add_two` | PROVED | Fibonacci recurrence, by `decide`. |
| 1.4.3 (4707) | F_n = m² only for n ∈ {0, 1, 2, 12} (Ljunggren–Cohn) | `RH.FibSquares.fib_isSquare_iff`, `square_fib_values`, `square_closure` (Vendor/Whole/Dec30/FibSquares/FibSquares.lean) | PROVED | `square_closure`: for k ≥ 2, F_n = k² for some n iff k = 12. |
| 1.4.3 (4709) | k_d² = F_{k_d} only at d = 3 (kissing numbers 2, 6, 12, 24) | `square_closure` | PARTLY | 12 is forced by `square_closure`. Missing: the kissing numbers themselves (only `kissingNumber_twentyFour_le`, `kissingNumber 8` are in the tree); see the 3D kissing-number row. R12-30: in the family A_d only d = 3 closes (*check* to 60). |
| 1.4.3a (4728, 9142) | Binet with ψ = 2cos(4π/5) | Mathlib `Real.coe_fib_eq` | WRONG | 2cos(4π/5) = −φ. The correct value is ψ = 2cos(3π/5) = −1/φ (*check*). |
| 1.4.3a (4776) | 12π/5 = 4π + 2π/5, giving "12/5 = 2.4 pentagon rotations" | — | WRONG (slip) | 12π/5 = 2π + 2π/5; the end result e^{i2π/5} is right. |
| 1.4.3a (4784) | φ¹² + ψ¹² = L₁₂ = 322, φ¹² − ψ¹² = 144√5, so φ¹² = 161 + 72√5 | `RH.OpenEnd.pell` (Vendor/Whole/Dec30/OpenEnd/GoldenAngle.lean: 161² − 5·72² = 1, 2·72 = F₁₂) | PARTLY | Missing: `goldenRatio ^ 12 = 161 + 72 * √5` as a real identity (Mathlib gold lemmas). |
| 1.4.3a (4859) | K₁K₂K₃ = 2·6·12 = 144 = K₃²; not in 1D, 2D, 4D | — | FIT | Arithmetic; it presupposes the kissing numbers. |
| 1.4.3a (4871) | K_d² − 1: 3, 35 = 5·7, 143 = 11·13, 575 | `RH.TwinLink.twin_square`, `twin_product`, `shell_is_twin_square` (Vendor/Whole/Dec30/TwinLink/TwinSquare.lean) | PROVED | p(p + 2) + 1 = (p + 1)² in general; 143 is the twin link (R12-30). |
| 2.1.1 (4963) | "regular polygon diagonals give √(n² − 1)" | — | WRONG | For n = 2, 3, 5 this gives √3, √8, √24. The actual lengths are √2 (square), √3/2 (triangle height) and φ (pentagon). |
| 2.1.2 (4976) | Z_A = (√2)²(√3)²·2 = 12; Z_B = 6; Z_A/Z_B = 2 | `twelve_neighbours` (12, with 6 in the layer) | PROVED (counts) | The factorisations are numerology; the counts are proved. |
| 2.1.3 (5021) | 9/8 = (√3)⁴/(√2)⁶, "appears in 8+ sectors" | — | FIT | Arithmetic. R12-30: "named as a law in every sector and derived in none". |
| 2.1.4 (5064) | [111]·[110] = √(2/3), squared 2/3 | `color_time_cos_sq_two_thirds`, `color_pairwise_cos_half`, `color_sum_eq_two_time` (intake/raw/thesis_lean_framework/Framework/Substrate/SpinAxisTimeGeometry.lean); also cited in Vendor/Whole/Dec30/ThesisCh7/TopPair.lean | PROVED | — |
| 2.1.4 / 2.2.3B (5068, 5315) | Koide Q = 2/3 | `RH.FamilyCoupling.koide_of_contacts` (Vendor/Whole/Dec31/FamilyCoupling/Broken.lean) | PROVED (inputs named) | The two inputs are hypotheses: a² = 6/12 and \|μ\|² = 3/12. The phase stays a fit (R12-30 item 1). |
| 2.1.4 (5072, 5080) | 11/12 = (Z_A − 1)/Z_A; 13 = Z_A + 1 = 2² + 3² | Mathlib `Nat.fib_two_mul_add_one` form: F₃² + F₄² = F₇ | PROVED (arithmetic) / FIT (use) | The sector appearances are fits. |
| 2.1.5 / 3.1.9 (5100, 9774) | 2 + 3 = 5, 2² + 3² = 13, 2·3 + 1 = 7, C(5,2) = 10, 144 − 7 = 137 | — | FIT | All arithmetic true. Their physical roles are asserted. |
| 2.2.1 (5150) | FCC's 12 neighbours = 4 + 4 + 4 in the xy, xz, yz planes | `ColourStack.steps` (the 6 + 3 + 3 split along [111]) | OPEN | `(steps.filter (x k = 0)).card = 4` for each k, by `decide`. Same lattice as `twelve_neighbours`. |
| 2.2.1 (5148) | packing density π/(3√2) is the maximum (Hales) | Vendor/Whole/Dec24/PackingJoins (8 and 24 only) | OPEN | Kepler–Hales is Flyspeck in HOL Light, not Lean. |
| 2.2.2 / 3.1.11 (5166, 10070) | 3D kissing number = 12 ("Odlyzko–Sloane 1998"); "FCC unique densest" | `SpherePacking.kissingNumber` (used in Vendor/Whole/Dec24/PackingJoins/LeechCertificate.lean) | OPEN / WRONG | The 3D kissing number is Schütte–van der Waerden 1953, not Odlyzko–Sloane 1998. FCC is not the unique densest packing: HCP and every Barlow stacking reach π/√18, as §2.2.1 itself says. Target: `SpherePacking.kissingNumber 3 = 12`. |
| 2.2.2 (5177) / 3.1.4 L3.2 (8525) | α⁻¹ = 144 − 7 = 137 "= 137.036" | `RH.OpenEnd.golden_angle_floor`: ⌊360/φ²⌋ = 137 = F₁₂ − 7 (GoldenAngle.lean) | FIT (α, speculative) | The count 137 = F₁₂ − 7 is proved. Its identification with α⁻¹ is a fit. |
| 2.2.2 / 3.1.9 (5183, 9798) | sin²θ_W = 3/13 = 0.2308 | — | FIT | 0.19% from 0.23122. |
| 2.2.2 / 3.1.7.2 (5186, 9388) | m_c = 12 m_μ = 1267.9 MeV | — | FIT | R12-30: 1273.0 ± 4.6 MeV, so about 1σ off. |
| 2.2.3 (5216) / 2.9.1 (7000) | Z_B/Z_A = 1/2 "is" the critical line, s = 1/2, Thomson F(90°) = 1/2 | `RH.riemann_hypothesis` (another road); `RH.OpenEnd.golden_angle_sub` | WRONG (as derivation) | R12-30: the link from that ½ to the critical line is missing. Thomson (1 + cos²θ)/2 = 1/2 at 90° is true. |
| 2.2.3 (5219) | 360°/φ² = α⁻¹ + 1/2 = 137.5° | `RH.OpenEnd.golden_angle_sub`: 360/φ² − 275/2 = (5/2)φ⁻¹²; `golden_angle_bounds` | PROVED (correct value) / WRONG (as written) | The golden angle is 137.5078…, not 137.5. |
| 2.2.3 (5229, 5238) | BMW 5/144 = (Z_B − 1)/Z_A²; a = 2ℓ_Pφ⁸⁹ = 0.129 fm | — | FIT | R12-30: a = 0.12866 fm. |
| 2.2.3A (5250) | two adjacent FCC sites: 12 = 1 (partner) + 4 (shared) + 7 (own) | `ColourStack.steps` | OPEN | `x ∈ steps → (steps.filter (fun y => y − x ∈ steps)).card = 4`, by `decide`. R12-30: true on the crystal (*check*). |
| 2.2.3A (5268) | pitch p = 7/144, θ = 7π/72 = 17.5°; α = p/(7(1 − p)) = 1/137 | — | FIT / WRONG | The algebra is right. "7π/72 is 7 × half the pentagon step" is wrong: π/72 = 2.5°, and half the 72° step is 36°. |
| 2.2.3B (5298, 5314) | 3/2 = 12/8; muon (3/2)·138·(1 − α/7) = 206.78 | — | FIT | 206.784 against 206.768 (*check*). |
| 2.2.3B (5316) | proton = 6π⁵ | `RH.ThesisCh7.proton_backbone`: σ₃·q′ = 1836 (Vendor/Whole/Dec31/ThesisCh7/Backbones.lean) | FIT | 6π⁵ = 1836.118 (*check*). |
| 2.2.4 (5339) | at most 3 mutually perpendicular directions in ℝ³ | Mathlib: an orthonormal family is linearly independent, so card ≤ finrank = 3 | PROVED (Mathlib) | "Forces 3 colours" is physics, not a theorem. |
| 2.2.4 (5368) | Z_A = 4F₄, Z_B = 2F₄, 7 = 2F₄ + 1, 17 = 6F₄ − 1 | — | FIT | Arithmetic. |
| 2.3.2 (5433) | extremal Kerr J = GM²/c; at M = M_P, J = ℏ | `RH.TurnHand.node_mass` (hypothesis M·M = 1), `node_rate` (Vendor/Whole/Dec30/MassRule/TurnHand.lean) | PROVED (geometric units) | — |
| 2.3.2 (5445) | extremal means T_H = 0 | `surface_gravity_extremal`: r₊ = r₋ → κ = 0 (Vendor/Nov22/ErgoTemp.lean) | PROVED | — |
| 2.3.3 (5458) | a = GM/c² = ℓ_P; r₊ = a; equatorial ergosphere at 2a, polar at a | `ergo_sq_eq_vendored` (ErgoTemp.lean, prime holes) | OPEN | r_E(θ) = M + √(M² − a²cos²θ): 2M at the equator, M at the pole when a = M. |
| 2.3.3 (5515) | a_QCD/ℓ_P = 8.1·10¹⁸ gives n = 90.5 "≈ 89" | — | FIT | Self-inconsistent: n is 89.06 only with the factor 2ℓ_P. |
| 2.3.4 (5532) | ladder 0 → 13 → 55 → 89 → 107, jumps 13 = 1 + Z_A, 42 = 7·Z_B, 34 = F₉, 18 = Z_A + Z_B | `RH.GoldenLadder.ladder_length` (odd rungs) | FIT | R12-30: nothing fixes the number of golden steps; 107 stays an input. |
| 2.3.5 (5602) | "21 computational proofs", GNN 143/428/429/857, γ = 1.18, 5.27c, 29/8 null, 118° ghost | — | FIT (simulation) | R12-30: a run is not a proof. App. Q/R contradict App. H. |
| 2.3.6 / 3.1.7.1b (5728, 9155) | ψ(t + dt) = (1/12)Σψ(x_j)e^{iφ_j}; Σ_nbrs ψ = 12ψ + a²∇²ψ + O(a⁴), giving Schrödinger | `RH.TurnCost.pow_tendsto_exp`, `many_steps`, `sum_over_paths` (Vendor/Whole/Dec30/MassRule/TurnCost.lean); **`RH.SchrodingerJoin.twelve`, `hop_near`, `lattice_follows`, `hop_to_schrodinger`** (Jan01/SchrodingerJoin, join 819) | PROVED (the limit, with the rate `i` in front of the hop) | True for FCC with a = cube edge. Averaging over neighbours with no `i` is a diffusion. The phase e^{±iπ/5} on 12 neighbours is inconsistent with the pentagon. |
| 2.3.7 (5756) | Type I (W = 0) E = ℏω; Type II (W ≠ 0) E = mc² | `RH.MassRule.light_iff`, `one_colour_is_light` | PARTLY | On the tree's crystal, light is one colour repeated. |
| 2.3.8 (5784) | absorbing a photon at extremality needs L = 2GME/c³ | — | OPEN | The derivative of J = GM²/c: dJ/dM = 2GM/c. One line. |
| 2.3.8 (5803) | Ω_H = c³/(2GM) = c/ℓ_P at M_P | `RH.TurnHand.node_rate`: Ω_H = 1/(2M) | PROVED / WRONG | At M_P it is c/(2ℓ_P), not c/ℓ_P. R12-30: "twice too big". |
| 2.3.9 (5948) | pair production: windings +1 + (−1) = 0; threshold 2m_e | `ShrinkingPair.LightPays.light_pays_iff`, `PairMaking.backward_is_anti` | the energy and the two directions of time PROVED (joins 944, 982); the cells a reading | the exact threshold at a nucleus of mass M is `2m + 2m²/M` |
| 2.3.9 (5990) | annihilation 428 + 428 → 2 × 429 | — | WRONG | 856 ≠ 858. |
| 2.3.9 (6012) | electron shell distribution [1, 54, 194, 179] | — | FIT | It sums to 428; nothing derives it. |
| 2.4.1a (6060) | pc/E = sin θ_v, mc²/E = cos θ_v; E² = p²c² + m²c⁴; γ = sec θ_v | `RH.MassRule.energy_momentum`: 3·interval = 4(height² − Nhex) | PROVED (on the crystal) | — |
| 2.4.1a (6098) | massless when "n = 3 × integer" | `RH.MassRule.colourless_iff` (3 ∣ n) | PARTLY | Conflicts with the 72°-step closure, which is 5 ∣ n (`golden_divides_iff`). |
| 2.4.2 (6130) | ΔS = 2h, T = 8πt_P, ΔE = ℏ/(2t_P) | — | FIT | Arithmetic right. R12-30: "puts its period in by hand". |
| 2.4.2 (6177) | κ = 137/144 boundary reduction of ℏ | — | FIT (α, speculative) | — |
| 2.4.3 (6228) | c = a·ω₀ is the maximum group velocity | — | WRONG (factor) | For ω = ω_max\|sin(ka/2)\| the maximum is aω_max/2. |
| 2.4.4 (6279) | G = (ℏc/m_e²)φ⁻²¹⁴[1 + (4 + φ)/144]⁻², to 0.02% | — | FIT | R12-30: 0.020%, nine times G's error. |
| 2.4.4 (6283) | 107 = 2F₁₀ − F₄ | — | FIT | Arithmetic. |
| 2.4.4 / 2.7.2 (6302, 6671) | α_G = Gm_e²/ℏc = (m_e/M_P)² = φ⁻²¹⁴ | — | WRONG | φ⁻²¹⁴ = 1.891·10⁻⁴⁵ against 1.752·10⁻⁴⁵, 8% apart (R12-30, *check*). |
| 2.5.1–2.5.3 (6316) | all nodes spin alike, and that is time's arrow, 3 + 1 and causality | `RH.TurnHand.crystal_is_fair`, `crystal_no_mass`, `every_turn` | WRONG (as derived) | R12-30: the common turn is put in; stacking alone gives no hand. |
| 2.5.4 (6399) | CPT: C·P·T = identity on the lattice | — | OPEN (ill-posed) | State it as commuting involutions on lattice configurations whose product is a symmetry. |
| 2.5.7 (6490) | e^{−iHt} = cos(Ht) − i sin(Ht); muon phase φ^{144/13} ≈ 206.5 | Mathlib `Complex.exp_mul_I` | PROVED / FIT | φ^{144/13} = 206.51 against 206.77 (*check*). |
| 2.5.8 (6534) | contact rate ∝ √(1 − v²/c²) | — | FIT | — |
| 2.6.1 (6598) | Mackay 147 − F₄ = 144; triangles 1-1-√2, 1-√3-2, 1-2-√5 | — | FIT | Mackay 147 = 1 + 12 + 42 + 92 is true. The 3 is chosen. |
| 2.7.3 (6691) | two photon polarisations from Z_A/Z_B = 2 | — | WRONG (reason) | 2 = 3 − 1 transverse directions in 3D. |
| 2.7.4 / 2.8.3 (6705, 6917) | α_s/α = 28/√3 = 16.17 | — | FIT (α) | R12-30: α at zero momentum against α_s at M_Z; at M_Z the ratio is 15.1. |
| 2.7.5 / 3.2.3 (6722, 10314) | 2² + (√5)² = 3²; "gravity factor 2/9" | — | FIT | The Pythagorean identity is arithmetic. |
| 2.8.3 (6944) | from α/α_G: n = 206, then "214 = 2·107" | — | WRONG | log_φ(α/α_G) = 203.9 (*check*). 214 does not follow from it. |
| 2.9.2 (7028) | LCM(4, 6) = 12; a 4-fold and a 6-fold symmetry cannot combine | `RH.ThesisCh9.crystallographic_restriction` (Vendor/Whole/Dec30/ThesisCh9/Tiling.lean) | PARTLY | Missing: a lattice with both a 90° and a 60° rotation has a 30° rotation, of order 12, which is forbidden. A corollary of the same theorem. |
| 2.9.3 (7084) | Navier–Stokes regularity from 7/144 blocking | — | WRONG (asserted) | R12-30 (Ch. 18): the bound is asserted. |
| 2.9.3 (7093) | Riemann zeros at ½ as the bulk–interface balance | `RH.riemann_hypothesis` | PROVED (RH) / WRONG (this reason) | — |
| 2.9.5 (7150) | k₅ = 40, F₄₀ = 102,334,155; 4D mismatch is 80× | — | FIT | The arithmetic is true. k₅ = 40 is not proved (only 40 ≤ k₅ ≤ 44); k₄ = 24 is Musin's. |
| 2.9.6 (7256) | S = A/4ℓ_P² because the hole "is 2D" | — | FIT | — |
| 2.9.6 (7320) | T_H ~ ℏc/a ~ 1.5 GeV for r_s ~ a | `ErgoTemp.surface_gravity_*` | WRONG | T_H = ℏc/(4πr_s) = 122 MeV at r_s = a (*check*). |
| 2.9.7 (7383) | Planck density c⁵/(ℏG²) ≈ 5·10⁹⁶ kg/m³ | — | FIT | Correct number. |
| 2.9.7 (7443) | the 2 in r_s = 2GM/c² is Z_A/Z_B | — | WRONG (reason) | — |
| 2.9.7 (7523) | minimum black hole r_s = a = 0.129 fm gives M ≈ 10⁻⁷ kg, the Planck mass | — | WRONG | r_s c²/(2G) = 8.7·10¹⁰ kg (*check*). |
| 2.9.8b (7565) | j^μ = i(ψ*∂ψ − ψ∂ψ*) = 2 Im(ψ*∂ψ) | — | WRONG (sign) | It equals −2 Im(ψ*∂ψ). |
| 2.9.8d / 2.9.8g (7612) | e^{2πin} = 1 iff n ∈ ℤ: phase closes, so massless | `RH.Snap.dirac_snap`, `snapCoeff_mem_iff`, `snapCoeff_int` (Vendor/Whole/Jan01/Snap/Snap.lean) | PROVED | — |
| 2.9.8e (7636) | mψ̄ψ → mψ̄e^{2iαγ⁵}ψ under a chiral rotation | — | OPEN | Standard Clifford algebra (γ⁵ anticommutes with γ⁰); no Clifford setup in the tree. |
| 2.9.8f (7650) | colour R + G + B ≡ 0 (mod 3) | `RH.MassRule.colourless_iff`, `colour_path` | PROVED | — |
| Higgs (7716) | 428·(2π/143) = 5.986π; deficit 2.5°; y_f = 1/143 ≈ αφ⁻² | — | WRONG | The deficit is 2.517° (right). But 1/143 = 0.00699 while αφ⁻² = 0.00279. |
| Higgs (7738) | v = m_eφ²⁷ with φ²⁷ = 442,920, v = 226 GeV; n = 27.17 | `RH.GoldenLadder` rung 27, L₂₇ = 439204 (Vendor/Whole/Dec30/GoldenLadder/OddRungs.lean) | WRONG (value) / FIT | φ²⁷ = 439204.000002, giving m_eφ²⁷ = 224.4 GeV. R12-30: n = 27.19. |
| Higgs (7761) | T_EW ≈ (2/3)v | — | FIT | — |
| 3.0 (7814) | 2 spins × 3 colours = 6 = Z_B | — | FIT | — |
| 3.0.7 (7918) / 3.0.9 (8262) | photon 143 + 143 + 143, W = 0, propagates; electron 142 + 143 + 143 = [285,285,286] = 285[111] + [0,0,1] | `RH.MassRule.rgb_eq` (rgb r g b = [r+g, r+b, g+b]), `balanced_is_rest`, `one_short`, `one_colour_is_light`; `RH.TurnCost.closes_iff`, `mass_of_phase`; `photon_closure_vendored` | PROVED (vectors) / WRONG (roles) | On the tree's own crystal, rgb 143 143 143 is a body at rest (interval 245388) and light is one colour repeated (R12-30). |
| 3.0.7 (7958) | π₁(SO(3)) = ℤ₂; ψ(360°) = −1, ψ(720°) = +1 | `full_twist_to_SL2` (Δ² ↦ −1), `full_twist_ne_one` (Vendor/Whole/Dec31/ThesisCh4/SmallClosures.lean) | PROVED (2027-01-02) | `RH.DiracBelt.two_loops` (`π₁(SO(3))` has two elements), `belt_iff`, `cover_eq_one_iff` (the kernel), `lift_end` (the sign); the braid's sign as before. Join 1112. The tethers of the electron stay a reading. |
| 3.0.8 (8019) | measurement = snapping to integer winding | `RH.Snap.snap_idem_iff`, `snap_of_int`, `snap_blurs`, `dirac_snap` (Snap.lean) | PROVED | — |
| 3.0.8 (8063) | the outcome has probability \|α\|² (Born rule) | `RH.Snap.snap_diag` (the snap keeps the diagonal) | PARTLY | The weights \|α\|² are kept. The choice of one outcome with those odds is not in the statement. |
| 3.0.8 (8077) | Berry phase π in the hexagonal lattice; ν = −1 for σ < ½, ν = 0 for σ > ½ | — | OPEN / FIT | The graphene Dirac-point Berry phase π is a valid target. The σ sectors are speculation. |
| 3.0.8 (8112) | decoherence rate ∝ 1/\|Δν\| "so larger Δν decoheres faster"; error threshold ~1/137 | — | WRONG / FIT | Self-contradictory: 1/\|Δν\| means slower. |
| 3.0.9 (8130) | pentagon A = T + T†: eigenvalues 2, φ − 1, −φ | `RH.OpenEnd.plain_det`, `plain_spectrum`, `twisted_det`, `twisted_spectrum` (Vendor/Whole/Dec30/OpenEnd/Pentagon.lean) | PROVED | — |
| 3.0.9 (8161) | H = −ln\|T\| gives m_n = m_e\|λ\|ⁿ = φⁿ | `twisted_spectrum` (φ, 1 − φ, −2) | WRONG / PARTLY | \|T_k\| = 1, so −ln\|T\| = 0. φⁿ is the n-th power of the twisted hop's top eigenvalue (R12-30 item 2). |
| 3.0.9 (8183) | stable n = 0, 11, 17; Δn = 11, 6 | — | WRONG (internal) | Contradicts 144/13 and 305/18 used elsewhere. |
| 3.0.8b (8196) | real fields make the interaction matrix rank exactly n/2; C_eff ≈ 0.65C | — | WRONG | False in general (the identity form has full rank). 0.65 is a fit. |
| 3.1 (8397) | the FCC Voronoi cell is the rhombic dodecahedron, 12 faces | `RH.ThesisCh5…voronoi_genus` (14 vertices = genus of X₀(167)) (Vendor/Whole/Dec31/ThesisCh5/Quick.lean); ThesisCh8/Closures.lean | PARTLY | Missing: its 12 faces are the 12 bisectors of `steps`. |
| 3.1.2 (8459) | angles 35.26° = arccos√(2/3), 70.53°, 109.47° | `color_time_cos_sq_two_thirds` | PROVED (cos²) | — |
| 3.1.3 (8471) | shell 3: 92 − 3 = 89, one blocked mode per colour | — | FIT | The 3 is chosen (Mackay shell 3 is 92). |
| 3.1.4 / 3.2.4 (8530, 10378) | 137 modes inside R < 2.9a, 7 at R ≈ 3a, 144 in all | `RH.ThesisCh9.fcc_shells` | WRONG | No FCC ball about a site holds 137 or 144 points. Cumulative counts: 1, 13, 19, 43, 55, 79, 87, 135, 141, 177, … |
| 3.1.5 (8585) | 89 = 144/φ = F₁₂/φ | `RH.OpenEnd.fib_add_two_phi`, `fib_div_phi_sq` (GoldenAngle.lean) | WRONG / PARTLY | 144/φ = 88.9969 = 89 − φ⁻¹². Lean target: `(Nat.fib 12 : ℝ)/φ = Nat.fib 11 − φ⁻¹²`. |
| 3.1.5 / 3.1.7.4 (8597, 9353) | muon B² − B − k = 169 − 13 − 12 = 144; tau 324 − 18 − 1 = 305 | `RH.ThesisCh7` Backbones.lean (line 354: 144/13, 305/18 rationals) | FIT | R12-30: μ, τ to 0.13% and 0.01%. |
| 3.1.6 (8669) | gcd(5, 3) = 1, so 89 cannot split equally into 3 colours; ΔC ≈ 14.5 = 144/10 | — | FIT | 89 ≡ 2 (mod 3) is trivial. 14.5 is numerology. |
| 3.1.6 (8768) | matter transmission peaks at the 118° ghost angle; antimatter at 298° | — | FIT (simulation) | R12-30 (Ch. 16): the two proofs disagree on the layer ratio. |
| 3.1.6.1 (8842) | δ_CP = π/φ² = 68.8° | — | FIT | 68.754° (*check*). |
| 3.1.6.1 (8864) | phase per cell 2π/143; total 6π ≡ 0; 428 gives 5.986π | `RH.TurnCost.closes_iff`, `SmallClosures.lcm_429` | PROVED (arithmetic) | — |
| 3.1.6.1 (8944) | maximum photon energy 429·137 nodes ⇒ 561 TeV | — | WRONG (empirical) | The arithmetic is right (9.54 GeV × 58773). Photons above 1 PeV have been observed. R12-30 §4.3.6 makes the same objection at TeV energies. |
| 3.1.6.1 (8977) | v_g/c = cos(π/N); Δλ/λ = 1/N | — | FIT | — |
| 3.1.7.1 (9046) | φ^{1/B} − 1 ≈ 5α ("the bridge") | — | WRONG / FIT (α) | 0.0377 against 0.0365 at B = 13; 0.0271 at B = 18, which misses by 26%. |
| 3.1.7.1a (9120) | "each factor φ is a rotation by 72°"; phase table 797.5°, 1220°, 7704° | `RH.InversionPath.golden_root_pow`, `golden_divides_iff` (Vendor/Whole/Dec24/InversionPath/Degree25.lean) | PARTLY / WRONG | φ = 2cos(36°), not 72°. With 72° steps the phase closes iff 5 ∣ n, not for every integer n. |
| 3.1.7.2 (9244) | quarks: u = m_eφ³, d = (4/3)m_eφ⁴, s = m_μφ^{−1/4}, c = 12m_μ, b = m_μφ^{23/3}(1 − 2/144), t = m_Hφ^{2/3} | — | FIT | R12-30: u, s, t inside their errors; c about 1σ, b about 2σ; three rival d formulas. |
| 3.1.7.2 (9281) | quark ratios s/u, b/d, b/s, t/d, t/c ≈ φ^{8,14,8,22,10} | — | FIT | — |
| 3.1.7.2 / 3.1.7.5 (9294) | sterile ν at φ⁻⁹m_e = 6.72 keV | — | FIT | — |
| 3.1.7.2 (9304) | m(ν_τ)/m(ν_μ) ≈ φ⁴; θ₂₃ = 45°, θ₁₂ = 36° | — | FIT | — |
| 3.1.7.3 (9317) | α_s(M_Z) = α·28/√3 = 0.1179; α_W/α ≈ φ³ | — | FIT (α) | See the §2.7.4 row. |
| 3.1.7.4 (9367) | KAM: 144/13 = [11; 13], 305/18 = [16; 1, 16, 1], "stable orbits" | — | WRONG | 305/18 = [16; 1, 17]. Rational ratios are the resonant, unstable ones in KAM. |
| 3.1.7.5 (9412) | resonances at m_eφⁿ: 0.827, 1.338, 2.165, 5.665, 24.00 MeV | — | FIT | Arithmetic right. |
| 3.1.7.5 (9436) | B = 21: n = 419/21, 7.55 GeV; B = 26: n = 649/26, 84 GeV ≈ W | — | FIT | — |
| 3.1.7.6 (9466) | seesaw: m_ν ~ m_τ²/(φ²³m_e) ~ 100 meV | — | WRONG | (1.777 GeV)²/32.74 GeV = 96 MeV, nine orders of magnitude off (*check*). |
| 3.1.7.7 (9492) | P < 10⁻¹⁶ combined | — | FIT | Not mathematics. |
| 3.1.8 (9627) | P_open = (1/137)\|ΔΦ/Φ_c\|²; e = √(4πα); g_s = √(4π/12); g_W = √(4π/6) | — | FIT | α_s ~ 1/12 = 0.083 against 0.118. |
| 3.1.8 (9716) | 29/8 = L₇/F₆ ≈ φ + 2 | `RH.FibSquares.lz_nat` (Lucas) | PROVED (arithmetic) / FIT | R12-30: 29/8 ≈ 2 + φ is two rungs side by side. |
| 3.1.9A (9893) | N(F_k/2π) ≈ F_{k−7}: 1, 3, 6, 13, 21 | — | WRONG | N(22.92) = 2, N(37.09) = 5, N(97.10) = 28 (R12-30). N(T) ~ (T/2π)log T, so the two counts part. Target: this ratio tends to ∞, from Riemann–von Mangoldt. |
| 3.1.9A (9911) | β₀ = 11 = 12 − 1 = 18 − 7 = 8 + 3; QCD β₀ = 11 − (2/3)n_f | — | FIT | The arithmetic is true. 11 − (2/3)n_f is standard one-loop QCD and is not in Lean. |
| 3.1.9A (9930) | 429 = F₄·(Z_A − 1)(Z_A + 1) = 3·11·13 | `RH.ThesisCh4.lcm_429` (SmallClosures.lean); `Thermo47.photon_closure` (Theorems/Thm_Thermo47_photon_closure.lean) | PROVED | — |
| 3.1.10 (10009) | [111]·([110] × [101]) ≠ 0, giving chirality | `RH.FamilyCoupling.vol_cross` (Broken.lean) | OPEN (trivial) | The value is −1; [110] × [101] = [1, −1, −1] (R12-30). One `decide`. |
| 3.1.10 (10026) | 35.26° "separates gravity from EM"; spin 2 from rank-2 shear | — | FIT | — |
| 3.1.10 (10044) | α_G = (m/M_P)²: the hierarchy is "solved" | — | FIT | — |
| 3.1.11 (10134) | d = 2 gives 36 − 7 = 29, d = 4 gives 576 − 7 = 569 | — | FIT (α) | Arithmetic. |
| 3.1.12 (10160, 10180) | 9/8 hex↔cubic impedance; √(2/3) time↔space projection | `color_time_cos_sq_two_thirds` | PROVED (2/3) / FIT (9/8) | — |
| 3.2.1 (10246) | sin²θ₁₂ = 4/13 only for J₁₃; tetrahedron 3/4, J₁₂ 4/5, square bipyramid 4/8 | — | WRONG / FIT | No one rule sends 4, 5, 6, 7 vertices to the denominators 4, 5, 8, 13. |
| 3.2.2 (10281) | 13 = Z_A + 1 = 2² + 3² = F₃² + F₄² = F₇ = (√2)⁴ + (√3)⁴ | Mathlib `Nat.fib_two_mul_add_one` | PROVED (arithmetic) | — |
| 3.2.2 (10301) | 13 in v, Ω_Λ = 13/19, m_p = (13/3)Λ_QCD | — | FIT | — |
| 3.2.3 (10322) | F₃² + F₅ = F₄²; √5 = φ + 1/φ = 2φ − 1; 3 = φ² + φ⁻² | Mathlib `gold_sub_goldConj`; `RH.FibSquares.lz_nat` (L₂ = 3) | PROVED (Mathlib / arithmetic) | — |
| 3.2.4 (10366) | 137 × (1/137 rad) = 1 rad ≈ 57.3° ≈ 60° | — | WRONG | 57.3° ≠ 60°. |
| 3.2.4 (10408) | gravity/EM ~ 7/137 ~ 5% | — | WRONG | The real ratio is ~10⁻³⁶. |
| 3.2.4 (10428) | 7 = 2F₄ + 1 = Z_A − Z_B + 1 = 1 + 6 | — | FIT | Arithmetic. |
| 3.2.5 (10471) | correction family 137/144, 11/12, 13/12, 5/144, 2/144 as "α's children" | — | FIT (α) | R12-30: the vacuum corrections to α are a fit (5 sums hit CODATA 2022 within 10⁻¹¹ from the same menu). |

**What to prove next, and which existing Lean each joins:**
1. **FCC neighbour counts**, one file by `decide` on `RH.ColourStack.steps`: the 4 + 4 + 4 plane split (§2.2.1); 1 + 4 + 7 for an adjacent pair (§2.2.3A); the 3 ± pairs of the layer (§1.1.2); the isotropic second moment `∑ x_i x_j = 8δ_ij`, which is the a²∇² term of §2.3.6 and joins `RH.TurnCost.pow_tendsto_exp` / `many_steps` into lattice → Schrödinger.
2. **The FCC ball never holds 137 or 144 points**, from `RH.ThesisCh9.fcc_shells`: cumulative counts 1, 13, 19, 43, 55, …. This settles §3.1.4/§3.2.4 ("137 interior + 7 at R = 3a") against the chain, and gives 55 = 1 + 12 + 42 with 42 = 6 + 24 + 12.
3. **Golden near-identities with exact remainders**, next to `RH.OpenEnd.golden_angle_sub`: φ¹² = 161 + 72√5 (beside `pell`), 144/φ = 89 − φ⁻¹² (§3.1.5), ψ = 2cos(3π/5) (fixing §1.4.3a), and v-rung φ²⁷ = L₂₇ + φ⁻²⁷ (beside the `OddRungs` rung 27).
4. **No lattice has both 4-fold and 6-fold symmetry**, as a corollary of `RH.ThesisCh9.crystallographic_restriction` (§2.9.2). Also `∀ x y, x² + xy + y² ≠ 2` on `HexColour.quad` (§1.2.3, "√2 is not native").
5. **Measurement, continued from `RH.Snap`:** a Born-weight statement on top of `snap_diag` (the snapped state is the mixture Σ ρᵢᵢ |i⟩⟨i|). Also the spinor sign as ker(SU(2) → SO(3)) = {±1}, joined to `SmallClosures.full_twist_to_SL2`; together these give §3.0.7–3.0.8 in full.
6. **Kerr details** beside `RH.TurnHand.node_rate` and `ErgoTemp.surface_gravity_extremal`: the ergosphere radii 2M at the equator and M at the pole at a = M, and dJ/dM = 2M. These correct §2.3.8's factor 2 in Lean.


### Part 3

I read `docs/DERIVATION_CHAIN_CLEAN.md` lines 10527–17833 (§3.3 to §6.5.6) in full, and `dag/plans/2026-12-30_derivation_chain_reading.md`, whose verdicts I cite as "reading". The table has 96 items. Numbers marked *check* I computed in plain Python this session; they are not Lean. I wrote no Lean and edited no file. All α (fine-structure) rows are speculative.

| § (line) | the chain's claim (exact formula/words) | tree Lean (names, files) | status | what to prove / note |
|---|---|---|---|---|
| §3.3.1 (10537) | `[111] = (1,1,1)/√3` is TIME; on-axis light is massless | `RH.MassRule.balanced_is_rest`, `one_colour_is_light` (Vendor/Whole/Dec30/MassRule/MassRule.lean) | WRONG | Reading: on the chain's own crystal, 143+143+143 (pure [111]) has interval 245388, so it is a body at rest. One colour repeated has interval 0, so it is light. The chain has photon and mass the wrong way round. |
| §3.3.2 (10610–10636) | each cell adds `2π/143`; 429 cells → 6π ≡ 0 closes; 428 → 5.986π, deficit 2.5° | `Thermo47.photon_closure_vendored`, `phase_cycle_vendored`, `electron_short_vendored` (Vendor/Oct31/ThermoCore.lean); `RH.TurnCost.closes_iff` | PARTLY | The arithmetic is proved. "Mass = the round that does not close" is `closes_iff`/`mass_of_phase`. The reading of 429 as light is reversed (row above). |
| §3.3.2 (10613) | `143 = (Z_A−1)(Z_A+1) = Z_A²−1`, 11 and 13 prime | `RH.RootTriangle.phase_closure`, `twins_round_twelve`, `silent_above_five` (Dec31/RootTriangle/ChainTwins.lean) | PROVED | Join 668: 13 is the last silent level and 11 is the first wave. |
| §3.3.2A (10668) | `n² = (n−1)(n+1)+1`, `144 = 143+1` | — | OPEN | `∀ n : ℤ, n^2 = (n-1)*(n+1) + 1` (ring). It is a definition, not physics. |
| §3.3.2A (10710–10718) | `11 = 7+4`, `13 = 7+6`, `lcm(4,6) = 12` | — | FIT | True arithmetic (decide); the readings are numerology. |
| §3.3.2A (10743) | `429 = F₄·β₀·F₇ = 3·11·13` | `photon_closure_vendored` | PROVED (arith.) | "β₀ = 11 = Z_A−1" is numerology: QCD's β₀ = 11N/3 at N = 3. |
| §3.3.3 (10773) | `m² ∝ sin²θ`, θ = angle from [111] | `RH.MassRule.energy_momentum` (`3·interval = 4(h² − N_hex(plane))`); `RH.TurnCost.mass_of_phase` (splitting `= √3 m sin(Φ/3)`) | WRONG as stated | On the tree's crystal the interval is height² minus the in-plane norm, so [111] is timelike. The Lean statement that exists is mass ∝ sin of the turning phase (`mass_of_phase`), not of the angle to [111]. |
| §3.3.3 (10783) | escape probability per bounce `α = 1/137` | — | FIT | Speculative α. |
| §3.3.4 (10810–10825) | `ω_n = ω₀/φⁿ`; shells 7, 8, 9 = 0.034442, 0.021286, 0.013156; "ratios = φ exactly" | `RH.GoldenLadder.ladder_length` (Dec30/GoldenLadder/Lengths.lean) | FIT | The values are true (*check*), but the ratio is φ because the rule was put in. |
| §3.3.4 (10853) | `n = (B²−B−k)/B`: B=13, k=12 → 144/13; B=18, k=1 → 305/18 | `RH.ThesisCh7` Backbones line 354 uses 144/13, 305/18 | FIT | Arithmetic true. Reading: μ to 0.13%, τ to 0.01%; B and k are inputs. |
| §3.3.5 (10871) | `dN/dt = Γ N^{2/3}`, t_form ≈ 2·10⁻¹⁶ s for 428 | — | OPEN | ODE: `N(t) = (1 + Γt/3)³` solves it with N(0)=1, so t(428) = 3(428^{1/3}−1)/Γ = 1.96·10⁻¹⁶ s at Γ = 10¹⁷ (*check*, correct). |
| §3.3.5 (10891) | `G(p) = i/(p²−m²+iε)` from decay `exp(−\|x\|/λ)` | — | WRONG as stated / OPEN | In 3D, 1/(p²+m²) is the transform of the Yukawa `e^{−mr}/(4πr)`. Bare `e^{−mr}` gives `8πm/(p²+m²)²`. State the Yukawa transform. |
| §3.3.5 (10903) | QED loops ↔ shells 2, 3–5, 7 | thesis_final §9.5.2 withdrew the table | WRONG | Reading: the loop–shell map is a change of base, `log₁₂(π/α) = 2.44`. |
| §3.4 (10934) | photon 429 = 143·3 massless; electron 428 = 142+143+143 | `RH.MassRule.balanced_is_rest`, `one_short`, `one_colour_is_light` | WRONG | Same reversal: 142+143+143 moves and has a colour, but 143·3 is at rest. |
| §3.4.1 (10956) | `7+8+9 = 24 = 2Z_A` colour closure | — | FIT | Arithmetic true. |
| §3.4.1 (10981) | `J[7,8] = 7.31e-8`, `J[8,9] = 1.05e-9` | — | FIT | Simulation output. |
| §3.4.2 (10994–11000) | face diagonals "mutually perpendicular"; `[110]·[101] = 1/2 → 60°` | `color_pairwise_cos_half` (intake/raw/thesis_lean_framework/Framework/Substrate/SpinAxisTimeGeometry.lean); `RH.ThesisCh8.Cell` | PROVED (60°); WRONG ("perpendicular") | The chain contradicts itself in adjacent lines: the diagonals are at 60°, not 90°. |
| §3.4.3 (11019) | at most d mutually perpendicular directions in ℝ^d, so 3 colours | Mathlib `Orthonormal.linearIndependent` + `LinearIndependent.fintype_card_le_finrank`; `RH.FibSquares.square_closure` | PROVED | The "why three" that the tree proves is `square_closure` (k² = F(n) only at k = 12) and the three waves of `RH.TurnCost.wave_step`. |
| §3.4.4 (11046–11061) | `[111]·[110] = √(2/3)`, squared 2/3 | `RH.ThesisCh8.two_thirds` (Dec31/ThesisCh8/Cell.lean); `RH.ThesisCh7.colour_time_two_thirds` (Dec30/ThesisCh7/TopPair.lean); `color_time_cos_sq_two_thirds` (intake) | PROVED | |
| §3.4.4 (11063–11072) | one 2/3 in Koide, Møller, β₀, meson binding, top; "P < 10⁻⁸" | `RH.FamilyCoupling.koide_of_contacts` | FIT | Only Koide has a road, through the contacts and two named inputs (reading item 1). |
| §3.4.4 (11076) | `2/3 = 8/12` (8 of 12 channels cross planes) | `RH.ColourStack.twelve_neighbours` (6 in layer, 3 up, 3 down) | PARTLY | In the tree, 6 of the 12 contacts share the layer's colour; the 2/3 comes out as 12/(3·6) in `koide_of_contacts`. |
| §3.4.5 (11106) | `[110]+[101]+[011] = (2,2,2) ∝ [111]` | `color_sum_eq_two_time` (intake); `RH.ColourStack.baryon_steps`, `up_states` | PROVED | |
| §3.4.5 (11095) | isolated quark has E → ∞; three colours give finite energy | `RH.ColourStack.confinement` (bounded fault ⇔ total colour 0), `closes_neutral`, `three_down_close`, `two_down_open` | PROVED | In the stacking model. |
| §3.4.5 (11119) | colour imbalance ΔC ≈ 14.5 | — | FIT | |
| §3.4.5 (11134) | 8 gluons = F₆ | `RH.ThesisCh8.fierz`, `casimir_adj` (Dec31/ThesisCh8/Casimir.lean; 8 Gell-Mann matrices) | PARTLY | 8 = dim SU(3) = 3²−1. "F₆" is numerology. |
| §3.4.5 (11140) | `Λ_QCD = ħc/1 fm = 197 MeV` | — | FIT | Unit conversion at a chosen radius. |
| §4.1.1 (11174, 11183) | `∮∇θ·dl = 2πW`, W ∈ ℤ; electron "W = 4 → Q = −1" | `RH.Snap.snapCoeff_mem_iff`, `dirac_snap` (Jan01/Snap/Snap.lean); `RH.ThesisDirac.vortex_felt`, `flux_stays` (Dec30/ThesisDirac/WayPhases.lean) | PROVED (quantization); WRONG (Q) | `dirac_snap`: `e^{iΦ} = 1 ⇔ snap ∈ {0,1}`, i.e. a whole number of turns. The chain gives `Q = −W` here and `Q = −W/4` in §4.1.3 and §4.2.5; the normalisation is put in. |
| §4.1.2 (11292–11302) | zero free parameters; "average error 0.13σ"; `m_μ/m_e = φ¹¹×corr` to 2.2 ppb | — | FIT | Reading: the long muon formula (206.76828254 *check*) has four chosen terms. |
| §4.1.3 (11344–11351) | R, G, B quarks each `W = 4/3 → Q = +2/3`; uud totals W = 4 → Q = +1 | — | WRONG | Internally inconsistent: every colour gets +2/3 yet d is −1/3, and W = 4 means Q = −1 for the electron but +1 for uud. |
| §4.1.3 (11382) | Gauss: `∮E·dA = n` from topology | — | OPEN | See §6.2.2. |
| §4.1.4 (11406–11409) | `α⁻¹ = 428/π − corrections ≈ 136.268 + 0.768` | — | WRONG | 428/π = 136.2366 and the remainder is 0.7994 (*check*). Speculative α. |
| §4.1.4 (11460) | 12,672 diagrams `= 88 × 144 = (89−1)F₁₂` | — | FIT | 12,672 is the real count of five-loop a_e diagrams (Aoyama et al.); the factoring is numerology (reading: one of its factorings). |
| §4.1.4 (11487) | hyperfine 1420.2 vs 1420.4 MHz; Møller ∝ 2/3 | — | FIT | |
| §4.1.5 (11522) | `N(θ) = 428/(1−cosθ)`: 857 (+1), 1012, 1462, 3195 | — | FIT | *check*: 856, 1012.66, 1461.28, 3194.6. The proton's +1 is put in; 857 is not an observed number. |
| §4.1.5 (11540) | `ΔE/node = J·Z_A(1−cosθ)`, J = 0.099 eV | — | FIT | Heisenberg flip cost with J fitted to m_e. |
| §4.1.6 (11708) | `240 = (F₅/F₄)·Z_A² = (5/3)·144` | — | FIT | Reading: the (5/3)·144 is a fit. |
| §4.1.6 (11770) | `240 = 2⁴·3·5`; π²/240 is the Casimir coefficient | `RH.RootTriangle.casimir_is_zeta` (240 = 2/ζ(−3)), `casimir_is_e8`, `casimir_is_two_three_five` (Dec31/RootTriangle/CasimirTwoForty.lean) | PARTLY | Join 708. Missing step: the zeta-regularised plate mode sum `Σ n³ → ζ(−3)` gives `E/A = −π²/(720 d³)`, so `F/A = −π²/(240 d⁴)`. |
| §4.1.7 (11896) | `ε = M_P φ^{−107}/428`; μ, τ at depth n = 11, 17 | — | FIT | Reading: 107 is an input. |
| §4.1.7 (11991) | `n_e = 2N−1`, N = 54 e-folds; `428 = 4·107` | `Thermo47.electron_short_vendored` | PROVED (arith.); FIT (inflation) | |
| §4.2 (12030) | prism cell `[1,12,42,89] = 144` | `RH.PlaneJoins.origin_shells` (Dec24/PlaneJoins/CascadeSpins.lean: balls 1, 13, 55, 147; `147 = 144+3`, `92 = 89+3`) | PARTLY | The real FCC shells are 1, 12, 42, 92; the chain's 89 is the fourth shell minus 3. |
| §4.2 (12048–12056) | `54 = 18·3`; `194 = F₁₂+F₉+F₇+F₄`; `179 = 2·89+1`; `1+54 = 55`; sum 428; 61,632 KBH | — | OPEN (decide) | 194 = 144+34+13+3 is exactly the Zeckendorf form of 194: `Nat.zeckendorf 194 = [12, 9, 7, 4]` (Mathlib). The shell counts are not derived. |
| §4.2.2 (12136) | `a₀/a ≈ 4·10⁵ ≈ φ²⁷` | — | FIT | a₀/a = 4.04·10⁵ against φ²⁷ = 4.39·10⁵, 9% apart (*check*). |
| §4.2.4 (12261–12265) | `λ_C = 2.426 pm ≈ 2π r₃` with r₃ ≈ 3a ≈ 0.4 fm | — | WRONG | 2π·0.4 fm = 2.5 fm, against λ_C = 2426 fm: off by about 10³. `r_e` = 2.82 fm is not 0.4 fm either. |
| §4.2.5 (12281–12306) | `Q = −W/4`; only W = 0 and W = 4 are stable | — | FIT | Normalisation put in. |
| §4.2.5 (12344–12353) | 428 vs 429 derives `ΔE·Δt ≈ ħ` | `RH.EnergyTime.half_quantum`, `half_quantum_sharp`, `lowest_tone` (Dec31/EnergyTime/EnergyTime.lean) | PROVED (the bound) | The tree proves the energy–time bound ≥ ħ/2, sharp. "From the missing cell" is interpretation. |
| §4.2.6 (12394–12397) | `7 = 2F₄+1 = Z_B+1`; `144−7 = 137` | `RH.RootTriangle.silent_above_five` (7 and 13 are the silent levels) | FIT | Speculative α. |
| §4.2.6 (12431) | `α⁴ + α³ + α³ + α² = α²(1 + 2α + α²)` over the hop paths | — | OPEN (ring) | `α^4 + 2α^3 + α^2 = α^2 (1+α)^2`. True algebra; as tunnelling it is a fit. |
| §4.2.6 (12452–12457) | ψ = amplitudes over shells 4–7; collapse = localisation to one shell | `RH.Snap.snap_of_int`, `snap_blurs`, `readout_z2` | PARTLY | Proved: the snap keeps the integer-winding blocks and erases coherence between them. Missing: a shell index as the winding. |
| §4.2.7 (12547–12569) | Born rule: detector time-averages about 10⁵ boundary oscillations, giving \|ψ\|² | `RH.Snap.snap_diag` (the diagonal, Born weights, is kept), `snapCoeff_norm_lt` (\|c(k)\| = \|sin πk\|/\|πk\| < 1), `snapCoeff_int` ; **`RH.SchrodingerJoin.time_reads`, `time_is_snap`** (join 835) | PROVED 2027-01-01 | It was missing: `ω ≠ 0 → Tendsto (fun T => ‖(1/T)∫₀ᵀ exp(iωt) dt‖) atTop (𝓝 0)`. Then the long-time average of ρ(t) under `e^{−iHt}` tends to its diagonal in H's eigenbasis (dephasing onto the Born weights). |
| §4.2.7 (12483–12494) | core 249 = 1+54+194 → "94% mass"; boundary 6% = charge | — | FIT | 249/428 = 58%; the percentages are not node fractions. |
| §4.2.7 (12597) | Friedel force period ≈ 8, bond d ≈ 14 | — | FIT | GNN simulation. |
| §4.2.7 (12588) | `α_s/α ~ Z_A/Z_B × … ~ 20–100` | — | FIT | |
| §4.2.8 (12663) | entangled: `Ψ(A,B) ≠ ψ(A)ψ(B)` | `RH.MeasurementFrobenius` GoldenBell (`gH`, `H_omega`); `RH.ThesisCh11.Bell.bell_circuit` | OPEN | `¬∃ u v : Fin 2 → ℂ, Φ⁺ = u ⊗ v` (coefficient matrix of rank 2), for the tree's `omega`. |
| §4.2.8 (12668) | Bell violation up to `2√2`; classical ≤ 2 | `RH.MeasurementFrobenius.chsh_golden` (golden qubit attains 2√2; Mathlib `tsirelson_inequality`); `RH.ThesisCh11.Bell.chsh_golden`, `local_chsh`, `local_mixture`, `tsirelson_gt_local` (Jan01/ThesisCh11/Bell.lean) | PROVED | "√2 = FCC diagonal/edge" is numerology; Tsirelson's bound holds for any qubit pair. |
| §4.2.8 (12691–12700) | four Bell states; `4 = Z_B − 2` | — | OPEN / FIT | `{Φ±, Ψ±}` is an orthonormal basis of ℂ²⊗ℂ² (dim 4 = 2·2). "Z_B − 2" is numerology. |
| §4.2.8 (12706–12713) | monogamy; `max ebits = log₂12 = 3.585` | — | OPEN | Precise statement: the CKW inequality `C²_{A(BC)} ≥ C²_{AB} + C²_{AC}` for three qubits. The log₂12 is a fit. |
| §4.2.8 (12724) | area law `S_A ∝ Area(∂A)·Z_B` | — | OPEN | For a nearest-neighbour stabiliser/path state on the lattice, `S(ρ_A) ≤ (log 2)·\|∂A\|`. The tree's "area law" entries are Wilson's (confinement), a different statement. |
| §4.2.8 (12738) | no FTL signalling | `RH.ThesisCh11.Bell.no_signalling` | PROVED (marginal) | Only the one-line marginal identity. The general statement (the local marginal does not depend on the far setting) is open. |
| §4.3.1 (12864–12872) | W = 0 forces exact U(1) | — | FIT | Narrative. |
| §4.3.2 (12947–12950) | `m = 0 → E = pc → v = dE/dp = c` | `RH.ThesisDirac.light_cone`, `one_massless_wave` (Dec30/ThesisDirac/FccDirac.lean) | PARTLY | `v = p/√(p²+m²)` at m = 0 equals 1 (trivial). `light_cone`: the FCC hop's energy tends to √(m²+k²), the same in every direction. |
| §4.3.3 (12991–13045) | exactly two helicities ±1; no h = 0 for massless | `RH.FreeString.light_on_tables` (one massless field, scalar) | OPEN | Transverse modes of a massless vector: `{ε : ε·k = 0}/(ε ∼ ε + λk)` has dim 2 for k null. Not in the tree. |
| §4.3.4 (13106) | `c_n = a_n/t_n = (2ℓ_Pφⁿ)/(2t_Pφⁿ) = c` | `RH.TurnHand.node_rate` (rate = 1/(2M) at every size) | PROVED (tautology) | Reading: it holds at every size, so it picks none. |
| §4.3.4 (13126) | "`ω = ω_max sin²(ka/2)`" | — | WRONG | The chain's own §4.3.6 has `\|sin(ka/2)\|`. The 0.0009% linear error at ka = 2π/429 is right (*check*). |
| §4.3.4 (13191–13200) | Lorentz invariance emerges from the lattice | `RH.ThesisDirac.light_cone`, `hop_is_dirac`, `tight` (`Σ vᵢvⱼ = 8δᵢⱼ`) | PARTLY | Isotropy only as a → 0; no Lorentz boost on the lattice. |
| §4.3.5 (13255–13265) | pentagon `λ_k = 2cos(2πk/5)`: 2, φ−1, −φ | `RH.OpenEnd.plain_det` (`(x−2)(x²+x−1)²`), `plain_spectrum` (Dec30/OpenEnd/Pentagon.lean) | PROVED | |
| §4.3.5 (13286–13292) | `φ = 2cos(π/5)` is the k = ½ eigenvalue; `M = m_e Aⁿ` gives `m_e φⁿ` | `RH.OpenEnd.twisted_det` (`(x+2)(x²−x−1)²`), `twisted_spectrum`, `mobius_hops`, `fib_pow`; Mathlib `Real.cos_pi_div_five` | PROVED | Reading item 2: a golden step is forced, the number of steps is not. |
| §4.3.5 (13299–13303) | breathing `μ₁ = 3−φ`, `μ₂ = 2+φ`; `√(μ₂/μ₁) = φ` exactly | `RH.OpenEnd.lap_det` (`x(x²−5x+5)²`), `breathing_modes` | PARTLY | Missing line: `(2+φ)/(3−φ) = φ²`, hence `√((2+φ)/(3−φ)) = φ`. |
| §4.3.5 (13317) | pipe modes: `2π·(429a/6)/(143a) = π` | — | OPEN (arith.) | 429/(6·143) = ½. |
| §4.3.5 (13361–13363) | only n = 0, 11, 17 stable; "17 − 11 = 6 = Z_B" | — | FIT | |
| §4.3.6 (13436) | `v_g/c = cos(π/N)` for λ = Na | `RH.ThesisCh11.line_dispersion` (Jan01/ThesisCh11/QM.lean) | OPEN | `HasDerivAt (fun k => (2/a) sin(ka/2)) (cos(ka/2)) k` at ka = 2π/N. True. The values 0.951 and 0.9995 check out. |
| §4.3.6 (reading) | a photon on a 0.131 fm lattice | — | WRONG | Reading: it cannot pass 4.7 GeV, and TeV photons are seen. |
| §4.4.1 (13462–13468) | red quark `[1,18,65,59] = 143 = 429/3` | `Thermo47.phase_cycle_vendored` | FIT | The sum is true; the shells are not derived. |
| §4.4.2 (13541) | `a_plane = a·√(2/3)` | `RH.ThesisCh8.two_thirds` | PROVED (the projection) | |
| §4.4.3 (13579–13581) | up and down both `W = +4/3`, but `Q = +2/3` and `−1/3` ("different topology") | — | WRONG | W does not determine Q as written. |
| §4.4.4 (13625–13630) | frustrated region gives `E ~ σr`, linear; σ ≈ 1 GeV/fm | `RH.ColourStack.pair_energy` (a colour pair at distance d costs d), `confinement`; Yang–Mills: `wilson_loop_area` (every SU(N), β < N²/24; Dec31/CurvatureGap) | PROVED (linear law, model and strong coupling) | σ ≈ 1 GeV/fm is a fit (measured √σ ≈ 0.42 GeV, σ ≈ 0.9 GeV/fm). |
| §4.4.5 (13730–13739) | quark shell 1 = 18 = Z_A+Z_B; `54/18 = 3` | — | FIT | |
| §4.4.5 (13747–13753) | `m_u = m_e φ³`, `m_d = m_e φ^{F₄+φ}` (4.72 MeV) | — | FIT | φ^{3+φ} gives 4.31·…; inconsistent with §5.3.3's `(4/3)φ⁴`. |
| §4.5.1 (13779–13799) | `857 = 286+143−3+431 = 429+428 = 2·429−1 = 6·143−1` | — | OPEN (decide) | Arithmetic true; 857 is not derived. |
| §4.5.1 (13853–13860) | `n_p = 15.59`, phase 42°; `m_p = (13/3)·217 MeV` | — | FIT | |
| §4.5.2 (13898) | Y-junction at 120° minimises energy | — | OPEN | Fermat–Torricelli: for three points in the plane with all angles < 120°, the minimiser of Σ\|x − pᵢ\| sees each pair at 120°. |
| §4.5.2 (13956) | R, G, B phases 0, 2π/3, 4π/3 sum to 2π ≡ 0; only RGB triplets allowed | `RH.TurnCost.om_sum` (1+ω+ω² = 0), `om_cube`; `RH.ColourStack.closes_neutral`, `three_down_close` | PROVED | |
| §4.5.2A (14028–14041) | proton lifetime from 7 blocked modes; gets "~10²⁸ yr" against the limit >10³⁴ | — | WRONG | The chain's own estimate contradicts the experimental bound it cites. "Yang–Mills β₀ = 7" is true for SU(3), n_f = 6 (11 − 4). |
| §4.5.3 (14106–14107) | `m_u = m_e φ⁻⁸`, `m_d = m_e φ⁻⁶` | — | WRONG | m_eφ⁻⁸ = 0.011 MeV. The numbers match m_μφ⁻⁸; this contradicts §5.3.3. |
| §4.5.3 (14150–14155) | `m_p = (857/428)·m_e·918 = 938.4` | — | FIT | 918 is chosen. |
| §4.5.3A (14162) | `m_p/m_e = 6π⁵ = 1836.12` | `RH.ThesisCh7.proton_backbone` (σ₃·q′(1) = 1836, integer; Dec31/ThesisCh7/Backbones.lean) | FIT | 6π⁵ = 1836.118 against 1836.153, 0.0019% (*check*; Lenz 1951). |
| §4.5.3B (14197) | `m_n/m_e = 6π⁵ + 5/2` | `RH.ThesisCh7.neutron_backbone` (1839) | FIT | 1838.618 against 1838.684, 0.0036% (*check*). |
| §4.5.3C (14220) | `m_π/m_e = 144+137−8 = 273` | `RH.ThesisCh7.pion_backbone` (`σ 4 − S = 273`) | FIT | Measured 273.13. |
| §5.0 (14291) | `φ = 2cos(π/5) = e^{iπ/5}+e^{−iπ/5}` | Mathlib `Real.cos_pi_div_five`; `golden_trace_of_order_five_vendored` (Vendor/Nov01/GoldenFive.lean) | PROVED | |
| §5.0 (14299–14328) | master table: t and W at n = 25.0, Z 25.3, H 25.9 | — | WRONG | Reading: t is at 26.45, W 24.87, Z 25.13, H 25.79 (*check* t = 26.454). |
| §5.0.1 ins. 1 (14388) | phase closes when `n·72° ≡ 0`, i.e. 5 ∣ n | `RH.InversionPath.golden_root_pow`, `golden_divides_iff` (Dec24/InversionPath/Degree25.lean) | PROVED | Reading item 4: 25 is the sixth closing, not the end. |
| §5.0.1 ins. 3 (14444) | `11 − (−23) = 34 = F₉`; seesaw `n_ν = 2n_D − n_R` | — | FIT | The seesaw in exponents is log arithmetic. |
| §5.0.1 ins. 4 (14462) | `107 + 25 = 132 = 144 − 12` | — | FIT | |
| §5.0.1 ins. 8 (14520) | `137/5.236 ≈ 26.2` | — | FIT | Speculative α. |
| §5.0.1 ins. 10 (14552) | `Δ_YM = 1728 MeV` at n = 17.0 | — | WRONG | n = 16.89 (*check*, reading), and φ¹⁷m_e = 1825 MeV. |
| §5.0.3 (14639) | `v = m_e φ²⁷·13/12 = 246 GeV` | — | WRONG | It gives 243.1 GeV (*check*), 1.3% low; reading puts v at 27.19. |
| §5.0.3 (14627–14636) | glueballs 8, 11, 12 × Λ; `m_H = 72Δ`, `m_t = 100Δ`, `m_W = 66Δ·corr` | — | FIT / WRONG | 8·217 = 1736, not 1710; 12·217 = 2604, not 2560. 66Δ = 114 GeV, and the "corr" to 80.4 is 0.70. |
| §5.1.1 (14892–14907) | three generations from three coordination modes 6, 12, 18 | `RH.TurnCost.wave_step`, `rest_energies`; `RH.FibSquares.square_closure` | PARTLY | Reading item 1 and "could prove next" #2: in the family of layered crystals only d = 3 closes. Lean-shaped: `∀ d, (d(d+1) contacts close) ↔ d = 3`. Open in Lean. |
| §5.1.2 (14982–14983) | `φ^{144/13} = 206.509`, `φ^{305/18} = 3476.8` | — | FIT | *check* 206.51, 3476.80. |
| §5.1.3 (15018–15042) | `107 = 2F₁₀−F₄ = F₁₁+18 = 2·54−1 = 144−12−6−19` | `Thermo47.electron_short_vendored`; `RH.ThesisCh7.omega_im_is_neg_ne` (−107 = −(12·3²−1)) | FIT | Arithmetic true; reading: 107 stays an input. |
| §5.1.3 (15140) | tau at depth 90, "exactly the F₁₁ = 89 boundary" | — | WRONG | 90 ≠ 89. |
| §5.2.2 (15282) | `φ¹¹ = 136.475` | — | WRONG | φ¹¹ = 199.005 (reading). |
| §5.2.2 (15284–15298), §5.4.2 (16476) | muon gets the "(11/12)" correction; `m_μ = m_e φ¹¹(11/12) = 105.66` | — | WRONG | It gives 93.2 MeV (*check*). |
| §5.2.3A (15406–15413) | `B = 18 = 1+12+6`; gen 4 `B = 42 = 1+12+6+24` | — | WRONG | 1+12+6 = 19, which puts the τ at 2,879 MeV (reading); 1+12+6+24 = 43. |
| §5.2.4 (15471) | muon phase `797.5°`, "37.5° mod 360" | — | WRONG | 77.5° (*check*; the §5.0 table says 78°). |
| §5.2.4a (15501–15557) | `144 = 137+7`, `305 = 2·137+31`, `649 = 4·137+101 = 5·137−36` | — | FIT | Arithmetic true. Speculative α. |
| §5.2.4b (15571–15578) | 7, 31, 101, 137 are all twin primes | `RH.RootTriangle.phase_closure`, `twins_round_six`, `twins_round_twelve` | OPEN (decide) / FIT | `Nat.Prime 29 ∧ Nat.Prime 31 ∧ Nat.Prime 101 ∧ Nat.Prime 103 ∧ Nat.Prime 137 ∧ Nat.Prime 139`. Reading §2,3,5: with one addition every number up to 430 comes from 2, 3, 5, so this is no evidence. |
| §5.2.4c (15624–15628) | `n_μ = 144/13 + (9/8)/12³ + φ/12⁵ + (17/8)φ/12⁷`, times `(1+φ/12³)` | — | FIT | Gives 206.76828254 against 206.7682830(46) (*check*; reading: four chosen terms). |
| §5.2.4d (15688–15717) | `Z_A = √(α⁻¹+7)`; `n_τ = (2α⁻¹+5Z/2+1)/(3Z/2)`; `n_W = (5α⁻¹−Z²/4)/(2Z+2)` | — | FIT | Identities true at α⁻¹ = 137 (305/18, 649/26). Circular, since the integer 137 is used. Speculative α. |
| §5.2.4d (15772–15777) | Koide 2/3 comes from the √(2/3) channel | `RH.FamilyCoupling.koide_of_contacts`, `koide_iff` (Dec31/FamilyCoupling/Broken.lean) | PARTLY | Proved with two named inputs (chance = share of contacts, value = √mass). Left over (reading): one phase. |
| §5.2.5 / §6.3.2 (15793, 17160–17168) | `a_e = α/2π[1 + (9/8)φ/12² + …]` at 0.28 ppb | — | WRONG | Reading: as written it is 0.0011761. The needed factor is 0.998487, so the sign is wrong and the size 8×. |
| §5.2.5 (15829) | HVP × `[1 + 5/144]` = 7082.67; a_μ at −0.55σ | — | FIT | Arithmetic true. |
| §5.2.5 (15873) | `a_τ = a_e φ^{−Δn_τ/12} ≈ 1.177·10⁻³` | — | WRONG | The formula gives 5.86·10⁻⁴ (*check*); 1.177·10⁻³ is the SM value. |
| §5.3.1 (15904) | `m_c = 12 m_μ = 1267.9` | `RH.ThesisCh7.charm_backbone` (integer) | FIT | Reading: 1273.0 ± 4.6, about 1σ. |
| §5.3.2 (15957) | `m_t = m_H φ^{2/3}` | `RH.ThesisCh7.top_over_higgs`, `share_rung_two`, `top_pair_*` (Dec30/ThesisCh7/TopPair.lean) | FIT (value); PROVED (rewriting) | `top_over_higgs` writes φ^{2/3} as exp(share·rapidity). 172.56 GeV inside its error (reading). |
| §5.3.3 (16048–16087) | `m_u = m_eφ³`; `m_d = (4/3)m_eφ⁴`; alternative forms `m_μφ^{−8−1/12}`, `m_μφ^{−13/2}` | — | FIT | Reading: three different d formulas (4.716, 4.670, 4.629). |
| §5.3.4–5 (16131, 16156) | `m_b = m_μφ^{23/3}(1−2/144)`; `m_s = m_μφ^{−1/4}` | — | FIT | b at 4169.4, 2σ; s inside its error. |
| §5.3.7 (16253) | `n_t = 107−89+2/3 ≈ 18.67` | — | WRONG | 26.45 (reading, *check*). |
| §5.4.1 (16343) | `Q = (Σm)²/Σm²` | — | WRONG | Koide is `Q = Σm/(Σ√m)² = 2/3`. |
| §5.4.3 (16529) | "correct normalisation `Q = (Σ√m)²/Σm − 1`" | — | WRONG | That equals ½ (*check* 0.50001). |
| §5.4.2 (16421) | `(Σ√m)² = (3/2)Σm` | `RH.FamilyCoupling.koide_iff` (`Σx_j² = (2/3)(Σx_j)² ↔ a² = 2\|μ\|²`) | PROVED | The sum rule is Q = 2/3 rewritten; the tree has the characterisation. |
| §5.4.1–3 (16370) | Q = 2/3 with 0.001% precision | `koide_of_contacts` | FIT (the value) | Reading: 0.6666645 ± 0.0000051. Exactly 2/3 misses m_μ/m_e by 10⁻⁵. |
| §6.1.1 (16618–16649) | `α⁻¹ = 3·46 − 1`; 46 exclusive per plane at r² ≤ 44, "−1 shared centre" | — | FIT / WRONG (the −1) | *check*: 46 exclusive on each plane, 7 on two or more, union 145 = 3·46+7. The origin is among the 7, not inside the 138, and the radius is chosen (reading). Speculative α. |
| §6.1.1 (16660) | BFS 147 nodes − 7 − 3 = 137 | `RH.PlaneJoins.origin_shells` (147 = 1+12+42+92 = 12²+3); `RH.DrumWalls.shells_count` | PROVED (147); FIT (the −10) | General law: `(10n²+2)` points in FCC shell n for n ≥ 1. The tree has it to n = 3 only. |
| §6.1.1 (16716) / §6.1.4 (16858) | `137.035999177` labelled "CODATA 2018" | — | WRONG (label) | That value is CODATA 2022. CODATA 2018 is 137.035999084; reading: 4.4σ from 2018. |
| §6.1.2 (16738) | escape probability `137/144 ≈ 1/137` | — | WRONG | 137/144 = 0.951. |
| §6.1.2 (16745) | `137 × (1/137) rad = 1 rad ≈ 60°` | — | FIT | |
| §6.1.3 (16819) | `α⁻¹(E) = 137 + Σcₙ(E/Eₙ)ⁿ` | — | OPEN / FIT | Schematic. QED running is logarithmic; this power series is not QED's. |
| §6.1.4 (16849) | `α⁻¹ = 144 − 6 − (φ−2/3) − (9/8)φ/12² + … + (11/12)/12⁹` | — | FIT | = 137.03599917700 (*check*). Reading: 5 sums from the same menu of terms hit CODATA 2022 within 10⁻¹¹. Speculative α. |
| §6.1.4 (16838–16842) | per-shell values "+0.00006, +0.000009, +0.000001, +0.0000002" | — | WRONG | The full form's own terms are 7.3e-6, 7.3e-8, 1.1e-9, 1.8e-10, so these are about 10× too large. |
| §6.2 (16905–16916) | `c² = 1/(μ₀ε₀)` = interface tension/inertia; U(1) from hexagonal symmetry | — | FIT | Narrative. |
| §6.2.1 (16947) | `ψ(x,t+dt) = (1/Z_A)Σⱼ ψ(xⱼ)e^{iφⱼ}` → vector potential in the continuum limit | `RH.ThesisDirac.minimal_coupling`, `electron_in_field`, `quark_in_field`, `potLink_unitary` (Dec30/ThesisDirac/FccField.lean) | PROVED | The 12 neighbours give Dirac's energy in A as a → 0. |
| §6.2.1 (16937–16939) | discrete circulation gives `∇×E = −∂B/∂t` | `RH.ThesisDirac.flux_stays` (pure-gauge triangle flux = 1), `vortex_felt`, `triangles_are_maxwell` (Σ over the 192 corners = 12ΣF²) | PARTLY | Missing: the lattice Bianchi identity. For link angles θ, the plaquette curvature F = dθ has Σ over the faces of any closed cell of F equal to 0 (mod 2π), i.e. dF = 0 (Faraday plus no monopole). |
| §6.2.2 (16978–16982) | `Σ flux through faces = winding inside` gives `∇·E = ρ/ε₀` | `RH.YMGap.SliceGaussLaw` (gauge-singlet projection, a different statement); `RH.Snap.dirac_snap` | OPEN | Discrete divergence theorem: for a 1-form E on FCC cells, `Σ_{∂V} E = Σ_{x∈V} (div E)(x)`. Plus: winding at a vortex is an integer (`dirac_snap`). |
| §6.2.3 (17010) / §6.2.3 (17039) | `c = a·ω₀`; massive particles move at `v ∝ cos θ` | `RH.ThesisDirac.light_cone` | FIT | `c = a/τ` is the definition. `v ∝ cos θ` is unsupported. |
| §6.2.4 (17076) | two polarisations from `Z_A/Z_B = 2` | — | FIT | See §4.3.3 for the real statement. |
| §6.3.1 / §6.5.6 (17114, 17804) | shell n ↔ loop n; "isomorphism" | thesis_final §9.5.2 (withdrawn), §9.5.9 | WRONG | Reading: a change of base, `k = n·log₁₂(π/α)`. |
| §6.3.4 (17264–17271) | hyperfine: `(8/3)g_pα²(m_e/m_p)R_∞[1 − (11/12)/12³ + (3/13)/12⁶ + 28/12⁹]`; `g_p = (9/φ)[…]`; 8/3 = F₆/F₄ | — | FIT | Reading: the single −(11/12)/12³ = −530.48 ppm stands in for the known sum (a_e, reduced mass, recoil and structure); the needed total is −530.39 ppm. |
| §6.4.1 (17368, 17409) | `α_s/α = 28/√3`; `α·(28/√3)(φ−7/6) ≈ 0.053 → 0.118` "with running" | — | WRONG | Reading: it takes α at q = 0 against α_s at M_Z. At M_Z the ratio is 15.1, and the φ−7/6 factor gives 0.053. |
| §6.4.1 (17421–17422) | `194 = (28/√3)·Z_A`; `n_μ + n_τ = 28` | — | WRONG ("exact") | 336/√3 = 193.99 is irrational. 144/13 + 305/18 = 28.02; 28 holds only for 11 + 17. |
| §6.4.2 (17439) | `sin²θ_W = 3/13 = 0.2308` | — | FIT | 0.2% from MS̄ 0.23122; scheme not stated (on-shell 0.2232). |
| §6.4.2 (17453) | `M_Z/M_W = √(13/10)` | — | FIT | Tree-level `cos²θ = M_W²/M_Z²`; 1.1402 against 1.1346 (*check*). |
| §6.4.2 (17460–17464) | `τ_μ = 192π³/(G_F²m_μ⁵)`; `192 = Z_A·Z_B·(8/3)` | `RH.ThesisCh7.muon_phase_space_fcc`, `muon_phase_space_pow` (Backbones.lean) | PROVED (arith.); FIT (reading) | 192π³ is the standard leading-order muon decay rate; the factoring is numerology. |
| §6.4.3 (17478–17481) | max perpendicular planes = d | Mathlib (orthonormal card ≤ finrank) | PROVED | "15+ observables, P < 10⁻¹⁵" is a fit. |
| §6.5.1 (17596–17608) | phase closes every 3 shells: `r_n = 3n·√2/2`, `φ = 2πn` | — | WRONG | With k fixed at 2π/r₃ and r linear in n this is a definition. Also `r = n·(nearest distance)` is not the n-th FCC coordination shell, whose radius is √n times the nearest distance. |
| §6.5.2 (17616) | `δ_boundary = −0.964000823`, so `144 − 6 + δ = 137.035999177` | — | FIT | Arithmetic true. The R and T values (0.909, 0.933, …) come from a simulation. |
| §6.5.3 (17720–17738) | EM sector 44 = 1+5+13+25 nodes, 532/576 open; colour 103; `35 = 8·4+3` | — | FIT | Counts not derived. |
| §6.5.4 (17759) | "signs match 5/6 = 83%" | — | FIT | |

**What is most provable next, and what it joins to**

1. **[done 2027-01-01, `RH.SchrodingerJoin.time_reads`, `time_is_snap`, join 835] Dephasing gives the Born weights (§4.2.6–4.2.7).** Prove `ω ≠ 0 → ‖(1/T)∫₀ᵀ e^{iωt}‖ → 0` as T → ∞; the state's time average is then its diagonal. This finishes "the detector time-averages, so it sees |ψ|²". It sits on `RH.Snap.snap_diag`, `snapCoeff_norm_lt` and `snap_blurs` (Vendor/Whole/Jan01/Snap/Snap.lean), the "measurement is lattice snapping" file from today.
2. **Entanglement (§4.2.8) on the existing Bell files.** Three statements: Φ⁺ is not a product, the four Bell states form an orthonormal basis of ℂ²⊗ℂ², and the general no-signalling marginal. They join `RH.MeasurementFrobenius.chsh_golden` (Dec30/MeasurementFrobenius/GoldenBell.lean) and `RH.ThesisCh11.Bell.local_chsh`, `no_signalling`, `tsirelson_gt_local` (Vendor/Whole/Jan01/ThesisCh11/Bell.lean). The CKW monogamy inequality is the next statement after those.
3. **Lattice Maxwell on the FCC links (§6.2.1–6.2.2).** State dF = 0 for the plaquette curvature of link phases, and a discrete divergence theorem. They join `RH.ThesisDirac.flux_stays`, `vortex_felt`, `triangles_are_maxwell` (Dec30/ThesisDirac/WayPhases.lean) and `minimal_coupling`/`potLink` (FccField.lean). This gives the "Dirac–Maxwell" half of the snap picture.
4. **Small closures on proved spectra.**
   - `(2+φ)/(3−φ) = φ²` on `RH.OpenEnd.breathing_modes`/`lap_det` (Dec30/OpenEnd/Pentagon.lean).
   - `v_g = cos(π/N)` on `RH.ThesisCh11.line_dispersion`.
   - FCC shell n has `10n²+2` points for every n, generalising `RH.PlaneJoins.origin_shells` (Dec24/PlaneJoins/CascadeSpins.lean).
   - `Nat.zeckendorf 194 = [12,9,7,4]`.
5. **Confinement and Casimir joins.** Fermat–Torricelli 120° for the Y-junction (§4.5.2), next to `RH.ColourStack.pair_energy`/`confinement` (Dec25/AbcStacking/ColourStack.lean). The ζ(−3) plate mode sum giving −π²/(240 d⁴), which completes `RH.RootTriangle.casimir_is_zeta` (Dec31/RootTriangle/CasimirTwoForty.lean).
6. **Corrections to the chain's text itself**, each a one-line fix. These are new beyond the 12-30 reading:
   - 428/π is 136.237, not 136.268.
   - λ_C ≈ 2πr₃ is off by about 10³.
   - 137/144 is not 1/137.
   - The Koide formula in §5.4.1 and §5.4.3 is written wrongly twice.
   - m_eφ¹¹(11/12) is 93 MeV, not 105.66.
   - a_τ as written is 5.9·10⁻⁴.
   - v from m_eφ²⁷·13/12 is 243 GeV, not 246.
   - The value labelled CODATA 2018 is CODATA 2022.
   - The quark windings in §4.1.3 and §4.4.3 are inconsistent.
   - §3.4.2 calls the face diagonals perpendicular, then gives 60°.
   - §4.5.2A's own lifetime estimate contradicts the bound it cites.


### Part 4

#### `docs/DERIVATION_CHAIN_CLEAN.md` lines 17834–25233 (Levels 7–9): every identity against the tree

I read the whole range. Numbers marked *check* I computed in plain Python (stdout only, no files written). "12-30" is `dag/plans/2026-12-30_derivation_chain_reading.md`. I wrote no Lean and edited no files. Every α item and every fit to measured masses or couplings is labelled; all α work is speculative.

| § (line) | the chain's claim (exact formula/words) | tree Lean (names, files) | status | what to prove / note |
|---|---|---|---|---|
| 7.1.1 L7.1 (17842) | RED [110], GREEN [101], BLUE [011]; `[110]·[101]/2 = 1/2`, θ = 60° | `color_pairwise_cos_half` (`intake/raw/thesis_lean_framework/Framework/Substrate/SpinAxisTimeGeometry.lean`) | PROVED | — |
| 7.1.1 (17863) | "exactly three independent face-diagonal directions", one per coordinate plane | `RH.ColourStack.twelve_neighbours` (`Vendor/Whole/Dec25/AbcStacking/ColourStack.lean`: 12 = 6 in layer + 3 up + 3 down); `RH.ThesisCh8.Sept.nbr_orbits` (`Dec31/ThesisCh8/Cell.lean`: 12 neighbours, 4 orbits of 3 under the [111] cycle) | PROVED | Stated as "3 up-steps = 3 colour states": `RH.ColourStack.up_states` |
| 7.1.1 Step 2 (17877) | R×G intersection = [1,−1,1]/√3, R×B = [−1,1,1]/√3, G×B = [1,1,−1]/√3 | — | WRONG | (1,1,0)×(1,0,1) = (1,−1,−1), and R×B = (1,−1,1). The first two lines are swapped (12-30 also). Lean: `cross ![1,1,0] ![1,0,1] = ![1,-1,-1]` by `decide`. |
| 7.1.1 Step 1–2 (17872) | λ₁ = \|r⟩⟨g\|+\|g⟩⟨r\|, λ₂ = −i\|r⟩⟨g\|+i\|g⟩⟨r\| … 8 generators, 6 off-diagonal + 2 diagonal | `RH.ThesisCh8.Sept.gm`, `gm_traceless`, `gm_orth`, `gm_linearIndependent`, `gellmann_total_count_tree` (`Dec31/ThesisCh8/Lie.lean`, `FrameworkGauge.lean`) | PROVED | The "from plane intersections" reading is not Lean; the matrices are. |
| 7.1.1 Step 3 (17890) | `[λ₁,λ₂] = 2iλ₃`, `[λ₄,λ₅] = 2i(λ₃/2 + √3λ₈/2)`, "all f_abc match SU(3)" | `jacobi`, `casimir_fund`, `RH.ThesisCh8.Sept.fierz` (Casimir.lean) | PARTLY | Missing: `gm 0 * gm 1 - gm 1 * gm 0 = (2*I) • gm 2` and the full table `[λa,λb] = 2i Σ f_abc λc` with `f_123=1`, `f_458=f_678=√3/2`, … (entrywise, as `gm_orth`). |
| 7.1.1 (17905) | "Cyclic Z₃ R→G→B→R = confinement" | `RH.ThesisCh8.Sept.colour_cycle`, `triality`, `centre_cube_roots` | PROVED | Only the algebra is proved; "= confinement" is not mathematics. |
| 7.1.1 (17923) | 9/8 = (3/2)²/2; "(√3)⁴/(√2)⁶" (8.4.1, 8.7.6) | `RH.Thesis.Framework.YangMills.vacuum_impedance_nine_eighths` (`Dec31/ThesisCh9/Condensates.lean`) | PROVED (arith.) | 12-30: 9/8 is "named as a law in every sector and derived in none". |
| 7.1.2 L7.2 (17962) | [110]+[101]+[011] = [2,2,2] = 2[111]; RG = [2,1,1] is not ∝ [111] | `RH.ThesisCh8.Sept.trace_ray`; `color_sum_eq_two_time` (SpinAxisTimeGeometry); `RH.ColourStack.baryon_steps` | PROVED | — |
| 7.1.2 L7.3 (17983) | `[111]·[110] = √(2/3)`, squared 2/3 | `RH.ThesisCh8.Sept.two_thirds`, `axis_shadow`; `color_time_cos_sq_two_thirds` (also `Dec30/ThesisCh7/TopPair.lean` `colour_time_two_thirds`) | PROVED | — |
| 7.1.2 (18001) | "four quarks overconstrained (only 3 independent face diagonals)" | `baryon_steps` (three distinct up-steps ⇔ pure time step) | PARTLY | Missing: no multiset of up-steps of size ≢ 0 (mod 3) sums to a multiple of [111]. Finite `decide`. |
| 7.1.4 (18075) | "89 = 144/φ (boundary modes)"; also 9.4.2 "89 = 144/φ = 144 − 55 = F₁₁" | Fibonacci/golden files (`Dec30/OpenEnd/GoldenAngle.lean`, `FractalInvariance.lean`) | WRONG as equality | 144/φ = 88.9969 (*check*). True: 144 − 55 = 89 = F₁₁, and \|F₁₂/φ − F₁₁\| = φ⁻¹¹ (Binet, `Real.coe_fib_eq`). Prove that form. |
| 7.1.4 (18063) | pentagonal–cubic incommensurability, gcd(5,3) = 1; V(r) ~ σr | `RH.CurvatureGap.wilson_loop_area` (`Dec31/CurvatureGap/Loop.lean`: area law, every SU(N), β < N²/24) | PARTLY | Linear confinement is proved at strong coupling by the tree, not by the pentagon argument. Open: the area law at large β. |
| 7.1.5 L7.4 (18111) | 920 = 864 + 56; same-colour 240 (26%), different 680 (74%); R-R 76, G-G 80, B-B 84 … | `RH.ColourStack.twelve_neighbours`: 6 of 12 neighbours in the layer, colour 0 | WRONG | With colour = (i+j+k) mod 3 each node has 6 same-colour, 3+3 other (*check*): 50/50, not 26/74 (12-30). The chain marks 56 = 7·8 "HYPOTHESIS". |
| 7.1.5 (18140, 18180) | 864 = 144·12/2; (576+56)/920 = 68.7%; E = 240 − 680 = −440 ε₀ | — | PROVED (arith.), premise WRONG | `norm_num`. The counts rest on the wrong 240/680. |
| 7.1.5 (18222) | 9 − 1 = 8 = F₆ gluons; singlet (rr̄+gḡ+bb̄)/√3 excluded; diagonals (rr̄−gḡ)/√2, (rr̄+gḡ−2bb̄)/√6 | `RH.ThesisCh8.Sept.finrank_traceless`, `gluon_count`, `trace_split`, `scalar_central` | PROVED | — |
| 7.1.5 (18259) | T_c ≈ 150 MeV "= prism cell flip energy"; QGP washes out 26/74 | — | FIT | Not mathematics. |
| 7.1.6 (18289) | Confinement = Kirchhoff circuit law; baryon uses all 3 planes | `RH.ThesisCh7.baryon_circuit`, `meson_red_green/red_blue/green_blue` (`Dec30/ThesisCh7/Axioms.lean`) | PARTLY | Only the graph statements exist. "Open circuit ⇒ E → ∞" has no Lean; its content is the area law (row above). |
| 7.1.7 (18447) | ∮∇φ·dl = 2nπ; charges = integer windings | `RH.Snap.dirac_snap`, `snapCoeff_int`, `snapCoeff_mem_iff`, `vortex_of_unsnapped` (`Jan01/Snap/Snap.lean`, join 770) | PROVED | — |
| 7.1.7 (18459–18495) | R, G, B = phases +2π, +4π, +6π; baryon (2π+4π+6π)/3 ≡ 0 mod 2π; meson 2π − 2π = 0 | — | WRONG (vacuous) | All three phases are ≡ 0 mod 2π, so they cannot tell colours apart. The charge that works is Z₃ (`triality`, `colour_cycle`). |
| 7.1.7 (18501) | "Shell 8 coupling = 35 nodes = 8×4 + 3" | — | WRONG | FCC shells by r² = 2…18 have 12, 6, 24, 12, 24, 8, 48, 6, 36 points (*check*); none has 35. |
| 7.1.7 (18533) | gaps 113/109/107 of 144; 329/432 = 76.2%; EM 532/576 = 92.4% | — | FIT | Simulation counts; no Lean. |
| 7.2.1 L7.5 (18568) | α_s/α = (28/√3)(φ − 7/6)(shell corr.); α_s(M_Z) = 0.117900, "0.00009σ"; 28 = 4·7 | — | WRONG / FIT (α) | α·28/√3 = 0.11797, and with (φ − 7/6) it is 0.0532 (*check*, 12-30). α at q = 0 is set against α_s at M_Z; at M_Z the ratio is 15.1. |
| 7.2.3, 7.4.4 L7.12 (18629, 19016) | α_s(Q) = (9/5)·2π/(β₀ ln(Q²/Λ²)), Λ = 205 MeV, 0.121 at M_Z; K = 9/5 = F₄²/F₅ | — | WRONG / FIT | The one-loop formula is 4π/(β₀ ln) (12-30); with it and Λ = 205 the value is 0.134. The 9/5 replaces a 2. 9/5 = 3²/5 = (12−3)/5 is arithmetic. |
| 7.2.4, 7.4.1 L7.6 (18671, 18831) | β₀ = 11 − (2/3)n_f; 11 = Z_A − 1 = 8 + 3; n_f = 3 → 9 = Z_A − F₄, n_f = 5 → 23/3, n_f = 6 → 7 | `RH.ThesisCh8.Sept.betaZero`, `betaZero_nf3`, `betaZero_nf6` (FrameworkGauge); `RH.Thesis.Framework.YangMills.blocked_and_matter` | PROVED (arith.) | That 11 − 2n_f/3 is QCD's one-loop coefficient is perturbative QFT, not Lean. 11 = 8 + 3 is N_c² − 1 + N_c only at N_c = 3; the true 11 is 11N_c/3. |
| 7.4.1 header (18827) | β₀ = (11N_c − 2n_f/3)/(12π) | — | WRONG | Mixed normalisations. Standard: β₀ = (11N_c − 2n_f)/3, or (33 − 2n_f)/(12π) in the b₀ convention. |
| 7.4.3 (18960, 18995) | "Gluon +11 per colour = 33"; β₀(n_f=5) = 29.67; AF needs n_f < 16.5 N_c = 49.5 | — | WRONG | The 11 is counted three times (12-30). AF ⇔ 33 − 2n_f > 0 ⇔ n_f ≤ 16. Lean: `∀ n : ℕ, (0 < 33 - 2*n ↔ n ≤ 16)`. |
| 7.4.4 (19030) | Λ = (ħc/a)(φ/Z_A) = 1518·1.618/12 = 205 MeV | — | FIT | 12-30: a = 2ℓ_Pφ⁸⁹ gives ħc/a = 1533.7 MeV; the chain uses both 1518 and 1529. |
| 7.3.1 L7.7 (18711) | m_meson = Λ(2/3)F(1 ± n/Z_A²), Λ = m_eφ¹⁴/2 = 215.39 MeV, F_s = 1 + φ², F_c = 13, F_b = 37 | — | FIT | m_eφ¹⁴/2 = 215.386 is correct (*check*). |
| 7.3.3 (18765) | m_π± = 215.39·(2/3)(1 + 3/144) = 140.60 MeV | — | WRONG (arith.) | The formula gives 146.58 (*check*; 12-30 gives 146.6). |
| 7.3.3 (18787) | m_π⁰ = Λ(2/3)(1/φ)(1 − 2/144) = 134.96 MeV, "0.009%" | — | WRONG (arith.) | The formula gives 87.51 MeV (*check*, 12-30). |
| 7.3.4, 7.4.2 (18796, 18892) | 2/3 in five sectors; P < 10⁻⁸ / 10⁻¹⁰ | Koide: `RH.FamilyCoupling.koide_of_contacts` (`Dec31/FamilyCoupling/Broken.lean`) | PARTLY / FIT | Koide's 2/3 = Z_A/(F₄Z_B) from the contact shares is proved, with the two input shares named in the statement. The P-value is not mathematics. 12-30: quarks give 0.731 and 0.849. |
| 7.4.2 (18920) | Møller σ ∝ 8/12 = 2/3 | — | FIT | Unsourced; not QED's Møller cross section. |
| 7.5.2 L7.8 (19210) | v₂(γ) = 0.20·(6/12)·(φ − 3/12)(1 − 1/144) = 0.136 | — | FIT | = 0.13585 (*check*). 12-30: the chain gives two formulas for the same flow (see 7.5.5). |
| 7.5.3 L7.9 (19257) | τ = 1.27·(1/2)(1 + 3/(12φ)) = 0.732 fm/c | — | FIT | = 0.7331 (*check*). |
| 7.5.3 (19290) | HBT R_out/R_side = 1 + (1 − φ)/12 = 0.95 | — | FIT | = 0.9485 (*check*). |
| 7.5.5 (19370) | E_gap = hc/(286a) = 5.27 MeV, E_comb = 2πE_gap = π hc/(143a) = 33.09 MeV | — | WRONG (labels) | hc/(286a) at a = 0.131 fm is 33.09 MeV and ħc/(286a) is 5.27 MeV, so "hc" must be ħc. Then 2πħc/(286a) = hc/(286a). |
| 7.5.5 (19386, 19420, 19450) | 42 = 6·7; 60 = 5·12; 1001 = 7·11·13 = 7·143; p = 0.0004 for 5/9 matches; v₂ = (2/3)(3/13)(3/4) = 3/26 | `RH.TwinLink.wave_twin_link` (143 = 11·13) | PROVED (arith.) / FIT | The GRB match statistics are not mathematics. |
| 7.6.1 (19470) | 8 = Z_A − F₄ − 1 gluons | `gluon_count` is the actual 8 | FIT (arith. true) | 12−3−1 = 8 is a coincidence; the 8 is dim su(3). |
| 7.6.2 L7.10 (19509) | m_glueball = 217 MeV × {8, 11, 12} for 0⁺⁺, 2⁺⁺, 0⁻⁺ | `RH.Thesis.Framework.YangMills.glueball_integers` (Condensates.lean) | FIT | Only the integers are in Lean. |
| 7.6.3 (19555) | quark = 143 nodes = 428/F₄ = electron/3 | `photon_closure_vendored` (429 = 3·143; `Vendor/Oct31/ThermoCore.lean`) | WRONG | 428/3 = 142.67; it is 429 = 3·143. |
| 7.6.4b (19597) | n = ln(m/m_e)/ln φ; n_glueball = n_Λ + ln N/ln φ | — | FIT | The log law is trivial (`Real.log_mul`). |
| 7.6.4c (19697) | τ, 0⁺⁺ and the YM gap all at n = 17 = Z_A + Z_B − 1; m_eφ¹⁷ ≈ 1720 MeV | `RH.ThesisCh12.Numbers.depths` (`12 + 6 − 1 = 17`) | WRONG | m_eφ¹⁷ = 1824.8 MeV, and 1728 MeV is at n = 16.887 (*check*, 12-30). |
| 7.6.4c (19760) | n_τ = (B² − B − k)/B = 305/18 = 16.94 | — | FIT (arith. true) | 12-30: 1 + 12 + 6 = 19, not 18, and 19 puts the τ at 2879 MeV. |
| 7.6.5 (19842) | Δ = (1001√137/10368)(ħc/a); 10368 = 6·12·144; coefficient = (7/6)√(137/144)(143/144) = 1.130054 | — | PROVED-able identity / FIT (α) | The identity holds (*check* 1.1300545). Lean: `(7/6)*√(137/144)*(143/144) = 1001*√137/10368` (`field_simp`, `Real.sqrt_div`). Δ = 1.728 GeV is a fit; 12-30: with a = 2ℓ_Pφ⁸⁹ it is 1733 MeV. |
| 7.6.5 (19895) | "Δ > 0 because 7 ≠ 0"; "7/144 is a mode count, doesn't run, survives the continuum limit" | `RH.PatchWide.uniformGap_wide` (`Dec29/PatchWide/Gap.lean`), `RH.CurvatureGap.gap_ranges`, `noZeros_ranges` (`Dec31/CurvatureGap/Gap.lean`); OpenAI existence (`intake/raw/yangmills_ym/`); `RH.ThesisCh9` `massGap_pos`, `gap_of_ramanujan` | PARTLY | The tree's gap holds at strong coupling: SU(2) β ≤ 11/25, SU(3) β < 9/40, SU(N) β < N²/40, uniform in volume. Missing (CLAUDE.md): `SmallBox N β` at large β, and its transport along OpenAI's family. The chain's argument is assertion (12-30). |
| 7.6.5 (19925) | β₀(n_f = 6) = 7 = blocked modes; α⁻¹ = 144 − 7 | `betaZero`, `blocked_and_matter` | PROVED (arith.) / FIT (α) | — |
| 7.6.6 (19960) | Δ = ħc/a·(7/6)(143/144)(9/8) | — | WRONG (internal) | (7/6)(143/144)(9/8) = 1.303, not 1.130; the 9/8 replaces √(137/144). |
| 7.6.7 (20025) | m = nΔ: W 46.5, Z 52.8, H 72 = Z_BZ_A, t 100 = (7+3)²; m_t/m_H = 25/18 "explains" φ^(2/3) | — | FIT / WRONG | φ^(2/3) = 1.3782 ≠ 25/18 = 1.3889 (*check*). Lean: `φ^(2/3:ℝ) ≠ 25/18` (φ^(2/3) irrational or bounds). |
| 7.6.7 (20100) | Euler form: W n = 25.01, Z 25.27, H 25.94 | — | WRONG (numbers) | ln(m/m_e)/ln φ: W 24.87, Z 25.13, H 25.79 (*check*, 12-30). |
| 7.7.2 (20199) | FCC inversion r → −r; Σ_L = Σ_R, so θ = 0 exactly | `RH.ThesisCh8.Sept.Oh_facts` (−1 ∈ O_h, keeps neighbours); `RH.TurnHand.crystal_is_fair` (`Dec30/MassRule/TurnHand.lean`) | PARTLY | Symmetry gives ⟨Q⟩ = 0 at θ = 0, not θ = 0. θ is a parameter of the action. Lean-shaped: for a reflection-invariant Wilson law and Q odd under reflection, `wilsonExpectation (Q^odd) = 0`. |
| 7.7.3 (20218) | bulk preserves CP, hexagonal interface breaks inversion, so δ_CP ≠ 0 | `RH.TurnHand.crystal_no_mass` | WRONG | The hexagonal layer is centrosymmetric. `crystal_no_mass`: a relabel-invariant weight has real μ, so no hand from stacking alone (12-30). |
| 7.7.4 (20245) | "No axion will be found" | — | FIT | A prediction, not mathematics. |
| 7.8.2 L7.11 (20271) | r_p(e)/r_p(μ) = (1 + 3/144)/(1 − 3/144) = 147/141 = 1.04255 | — | FIT | Arithmetic true. 12-30: later electron measurements no longer show the difference. |
| 7.9.1, 7.9.5 (20321, 20429) | α_G = (m_e/M_P)² = φ⁻²¹⁴ = 1.752×10⁻⁴⁵, "<1%" | `RH.ThesisCh12.Stiffness.electron_rung`, `rung_stiffness` (`Jan01/ThesisCh12/Stiffness.lean`: shear/squeeze ratio φ⁻²¹⁴ at rung 107) | WRONG (number) | φ⁻²¹⁴ = 1.891×10⁻⁴⁵, 8% off (*check*, 12-30). Thesis ch. 12 uses (25/27)φ⁻²¹⁴ (see 9.1.1). |
| 7.9.3 (20342) | sin²θ_W = F₄/(Z_A+1) = 3/13; 13 = 2² + 3²; M_Z/M_W = √(13/10) = 1.140 | — | FIT | √(13/10) = 1.1402 against 1.1345 measured (*check*). "sin²θ_W = fraction that is EM" is mislabelled. |
| 7.9.4 (20410) | [v₁₁₁·v₁₁₀]² = 2/3 "Proof" of the β₀ screening factor | `two_thirds` | PROVED (geometry) | The link to quark screening is not proved. |
| 7.10.1 OS1 (20510) | Reflection positivity; "⟨ΘF*, F⟩ = ∫\|F\|²dμ ≥ 0 because \|F\|² ≥ 0" | `RH.OpenaiLawBridge.wilsonExpectation_reflection_nonneg` (`Dec24/OpenaiLawBridge/Slice.lean`); `RH.Propagator.line_reflection_positive` (`Dec31/OneLoop/NetworkMass.lean`); `RH.TransferCluster` SlicePair | PROVED (hypercubic Wilson law) | The chain's proof is wrong (12-30): ΘF·F is not \|F\|², and point inversion is not a hyperplane reflection. No FCC/O_h version: open if wanted. |
| 7.10.2 OS2 (20523) | discrete C₄, C₃, T generate a subgroup of SO(4) × R⁴ and become continuous in the limit | OpenAI `YMOSBridge.verifiedOS : OsterwalderSchraderAxioms 3` (`intake/raw/yangmills_ym/submissions/openai-20261028/checks/CompleteOS.lean`) | PROVED (OpenAI's continuum theory) / WRONG (chain) | The chain uses 3D O_h for 4D Euclidean invariance. The tree's existence is OpenAI's, tied to the tree lattice by `RH.OpenaiLawBridge`. |
| 7.10.3 OS3 (20538) | T = exp(−aH) self-adjoint and positive; H = −(1/a) ln T ≥ 0 | `RH.OpenaiLawBridge.transferKernel_nnKernel`; `RH.TransferCluster.uniformGap_iff_oneSided`, `spectral_cluster` | PROVED (hypercubic) | H ≥ 0 needs ‖T‖ ≤ 1 after normalising by the top eigenvalue; the chain omits that. |
| 7.10.3 (20555) | pentagon T_k = e^(2πik/5); T + T† = 2cos(2πk/5); at k = 1/2 it is 2cos(π/5) = φ | `RH.OpenEnd.Pentagon.plain_spectrum` {2, φ−1, −φ}, `twisted_spectrum` {−2, φ, 1−φ} (`Dec30/OpenEnd/Pentagon.lean`) | PROVED | 12-30: "k = 1/2" is the antiperiodic (spinor) ring. |
| 7.10.3 (20575) | H_φ = −(1/a) ln φ, so m_n ∝ φⁿ | — | WRONG (internal) | An eigenvalue φ > 1 gives H < 0, against OS3's H ≥ 0. Only n hops multiply by φⁿ (`twisted_spectrum`); the step count is an input (12-30). |
| 7.10.4 OS4 (20589) | E_min = (7/6)(ħc/a) = Δ; uniform in volume; survives the limit | as 7.6.5 row | PARTLY / WRONG (internal) | 7/6 = 1.167 ≠ 1.130 (7.6.5's own coefficient). The tree proves the uniform gap at strong coupling only. |
| 8.1.1 (20640) | n(+857) → p(+857) + e⁻(+428) + ν̄(−429); "+857 = +857 + 428 − 429" | — | WRONG (arith.) | 857 + 428 − 429 = 856 (*check*). |
| 8.1.1 L8.1 (20667) | 192 = Z_A·Z_B·(8/3) = 12·6·8/3; τ_μ = 192π³/(G_F²m_μ⁵) | — | PROVED (arith.) / FIT | Units missing: τ_μ = 192π³ħ⁷/(G_F²m_μ⁵c⁴·…). The pion "8 = Z_B + 2" is a fit. |
| 8.1.2 (20720) | AB stacking achiral, ABC chiral ("nut and bolt"); RH crashes at z ≈ 0.5 | `RH.TurnHand.crystal_no_mass`; `Oh_facts` (−1 ∈ O_h) | WRONG | FCC (ABC) has inversion (Fm3̄m, as §7.7.2 itself says), so it has no hand. The simulation is not a proof. |
| 8.1.2 (20756) | 3 layers ⇒ 3 generations; CP needs 3 | `RH.TurnCost.wave_step`, `rest_energies`, `loop_product` (`Dec30/MassRule/TurnCost.lean`) | PARTLY | Three positions give three waves and no fourth, and a loop phase needs three (12-30 item 1). Missing: a CP-odd invariant (Jarlskog) vanishes for 2 families and is generic for 3; matrix algebra, provable. |
| 8.1.3 (20830, 20856) | λ_W = ħc/m_W = 0.0025 fm; δ = a√(Z_B/Z_A) = 0.093 fm; E_interface = (12 − 6)E_unit | — | FIT | Arithmetic only. |
| 8.2.1 L8.2 (20881) | m_W/m_Z = φ^(1/10)/2^(1/4) = 1.04813/1.18921 = 0.88135, "0.001%" | — | WRONG (arith.) | φ^(1/10) = 1.049298; ratio 0.882351 against 0.881447 measured, 0.10% off (*check*). |
| 8.2.2 (20940) | sin²θ_W = 3/13 (tree); φ^(−8/5)/2 = 0.2311 (running) | — | FIT / WRONG (arith.) | φ^(−8/5)/2 = 0.23152 (*check*), 0.13% from 0.23122, not 0.05%. |
| 8.2.2 (20980) | α(M_Z) = α_weak(M_Z)·sin²θ_W | — | FIT (true) | e = g sin θ_W, the standard tree-level relation (definitional). |
| 8.2.3 L8.3 (21001) | G_F = G_F⁽⁰⁾(13/12)(1 + 3/Z_A²) | — | FIT | G_F⁽⁰⁾ is never defined. |
| 8.2.4 L8.4 (21061) | B = 26, k = 1: n = 649/26 = 24.96, m = 84.2 GeV (W, 4.7%) | — | FIT | = 84.15 (*check*). |
| 8.3.1 L8.5 (21155) | v = m_eφ²⁷(13/12)(1 + (9/8)φ/144) = 246.21 GeV; "φ²⁷ = 4.816×10⁵", elsewhere "196,418" | `RH.ThesisCh12.Numbers.lucas_binet` (φⁿ + ψⁿ = Lₙ) | FIT / WRONG (numerals) | φ²⁷ = 439204.000 (= (L₂₇ + F₂₇√5)/2; 196418 = F₂₇); the result 246.209 holds (*check*). Lean: `φ^27 = (439204 + 196418*√5)/2`. |
| 8.3.1 (21190) | B = 28, k = −5: 761/28 = 27.18, VEV 244.6 GeV | — | FIT | = 244.57 (*check*). |
| 8.3.2A (21246) | m_H = m_Z·137/100 = 124.93; m_H = 72Δ = 124.4 | — | FIT (α) | — |
| 8.3.2 L8.6 (21354) | m_H/m_Z = (13/6)·corrections = 1.37361 | — | WRONG | 13/6 = 2.167; the "corrections" would be ×0.634. |
| 8.3.3 L8.7 (21440) | m_t = m_Hφ^(2/3) = 172.62 GeV | `RH.ThesisCh7.top_over_higgs`, `share_rung_two`, `golden_rapidity` (`Dec30/ThesisCh7/TopPair.lean`) | PARTLY / FIT | The tree proves φ^(2/3) = exp(share·rapidity(φ²)) with share (1 + tanh(rapidity 2))/2 = 2/3. The mass identification is a fit (12-30: 172.56, inside errors). |
| 8.3.3A (21462, 21580) | m_t = 100Δ; "fourth generation > 100Δ violates unitarity, hence 3 generations" | — | FIT / WRONG | The unitarity claim is unsupported. y_t = √2m_t/v = 0.9914 is arithmetic. |
| 8.3.4 (21602, 21655) | 13 = 2² + 3²; "dodecahedron: 12 pentagonal faces + 1 centre = 13 vertices" | — | WRONG (geometry) | A dodecahedron has 20 vertices. 13 = Z_A + 1 = F₇ is arithmetic. |
| 8.4.1 L8.8–L8.10 (21691–21736) | sin θ₁₂ = (φ² + 1/12)/12 = 0.22511; sin θ₂₃ = (6/144)(1 + (9/8)/144) = 0.04199; sin θ₁₃ = λ³(1/3)(1 − 3/144) = 0.00374 | — | FIT | Values confirmed (*check*: 0.225114, 0.041992, 0.003736). |
| 8.4.3 L8.11 (21846) | δ_CP = π(1 − 1/φ) = π/φ² = 68.75° | `RH.Thesis.Framework.YangMills.two_sub_phi` (2 − φ = 1/φ²) | PROVED (identity) / FIT | 1 − 1/φ = 1/φ² follows from `two_sub_phi` and `Real.inv_gold`. The phase match is a fit. |
| 8.4.3 (21860) | "Pentagon has inherent handedness (cannot be superimposed on mirror image)" | `plain_spectrum` (the ring's reflection symmetry) | WRONG | A regular pentagon has 5 mirror axes (D₅) (12-30). |
| 8.4.3 (21880) | J ≈ (φ²/Z_A)(Z_B/Z_A²)sin(π/φ²) ≈ 0.0088 against 3.04×10⁻⁵ "order of magnitude match" | `RH.FamilyCoupling` Phase.lean (`phase_is_ratio`, `kappa_of_phase`) | WRONG | About 300× off (12-30). |
| 8.4.4 (21960) | Pentagonal bipyramid: 7 vertices (144 − 7 = 137), h/R = 1/φ, dihedral 138.19° = icosahedron's | — | OPEN (geometry) / FIT (137) | Provable: an equilateral J₁₃ has V − E + F = 7 − 15 + 10 = 2, and its apex-edge dihedral equals the icosahedron's arccos(−√5/3). |
| 8.4.4b (22020) | δ_CP/72° = 0.955 ≈ 1 − 1/Z_A²; deficit 3.25° = 72°/144 | — | WRONG | 0.9549 ≠ 0.9931; 72/144 = 0.5°, not 3.25° (*check*). |
| 8.4.4b (22060) | "π/φ² = πψ/φ = π(−ψ²) using ψ² = ψ + 1 = φ", with ψ = φ − 1 = 1/φ | — | WRONG (algebra) | (1/φ)² = 1 − 1/φ, not ψ + 1 = φ; the sign in π(−ψ²) is wrong. |
| 8.4.4b (22090) | "J₁₃ has 13 vertices (F₇ = 13)" | — | WRONG | J₁₃ has 7 vertices (the chain's own §8.5.1). |
| 8.5.1–8.5.3 L8.12–L8.14 (22178, 22255, 22333) | sin²θ₁₂ = 4/13 − (9/8)/12³ − (φ−2/3)/12⁴ = 0.30700; sin²θ₂₃ = 11/20 − (φ−7/6)/144 − φ/12³ = 0.54593; sin²θ₁₃ = 1/45 − (17/8)φ/12⁴ − 27/12⁵ = 0.02195 | — | FIT | Values confirmed (*check*: 0.306995, 0.545929, 0.021948). The corrections are chosen terms. |
| 8.5.3 (22400) | "predicted θ₁₃ before the 2012 measurement" | — | WRONG (claim) | The document is dated January 2026. |
| 8.5.4 (22470) | Δm²₃₁/Δm²₂₁ = F₇²/F₅ = 169/5 = 33.8 | — | FIT | — |
| 8.5.4–8.5.5 (22500, 22569) | neutrinos at n < 0; seesaw n_ν = 2n_D − n_R; "n_boundary = −18"; "Dirac neutrinos impossible" | — | FIT | The seesaw exponent is a log identity; the rest is not mathematics. |
| 8.6.3 (22785) | G = (ħc/m_e²)φ⁻²¹⁴[1 + c₂/Z_A²]⁻², c₂ = Z_B − 1/φ² = 4 + φ | `two_sub_phi` (gives 6 − 1/φ² = 4 + φ) | PROVED-able (identity) | Lean: `6 - (φ^2)⁻¹ = 4 + φ`, from `two_sub_phi`. |
| 8.6.4 (22798) | table: 9/8 = F₄²/F₆, φ − 2/3, 7 = 2F₄ + 1, 4 + φ, 17, 11/12 "same across forces" | `vacuum_impedance_nine_eighths`, `RH.ThesisCh12.Numbers.depths` | FIT (α) | The integers are proved; "same across forces" is not. |
| 8.6.5 (22875) | 1/(α/π) = 430 ≈ 428; QED series "terminates at 428 nodes" | — | FIT (α) / WRONG | π/α = 430.5; the QED series is asymptotic and does not terminate. |
| 8.6.6 (22882) | three generations = three colours = "three perpendicular planes" | `RH.TurnCost.wave_step` | WRONG (geometry) | The {110} planes are at 60°, not perpendicular. The tree's three comes from the layer period. |
| 8.6.9 Step 1 (22965) | Σ(φ(x+a) − φ(x))²/a → ∫(∂φ)²dx | `RH.GravityLaw.FreeString.continuumCore` (Dec30/FreeString: lattice → free field) | PARTLY | Missing general statement: for φ ∈ C¹[0,L], `Σ_{k<N} (φ(x_{k+1}) − φ(x_k))²/h → ∫₀ᴸ φ'²` as h = L/N → 0. Riemann sum plus MVT. |
| 8.6.9 Step 2 (22985) | U_μ = exp(iaA_μ); plaquette P ≈ exp(ia²F_μν); Re(1 − P) ≈ ½a⁴F², so S → ∫½F² | `RH.OpenaiLawBridge` (Wilson law); `Dec31/CurvatureGap/OneLink.lean`; `RH.Snap.dirac_snap` | OPEN (as a limit) | Lean-shaped: for smooth abelian A, `Re(1 − exp(i·∮_plaq A)) = ½a⁴F₁₂(x)² + O(a⁵)` (Stokes on the square plus cos expansion). The non-abelian version needs BCH. |
| 8.6.9 (23010) | e² = 4πα "from 3×46 − 1" | 12-30: 46 points per colour plane within r² ≤ 44 (*check*) | FIT (α) | The radius is chosen (12-30). |
| 8.7.1 L8.15 (23067) | Z_A = 12 = 8 + 3 + 1 = dim SU(3) + SU(2) + U(1); "8 links face-sharing, 3 edge, 1 body diagonal" | `RH.ThesisCh8...framework_gauge_total`, `framework_gauge_total_tree`, `gauge_decomposition` (FrameworkGauge.lean); `twelve_neighbours` (6 + 3 + 3) | PROVED (arith.) / WRONG (geometry) | The contacts split 6 + 3 + 3, not 8 + 3 + 1 (12-30). |
| 8.7.2 (23113) | 22 SM parameters at 0.007% from {12, 6, φ} | — | FIT | — |
| 8.7.3 (23160) | g₂ from sin²θ_W = 1/4 − 1/Z_A; g₃ from α_s = F₄/Z_A; α = (Z_A² − 7)⁻¹ | — | WRONG (internal) | 1/4 − 1/12 = 1/6 ≠ 3/13; F₄/Z_A = 1/4 ≠ 0.118. |
| 8.7.3 (23175) | λ = (π/24)(1 − 2/Z_A²) = 0.129 | — | FIT | = 0.129082 against m_H²/2v² = 0.129074 (*check*); close. |
| 8.7.4 (23256) | 27 = 3³ = F₄³ φ-steps; 13/12 = F₇/Z_A | — | FIT | Arithmetic only. |
| 8.7.5 (23291) | top N ≈ 0 "surface fermion"; e 107, μ 96, τ 90 | — | FIT | 12-30: 96 and 90 are on no rung. |
| 8.8.3–8.8.4 (23408, 23428) | "α⁻¹ = 137 closed-path modes"; shell-n correction = n-loop diagram | — | FIT (α) | 12-30: "the loop map is a list, not a derivation". |
| 8.8.5 (23449) | QED a_e at 5 loops: 12,672 diagrams | — | FIT (true fact) | — |
| 8.8.8–8.8.9 (23512, 23536) | cutoff k = π/a; ħc/a ≈ 1.5 GeV "is the QCD scale"; α⁻¹(M_Z) ≈ 128 from shells 10–12 | — | FIT | — |
| 9.1.1 L9.1 (23582) | G = (ħc/m_e²)φ⁻²¹⁴[1 + (4+φ)/144]⁻², "= 0.9886"; "φ⁻²¹⁴ = 2.75×10⁻⁴²"; "ħc/m_e² = 2.43×10⁻¹² m" | `RH.ThesisCh12.Numbers.planck_from_alphaG` ((m_e/m_P)² = (25/27)φ⁻²¹⁴ ⇒ m_P = m_eφ¹⁰⁷√(27/25)) | FIT / WRONG (numerals) | The correction is 0.92631, not 0.9886. φ⁻²¹⁴ = 1.891×10⁻⁴⁵. The product 1.75147×10⁻⁴⁵ is 0.02% from α_G = 1.75181×10⁻⁴⁵ (*check*, 12-30). The ch. 12 factor 25/27 = 0.92593 is the same correction to 4×10⁻⁴. |
| 9.1.2 L9.2 (23650) | 107 = 11² − 14 = 36F₄ − 1 = 2F₁₀ − F₄ = 2N − 1 (N = 54 = (12+6)·3 = F₁₀ − 1); −214 = −72·3 + 2 | `RH.ThesisCh11.Tables.depth_three_routes` (`Jan01/ThesisCh11/Tables.lean`); `RH.ThesisCh12.Numbers.depths` | PROVED (arith.) | Missing pieces (`decide`): `11^2 - 14 = 107`, `2*54 - 1 = 107`, `216 - 2 = 214`. Memory: 107 is not derived. |
| 9.1.3 (23750) | mode ratio 137/7 ≈ 20; φ²¹⁴ ≈ 3.64×10⁴⁴ | `RH.ThesisCh12.Stiffness.rung_stiffness`, `proper_equal` | FIT (α) / PARTLY | The stiffness ratio φ^(−2n) is proved for the tree's modular-table stiffness. φ²¹⁴ = 5.29×10⁴⁴ (*check*, from 1/1.891e−45). |
| 9.1.4 (23860) | 6+1 boundary Kerr BHs; connectivity 100% / 25% / 0%; 6/7 forward | — | FIT | Simulation. |
| 9.1.4 (23960) | H(6/7, 1/7) = 0.59 bits; "information loss 0.41 bits = 2nd law" | `RH.ShannonGravity.shannon_le`, `shannon_eq_iff` (`Dec30/ShannonGravity/ShannonGravity.lean`) | PROVED (number) / FIT | H = 0.59167 bits (*check*). Missing: `shannon ![6/7, 1/7] < log 2` (from `shannon_eq_iff`). The "2nd law" reading is not mathematics. |
| 9.1.4 (23985) | 47 = 6·7 + 5 = 4·12 − 1; (5/7)⁴⁷ and φ⁻⁴⁷ "both ~10⁻¹⁰" | `RH.ThesisCh12.Numbers.odd_power_sum` (L₈ = 47), `norm_phi_odd` | PROVED (arith.) / WRONG | (5/7)⁴⁷ = 1.36×10⁻⁷ and φ⁻⁴⁷ = 1.51×10⁻¹⁰, about 900× apart (*check*, 12-30). |
| 9.1.5 L9.3 (24028) | M_P = m_eφ¹⁰⁷·√corr, "φ¹⁰⁷ = 2.39×10²¹", √corr = 1.005, 0.08% | `planck_from_alphaG` | WRONG (numerals) | φ¹⁰⁷ = 2.2997×10²² and M_P/m_e = 2.3892×10²² (*check*), so √corr = 1.0389 = [1 + (4+φ)/144] (consistent with L9.1), not 1.005. |
| 9.1.5 (24070) | "QCD scale φ⁻¹⁴ below Planck, 93 steps below the electron"; Δm²₃₁/Δm²₂₁ = φ⁹³/φ¹⁴ | — | WRONG | Λ_QCD is above m_e (φ¹⁴ m_e/2); φ⁷⁹ ≠ 33.8. |
| 9.1.5 (24090) | ℓ_P = (ħ/m_ec)φ⁻¹⁰⁷ | `planck_from_alphaG` (mass form) | PARTLY | Missing: `m_P = m_e φ^n → ħ/(m_P c) = (ħ/(m_e c))·φ^(-n)`, one line. |
| 9.2.1–9.2.3 (24112–24430) | g_μν = window-alignment field; h ~ GM/(rc²); geodesics from stationary action; e^(inπ/5) = 1 iff n = 10k | `RH.InversionPath.golden_root_pow` (Xᵈ = 1 ⇔ 5 ∣ d for primitive 5th roots), `golden_divides_iff` | PARTLY | Missing: `cexp(I*π*n/5) = 1 ↔ 10 ∣ n` (`Complex.exp_eq_one_iff`). The window metric puts the bias in by hand (12-30). |
| 9.2.3 (24385) | photon 429·(2π/143) = 6π closes; electron 428·(2π/143) = 5.986π does not | `photon_closure_vendored` (Oct31/ThermoCore, `Solutions/S_Thermo47_photon_closure.lean`); `RH.TurnCost.closes_iff`, `mass_of_phase`; `RH.MassRule.balanced_is_rest`, `one_colour_is_light` | PROVED | 12-30: on the tree's lattice 143+143+143 is a body at rest and one colour repeated is light, so photon and mass are the wrong way round. |
| 9.2.4 (24434) | Einstein equations from lattice elasticity; GW at c | `RH.GravityLaw.EinsteinLimit.rootIIJoint`, `rootIIVacuum` (`Dec30/EinsteinLimit/Vacuum.lean`; `Jan01/UnfoldedMomentum/JointVac.lean`), `everySolution_rate`, `onlySolutions_rate` | PARTLY | The tree proves it for Gowdy vacuum on the circle of tables as ħ → 0 (Root II, no hypothesis). The chain's elasticity → G_μν has no Lean. Open forms: `RootII`, `RootIIRen` (points to ∞ at fixed ħ). |
| 9.2.4 (24490) | vacuum ∇²h = 0 ⇒ h ~ 1/r (Newton) | — | OPEN | Radial harmonic functions on ℝ³∖0 are a + b/r: `∀ f : ℝ → ℝ, (r²f')' = 0 on (0,∞) ↔ ∃ a b, f = a + b/r`. |
| 9.2.5 L9.7 (24581) | Poisson ν = 0.5 ⇒ light bending 2× Newtonian (1.75″) | `RH.ThesisCh12.Numbers.poisson_incompressible` (ν → 1/(d−1) as K → ∞); `RH.JitterbugSprings.poisson_values`, `central_not_incompressible` (central springs: ν = 1/3 on the FCC contacts, 1/(d+1) on a 4-design, never 1/2; join 894) | PARTLY / WRONG (internal) | The tree proves ν → 1/2 in 3D. The chain's "g_yy = 0.5, spatial factor 1.0" does not follow. Open: deflection = 2(1+γ)GM/(bc²), and γ = 1 from the model; no Lean. |
| 9.3.1 (24690) | hierarchy = C_compress/C_shear; "2² + (√5)² = 3²" | `rung_stiffness`, `proper_equal` | PARTLY / PROVED (arith.) | — |
| 9.3.2 (24713) | M_P = m_eφ¹⁰⁷ and "M_Planck/Λ_QCD = φ¹⁰⁷"; N = 54 e-folds | `depth_three_routes` | WRONG (internal) | Both cannot hold, since Λ_QCD ≠ m_e. |
| 9.3.3 (24768) | Ω_Λ = (13/19)[1 + (9/8)/144 + φ/12³] = 0.68478 | ThesisCh12 Numbers (Ω_Λ = 13/19 labelled speculative) | FIT | 12-30: dark energy's share changes with time. |
| 9.4.1–9.4.2 L9.5, L9.6 (24834, 24879) | P_time = 1 − 2GM/r (factor 2 from Poisson); g₀₀ = −(1 − r_s/r); horizon at r_s = 2GM | `YangMills.KerrOrbits.schwarzschild_horizon_vendored` (`Vendor/Nov17/KerrOrbits.lean`: kerrHorizon M 0 (2M) = 0), `schwarzschild_orbit_vendored` (photon sphere 3M) | PROVED (horizon) / FIT (derivation) | 12-30: the bias GM/r is put in, so Schwarzschild is put in. Table row r/r_s = 0.5 gives −1, not 0 (clamped). |
| 9.4.2 Kerr (24910) | r± = M ± √(M² − a²); extremal r₊ = r₋ = M; ergosphere M + √(M² − a²cos²θ) | `YangMills.KerrOrbits.horizon_factor_vendored` (r² − 2Mr + a² = (r − x)(r − y)), `ladder_eq_four_iff_vendored` (equality ⇔ x = y); ergosphere: `Vendor/Nov22/ErgoTemp.lean` | PROVED | — |
| 9.4.2 L9.4 (24967) | (Z_A + 1/φ)(1 − 1/(φZ_A²)) ≈ 4π, 0.02% "essentially exact"; φ − 1 = 1/φ | `Real.inv_gold` / `two_sub_phi` for φ − 1 = 1/φ | FIT / WRONG as identity | = 12.563879 against 4π = 12.566371 (*check*). Lean: `(12 + φ⁻¹)*(1 - (φ*144)⁻¹) < 4*π` (bounds from `Real.pi_gt_d6`). |
| 9.4.2 (25010) | "S_BH ~4.7% higher", δA ~ 12.6ℓ_P², Hawking T 0.02% correction | `RH.ShannonGravity.area_is_shannon`, `area_ne_log` | FIT | 0.02% and 4.7% contradict each other. |
| 9.4.2 L9.5b (25058) | R = ℓ_Pφ⁸⁹ = 0.0643 fm; a = 2R = 0.131 fm; r_QCD = ħc/Λ = 0.909 fm = 7a | — | FIT | 12-30: a = 0.12866 fm; 7 × 0.131 = 0.917. |
| 9.4.3 (25130) | information stored in 137 window states per node; Page curve open | `RH.ShannonGravity.gravity_carries_area_iff`, `RH.CompressionJoin` `squeeze_loses`, `code_iff` (`Jan01/CompressionJoin/Squeeze.lean`) | PARTLY | The tree has states with entropy A/4 and a lossy-compression bound. The chain itself lists Hawking radiation and the Page curve as open. |

### Most provable next, and what each joins to
1. **The su(3) structure constants** (`[λa, λb] = 2i f_abc λc`, with `f₁₂₃ = 1`, `f₄₅₈ = f₆₇₈ = √3/2`, …). Same entrywise proof as `gm_orth` in `Dec31/ThesisCh8/Lie.lean`. It closes §7.1.1 Step 3 and finishes the Gell-Mann block there (`gm`, `jacobi`, `casimir_fund`).
2. **Strong CP as a theorem** (§7.7.2): under a reflection-invariant Wilson law, any observable odd under the reflection (the topological charge) has expectation zero. This joins to `RH.OpenaiLawBridge` (`reflectConfig`, `wilsonExpectation`) and `RH.ThesisCh8.Sept.Oh_facts`. It is the true content of "θ = 0 by inversion", stated as ⟨Q⟩ = 0 at θ = 0.
3. **Abelian plaquette → ½a⁴F² + O(a⁵), and the lattice-gradient Riemann sum → ∫φ'²** (§8.6.9). These join the Wilson weight in `RH.OpenaiLawBridge` and `Dec31/CurvatureGap/OneLink.lean`, and `RH.GravityLaw.FreeString.continuumCore`. This is the "Dirac–Maxwell" continuum step Snap (join 770) stops short of.
4. **The golden arithmetic errors, stated correctly:**
   - `φ^27 = (439204 + 196418√5)/2` via `lucas_binet`;
   - `6 − 1/φ² = 4 + φ` and `1 − 1/φ = 1/φ²` via `two_sub_phi`;
   - `(1 + (4+φ)/144)⁻² ≠ 0.9886`, set beside ch. 12's 25/27 in `planck_from_alphaG`;
   - `|F₁₂/φ − F₁₁| = φ⁻¹¹`;
   - the 4π inequality.
   All are `norm_num`/Binet jobs in `Jan01/ThesisCh12/Numbers.lean`'s style, and they settle the G/M_P rows.
5. **The Yang–Mills gap at weak coupling**: `SmallBox N β` at large β, then its transport along OpenAI's family. This is the only real open step behind §7.6.5 and §7.10.4. It joins `RH.PatchWide.uniformGap_wide`, `RH.TransferCluster.uniformGap_iff_oneSided` and `RH.CurvatureGap.gap_ranges`.
6. **Smaller items, all finite checks:**
   - Newton's 1/r as a + b/r (§9.2.4);
   - the intersection-line fix (§7.1.1);
   - `857 + 428 − 429 = 856` (§8.1.1);
   - no FCC shell has 35 points (§7.1.7), next to `RH.ColourStack.twelve_neighbours`.


### Part 5

#### Derivation chain, lines 25234–33479 (Level 10, Appendices A–S): the work list

Read in full, lines 25234–33479. I checked every number with a `python3` one-liner. The verdicts of `dag/plans/2026-12-30_derivation_chain_reading.md` (shortened to "reading") are cited where they apply. All α work is speculative. The values of the physical constants are fits; the identities with integers and φ are mathematics.

| § (line) | the chain's claim (exact formula/words) | tree Lean (names, files) | status | what to prove / note |
|---|---|---|---|---|
| 10.1.1 (25246) | `Ω_Λ = F₇/(Z_A+Z_B+1) = 13/19 = 0.6842` | `RH.ThesisCh12.Numbers.budget` (`13/19 + 6/19 = 1`, Jan01/ThesisCh12/Numbers.lean); `Framework.YMClosure.KreinMassGap.omega_lambda_denom` (`19 = H(167)+σ₁ = 15+4`, Nov17/…/KreinMassGap.lean); `RH.ThesisCh12.TimeMirror.sector_dims` (`N₊(167) = 13`); `RH.ThesisCh12.Joins.self_loops` (`σ₁ = 4`) | PARTLY / FIT | The arithmetic is proved. The tree also reads 13/19 from level 167: `N₊(167)/(dim + tr B₂(167)) = 13/(15+4)`. Missing join, one statement on `RH.FillM8.c167`: `(#W-even : ℚ)/(card + trace B₂) = 13/19`. The match to Planck's 0.6847 is a FIT. The reading says the share changes with time (next row). |
| 10.1.1 (correct form) | "the ~68% dark energy, ~32% matter split" taken as a fixed ratio | `RH.GravityLaw.Friedmann.IsUniverse` (Dec24/GravityLaw/Friedmann); `RH.TwistedTime.exists_complexUniverse` | OPEN | What can be proved: on a Friedmann universe with `λ > 0` and dust or radiation, `Ω_Λ(t) = λa²/(3H²)` is strictly increasing and takes each value in `(0,1)` exactly once. So 13/19 picks out a moment, not a law (reading, §10.1–10.5). |
| 10.1.1 (25262) | shell-corrected `Ω_Λ = (13/19)[1 + (9/8)/Z_A³ − (17/8)φ/Z_A⁴] = 0.6845` | none | FIT | Checked: 0.684543. The coefficients are picked from the same menu as α (reading, α paragraph). |
| 10.1.1 (25313) | `(17/8)φ = (9/8)φ + φ` | none | OPEN (trivial) | A `ring` fact. List it only if the correction is kept. |
| 10.1.1 (25285) | "same 13" in `φ^(144/13)`, `sin²θ_W = 3/13`, `13/19` | `RH.ThesisCh12.Numbers.depths`, `counts` | FIT | Numerology across sectors. Nothing to prove beyond the integers. |
| 10.1.3 (25440) | `13 = 2² + 3²`, "this IS the Pythagorean triple 5² = 3² + 4²" | Mathlib `Nat.fib_two_mul_add_one` (`F(2n+1) = F(n+1)² + F(n)²`) | PROVED (identity) / WRONG (triple) | `13 = F₇ = F₄² + F₃²` is Mathlib's identity at `n = 3`. The triple that belongs to it is not (3,4,5): Euclid's formula with `m = 3, n = 2` gives `(5, 12, 13)`, so `5² + 12² = 13²`. It contains `Z_A = 12 = 2·2·3`. One-line Lean: `5^2 + 12^2 = 13^2`. |
| 10.1.4 (25481) | CC problem "solved": `Λ ~ (13/19) ρ_lattice`, "10^120 resolved" | `RH.FrontierDeSitter` `hubble` (certified vacuum range, Dec21/FrontierDeSitter/VacuumUniverse.lean) | FIT | A share of modes sets no density scale. `ρ_lattice` is never computed, so no statement follows. |
| 10.2.1 (25565) | `η_B = [4 + F₄/(4Z_A)] φ^(−47) = 4.0625 φ^(−47) = 6.115×10⁻¹⁰` | `RH.ThesisCh12.Numbers.budget` (`4 + 3/48 = 65/16`); `Thermo47.forty_seven_cubic_vendored` (`47 = 4·12 − 1`, Oct31/ThermoCore.lean) | PROVED (integers) / FIT (value) | Checked: 6.115e-10. The prefactor arithmetic and 47 are proved; the value is a fit. |
| 10.2.1 (25585) | 47 has "TWO independent derivations": `4Z_A − 1` and `6·7 + 5` | `Thermo47.forty_seven_cubic_vendored`; `RH.ThesisCh12.Numbers.counts` (`3·4+3·5+4·5 = 47`, `8² − 17 = 47`) | PROVED (arithmetic) | Both are integer identities. Add what the tree has: `47 = L₈ = φ⁸ + φ⁻⁸` (`Thermo47.forty_seven_golden_vendored`, `lucas_values_vendored`), and `47 = T₃` doubling `3 → 7 → 47 → 2207` (`cheb3_values_vendored`). |
| 10.2.2 (25645) | `k_B = m_e φ^(−47) (19/17)[1+…] = 8.6175×10⁻⁵ eV/K` | `Framework.YMClosure.KreinMassGap.boltzmann_prefactor_denom` (`19/17 = (H+σ₁)/H(197)`) | WRONG (dimension) / FIT | `m_e φ^(−47)` is an energy; `k_B` is energy per kelvin. Its value in eV/K depends on what a kelvin is, fixed exactly since 2019 (reading, §10.1–10.5). There is no statement to prove. |
| 10.2.3 (25686) | "same exponent 30 orders apart", `P < 10⁻⁶` | — | FIT | Not mathematics. |
| 10.2.4 (25771) | `47 = 4·Z_A − 1`; `17 = 6F₄ − 1`; `19 = Z_A+Z_B+1` | `Thermo47.forty_seven_cubic_vendored`; `RH.ThesisCh12.Numbers.depths` (`12 + 6 − 1 = 17`) | PROVED | Integers. |
| 10.2.5 (25862) | `−47 × 72° = −3384° = −9·360° − 144°`, residual 216° | `RH.InversionPath.golden_root_pow`, `golden_divides_iff` (Dec24/InversionPath/Degree25.lean) | PARTLY | The tree's theorem: `n·72°` closes iff `5 ∣ n`. Missing one-liner: for `X⁴+X³+X²+X+1 = 0`, `X^(−47) = X³`, since `−47 ≡ 3 (mod 5)`; 3·72° = 216°. |
| 10.2.5 (25885) | `47 + 89 + 1 = 137`; `47 = 2F₈ + 5 = F₅ + 2F₈`; "fourth Fibonacci-adjacent prime" | `Thermo47.alpha_backbone_vendored` (`144 − 7 = 137`) | PROVED (arithmetic) / WRONG ("adjacent prime") | The sums are `norm_num`. "Fibonacci-adjacent prime" has no definition. 47 is the Lucas number `L₈` (tree). |
| 10.2.5 (25950) | cascade `(5/7)^47 ≈ 10⁻⁷` and `φ^(−47) ≈ 10⁻¹⁰`, "BOTH give 47" | — | WRONG (as one number) | `(5/7)^47 = 1.36e-7`, about 900 × `φ^(−47)` (reading, §9.1.4). |
| 10.2.5 (25961) | `m_e φ^(−47) = 7.7×10⁻⁵ eV` "IS the thermal quantum at T ≈ 1 K" | `RH.ThesisCh12.Numbers.norm_phi_odd` (`N(φ^(−47)) = −1`), `half_depth` | FIT | The norm fact is proved. The kelvin identification is a unit choice. |
| 10.3.1 (25994) | acoustic peaks "from lattice modes", `a ~ 0.131 fm × (1+z)` | — | FIT | Qualitative. Nothing states a peak position. |
| 10.3.2 (26093) | `n_s = 1 − 2/N = 1 − 2/54 = 0.963` | `RH.ThesisCh12.Numbers.inflation` (`1 − 27/28 = 1/28`: the thesis has `n_s = 27/28`); intake `Framework/Cascade/SpectralIndex.lean` (`by sage` = sorry) | OPEN / FIT | The chain (26/27 = 0.96296) and thesis ch. 12 (27/28 = 0.96429) give two different `n_s`. Lean-shaped: for Starobinsky's `V = (1 − e^(−√(2/3)φ))²`, at `N` e-folds `n_s = 1 − 2/N + O(N⁻²)` and `r = 12/N² + O(N⁻³)`. The "ε = 1/N" the chain uses does not give `1 − 2/N`. |
| 10.3.3 (26165) | `r = (16/N)(Z_B/Z_A)³ = 0.037` | — | WRONG | BICEP/Keck 2021 excludes it (`r < 0.036`), as the chain admits. `(1/2)³` is put in by hand. Starobinsky at `N = 54` gives `r = 12/54² = 0.0041`. |
| 10.4.1 (26260) | `N = (Z_A+Z_B)F₄ = 18·3 = 54` e-folds; `ε = 1/54` | `RH.ThesisCh12.Numbers.inflation` | FIT | `18 = L₆` (Lucas; `RH.ThesisCh11.QM.lucas_values`: `luc 6 = 18`). The e-fold count is not derived. |
| 10.4.1 (26283) | `M_P = m_e φ^(2N−1) = m_e φ^107`, `G ~ φ^(−4N+2) = φ^(−214)`, `107 = 2·54 − 1` | `RH.ThesisCh12.Numbers.planck_from_alphaG` (`(m_e/m_P)² = φ^(−214)·25/27 ⇒ m_P = m_e φ^107 √(27/25)`); `RH.ThesisCh12.Stiffness.electron_rung`, `rung_stiffness` (shear/squeeze `= φ^(−2n)`); `RH.GoldenLadder.ladder_length` (Planck on rung 53) | PROVED (conditional algebra) / FIT | Without correction `m_e φ^107 = 1.168e19 GeV` against 1.2209e19 (4.4% low). With the `√(27/25)` of ch. 12 it fits. The tree explains the factor 2 in 214 = 2·107 as the square in the hyperbolic metric (`Stiffness`). |
| 10.4.1 (26290) | "54 inflation e-folds IMPRINTED in the electron's first shell (54 nodes)" | — | FIT | The shell count `[1, 54, 194, 179]` is asserted, never computed. |
| 10.4.2 (26299) | exit at `a → 0.131 fm`; reheating | — | FIT | Qualitative. |
| 10.4.3 (26377) | Big Bang = 2D→3D, `Z_B = 6 → Z_A = 12`, no singularity; cyclic universe | `RH.ThesisCh12.Bounce.dust_solution`, `turning_unique`, `bounce_curvature` (Jan01/ThesisCh12/Bounce.lean); `RH.ThesisCh12.FreeFloor.bounce_free`; `RH.TwistedTime.twisted_iff_never_turns` (Dec28/TwistedTime); `RH.Propagator.potential_det`, `twisted_iff_circle`, `recollapse_iff_boost` (git HEAD Dec31/OneLoop/UniverseTransfer.lean, join 765); `RH.LightTravel.taub_no_horizon` | PARTLY | The tree has regular bounces: conditional on an inserted stiff `−S a⁻⁶` term, the curvature stays finite at the bounce. It also has Boyle–Turok universes that never turn, and the horizon question. Missing: a source that gives `−S a⁻⁶` from the lattice. Lean-shaped: the 2D interface as the `a → 0` limit of the tree's FCC slab, with the coordination going `6 → 12` as the layer spacing `d: 0 → a`. |
| 10.4.3 (26498) | horizon problem: "everything WAS connected on 2D" | `RH.LightTravel.era_bounds`, `taub_no_horizon` (Dec30/LightTravel) | PARTLY | Whether a horizon exists is a question about light's reach. The tree has it for Bianchi IX and Taub; Brehm Q 7.1 is open there. |
| 10.5.1 (26557) | `H₀(local)/H₀(CMB) = (Z_A+1)/Z_A = 13/12 = 1.0833`; measured 73.0/67.4 = 1.0831 | — | FIT | The arithmetic is right. App. B (28985) quotes "measured 1.091" for the same ratio, which contradicts this. In one Friedmann universe `H₀` is a single number, so no theorem relates two values of it. |
| 10.5.2 (26660) | `H₀(z) = H₀(CMB)[1 + f(z)/Z_A]` | — | FIT | `f` is unspecified. |
| 10.6.0 (26687) | antimatter = opposite temporal winding, dark matter = ⊥ axis, neutrino = `n < 0`; "three independent degrees of freedom" | `RH.TurnHand.every_turn`, `crystal_is_fair` (Dec30/MassRule/TurnHand.lean); `RH.ColourStack.twelve_neighbours` | OPEN | Lean-shaped: on the tree's FCC steps, the windings about `[111]` and about an axis ⊥ `[111]` give commuting and independent ℤ-charges. Either way, a ⊥ winding needs an axis the tree does not single out: `crystal_is_fair` says the crystal's mirrors leave no hand. |
| 10.6.2 (26855) | Mills: `E₁ = Z_A/3 Ry = 4 Ry`, `E₂ = 2(9/8)(Z_A/3) = 9 Ry`, `T = 107 K`, pairing `2/(Z_A+Z_B−3) = 2/15` | — | FIT | Rests on unreplicated hydrino data (reading, §10.6). `107 K = n_e` mixes a unit with an exponent. |
| 10.6.3 (26927) | hybrid H₂ at 54.4 eV, dark H₂ at 122.8 eV = 9 Ry | — | FIT | 9 Ry = 122.45 eV. The 122.8 is 9.02 Ry. |
| 10.6.4 (26949) | lifetime `exp(2000) × hours ~ 10^867 yr` at 3 K | — | WRONG (minor) | `0.5 eV/kT(3 K) = 1934`, not 2000, so the lifetime is `≈ e^1934` hours. The conclusion survives. |
| 10.6.5 (26970) | `m_DM = m_e φ^(−33) = 64.8 meV`, `−33 = −3(Z_A−1)`; "~10⁻⁶ lighter than electron, ~10⁴ heavier than neutrino", "warm" | — | FIT / WRONG (comparisons) | Checked: 64.84 meV. But `m_e/m_DM = 7.9e6`, and 64.8 meV is about 1.3 × a 50 meV neutrino, not 10⁴. A meV relic is hot, not warm (cold in 10.6.11). It is also called "hydrogen", which weighs ~1 GeV. |
| 10.6.6 (27002) | recombination "T ~ 10⁶ K", dark share 1/6 | — | WRONG / FIT | Recombination is at ~3000 K. |
| 10.6.8 (27065) | `144 = F₁₂ = Z_A²`; 137 windows + 7 boundary; ratio 137/7 = 19.6 | `RH.FibSquares.fib_isSquare_iff`, `square_closure` (Dec30/FibSquares); `RH.TwinLink.fib_twelve`; `RH.Thesis…FrameworkAlpha.backbone_137` (`NB₆ − b = 137`, `NB₆ = 144` from B₂(167), `b = 7` from the discriminant of `X² + X + 2`, Dec31/ThesisCh6/FrameworkAlpha.lean); `RH.AlphaNetwork.alpha_from_network` | PROVED (integers) / speculative (α) | The tree derives `144` and `7` from the level-167 network, not from a cavity. All α work is speculative. |
| 10.6.9 (27111) | `Ω_DM/Ω_b = (Z_A−1)/2 = 11/2 = 5.5`, measured 5.4, 2% | — | FIT | Planck 2018 gives `Ω_c h²/Ω_b h² = 0.1200/0.02237 = 5.36 ± 0.07`, so 5.5 is about 2σ off. |
| 10.6.9 (27160) | table: Koide `(Z_A−4)/Z_A = 8/12 = 2/3` | `RH.FamilyCoupling.koide_of_contacts`, `koide_iff` (Dec31/FamilyCoupling/Broken.lean) | PROVED (with shares put in) | The tree proves Koide's 2/3 from the contact shares 6/12 in-layer. The inputs are named in the statement (reading, item 1). |
| 10.6.10 (27180) | `107° = 120° − 13°`; "107 = Z_A² − Z_A − Z_B − Z_B − Z_B − 17" | — | WRONG | `144 − 12 − 18 − 17 = 97`, not 107. The degrees-versus-exponent identification is numerology. |
| 10.6.10 (27239) | ghost 118°: "2° = Z_A/Z_B" | — | FIT | Numerology with units. |
| 10.6.11 (27291) | Mills transitions `(p²−1)·13.6 eV`: 40.8, 108.8, 204 eV → 30.4, 11.4, 6.1 nm | — | OPEN (trivial) / FIT | The arithmetic is correct. The "p² × 13.6" in the text should be `(p² − 1) × 13.6` for the transitions. |
| 10.6.11 (27300), E.0 (30455), F.5.6 (31693) | prism shells "Shell 0: 1, Shell 1: 12, Shell 2: 42 (7×Z_B), Shell 3: 89 (F₁₁)", total 144 | `RH.PlaneJoins.origin_shells` (Dec24/PlaneJoins/CascadeSpins.lean): FCC cuboctahedra hold `1, 13, 55, 147` sites, shells `1, 12, 42, 92`, `1+12+42+92 = 12² + 3`; `RH.DrumWalls` ShellShears (Dec29/DrumWalls/ShellShears.lean) | PROVED / WRONG (89) | The third shell has 92 points, not 89. The chain admits "92 → 89 (3 blocked)" (F.5.1, 31545) and "92 − 3 = 89" (C.1). `1 + 12 + 42 = 55 = F₁₀` is a theorem. `144 = 147 − 3` needs a rule for which 3 are removed. Open statement: a subset of 3 of the 92 that the octahedral group fixes as a set. |
| 10.6.11 (27300) | shell transitions 7.4 eV → 167 nm, 31.3 eV → 40 nm | — | FIT | The energies are not derived. |
| 10.6.13 (27381) | deficit table: "60° = Z_A/2" | — | WRONG | `Z_A/2 = 6`, not 60. |
| 10.6.11b (27459) | `ν₃: n = −19.2 → 50 meV`, `ν₂: n = −22.9 → 8.6 meV` | — | WRONG (×10³) | From `m_e`: `m_e φ^(−19.2) = 49.6 eV` and `m_e φ^(−22.9) = 8.4 eV`. 50 meV sits at `n ≈ −33.5`, past the chain's own DM at −33 = 64.8 meV, so the "negative-n ladder" is out of order. |
| 10.6.11b (27470) | sterile `n = −9, −11, −13 → 6.7, 2.5, 0.9 keV`; "3.55 keV line matches n ≈ −9.5" | — | FIT / WRONG (minor) | `m_e φ^(−9) = 6.72 keV` is right. A 7.1 keV particle (3.55 keV line) sits at `n = −8.9`, not −9.5. |
| 10.6.11b (27500) | `n = −23 = 2·11 + 1`, `−9 = Z_B + F₄`, etc. | — | FIT | Integers chosen to fit. |
| 10.7.1–10.7.4 (27592) | shell reflection `R = 0.909, 0.286, 0.213`; `α⁻¹(M_Z) ≈ 128` from "137 + 205 modes"; new phase `T > 10 TeV` | — | FIT | Nothing derived. |
| App. preamble (27663) | "144 modes per prism cell = 55 core + 89 boundary (Fibonacci closure)" | `F₁₀ + F₁₁ = F₁₂` (Mathlib `Nat.fib_add_two`); `RH.ThesisCh12.Numbers.inflation` (`F₁₀ = 55`) | PROVED (identity) | See the 92 row. The closure is arithmetic, not a count of FCC sites. |
| A.1.1 (27681) | 9/8 "appears in 8 sectors"; `P < 10⁻¹²` | — | FIT | Reading: 9/8 is named as a law in every sector and derived in none. |
| A.1.2 (27733) | `9/8 = (√3)⁴/(√2)⁶`; `Z_A = (√2)²(√3)²·2`; `Z_A/Z_B = (√2)²`; (A.3.2) `9/8 = F₄²/F₆` | — | OPEN (trivial) | `norm_num`-level identities. The "hexagonal⁴/cubic⁶" reading is not a statement. |
| A.1.3 (27807), A.2.6, A.3.5, A.4.1 | combined `P < 10⁻¹², 10⁻⁸, 10⁻¹¹, 10⁻⁷²` | — | FIT | Reading: from the same 20-coefficient menu a random α is hit 34% of the time. |
| A.2.1 (27881) | Koide `Q = (Z_A−4)/Z_A = 8/12 = 2/3 = (√(2/3))² = ([111]·[110])²` | `RH.ThesisCh4.Small.diag_cos_sq` (`3(c·d)² = 2|c|²|d|²`, i.e. `cos²([110],[111]) = 2/3`, Dec31/ThesisCh4/SmallItems.lean); `RH.FamilyCoupling.koide_of_contacts` | PARTLY | Both halves are proved. Missing join, one theorem: Koide's shares in `koide_of_contacts` equal `diag_cos_sq`'s `2/3`, so the same 2/3 is "8 of 12" and `cos²` of the colour diagonal. Measured 0.6666645 ± 0.0000051 (reading). |
| A.2.2 (27953) | Møller `dσ/dΩ = (α²/4s)[4/(1−cosθ)² + 4/(1+cosθ)² + 8/s²]`, "8 = Z_A − 4" | — | WRONG (formula) / OPEN (the true 8) | As written it is not Møller's (`8/s²` has the wrong dimension). The massless Møller bracket is `(s²+u²)/t² + (s²+t²)/u² + 2s²/(tu)`. At 90° (`t = u = −s/2`) that is `5 + 5 + 8 = 18`, so the interference term is 8 there. Lean-shaped: `ring` at `t = u = −s/2`. |
| A.2.3 (28001) | Thomson `(1 + cos²θ)/2 = ½ = Z_B/Z_A` at 90° | — | OPEN (trivial) | `cos(π/2) = 0`. It holds for any ratio equal to ½. |
| A.2.3 (28080) | `r_e = α/(4π m_e)` | — | WRONG | `r_e = α ħ/(m_e c) = α/m_e` in natural units. The 4π is extra. |
| A.2.3 (28095) | "F(90°)": Mott 0.5, Bhabha 10 = `Z_A − 2`, Møller 18 = `Z_A + Z_B` | — | WRONG (Bhabha) / OPEN (Møller) | The massless Bhabha bracket `(s²+u²)/t² + 2u²/(st) + (t²+u²)/s²` is `5 − 1 + ½ = 4.5` at 90°, not 10. Møller 18 is right (row above). Mott `cos²(π/4) = ½`. |
| A.2.4 (28122) | 16 mesons from `(2/3)Λ_QCD`, avg 0.26% | — | FIT / WRONG (inconsistent) | App. B (28911) lists different predictions (π⁰ 135.0 against 144.7 here). Reading: the pion comes out three ways. |
| A.2.5 (28190) | `β₀ = 11 − (2/3)n_f`, `11 = Z_A − 1`, `β₀(6) = 7 = 2F₄+1` | `RH.ThesisCh8.Sept.betaZero` (`11 − (2/3)·6 = 7`, Dec31/ThesisCh8/Lie.lean); `RH.Lattice…p3b_is_beta0` (`tr B₁₆₇³ − 27 + 4 = 11`, Nov01/RicciBrandt/BrandtMatrix167.lean) | PROVED (arithmetic) / OPEN (β₀ itself) | One-loop `β₀ = (11/3)N_c − (2/3)n_f` is QCD, not in the tree. Lean-shaped: the one-loop coefficient of Wilson's action at weak coupling, which would join the open weak-coupling gap (`SmallBox N β`). Reading: §7.4.3 allows 49 flavours where the limit is 16. |
| A.3.1 (28351) | 3 colours = "three perpendicular planes [110],[101],[011]"; "three perpendicular contributions sum to zero" | `RH.ThesisCh4.Small.face_gram` (Gram `= I + J`: the diagonals meet at 60°, not 90°); `RH.ThesisCh4.Small.diag_sum` (`c₁+c₂+c₃ = 2[111]`); `RH.ColourStack.baryon_steps` | WRONG (as stated) / PROVED (corrected) | The diagonals are not perpendicular and their sum is `2[111]`, not 0. What the tree proves: red + green + blue is time (reading, §3.4). |
| A.3.2 (28412) | `7 = 2F₄+1 = Z_A − Z_B + 1`; `7/6 = (2F₄+1)/Z_B` | `Thermo47.lucas_values_vendored` (`L₄ = 7`) | PROVED | Also `7 = L₄` and `b = 7 = |r² − 8|` (`FrameworkAlpha.hashimoto_discriminant_golden`). |
| A.3.3 (28463) | `v = m_e φ^27 (13/12)[1 + (9/8)φ/144]`, `27 = 9F₄` | — | FIT | Checked: 246.3 GeV against 246.22. Reading: `v` sits at exponent 27.19. |
| A.3.4 (28507) | `214 = 72F₄ − 2`, `72 = 6Z_A` | `RH.ThesisCh12.Numbers.depths` (`214 = 2·107 = 240 − 26`) | PROVED (arithmetic) | The tree's reading is `214 = 2·107`, the square of the rung (`Stiffness.electron_rung`), not `72·3 − 2`. |
| A.4.2 (28691) | "Kepler's conjecture (proven 1998)… Z_A = 12 forced" | `RH.ColourStack.twelve_neighbours` (the FCC lattice has 12 contacts); `Dec30/FibSquares` doc: "kissing number is 12 is a reading and not a theorem"; `RH.KissingSlope.*`, `Nov02/SpherePackingMathinc` (dimension 8) | PARTLY | Kepler fixes the density, not the packing: HCP has the same 12. Missing, as named outside statements: the kissing number of `ℝ³` is 12 (Schütte–van der Waerden 1953), and Kepler–Hales (Flyspeck, HOL Light). |
| A.4.3 (28765) | π analogies: `ζ(2) = π²/6`, `e^(2πi) = 1`, Gaussian `√(2π)` | Mathlib `hasSum_zeta_two`, `Complex.exp_two_pi_mul_I`, `integral_gaussian` | PROVED (Mathlib) | Analogy only. |
| B.1 (28864) | 75+ table, "α⁻¹ EXACT", "sub-ppb 5 observables" | — | FIT | Reading: α's terms past `12⁻⁷` are below the measurement's error. |
| B.1 (28955) | CKM `V_tb = 1.019` | — | WRONG | A unitary matrix has `|V_tb| ≤ 1`. Lean-shaped (Mathlib): entries of a unitary matrix have norm at most 1. The framework's own "CKM unitarity" (F.4.2) fails. |
| B.1 (28958) | PMNS `sin²θ₁₂ = 4/13 − (9/8)/Z_A³ − (φ−2/3)/Z_A⁴ = 0.30700`, `θ₂₃ = 0.5459`, `θ₁₃ = 0.02195` | — | FIT | Checked: 0.306995, 0.545929, 0.021948. |
| B.1 (28980) | `Ω_m = 6/19 = 0.315` | `RH.ThesisCh12.Numbers.budget` | PROVED (arithmetic) / FIT | `Ω_m = 0.3158`. |
| B.1/C.3 (29000, 29765) | GRB 090926A cutoff `ħc/a = 1.52 GeV` | — | WRONG | Reading §4.3.6: TeV photons are seen. F.4.1's "Tier 2 at 219 GeV" is an ad hoc patch. |
| B.2.1 (29038) | `a_e = α/(2π)[1 + (9/8)/Z_A² …]`, 0.23 ppb, "beats QED" | — | WRONG (as written) | Reading §6.3.2: the stated correction gives 0.0011761; the sign is wrong and the size is 8 times too big. |
| B.2.2 (29096) | `α⁻¹ = 144 − 7 = 137`; `Z_A² − Z_B − (φ − 2/3) − (9/8)φ/Z_A² + … = 137.035999177`; "147 − 10 = 137" | `FrameworkAlpha.backbone_137`, `RH.AlphaNetwork.alpha_from_network`, `RH.AlphaDigits.alpha_theorem` | PROVED (137 from B₂(167)) / FIT (decimals), speculative | Reading: 5 sums hit CODATA 2022 within 10⁻¹¹. "147 − 10" is a third backbone. |
| B.2.3 (29162) | `m_μ/m_e = φ^11 × corr`, "11 = F₇", "n_e = 107 = 2F₁₀ − F₄", "m_τ/m_e = φ^17", `m_τ/m_μ = φ⁶` | `RH.ThesisCh12.Numbers.depths` | WRONG ("11 = F₇") / FIT | `F₇ = 13`; 11 is the Lucas number `L₅`. `2·55 − 3 = 107` is right. `φ^11 = 199.005 = L₁₁ + φ⁻¹¹` (`lucas_binet`). `φ^17 = 3571 ≠ 3477 = m_τ/m_e` (2.7% off). `m_τ/m_μ = 16.82 = φ^5.86`, not `φ⁶ = 17.9`. |
| B.3 (29233) | hyperfine "shells 3+6: `−(11/12)/Z_A³ + (3/13)/Z_A⁶`" | — | FIT | Reading §6.3.4: one term stands in for the known `a_e`, reduced-mass and recoil sum. |
| C.1 (29524) | "89 = 144/φ (mathematical theorem)"; `F₁₁ = F₁₂ − F₁₀`; `89 = 107 − 18 = 93 − 4` | Mathlib `Real.coe_fib_eq` (Binet); `RH.ThesisCh12.Numbers.lucas_fib` | WRONG ("=") / OPEN (exact form) | `144/φ = 88.9969`. The exact statement is `F₁₂ − φF₁₁ = ψ¹¹`, i.e. `144 − 89φ = −φ⁻¹¹`. Lean: `F(n+1) − φF(n) = ψⁿ` from Binet. |
| C.2 (29688) | electron shells `[1, 54, 194, 179] = 428` | `Thermo47.electron_short_vendored` (`428 = 429 − 1 = 4·107`) | PROVED (sum) / FIT (shells) | The shell sizes are never derived. |
| C.3 (29730) | `a = 2ℓ_P φ^89 = 0.129 fm` vs "BMW measured a = 0.131 fm" | — | WRONG (premise) | Checked: 0.1286 fm. In lattice QCD the spacing is a regulator, extrapolated to `a → 0` (BMW used ~0.132 to 0.064 fm). It is not a measured property of nature. |
| C.3 (29740) | `a = ħc/(7Λ_QCD) = 0.909/7 = 0.130 fm` | — | FIT | Checked. "Shell 7" is postdicted (F.5.3, in the chain's own words). |
| C.3 (29757) | "`φ^93/φ^89 = φ⁴ = 6.854` … equals `(Z_B−1)/Z_A² = 5/144`" | — | WRONG | 6.854 ≠ 0.0347. |
| C.3 (29769) | ρ, ω at `ħc/(2a) = 753 MeV` | — | FIT | 2–4% off. |
| D.1.1 (29816) | `α_s(Q) = (9/5)·2π/[β₀ ln(Q²/Λ²)]`; gluons bulk, quarks interface | — | WRONG / FIT | Reading (Level 7): the one-loop form is `4π/(β₀ ln(Q²/Λ²))`; `K = 9/5` stands in for the 2. |
| D.2.1 (29893) | `g_μν = η_μν + (2GM/r)h^windows`; horizon = all windows closed, `g₀₀ = 0` at `r_s = 2GM`; the factor 2 from a "Poisson effect" | `RH.GravityLaw.EinsteinLimit.rootIIJoint`, `onlySolutions_rate`, `rootIIVacuum` (Einstein's vacuum equations from the quantum circle of tables, no hypothesis); `RH.ThesisCh12.Numbers.poisson_incompressible` (`ν → 1/(d−1)`); `RH.SpinningTop.ends_at_schwarzschild` (Dec31/SpinningTop/Root.lean) | PARTLY | The tree proves full Einstein equations by another road (Gowdy, Root II), not from windows. Reading §9.2–9.4: the bias `GM/r` is put in, so Schwarzschild is put in. Missing Lean-shaped step: from the window statistics, the linearised field `h_μν` solves `□h̄_μν = −16πG T_μν`, not assumed. |
| D.2.2 (29947) | "needs: derive `R_μν − ½g_μν R = 8πG T_μν` from window statistics" | as above | PARTLY | The chain lists it as its own gap. `rootIIJoint` closes Einstein's equations for the tree's lattice. |
| D.3.1 (30017) | `m_b = m_μ φ^17 (1 − 2/Z_A²) = 4182 MeV` | — | WRONG | Checked: `m_μ φ^17 (1 − 2/144) = 372,066 MeV`. Reading: the §5.3 `b` is 4169.4, against 4183 ± 7 (2σ). |
| D.3.1 (30039) | `m_t = m_H φ^(2/3) = 172.6 GeV` | — | FIT | Reading: 172.56, inside errors. |
| D.3.2 (30094) | `m_t = (7+3)²Δ = 100 × 1.728 GeV`, "φ^(2/3) ≈ 100/72 = integer ratio" | — | FIT / WRONG (≈) | `φ^(2/3) = 1.3782` against 100/72 = 1.3889 (0.8% apart). The tree's gap is a lattice theorem with no number 1.728 GeV (`RH.PatchWide.uniformGap_wide`). |
| D.4 (30111) | acoustic peaks, scale invariance "need calculation" | — | OPEN (chain's own gap) | No statement is given to prove. |
| D.5.1 (30218) | time `t = φ/ω₀`, `ω₀ = 1.85×10⁴³ s⁻¹ = 1/t_P` | `RH.ThesisCh12.Numbers.gammaG_time` (`φ^(−2τ/log φ) = e^(−2τ)`); `RH.TurnHand.node_rate` (rate = 1/(2M)); reading D.5.2 | PARTLY | The tree's clock is the extremal hole's rate `1/(2M)`, and a golden step slows it by `φ` (reading, "what could be proved next" 4). Missing: the merge statement from that list: areas add, the clock goes as `1/(2√J)`. |
| D.5.3 (30271) | "[111] massless, off-[111] massive", `p·p = m²` | `RH.MassRule.energy_momentum` (`3·interval = 4(height² − Nhex)`, Dec30/MassRule); `RH.MassRule.one_colour_is_light`, `balanced_is_rest` | PROVED (corrected) | Reading §3.0: on its own crystal, light is one colour repeated, and 143+143+143 is a body at rest. |
| D.5.3A (30318) | diode 6:1, "net forward flow 5/7", `H = 0.59 bits/step` | Mathlib `Real.binEntropy`; `RH.GravityLaw.RootIILimit.binEntropy_le_ent` (Dec25/RootIILimit/GibbsSum.lean) | OPEN (numeric) | Checked: `H(1/7) = 0.59167` bits. Lean: `0.59 < binEntropy (1/7) / log 2 < 0.5917`. That the arrow is put in is the reading's (§2.5: `RH.TurnHand.every_turn`). |
| E.0/E.2.2 (30441) | "428 × 144 = 61,632 modes"; `179 ≈ 2·89`; `54 ≈ F₁₀` | — | FIT | Arithmetic only. |
| E.3.2 (30712) | "`a/a₀ ≈ φ^93 × 2` (89 orders of magnitude!)"; `R = ℓ_P φ^89 = 0.064 fm` | — | WRONG | With `a = 2ℓ_P φ^89`, `a/ℓ_P = 8e18` (19 orders), and `φ^93` is not `φ^89`. |
| E.3.3 (30743) | "Size ~ 0.44 fm (429 × 0.131 fm)"; `M_P/Λ_QCD = 2φ^93`, `93 = 107 − 14` | — | WRONG / FIT | `429 × 0.131 = 56.2 fm`. `2φ^93 = 5.46e19` against `M_P/Λ = 5.63e19` (3% off). |
| E.4.4 (30948) | "L_ν ~ λ_ν ~ 10⁷ fm = 10 m"; "E ~ ħc/L_ν ~ 20×10⁻⁶ MeV ~ 20 meV" | — | WRONG (two slips) | `10⁷ fm = 10 nm`, not 10 m, and `197 MeV·fm/10⁷ fm = 19.7 eV`, not 20 meV. A 15 meV neutrino's Compton length is ~13 μm. |
| E.4.5 (30995) | `N_ν = 2.9840 ± 0.0082`; "F₄ = 3 forces exactly 3" | — | FIT | — |
| E.4.7 (31050) | relic `T_ν = 1.95 K`, "average energy ~ 5 meV" | — | WRONG | The mean energy is `≈ 3.15 kT_ν = 0.53 meV`. |
| F.1.2 (31125) | "Z_A = 12 (kissing number, proven by Odlyzko–Sloane 1998)"; "densest packing (Newton 1694)" | as A.4.2 | WRONG (attributions) | 3D kissing number 12: Schütte–van der Waerden 1953. Odlyzko–Sloane (1979) did dimensions 8 and 24. Densest packing: Kepler's conjecture, Hales 1998/2005, Flyspeck 2014. |
| F.1.2 (31133) | "F₇ = 13 = 2² + 3² (Pythagorean theorem)" | Mathlib `Nat.fib_two_mul_add_one` | PROVED | It is `F₇ = F₄² + F₃²`, a Fibonacci identity (row 10.1.3). |
| F.1.3 (31155) | `n_QCD = 14 = Z_A + Z_B/3`; `Δn_τ = 17 = 6F₄ − 1`; `m_τ = m_μ φ^17`; `m_c = 12 m_μ`; `sin²θ_W = 3/13` | `RH.ThesisCh12.Numbers.depths` | WRONG (`m_τ`) / FIT | `m_μ φ^17 = 377 GeV`. B.2.3 writes `m_e φ^17` instead, and the two are inconsistent. Reading: charm = 12 m_μ to 0.4%. |
| F.1.3 (31165) | "m_μ = m_e φ^11, error 2.2 ppb" | — | WRONG (as the bare formula) | `m_e φ^11 = 101.69 MeV` (3.8% low). The 2.2 ppb needs four added terms (reading, §0.2A). |
| F.3.3 (31462) | "m_μ = 0.511 × 6.854^11 = 105.66"; "m_τ = 105.66 × 3312.2 = 1776.8"; "m_b = 1776.8 × (1 − 2/144) = 4182" | — | WRONG (arithmetic ×3) | `6.854 = φ⁴`; `φ^17 = 3571.0`; `105.66 × 3312.2 = 3.5e5`; `1776.8 × 0.9861 = 1752`. |
| F.3.3 (31496) | "Ω_Λ = 13/19 + (9/8)/144 = 0.68470" | — | WRONG | `13/19 + 9/1152 = 0.69202`. The 10.1.1 form is multiplicative and at `Z_A³`. |
| F.5.3 (31613) | "7 = F₃ + F₄ = 4 + 3" | `Thermo47.lucas_values_vendored` | WRONG / PROVED (corrected) | `F₃ = 2`. It is `7 = L₄ = L₃ + L₂ = 4 + 3` (Lucas). |
| F.5.2 (31557) | α's shells 2, 5, 7, 8, 9: "PARTIALLY POSTDICTED" | — | FIT (the chain's own verdict) | Speculative. |
| F.2 (31313) | SM has 19 parameters, the framework 1 (`m_e`) | — | FIT | Bookkeeping. |
| G.1–G.14 (31873) | GNN: 143/428/429/857 "emerge"; α = 1/137 peak; "MASS PROVEN" (polaron at 20.1% c) | — | FIT (simulation) | Reading: a run is not a proof; code in `~/Downloads/geometric-lepton-framework`, not rerun. The tree's exact integers: `Thermo47.photon_closure_vendored` (`lcm(3,143) = 429`), `phase_cycle_vendored` (`143 = 12² − 1 = 11·13`), `RH.TurnCost.closes_iff`, `mass_of_phase`. |
| G.10 (31991) | Kuramoto drilling `φ̇ = K sin(2πΔφ)` | `RH.PrimeLayer.orbit_kuramoto`, `one_boost` (Dec24/PrimeLayer/TwoClocks.lean); `RH.ThesisCh12.FieldEq.simplex_preserved`, `relax_work` | FIT | The tree's Kuramoto flow is the extremal hole's boost, a different object. |
| H.5 (32153) | "γ(v) = D(v)/D(0) = 1/√(1−v²/c²)" from drilling cost; γ_eff = 1.18 simulated | `RH.MassRule.energy_momentum`; `RH.GravityLaw.FreeString.speedOne`, `no_signal` (Dec30/FreeString/Speed.lean); `RH.GravityLaw.RootIILimit.lieb_robinson` (Dec25/RootIILimit/CausalBound.lean) | FIT / PARTLY (speed limit) | The simulation shows backward motion at high force, not γ. The tree proves the speed-one light cone for its free string and a Lieb–Robinson bound. That is the real "c from the lattice". |
| I.2–I.6 (32221) | force oscillates (period ≈ 8), Friedel; `F = −∂E/∂d`, `E = Σ ħω_n(d)` | — | FIT (simulation) / OPEN (Casimir) | Lean-shaped real statement: for a 1D chain with two fixed sites at distance `d`, `Σ ω_n(d)` (regularised) gives `F(d) = −∂E/∂d` with the Casimir `−π/(24 d²)` leading term. Not in the tree. |
| J.5, K.4 (32376, 32478) | `H = p²/2m + ½kx²`, `E_n = ħω(n + ½)`; "f₂/f₁ = 2 = harmonic series" | — | OPEN (QHO) / FIT | The harmonic oscillator's spectrum `ħω(n + ½)` (Hermite functions) is a theorem, not in the tree or Mathlib. The simulation's ratios 1, 2, 6, 8 are not that ladder, whose levels are equally spaced. |
| K.5 (32492) | "h = spacing × phase velocity × mode structure" | — | FIT | — |
| L.4–L.6 (32578) | `tension ~ sin(δ)exp(|δ|)`; "99% of mass is vacuum stress" | `RH.CurvatureGap.wilson_loop_area` (area law for every SU(N) at `β < N²/24`) | FIT / PARTLY | The tree proves confinement (area law) at strong coupling as a theorem. The 99% is QCD lore. |
| M.4–M.6 (32706) | frame dragging +10.14° in simulation; Gravity Probe B 37 mas/yr | — | FIT | — |
| N.1 (32828) | `α_EM/α_G = α/(m_e/M_P)² = 4.17×10⁴²` | — | PROVED (numeric) | Checked: 4.166e42. |
| N.2 (32841) | "naive: n_G = 214, α_EM/α_G = 137 × φ^214 = 7.25×10⁴⁶, WRONG by φ^20" | `RH.ThesisCh12.Numbers.planck_from_alphaG`; `RH.ThesisCh12.Stiffness.electron_rung` | WRONG (algebra) | With `α_G = φ^(−214)`, `α_EM/α_G = φ^214/137 = 3.86e42` (7% low), not `137·φ^214`. The "boundary loss" `φ^20` is compensating for `137² = 18769 ≈ φ^20.4`. Reading: §N uses 194 and is 15% off. |
| N.4–N.6 (32867) | `α_EM/α_G = α⁻¹ φ^(2(n_e − (Z_A−2))) = 137 φ^194 = 4.79×10⁴²` | — | FIT (15% off) | Checked: 4.790e42. |
| N.7 (32900) | `194 = F₁₂ + F₉ + F₇ + F₄ = 144 + 34 + 13 + 3`; `= 144 + 34 + 16`; `= 2(89 + 8)` | Mathlib `Nat.zeckendorf` | OPEN (trivial) | `144 + 34 + 13 + 3` is 194's Zeckendorf form, which is unique. Lean: `Nat.zeckendorf 194 = [12, 9, 7, 4]` by `decide`. |
| O.2–O.3 (32974) | `φ² − φ = 1`; "golden harmonics are the ONLY pair where beat = f₀" | Mathlib `goldenRatio_sq` | PROVED / WRONG (as stated) | Any pair `(r, r+1)` beats at `f₀`. What is true: among consecutive golden powers, `φ^(n+1) − φⁿ = φ^(n−1) = 1` only at `n = 1`. One-line Lean. |
| O.4 (32996) | 76.3% barrier reduction | — | FIT (simulation) | — |
| P.2 (33066) | `29/8 = L₇/F₆`; `= Z_A/4 + F₅/F₆`; `≈ φ + 2 = φ² + 1`, 0.19% | `RH.ThesisCh12.Numbers.lucas_binet`, `lucas_fib`; `Thermo47.ico_cos_sq_vendored` (`(φ+2)² = 5φ²`, so `φ + 2 = √5·φ`, Oct31/ThermoPacking.lean); `RH.IcosianPrimes.count_ramified` (the ramified prime `2 + φ`) | OPEN (exact form) | Reading: "two rungs side by side". The exact statement: `L(n+1) − (2+φ)F(n) = ψⁿ`, so `29 − 8(2+φ) = φ⁻⁶ = 0.05573` (checked). So `L(n+1)/F(n) → 2 + φ = √5·φ`, the ramified prime of `ℤ[φ]`. Lean from `lucas_binet` and Binet. |
| P.5 (33118) | "Lucas and Fibonacci modes 90° out of phase; barrier depends on their SUM" | — | FIT | — |
| P.6 (33133) | `f₀ ~ c/a ~ 3×10²⁴ Hz`, `f_null ~ 1.1×10²⁵ Hz` "~10 MeV gamma rays" | — | WRONG | `h × 1.09e25 Hz = 45 GeV`, not 10 MeV. |
| Q.1–Q.6 (33176) | "5.27c superluminal propellantless propulsion" | `RH.GravityLaw.FreeString.no_signal`, `speedOne`; `RH.GravityLaw.RootIILimit.lieb_robinson` | WRONG | Reading: it contradicts its own §H, where the crystal's step is the limit. The tree proves the speed-one cone. A simulation step size is not `c`. |
| R.1–R.5 (33297) | "Ansible: 6.43c information transfer" (180/28) | `RH.ThesisCh11.Bell.no_signalling` (for the Bell correlations `(1 + abE)/4` every marginal is ½), `local_chsh`, `tsirelson_gt_local`, `chsh_golden` (Jan01/ThesisCh11/Bell.lean); `RH.MeasurementFrobenius.chsh_golden` (Tsirelson attained by the golden qubit, Dec30/MeasurementFrobenius/GoldenBell.lean) | WRONG / PARTLY | Missing Lean, the general no-communication theorem: for every state `ρ` on `A ⊗ B` and every channel `Φ` on `B`, `Tr_B((1 ⊗ Φ)ρ) = Tr_B ρ`. The tree's `no_signalling` covers only the Bell distribution. |
| R.6 (33361) | "Entanglement = shared resonance with a global reference, both read the SAME register" | `RH.ThesisCh11.Bell.local_chsh` (every local hidden assignment has `|S| ≤ 2`); `chsh_golden` (`S = 2√2`); `RH.Snap.snap`, `snap_diag` (Jan01/Snap: measurement = dephasing by integer windings, join 770) | WRONG | A shared register is a local hidden variable, so it is bounded by `|S| ≤ 2` (`local_chsh`). The golden qubit reaches `2√2`, so a register cannot explain entanglement. The measurement side is in the tree: `RH.Snap`. |
| S.1–S.4 (33406) | "Chronos gate: 24% temporal pre-computation" at `f_null × φ`, `f_null/3` | — | FIT (simulation) | A phase lead in a simulation is not a time shift. |

**What is most provable next, and what it joins:**
1. **A.2.1 Koide = `cos²([110],[111])`.** `RH.FamilyCoupling.koide_of_contacts` and `RH.ThesisCh4.Small.diag_cos_sq` are both proved. Joining them in one theorem makes the chain's "8/12 = ([111]·[110])²" a statement about the one crystal of `RH.ColourStack`.
2. **P.2 and C.1, the exact golden corrections.** `L(n+1) − (2+φ)F(n) = ψⁿ` (so `29/8 → √5·φ`, the ramified prime of `IcosianPrimes`) and `F(n+1) − φF(n) = ψⁿ` (so `144 − 89φ = −φ⁻¹¹`). Both follow from `RH.ThesisCh12.Numbers.lucas_binet` and Mathlib's Binet. They replace every "≈" on the ladder with an identity.
3. **10.1.1, Ω_Λ from level 167 and its time dependence.** Join `TimeMirror.sector_dims` (`N₊ = 13`) and `Joins.self_loops` (`σ₁ = 4`) into `N₊/(dim + tr B₂(167)) = 13/19` on `RH.FillM8.c167`. Then prove on `RH.GravityLaw.Friedmann` that `Ω_Λ(t)` rises monotonically through each value in `(0,1)` once, which states exactly what "13/19" can mean.
4. **R, the general no-signalling theorem.** The partial trace is unchanged by any channel on the other side. With `RH.ThesisCh11.Bell.local_chsh` and `chsh_golden` it refutes Q/R by theorem, and it sits next to `RH.Snap` (measurement), the coordinator's current line.
5. **10.6.11 / 92 ≠ 89, and N's algebra.** `RH.PlaneJoins.origin_shells` already proves the shells 1, 12, 42, 92. The open question is which 3 of the 92 are removed to make 144 = 147 − 3. On `RH.ThesisCh12.Numbers.planck_from_alphaG` the correct naive hierarchy `φ^214/137` is a one-line corollary.


### Part 6

#### Work list: `docs/DERIVATION_CHAIN_CLEAN.md` lines 33480–36514 (Ch. 16 trichromatic vacuum, Ch. 17, Ch. 18, App. T, Final Synthesis)

I read all 3,035 lines. For each item I searched the tree by name, formula and number (`search_tree.sh`, `rg --no-ignore` over Vendor/, Theorems/, Solutions/, intake/, .lake/ym_gap, plus Mathlib's source). Two earlier readings are cited:
- **R1230**: `dag/plans/2026-12-30_derivation_chain_reading.md`.
- **R1121**: an older item-by-item reading of Ch. 17, `intake/raw/plans_2026-11-21/drh_challenge/DERIVATION_READING.md`, which has 35 numbered items.

Numbers marked (*chk*) I computed in plain Python and printed to stdout; none of them is Lean. I wrote no Lean and edited no files.

| § (line) | the chain's claim (exact formula/words) | tree Lean (names, files) | status | what to prove / note |
|---|---|---|---|---|
| 16.1 (33486) | RGB = Miller [110], [101], [011] with phases 0°, 120°, 240°; "SU(3) colour from vacuum geometry" | `color_pairwise_cos_half`, `projected_color_cos_neg_half`, `color_sum_eq_two_time` (`intake/raw/thesis_lean_framework/Framework/Substrate/SpinAxisTimeGeometry.lean`); `RH.ColourStack.baryon_steps`, `up_states`, `twelve_neighbours` (`Vendor/Whole/Dec25/AbcStacking/ColourStack.lean`) | PARTLY | Geometry proved: 60° apart in space, 120° seen along [111], sum = 2·[111]. Missing: SU(3) itself, i.e. that the three up-steps carry the fundamental of SU(3). Lean shape: `∃ ρ : SU(3) →* perm of up_states` equivariant. |
| 16.2 (33504) | cross_R + cross_G + cross_B added to W = sin R + sin G + sin B | none | OPEN (new) | (*chk*) The cross-colour sum is **identically 0**: sin(G−R+o) + sin(R−G−o) = 0, and the same for the other two pairs. So W = sin R + sin G + sin B for every coupling and offset, and the "coupling" term does nothing. Lean: `∀ R G B o, crossR + crossG + crossB = 0` (ring plus `Real.sin_neg`). |
| 16.2 (33510) | balanced phases R, R + 120°, R + 240°: the white field cancels | `RH.Stacking.om_cube` (ω³ = 1), `factor_cycle` (`Dec25/AbcStacking/Stacking.lean`) | PARTLY | Missing: `sin θ + sin(θ + 2π/3) + sin(θ + 4π/3) = 0` (from 1 + ω + ω² = 0). |
| 16.2 (33517) | null frequency 29/8 = 3.625 ≈ golden φ + 2 = 3.618; barrier cut 22.5% and 26.3% | `RH.OpenEnd.GoldenAngle.fib_add_two_phi`; Mathlib `Real.fib_succ_sub_goldenRatio_mul_fib` | PARTLY / FIT | The percentages are simulation (FIT). Exact and missing: 29/8 = 2 + F₇/F₆, and 29/8 − (2 + φ) = ψ⁶/8 = φ⁻⁶/8 ≈ 0.00697 (*chk*). R1230 (App. O–S) reads it as "two rungs side by side". |
| 16.3 (33528) | ghost state at 118°, barrier 0.89%, "Weinberg offset 2°" | none | FIT | Simulation (`prism_chroma_squeeze.py`); not mathematics. |
| 16.3 (33550) | "3.325 × 41.2 = 137 = α⁻¹" | none | FIT (α, speculative) | 3.325 × 41.2 = 136.99 (*chk*); both factors are read off a run. |
| 16.4 (33589) | antimatter = 118° + 180° = 298°; CP: θ → θ + 180°; antimatter impedance 10× lower | none | FIT | 298 = 118 + 180 is arithmetic. A shift of the offset by π does not negate W: the phases R, R+o+π, R+2o+2π leave the third unchanged. Simulation. |
| 16.5 (33654) | spiral pitch 9/8 = (√3)⁴/(√2)⁶; Z(θ + n·360°) = Z(θ)(9/8)ⁿ | none | WRONG (internal) / FIT | The identity 9/8 = (√3)⁴/(√2)⁶ is true. The pitch is contradicted by the chain's own proof 21: the same angles give L2/L1 = 1.014 and an average of 1.017 (R1230, Ch. 16 row). R1230 §2.1: "9/8 is named as a law in every sector and derived in none". |
| 16.6 (33709) | θₙ = 118° + (n−1)·351°: 469°, 820°; shear 9°; L2/L1 = 1.099 against 1.125 | none | FIT | The angles are arithmetic; the ratio is simulation and misses its own 9/8 by 2.3%. |
| 16.7 (33801) | matter ratio average 1.017, antimatter 0.995; Zₙ = Z₁(9/8)ⁿ⁻¹ for matter, Zₙ = Z₁ for antimatter | none | WRONG (internal) / FIT | (9/8)ⁿ⁻¹ against the chain's measured average of 1.017 per layer. Simulation. |
| 17 intro (33915) | "golden angle = α⁻¹ + σ = 137.5°"; "φ = 2cos(π/5)"; "T = e^{iπ/5} ↔ GUE" | see 17.9C, T.1 | — | Index row only; the items are below. |
| 17.1 (33932) | Dedekind–Weber: Z_Λ(s) = Σ′(m² + mn + n²)^{−s} = 6 ζ(s) L(s, χ₋₃) | `RH.EisensteinTorus.hasSum_lattice` (`Dec24/EisensteinTorus/RhoLattice.lean`, Re s > 1); `RH.JitterbugStates.triSpectrum_eq` (`Nov18/JitterbugStates.lean`); `RH.TwinObjects.hex_eq_ideals`; `Leta0` = ζ·L(χ₋₃) | PROVED | — |
| 17.1 (33934) | "L(s, χ₋₃) ≠ 0 in the critical strip (Dirichlet)" | `RH.generalized_riemann_hypothesis` (`Dec24/AlpogePortErh`, `AlpogePortTargets/DirichletGRH.lean`); `RH.EisCriterion.LFunction_chiNeg3_ne_zero_of_real` (`Nov16/ChiNeg3.lean`); Mathlib `LFunction_ne_zero_of_one_le_re` | WRONG as written (R1121 #10) | L(s, χ₋₃) has zeros on the line, the first at t = 8.0397. True statement, and a missing join: the continuation of Z_Λ has no zero with Re s > ½. Lean shape: `∀ s, ½ < s.re → s ≠ 1 → Leta0 s ≠ 0`, from `riemann_hypothesis` and `generalized_riemann_hypothesis` at χ₋₃. |
| 17.1.1 (33948) | "σ = ½ IS the coordination ratio Z_B/Z_A = 6/12" | `Thermo47.in_plane_share_vendored`, `layers_of_min_vendored` (`Vendor/Oct31/ThermoPacking.lean`) | PARTLY | 6/12 of the contacts lie in the layer: proved. No map from that ½ to the line of ζ (R1230 §2.9.1–4; R1121 #8). The tree's own reading of s ↔ 1−s is `RH.InversionPath.kerr_inversion`. |
| 17.1.2 (33962) | Thompson (1 + cos²θ)/2 at 90° = ½; Mott cos²45° = ½; "all are Z_B/Z_A" | none | FIT | The values are arithmetic; the identification is numerology. |
| 17.2.1 (33991) | 143 = 11·13 = L₅·F₇ = (Z_A − 1)(Z_A + 1) = Z_A² − 1 | `RH.TwinLink.wave_twin_link` (`Dec30/TwinLink/TwinSquare.lean`); `RH.RootTriangle.twins_round_twelve` (`Dec31/RootTriangle/ChainTwins.lean`: dim S₂(Γ₀(13)) = 0, dim S₂(Γ₀(11)) = 1); `RH.GoldenLadder.lucas_add_two` | PROVED (arithmetic, plus the twins' modular meaning) | — |
| 17.2.2 (34004) | Euler product ∏(1 − p^{−s})⁻¹; "11 and 13 geometrically distinguished" | Mathlib `riemannZeta_eulerProduct_tprod` (Re s > 1) | PROVED / DOC | The product is proved; "distinguished" has no content (R1121 #11). |
| 17.2.3 (34027) | 3 × 143 = 429 photon, phase closed; 428 electron, phase open | `photon_closure_vendored` (`Vendor/Oct31/ThermoCore.lean`); `RH.TurnCost.closes_iff`, `mass_of_phase` | PROVED / WRONG reading | On its own crystal photon and mass are the wrong way round: `RH.MassRule.balanced_is_rest`, `one_colour_is_light` (R1230 §3.0–3.3). |
| 17.3.1 (34046) | SSH hops v = Z_B/(Z_A + Z_B) = 1/3, w = 2/3; "same 2/3 as Koide" | `RH.FamilyCoupling.koide_of_contacts` (`Dec31/FamilyCoupling/Broken.lean`); `color_time_cos_sq_two_thirds` | PARTLY / FIT | The Koide 2/3 from the contacts is proved (R1230 item 1); the SSH hop 2/3 being that number is a reading. |
| 17.3.1 (34063) | h(k) at σ = ½ = ½(1 + e^{−ik}) = cos(k/2) e^{−ik/2} | none (the loop is `RH.OpenEnd.Winding`'s `sshRoot`) | OPEN | True (*chk*). Lean: `(1/2 : ℂ) + (1/2) * exp(−k I) = cos(k/2) * exp(−(k/2) I)`. |
| 17.3.1 (34073) | h(2π/5) at σ = ½ = cos(π/5) e^{−iπ/5} = (φ/2) e^{−iπ/5}; "eigenvalue magnitude φ/2" | `RH.OpenEnd.Shells.gold_two_cos`, `gold_euler`; Mathlib `Real.cos_pi_div_five` | PARTLY | Missing: the specialisation of the row above at k = 2π/5, joined to `gold_two_cos`. |
| 17.3.1 (34079) | the gap closes at σ = ½, at k = π | `RH.OpenEnd.Winding.ssh_winding` (root −σ/(1−σ)) | PARTLY | Missing: `(∃ k, h σ k = 0) ↔ σ = 1/2`, with the zero at k = π (h(π) = 2σ − 1). |
| 17.3.2 (34104) | winding ν = −1 for σ < ½, 0 for σ > ½ | `RH.OpenEnd.Winding.ssh_winding` (contour integral; +1 in w = e^{−ik}, the chain's −1); `ihara_winding_sigma`, `winding_duality`, `ramanujan_iff_no_halfway`; `WindingEveryLevel.every_level_walls` | PROVED | — |
| 17.3.3 (34112) | Hatsugai: number of edge states = \|ν_L − ν_R\|; "zeros = edge states at σ = ½" | `RH.OpenEnd.Winding.bulk_edge`, `edge_summable_iff`, `zero_mode_eq` | PROVED (chain) / WRONG (inference) | The SSH chain's bulk–edge correspondence is proved. No map from ζ to h (R1121 #14). The tree's working form of "the jump at ½" is `cusp_winding` and `mode_walls` on Hecke networks. |
| 17.3.4 (34131) | H(σ) = σH₊ + (1−σ)H₋; H₊ "convergent for σ > ½, from the Euler product" | `RH.Euler.not_eulerProduct_converges` (Theorems/) | WRONG (R1121 #13) | The Euler product converges only for σ > 1; H± are never defined. |
| 17.3.4 (34141) | {H, Γ} = 0 ⇒ E ↔ −E, the spectrum symmetric about 0 ("↔ s ↔ 1−s") | none found | OPEN | Standard lemma, not in the tree. Lean: `Γ * H = −(H * Γ)`, `Γ²=1` ⇒ `(H.charpoly).comp(−X) = (−1)^n • H.charpoly`. The FE analogy is DOC. |
| 17.3.4 (34163) | signed chiral index ±1, N_edge = \|+1 − (−1)\| = 2; "7 blocked modes carry W = 1"; Atiyah–Singer ν = (1/2π)∫F | none | WRONG (inference) / DOC | A non sequitur to RH (R1121 #15). The Berry/Zak phase γ = π of the topological SSH phase is not in the tree (OPEN, a statement about a loop integral of the Bloch connection). |
| 17.3.5 (34224) | FCC prism graph, 144 = F₁₂ vertices: shells 1 + 12 + 42 + 89 | `RH.ThesisCh9.fcc_shells` = [12, 6, 24, 12, 24, 8, 48, …], `fcc_cumulative` (`Dec30/ThesisCh9/Checks.lean`) | WRONG | The cumulative counts are 1, 13, 19, 43, 55, 79, 87, 135, 141, 177. 42 and 89 are not shells, and no ball has 144 points. 55 = F₁₀ is right: the first four shells. |
| 17.3.5 (34245) | A_ij = ½ on edges; symmetric; \|\|A\|\|∞ ≤ Z_B = 6 | none | OPEN (trivial) | Degree at most 12 with entries ½ gives row sum at most 6. |
| 17.3.5 (34254) | shell corrections −(9/8)φ/12², +(9/8)φ/12⁵, +φ²/12⁷, +(φ − 7/6)/12⁸, +(11/12)/12⁹; "C_k ∝ cos(kπ/5)" | `RH.OpenEnd.Shells.coeff`, `corr`, `phase_rounds`, `phase_values`, **`off_phase`**, `shells_golden` | PROVED (and refuted) | `off_phase`: no constant K fits c₂ = K·2cos(2π/5) and c₅ = K·2cos(π); the chain's coefficients break its own phase law. All α work is speculative; R1230 reads the α series as a fit. |
| 17.3.5 (34269) | L = D − A + ΣC_k is Hermitian, so its eigenvalues are real | Mathlib `Matrix.IsHermitian.eigenvalues` | PROVED (trivial) | — |
| 17.3.5 (34316) | "γₙ ∈ ℝ ⇒ Re ρₙ = ½, exactly RH"; Hilbert–Pólya realised, 4% error | `RH.Shot.zeta_ne_zero_of_hilbertPolya`, `RH.Shot.rh_of_selfAdjoint` (Theorems/); RH is `RH.riemann_hypothesis` | WRONG (circular; R1121 #16) / FIT | 144 eigenvalues cannot be all the zeros, and 4% is not equality. The doors need `hspec`, which this matrix does not supply. |
| 17.4.1 (34359) | kissing k₁ = 2, k₂ = 6, k₃ = 12; Euler product = 3D free propagation | `Thermo47.cuboct_kissing_vendored`, `in_plane_share_vendored` (12 contacts of FCC) | PARTLY / DOC | Missing: maximality (Schütte–van der Waerden, k₃ ≤ 12), as a named statement. "Free propagation" is DOC. |
| 17.4.2 (34372) | Davenport–Heilbronn: zeros off the line, no Euler product; "the Euler product is the tether. Cut it, and zeros drift" | `SelbergZeros.Paper.degree25_counterexample` (`Dec19/SelbergCounterexample/SelbergZerosFull.lean`) | WRONG (R1230 item 4) | Degree 25 has an Euler product and zeros off the line, so the product is not the tether. The Davenport–Heilbronn facts themselves are not in Lean (OPEN, a named statement). |
| 17.4.3 (34393) | S_ζ = ξ(1−s)/ξ(s); S·S(1−s) = 1; zeros = poles; \|S\| = 1 ⟺ Re s = ½ | `RH.OpenEnd.ArithmeticEcho.echo_mirror`, `modular_resonance`; `RH.OpenEnd.Ray.ray_zeta`, `ray_unit`; `RH.Paths.Scattering.rh_iff_resonances_quarter`; `RH.EisensteinRung.normSq_phi_line` | WRONG as written; corrected form PROVED | ξ(1−s) = ξ(s), so S ≡ 1 (R1230 Ch. 17; R1121 #18). The real scattering matrix is Λ(2s−1)/Λ(2s): lossless on the line, and every resonance sits at Re s = ¼ by RH. |
| 17.4.3 (34423) | Z_ζ = (1 + S)/(1 − S), purely imaginary on the line | none | WRONG (S ≡ 1) / OPEN (corrected) | Lean: `‖S‖ = 1 → S ≠ 1 → ((1+S)/(1−S)).re = 0`, then apply it to `echo_mirror`'s φ(s). |
| 17.4.3 (34453) | ξ(σ, t) = ξ(1−σ, −t): "this IS time reversal" | Mathlib `completedRiemannZeta_one_sub` | PROVED | The time-reversal reading is DOC. |
| 17.4.3 (34468) | prime-orbit amplitudes f_p = ln p · p^{−σ} e^{it ln p} cancel only at σ = ½ | none | WRONG (R1121 #18) | That is the prime part of −ζ′/ζ, whose poles, not zeros, are at the zeros of ζ. |
| 17.5.1 (34502) | α⁻¹ = 144 − 7 = 137 open windows | `RH.OpenEnd.Fractal.modulus`; `alpha_backbone` (thesis framework) | FIT (α, speculative) | 144 − 7 = 137 is arithmetic; the α reading is speculative. |
| 17.5.2 (34511) | "ABC stacking requires 7 layers to close"; 7 × 2π/3 = 14π/3 gives γ = π | `RH.ColourStack.colour_zero_iff` (colour returns exactly when 3 divides the height), `over_iff` | WRONG | ABC closes after 3 layers. The chain's own 14π/3 ≡ 2π/3 does not close. |
| 17.5.3 (34524) | QCD β₀ = 11 − (2/3)·6 = 7; J₁₃ has 7 vertices | none | FIT | Both values are true arithmetic; tying them to 137 is numerology. |
| 17.5.4 (34542) | δ_CP = π(1 − 1/φ) = 68.8° | `RH.OpenEnd.GoldenAngle.golden_angle` | FIT / OPEN (identity) | (*chk*) π(1 − 1/φ) = π/φ², which is exactly half the golden angle (68.754°). Lean: `π*(1 − φ⁻¹) = (π/φ²)`. The CP reading is FIT. |
| 17.5.4 (34549) | 429 · 2π/143 = 6π closes; 428 · 2π/143 = 5.986π | `photon_closure_vendored`, `RH.TurnCost.closes_iff` | PROVED (arithmetic) | See the 17.2.3 row. |
| 17.5.5 (34619) | κ = 137/144; δγ/γ ≥ 7/144 = 4.86%; coherence length 144/7 ≈ 20.6 zeros | none | FIT (R1121 #20) | — |
| 17.5.6 (34659) | z_p = p^{s−½}; ‖Ψ_ρ‖² ∝ ∏ p^{1−2σ}; Σ(½ − σ) ln p = 0 ⇒ σ = ½ | none | WRONG (vacuous; R1121 #21) | The table uses the exponent ½ − σ while the lemma states 1 − 2σ. \|z_p(ρ)\|·\|z_p(1−ρ)\| = 1 holds for every σ, so it forces nothing. That identity is OPEN (trivial). |
| 17.5.7 (34714) | the quartet {ρ, 1−ρ, ρ̄, 1−ρ̄} are all zeros | `RH.Shot.xi_zero_one_sub_conj` (Theorems/) | PROVED | — |
| 17.5.7 (34720) | "if all zeros are simple then Re ρ = ½" | none | WRONG (R1230; R1121 #22) | Four distinct simple zeros are consistent. Simplicity of the zeros is itself unproved anywhere (OPEN: `∀ ρ, ζ ρ = 0 → nontrivial → deriv ζ ρ ≠ 0`). |
| 17.6 (34750) | 1001 = 7 × 11 × 13 = the GRB 090902B photon | none | FIT | The factorisation is arithmetic; the observation is a fit. |
| 17.7–17.8 (34772) | chain: Euler → Dedekind–Weber → ½ → Berry → winding → RH; "same origin as α" | items above | WRONG (inference; R1121 #12, #35) | RH is proved by another road, `RH.riemann_hypothesis`. |
| 17.8.3 (34832) | zero-spacing structure near γ ~ 143, 286, 429 | none | FIT | A testable numerical prediction, not a theorem. |
| 17.9.1 (34848) | Selberg: zeros of Z(s) at ½ ± ir_n, λ_n = ¼ + r_n² | `RH.WaveSystem.surface_isEigen_iff_zeta` (`Dec30/WaveSystem/ModularSpectrum.lean`); `SelbergEven` (named, per the "Selberg is proven" note in project memory) | PARTLY | Missing: the factorisation of the Selberg zeta for PSL₂(ℤ) itself, as a Lean statement. The tree has the surface's spectrum. |
| 17.9.2 (34855) | l_p = ln p ⇒ Z(s) = ∏_p(1 − p^{−s}) = 1/ζ(s) | Mathlib `riemannZeta_eulerProduct_tprod`; `RH.IharaKM.cycle_expansion`; `RH.OpenEnd.Rounds.closed_rounds` | WRONG (R1121 #24) | No surface has length spectrum {log p}, and the k-product gives ∏_k 1/ζ(s+k). The tree's true analogue is Ihara's cycle expansion. |
| 17.9.3 (34868) | Voronoi cell = rhombic dodecahedron, 12 faces, 144 modes, 7 blocked at vertices | none | PARTLY / FIT | 12 faces = the 12 contacts (`twelve_neighbours`); "144 modes" and "7 at vertices" are DOC (the cell has 14 vertices). |
| 17.9.4 (34891) | Selberg trace formula; ψ(x) = x − Σ x^ρ/ρ − log 2π − ½ log(1 − x⁻²) | `RH.Shot.zeta_explicit_formula_rect` (rectangle form); Eichler–Selberg in `Dec29/EichlerSelberg/` | PARTLY | Missing: the ψ-form of the explicit formula by name, and Selberg's formula for PSL₂(ℤ) (R1121 #25). |
| 17.9.5 (34913) | self-adjoint ⇒ real eigenvalues ⇒ σ = ½ forced | `RH.Shot.rh_of_selfAdjoint` | PROVED (door) / WRONG (as applied) | The chain gives no operator meeting the door's hypothesis. |
| 17.9.6 (34936) | 144-cell billiard, period 143, GUE statistics | none | FIT / DOC | GUE statistics (Montgomery) are not in the tree. |
| 17.9.8 (35032) | base 89 = 5² + 8² = F₅² + F₆² | Mathlib `Nat.fib_two_mul_add_one` (F(2n+1) = F(n+1)² + F(n)²) | PROVED | n = 5 gives 89 = 8² + 5². |
| 17.9.8 (35021) | thresholds at n = 8, 16, 24; couplings 10×, 5×, 2×; "decay ½ = Thompson"; overall error 2.34% | none | FIT (R1121 #27) | — |
| 17.9.8b (35115) | 7-periodic increments 43, 25, 34, 16, 29, 21, 15; sum 183 = 144 + 18 + 18 + 3; 39 = 3·13 | none | FIT | The sums are arithmetic (*chk*); the pattern is from unpublished scripts (R1121 #28). |
| 17.9.8b (35220) | N(60) = 13 = F₇ | `Zeta23.RvM.zeta_local_zero_count`; N(T) by the argument principle (`Vendor/Nov05/Wire.lean`) | OPEN | True: γ₁₃ = 59.35 < 60 < γ₁₄ = 60.83. Lean needs certified zeros: `zetaZeroConfig.N 0 60 = 13`. |
| 17.9.8b (35204) | N(T) ≈ (T/2π) log(T/2π); N at T = F_k/2π is F_{k−7} | `Zeta23.RvM.rvM_main` (`Vendor/P2M/Theorems/`: dyadic count within C log T, hypothesis `GammaFacts`) | PARTLY / WRONG | The Riemann–von Mangoldt count is there in dyadic form under `GammaFacts`. The Fibonacci count is wrong: 21 against the true 28 at F(15)/2π (R1230 §3.1.9; R1121 #29). |
| 17.9B.2 (35238) | c = (137/96)(1 − α/7)(1 + α/84)(1 + α/5184)(1 + α/16128) → γ₁ to 10⁻¹¹ | none | WRONG / FIT (α, speculative) | c is read off γ₁ (1 − [(T/2π)log(T/2π) − T/2π] = 1.4257221273), so the "prediction" is circular. The true constant is 7/8 (R1230 Ch. 17; R1121 #30). |
| 17.9B.2 (35246) | 96 = 8·12, 84 = 7·12, 5184 = 72², 16128 = 144·112 | none | OPEN (arithmetic) | True; `norm_num`. |
| 17.9B.4 (35288) | −1/7 + 1/84 + 1/5184 + 1/16128 = −18971/145152, 145152 = 7·12⁴ | none | OPEN (arithmetic) | True (*chk*); `norm_num`. |
| 17.9C.1 (35319) | 360°/φ² = 137.507764° ≈ α⁻¹ + σ = 137.5 | `RH.OpenEnd.GoldenAngle.golden_angle` ((5/2)(F₁₀ + φ⁻¹²)), `golden_angle_sqrt` (540 − 180√5), `golden_angle_sub`, `golden_angle_floor` (⌊·⌋ = 137) | PROVED (exact form) / WRONG (equality) | 137.5078 ≠ 137.5; it misses α⁻¹ + ½ by 0.028. The 137.5 is the Fibonacci convergent 360·55/144. |
| 17.9C.2 (35330) | 144 = F₁₂, 143 = F₁₂ − 1, 137 = F₁₂ − 7; γ₁·2π = 88.81 ≈ F₁₁ = 89 | `RH.OpenEnd.Fractal.modulus`; `RH.FibSquares.square_closure` | PROVED (arithmetic) / FIT (88.81 ≈ 89) | — |
| 17.9C.3 (35342) | 72° − 60° = 12° = K₃ | none | FIT | 12° is an angle and K₃ a count. |
| 17.9D.1 (35360) | 144ⁿ − 7ⁿ ≡ 0 (mod 137) for every n | `RH.OpenEnd.Fractal.fractal_invariance`, `fractal_dvd`, `cof_spec`, `cof_sum`, `order_68` (`Dec30/OpenEnd/FractalInvariance.lean`); Tom's `fractal_invariance` in `intake/raw/thesis_rh/lean_rh_final/ClassicalRH/Confluence/StabilityPillars.lean` | PROVED | — |
| 17.9D.2 (35374) | scale invariance ⇒ every zero has σ = ½ | none | WRONG (non sequitur; R1121 #32) | — |
| 17.9D.3 (35384) | order-n correction (7/144)ⁿ: 0.0486, 0.0024, 0.00011; "this IS perturbation theory" | none | FIT | The values are arithmetic; the loop reading is DOC. |
| 17.9E.1 (35403) | twins (5,7) with 5·7 = 35 = 6² − 1; (11,13) with 143 = 12² − 1; (137,139) "product α⁻¹ = 137" | `RH.RootTriangle.twins_round_twelve`, `silent_above_five` (join 668); `Dec30/TwinPrime/TwinForced.lean` | PROVED (first two) / WRONG (third) | 137·139 = 19043 = 138² − 1, not 137 (*chk*). |
| 17.9E.3 (35418) | RH and the twin-prime conjecture are dual aspects | none | OPEN (conjecture, DOC) | The twin-prime conjecture is not in the tree. |
| 17.9F (35436) | class number h(−3) = 1 | Mathlib `IsCyclotomicExtension.Rat.three_pid` (used in `hasSum_lattice`) | PROVED | — |
| 17.9F (35437) | Ljunggren–Cohn: F_n = m² only for n ∈ {0, 1, 2, 12} | `RH.FibSquares.fib_isSquare_iff`, `square_closure` (`Dec30/FibSquares/FibSquares.lean`) | PROVED | — |
| 17.9F (35437) | Dehn–Niven: arccos(1/3)/π is irrational | `RH.TwinNode.tet_irrational` with `cos_tet : cos tet = 1/3`, `tet_never_closes`, `gap_irrational` (`Dec26/TwinNode/PentagonQuasi.lean`) | PROVED | The inference to RH is WRONG (R1121 #33). |
| 17.9F (35457) | "Connes trace formula: UNPROVEN (equivalent to RH)" | RH proved (`RH.riemann_hypothesis`); Weil-criterion doors (`RH.QiCriterion.weilCriterionK`, `Vendor/Dec17/QiWire.lean`) | PARTLY | Missing: Weil positivity stated and derived from the proved RH. Lean shape: `∀ f test, 0 ≤ W(f ⋆ f̃)` from `riemann_hypothesis`. |
| 18.1 (35514) | 3D Navier–Stokes global regularity: smooth for all t on (A) ℝ³ and (B) 𝕋³, f = 0 | `RH.FluidBreakdown.breakdown_every_viscosity`, `not_navierStokesA_openai` (`Dec31/FluidBreakdown/FluidBreakdown.lean`, from OpenAI's theorem `UnforcedBreakdown`, a named statement); `RH.FiveProved.not_navierStokesA` (Alpöge–Buckmaster) | WRONG for (A) | Fefferman's (A) is false at every viscosity. (B), the torus, is not stated in the tree; `Fluid.lean`'s docstring records that Alpöge–Buckmaster's blow-up covers 𝕋³ too. |
| 18.2.1 (35528) | k_d² = F_{k_d} only in 3D: 36 ≠ 8, 144 = 144, 576 ≠ 46368 | `RH.FibSquares.square_closure` | PARTLY | Missing corollary: `Nat.fib k = k^2 ↔ k ∈ {0,1,12}`. The values F₆ = 8 and F₂₄ = 46368 are arithmetic. The kissing numbers for d ≠ 1, 2, 3 are not in the tree. "Bounds the cascade" is DOC. |
| 18.2.2 (35542) | 5, 6, 7 triangles at a vertex: 300°, 360°, 420° (blocked) | `RH.TwistedNode.sky_nodes` (Σ(6 − deg v) = 12), `RH.TwinNode.twelve_pentagons` | PROVED (closure) | The angle sums are arithmetic. |
| 18.2.3 (35552) | shells 1, 12, 42 = 7 × 6, 89; core 55 = F₁₀ | `RH.ThesisCh9.fcc_shells`, `fcc_cumulative` | WRONG | Same as the 17.3.5 row: 42 and 89 are not FCC shells. |
| 18.3.1 (35571) | exactly 12 pairs of orthogonal signed axis directions; each mode couples efficiently to exactly 12 triads | none | OPEN (count) / WRONG (triads) | 6·4/2 = 12 pairs is true; Lean: a `decide` on `Fin 6`. A Fourier mode has a continuum of triads. |
| 18.3.2 (35585) | 7 of 144 channels blocked (7 mod 3 = 1); Π(2K) ≤ (137/144)Π(K) | none | WRONG (asserted; R1230 Ch. 18) | Contradicted by the proved blow-up. |
| 18.3.3 (35599) | dΩ/dt = −2νP + S, with Ω = ½∫\|ω\|², P = ½∫\|∇ω\|², S = ∫ω·(ω·∇)u | none (`Dec25/IndexFlow/Crossing.lean` has only a linear analogue, `stretch_eigen`) | OPEN | True for smooth solutions on 𝕋³. Lean shape: on `IsNavierStokesSolution` (`RH.ColeyProblems`), `HasDerivAt Ω (−2ν P t + S t) t`. |
| 18.3.3 (35607) | \|S\| ≤ CΩ^{3/2}(137/144)ⁿ; with Poincaré, dΩ/dt ≤ −aΩ² + bΩ^{3/2} | none | WRONG | Poincaré gives P ≥ cΩ, a linear term, not −aΩ². The (137/144)ⁿ factor is asserted. |
| 18.3.3 (35617) | Ω′ ≤ −aΩ² + bΩ^{3/2} ⇒ Ω(t) ≤ max(Ω(0), (b/a)²) | none | OPEN (true lemma) | Lean: `a b > 0`, `Ω ≥ 0`, `∀ t, deriv Ω t ≤ −aΩ² + bΩ^{3/2}` ⇒ `Ω t ≤ max (Ω 0) ((b/a)^2)` (comparison, `image_le_of_deriv_right_le_deriv_boundary`-style). |
| 18.4.1 (35623) | bounded enstrophy for all t ⇒ u ∈ C^∞ (bootstrap) | none | OPEN | Classical on 𝕋³ (Leray/Kato: an H¹ bound gives global smoothness). Not in the tree. |
| 18.4.2 (35633) | ℝ³ from 𝕋³_L as L → ∞, bounds uniform in L | `breakdown_every_viscosity` | WRONG | — |
| 18.5 (35643) | 4D: k₄ = 24, 576 ≠ F₂₄; "4D NS admits blow-up", as against 3D | `breakdown_every_viscosity` (3D) | WRONG (the contrast) | 3D already blows up. k₄ = 24 is Musin's theorem (not in the tree; a named statement). |
| 18.6 (35661) | YM gap Δ = 1.728 GeV from 7/144 | proved YM gap at strong coupling: `RH.PatchWide.uniformGap_wide`, `RH.CurvatureGap.gap_ranges` | FIT | 1728 MeV is at n = 16.89, and φ¹⁷ m_e = 1825 MeV (R1230 §7.6). |
| T.1 (35682) | φ = (1 + √5)/2 = 2cos(π/5) = e^{iπ/5} + e^{−iπ/5} | `RH.OpenEnd.Shells.gold_two_cos`, `gold_euler` (`Dec30/OpenEnd/Shells.lean`); Mathlib `Real.cos_pi_div_five` | PROVED | — |
| T.2 (35690) | T_k = e^{±2πik/5}; A = T + T† has the values 2cos(2πk/5) | `RH.OpenEnd.Pentagon.plain_spectrum` {2, φ−1, −φ}, `twisted_spectrum` {−2, φ, 1−φ}, `rim_det`, `phase_on_rim` | PROVED | R1230 item 2: the mass hop is the Möbius (spinor) ring and is minus T₂ on the golden plane at 167. |
| T.2 (35692) | L = D − A has eigenvalues 2 − 2cos θ | `RH.OpenEnd.Pentagon.breathing_modes` (0, 3 − φ, 2 + φ), `lap_det` | PROVED (five sites) | — |
| T.2 (35693) | mass Hamiltonian H = −ln(A) = −ln[2cos(π/5)] | none | FIT | The sign slips at T.9c.1: "Ĉ = −ln φ ≈ 0.481", where −ln φ = −0.4812 (*chk*). |
| T.3 (35701) | φ* = φ (a sum of conjugate phases, so Hermitian) | `gold_euler` | PROVED (trivial) | — |
| T.4 (35711) | sin θ = v/c ⇒ γ = 1/√(1 − v²/c²) = sec θ | `RH.BoostRotation.rapidity`; `RH.MassRule.energy_momentum` (crystal form) | OPEN (trivial) | Lean: `|θ| < π/2 → 1/√(1 − sin²θ) = 1/cos θ`. |
| T.4 (35712) | m/m_e = φⁿ | none | FIT | R1230 item 3: the odd exponents sit on the golden ladder (`RH.GoldenLadder.ladder_length`); the number of steps is an input. |
| T.5 (35721) | integer winding ⇒ massless; non-integer ⇒ massive | `RH.Snap.dirac_snap`, `snap_of_int`, `snap_blurs` (`Jan01/Snap/Snap.lean`); `RH.TurnCost.closes_iff`, `mass_of_phase` | PROVED (closure algebra) | — |
| T.5 (35727) | muon n = 144/13 = 11.077; 11.077 × 72° = 797.5° = 2.215 turns; deficit 0.077 × 360° = 27.7° | none | WRONG (arithmetic) | 797.54° mod 360 = 77.54° (*chk*). The 27.7° is the fractional part of n times 360, not of the turns. |
| T.6 (35739) | M̂ = m_e[T̂ + T̂†]^n̂; iħ∂ψ/∂t = −ħc² ln(T + T†)·n̂·ψ | none | FIT / DOC | — |
| T.7 (35757) | \|e^{iθ}\| = 1 (unitary); Tₙ(cos θ) = cos nθ | Mathlib `Polynomial.Chebyshev.T_real_cos`; `RH.OneLoop.trace_rotation` (tr T(2cos θ)ⁿ = 2cos nθ), `trace_boost` (`Dec31/OneLoop/Transfer.lean`) | PROVED | — |
| T.7 (35758) | "φⁿ are eigenvalues of the Hermitian Aⁿ" | `RH.OpenEnd.Pentagon.mobius_hops` (Fibonacci), `twisted_spectrum` | PROVED | Holds on the Möbius ring, not on the plain pentagon. |
| T.7a (35787) | A = Σ e^{iS/ħ} = Σ[cos(S/ħ) + i sin(S/ħ)]; least action = phase coherence | `RH.OpenEnd.Rounds.rounds_are_paths` (Feynman's sum over closed paths); `RH.OneLoop.feynman_real_time`; **`RH.SchrodingerJoin.all_paths`** (the amplitude on our lattice, in any potential, is the sum over all paths; join 835), `fringes`, `pattern_follows` | PROVED (the sum over paths) / DOC (stationary phase) | Euler's formula is trivial; the stationary-phase reading is DOC. |
| T.8 (35796) | ω₀ = (m_e c²/ħ)φⁿ; the tick of reality is π/5 = 36° | none | FIT | — |
| T.9 (35808) | solar angle θ₁₂ ≈ 33.45° close to 36° | none | FIT | — |
| T.9a (35833) | Noether current j^μ = 2 Im(ψ*∂^μψ) | `RH.SchrodingerJoin.current` (Jan01/SchrodingerJoin/Current.lean, join 819) | PROVED for Schrödinger, in any real potential | `j = Im(ψ*∇ψ)/m`. Klein–Gordon's is not written. |
| T.9a (35843) | colour R + G + B = 0 (mod 3); charge Q = W ∈ ℤ | `RH.ColourStack.colour_add`, `colour_eq_height`, `colour_zero_iff` | PROVED (colour) | Baryon number B = W₃/3 is DOC. |
| T.9b (35853) | F_n = (φⁿ − ψⁿ)/√5; φ¹² = 321.9969, F₁₂ = 144 | Mathlib `Real.coe_fib_eq`; `GoldenAngle.pell` (φ¹² = 161 + 72√5) | PROVED | — |
| T.9b (35874) | F₁₂ = ([2cos(π/5)]¹² − [2cos(4π/5)]¹²)/√5 = 144 | none | WRONG | 2cos(4π/5) = −φ, so the expression is 0 (*chk*). The correct form uses ψ = 2cos(3π/5) = −1/φ. |
| T.9b (35858) | Newton–Hales: k₃ = 12; Kepler (FCC densest, proved 1998) | contacts: `twelve_neighbours`, `cuboct_kissing_vendored` | OPEN (named) | Schütte–van der Waerden and Hales/Flyspeck are in HOL Light, not Lean; cite them as named statements. |
| T.9c.1 (35916) | Ĥ = H₀ × Ĉ × ŵ × Ĝ, with H₀ = ħc/a ≈ 1.5 GeV (a = 0.13 fm), ŵ = 1 − 7n̂/144, Ĝ = 3/2 | none | FIT | ħc/0.13 fm = 1517.9 MeV (*chk*); R1230 Level 7 has a = 0.12866 fm and 1533.7 MeV. |
| T.9c.2 (35938) | mₙ = m_e φⁿ(1 ± α/7)^k, n = (B² − B − k)/B, 1 ± α/7 = 1 ± 1/959 | none | FIT (α, speculative) | 7 × 137 = 959. μ and τ come out to 0.13% and 0.01% (R1230 §5.1–5.2). |
| T.9c.3 (35996) | φ^{1/B} − 1 ≈ 5α: 5.31α (B = 13), 3.69α (18), 2.57α (26) | none | WRONG / FIT | (*chk*) The values are 5.17α, 3.71α, 2.56α, so "≈ 5α" holds only at B = 13. |
| T.9c.3 (35988) | Higgs μ² ~ 7Δ² | none | FIT | — |
| T.9c.4 (36016) | pitch p = 7α/(1 + 7α) = 7/144 exactly | none | OPEN (arithmetic) | Exact only at α = 1/137: 7/(137 + 7). `field_simp`. |
| T.9c.4 (36025) | Q_obs = Q_bare(1 − 7/144)ⁿ ∏(1 ± α/7)^k | none | FIT | — |
| T.9c.5 (36039) | 12 = 1 + 4 + 7; active 8, so 12/8 = 3/2 | none | PARTLY / FIT | 12 = 1 + 4 + 7 is true on the crystal (R1230 §2.1, a check, no Lean); the 3/2 is put in. |
| T.9c.5 (36045) | g = 2(1 + α/2π)(3/2)⁻¹ | none | WRONG | This gives g = 1.335 (*chk*). |
| T.9c.5 (36048) | m_p/m_e = 6π⁵ | none | FIT | 6π⁵ = 1836.118 against 1836.153 (*chk*). |
| T.9c.5 (36051) | sin²θ_W = 3/13; α_s(M_Z) = (12/13)α × correction | none | FIT | 3/13 = 0.2308. R1230 Level 7 reads α_s as a fit. |
| T.9c.7 (36092) | "on the lattice [x̂, p̂] = ia(ħ/a) = iħ, exact" | none | WRONG / OPEN (corrected) | In finite dimensions no XP − PX = c·1 with c ≠ 0 (take the trace). On ℓ²(ℤ) with the lattice momentum, [x, p] = iħ cos(a p/ħ). Lean: `∀ X P : Matrix n n ℂ, X*P − P*X = c • 1 → n ≠ 0 → c = 0`. |
| T.9c.7 (36101) | Born rule: P = \|ψ\|², the phase drops out | `RH.Snap.snap_diag` (Born weights kept), `snap_idem_iff`, `snap_of_int`, `readout_z2`; `RH.MeasurementFrobenius.readout` | PARTLY | Proved: the channel algebra (the snap keeps the diagonal and commits to integer windings). Missing: the uniqueness of \|ψ\|² (Gleason/Busch form). The collapse reading is speculative (Snap's docstring). |
| T.9c.7 (36111) | A = T + T† Hermitian ⇒ real eigenvalues ⇒ mass spectrum | `RH.OpenEnd.Pentagon.*`; `RH.OpenEnd.ResonanceEveryLevel.symm_herm` | PROVED (Hermitian part) | Which n gives which mass is FIT. |
| T.9c.8 (36121) | Ĥ = −(ħc/a) ln[2cos(π/5)](1 − 7n̂/144)(3/2): "one equation for all physics" | none | FIT | — |
| T.9c.9 (36148) | m_μ = m_e φ^{144/13}, m_τ = m_e φ^{305/18}; later "φ^{161/18}/φ^{144/13} ≈ 16.82" | none | FIT / WRONG (typo) | (*chk*) 206.51 against 206.768, and 3476.8 against 3477.2. With 305/18 the ratio is 16.836; with 161/18 as written it is 0.358. |
| T.9c.9 (36184) | couplings 1/137, 1/7, 1/Z_B²; gravity φ^{−214} | none | FIT | φ^{−214} = 1.891·10⁻⁴⁵ against (m_e/M_P)² = 1.752·10⁻⁴⁵, 8% apart (R1230 Level 7). |
| Final (36283) | 5-fold cannot tile 3D; 12 = 5 + 7 | `RH.ThesisCh9.crystallographic_restriction` (`Dec30/ThesisCh9/Tiling.lean`) | PROVED | — |
| Final (36384) | "pitch = 7π/72" | `RH.OpenEnd.Pentagon.tetra_gap`; `RH.TwinNode.gap` | WRONG | The five-tetrahedra gap is 7.356°, not 17.5° (R1230 §0.2). |
| Final (36311) | 214 = 2·107, 107 = 2·54 − 1, 54 = (12 + 6)·3, 47 = 4·12 − 1 | none | FIT | The arithmetic is true; 107 is not derived (project memory, "Gravity goes the opposite Frobenius"). |
| Final (36444) | Ω_Λ = 13/19, η_B = 4/φ⁴⁷, 54 e-folds of inflation | none | FIT | R1230 §10.1–10.5: the dark-energy share changes with time. |

**Most provable next:**
1. **Z_Λ has no zero with Re s > ½** (17.1): join `RH.EisensteinTorus.hasSum_lattice` / `Leta0` with `RH.riemann_hypothesis` and `RH.generalized_riemann_hypothesis` at χ₋₃. This replaces the chain's false "L(s, χ₋₃) ≠ 0 by Dirichlet" with a true theorem.
2. **The cross-colour sum is identically zero** (16.2), and the three-phase sum vanishes. Both are short trigonometry joined to `RH.Stacking.om_cube`. They show the trichromatic coupling is empty as written.
3. **29/8 = 2 + F₇/F₆, missing 2 + φ by ψ⁶/8**, and **δ_CP = π/φ² = half the golden angle**. Both follow from `RH.OpenEnd.GoldenAngle.fib_add_two_phi` and Mathlib's `Real.fib_succ_sub_goldenRatio_mul_fib`.
4. **SSH at σ = ½**: h = cos(k/2)e^{−ik/2}; at k = 2π/5 it is (φ/2)e^{−iπ/5}; and it has a zero iff σ = ½ (at k = π). This joins `RH.OpenEnd.Winding.ssh_winding` with `Shells.gold_two_cos`.
5. **The chiral-symmetry spectrum lemma** and **the finite-dimensional no-go for [X, P] = c·1** (trace), corrections to 17.3.4 and T.9c.7 beside `RH.Snap` and `RH.OneLoop`. Also **`Nat.fib k = k² ↔ k ∈ {0, 1, 12}`**, a corollary of `RH.FibSquares.fib_isSquare_iff`.
6. **Navier–Stokes, to prove**: the enstrophy ODE comparison lemma (true mathematics) and the identity dΩ/dt = −2νP + S on `RH.ColeyProblems.IsNavierStokesSolution`. The chain's regularity claim itself is refuted in the tree: `RH.FluidBreakdown.breakdown_every_viscosity` and `not_navierStokesA_openai` show (A) is false at every viscosity.

