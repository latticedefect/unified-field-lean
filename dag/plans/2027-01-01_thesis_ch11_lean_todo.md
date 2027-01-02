# Thesis chapter 11 (September text), "Quantum Mechanics from Brandt Arithmetic": the Lean work list

Source: `latticedefect/new-physics`, `thesis_final/11_qm_brandt_arithmetic/chapter.md` at `df9e46f0c` (committed
2026-09-25 05:02 UTC, before Astra's rewrite; 3307 lines, read whole). Only that file was read. The text is kept in this
session's scratchpad (`.git/info/exclude` could not be written from this session; see the report). Tom's thesis Lean:
`intake/raw/thesis_lean_framework/Framework` (in it `by sage` is sorry).

New Lean: `Vendor/Whole/Jan01/ThesisCh11/`, namespace `RH.ThesisCh11`. The operator throughout is the tree's
`B₂(167)` (`RH.Connect.BrandtGolden.brandt167`, equal to `RH.Connect.BrandtCharpoly.brandt167` by `RH.ThesisCh4.same_matrix`),
its golden vectors `gold1 = e₄ − e₆`, `gold2 = e₇ − e₈` and the golden block `A = [[0, −1], [−1, −1]]`.

Status key: **tree** = already a theorem, joined by name; **new** = proved in `ThesisCh11` (standard axioms only);
**number** = a floating-point value of the chapter, recorded, no Lean; **ident** = the chapter's own identification tier, a
reading and not a statement; **spec** = α or mass reading, speculative; **corr** = the chapter is wrong or imprecise here.

**Lean, built** (2027-01-01): `Vendor/Whole/Jan01/ThesisCh11/{Paths, QM, Bell, Frames, Gaussian, Tables, Closes, Axioms}.lean`; `Axioms` prints
146 theorems (with `Closes`, the second pass), every one on `propext`, `Classical.choice`, `Quot.sound` or fewer; no `sorry`. Namespaces: `RH.ThesisCh11` (Paths, QM),
`RH.ThesisCh11.Bell`, `.Frames`, `.Gaussian`, `.Tables`; Tom's `born_conservation` under his `RH.Thesis.Framework.QuantumMechanics`.
Joins record §786. Count: 228 items; 116 proved here (some also joined), 57 joined to the tree by name alone, 55 numbers,
identifications, citations and speculative readings as marked; 6 corrections (below).

## §11.1 The flip operator as Hamiltonian

| # | item | use | status |
|---|---|---|---|
| 1 | `H = 3I − B₂`, `H𝟏 = 0`, `Tr H = 41`, `Tr H² = 161` | the Hamiltonian | tree `RH.ThesisCh4.H_photon`, `H_traces` |
| 2 | `U(t) = e^{−iB₂t}` unitary to 8·10⁻¹⁵ / 3·10⁻³⁶ | unitarity | **new** `Closes.flip_unitary`: `U(t)†WU(t) = W` for every `t`, exactly, in the mass pairing; `Closes.flip_born` |
| 3 | spectrum real ⇒ `e^{−iBt}` unitary (in the mass pairing) | unitarity = Ramanujan | tree: detailed balance `wᵢBᵢⱼ = wⱼBⱼᵢ` is **new** `detailed_balance`; real spectrum `RH.ThesisCh4.charpoly_real` |
| 4 | tree eigenvalue `λ(s) = q^s + q^{1−s}`; trivial `s ∈ {0,1}` gives `q + 1` | series classification | **new** `lambda_trivial` |
| 5 | real `s > 1` ⇒ `λ(s) > q + 1` (the lepton domain is off the spectrum) | §11.1a | **new** `lambda_gt_of_one_lt` |
| 6 | the fifteen `λ` in three series; no complementary-series cusp mode (Deligne) | table | tree `RH.ThesisCh10.Ihara.ramanujan_circle_167`, `RH.ThesisCh4.eigenvalue_bound` |
| 7 | `t_k = θ_k/log 2`, golden `t = 1.948376, 3.144806` | end-of-time energies | number; `3.1448` 0.1 % from π, a coincidence as the chapter says |
| 8 | on the line `H = (√q − 1)² + 2√q(1 − cos(t log q))` | mass gap = threshold | **new** `line_dispersion` |
| 9 | bottom `(√q − 1)²`; at `q = 2` `3 − 2√2` | gap | tree `RH.Thesis.Framework.YangMills.massGap_eq` |
| 10 | photon at the Ihara roots `u = 1, 1/q`: `1 − 3u + 2u² = (1 − u)(1 − 2u)` | photon off the line | tree `RH.ThesisCh10.Ihara.eisenstein_roots` |
| 11 | Maass spectra at 23, 67; Selberg `r = 1.393, 0.678` | precision note | number |
| 12 | electron anchor `x = 1` on the line, `cos²(τ log 2) = 1/8` | §11.1a | tree `RH.ThesisCh7.Golden.electron_anchor_cos` |
| 13 | muon / tau `s = 7.6918…, 11.7637…`; bits above `log 3` | §11.1a | spec (mass) + number |
| 14 | `|z_a| = 2^{1/2 − Re s}`, `= 1` iff `Re s = ½` | the flip is free on the line | **new** `weight_norm_one_iff` |
| 15 | electron gap to golden `t`: `0.203538085429` | exception | number (checked: `1.948375598742 − 1.744837513313`) |
| 16 | `P_a(u) = 1 + u − u² = 1` iff `u ∈ {0, 1}` | electron at `u = 1` | **new** `golden_factor_eq_one_iff` |
| 17 | `det(I − B) = 94 = (−2)·1·(−47)` | the whole determinant at the electron | **new** `det_one_sub` (from `charpoly_eq`, `Q_b(1) = −47`: tree `qb_evals`) |
| 18 | every factor of `det(I − uB)` positive for `0 ≤ u < 1/3` | lepton domain | **new** `factors_pos` (from `eigenvalue_bound`) |
| 19 | Berry–Keating / BBM parallel; monodromy pairing | structural parallel | ident |

## §11.2 Complex amplitudes and the Born rule

| # | item | use | status |
|---|---|---|---|
| 20 | `∑ⱼ |U_{ji}|² = 1` for unitary `U` (Tom's `born_conservation`) | conservation = unitarity | **new** `RH.Thesis.Framework.QuantumMechanics.born_conservation`, Tom's statement and proof, ported |
| 21 | reversed amplitude `(U†)_{if} = conj U_{fi}`, so `(U†)_{if}U_{fi} = |U_{fi}|² ≥ 0` | the square is the round trip | **new** `round_trip` |
| 22 | `|⟨j|U|i⟩|² = ⟨j|U|i⟩⟨i|U†|j⟩` | Born = round trip = OS-3 | **new** `round_trip` (identity); OS-3 reading ident |
| 23 | on the golden plane `tr A^{2n} = L_{2n}`, `3, 7, 18, 47, 123, 322, …` | round trip = height | tree `RH.ThesisCh7.Golden.golden_traces`; `843, 2207, 5778, 15127` **new** `lucas_values` |
| 24 | `−L_k` on odd powers: `tr A^k = (−1)^k L_k` | sign | **new** `golden_odd_traces` |
| 25 | `1 − 3u² + u⁴ = P_a(u)P_a(−u)` | round-trip determinant | **new** `round_trip_factor` |
| 26 | `∑ L_{2n}u^{2n} = (2 − 3u²)/(1 − 3u² + u⁴)` | generating function | **new** `lucas_gf_rec` (as the recurrence `L_{2n+4} = 3L_{2n+2} − L_{2n}` with `L_0 = 2, L_2 = 3`) |
| 27 | golden Ihara factor `(1 + φu + 2u²)(1 − u/φ + 2u²) = 1 + u + 3u² + 2u³ + 4u⁴` | "not the same quartic" | **new** `golden_ihara_quartic` |
| 28 | the `L_{2n}` are the trace-form heights `Tr(w x²)` at `w = 1` | round trip = height | tree `RH.ThesisCh7.Golden.trace_form_gram` (ident for "round trip = height") |
| 29 | `∑_f |U_{fi}|² = (U†U)_{ii} = 1` | normalization | item 20 |
| 30 | radial multiplicative weight `f(r) = r^α` with `2f(1/√2) = 1` ⇒ `α = 2` | the exponent is forced | **new** `born_exponent` |
| 31 | Gleason on `ℂ⁴` | the projector rule | **new** `Bounds.trace_form`, `born_quadratic`, `born_pure`: a linear measure is `tr(ρ·)`, `|⟨m|ψ⟩|²` for a pure preparation; Gleason's step from additivity to linearity (dim ≥ 3) cited (Gleason 1957), not ported |
| 32 | `M = [[0,1],[1,1]]`, `j(Mⁿ, 1/φ) = φⁿ`, Jacobian `φ^{−2n} = |uₙ|²` | half-density | tree `RH.ThesisCh7.Golden.automorphy`, `mobius_jacobian` |
| 33 | `M² = [[1,1],[1,2]]`, `tr = 3`, `tr² − 4 det = 5` | 2, 3, 5 spine | **new** `fib_square` |
| 34 | conservation = unitarity = Ramanujan | one fact | ident; the unitarity step is item 20 |
| 35 | `P = B/3` stochastic: `Pᵢⱼ ≥ 0`, `∑ⱼ Pᵢⱼ = 1` (Ward) | (a) Markov | **new** `stochastic` (Ward rows, tree `RH.JL167.B167_nonneg`) |
| 36 | Ward `B𝟏 = 3·𝟏` at 167, 197, 263, 349 | every level | tree `RH.ThesisCh8.Sept.photon_every_level` |
| 37 | `P^{2k} = (P^k)ᵀP^k ⪰ 0` when `P` symmetric; raw `P` not | (c) OS-3 | **new** `gram_posSemidef` (Mathlib `posSemidef_conjTranspose_mul_self`) |
| 38 | the raw `P` is not symmetric (so the pairing is needed) | (c) | **new** `not_symmetric` |
| 39 | Krein–Born (Turok) `p = tr(S†P_f S P_i)` | indefinite metric | ident |
| 40 | magic angle `tan²θ = q`: `sec² = q + 1`, `cot² = 1/q`, `cos² = 1/(q + 1)` | one angle, Born and Ward | **new** `magic_angle` |
| 41 | `cos²θ_magic = 1/4, 1/12` at `q = 3, 11` | Bekenstein, Connes `ξ₀` | **new** `magic_angle` (values); readings ident |
| 42 | photon Krein norm `+3`; index `8 − 7 = 1` | time = index | tree `RH.ThesisCh4.krein_signature` |
| 43 | `a₂ = N_{B2} = 20 = σ₁S` | spectral action | item 181 |
| 44 | `|λ/2| ≤ √2` for the 14 cusp modes, photon `3/2` outside | Viazovska shell | tree `RH.ThesisCh10.Ihara.ramanujan_circle_167`, `eigenvalue_bound`; ident for "magic function = Deligne" |
| 45 | `S = D^{−1/2}BD^{1/2}` Hermitian; inertia `(8, 7)`, none null | Krein space `Π₇` | tree `krein_signature`, `RH.ThesisCh4.det_B` |
| 46 | `J = sign S`, `J² = I`, `tr J = 1` | fundamental symmetry | follows from item 45 (`tr J = 8 − 7`); ident |
| 47 | `U = e^{−iSt}` Hilbert- and Krein-unitary | one evolution | **new** `Closes.weighted_unitary` (any real `B` with `WB = BᵀW`); the Krein form is a further function of `S`, not built |
| 48 | golden pair `Π₁`: `[v,v] = λ|v|²`, `+1/φ`, `−φ` | chirality = straddle | **new** `golden_krein_norms` (the signs: `gp_pos`, `gm_neg`) |
| 49 | Krein "physical/ghost" ≠ Chapter 7's two places | labelling note | ident |
| 50 | occupation `N = (λt − 4t²)/(1 − λt + 2t²)`, sign `= sign(λ − 4t)` when denominator positive | Krein sign = occupation sign | **new** `occupation_sign` |
| 51 | counts `(11, 12)` at 263, `(15, 14)` at 349 | the split | tree `RH.ThesisCh4.Signatures.krein_ladder` |
| 52 | resolvent split at muon/tau, ratios `1.1412, 1.1475` | residue moves the rung | spec (mass) + number |
| 53 | `P_± = (I ± J)/2`, ranks `8, 7` | ghost decoupled | follows from 45; `[U, J] = 0` because both are functions of `S` (ident for Pais–Uhlenbeck) |

## §11.3 The qubit `q = 2`

| # | item | use | status |
|---|---|---|---|
| 54 | 28 Bass–Ihara poles on `|u| = 1/√2` (Tom: `bass_ihara_poles : 28 = 2·14 := by sage`) | qubit amplitude | tree `RH.ThesisCh10.Ihara.ramanujan_circle_167` (the real statement; Tom's is arithmetic) |
| 55 | `15 − 1 = 14 = 2 + 12` (Tom's `cuspidal_quantum_modes`) | quantum modes | tree `RH.Thesis.Framework.Constants.H_167_split` |
| 56 | Born probability `1/q = 1/2`; `1/√3` at `q = 3` | qubit vs qutrit | **new** `magic_angle` (cot²); ident |

## §11.4 ħ and spin-½

| # | item | use | status |
|---|---|---|---|
| 57 | ħ = action per radian; the 2π is the modular period | reading | ident |
| 58 | `R(2π) = −1`, `R(4π) = 1` | spin-½ | tree `RH.ThesisCh4.SL2Abelian.four_spin`; ident for "the √q cover" |
| 59 | on orbit-a `W₁₆₇ = −I` (scalar), Galois `σ` = swap, product `−σ_x` | two `ℤ₂`'s, CPT | tree `RH.ThesisCh4.fricke_minus`, `RH.ThesisCh4.frob_on_golden`; Galois as `X_g A X_g = −I − A` **new** `galois_exchange` |
| 60 | golden pair = roots of `T² + T − 1`, fundamental unit of `ℤ[φ]` and its conjugate (norm −1) | icosian unit | tree `RH.ThesisCh7.Golden.golden_units` |
| 61 | `ℤ[φ]`-lattice of rank 4 = E₈ (icosians) | one ring | cited (Conway–Sloane); tree ``Vendor.Whole.Dec31.ThesisCh7.GoldenPID` (`isPrincipalIdealRing`)` for `ℤ[φ]` a PID |
| 62 | Galois-orbit dimensions `(2,12), (1,5,10), (5,17), (11,17)`; no 4 | no gravitino | sums **new** `orbit_dims` (`14, 16, 22, 28` = genus); the orbit splits themselves stay Sage (ident for spin-3/2) |

## §11.5 Path integral, collapse, shared paths

| # | item | use | status |
|---|---|---|---|
| 63 | `Tr U = ∑ e^{−iE_kt}` = log-derivative of Ihara | path integral | ident |
| 64 | out-degrees sum to 45 | no undirected graph | **new** `out_degree_sum` |
| 65 | `N_m` from `−u d/du log det(I − uB + 2u²I)`: `4, −10, 10, −2, 24, 68, 144, 158` | the Ihara histories | **new** `pencil_traces` (`N_m = Tr s_m`, `s_m = Bs_{m−1} − 2s_{m−2}`, `s₀ = 2I`) |
| 66 | Möbius: `π₂ = (N₂ − N₁)/2 = −7` | "negative cycle count" | **new** `pencil_pi_two` |
| 67 | `det(I − uB + 2u²I) = (1 − u)(1 − 2u)∏(1 − a_f u + 2u²)` | factorisation | tree `RH.ThesisCh10.Ihara.bass_change`, `eisenstein_roots`; `RH.ThesisCh5.BowenLanford.pencil_rescale` |
| 68 | directed Bowen–Lanford: `1/det(I − uB) = ∏(1 − u^{|γ|})^{−1}`, `tr B^k = ∑_{d∣k} dπ_d` | Euler product restored | tree `RH.ThesisCh5.FlipOrbits.walks_are_orbit_sums`, `det_as_orbits` |
| 69 | `π_d = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881` | prime flip orbits | tree `RH.ThesisCh5.BowenLanford.prime_orbits_167_counted` |
| 70 | `π₁..π₄` at 197, 263, 349 | tower | tree `RH.ThesisCh5.BowenLanford.prime_orbits_197_counted`, `_263_`, `_349_` |
| 71 | with `(1 − u²)^e` in front `π₂ = e − 7`; `e = 15/2` gives `½` | orbifold weight | **new** `pencil_pi_two` (the `e`-shift) |
| 72 | `u = t/(1 + 2t²)`: `det(I − uB) = det(I − tB + 2t²I)/(1 + 2t²)^H` | mass equation = path integral | **new** `change_of_variable` (any square matrix) |
| 73 | `det(I − uB + 2u²I) = u^H charpoly(B)((1 + 2u²)/u)` | Satake pairs | tree `RH.ThesisCh10.Ihara.bass_change` |
| 74 | `−log det` at the muon root: fermionic sign | sign | number |
| 75 | `W² = I`, projects on `±1`; `[W, T₂] = 0` | collapse | tree `RH.Connect.BrandtGolden.frob167_comm_vendored` |
| 76 | KO-dimension 6 signs `(+, +, −)` | `W = J` | **corrected, join 1033**: with chapter 5's grading the network at 167 has KO-dimension 0 and no other (`RH.NightQuantum.NetworkKO.only_ko_zero`) |
| 77 | "Sage's Fricke gives orbit-a `+1`" | convention catch | **corr**: the Fricke permutation `(4 6)(7 8)` is `−1` on orbit-a (`RH.ThesisCh4.fricke_minus`); orbit-a is the `N₋ = 2` sector, as §11.5.2b and §11.6.9 themselves say |
| 78 | Hecke algebra `ℚ(√5) × K₁₂` | two factors | tree `RH.ThesisCh4.golden_split`, `RH.ThesisCh5.Wires2.hecke_algebra` |
| 79 | `W = −1` eigenforms have zero component at `𝔽₁₆₇`-cells | observer dependence | tree `RH.ThesisCh4.golden_off_cm`, `frob_fixed_eleven` (the golden vectors vanish on all 11 fixed cells) |
| 80 | "11 cells over `𝔽₁₆₇`, the 4 conjugate pairs" | count | **corr**: 11 + 4 = 15 cells; the 4 non-rational cells form **2** conjugate pairs `(4 6)(7 8)` (`frob_fixed_eleven`) |
| 81 | `θ_i` dims `≤ 13` at rational cells, `15` at the others | theta spaces | ident (Sugiyama); the vanishing is item 79 |
| 82 | Bell circuit `H⊗I` then CNOT: `|Φ⁺⟩`, two histories | shared path | **new** `bell_circuit` |
| 83 | `Φ⁺` reduced states `I/2` | entangled | **new** `coev_reduced` |
| 84 | `E₀₀ = E₀₁ = E₁₀ = 1/√2`, `E₁₁ = −1/√2`, `S = 2√2` | Tsirelson value | **new** `chsh_golden` (on the golden operators, §11.5.2d) |
| 85 | `p(a,b|x,y) = (1 + abE)/4`; marginals `½` | no-signalling | **new** `no_signalling` |
| 86 | local deterministic `S_λ ∈ {−2, 2}` over all 16 assignments | Bell no-go | **new** `local_chsh` |
| 87 | golden sector `G = ker(B² + B − I)`, basis `e₄ − e₆`, `e₇ − e₈`, `BR = RA` | §11.5.2d | tree `RH.Connect.BrandtGolden.brandt_on_golden_vendored`, `brandt_golden_poly_gold1_vendored` |
| 88 | `RᵀD^{−1}R = 2I` | isometric embedding | **new** `golden_gram` (`w = 1` on `{4,6,7,8}`) |
| 89 | `Z_g = (2A + I)/√5`, `X_g = JZ_g`; `Z² = X² = I`, `{Z, X} = 0`, `XAX = −I − A` | local `M₂` | **new** `golden_pauli`, `galois_exchange` (integer form `√5 Z_g`, `√5 X_g`) |
| 90 | `{I, Z, X, J}` spans `M₂` | full algebra | **new** `golden_pauli_basis` |
| 91 | `(B ⊗ I)(R ⊗ R) = (R ⊗ R)(A ⊗ I)` | two-copy embedding | **new** `two_copy` (`Matrix.mul_kronecker_mul`) |
| 92 | `⟨ω|C ⊗ D|ω⟩ = tr(CᵀD)` at `ω = vec I` | coevaluation | **new** `coev_pairing` |
| 93 | `P_Ω = (I + C_pair)/4`, `C_pair = Z⊗Z + X⊗X + J⊗J` | Bell projector | **new** `pair_projector` |
| 94 | `H_pair = −C_pair` has charpoly `(u + 3)(u − 1)³`, unique ground `Ω` | intrinsic option | **new** `pair_spectrum` (eigenbasis and trace) |
| 95 | `Δ_O ω = 0` for every `O` | gluing residual | **new** `residual_coev` |
| 96 | `K_Z = ½Δ_ZᵀΔ_Z = I − Z⊗Z`, same for `X` | Ward square | **new** `ward_square` |
| 97 | `H_sync = 2I − Z⊗Z − X⊗X`, charpoly `u(u − 2)²(u − 4)`, kernel `Kω` | positive bond | **new** `sync_spectrum` |
| 98 | `H_{α,β}` charpoly `u(u − 2α)(u − 2β)(u − 2(α + β))` | no tuning | **new** `sync_family` |
| 99 | each residual alone has a 2-dim kernel | both channels needed | **new** `sync_family` (the eigenvalues `0, 2α` at `β = 0` twice) |
| 100 | `P₀ = ((I + Z⊗Z)/2)((I + X⊗X)/2) = P_Ω`; `C_pair = 4P₀ − I` | zero-mismatch projector | **new** `zero_mismatch` |
| 101 | `P₁₁₁ = J/3`, `Q = I − P`; `|ℓᵢ|² = 1/3`, `|tᵢ|² = 2/3` | magic-angle frame | tree `RH.ThesisCh4.Small.projectors`, `axis_cos_sq`; **new** `transverse_frame` |
| 102 | `tᵢ` sum zero, pairwise `−1/3` (120°), `∑ tᵢtᵢᵀ = Q` | tight frame | **new** `transverse_frame` |
| 103 | `∑ ½Δ_{Oᵢ}ᵀΔ_{Oᵢ} = H_sync` for a tight frame `cᵢ` | frame generates both channels | **new** `frame_generates` |
| 104 | E₈ `∑ rrᵀ = 60 I₈` | isotropy | tree `RH.ThesisCh4.Leftovers.e8_second_moment` |
| 105 | `S₃`-invariant symmetric 3 × 3 coupling `= κI + η𝟏𝟏ᵀ` | equal stiffness | **new** `s3_coupling` |
| 106 | `G = [[2,−1],[−1,2]]`, `S = G^{1/2}` explicit, `S² = G`, `det S = √3` | polar map | **new** `polar_factor` |
| 107 | `XXᵀ = G^{−1}`, `Y = SX`, `YYᵀ = I`, `|Yᵢ|² = 2/3` | normalised columns | **new** `polar_columns` |
| 108 | scalar residual rank 1 vs pair bond rank 3 | no rewrite | **new** `sync_spectrum` (rank 3: three nonzero eigenvalues); the scalar side is receipt 194 (ident) |
| 109 | `Δ vec T = vec(TO_Lᵀ − O_RᵀT)` | intertwining defect | **new** `vec_identity` |
| 110 | commuting with `Z_g` and `X_g` forces `T = tI` | aligned transport | **new** `commutant` |
| 111 | `P_colour = ½(𝟏𝟏ᵀ − I) = P − ½Q` | 50/50 colour hop | tree `RH.ThesisCh4.colour_hop` |
| 112 | `⅙∑_{i≠j}(e_j − e_i)(e_j − e_i)ᵀ = Q` | `A₂` hexagon | **new** `hexagon_frame` |
| 113 | `L = I − P_colour = 3Q/2`, `cᵀLc = ½∑(r − g)²` | confinement candidate | tree `RH.ThesisCh4.imbalance_energy`; **new** `colour_laplacian` |
| 114 | hexagon Laplacian energies `2 − 2cos(πk/3) = 0, 1, 3, 4, 3, 1` | winding energies | **new** `hexagon_energies` |
| 115 | `r_{A₂}(p) = 6(1 + χ₃(p))` at a prime; 0, 6, 0, 12 at `q = 2, 3, 5, 7` | prime selector | **new** `a2_shells` (at 2, 3, 5, 7, 13, 107, 167 by count) |
| 116 | Frobenius `k ↦ pk mod 6`; `p ≡ 5` reverses, `≡ 1` keeps; energy unchanged | chirality | **new** `frobenius_winding` |
| 117 | 167, 197, 263 `≡ 5 (6)`, inert in `ℚ(√5)`; 349 `≡ 1 (6)`, split | level table | **new** `level_residues` |
| 118 | `n_e = Z_A n_c² − 1 = N_{B6} − (Z_B² + 1) = 2F₁₀ − F₄ = 107` | three routes | tree `RH.Thesis.Framework.Constants.n_e_forced`; **new** `depth_three_routes` |
| 119 | `N_e = 4·107 = 428 = 429 − 1`, `lcm(3, 143) = 429` | collective closure | tree `RH.ThesisCh4.SmallClosures.lcm_429`; **new** `depth_three_routes` |
| 120 | `107 ≡ 2 (3)`, `≡ 5 (6)`, `H(107) = 10` | no norm-107 shell | **new** `level_residues`; tree `RH.ThesisCh4.Cascade.class_numbers` |
| 121 | deterministic evolution, "the marble rolls because it was pushed" | interpretation | ident (Tom's reading, kept) |
| 122 | `[x, B₂] ≠ 0` | uncertainty | **new** `position_not_commute` |
| 123 | `n_sp² + n_int² = q²` ⇒ `n_sp n_int ≤ q²/2`; `2/q² = ½` at 2, `2/9` at 3 | the ½ | **new** `walk_budget` |
| 124 | decoherence `(√2/3)^k`; gap `3 − 2√2` | Ramanujan decay | tree `massGap_eq`; ident |
| 125 | Deligne `|a₂| ≤ 2√2` = Tsirelson `2√2`; `γ_EM = √8` | same number | **new** `chsh_golden` gives the Bell value from the golden `M₂` (not from Deligne, as the chapter says); ident |
| 126 | `2√3` at `ℓ = 3` | Bell at 3 | **new** `Bounds.ell_not_chsh`, `ramanujan_eq_tsirelson_iff`, `tsirelson_matrix` (Mathlib's `tsirelson_inequality`): **settled** — no two-party quantum CHSH value reaches `2√ℓ` for `ℓ > 2`; `2√ℓ` is Tsirelson's value only at `ℓ = 2` |

## §11.6 Time and the crystallographic restriction

| # | item | use | status |
|---|---|---|---|
| 127 | Kuramoto 89 %, Sakaguchi `α = 2π/3` | arrow | number; ident |
| 128 | `2cos(2π/3) = −1`, `2cos(2π/5) = 1/φ`, `2cos(2π/8) = √2` | time / matter / spin | **new** `crystallographic` |
| 129 | `2cos(π/n)`, `n = 3, 4, 5, 6`: `1, √2, φ, √3` | Chebyshev hierarchy | tree `RH.Thesis.Framework.YangMills.chebyshev_values`; `n = 3` in **new** `crystallographic` |
| 130 | cross-shell fraction `3/7` | Elser–Sloane | ident |
| 131 | walk budget `n_s² + n_i² = 9` ⇒ `n_i = 3√(1 − v²/c²)` | Route A | **new** `time_dilation` |
| 132 | FCC tight frame `∑ n̂n̂ᵀ = 4I₃` (Tom's `tight_frame_is_4I`) | Route B | tree `RH.Thesis.Framework.Substrate.fcc_tight_frame` (`∑ vvᵀ = 8I` on `(±1,±1,0)`); **corr**: Tom's `TightFrameLorentz.lean` proves only `(4 : ℕ) = 4` |
| 133 | `∑ n̂ = 0` | first order vanishes | **new** `fcc_first_moment` |
| 134 | `d σ₁/Z_A = 3·4/12 = 1`, `σ₁ = Tr B₂ = 4` | the cancellation | tree `RH.ThesisCh5.HeckeTable.hecke_traces`; **new** `cancellation` |
| 135 | Laplacian coefficient `σ₁/(2Z_A) = 1/(2d) = 1/6` | Schrödinger | **new** `cancellation` |
| 136 | dispersion ratio `0.999996` at `k = 0.01/a` | continuum | number |
| 137 | Legendre-forbidden `d² = 4(8k + 7)`; first gap `28 = σ₁b` | potential | tree ``Vendor.Whole.Dec30.ThesisCh9.Blocked`; **new** `cancellation` (`28 = 4·7`) |
| 138 | `1 − 7/144 = 137/144` | "α = unblocked fraction" | spec (α); arithmetic tree `RH.Thesis.Framework.Alpha.Ch6.backbone_137` |
| 139 | `∇² const = 0`: the photon is blind to `V` | masslessness | tree `RH.ThesisCh4.Leftovers.ward_kills_constants` |
| 140 | transverse `∑(I − n̂n̂ᵀ) = 8I₃` | Maxwell | **new** `fcc_transverse` |
| 141 | `8/4 = 2 = q`; transverse coefficient `8/24 = 1/3` | EM/gravity ratio | **new** `cancellation` |
| 142 | `Cl(1,3)` grades `1, 4, 6, 4, 1`, total `16 = 2⁴` | Clifford | **new** `clifford_grades`; tree `RH.ThesisCh10.Clifford.clifford` |
| 143 | `Z_A = 4 + 6 + 2` | three sectors | **new** `clifford_grades`; ident for the assignment |
| 144 | double copy = grade doubling; `2n_e = 214` | reading | ident |
| 145 | five equations, one identity (table) | synthesis | ident over item 134 |
| 146 | `φ² − 2 = 1/φ`, `φ² − 3 = −1/φ²` | EM/YM deficits | tree `RH.ThesisCh4.wick_magic_gap`; **new** `deficits` |
| 147 | `φ² − 5 = φ − 4`, `φ² − 7` | weak/gravity deficits | **new** `deficits` |
| 148 | `cos²θ_Wick = (3 − φ)/5` | Wick angle | **new** `wick_cos_sq` |
| 149 | deficit changes sign at `q = φ²`; `σ(1/φ) = −φ` | Wick = Galois | **new** `deficits` (sign); tree `RH.ThesisCh4.SmallClosures.golden_frobenius` |
| 150 | `R(q) = (q² − 3q + 1) + N(a_q)` = `−2, 0, 12, 34` | Weyl–Ricci | tree `RH.ThesisCh4.HeckeLadder.weyl_ricci_table`, `weyl_det` |
| 151 | `R(3) = 0` Ricci-flat | YM vacuum | tree `RH.ThesisCh4.weyl_ricci_three` |
| 152 | `R(7) = 34 = σ₃`, `34·54 = 1836` | proton backbone | tree `RH.ThesisCh4.HeckeLadder.ricci_seven_sigma3`, `RH.Thesis.Framework.Constants.proton_backbone` (spec for the mass) |
| 153 | `∑ N(a_q) = 4 = Tr B₂` | total Ricci | tree `RH.Thesis.Framework.YangMills.ricci_parts_sum` |
| 154 | `σ₂(v) = (B²)_{vv} ∈ {3, 4, 5}` | curvature field | **new** `local_walks` |
| 155 | Green's function `G ∝ 1/r`, coefficient `1/6`; finite-lattice fit `0.25` | Newton | number (the chapter calls it suggestive); coefficient is item 135 |
| 156 | `G = (d/Z_A)σ₁α_G`, `α_G = φ^{−214}·25/27` | coupling | spec |
| 157 | Ollivier means `−10/57, −1/32, −1/45, 1/6` over `19, 24, 30, 39` edges | four forces | tree `RH.ThesisCh7.Ollivier.means`, `edges_all` |
| 158 | curvature quantum `1/(q + 1)` | resolution | tree `RH.ThesisCh7.Ollivier.certified` (ident for "Bekenstein") |
| 159 | `Tr T₂, T₃, T₅, T₇ = 4, 6, 8, 14`, regularities `3, 4, 6, 8` | regularity ladder | tree `RH.ThesisCh5.HeckeTable.hecke_traces`, `RH.Thesis.Framework.Brandt.b5_167_six_regular`, `b7_167_eight_regular` |
| 160 | bridge curvatures at `q = 2, 7` | binding | tree `RH.ThesisCh7.Ollivier.chapter_edges` |
| 161 | surgery `15 = 12 + 3`, `det(core) = 21`, golden divides core charpoly, traces `1`, `3` | EM flow | tree `RH.ThesisCh4.core_det`, `core_charpoly`, `core_golden`, `core_trace`, `shed_trace` |
| 162 | confinement number 5.4 | rate | number |
| 163 | global tangent `κ̄_w = −3/20` breaks the Ward row sum; row-normalised tangent keeps it | two tangents | tree `RH.ThesisCh7.Potential.ward_tangent_rows` (the row-normalised one); the `−29/30 … 73/60`, `40/225`, `67/90` stay Sage |
| 164 | all-`q` trajectory: flip at 7, all-positive at 13, `+0.994` at 167 | horizon band | number (receipt 20) |
| 165 | the clean calibration at 167 alone | vacuum privilege | number (receipt 21) |
| 166 | Ward vs Deligne; `Δ = 3 − 2√2 = (√2 − 1)²` | speed of light | tree `massGap_eq`, `eigenvalue_bound` |
| 167 | `1 − 3u` factor, response `3u/(1 − 3u)` at muon/tau | time in every lepton mass | spec + number |
| 168 | `n₊n₋ = 56 = dim E₇ fund` | BDL charges | tree `RH.Thesis.Framework.Constants.dim_E7_fund_eq_rank_b` |
| 169 | indices `+1, −1, +1` at 167, 263, 349 | index is a vacuum fact | tree `RH.ThesisCh4.Signatures.krein_ladder` |
| 170 | `8 > 7` ⇒ vacuum stability | reading | ident |
| 171 | `(S + 1)², (2S + 1)²` at `S = 3, 7, 11`: `16, 49; 64, 225; 144, 529` | Pillar 3 | **new** `pillar_three` |
| 172 | `(S₂₄ + 1)² − (2S₈ + 1) = 137` | backbone | **new** `pillar_three` (spec for α) |
| 173 | `1/(S + 1) = 1/4, 1/12`; `S + 1 = d/2` | Bekenstein, `ξ₀` | **new** `pillar_three` |
| 174 | `T_H = (E_cell/4π)(a/r_s)` | Hawking | **new** `hawking_rewrite` |
| 175 | extremal `J = GM²/c` at `M² = ħc/G` gives `J = ħ`; `c_L = 12J/ħ = 12` | one quantum | **new** `planck_extremal` |
| 176 | `N₋ = 2, 6, 5, 11`, total `24` | tower entropy | **new** `tower_entropy` (from `RH.ThesisCh4.Cascade.fricke_fixed`: `N₋ = (H − tr W)/2`); the chapter-12 session proves the same dimensions as Frobenius 2-cycles, `RH.ThesisCh12.TimeMirror.sector_dims` |
| 177 | `g₀₀ = 1 − Δ(q)/Δ(13)`, `r/r_s = Δ(13)/Δ(q)` "identically `1 − r_s/r`" | Schwarzschild profile | **new** `profile_is_definition`; **corr**: it is the definition rewritten, not a match |
| 178 | the table `Δ(q)`, `r/r_s`, `g₀₀` | forces as shells | number (`Δ(13) = 14 − 2√13 = 6.789`) |
| 179 | propagator decay; 58 of 105 edges at `q = 13` | horizon | number |
| 180 | Krein index of `B_q`: `1, 3, 1, 1, 1, 1` | not a clock | number (Sage 28); 167's ranking Sage 27 |
| 181 | spectral-action walk counts `a₀, a₂, a₄, a₆ = 15, 20, 38, 144` | the action | tree `RH.ThesisCh10.Ihara.nb6_chebyshev`; **new** `chebyshev_traces` |
| 182 | `⟨κ⟩` vs gap Pearson `0.90 / 0.96 / 0.99` | keystone | number |
| 183 | the metric is Lorentzian (index, exterior length 6) | reading | number + ident |
| 184 | `reg × trace = 8·14 = 112 ≠ 8π` | numerology flag | the chapter's own retraction; nothing to prove |
| 185 | order-one condition fails `0/40` | spectral triple | tree `RH.ThesisCh5.Triple.order_one` (Dec31/ThesisCh5/GraphTriple) |
| 186 | fixed points of the normalised flow are constant-curvature weightings | `Ric = Λg` | tree `RH.ThesisCh4.Flow.lemmaA`, `theoremP_edge` |
| 187 | `Λ = κ* = −0.2176131078…` | AdS | number (receipt 124) |
| 188 | `∑_{k≠eis}(3 − λ_k)ψ_k(v)² = 3 − S_vv` | the probe is degenerate | **new** `probe_is_self_loops` (completeness, any symmetric `S` with the constant eigenvector at `3`) |
| 189 | Hellmann–Feynman `δλ/δw_e = 2ψ(u)ψ(v)` | gap variation | number (ident for the link) |
| 190 | 2 TT graviton polarisations | phonons | number (Sage 11) |
| 191 | tower → Kesten–McKay `3, 15, 87` | continuum | tree `RH.Thesis.Framework.YangMills.tree_moments_two` |
| 192 | geodesic: ray, not Dijkstra | negative on the method | number |
| 193 | `(−g₀₀)g_rr = 1 − 4ϕ²` | weak field | **new** `weak_field_product` |
| 194 | `a₄ = 38 = 27 + 11`; Weyl `18 = n_cZ_B`, `11`, `30` | Stelle term | **new** `stelle_integers`; `|det B| = 27` tree `RH.ThesisCh4.det_B` |
| 195 | `H²` zero mode = photon; golden pair energy 27 | four-derivative | tree `RH.ThesisCh4.H_photon`, `golden_energy_four` |
| 196 | `α_G = φ^{−214}·25/27` vs `1.7518·10⁻⁴⁵` | double copy | spec |
| 197 | "`N_m = {4, 20, 18, 38, 60, 144}`" in the first QG bullet | path integral | **corr** (the chapter corrects it itself): those are `Tr p_m`; the log-derivative coefficients are item 65 |
| 198 | `Tr A_m = N_m + H[m = 2] + Tr p_{m−2}` | relation of the two sequences | **corr**: exact as `A_m = s_m + p_{m−2}` for every `m ≥ 2` with `p₀ = I` (**new** `tailless_split`); the extra `H[m = 2]` double-counts: at `m = 2`, `Tr A₂ = 5 = −10 + 15` |
| 199 | the difference series `u² Tr(I − uB + 2u²I)^{−1}` | same relation | **new** `tailless_split` (the `p_m` are the coefficients of the inverse pencil) |
| 200 | finite unitarity preserves information | BH information | ident |

### §11.6.8f The graviton S-matrix

| # | item | use | status |
|---|---|---|---|
| 201 | `N_{B_k} = 4, 20, 18, 38, 60, 144` with `σ₁`, `σ₁S`, `n_cZ_B`, `Z_A²` | Feynman rules | **new** `chebyshev_traces`; readings ident |
| 202 | kinematic squares `S² = 25`, `Z_B² = 36 = n_cZ_A`; `18² = 324`, `N_{B6} = 144 ≠ 36` | BCJ | **new** `stelle_integers`; ident |
| 203 | one object, two places (four registers) | the square is a norm | tree `RH.ThesisCh4.golden_split`, `RH.ThesisCh5.GoldenSurface.mordell_weil_golden`; ident |
| 204 | Néron–Tate trace form vs norm form (`−Tr w < 0` at `x = φ`) | height | tree `RH.ThesisCh7.Golden.trace_form_gram`, `full_height_below` |
| 205 | no lattice isometry swaps the two E₈ shells (`0/240`, `0/40`) | pair of values | tree `RH.ThesisCh4.FoldShells.mirror_kernel`, `frames_split_by_fold` |
| 206 | `z = 3 − λ`: minpoly `x² − 7x + 11`, `Tr² − 2N = 27` | four-derivative energy | tree `golden_energy_two`, `golden_energy_four`; **new** `shifted_minpoly` |
| 207 | fold `w = 1 − 1/√5`: minpoly `x² − 2x + 4/5`, `Tr² − 2N = 12/5` | fold | tree `RH.ThesisCh4.FoldShells.fold_norm`; **new** `fold_minpoly` |
| 208 | `N(n) = n²` for rational `n` (the degenerate case) | the cut | trivial (`n·n = n²`), no Lean |
| 209 | `4/5 = σ₁/S` Kerr/CFT charge | cross-reference | ident |
| 210 | weights `π ∝ 1/w`, `Π_C = (6/83)I`, detailed balance `ΠH = HᵀΠ` | Gaussian model | **new** `detailed_balance`, `stationary_total` |
| 211 | `H_CS H_SC = 2|1⟩⟨1| + 3|2⟩⟨2| + |9⟩⟨9|` | boundary penalty | **new** `boundary_penalty` |
| 212 | `im P_g ⊂ C`, `H_SC P_g = 0`, `(H²)_SC P_g = 0` | golden protected | **new** `golden_protected` |
| 213 | golden `H` eigenvalues sum 7, product 11; squares sum 27, product 121 | covariance | **new** `shifted_minpoly` |
| 214 | `Tr_g C_ε = (2ε + 27)/(ε² + 27ε + 121) → 27/121` | covariance trace | **new** `golden_covariance` (listed open in join 785) |
| 215 | variances at ε → 0: cut `1278781/279936`, pin `1538903/599887`, marginal `31100/3267` | boundary dependence | **new** `cut_variance`, `pin_variance` (cut and pin by an exact solve); marginal **new** `Closes.marginal_variance` (the limit `ε → 0⁺`, with `sq_add_invertible`, `response_eq`) |
| 216 | `Q_C F_CC Q_C = K_marg(0)⁺Π_C^{−1}` | constant mode | number |
| 217 | perturbing edge `(3,4)` breaks the golden factor | negative control | **new** `Closes.control_keeps`, `control_invertible`, `control_no_golden` |
| 218 | Gram `G₁₆₇ = [[84,167],[167,334]]`, `det = 167`, `tr = 418 = 2·11·19`, Pauli `209I + 167σ_x − 125σ_z` | banner | **new** `gram_167` |
| 219 | BTZ phases `e^{iπΔ/2} = −1, −i, 1` at `Δ = 2, 3, 4` | chirality sequence | **new** `btz_phases` |
| 220 | charpoly `(T − 3)(T² + T − 1)Q_b`, `Q_b(0) = 9` | four-boundary map | tree `RH.ThesisCh4.charpoly_eq`, `qb_evals` |
| 221 | `max λ_cusp = 2.63933 ≤ 2√2` | Deligne strict | tree `RH.ThesisCh4.eigenvalue_bound` + `RH.ThesisCh4.Leftovers.core_top_root` |
| 222 | `K = 3/132² = 1/5808`, `log 5808 = 8.667`, Banach 8.90 steps (2.6 %) | mixing time | **new** `lipschitz_5808`; tree `RH.Thesis.Framework.Alpha.Ch6.contraction_rate`; the match is spec (α) |
| 223 | `(√2/3)^k`, `0.4714`; gap `0.17157`; actual `3 − 2.639 = 0.361` | decoherence | number |

### §11.6.9, §11.7–11.9

| # | item | use | status |
|---|---|---|---|
| 224 | `N₊ = 13`, `N₋ = 2` sectors; `ℤ₃ × ℤ₂` factored | DTC analog | tree `RH.ThesisCh4.fricke_plus`, `fricke_minus` |
| 225 | gaps `0.152, 0.292` generic | pairing fails | number |
| 226 | Rydberg subharmonics `{2,3,4,5,6,8,9,14}` | coincidence | ident (the chapter's own flag) |
| 227 | Born = Weil positivity; `Q(f,f) = 2∑|f̂|²` | RH face | tree: RH is proved (`RH.riemann_hypothesis`); ident for the Born reading |
| 228 | open problems §11.9 | open list | carried in the report; `open:qm-lean-port` is closed here in part (items 20, 21, 89–110) |

### Quantum gravity: the chapter's open gravity is proved in the tree (Tom 2027-01-01, "have to proven quantum gravity")

| # | item | use | status |
|---|---|---|---|
| 229 | quantum gravity at one point of space | the QG layer, §11.6.8e | tree `RH.GravityLaw.Root.RootI` (45 clauses, no hypothesis) |
| 230 | `G_{μν} = 8πG T_{μν}` from the lattice; the gravitational continuum limit (§11.6.8c–d, §11.9 `open:full-nonlinear-einstein`, `open:ricci-flow-continuum-limit`) | the field equations | tree `RH.GravityLaw.EinsteinLimit.rootIIJoint` (the lattice with `ħ` on `⌈ħ^(−1/49)⌉` points follows every Gowdy vacuum solution as `ħ → 0`, and only solutions), `rootIIVacuum` (all of Einstein's vacuum equations); joined in **new** `RH.ThesisCh11.Gravity.quantum_gravity` |
| 231 | the strong field, the walls of the table (§11.6.8b, `open:schwarzschild-from-defect`) | beyond the weak field | tree `RH.GravityLaw.UnfoldedOnly.rootIIUnfolded`, `rootIIVacuumUnfolded`, `RH.GravityLaw.OnTheWall.rootIIAllWalls`, in `quantum_gravity` |
| 233 | two cells compose by the tensor product (§11.5.2d, `open:entanglement-from-brandt-walks`) | composition law | tree `RH.GravityLaw.ManyPoints.inner_prodVec`, `tensorU_prodVec`, `tensorU_unique`, `prodBasis_apply` (the points of space of Root I/II compose by `⊗`); joined in **new** `RH.ThesisCh11.Gravity.points_compose`. The tree's points are the modular table's, not the Brandt cells |
| 234 | the golden Bell pair, already in the tree | items 84, 89, 93–97 | tree `RH.MeasurementFrobenius.chsh_golden`, `M_sq`, `N_sq`, `M_anticomm_N`, `N_conj_A`, `H_ker`, `H_nonneg`, `H_eigen_two_a`, `H_eigen_four` (2026-12-30); joined by **new** `Bounds.golden_same`, `Bounds.sync_same`; uncertainty on the golden qubit `RH.MeasurementFrobenius.anticomm_uncertainty`, `golden_uncertainty` |
| 235 | the graviton `S`-matrix, covariant kinematics (§11.6.8f) | graviton amplitude | open: nothing in the tree; the tree's light on the circle of tables is `RH.GravityLaw.FreeString.continuumCore` (one massless free field), not a scattering amplitude |
| 236 | the Blacker–Hartnoll banner dictionary (§11.6.8f) | holographic face | open: no banner or Blacker–Hartnoll statement in the tree; the chapter calls its own match identification-grade |
| 232 | the QG dynamics unitary (§11.6.8e) | finite unitarity | **new** `RH.ThesisCh11.Gravity.chapter_eleven_gravity`: `Closes.flip_unitary` on `B₂(167)` with `rootIIJoint`, `rootIIVacuum` |

The tree's route is not the chapter's: Root II is the circle of Planck points following Gowdy's metrics, not the Brandt walk count
`a₂ = 20` or the Ollivier flow on the FCC cell. The chapter's own discrete claims keep their rows above (items 155, 181–193).

## Corrections to the chapter

1. §11.5.2 convention catch (item 77): the tree's Fricke permutation is `−1` on orbit-a (`fricke_minus`). The sentence "Sage's Fricke involution gives orbit-a `= +1`, orbit-b `= −1`" is wrong; orbit-a is the `N₋ = 2` sector, as the chapter's own §11.5.2b and §11.6.9 use.
2. §11.5.2b (item 80): the 4 cells not defined over `𝔽₁₆₇` are 2 conjugate pairs, `(4 6)(7 8)`, not 4 pairs (`11 + 4 = 15`).
3. §11.6.8e (item 198): `Tr A_m = N_m + H[m = 2] + Tr p_{m−2}` double-counts at `m = 2`; the exact statement is `A_m = s_m + p_{m−2}` (`Tr A₂ = 5`, `N₂ = −10`, `Tr p₀ = 15`).
4. §11.6.8b (item 177): `g₀₀ = 1 − r_s/r` "identically" holds because `r/r_s` is defined as `Δ(13)/Δ(q)`; it is not a test of Schwarzschild.
5. §11.3, §11.6.3 (items 54, 132): Tom's `bass_ihara_poles` is `28 = 2·14 := by sage` and `tight_frame_is_4I` is `(4 : ℕ) = 4`; the statements themselves are the tree's `ramanujan_circle_167` and `fcc_tight_frame`.
6. §11.5.4 / §11.6.8f (item 125): the chapter is right that the Bell value `2√2` comes from the anticommuting golden `M₂`, not from Deligne; `chsh_golden` proves it that way.

## Open after this pass

The chapter's remaining physics: Gleason's additivity-to-linearity step (cited), deriving the projector measure and the prism
transporter from `B₂(167)` itself, the graviton amplitude (item 235), the Blacker–Hartnoll dictionary (item 236). Quantum gravity is
proved (items 229–232); the `ℓ = 3` Bell question is settled (item 126); composition by `⊗` is the tree's (item 233); the golden
Bell pair was already the tree's (item 234).
