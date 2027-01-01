# Reader G: fresh_start 61–77 against the tree (2027-01-01)

Paths are relative to TREE = /Users/tomblackburn/Developer/unified-field-lean. "V/" = Vendor/, "VW/" = Vendor/Whole/.
Searches run (search_tree.sh find + rg over every .lean/.md on disk, several wordings each): cosh^(−1/2), Gamma(1/4, throat, sech, csch, Bose, Fermi,
archKernel, supercharge, supersymmetr, anticommutator, Ihara, Bass, Hashimoto, non-backtracking, Knill, Laflamme, error-correct, PG(, Steiner, incidence,
2-design, Mersenne, Clifford group, Nebe, Barnes–Wall, perfect code, Golay, Laporta, Schimmrigk, Picard–Fuchs, polylog, sunset, 1.159652, anomalous,
g-2, Kerr–Newman, gyromagnetic, ISCO, photon orbit, spherical function, Kesten, Bruhat–Tits, irregular, weilPositive, iff_photonFree, charpoly B167,
simple spectrum, Heawood, Unruh, KMS.

## (1) Claims

| note:line | claim | status | Lean (path:line) or what was searched | why |
|---|---|---|---|---|
| 61:9,27,101 | polylog argument 1/2 = Z_B/Z_A = extremal-Kerr prograde horizon frequency | COINCIDENCE | searched Laporta, polylog, Li_4, ISCO, photon orbit: nothing | 1/2 is 1/(r^{3/2}+a) at r=a=M; the five "BPT" values are 1/(k³±1), k=1,2,3 |
| 61:29,73 | sunset on X₁(6) "= X₁(Z_B)" | COINCIDENCE | none | Bloch–Vanhove's X₁(6) is a fact of the equal-mass sunset; the label is numerology |
| 61:33 | singular fibre t=9 = n_c² = retrograde ISCO | COINCIDENCE | none | r=9M for the retrograde ISCO and t=9 are unrelated integers |
| 61:57, 62:11 | C₄ ≈ −φ·C₃ to 0.05% | COINCIDENCE | none in Lean (ThesisCh9/QED.lean records only integers) | ratio 1.000501 (checked); no mechanism |
| 61:99–110 | "8/8 arguments framework-relevant" | NO CONTENT | — | the vocabulary is chosen after the fact |
| 62 (whole) | plan for C₄ from P⁷[4] periods | NO CONTENT | — | plan; superseded by 65's own correction |
| 63:25 | PF operator θ⁴(θ−1) − 256z(4θ+1)(4θ+2)(4θ+3), 256 = σ₁^σ₁ | COINCIDENCE | `RH.Thesis.Framework.YangMills.picard_fuchs_integers` VW/Dec31/ThesisCh9/QED.lean:90 (arithmetic only) | 256 = d^d is the GKZ normalisation for any d = 4 |
| 63:89–93, 64:37 | singular modulus z_s = 1/16384 = 1/σ₁^b | REFUTED (by 65:66 itself) | — | z-term has θ³ against θ⁵: only 0, ∞ are singular; series entire (ratio ~ 1/m²) |
| 63:60–65 | Π₄ coefficient c₂ = 3360 = 2⁵·3·5·7 "four framework primes" | REFUTED as structure | `cross_loop_forced` VW/Dec31/ThesisCh9/QED.lean:95 ← `RH.ThesisCh9.primeFactors_window` VW/Dec30/ThesisCh9/Checks.lean:149 | primes of nⁿ(n+1)…(2n−1) are all primes < 2n, forced by the degree |
| 64:9, 77:67 | α⁻¹ = NB₆ − b = 144 − 7 = 137 | IN LEAN, CORRECTED | `RH.AlphaNetwork.alpha_from_network` VW/Dec31/AlphaNetwork/FromNetwork.lean:78 | the 144 is Tr T₆₄ (called N_{B₆} there), not a non-backtracking count (that is 106, Dec 14); full fixed point in (137.035999083999997850019, …020) |
| 64:23–29 | P⁷ = the projectivised 8D Kerr cell | NO CONTENT | — | 8 homogeneous coordinates ≠ 8 dimensions of a metric |
| 64:48–62 | inner indices {1,2,3} = Fano medians = colours | COINCIDENCE | — | Pochhammer offsets j = 1..d−1 |
| 64:77–93 | 4 polylog + 1 elliptic = 4 cycles + orbit-a cycle | NO CONTENT | — | reading |
| 65:9, 66:17 | C₅ operator with 6⁶ = Z_B^{Z_B} | COINCIDENCE | `picard_fuchs_integers` QED.lean:90 | d^d at d = 6 |
| 65:18–21, 66:19–23, 68:33–43 | cross-loop law: c₂ at loop ℓ carries the first ℓ framework primes; predicts 13 at C₆ | REFUTED | `cross_loop_forced` QED.lean:95 | forced: "13 at P¹³[7] tests nothing" (the tree's own docstring) |
| 65:74–83 | variety parameters 5/5 framework integers | COINCIDENCE | — | small integers |
| 66:31–47 | 72 LR diagrams by 9 classes | NO CONTENT | — | estimates, no data |
| 67:12–13 | Γ_eff coefficients c_k = (−1)^{k−1}(k−1)! Tr[(β*−B)^{−k}] + … | NO CONTENT | AlphaDigits resolvent only | the "122/β*^k" term has no origin |
| 67:21–34 | (B₂(167)ᵏ)₀₀ = 1,1,3,5,15,29,91,189 with readings n_c, S, H(167), m₈, b·N₊ | IN LEAN, CORRECTED | `RH.VertexWalks.departure_167` VW/Dec14/VertexWalks/VertexWalks.lean:360, `ballot_expansion` :233 | universal 1,1,3,5,15,29,87 at every vertex until T_{2^j}(0,0) > 1; 15 is not H(167) |
| 67:59, 68:79, 69:52 | photon channel −n_c^k/H(p) | REFUTED | `RH.VertexWalks.photon_weight_eichler` VertexWalks.lean:561 | photon weight is the Eichler weight 3/83 at vertex 0, not 1/15 |
| 68:62–75 | walk counts at 167, 197, 263, 349 | IN LEAN at 167 only | VertexWalks (167); others Sage | as above |
| 68:81–83 | C₄/M₃^Eis(263) = 0.92 | REFUTED | — | rests on H(263) = 13 (it is 23) and on the refuted photon channel |
| 69:11,15–21 | loop hierarchy C₂→197, C₃→349, C₄→263, C₅→167 with H = 17, 29, 13, 15 and distances 0, 12, 6, 2 | IN LEAN, CORRECTED (arithmetic); COINCIDENCE (physics) | `loop_hierarchy_distances` VW/Dec31/ThesisCh9/QED.lean:80 | certificates of sizes 15, 17, 23, 29; 29−17 = 12, 23−17 = 6, 17−15 = 2 hold with the correct 23 |
| 69:150–152, 70:11–13 | Banach polynomial qP′ + μqP − (144+δ)P = 0 at B₂(197) gives a_e to 15 digits; C₄ ≈ −1.74 | NO CONTENT | searched 1.159652, anomalous, g-2: no Lean | δ_{e,g2} is fitted; the 15 digits are put in |
| 71:7,19–21 | Bruhat–Tits Dirichlet energy E(σ) = 0 at σ = ½, ∞ off it: a second witness to the critical line | REFUTED (Dec kept) / correct version IN LEAN | `RH.TreeTrapping.no_bound_state_in_band` VW/Dec14/TreeTrapping/TreeTrapping.lean:505, `normalisable_decaying_iff` :283, `not_normalisable_growing` :292 | f = q^{r(σ−½)} has eigenvalue q^{½−σ} + q^{½+σ}: σ = ½ is the constant, the vacuum q+1; inside the tempered band no radial eigenfunction is ℓ² at all |
| 71:75–80, 73:47 | "universe-RH with two independent witnesses" | REFUTED (the energy witness); Deligne witness IN LEAN | `RH.FltInputs.ramanujan_every_level` VW/Dec23/FltInputs/EveryLevel.lean:21 | Ramanujan at every prime level, no hypothesis |
| 72:13 | ∏_f L₂(f,s) = det_cusp(I − B·2^{−s} + 2^{1−2s})^{−1} at 167 (Bass–Hashimoto + JL) | IN LEAN (pieces) | `RH.JL167.jl167_charpoly` VW/Dec31/JL167/JL.lean:270; `RH.HorizonHecke.horizon_is_hecke_factor` VW/Dec14/HorizonHecke/HorizonHecke.lean:84 | JL at 167 is now a theorem (Dec 31); the local-factor identity is its corollary |
| 72:19 | RH for ∏L(f,s) at weight 2 ⟺ Deligne's bound at 2 | REFUTED | — | Ramanujan at one prime puts the local factor's roots on |u| = 1/√2; it says nothing about the zeros of L(f,s) (OpenAI's Hasse–Weil is a named statement, `RH.VarietyZeros.variety_zeros` VW/Dec31/VarietyZeros/Zeros.lean:101, hypothesis H) |
| 72:26, 75:44 | ζ is the L-function of no framework operator (the M3 wall) | REFUTED | `RH.WaveSystem.surface_isEigen_iff_zeta` VW/Dec30/WaveSystem/ModularSpectrum.lean:65; `RH.CascadeBridge.photon_carries_zeta` V/Nov02/CascadeBridge.lean:344 | the tones of the modular surface are ρ/2 − ½; the photon's Hecke eigenvalues have Dirichlet series ζ(s)ζ(s−1)(1 − q^{1−s}) |
| 72:26 | ζ(−7)⁻¹ = 240 | IN LEAN, CORRECTED | `RH.ZetaLadder.riemannZeta_neg_odd_values` VW/Dec14/ZetaLadder/ZetaLadder.lean:160 | 240 = 2/ζ(−3) is E₄'s coefficient; = 1/ζ(−7) only because B₈ = B₄ |
| 72:45, 73:105–108, 75:61 | classical RH open | superseded | `RH.riemann_hypothesis` | proved in the tree |
| 73:31 | level-167 L-functions are far from zero at Riemann zeros | NO CONTENT | — | expected for distinct L-functions; no Lean |
| 74:15–21 | B₁₈ and B₃₀ "clean", 3/5 Coxeter positions break, "1.06σ from random" | REFUTED | `RH.ZetaLadder.breaks_primes` ZetaLadder.lean:250; `regular_iff_no_cuspForm` :482; `zetaNeg_num_natAbs_eq_one_iff` :424 | numerators −43867 (k = 18) and −1721·1001259881 (k = 30): 5/5 break, and must: the numerator of ζ(1−k) is ±1 iff S_k = 0 iff k ∈ {2,4,6,8,10,14} |
| 74:58 | ladder at n = 1,3,5,7,9 is von Staudt–Clausen | IN LEAN, CORRECTED | `regular_iff_no_cuspForm` :482; `irregular_thirtyseven` :290 | the rungs are the weights with no cusp form; k = 14 (n = 13, an E₈ exponent the note omits) is regular too |
| 74:64 | 263 irregular | COINCIDENCE | — | true (263 ∣ B₁₀₀), no content |
| 75:17–27 | cusp spectra at 167…349 are Poisson, not GUE | IN LEAN, CORRECTED (the right law) | `RH.SerreLaw.jointLaw` VW/Dec28/SerreLaw/JointLaw.lean:583; `RH.JL167.jl167_every_prime` VW/Dec31/JL167/AllPrimes.lean | the vertical law at fixed q is Serre's μ_q (Kesten–McKay), not Sato–Tate; spacing statistics on 14–28 points test nothing |
| 75:38 | B̂ = ⊗B_q(p) on V♮ is not Hilbert–Pólya | superseded | `RH.ZetaDirac.spectrum_real` VW/Dec25/ZetaDirac/OnRH.lean:28; `surface_isEigen_iff_zeta` | the tree's Hilbert–Pólya realisations are the modular surface and Laugesen's Dirac operator |
| 76:41 | Weyl vectors satisfy w[0] = w[3] | NO CONTENT | — | a symmetry of the chamber choice; no Lean |
| 76:80–102 | Heegner discriminants {2,3,7,11,12} occur at 167 and not at 163; m = 11 = h(−167) | COINCIDENCE (Dec kept) | python check | present ⟺ (m/p) = +1: at 167 QR = {1,2,3,4,6,7,8,9,11,12,14}, absent 5, 15; at 163 present exactly {1,4,6,14,15} = its QR ∩ list |
| 77:9–13, 41 | Theorem P: RH ⟺ μ_λ ≥ 0; μ_λ ↓, → 0; the gap is A_λ = T*T | IN LEAN | `RH.WeilGap.weil_gap` VW/Dec31/WeilGap/Gap.lean:74 (bottom > 0 in every box, antitone, → 0); `weilForm_nonneg` ZeroSide.lean:65; `term_le_weilForm` :43; `RH.SorryFill.TowerLimitClosed.atomic_zero_side` VW/Dec24/SorryFill/AtomicZeroSide.lean:107; converse `rh_iff_weilHodgeIndex_vendored` V/Nov01/WeilHodge.lean:37 | with RH the form is 2Σ ĝ(γ_i)² (T = evaluation at the ordinates), both jaws proved |
| 77:96–99 | "E₀ = 0 with zero slack is unbroken SUSY" | REFUTED | `RH.WeilGap.bottom_pos` Gap.lean:69; `bottom_le_exp` VW/Dec31/WeilGap/Rate.lean:28 | the bottom is > 0 at every finite level and ≤ C x² e^{−πx/(2e⁶)}: gapped in every box, massless only in infinite volume; explains 032c's float-noise minima |
| 77:17–20 | photon line positive with margin ~λ^{−0.90} | REFUTED (by 77:170 itself) | H104 | quadrature artefact |
| 77:21–24 | bottom is an even/odd doublet ~ s ↔ 1−s; off-line zero splits it | NO CONTENT now | — | with RH there are no quartets; even-window bottom is `weil_gap`; no odd-window gap theorem found |
| 77:25–27 | arch share crosses (3/4, 1/4) at λ² = 169 | NO CONTENT | — | on the retracted engine |
| 77:42–44 | Bass: det(I − Bu + qu²) = det(I − Hu); photon never backtracks; graph-RH = edge unitarity; adelic Bass missing | IN LEAN, CORRECTED | `RH.IharaKM.ihara_bass_vendored` V/Nov11/IharaKM.lean:323, `extended_ihara_vendored` :291, `extended_ihara_regular_vendored` :333; edge modes `RH.EdgeModes.fricke_split` VW/Dec31/EdgeModes/Fricke.lean:251, `split_every_level` EveryLevel.lean:180; circle `ihara_root_on_circle_vendored` V/Nov02/EsTower.lean:642 | the note drops (1 − u²)^{|E|−|V|}; those modes are the tree's "new" edge modes, split by W_ℓ (7 + 6 at (167, 2)); adelic Bass on the photon line = `photon_carries_zeta` |
| 77:45–48 | vacuum as NMR sea; gravity = guide field at φ^{−214} | REFUTED (Dec item 11) / NO CONTENT | — | φ^{−214} is 7.9% off α_G |
| 77:49–52 | RH = Noether's theorem for the vacuum (stationarity ⇒ positive spectrum) | NO CONTENT | — | a positive spectral measure for the Weil distribution is RH (Bochner), not a consequence of stationarity; in the tree the measure is the zeros (`atomic_zero_side`) |
| 77:60–66 | Routes I, I′ (BW₃₂ lock, Gross–Keating, CKMRV) | not re-read | H103, H106 | RH part, read twice |
| 77:70–72 | Kerr–Newman g = 2 is the projection's signature | NO CONTENT | searched Kerr–Newman, gyromagnetic: `kerrNewman_kappa_law_iff` V/Nov07/KerrComplexTime.lean:245 only | Carter's g = 2 not in the tree; reading |
| 77:73–77 | cells climb to 32 dims, 15 axes = H(167) | COINCIDENCE (Dec item 7) | `RH.ShtukaRungs` | |
| 77:84–86 | 029 dictionary: ζ(s)ζ(s−1) ledger at lag m log ℓ = 1 + ℓ^m; one-step = row sums of B_ℓ(167); ζ = DC root | IN LEAN | `RH.CascadeBridge.photon_carries_zeta` V/Nov02/CascadeBridge.lean:344; `RH.BoostRotation.vacuum_eq_boostChar` VW/Dec13/BoostRotation/BoostRotation.lean:402; `RH.HeckeLegs.count_is_hole` VW/Jan01/HeckeLegs/VacuumCells.lean:70 | vacuum Satake roots 1 and ℓ; root 1 gives ζ(s), root ℓ gives ζ(s−1) |
| 77:86–88 | ⟨ξ|e^{iSx}|ξ⟩ = 1/√cosh x = FT|Γ(¼ + it/2)|² | IN LEAN | `RH.Thesis.Throat.throat_vendored` V/Nov01/Throat.lean:100; `RH.BerryKeating.Plancherel.throat_spectral_gamma_vendored` V/Nov02/BKPlancherel.lean:445 (constant (2π)^{−3/2}); `mellin_xi_vendored` V/Nov02/BerryKeating.lean:101; `tsum_mellin_xi_periodized_vendored` :109 | and ∑ₙ𝓜(ξ(n·))(s) = 2^{1/4}/2·Λ(s): ζ is the Gaussian throat seen by ℤ |
| 77:88–91 | archimedean ledger ρ(x) = ½(Bose + Fermi), ρ(−x) = ½(B − F); doublet = boson/fermion | IN LEAN (Fourier-dual form), CORRECTED (one sign) | `RH.HornWick.Arch.archKernel_split` V/Nov03/HornWick.lean:182; `archKernelOdd_split` :251; `archKernel_even_add_odd` :298; `Wick.sector_cancel_vendored` :360; `Wick.flipKernel_eq_ell2_vendored` :333; `sech_fourier_vendored` V/Nov02/EllipticLimit.lean:820 | e^{x/2}/(eˣ − e^{−x}) = ¼(csch + sech)(x/2) (checked); the odd-character kernel is ¼(csch − sech)(x/2) = −ρ(−x); in τ: k_even = Re ψ(½ + iτ) − log 2π − (π/2)sech πτ, k_odd with +. Not half-and-half at finite places: nothing joins it to `RH.PrimonGas.boson_gas`/`fermion_gas` (VW/Dec31/PrimonGas/Gas.lean:43, 62) |
| 77:92–95 | 029b: primes restore the even/odd pairing to δ ~ 10⁻³…10⁻⁴ | NO CONTENT | — | flagged by the note's own audit (77:188–189); not re-run |
| 77:96–100 | A_λ = {Q, Q†}: construct Q | IN LEAN (formally), no natural Q | `atomic_zero_side` AtomicZeroSide.lean:107 | T: g ↦ (√2 ĝ(γ_i))_i gives A = T*T; Q = [[0,0],[T,0]] on H ⊕ ℓ²(zeros) has {Q,Q†} = T*T ⊕ TT*: content-free; the content is `bottom_pos` (injective with a gap) |
| 77:104–110 | PG(m,2) tower: 7, 15, 31 points; circle² = 2^m − 2; two points one line at every rung | IN LEAN at m = 2; PROVABLE in general | `RH.ThesisCh8.Sept.fano_is_pg22` VW/Dec31/ThesisCh8/Fano.lean:58, `hamming_lines` :87; `RH.PlaneSeven.meet_once` VW/Jan01/PlaneSeven/Joins.lean:57 | NNᵀ = (2^m − 2)I + J for any Steiner triple system with r = 2^m − 1; "zero linewidth", "6π braid" readings |
| 77:104–108 | 15 = H(167), 31 = 11th Ogg prime, 14 = dim G₂ | COINCIDENCE | — | |
| 77:112 | Leech/24 not a CD rung; matter (Δ) lives there | IN LEAN | `RH.DoublingLadder.doubling_ladder` VW/Dec27/DoublingLadder/Ladder.lean:275 (docstring: Leech not on the ladder); `regular_iff_no_cuspForm` (weight 12 the first cusp form) | |
| 77:114–122 | compression = gravity = quantum and prime selector; YM the matter side | NO CONTENT | — | |
| 77:124–135, 139–146 | 15-level spectroscopy, γ₁ = (9π/2)(1−K), margin = bump tail | NO CONTENT (self-refuted) | — | |
| 77:147–149 | Aut(BW_{2^m}) = 2^{1+2m}·O⁺(2m,2) = real Clifford group, 3, 4, 5 qubits at 8, 16, 32 | IN LEAN, CORRECTED | `RH.BW32Clifford.bw32_clifford` VW/Dec27/BW32Clifford/Seam.lean:62; `hh_mem` Hadamard.lean:104; `pX_mem`, `pZ_mem`, `pauli_faithful` KochVenkov.lean:175, 179, 206; `diag_mem` :128, `agl_mem` :122 | Aut(BW_{2^m}) = 2^{1+2m}Ω⁺(2m,2), index 2 in 𝒞_m: h ⊗ I ∈ 𝒞₅ ∖ Aut(BW₃₂) (Hadamard.lean header, NRS Thm 2.2, Griess 8.14); at m = 3 Aut(E₈) = W(E₈) ⊋ 𝒞₃ |
| 77:150 | Golay [24,12,8] = "the perfect code" | IN LEAN, CORRECTED | `RH.AmplituhedronCodes.golay23_perfect` VW/Dec29/AmplituhedronCodes/FlipTiling.lean:324; ternary: VW/Dec30/PerfectCodes/TernaryGolay.lean | the perfect one is [23,12,7]; the extended code is not perfect |
| 77:151–156 | QEC frame: vacuum a code, photon the logical state, Knill–Laflamme for Brandt channels on the BW projector; RH = corrects every error | NEW, PROVABLE (negative) | searched Knill, Laflamme, error-correct: only `SymplecticCodes/CSS.lean` (stabiliser codes) | Brandt operators and the BW projector live on different spaces; on the network, B₂(167) has 15 simple eigenvalues (JL167 header), so a KL code for the whole Hecke algebra is one joint eigenline: the statement reduces to "the photon is an eigenvector" |
| 77:158–191 | 032 audit (zero-side Gram, Vandermonde grading) | H104 | — | not redone |
| 77:193–211 | 033 supercharge residual map, 1.8·e^L, pole 2×2 | H105 | — | not redone |

## (2) One line per file

- 61 polylog arguments: numerology (Dec kept); no Lean touches Kerr orbital frequencies or QED polylogs.
- 62 C₄ period plan: superseded (Dec kept).
- 63 C₄ PF operator: refuted (z_s not singular; Dec kept); c₂'s primes forced (`cross_loop_forced`).
- 64 C₄ variety as Fano/Kerr cell: numerology (Dec kept); its α line is `alpha_from_network` with 144 = Tr T₆₄.
- 65 C₅ PF: cross-loop law now REFUTED in Lean (`cross_loop_forced`, Dec 31); was "numerology".
- 66 session C₅: same as 65.
- 67 kinematic in the Lagrangian: corrected (Dec kept; `VertexWalks`).
- 68 synthesis: corrected (Dec kept); H(263) = 23 is now the certificate size in `loop_hierarchy_distances`.
- 69 loop hierarchy: the distances 12, 6, 2 are arithmetic in Lean with the correct 23; the physics is numerology; a_e polynomial has a fitted δ.
- 70 final synthesis: numerology (Dec kept).
- 71 Bruhat–Tits energy: refuted (Dec kept); the correct tree statement is `TreeTrapping.no_bound_state_in_band`.
- 72 M3 wall: local factor in Lean (now with JL167); "RH for L(f) ⟺ Deligne" wrong; "ζ no framework L-function" refuted by `WaveSystem` and `photon_carries_zeta`.
- 73 Riemann session: not relevant (Dec kept).
- 74 Coxeter vs irregular: REFUTED by `ZetaLadder.breaks_primes` and `regular_iff_no_cuspForm` (5/5 break, forced); was "corrected".
- 75 GUE test: superseded; the right law is in Lean (`SerreLaw.jointLaw`, `JL167`).
- 76 Weyl vectors/Heegner: refuted (Dec kept; Legendre symbol rechecked exactly).
- 77 pincer and flip: far more is in Lean than "RH history": the throat (Nov 1–2), the Bose/Fermi split in τ-form (Nov 3), Ihara–Bass (Nov 11), T*T (Dec 24), both jaws of the pincer with a strict gap and an exponential rate (Dec 31), BW₃₂'s Clifford symmetry (Dec 27), Fano = PG(2,2) (Dec 31), Golay's perfect code (Dec 29); refuted: "zero slack", Aut(BW) = full Clifford group, [24,12,8] perfect; KL frame empty.
