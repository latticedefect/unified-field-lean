# Thesis chapter 10 (September text, `df9e46f0c`) into Lean: every exact statement, derivation and piece of physics logic, section by section

Tom, 2026-12-31 / 2027-01-01: chapter 10 mined the way chapters 4–9 were ("the agent who read it does it"; "join and not just build"; "not by name, by related field concept").
Source: `thesis_final/10_sm_lagrangian/chapter.md` at `new-physics@df9e46f0c` (committed 2026-09-25; the chapter's own last change before it is `97f8b670d`, 2026-09-09, and the later rewrites start with `3830f05cf`, 2026-09-26), 1,781 lines, read whole; private.
**Not saved in the repo**: writing the `.git/info/exclude` line for `docs/thesis_ch10_sm_lagrangian_september_2026-09-25.md` was refused by the session's permission check (as for ch. 9), so the text sits in the session scratchpad only.
Tom's Lean for it: `intake/raw/thesis_lean_framework/Framework/Brandt/{WilsonDiracMatrix, WilsonDiracCorrelator, CliffordFromChiralVertices, DiracResonance, E8ColorDecomposition, ThreeAlgebraDecomposition, WalkCountVector, WilsonDiracSkeleton, QuarkSector}.lean`, `Relativity/DiracCliffordRep.lean`. Of these only `WilsonDiracMatrix` (`native_decide`) and `DiracCliffordRep` (`simp`) have real proofs; the rest is `by sage` (= `sorry`) on literal integers.
The tree's earlier chapter-10 work: `Vendor/Whole/Dec30/ThesisDirac/` (12-30, from the later text: the FCC hop is Dirac's operator, the light cone, the doublers, the golden plane's γ⁰ = X, γ⁵ = Z, colour shares of the mass term), and chapters 5–7's matrices (`ThesisCh5.Chirality`, `ThesisCh7.Spectral`).

**The colouring.** The chapter's `R/G/B_c` (Appendix E §E.4) is, on the tree's `B167` (= `thesisB167`): `R = {0, 2, 3, 5, 7, 12, 14}`, `G = {1, 4, 6, 9, 11, 13}` (ThesisDirac's `green`), `B_c = {8, 10}`, sizes 7, 6, 2 (the chapter's `ℂ⁷ ⊕ ℂ⁶ ⊕ ℂ²`). Found by running over the proper 3-colourings with ThesisDirac's green class: it is the one (with its Frobenius image, 7 ↔ 8) that gives 178, 20, 20; with it every number of §10.1.6 and §10.4.2 reproduces.

**Speculative.** Every α, mass, coupling, cosmological fraction, Z-pole and `g_A` reading of this chapter is speculative (Tom 2026-12-29) and [out]; so is every identification of a walk count with a Lagrangian term. What is built is the exact algebra the chapter stands on.

Marks: **[done]** built in `Vendor/Whole/Dec31/ThesisCh10/` with standard axioms, or joined to the tree's theorem by name · **[L]** an exact statement · **[D]** a derivation · **[out]** identification, numerics, speculative or cross-reference · **[fix]** the chapter is wrong here; the corrected statement is given.
Files: `Action.lean` (Ac), `Ihara.lean` (Ih), `Colour.lean` (Co), `Clifford.lean` (Cl), `Continuum.lean`, `Spacetime.lean`, `Axioms.lean`.

## Status (2027-01-01)

Of 161 items: **95 done** (62 built in `Vendor/Whole/Dec31/ThesisCh10/`, the rest joined to the tree by name; 81 `#print axioms` in `Axioms.lean`, all standard; builds of `Colour`, `Clifford`, `Ihara`, `Action`, `Continuum`, `Spacetime`, `Axioms` passed), **14 corrections** to the chapter (items 19, 22, 49, 59, 64, 72, 75, 96, 100, 114, 119, 133 and the chapter's own 36, 160), the rest [out] (speculative readings, identifications, numerics, Sage-only Lie closures). Joins record §781.
**New, beyond the chapter:** the saddle of `Γ_eff` is unique on `(3, ∞)` (`saddle_exists_unique`), so "the unique fixed point" is a theorem and not a reading; the Gamma-function integral is exact (`gamma_integral`); the colouring behind §10.1.6 and §10.4.2 is identified.
**Open in the chapter and here:** the Lie closures `gl(15)`, `gl(13)`, `sl(2)` (items 86, 89; Sage only); the colour quartet and the level 107 (item 149; needs `B₂(347)`, `B₂(359)`, `B₂(107)`); the Eisenstein projection to `C_n` (134); every identification of walk counts with Lagrangian terms (22, 24, 46, 153).

## §10.0 The question
1. [out] The SM Lagrangian as the Taylor expansion of `Γ_eff(z) = −z + log P(z) + 122 log z`, `P = charpoly B₂(167)`, saddle at α⁻¹. Identification; the action itself is built in §10.1.
2. [out] Six-part plan; "identification-grade capstone". Framing.

## §10.1.1 The action
3. [done] [L] `Γ_eff(z) = −z + log det(zI − B) + 122 log z` on `z > 3`, with its derivative `Γ'(z) = −1 + Σᵢ 1/(z − λᵢ) + 122/z` over the 15 real eigenvalues. Ac `gammaEff`, `hasDerivAt_gammaEff`.
4. [done] [L] `Tr[z(zI − B)⁻¹] = H + Tr[B(zI − B)⁻¹]`, `H = 15`. Ac `resolvent_shift` (every square matrix, every field) and `shift_spec`.
5. [done] [L] The saddle identity: `zΓ'(z) = 0 ⟺ z = (122 + 15) + Tr[B(zI − B)⁻¹] = 137 + Σ λ/(z − λ)`. Ac `saddle_iff`; the right side is the tree's `RH.DressedLight.steps`.
6. [done] [L] `122 = 137 − H(167)`; the `H log z` converts `det(zI − B)` to `det(I − B/z)`. Ac `det_shift`, `neg_gammaEff`.
7. [done (join)] The same 122 as ch. 6's `g(−1) = σ₁σ₃ + 1 − H` and `saddle_shift`. tree: ch. 6 work list (`ThesisCh6.FrameworkAlpha`).
8. [done] [L] The saddle equation is ch. 6's Banach equation at `c = 1`: `−zΓ'(z) = z − 137 − Σλ/(z − λ)`. Ac `link_V` (item 45).
9. [out] The saddle at shift 122 is 137.0318670…, CODATA needs shift `122 + δ`, δ = 0.00413309932. Numerics; "α⁻¹ is the saddle" is speculative.

## §10.1.1b One Grassmann multiplet, a Gamma tree
10. [done] [L] The saddle is a **maximum**: `Γ'` is strictly decreasing on `(3, ∞)` (Ac `gammaD_strictAnti`; `Γ'' = −Σ(z − λ)⁻² − 122/z² < 0`). Stronger than the chapter's one number (`Γ''(z*) = −0.0073`): Γ' is strictly decreasing on `(3, ∞)`, so **the saddle is unique there** (Ac `saddle_unique`, and with ch. 6's fixed point `saddle_exists_unique`: exactly one critical point on `(3, ∞)`, in `[137.0315, 137.0322]`), the exact content of §10.1.2's "unique fixed point".
11. [done] [L] `−Γ_eff(z) = z − 137 log z − log det(I − B/z)` exactly. Ac `neg_gammaEff`.
12. **[the two sums done 2027-01-02: fermions `det(1 − zB)`, `RH.NightLight.FullPlaces.full_places`, join 1066; bosons one over its root, `RH.NightLight.BosonWalks.boson_times_fermion`, join 1074; the Grassmann integral itself is not defined]** `A_eff = tree − log det K`, `K = I − uB`, coefficient 1 = one complex Grassmann multiplet; a real boson gives `+½ log det K`. Reading (Berezin integral is Mathlib-free algebra; not built).
13. [done] [L] `e^{Γ}` = `z^122 e^{−z} det(zI − B)`. Ac `exp_gammaEff`.
14. [done] [L] `∫₀^∞ z^122 e^{−z} det(zI − B) dz = Γ(123) · 49 236 337 454 724 545 874 032 077 556 403`. Ac `gamma_integral` (the charpoly's coefficients `27, 324, −1113, …, −4, 1`, each `∫ z^{122+k}e^{−z} = (122+k)!`).
15. [out] Gaussian saddle approximation 4.8592 × 10²³⁴, ratio 0.99939. Numerics.
16. [out] What the lepton sector adds (harmonic tree, `c` at 263/349, `u = φ^{−n}`); `Λ_p` = 206.7569, 3477.2274 not integers. Numerics, speculative.

## §10.1.2 The saddle is α⁻¹
17. [out] "The saddle IS α⁻¹". Speculative.
18. [done (join)] The Banach map sends [135, 138] into itself with Lipschitz constant ≤ 5/1936 (the chapter: `K = 1/5808`). tree: `RH.GapSurvival.alpha167_maps`, `contraction167_le`, `alpha167_lipschitz`.
19. [fix] "`K = 3/(Z_A β₀)² = 1/5808`": `(12·11)² = 17424`, `3/17424 = 1/5808` is arithmetic, but the map's actual contraction constant on [135, 138] is `Σ|λ|/(β − λ)² ≤ 5/1936` (the tree's bound); 1/5808 is not derived from the map. Ac `K_arith`.
20. [out] BPS attractor, Moore's arithmetic attractors, CM points. Identification.

## §10.1.3 The Taylor expansion is the SM Lagrangian
21. [done (join)] The walk vector `N_{B_k} = Tr p_k(B)` = `4, 20, 18, 38, 60, 144` (k = 1…6), `p_k = Bp_{k−1} − 2p_{k−2}`. Ih `nb_vector`; tree `FrameworkAlpha.nb6_from_matrix`, `Sectors.cavity_spec`.
22. [out] "α⁻¹ = 144 − 7 emerges at order 6 of the expansion". [fix] `N_{B_6}` is not a Taylor coefficient of `Γ_eff` around its saddle: the Taylor coefficients are `Γ^{(n)}(z*) = (−1)^{n−1}(n−1)!Σ(z* − λ)^{−n} + …`, which involve every power sum, not `Tr p_6`. The walk counts are the coefficients of `Tr M(t)⁻¹` (item 64), another expansion.
23. [out] The Feynman-rule chain 𝕆 → Fano → G₂ → SU(3) → FCC → … → 𝓛_SM; first arrows theorems (tree: ch. 8 `DerOct`, `FanoAut`).
24. [out] The dictionary table (photon propagator 1/(β* − 3), `N_{B_2} = 20 = σ₁S`, `N_{B_3} = 18 = n_c Z_B`, `N_{B_4} = 38`, `N_{B_6} = 144 = Z_A²`). The integers are item 21; the readings are identifications.
25. [done] [L] `20 = 4·5`, `18 = 3·6`, `144 = 12²`. Ih `dictionary_arith`.
26. [out] Schwinger `α/(2π)` from `1/N₋` and the jitterbug's 2π. Speculative.

## §10.1.3a A finite scalar square
27. [done] [L] `Γ_H(f, g)_i = ½Σ_j B_ij(f_i − f_j)(g_i − g_j) = ½(f·Hg + g·Hf − H(fg))_i` with `H = 3I − B` (row sums 3). Ac `carre_du_champ` (every matrix with row sums `d`).
28. [done (join)] `GH = HᵀG` for `G = diag(1/w)`: tree `RH.Thesis.FLT167.thesis_eichler_relation` (`B D = D Bᵀ`).
29. [done] [L] `S₁ = ⟨F, E⟩ − ½⟨F, F⟩ = ½‖E‖² − ½‖F − E‖²`: completing the square. Ac `complete_square` (any bilinear symmetric form).
30. [out] The indicator value `3/2 − λ/2 + 3λ²/8` vs exponential `… + 7λ²/8 …`. Numerics (not built: the indicator field is not named in the chapter).
31. [out] Imaginary contour Gaussian integral, convergence. Standard; not built.
32. [done] [L] The spectral cubic identity `⟨ψ_a, Γ_H(ψ_b, ψ_c)⟩ = ½(μ_b + μ_c − μ_a)C_abc` for `H`-self-adjoint eigenvectors. Ac `cubic_vertex` (from item 27 and self-adjointness).
33. [done] [L] `A(x, y, z) = 2[p²q² − (p·q)²]` at `(p², q², (p + q)²)`. Ac `gram_numerator` (Euclidean `ℝⁿ`).
34. [done] [L] **The FCC continuum limit** (the chapter's "the normalized symbol tends to `p²` and the cubic factor tends to this Gram numerator with `O(a²)` artifacts"): `σ_a(k) = (1/4a²)Σ_v(1 − cos(a k·v))` has `0 ≤ |k|² − σ_a(k) ≤ a²|k|⁴/8`; `|A(σ_a p, σ_a q, σ_a(p+q)) − 2(p²q² − (p·q)²)| ≤ 9Rε`, `ε = a²(|p|⁴ + |q|⁴ + |p+q|⁴)/8`; both limits. Continuum `symbol_rate`, `symbol_limit`, `cubic_rate`, `cubic_limit` (with `tight` = tree `RH.ThesisDirac.tight`). **In four dimensions** on ThesisDirac's 24 ways `±e_μ ± e_ν` (time first), whose time slice is exactly these 12 neighbours (Spacetime `fcc_is_space`): `Σ_v(k·v)⁴ = 12|k|⁴` exactly (`ways_four`, a 4-design; the FCC is not, `fcc_not_design`), `0 ≤ |k|² − σ_a(k) ≤ a²|k|⁴/12` (`symbol4_rate`), the cubic vertex → Gram numerator (`cubic4_rate`, `cubic4_limit`); with Maxwell's energy `12ΣF²` from the 192 corners (tree `RH.ThesisDirac.triangles_are_maxwell`) in one statement, `lattice_lagrangian`. [out] the numeric triple `A ≃ −3.8451` on the Brandt graph.
35. [out] Nilpotent BRST completion; `J_E` not `I − uB`; open parent theory. The chapter's own caveats.

## §10.1.4 The Ihara zeta connection
36. [out] "Γ_eff = log ζ_Ihara = log Z_lattice gauge". [fix] by the chapter itself (item 38); the display is withdrawn in §10.9.
37. [done] [L] Bass–Hashimoto change of variable: `det(I − tB + qt²I) = t^H · P(t⁻¹ + qt)` for `t ≠ 0`, every matrix. Ih `bass_change`; the same identity as the tree's `RH.Propagator.network_det` (join 761, through `RH.OpenEnd.det_one_sub_transfer`); tree: `ThesisCh5.Wires2.pencil` (the sector factorisation at 167).
38. [done] [L] `Γ_eff(z) = −z + 122 log z + log det(I − tB + 2t²I) − H log t` at `z = t⁻¹ + 2t` (the sign the chapter corrects). Ih `log_bass`.
39. [done] [L] The fugacity: `t = 2^{−s}` gives `z = 2^s + 2^{1−s}`; the photon at `s = 1`, `z = 3`. Ih `fugacity`, `fugacity_photon`.
40. [done] [L] **The Ramanujan circle**: for real λ with `|λ| ≤ 2√q`, both roots of `1 − λt + qt² = 0` have `|t| = 1/√q`. Ih `ramanujan_circle` (every `q > 0`).
41. [done] [L] At 167: every root `t` of `1 − λᵢt + 2t² = 0` with `λᵢ ≠ 3` has `|t| = 1/√2` (28 roots), the Eisenstein factor `(1 − t)(1 − 2t)` gives `t = 1, 1/2`. Ih `ramanujan_circle_167`, `eisenstein_roots`; tree `RH.OpenEnd.Resonances.cusp_ramanujan` (Deligne at 167). At every level the same circle is join 761's `RH.Propagator.mode_mass_every_level`.
42. [done] [L] `z = 1/t + 2t` maps the circle `|t| = 1/√2` onto `[−2√2, 2√2]`: `t = e^{iθ}/√2 ↦ 2√2 cos θ`. Ih `circle_to_segment`.
43. [done (join)] `E − V = (Σ B_ij)/2 − H = 45/2 − 15 = 15/2`. tree: ch. 5 item 225; Ih `ihara_exponent`.
44. [out] `s_α = 7.0982574503`, `t = 0.00729813`, electron at `½ + 1.7448i`. Numerics, speculative.

## §10.1.4b Connes' spectral action
45. [done] [L] `V_α(β) = ½(β − 137)² − Σ λ log(β − λ)`, `V_α'(β) = −βΓ'(β)` at δ = 0 (the identity over ℚ(z) of §10.2.3). Ac `link_V`.
46. [out] (i) both actions are traces; (ii) Seeley–DeWitt `a_{2n}` = walk counts; (iii) inner automorphisms = Hecke (Eichler); (iv) J = Atkin–Lehner; (v) `a₀` positivity = W-entropy; (vi) `ξ₀ = 1/12 = 1/Z_A`. Identifications.
47. [done] [L] `p₆(x) = x⁶ − 10x⁴ + 24x² − 8` and `N_{B_6} = σ₆ − 10σ₄ + 24σ₂ − 8·15 = 1844 − 2780 + 1200 − 120 = 144`. Ih `p6_poly`, `nb6_chebyshev`; tree `b167_six_trace`, `b167_four_trace`, `b167_sq_trace`.
48. [done] `N_{B_0} = 15`, `N_{B_2} = 20`, `N_{B_4} = 38`. Ih `nb_vector`.
49. [fix] "`−10 = −C(5,2)`, `+24`, `−8`" are the coefficients of `p₆`, i.e. of `2^{k}U_k(x/(2√2))`; the backtracking subtraction is the whole recursion, not the three terms. "At general `q` the shift is `2⌊log_q(cutoff)⌋`" has no definition behind it. [out] the `a₄ → N_{B_6}` order shift.
50. [done (join)] (iii) Eichler: the Hecke operators on the Brandt module; tree `RH.JL167.jl167_every_prime`.
51. [done (join)] (iv) `W² = I`, `N₊ = 13`, `N₋ = 2`: tree `RH.Thesis.FLT167.frobMat_sq`, `frobMat_trace` (= 11 = 13 − 2), `frobMat_minus_vectors`. Co `frob_dims`.
52. [done (join)] (v) Münch W-entropy monotone on `B₂(167)`; tree: ch. 4 (`ThesisCh4` work list §4.6.6).
53. [out] Connes' three open problems "solved" (Theorem 1.6.L, φ-depth 17, `m_H = 133 m_p`); the framework's α to 15 digits, masses, gap, mixing angles, glueballs. Speculative.
54. [done (join)] `Δ(q) = (√q − 1)² > 0`: tree `RH.ThesisCh9.Gap.massGap_eq`, `massGap_pos`.
55. [out] Where Connes goes further; the composition open problem; Farnsworth–Boyle; Marcolli. Cross-references.
56. [done (join)] `dim G₂ = 14 = genus X₀(167)`: tree ch. 8 `DerOct` (dim Der 𝕆 = 14), ch. 5 genus.

## §10.1.5 Renormalisation is the Banach cycle
57. [out] The renormalisation dictionary (bare 144, counterterm −7, running = Banach trajectory). Identification.
58. [done (join)] No infinities: the walk sum converges, `|λ/(β − λ)| ≤ 3/132` at β ≥ 135, every eigenvalue in `[−3, 3]`. tree `RH.GapSurvival.abs_term_le`, `abs_spec167_le`; (the series itself is not restated here).
59. [fix] "rate `2√2/137 ≈ 0.02`": the Eisenstein term has ratio `3/137`, so the rate is `3/β = 0.0219`, not `2√2/β`; the cuspidal part alone converges at `2√2/β`.

## §10.1.6 Three algebras on one graph
60. [done] [L] The coarsened sector matrices `M_k = Σ_{i∈X, j∈Y} p_k(B)_ij` on `R/G/B_c`. Co `Mk`.
61. [done] [L] Eisenstein `p_k(3) = 2^{k+1} − 1`. Co `eisenstein_mersenne` (every k).
62. [done] [L] Orbit-a lives on the golden plane `span(e₄ − e₆, e₇ − e₈)` (Frobenius −1, tree `frobMat_minus_vectors`); `4, 6 ∈ G`, `7 ∈ R`, `8 ∈ B_c`, so every golden vector has sector sums `(x, 0, −x)`: G-blind in the coarsened sense, as the chapter says. Co `golden_sector_sums`. (Cell by cell the golden vectors do sit on the green cells 4, 6: ThesisDirac `share_green = −1/(2√5)` is that nonzero share.)
63. [done (join)] The `k = 2` Pell zero `f_RR(2) = 0` by the Chebyshev swap, the only zero for `k ≤ 30`: tree `ThesisCh5.Chirality.fRR_zero`, `chebyshev_swap`.
64. [fix] "`4f_RR(k) ∈ ℤ`, quantized in `¼ = 1/σ₁`": the quantum is `½` (`2f_RR(k) ∈ ℤ`); tree `ThesisCh5.Chirality.two_fRR_int`, `fRR_eq`.
65. [done (join)] `f_RR(14) = 72`, `2f_RR(14) = 144`: tree `ThesisCh5.Chirality.fRR_values`.
66. [done] [L] `det M₁ = 225 = H²`, `Tr M₂ = 64`, `Tr M₄ = 216`, `det M₆ = 25273 = 127·199`. Co `coarsened_invariants`.
67. [done] [L] `charpoly M₁ = x³ − 4x² − 228x − 225`, `228 = Z_A·m₆ = 12·19`. Co `M1_charpoly`.
68. [done] [L] `M₃ = [[36, 56, 13], [59, 19, 12], [13, 10, 7]]`. Co `M3_eq`.
69. [out] The ratios 13/19 = Ω_Λ, 7/56, 7/12, 13/56 ≈ sin²θ_W; 59 the Monster prime. Speculative.
70. [out] The cuspidal/Eisenstein ratio `(√2/2)^k` (`|p_k(λ)| ≤ (k + 1)(√2)^k` for `|λ| ≤ 2√2`, Chebyshev U). Standard; not built.
71. [out] SM as a `k ≤ 4` effective theory; `810 = 30·9·3` cells. Reading; arithmetic trivial.
72. [fix] "`det M₁ = H²` fails at 197/263/349" is a statement about other colourings of other graphs; not built (the chapter names no colouring there).

## §10.1.7 The quark sector is the inter-plane coupling
73. [done (join)] In-plane blocks of `B₂(167)` on the 12-core vanish, the plane matrix has spectrum `{11, −4, −6}`, det 264, trace 1: tree `ThesisCh7.Spectral.plane_matrix`, `plane_spectrum`.
74. [done (join)] The walk-order table k = 0, 1, 2, 4: `(4,4,4)`, `(0,0,1)`, `(19,20,18)`, `(133,144,124)`: tree `ThesisCh7.Spectral.walk_matrices`.
75. [fix] "All 32 edges in the 12-core go between planes" with `(0, 0, 1)` on the diagonal: one self-loop is in-plane (ch. 7 item 201).
76. [done] [L] `264 = 12·2·11` (Co `framework_arith`); the signature `(1⁺, 2⁻)` is read off `{11, −4, −6}` (ch. 7 `plane_spectrum`).
77. [out] Higgs 133 and cavity 144 on different planes; `F''''` ratio 1.44. Speculative.

## §10.2 Field content
78. [done (join)] `240 = 72 + 6 + 162`, `72 = 78 − 6 = 12·6`, `6 = 2·3`, `162 = 27·6`, `27 = 1 + 10 + 16`: tree `ThesisCh8.FrameworkGauge.neutral_from_E6` and its neighbours.
79. [out] 72 → E₆ neutral, 6 → gluons, 162 → (27, 3) matter. Identification.
80. [out] `240 = 40 + 32 + 60 + …`. Open in the chapter.

## §10.2.1 The Higgs is the condensate
81. [done (join)] `L = 3I − B` has the constants as kernel (one-dimensional): tree `RH.GapSurvival.eigen_three_photon`, `b167_photon_eigenvector`; ch. 5 `DiracKernel.ker_dE`.
82. [done (join)] `Q_phonon(W) = Q_b(3 − W)`, `Σω² = 34`, `Πω² = Q_b(3) = 8217 = 9·11·83`, `ord(19 mod 167) = 83`: tree `ThesisCh5.HeckeTable.phonon_product`, `ThesisCh7.Backbones.goldstone_phonon_product`.
83. [done] [L] `240/20 = 12`. Co `base_conversion`.
84. [out] Base Z_A for the condensate; IR unification (AHH); ABC stacking. Identification.

## §10.2.2 Electroweak gauge from Atkin–Lehner
85. [done] [L] `B = B_R + B_G + B_{B_c}`. Co `split_sum`.
86. [out] The Lie closure `gl(15)`, `3 → 6 → 19 → 160 → 225`. Sage only (a rank of iterated commutators; not built, no heavy kernel enumeration).
87. [done] [L] `225 = 144 + 81`, `(9, 12, 15) = 3·(3, 4, 5)`. Co `pythagoras`.
88. [done (join)] `N₊ = 13`, `N₋ = 2` (item 51).
89. [out] `V₊` closure `gl(13)`, `V₋` closure `sl(2)`. Sage only.
90. [done] [L] `gl(2) = sl(2) ⊕ u(1)`, `4 = 3 + 1`; `12 = 8 + 4`; `225 = 169 + 26 + 26 + 4`; `52 = dim F₄`. Co `al_blocks_arith`.
91. [done] [L] **Only `B_G` commutes with `W`**: `W B_G = B_G W`, `W B_R ≠ B_R W`, `W B_{B_c} ≠ B_{B_c} W`. Co `only_green_commutes`. Together with ThesisDirac `green_not_hecke`.
92. [out] SU(2)_L from `V₋`; the Yukawa bridge. Identification (ThesisDirac `ColourMass` builds what the cut keeps).

## §10.2.3 Spin-statistics from eigenvalue signs
93. [done] [L] `F''(β) = V_α''(β) = 1 + Σλ/(β − λ)²`; the sign of each term is `sign λ`. Ac `hasDerivAt_Vd`, `term_sign`.
94. [done] [L] `Γ''(z) = −Σ(z − λ)^{−2} − 122/z²` (item 10); the two functionals have the same stationary point on `(3, ∞)`. Ac `same_saddle`.
95. [out] The numbers 1.000252177…, −0.007299192…, muon 1.001449…, tau 1.000302…. Numerics.
96. [fix] "Bosonic/fermionic loops = sign of λ = Atkin–Lehner sign": the Brandt eigenvalue sign is not the Atkin–Lehner sign. The golden pair `1/φ > 0`, `−φ < 0` both lie in the Fricke −1 plane (tree `RH.Thesis.FLT167.frobMat_minus_vectors`, `RH.ThesisCh4.gp_pos`, `gm_neg`). [done (join)].
97. [out] Sector percentages +66.2 %, −20.2 %, +54.0 %. Numerics (they reproduce at β = 137).
98. [done (join)] The three roles of φ: `T² + T − 1` roots `{1/φ, −φ}`, discriminant 5; genus 14 at 167, 173, 181. tree `ThesisCh6.Sectors.gp_eq`, `gm_eq`; Ac `genus_fourteen`.
99. [out] Spin-½, DTC, AHH `(−1)^{2S+1}`: four routes to one sign. Identification.
100. [fix] "`|λᵢ| ≤ 2√2 ≪ 137`" for all λ: the photon λ = 3 exceeds 2√2; the bound is `|λ| ≤ 3` (tree `abs_spec167_le`). Margin `β* − 3 ≈ 134`. Ac `margin`.
101. [out] `F'''' > 0`; vacuum stability "a theorem of Deligne". The log terms never go singular for β > 3 (Ac item 3's domain) is what is proved.

## §10.3.1 The Dirac operator is inter-cell hopping
102. [done (join)] The hop on the FCC lattice is Dirac's operator; `Σ_v v_i v_j = 8δ_ij`; `E(0) = 12`, `E ≈ 12 − 4|k|²`. tree `RH.ThesisDirac.hop_is_dirac`, `tight`, `light_cone`; in four dimensions with the network at every site `RH.ThesisDirac.oneWilson`, `only_light` (one massless wave), `rest_is_zeta` (the Ihara pencil at rest, the same pencil as Ih `bass_change`).

## §10.3.2 The light cone at a → 0
103. [done (join)] Light cone; doublers lifted by Wilson's term: tree `RH.ThesisDirac.light_cone`, `zeros_of_hop`, `one_massless_wave`.
104. [done] [L] `κ_c = 1/(2dr) = 1/24` at `d = 4`, `r = 3`; the graph's `κ_c = 1/3`; ratio 8. Cl `wilson_arith`.
105. [done] [L] `det(I − κB) = Π(1 − κλᵢ)` (Ac `det_one_sub`), nonzero for `0 ≤ κ < 1/3`, zero at `κ = 1/3` at the photon. Ac `wilson_det`, `wilson_det_third`.
106. [done (join)] `K = I − uB = (1 − 3u)I + uL`: tree ch. 7 item 140.
107. [done] [L] `a m_W = ½(κ⁻¹ − κ_c⁻¹) = ½(x − 3)`, zero at the photon. Cl `wilson_arith`.
108. [out] κ/κ_c for muon, tau, α. Speculative.
109. [done] [L] `L` has spectrum in `[0, 6]` (`3 − λ`, `|λ| ≤ 3`); [out] the deepest value 5.5489. Ac `laplacian_range`.
110. [out] `c·c − d·d = 6`, "two ends of one RG flow". Identification.

## §10.3.3 Where Cl(1, 3) comes from
111. [done (join)] `B` not symmetric: `B[0,1] = 2`, `B[1,0] = 1`, `B[11,2] = 3`, `B[2,11] = 1`: tree `b167_chiral_1728`, `b167_chiral_0`, `b167_not_symmetric`.
112. [done (join)] `B_ij w_j = B_ji w_i`: tree `thesis_eichler_relation`.
113. [done] [L] `A = (B − Bᵀ)/2` has exactly 4 nonzero entries, `A²` diagonal with `−¼` at 0, 1 and `−1` at 2, 11, zero elsewhere. Cl `antisym_sq`. (ch. 7 `clifford_blocks` has the 4 × 4 block.)
114. [fix] The chapter lists `A²`'s eigenvalues as `{−1, −1, −¼, −¼}` on "the 4 enhanced-automorphism vertices": the vertices are 0, 1, 2, 11, but only 0 and 11 are enhanced (weights 2, 3); 1 and 2 are ordinary (ch. 4 item 157).
115. [done] [L] Weight ratios `2 : 1` and `1 : 3`, product `2/3`. Cl `ratio_product`.
116. [done] [L] `B|{0,1} = ½I + 3/2 σx + ½ iσy + ½σz`, eigenvalues 2, −1, det −2; `B|{2,11} = 2σx − iσy`, eigenvalues ±√3, det −3. Cl `block1_pauli`, `block2_pauli`, `block_charpolys`; tree `ThesisCh7.Spectral.clifford_blocks`.
117. [done] [L] Tom's Weyl-basis `γ⁰ = σx ⊗ I`, `γⁱ = iσy ⊗ σᵢ`, `γ⁵ = σz ⊗ I`: the 10 anticommutators `{γ^μ, γ^ν} = 2η^{μν}`, `{γ⁵, γ^μ} = 0`, `(γ⁵)² = I`. Joined: Tom's `fγ0…fγ3` are the tree's `RH.DiracTwistor.gam` with `gam_clifford` (Cl `clifford`); `γ⁵` here (Cl `g5_rel`; Physlib not in the tree).
118. [out] `γ⁵ = diag(1,1,−1,−1)` = Physlib's `γ0` (needs Physlib). The matrix equality is built: Cl `fγ5_diag`.
119. [fix] "The block determinants `diag(2, 3, 3, 3)` normalise to `η = diag(+1, −1, −1, −1)`": positive numbers carry no sign; the signature is put in by the choice of `γ⁰ = σx ⊗ I` (square +1) and `γⁱ = iσy ⊗ σᵢ` (square −1). Cl `fγ_squares`.
120. [done] [L] `(+½)(−1) = −½ = −6/12`; `15 = 4 + 11`. Cl `chiral_arith`.
121. [done] [L] Left multiplication by `i, j, k` on ℍ squares to −1 and anticommutes pairwise: `Cl(0, 3)`. Cl `quaternion_cl03`.
122. [done (join)] `240 = 10·24`, the 24-cells of E₈: tree `Nov16/HopfE8`.
123. [done (join)] `γ⁵` from orbit-a, G-blind: item 62; the `k = 2` zero is item 63.
124. [done] [L] `(1 + x/n)^n → e^x`; `n log(1 + x/n) = x − x²/(2n) + x³/(3n²) − …`, at `n = 6`: `x²/12`, `x³/108 = x³/(9·12)`. Cl `finite_spin_coeffs`, Mathlib `tendsto_one_plus_div_pow_exp`.
125. [out] (2,2) → (1,3) by the incomplete Wick rotation; `det = −q` as its sign. Identification.
126. [done] [L] `1 − 4q = −7` at `q = 2`; `q + 1 = 3`; `4(q + 1) = 12`. Cl `spine_arith`.
127. [done (join)] Myers–Perry spins `⌊(d − 1)/2⌋ = 3, 7, 11` at `d = 8, 16, 24`. Cl `mp_spins`.
128. [out] "144 − 7 is this rung's cavity minus the next rung's spins". Speculative.

## §10.4 The field strength from bivectors
129. [done] [L] `F₁₂ = γ¹γ²` squares to −1, `F₀₃ = γ⁰γ³` to +1, they commute. Cl `field_strengths` (Tom's `F12_sq`, `F03_sq`, `F03_F12_comm`). The field strength's dynamics are in the tree: Maxwell's equations as the massless spin-one field (`RH.DiracTwistor.maxwell_iff`), Maxwell's energy on the spacetime lattice (`RH.ThesisDirac.triangles_are_maxwell`, joined in Spacetime `lattice_lagrangian`).
130. [out] `F₁₂` is the g−2 coupling; the gauge potential is the colour-cycling connection. Identification.

## §10.4.1 The magnetic-current correlator
131. [done] [L] `(B^k)₀₀ = 1, 1, 3, 5, 15, 29, 91, 189` for k = 0…7. Cl `correlator` (Tom's `wd_correlator_M2…M7`, here by `decide`).
132. [done] [L] `15 = 3·5`, `91 = 7·13`, `189 = 27·7`, 29 the eighth E₈ exponent. Cl `correlator_arith`.
133. [fix] "`M_k = −⟨0|F₁₂B^kF₁₂|0⟩`": `F₁₂` acts on ℂ⁴, `B` on ℂ¹⁵; the product is not defined as written. The sign `−` is `F₁₂² = −1` on a scalar. Reading.
134. [out] The Eisenstein projection to `C_n`. Open in the chapter (`open:eisenstein-projection-Cn`).

## §10.4.2 Colour-commutator curvature
135. [done] [L] `‖[B_R, B_G]‖² = 178`, `‖[B_R, B_{B_c}]‖² = 20`, `‖[B_G, B_{B_c}]‖² = 20`, total `218 = 2·109`. Co `commutator_norms`.
136. [done] [L] `¼·218 = 109/2`; `109 = 107 + 2`. Co `commutator_arith`.
137. [out] The sixth derivation of `2n_e`; α_G. Speculative.
138. [out] `[B_R, B_{B_c}]` and `[B_G, B_{B_c}]` have rank 4 with spectrum `{−2, −1, 1, 2}`. Sage only; not built.
139. [out] Integer vs irrational commutator spectra = fermion charges vs gauge fields. Identification.

## §10.4.3 What a Feynman integral is
140. [out] The Kerr-cell dictionary (loop momentum, measure, propagator, vertex, Mandelstam, Feynman and Schwinger parameters, Symanzik). Identification.
141. [done 01-01, the theorem] Matrix-tree theorem for the Brandt Laplacian: `RH.NetworkTrees.matrix_tree` (Kirchhoff, any network with constant row sums); at 167 the trees toward each class are `1089` times its mass, `90387 = 83 · 1089` in all (`Level167.trees_167`, `all_trees`, `mazur_counts_trees`), join 889. Before: ch. 5 `DiracKernel` (one spanning tree, `rank_dE = 14`).
142. [done] [L] **The two non-backtracking counts**: `N_{B_k} = Tr p_k(B)` (Chebyshev U) and `N_k = Tr s_k(B) + (E − V)(1 + (−1)^k)` (Chebyshev T, `s_k = α^k + β^k`). `N_{B_6} = 144`, `N_6 = 83`, `N_7 = 144`, `N_{B_7} = 264`; they agree at `k = 1` only, for `1 ≤ k ≤ 9`. Ih `two_counts`.
143. [done] [L] `s_k = p_k − 2p_{k−2}`. Ih `s_eq_p`.
144. [done] [L] `(1 − tB + qt²)·Σ_{k≤K} p_k t^k = 1 − p_{K+1}t^{K+1} + q p_K t^{K+2}`: the walk counts are the coefficients of the Bass matrix's inverse. Ih `bass_resolvent`.

## §10.5 The Dirac resonance
145. [done (join)] `chiralCount` by `p mod 12`: tree `ThesisCh5.FrameworkPorts.chiral_at_*`.
146. [done] [L] From the matrices: the number of `(i, j)` with `B_ij ≠ B_ji` is 4 at 167 and 263, 2 at 197, 0 at 349. Cl `asym_four`, `asym_levels`, on the tree's certificates `RH.FillM8.c197`, `c263`, `RH.ThesisCh4.c349`.
147. [done] [L] `167, 263, 347, 359, 107 ≡ 11 (mod 12)`; `197 ≡ 5`, `349 ≡ 1`. Cl `residues`.
148. [out] No relation between the Dirac congruence and the temperatures (`algdep` negative). Numerics.
149. [out] The colour quartet `{167, 263, 347, 359}`, coefficients `c_μ, d_μ`, the walk chord `{9, 117, 57, 185, 213, 499}`, 107 = n_e. Open in the chapter; needs Brandt matrices at 347, 359, 107 (not in the tree).

## §10.6 The one-operator-one-number statement
150. [out] "The universe is integer arithmetic on the flip graph"; the integer table (`det A = −768` from ch. 6; backbones from ch. 7). Identification; the integers are joined in those chapters.
151. [done] [L] `(√3 − 1)² = 4 − 2√3`; `11/3·3 = 11`. tree `RH.ThesisCh9.Gap.massGap_eq`.
152. [out] The q = 2 spine table; forces = primes `{2, 3, 5, 7}`. Speculative (memory: do not link forces to primes).
153. [out] The assembled Lagrangian and its coefficient table (26 observables); `T₁₁|_chiral = c_μγ^μ + d_μγ⁵γ^μ + W`. Speculative.
154. [done] [L] `λ = 133²/(2(v/m_p)²)`: `m_p` cancels. Cl `quartic_cancels`. [out] the value 0.1294.
155. [done] [L] `65/51 = (5/3)(13/17)`, `17 − 13 = 4`; `7/20 = 0.35`; `149 = 144 + 5`; `184 = 8·23`, `170 = 34·5`, `2/78`. Cl `table_arith`.
156. [out] Z-pole corrections ρ_f, 9/10 observables; `g_A`; VEV. Speculative.

## §10.7–10.9
157. [out] Forward connections; summary.
158. [done] Open problem `gamma-eff-122`: closed (items 4–6).
159. [out] `taylor-coefficients-full-lagrangian`; [fix] item 22.
160. [done] `ihara-lagrangian-lean`: the corrected identity is items 37, 38; the Matsuura–Ohta partition-function identity is not in the tree.
161. [out] `field-content-multiplicities`, `full-15dim-directional-decomposition`, `connes-framework-bridge`. Open in the chapter.
