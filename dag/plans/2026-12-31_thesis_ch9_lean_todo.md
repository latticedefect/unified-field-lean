# Thesis chapter 9 (September text, `df9e46f0c`) into Lean: every exact statement, derivation and piece of physics logic, section by section

Tom, 2026-12-31: chapter 9 mined the way chapters 4–7 were ("the agent who read it does it"; "why are we doing certs vs. joining in lean"; "not by name by related field concept").
Source: `thesis_final/09_strong_yangmills_qed_precision/chapter.md` at `new-physics@df9e46f0c` (1,993 lines, read whole; private). **Not saved in the repo**: writing the `.git/info/exclude` line was refused by the session's permission check, so the text stays outside the tree (this session's scratchpad); save it as `docs/thesis_ch9_strong_yangmills_qed_precision_september_2026-09-25.md` only once that path is excluded.
Tom's Lean for it: `intake/raw/thesis_lean_framework/Framework/YangMills/{MassGapDeligne, MassGapPositivityInteger, FourCondensates, BrandtTraceSquaredAtQ, SevenElevenHarmonicCap, GlueballSpectrum, GlueballMechanism, CrystallographicRestriction3D, BetaFunctionHigherLoops, BetaZeroFactorization, LeptonGlueballDuality, QEDLoopCoefficients, QEDPrecisionApplications, QEDDenominatorRule, C5Mechanism, ContinuumLimit}.lean`, `Brandt/NuclearBindingSEMF.lean`, `Riemann/ComposedProof.lean` (mostly `by sage`, i.e. `sorry`, on hard-coded integers).
The tree's earlier chapter-9 work: `Vendor/Whole/Dec30/ThesisCh9/` (12-30, from a later text: `GapFloor`, `Joint`, `Tiling`, `Checks`, `SurfaceGap`, `RootFrame`, `Blocked`, `BlockedRunning`, `AdsDim`, `AdsThermal`), viewer `dag/viewer/thesis9.html`.
**Note on §9.5.7.** The memory note "the thesis derives every `C_n`" is about the later text (§9.5.7 with ch. 10's `D4` limit). The September §9.5.7 has only the ex-ante `C₅ = −3C₄` and the withdrawn "5.8906"; the derivation is not in this version.

**Speculative.** Every glueball mass, coupling value, `Λ_QCD`, nuclear coefficient, QED coefficient match and precision observable of this chapter is a speculative reading (Tom 2026-12-29 on α work); they are [out]. What is built is the exact arithmetic and the operators the chapter stands on.

Marks: **[done]** built in `Vendor/Whole/Dec31/ThesisCh9/` with standard axioms, ported there under Tom's name, or joined to the tree's theorem by name (the found-table says which; joins record §722) · **[L]** an exact statement · **[D]** a derivation · **[out]** identification, numerical only, speculative, or withdrawn by the chapter itself · **[fix]** the chapter is wrong here; the corrected statement is given (most built).
Files: `Gap.lean` (G), `Condensates.lean` (C), `Graphs.lean` (Gr), `QED.lean` (Q), `Continuum.lean` (Co), `CompositeBound.lean` (CB), `Axioms.lean` (120 theorems, all standard axioms; build of `Vendor.Whole.Dec31.ThesisCh9.Axioms` passed).

## Status (12-31)

Of 213 items: **116 done** (built in `Vendor/Whole/Dec31/ThesisCh9/` or joined to the tree by name; 120 `#print axioms`, all standard), **12 corrections to the chapter** (10 built as theorems), **1 joined in part** (181: the structure and the value at 167 are proved, the values at 109 … 1021 are data) plus the smaller gaps listed at the end, the rest [out] (86: speculative matches, readings, cross-references, numerics).

## §9.0 The question

1. [out] The Clay problem and the glueball spectrum as the chapter's two targets; tiers (theorem / computation / identification). Framing.
2. [out] Six-part plan (gap, glueballs, Λ_QCD, duality, QED ladder, OS axioms). Framing.

## §9.1.1 Existence

3. [done] [L] The `q`-step `T_q` on the 15 classes at 167 has photon value `q + 1`: rows sum to 3, 4, 6, 8 at q = 2, 3, 5, 7. G `condensate_perron_eigenvalues`.
4. [done] [L] Cusp band bounded by `2√q` (Deligne) at 167 for q = 2, 3, 5, 7. tree: `YangMills.level167_two_ramanujan`, `level167_three_ramanujan`, `Ramanujan167.level167q5_ramanujan`, `level167q7_ramanujan`; `RH.ThesisCh9.val_le`.
5. [done] [L] `Δ(q) = (q + 1) − 2√q = (√q − 1)²`. G `massGap_eq` (tree `RH.ThesisCh9.floor_eq`).
6. [done] [L] `Δ(q) > 0` for `q > 1`. G `massGap_pos`.
7. [done] [D] The gap of the tree's level-167 families: every cusp value λ has `(q + 1) − λ ≥ (√q − 1)²` at q = 2, 3, 5, 7. G `gap_of_ramanujan`, `four_condensates_gapped`.
8. [out] `Δ(3) = 0.5359`; top cusp value 3.365 < 3.464 at 167 (numerical; the tree's Ramanujan167a table has 3.365 as a measured value, the bound is the certificate).
9. [done] [L] Integer form `(q + 1)² − 4q = (q − 1)²`, `(q + 1)² > 4q` for `q ≥ 2`, every q (the chapter: q ≤ 17). G `mass_gap_integer`, `mass_gap_positive`.
10. [done] [L] At q = 11: `(q + 1)² = 144 = NB₆`. G `gap_square_eleven`.

## §9.1.2 The hard half reduces to Deligne

11. [out] "The hard half of the Millennium problem reduces to Deligne's theorem", given the identification of the gauge theory with the isogeny operator. Identification; the tree's 4D lattice gap is `RH.PatchWide.uniformGap_wide` (strong coupling), a separate result.

## §9.1.2b One Deligne theorem, six outputs

12. [out] `|u| = 1/√q` amplitude (ch. 11). Cross-reference.
13. [out] Born rule conservation (ch. 11). Cross-reference.
14. [out] Walk-count bounds feeding the backbones (ch. 7). Cross-reference.
15. [out] Trapping threshold `V > 1/√2` (ch. 4). Cross-reference.
16. [out] Tsirelson `2√2` (ch. 11). Cross-reference.
17. [out] Graph-RH line `Re s = 1/2` (ch. 13). Cross-reference.
18. [out] "Six faces of one theorem". Reading.

## §9.1.2c The weak place q = 5

19. [done] [L] `√5 = 2φ − 1`. G `sqrt5_eq`.
20. [done] [L] `√5 − 1 = 2/φ`. G `sqrt5_sub_one`.
21. [done] [L] `Δ(5) = (√5 − 1)² = 4/φ² = σ₁/φ²`. G `gap_five_golden`.
22. [done] [L] `T² + T − 1` divides charpoly(B₂(167)) (golden pair persists at q = 2). tree: `RH.ThesisCh4` charpoly factorisation (ch. 4 work list).
23. [done] [L] At q = 3 the golden pair persists as `a₃ = −1 − T₂` (eigenvalues `φ⁻¹ ↔ −φ` swapped). tree: `HeckeLadder.golden_hecke_table` (3: −1, −1).
24. [done] [L] At q = 5 the golden factor becomes `(T + 1)²`: `T₅ = −1` on the golden plane, `a₅ = −1`. G `t5_golden` (tree `golden_hecke_table` (5: −1, 0)).
25. [done] [L] 5 ramifies in ℚ(√5): `X² + X − 1 ≡ (X − 2)²` mod 5; disc = 5. G `ramified_five`.
26. [fix] "Ramification forces `a₅ ∈ ℤ`; Frobenius at 5 acts as a scalar." Not a theorem: ramification of p in the Hecke field does not force a_p rational; here `a₅ = −1` is read off the matrix (G docstring).
27. [done] [L] Hashimoto discriminants `|Δ_q| = 7, 11, 16, 3` at q = 2, 3, 5, 7; 16 = 4² a square. tree: `RH.ThesisCh5.HeckeTable.hashimoto_table`.
28. [out] `α_weak = 1/√136`, `136 = 8·17`. Speculative coupling reading (arithmetic in C `coupling_ratios`).
29. [out] `sin²θ_W = 34/147`. Speculative.
30. [out] Crystallographic restriction and ramification as "the same phenomenon". Reading.
31. [done] [L] Chebyshev values `2cos(π/6) = √3`, `2cos(π/5) = φ`, `2cos(π/4) = √2`. G `chebyshev_values`.
32. [done] [L] n = 6 tiles, n = 5 does not: `4cos²(π/n) ∈ ℤ` iff crystallographic. G `tiling_pairs` (tree `RH.ThesisCh9.chord_sq_int_iff`, `crystallographic_restriction`).
33. [done] [L] `R(3) = 0`, `R(5) = 12`. tree: `HeckeLadder.weyl_ricci_table`.
34. [done] [L] Gap at 3 is `4 − 2√3`. G `massGap_eq` at 3.
35. [out] "Confinement is tiling closing; electroweak breaking is tiling failing". Reading.

## §9.1.2d Gravity at q = 7

36. [done] [L] `Tr(a₇) = −5`, `|Δ₇| = 28 − 25 = 3`. tree: `hashimoto_table`; G `t7_golden`.
37. [out] Frustration "fractions of budget" 7/8, 11/12, 16/20, 3/28 (the tree's `hashimoto_table` has `sin²θ_q` = 7/8, 11/12, 4/5, 3/28). Reading; the chapter's "16/20" is `sin² = 4/5`.
38. [out] "Gravity has condensed; α_G = φ^(−214)". Speculative.
39. [done] [L] The nine inter-rung subtractions `(S + 1)² − (2S′ + 1)`, S, S′ ∈ {3, 7, 11}: exactly one negative, `16 − 23 = −7`. G `orbit_subtractions`.
40. [fix] The chapter lists the positive ones as {137, 129, 57, 49, 41, 9, 1}; it omits `144 − 23 = 121`. G `orbit_subtractions`.
41. [out] "The sign flip is gravitational attraction". Reading.
42. [done] [L] Orbit-a at 7: `T₇ = −2 + T₂` on the golden plane, eigenvalues `λ − 2`, solving `x² + 5x + 5 = 0`. G `t7_golden`, `gravity_orbit_a`.
43. [fix] "Move by `−q = −2`": the shift is `−2`, not `−q` (q = 7). G docstring.
44. [done] [L] `σ₁(B₇) = tr B₇(167) = 14`. tree: `HeckeTable.hecke_traces`.
45. [out] `14 = dim G₂ = genus X₀(167)`; "gravity knows the gauge group". Reading.
46. [done] [L] `2cos(π/7)` is not a crystallographic chord: `4cos²(π/7) ∉ ℤ`. G `tiling_pairs`.
47. [done] [L] 7 is inert in ℚ(√5), as are 2, 3; 11 splits. G `inert_two_three_seven`, `split_eleven`.
48. [done] [L] The tiling pair {4, 6} and non-tiling pair {5, 7}. G `tiling_pairs`.
49. [out] Fano partition `7 = 3 + 4` as colour + EM. Reading.

## §9.1.3 What is proved

50. [done] [L] The gap at every q > 1 (item 6) and at 167 (item 7).
51. [out] Level-167 verification and four-glueball match. Numerical.
52. [out] Wilson–Dirac continuum at r = 3, AHH exponentiation, Petersson–Eichler–Deligne (chs. 10, 4, 3, 13). Cross-references.
53. [done] [D] Vertical-tower limit, link 2: the Deligne floor at every level of the supersingular tower. Co `tower_floor` (tree `RH.ThesisCh9.tower_gap`, `gap_ge`).
54. [done] [D] Link 3: Serre's equidistribution along the tower. tree: `RH.ThesisCh9.moments_supersingular`, `RH.SerreLaw.traceLimit_supersingular`.
55. [done] [L] Link 4: the limit object is the 3-regular tree with integer moments 3, 15, 87, 543. Co `tree_moments_two` (tree `RH.SerreLaw.walks_two`, `walks_four`, `walks_six_two`, `walks_eight_two`).
56. [done] [D] Link 5: the floor is reached in the limit and is the greatest lower bound. Co `tower_floor` (tree `gap_floor_sharp`, `gap_floor_isGLB`).
57. [out] Measured rates `p^(−0.90)`, `p^(−0.66)`, `p^(−1.8)` over 156 levels. Numerical.
58. [done] [L] Link 1: reflection positivity per level (mass-weighted self-adjointness). Co `reflection_167` at 167; tree `RH.ThesisCh9.surface_gap_every_level` for the family statement.
59. [done] [L] `four_condensates_gapped` with gap increasing in q. G `four_condensates_gapped`, `four_floors_ordered`, `gap_strict_mono`.
60. [out] The framework's constructive β-function: open by the chapter's own account.

## §9.2.1 Four glueballs

61. [out] `m = N·Λ_QCD`, N ∈ {7, 8, 11, 12}; the four PDG/lattice matches. Speculative.
62. [done] [L] `glueball_N_distinct`, `glueball_N_from_tower`: {7, 8, 11, 12} distinct; {7, 11} ⊂ {3, 7, 11}, {8, 12} ⊂ {4, 8, 12}. C `glueball_integers`.
63. [out] AHH 2017 comparable-mass states at J = 15. Cross-reference.

## §9.2.2 The crystallographic mechanism

64. [done] [L] The rotation orders tiling 3D are exactly {1, 2, 3, 4, 6}. tree: `RH.ThesisCh9.crystallographic_restriction`, `two_cos_int_iff`.
65. [out] The four rows n-fold ↔ rung ↔ N ↔ glueball. Identification.
66. [out] Jitterbug sharing 12 vertices → pseudoscalar. Reading.

## §9.2.3 The N-values

67. [done] [L] `8 = rank E₈`, `11 = β₀ = #Fricke-fixed cells at 167`, `12`, `7`. tree: `RH.Thesis.Framework.Constants.β₀_fricke` and ch. 4's grounding.
68. [out] "The same integers build the substrate and the glueballs". Reading.

## §9.2.4 The 7–11 harmonic cap

69. [done] [L] `Σ_{l ≤ L}(2l + 1) = (L + 1)²` for every L. C `harmonic_modes`.
70. [done] [L] `(L + 1)² = 144 ⇔ L = 11`, with `144 = NB₆`. C `harmonic_cap`.
71. [done] [L] `F_k = k²` for k ≥ 2 only at k = 12 (Cohn 1964). C `square_fibonacci_cap` (tree `RH.FibSquares.square_closure`).
72. [done] [L] `F₁₂ = 144`, `F₆ = 8 ≠ 36`, `F₂₄ ≠ 576`. C `fib_values`.
73. [out] "Only in 3D does the cap land at 11": Cohn is a theorem about numbers; reading the kissing number 12 as the Fibonacci index is the chapter's.
74. [done] [L] The `A₂` multiplicity in `Y_l`, l ≤ 11, by the O character formula: 1 at l = 3, 6, 7, 9, 10, 11, else 0; six modes. C `a2_count`.
75. [out] `A₂` modes vanish on the {110} face planes ("blocked"). Reading of the character count.
76. [fix] The seventh blocked mode is "the l = 0 monopole" in the chapter and "the [111] time mode" in Tom's Lean; the monopole is `A₁g`, symmetric under every σ_d, so it is not blocked by the same mechanism. The count `6 + 1 = 7` is C `blocked_and_matter`; which mode is the seventh is unsettled.
77. [done] [L] `β₀(n_f) = 11 − (2/3)n_f`, `= 7` at `n_f = 6`; `(2/3)·6 = 4`. C `blocked_and_matter`.
78. [out] "b is the matter-corrected cap, β₀ the pure-gauge one". Identification.
79. [out] Chamseddine–Connes `a₄`: `(−18 C² + 11 R*R*)/30`; readings `18 = n_c Z_B`, `30 = h(E₈)`. Arithmetic in C `weyl_coefficient_arith`; reading out.
80. [done] [L] `133 = 144 − 11`. C `weyl_coefficient_arith`.
81. [done] [L] `R(q) = (q² − 3q + 1) + N(a_q)`; `R(3) = 1 + (−1) = 0`. tree: `HeckeLadder.weyl_ricci_table`; C `ricci_flat_places`.
82. [done] [L] The curvature table at 2, 3, 5, 7: Weyl parts −1, 1, 11, 29; Ricci parts −1, −1, 1, 5; R = −2, 0, 12, 34. C `ricci_parts_sum` (tree `weyl_ricci_table`, `ricci_seven_sigma3`).
83. [done] [L] The Ricci parts sum to `4 = tr B₂(167)`. C `ricci_parts_sum`.
84. [done] [L] `a₁₁(f₆) = 0`, `R(11) = 89 = F₁₁`. C `ricci_flat_places`; tree `golden_hecke_table` (11: 0, 0).
85. [done] [L] One Brandt self-loop at each ramified prime 2, 3, 5, 7 of ℤ[i], ℤ[ω], ℤ[φ], ℤ[(1+√−7)/2]. tree: ch. 4 item (xvii), `RH.Thesis.Framework.Brandt.self_loops`.
86. [out] Weyl = shear, Pontryagin = compression. Reading.
87. [done] [L] `144 − 7 = 137`. C `blocked_and_matter` (tree `alpha_leading_is_nb6_minus_b`).
88. [done] [L] `1001 = 7·11·13`, `13 = 11 + 2 = 12 + 1`, `13² > 144`, `10368 = 6·12·144`. C `harmonic_cap_arith`.
89. [out] The old mass-gap formula `Δ = (1001√137/10368)(ħc/a)`. Withdrawn formula; arithmetic only.
90. [out] `open:beta0-equals-lmax-from-dynamics`. The chapter's open problem.
91. [out] The two reductions `144 − 7 = 137` and `15 − 3 = 12` are on different spaces. Remark.

## §9.3.1 Spectral running

92. [done] [L] `tr B₂(167)² = 50 = 2·5²`, `tr B₃(167)² = 72`. C `trBSquared_readings` (tree `b167_sq_trace`, `b3_167_sq_trace`).
93. [done] [L] `72 = 12·6 = 8·3² = 8·9`. C `trBSquared_readings`.
94. [out] α_EM = 1/√50 at 896 MeV, α_s = 1/√72 at 1195 MeV, Λ_QCD ≈ 213 MeV. Speculative.

## §9.3.2 The α_s match

95. [out] `1/√72 = 0.11785` vs PDG 0.1179. Speculative.
96. [out] Chamseddine–Connes `g₃² = g₂² = (5/3)g₁²`, sin²θ = 3/8. Cited theorem, comparison only.
97. [done] [L] `50/72 = (5/6)²`, `136/50 = 68/25`, `192/50 = 96/25`, `68 = 4·17`. C `coupling_ratios`.
98. [out] `√(68/25) ≈ φ` to 1.9%. Numerical.
99. [out] Open problem four condensates vs SU(5). Open by the chapter.

## §9.3.3 β-coefficients

100. [done] [L] `p₃^(b) = tr B³ − 27 + 4 = 11`. C `orbit_b_sums` (tree `p3b_is_beta0`).
101. [done] [L] `p₅^(b) = 52`. C `orbit_b_sums` (tree `p5b_is_dimF4`).
102. [done] [L] `σ₁^(b) = 4 − 3 − (−1) = 2`. C `orbit_b_sums`.
103. [done] [L] `σ₂^(b) = 50 − 9 − 3 = 38` (ch. 7's missing item 55). C `orbit_b_sums`.
104. [done] [L] `102 = 2·3·17`, `149753 = 17·23·383`, `3564 = 4·81·11`, 383 prime. C `beta_arith`.
105. [out] β₁'s `38/3 = σ₂^(b)/n_c`; β₀'s `2/3 = σ₁^(b)/n_c`. Readings of the numbers in 102–103.
106. [out] `p₇^(b) = 282`, `p₉^(b) = 1847` unnamed (the chapter's own caveat).
107. [done] [L] β denominators through four loops are products of 2 and 3. C `beta_arith`.
108. [out] "Gluons don't access the coplanar interface". Reading.

## §9.3.4 Closed-form Λ_QCD

109. [done] [L] `14 = 2·7`, `145 = 12² + 1`, `20 = 4·5`. C `beta_arith`.
110. [out] `Λ = m_e φ¹⁴/2 · 145/144 = 216.88 MeV`. Speculative.
111. [out] The four-loop runnings at m_b and m_c; `Λ⁽³⁾ = m_p·7/20`. Speculative.

## §9.3.5 SEMF

112. [done] [L] `63/4 = 15.75`, `89/5 = 17.8`, `63 = 7·9`, `(5√5)² = 125`. Q `semf_arith`.
113. [done] [L] `89 = σ₂(349) = tr B₂(349)²`. Q `magic_walk_counts` (tree `HeckeTable.tower_walks`).
114. [out] The five SEMF matches, BE(d)/m_π = 1/63. Speculative.
115. [out] "Surface tension lives at tau level; pairing S^{3/2} is spin ½". Readings.

## §9.3.6 Magic numbers

116. [done] [L] `20 = tr T₄(167) = N_{B₂}`. Q `magic_walk_counts` (tree `HeckeTable.hecke_six_traces`).
117. [done] [L] `50 = tr B₂(167)²`. Q `magic_walk_counts`.
118. [done] [L] `28 = 4·7`, `82 = 2(4² + 5²)`, `126 = 9·14`. Q `magic_walk_counts`.
119. [done] [L] Shell capacities `6, 12, 8, 22, 32, 44` from the magic list. Q `magic_walk_counts`.
120. [out] "The magic numbers are the walk counts of B₂(167)". Identification.
121. [out] Saturation `m_p/107 = 8.769 MeV`; iron peak 56; Li-6, C-13, O-16, F-19. Speculative.
122. [done] [L] `a₅₉(E₁₉₇) = 0`, `#E₁₉₇(𝔽₅₉) = 60 = 5·12`. Q `e197_at_59` (tree `RH.Connect.CoxeterFrobenius.trace_59`).
123. [done] [L] `196883 = 47·59·71`. Q `e197_at_59` (also ch. 7).
124. [done] [L] `#E₁₉₇(𝔽₇₁) = 64`, `a₇₁ = 8`, `a₇₁² − 71 = −7`. Q `e197_at_71` (new).
125. [done] [L] `L₈ = 47`. tree: `RH.Thesis.Framework.Brandt.lucas_8_eq_47`.
126. [out] `|Q_b(1)|₁₆₇ = 47`; `k_B ∝ φ^(−47)`; the Monster triple's three sectors; Co-59 at saturation. Speculative / post hoc (the chapter's own tag).
127. [out] Open problems: nuclear saturation mechanism, SEMF form. Open by the chapter.

## §9.3.7 Four condensates

128. [done] [L] `α_s^(−2) = σ₂(T₃) = 72` (Tom's `strong_condensate_backbone`). C `trBSquared_readings`.
129. [out] Partition shift 2.02 vs 0.032; δ₃ ≈ −2.20. Numerical.
130. [out] "α and α_s are two fixed points of one primon gas". Reading.
131. [done] [L] Photon value q + 1 and band 2√q, gap increasing in q. G `condensate_perron_eigenvalues`, `four_condensates_gapped`, `four_floors_ordered`.
132. [out] Top cusp values 2.639, 3.365, 4.207, 4.806 and gaps 0.361, 0.635, 1.793, 3.194. Numerical (the tree's Ramanujan tables list them as measured).
133. [out] `Δ(T₃)/Δ(T₂) = 1.76 ≈ √3`. Numerical; the tree's `RH.ThesisCh9.floor_ratio_gt_three` compares the floors instead.
134. [done] [L] `tr(T₂T₇) = tr(T₃T₅) = 22`, `tr(T₂T₅) = tr(T₃T₇) = 16`; also `tr(T₅T₇) = 26`, `tr(T₂T₃) = 4`. C `pair_traces`.
135. [done] [D] The pair traces are one level's facts: along the tower normalised pair traces of two primes tend to 0. tree: `RH.ThesisCh9.pair_decouple`.
136. [done] [L] `1/φ + 1/φ² = 1`. C `golden_partition`.
137. [done] [L] `1/φ − 1/φ² = 1/φ³ = √5 − 2`. C `golden_partition`.
138. [fix] "`1/φ³ = 2 − φ`": `2 − φ = 1/φ² ≠ 1/φ³`; `1/φ³ = 2φ − 3`. C `two_sub_phi`.
139. [out] Ollivier curvature negative at q = 2 ("−1"), the golden fold as phase transition. Reading (the Ollivier curvatures are ch. 7's `Ollivier.lean`).
140. [done] [L] `9/8 = 72/64 = 18/16 = (12 + 6)/16 = (√3)⁴/(√2)⁶`. C `vacuum_impedance_nine_eighths`.
141. [out] "9/8 unique to level 167"; its recurrence in C₂, C₃, mixing angles, dark energy. Unverified claim / reading.

## §9.3.8 Trace-squared table

142. [done] [L] `tr B_q² = 50, 72, 136, 192` at 2, 3, 5, 7. tree: `HeckeTable.hecke_traces`.
143. [done] [L] Cusp parts `41, 56, 100, 128`. C `cusp_squares`.
144. [done] [L] `tr B₅² + 1 = 137`. C `cusp_squares`.
145. [done] [L] `64 = σ₃ + 2H(167) = 34 + 30`. C `rank_sq_closure`.
146. [done] [L] `tr T₂₅ = tr B₅² − 5·15 = 61`, `61 + 11 = 72`. C `cusp_squares` (tree `hecke_six_traces`).
147. [done] [L] `tr B₅² − tr B₃² = 64`, `tr B₇² − tr B₅² = 56`. C `cusp_squares`.
148. [done] [L] "167-exclusive": `tr B₅²` at 197, 263, 349 is 124, 178, 200 (and 136 at 167): `RH.EichlerTrace.trace_B5_sq_levels` (`Vendor/Whole/Jan01/EichlerTrace/Lepton.lean`), for every maximal order of the definite algebra ramified at `p`, from Eichler's trace formula proved there (`brandt_trace_sq`, `eichlerSumP_values`; join 807). The chapter is right: `+1 = 137` only at 167 (`plus_one_shift`).
149. [out] Extended 167 selection; "shadows of one fact". Reading.

## §9.4 Lepton ↔ glueball duality

150. [out] The rung table (8, 11, 17, 7), muon `144/13`, tau `305/18`. Speculative.
151. [done] [L] `17 = 12 + 6 − 1`, 17 an E₈ exponent. tree: `FrameworkJoins2.m5_in_exponents`.
152. [out] Saturation cap, "no 4th lepton, no heavier glueball". Speculative.

## §9.5.1 The Banach engine

153. [out] The degree-17 Banach polynomial at B₂(197) and its root matching `a_e` to 15 digits. Numerical (speculative).
154. [done] [L] `288 = 2·144 = 2·NB₆`. Q `schwinger_numerator`.
155. [out] `C₁ = 1/2 = 1/dim(orbit-a)`. Reading.
156. [out] C₂ backbone `197/144`; cubic fourfold lattice `E₈² ⊕ U² ⊕ A₂` (Hassett), rank 22, signature (20, 2). Cited theorem, reading.
157. [out] The C₂ motive is CM by ℚ(√−3) at level 27 (Kharel–Lynker–Schimmrigk), not the golden ℚ(√5) — the chapter's own correction. Cited.
158. [out] Compression-theta open problem. Open by the chapter.
159. [out] Direct C₄ extraction 0.9116×, the 9% non-QED share. Numerical.

## §9.5.2 Loop hierarchy

160. [done] [L] Class numbers `15, 17, 23, 29` at 167, 197, 263, 349 (the tree's good certificates); distances 2, 6, 12. Q `loop_hierarchy_distances`.
161. [out] "C_n visits a prime by class-number distance". Identification.

## §9.5.3 C₃

162. [done] [L] `17101 = 7²·349`, `810 = 2·3⁴·5`. Q `c3_integers`.
163. [done] [L] `139 = 144 − 5`, `18 = 3·6`. Q `c3_integers`.
164. [done] [L] `298 = 2·149`, `149 = 144 + 5`, `139 + 149 = 288`. Q `c3_integers`.
165. [done] [L] `83 = 49 + 34`, `72 = 12·6`. Q `c3_integers`.
166. [out] "Laporta–Remiddi had 349 in 1996" as ex-ante confirmation; `Li₄(1/2)`, 1/2 as Kerr horizon frequency. Readings.

## §9.5.4 Picard–Fuchs

167. [done] [L] `256 = 4⁴`, `16384 = 4⁷`, `3360 = 2⁵·3·5·7`, `46656 = 6⁶`, `10103940 = 2²·3⁸·5·7·11`. Q `picard_fuchs_integers`.
168. [done] [D] The cross-loop prime pattern is forced: primes of `nⁿ(n+1)⋯(2n−1)` are all primes below 2n; 13 at n = 7. Q `cross_loop_forced` (tree `RH.ThesisCh9.primeFactors_window`, `primes_seven`).
169. [out] ℙ⁷[4] as the first variety with the orbit-a elliptic cycle; `C₄/C₃ ≈ −φ` to 0.05%. Numerical / reading.
170. [out] `open:kinematic-modulus-map`. Open by the chapter.

## §9.5.5 Polylog arguments

171. [out] The eight surveyed arguments, BPT frequencies {1/2, 1/7, 1/9, 1/26, 1/28}, the 5-loop test. Identification / prediction.

## §9.5.6 The C₃ dictionary

172. [done] [L] `100 = 4·5²`, `215 = 5·43`, `2160 = 2⁴3³5`, `28259 = 7·11·367`, `367 = 349 + 18`, `5184 = 2⁶3⁴`; 239, 367 prime. Q `c3_integers`.
173. [done] [L] 43 is not a supersingular prime (the chapter's own correction of fresh_start/58). Q `forty_three`.
174. [done] [L] The C₃ denominators are products of 2, 3, 5. Q `c3_denominator_rule`.
175. [out] Nine master-integral classes, Hodge numbers 84, 266, 1108. Cited / reading.

## §9.5.7 C₅

176. [out] `C₅ = −3C₄ ≈ 5.74`, 2.5σ from Volkov, 42.8σ from Aoyama. Prediction.
177. [done] [L] The withdrawn "5.8906": seventeen small fractions land in Volkov's window. Q `c5_window` (tree `RH.ThesisCh9.fractions_within`).

## §9.5.8 Denominator rule and the rotation

178. [out] Denominators ≤ 5 as a Picard–Fuchs consequence. Prediction.
179. [fix] "Every convergent denominator of log₂3, log₂5 is {2,3,5}-smooth": 41, 53, 59 are primes. Q `convergents_not_smooth`.
180. [done] [L] Fence posts `a₅ = −1`, `a₁₁ = 0`, `a₄₇ = 7`. Q `fence_posts` (tree `golden_hecke_table`).
181. [L] Fence posts at 109, 167, 271, 283, 293, 487, 733, 911, 1021 (values 2, −1, 12, 24, −10, −15, 18, 43, 25). **Structure, proved in the tree**: every `T_n` at 167 acts on the golden plane as `a + bφ`, `a, b ∈ ℤ` (`RH.OneRule.HeckeFamily.golden_every_n`, `golden_traces`, `golden_commutant`; ch. 5's `GoldenSurface.golden_of_commute`), with the eigenvalues following the Hecke relations (`eigen_mul`, `eigen_pow`); `B_q(167) = RH.JL167.Bmat q` at every prime with eigenvalue the eigenform's `a_q` (`cq_eq_dq`, `jl167_every_prime`); the golden plane is the Frobenius of the genus-2 curve `y² + (x³ + x + 1)y = x⁵ − x² − x − 1` (`.lake/ym_gap/YMGap/GoldenCurve.lean`, `GoldenJacobian.lean`, q ≤ 13). A fence post is a prime with `b = 0`. **At q = 167, done**: the Frobenius of `𝔽₁₆₇²/𝔽₁₆₇` is the Brandt operator at the ramified prime and is `−1` on the golden plane, so `a₁₆₇ = −1` (`FencePost167.frobenius_golden`, from the tree's `Wmat`, `fricke_minus`, `ShtukaJoin.frob_eq_heckeAt_brandtGenus`). **Hilbert modular route**: the golden pair's base change to ℚ(√5) is in the tree's receipt `compute/receipts/2026-10-30_icosian_167/` (the level-(167) Eichler order of the icosians, 466 classes, mass 2789/6 exact; `B(𝔭)` at (2), (3) and the primes above 11, 19, 29, 31; the golden eigenspace `V` with `B(𝔭)|V` = the base change of 167a at all ten, `data/golden.json`; at 11: `x²`, i.e. `a₁₁ = 0`, the first fence post seen on the Hilbert side) — exact computation, not Lean. At a split fence prime `q = 𝔭𝔭'` (109, 271, 911, 1021) the fence post is `B(𝔭)|V = (x − a_q)²`; at an inert one (47, 167, 283, 293, 487, 733) the icosian side sees only `a_q² − 2q` (`IcosianEveryLevel.icosian_every_level`). In Lean the icosian levels are 31, 41, 61 (`QueensKerr.IcosianHecke`, `IcosianStitch`; LMFDB `2.2.5.1-31.1-a` …); 466 × 466 matrices are past a safe kernel check. **Values**: Tom's receipt `intake/raw/thesis_other/experiments/sage/ch14_number_theory/_out/163_rerun.txt` (the coefficients of 167.2.a.a, all twelve closure primes below 2000, the chapter's values exactly, and no others) — data, not Lean; in Lean the values stop at q = 97 (`HeckeLadder.golden_hecke_table`).
182. [out] The comma discrepancy, Birkhoff sums, Baker–Wüstholz; "the gluon holds itself, the photon is held by the universe". Cross-reference ch. 14 / reading.
183. [done] [L] `GP(−2) = 7`, `GP(3) = 12`. Q `pentagonal`.

## §9.5.9 All sectors

184. [done] [L] `ζ(−1)⁻¹ = −12`, `ζ(−5)⁻¹ = −252 = −12·3·7`, `ζ(−7)⁻¹ = 240`. Q `negative_zeta_chain` (tree `RH.ZetaLadder.riemannZeta_neg_odd_values`).
185. [fix] "By von Staudt–Clausen Bernoulli denominators are products of primes from {2,3,5,7}": false from B₁₀ on; `ζ(−9) = −1/132`, `11 ∣ 132`. Q `bernoulli_eleven`.
186. [done] [L] Lamb `139/32`, `32 = 2⁵`; five-loop count `12672 = 8·11·144`. Q `precision_integers`.
187. [out] Cross-sector sharing of 139, 17, 38; the loop-shell mapping. Readings.

## §9.5.10 Bound states

188. [done] [L] `130 = 2·5·13`, `147/141 = 49/47`, `147 = 144 + 3 = 3·7²`, `141 = 144 − 3`, `149 = 144 + 5`, `145 = 144 + 1`. Q `precision_integers`.
189. [out] Positronium 7/12, f_π, proton radius, muon HVP, g_p, 21 cm, μ_p/μ_n = −3/2, Δr = 5/144, one cavity. Speculative.

## §9.5.10b The FCC shells and the composite steps

190. [done] [L] FCC shell counts `12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48`; 248 points on the first twelve; shell 14 (`d² = 28`) empty by the three-square theorem; `d² = 60, 92, 112, 124, 156, 188` empty too. tree: `RH.ThesisCh9.fcc_shells`, `fcc_cumulative`, `fcc_empty`, `not_sum_three_sq`.
191. [done] [L] Shells and diameters of T₂, T₃, T₅, T₇ from class 0: `[1,2,4,5,2]`, `[2,5,6,1]`, `[2,4,7,1]`, `[3,9,2]`; diameters 5, 5, 4, 3. Gr `shells_from_zero`, `diameters`. [fix] the chapter's diameters 4 (T₃), "3–4" (T₅), "2–3" (T₇).
192. [done] [L] One T₃ hop from 0 reaches {5, 10}, at T₂-distance 4; one T₇ hop reaches {12, 13, 14}, at T₂-distance 4, 5, 5 (the chapter: "5"). Gr `hops`.
193. [fix] "EM + gravity reaches all 15 in 2 steps; pairs without gravity need 3": every pair needs 3. Gr `pairs_need_three`.
194. [done] [L] Hecke multiplicativity on the tree's matrices: `T₁₄ = T₂T₇`, `T₁₅ = T₃T₅`, `T₂² = T₄ + 2`, `T₃² = T₉ + 3`; `T₁₂ = T₄T₃`, `T₂₈ = T₄T₇`, `T₆₀ = T₁₂T₅`, `T₂₁₀ = T₁₄T₁₅ = T₂T₇T₃T₅`. tree: `FrameworkJoins2.t14_eq_t2_mul_t7` …; Gr `t12_eq`, `t28_eq`, `t60_eq`, `t210_eq`, `t210_four_forces`.
195. [done] [L] Traces 30, 22, 22, 72, 172, 560 and degrees 28, 24, 24, 56, 168, 576 of T₁₂, T₁₄, T₁₅, T₂₈, T₆₀, T₂₁₀; shells `[12,2]`, `[7,7]`, `[6,8]`, `[11,3]`, `[14]`; diameters 2, 2, 2, 2, and T₆₀, T₂₁₀ all entries positive. Gr `composite_traces`, `composite_degrees`, `shells_from_zero`, `composite_diameters`, `t60_pos`, `t210_pos`.
196. [done] [L] Degrees are `σ₁(n)`: `σ₁(28) = 56 = 7·8`, `σ₁(60) = 168`, `σ₁(210) = 576 = 3·4·6·8 = (3·8)(4·6) = 24²`; `168 = 3·56`; `576 − 560 = 16`. Gr `degrees_are_sigma`, `degree_arith` (tree `RH.ThesisCh9.sigma_degrees`).

197. [done] [L] T₂₈ = 1 + 2T₂ on the golden plane and T₂₈² = 5: golden eigenvalues exactly ±√5. Gr `t28_golden`, `t28_sq_golden`, `golden_sq_five`.
198. [fix] The chapter's golden values of T₂₈, `{√5, √5, 5.854, 0.854}` and "±5.85", pair the T₄ value of one golden vector with the T₇ value of the other; only ±√5 are eigenvalues; survival `√5/56 < 0.04`, not "≤ 0.105". Gr docstring.
199. [done] [L] T₄ = −1 − T₂ on the golden plane: the Galois swap −φ ↔ φ⁻¹. Gr `t4_golden_swap` (tree `golden_composites`, `RH.ThesisCh4.T4_golden`).
200. [done] [L] The shed {0, 11, 12}: inside weights 3, 1, 2, 13 and outward 6, 11, 16, 11 for T₂, T₃, T₅, T₇. Gr `shed_counts`. [fix] the chapter's 2, 1, 1, 6 and "7–8 outward" do not reproduce.
201. [fix] The Eisenstein ladder table's column "σ₁(d²/2)": the values are σ₁(d²) (σ₁(28) = 56, σ₁(60) = σ₁(92) = 168, σ₁(188) = 336); σ₁(30) = σ₁(46) = 72, not 168; and T₆₀ has every entry positive (Gr `t60_pos`), not "one zero". `σ₁` values: tree `sigma_degrees`.
202. [out] Decoherence table values 23.87, −0.18, best cusp of T₆₀ 33.48 (numerical; consistent with the tree's matrices).
203. [done] [D] Perron dominance at the composite steps: for every mean-zero `u`, `‖T_n u‖² ≤ d(n)² n ‖u‖²` at `n = 4, 12, 28, 60, 210`, so every eigenvalue off the photon has `|λ| ≤ d(n)√n` while the photon's value is `σ₁(n)`. From the tree's four Ramanujan certificates by the product rule and the square step `T_{q²} = T_q² − q` (self-adjointness for the masses). CB `composite_bounds`, `bound_comp`, `bound_square`, `eigen_bound`, `photon_above_bound`, `tables_agree`.
204. [out] No-ghost theorem = Ramanujan bound; matter is the ghost; Krein 7 + 7; cascade as ghost condensation; Monster and j; d = 26. Readings.
205. [done] [L] (p + 1) at the Monster primes: 3, 4, 6, 8, 12, 14, 18, 20, 24, 30, 32, 42, 48; pair products 24, 24, 168, 360, 720, 1344 = 24·{1, 1, 7, 15, 30, 56}. Q `monster_photon_values` (the primes are the tree's `RH.Thesis.PackingMass.monsterPrimes`); readings out.
206. [out] The self-consistency chain (Legendre → Hecke → Brandt). Reading of items 190, 194, 195.
207. [done] [L] Shell 7 (`d² = 14`) has 48 points. tree: `fcc_shells`.
208. [out] Partition-function spikes at shells 11–13. Numerical.

## §9.6 OS axioms

209. [done] [L] OS-3, OS-6 in the one-point model: mass-weighted self-adjointness (`m B₂ = 3m`, `m_i B₅(i,j) = m_j B₅(j,i)`), photon on top. Co `reflection_167`.
210. [done] [L] OS-5 (cluster from the gap): contraction by `4q/(q+1)²` per step for a Ramanujan family. tree: `YangMills.HalfStepFamily.sqLoss_step_le`, `dissipation_ge`.
211. [out] OS-1 (Glimm–Jaffe), OS-2 (Bannai–Sloane 7-design), OS-4 (trace cyclicity); machine-precision receipts. Cited / numerical.
212. [out] Six lines of identification with SU(3) Yang–Mills (Matsuura–Ohta Ihara zeta, etc.). Readings.

## §9.7–§9.9

213. [out] Forward connections (chs. 10, 12, 14), the summary, the open-problem list (continuum "closed twice", C₅ PF, β-function, SEMF form). The vertical-tower closure is items 53–56; the Clay four-dimensional continuum is not this.

## Missing

* 148 is done (Eichler's trace formula, `Vendor/Whole/Jan01/EichlerTrace/`, join 807).
* 181: the fence post at 167 is proved (`FencePost167.frobenius_golden`); at 109, 271, 283, 293, 487, 733, 911, 1021 the values are
  Tom's receipt 163 and the Hilbert-modular receipt `compute/receipts/2026-10-30_icosian_167/` (exact, not Lean); a trace formula gives
  traces, not the golden eigenvalue at one prime.
* 203 is done (`CompositeBound.lean`).
* Smaller: item 74 uses the standard class characters of `Y_l` under `O` (a trigonometric statement of them is not built); item 193 proves
  diameter exactly 3 for `T₂ + T₇` and only "not 2" for the other five pairs; the tree's moments at `ℓ > 2` stop at length 4
  (`walks_two`, `walks_four`); the chapter's vertex labels for the shed (200) are assumed to be Sage's.

## Found-table (what the tree had, by concept)

| item(s) | concept | tree name (file) |
|---|---|---|
| 3, 131 | photon = constant vector, row sums q + 1 | `n_c_photon`, `b3_167_four_regular`, `b5_167_six_regular`, `b7_167_eight_regular` (ThesisCh4/FrameworkJoins, FrameworkJoins2) |
| 4, 7 | Ramanujan at 167 for q = 2, 3, 5, 7 | `level167_two_ramanujan`, `level167_three_ramanujan` (Theorems/), `level167q5_ramanujan`, `level167q7_ramanujan` (Nov17/YmGapNewer/Ramanujan167a); `val_le` (Dec30/ThesisCh9/Joint) |
| 5 | `(√q − 1)² = q + 1 − 2√q` | `RH.ThesisCh9.floor_eq` (Dec30/ThesisCh9/GapFloor) |
| 22–24, 42, 180 | golden Hecke table `T_q = a + bT₂` | `HeckeLadder.golden_hecke_table`, `OnGolden` (Dec31/ThesisCh4/HeckeLadder) |
| 27, 36 | Hashimoto discriminants | `HeckeTable.hashimoto_table` (Dec31/ThesisCh5) |
| 32, 46, 48, 64 | crystallographic restriction, Niven | `crystallographic_restriction`, `two_cos_int_iff`, `chord_sq_int_iff` (Dec30/ThesisCh9/Tiling) |
| 33, 81–84 | Weyl–Ricci `R(q)` | `weyl_ricci_table`, `ricci_seven_sigma3` (HeckeLadder) |
| 44, 92, 142 | `tr B_q`, `tr B_q²` | `hecke_traces` (ThesisCh5/HeckeTable), `b167_sq_trace`, `b3_167_sq_trace` (Nov01/RicciBrandt) |
| 53, 56 | floor along the tower, sharp | `tower_gap`, `gap_ge`, `gap_floor_sharp`, `gap_floor_isGLB` (Dec30/ThesisCh9/GapFloor) |
| 54, 55 | Serre limit, tree moments 3, 15, 87, 543 | `moments_supersingular`; `RH.SerreLaw.walks_two`, `walks_four`, `walks_six_two`, `walks_eight_two` (Dec28/SerreLaw/Joins) |
| 58, 197 | mass-weighted symmetry | `RH.ThesisCh4.stationary` (Spectrum167), `brandt167q5_balance` (Ramanujan167a), `surface_gap_every_level` (Dec30/ThesisCh9/SurfaceGap) |
| 70, 87 | `NB₆ = 144`, `144 − 7 = 137` | `NB₆_eq`, `nb6_is_144`, `alpha_leading_is_nb6_minus_b` |
| 71 | square Fibonacci numbers | `RH.FibSquares.square_closure` (Dec30/FibSquares) |
| 100, 101 | orbit-b power sums | `p3b_is_beta0`, `p5b_is_dimF4` (Nov01/RicciBrandt) |
| 113, 116, 146 | `tr T₄ = 20`, `tr T₂₅ = 61`, `σ₂(349) = 89` | `hecke_six_traces`, `tower_walks` (ThesisCh5/HeckeTable) |
| 122 | `a₅₉(E₁₉₇) = 0` | `RH.Connect.CoxeterFrobenius.trace_59` (Theorems/) |
| 125, 151 | Lucas, E₈ exponents | `lucas_8_eq_47`, `m5_in_exponents` (FrameworkJoins2) |
| 135 | pair traces decouple along the tower | `RH.ThesisCh9.pair_decouple` (Dec30/ThesisCh9/Joint) |
| 160 | class numbers 15, 17, 23, 29 | `c167`/`good167`, `c197`/`good197_vendored`, `c263`/`good263`, `c349`/`c349_good`; `classNumber_cert` |
| 168, 177 | cross-loop primes forced; C₅ window | `primeFactors_window`, `primes_seven`, `fractions_within` (Dec30/ThesisCh9/Checks) |
| 173 | supersingular primes | `RH.Thesis.PackingMass.monsterPrimes`; Ogg `RH.OggTheorem.ogg` |
| 184, 185 | ζ at negative odd integers | `RH.ZetaLadder.riemannZeta_neg_odd_values` (Dec14/ZetaLadder) |
| 190, 207 | FCC shells, three squares | `fcc_shells`, `fcc_cumulative`, `fcc_empty`, `not_sum_three_sq`, `fcc_parity` (Dec30/ThesisCh9/Checks) |
| 194 | Hecke multiplicativity at 167 | `t14_eq_t2_mul_t7`, `t15_eq_t3_mul_t5`, `t2_sq_eq_t4_plus_two`, `t3_sq_eq_t9_plus_three`, `golden_composites` (FrameworkJoins2) |
| 196 | composite degrees = divisor sums | `RH.ThesisCh9.sigma_degrees` (Checks), `BrandtTower.photon_eigen` |
| 198 | contraction from the gap | `HalfStepFamily.sqLoss_step_le`, `dissipation_ge` |
