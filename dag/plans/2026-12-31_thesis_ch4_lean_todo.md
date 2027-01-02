# Thesis chapter 4 (September text, `df9e46f0c`) into Lean: every exact statement and derivation, section by section

Tom, 2026-12-31: "just stick with what I have, the eigenvalues and the logic, and see if you can apply them in lean"; "not just eigenvalue anything that is good", "derivations and stuff"; "that seems like a thin list from a larger chapter".
Source: `docs/thesis_ch4_substrate_september_2026-09-25.md` (11,721 lines, read whole). Lean folder: `Vendor/Whole/Dec31/ThesisCh4/`.

Marks: **[done]** built with standard axioms · **[now]** in progress · **[L]** an exact statement to prove · **[D]** a derivation to prove ·
**[tree?]** something like it may already be in the tree: search and join before writing · **[out]** identification, numerical only, or withdrawn by the chapter's own audit, so no Lean.

## Status, checked item by item (12-31, Tom: "go through the list and check them out")

Of 158 items: **96 done**, **5 in the tree already** (joined by name: 10, 16, 18, 28, 131), **20 done in part**, **23 [L] open**, **14 [D] open** (derivations), plus the [out] list. Lean: `Vendor/Whole/Dec31/ThesisCh4/` (23 files; the 12-31 evening files `RootGraph`, `RootGraph2`, `FoldShells`, `QMatrix`, `SmallClosures` closed 42, 43, 46, 51, 91, 96, 127, 133, 138, 148 and parts of 19, 36; every `#print axioms` standard).

Open [L], by what they need:
- **The H₄ fold** (on the tree's `Nov01/E8Fold` and `Nov18/H4Fold`; 11, 42, 43, 46, 61, 74, 76, 130 done): 45 (the folded Coxeter element as a product of reflections), 65 (the five-shell map [I | φI]), 67, 129 (the polyhedra's projected norms: they need the chapter's cuboctahedron and icosahedron coordinates, since in Moxness's coordinates the (±1, ±1, 0) cuboctahedron splits 10 + 2, not 6 + 6; the cuboctahedron is the tree's `HalfStepClock.trace_zero_cuboctahedron`).
- **E₈ ⊕ E₈, D₁₆⁺, Leech Coxeter data**: 12, 13.
- **Hecke matrices at the other cascade levels** (B₅ at 23, 67, 107): 6, 121.
- **The Krein ladder in q** (certificates removed; wants a structural proof from `B_q = f(B₂)` and the simple spectrum): 24.
- **Receipts 173–180 (the Q matrices)**: 91, 148 done; 36 in part (E_flip's operator A not fixed by the text).
- **The face–Brandt intertwiner and the Fricke lift**: 34, 88, 150.
- **Modular forms / theta**: 71, 82 (unconditional), 94, 147.
- **Graph theory at 167**: 98, 102, 105 (Ollivier curvature, Aut = 2).
- **Small, still open** (need the chapter's definitions or a larger object): 41 (needs `R`), 75 (irreducibility over ℚ(√5)), 90, 111, 139 (96, 127, 133, 138 done in `SmallClosures`).

**Found-table, 12-31 evening session (before the Lean; item → tree, or missing):**
- 42 (root field): `RH.Thesis.PackingE8.e8RootsDbl`, `Leftovers.e8_second_moment` (Σββᵀ = 240I doubled), `RH.ThesisCh8.Sept.rootMat_gram` (XᵀX = 60I, ch. 8 copy), `RH.GluedGenus.e8_inner_counts_vendored` (1, 56, 126, 56, 1 per root, a kernel enumeration); AX = 28X, L = 56I − A, XᵀL²X = 47040I, Xᵀ𝟏 = 0: missing → `ThesisCh4/RootGraph.lean`, derived from the second moment and the integrality of E₈ (no pair enumeration).
- 43 (15 × 16 partition, CX = 0, CAZ = 4(J − I), 8 + 8): missing (ch. 5 item 54 asks the same) → `RootGraph.lean`: the 15 orthogonal frames (7 from a 1-factorisation of K₈, 8 from the cosets of the extended Hamming code), independence and 4 neighbours per other block from each block's second moment; the 8 + 8 split from trace 4 of the fold projector.
- 24 (Krein ladder in q): `Signatures.spectrum_of_cert`, `CharPoly.charpoly_eq`, `HeckeLadder`, `brandt167q5 … q13`; B_q = f(B₂) missing.
- 36, 91, 148 (Q matrices of receipts 173–180): Q not in the tree; read the chapter first.

## §4.1.2–4.1.3 The cell

1. [done: `Substrate.extremal_ratio`, `extremal_even`, `golden_extremality_iff`] Equal-spin Myers–Perry horizon X(r) = (r² + a²)^N − μr^p; X = X′ = 0 gives (r₀/a)² = p/(2N − p), so r₊/a = 1/√(d − 3) for even d and √(2/(d − 3)) for odd d; golden extremality 1/√5 = 1/(φ + 1/φ) ⇔ d = 8, unique among even d.
2. [done: `FrameworkJoins.Substrate.Ch4.spin_d8 … spin_d32`, `vertex_spin_*`, `FrameworkJoins2.spin_axis_tower` (the tower 3, 7, 11, 15); the SO(2n + 1) rank statement is arithmetic there] Rank of SO(2n + 1) is n: three spin planes at d = 8 and one leftover axis; the spin and vertex tower 4k − 1, 4k gives {3, 7, 11}, {4, 8, 12}; the leftover-axis count is 1 for even d, 0 for odd d.
3. [done: `SmallItems.axis_cos_sq`, `diag_cos_sq`, `diag_sum`, `colour_neutral`; the 120° of the projected diagonals is `a2_metric`] Channel geometry: cos²(e_i, [111]) = 1/3, cos²(c_i, [111]) = 2/3, Σc_i = 2[111]; the projected face diagonals meet at 120°; c_R[110] + c_G[101] + c_B[011] lies on [111] iff c_R = c_G = c_B.
4. [done: `ArkaniHamed.finite_spin_log` (|2S log(1 + x/2S) − (x − x²/4S)| ≤ |x|³/(2S²) for |x| ≤ S), `finite_spin_three`, `corner_rotation_order` (joined to FLT's `orderOf_ST`: 6), `corner_rotation_sq_order` (3); `SL2Abelian.abelianization_card` (|SL₂(ℤ)^ab| = 12, with `abelianization_equiv` to ℤ/4 × ℤ/3), `four_spin`] The finite-spin binomial: 2s log(1 + x/2s) = x − x²/(4s) + O(x³); at s = 3 the denominators are 6 and 12.
4b. [done: `ArkaniHamed.vertices_eq_catalan`, `catalan_eq_moment`, `chapter_catalans`; join 717] The cosmohedron correspondence (receipt 137): C₃ = 5, C₄ = 14, C₇ = 429 = 3·143 are the vertex counts of the associahedra of the 5-, 6-, 9-gon, and `catalan (n+1)` is the Sato–Tate moment of the Hecke weight at q = 1, the q = 1 end of the tree's `faces_weight_eq_moment`.

## §4.1.3b The cascade 23, 67, 107, 167

5. [done: `Cascade.cascade_golden` (photon eigenvalue 3 and an integer null vector of B² + B − I at all four levels); dimensions are the certificates'] Brandt dimensions 3, 6, 10, 15 at 23, 67, 107, 167; each T₂ charpoly has the factor (T − 3)(T² + T − 1). [tree?: `GoldenLadder`, `Dec30/WaveSystem`, Brandt certificates c23 … c293]
6. [L] a₅ on the two golden lines: 23 {2φ − 2, −2φ}, 67 {3 − 2φ, 1 + 2φ}, 107 {−φ − 1, φ − 2}, 167 {−1, −1}: T₅ = −I on the golden sector only at 167 (needs B₅ at these levels).
7. [done: `Signatures.krein_ladder`, all seven levels, by the level-free `spectrum_of_cert` (Krylov certificate + root grid); the characteristic polynomials `charpoly_23 … charpoly_349`] Krein signatures (n₊, n₋) of B₂(p): 23 (2, 1), 67 (3, 3), 107 (5, 5), 167 (8, 7), 197 (9, 8), 263 (11, 12), 349 (15, 14).
8. [done: `Cascade.rung_walks`, `Signatures.dets` (with the lepton levels: 156, 57, 48), `Signatures.nb6_cascade`] Rung walk counts: σ₁ = 2, 1, 1, 4; σ₂ = 12, 23, 33, 50; σ₃ = 23, 13, 13, 34; det = −3, −6, −24, −27; N_B6 = 131, 127, 113, 144.
9. [done: `Cascade.lepton_no_golden` via `no_golden_of_cert` and the certificates `lepton_cert_197/263/349`] At the lepton levels 197, 263, 349, T² + T − 1 does not divide the charpoly.

## §4.1.4c The golden operator on the cascade

10. [tree: `RH.TwinLink` `Dec30/TwinLink/CoxeterThirty` (goldE8 = C⁶ + C²⁴, M² + M − 1 = 0), `Nov01/E8Arithmetic.coxE8_charpoly_vendored` (charpoly Φ₃₀); projector trace 4 left] E₈ Coxeter element C: order 30, charpoly Φ₃₀; M = C⁶ + C⁻⁶ satisfies M² + M − I = 0, charpoly (x² + x − 1)⁴; P = (M + φI)/√5 is the 1/φ projector of trace 4. [tree?: `PetrieRings`, `E8Fold`, `CoxeterIcosian`]
11. [done: `H4Items.two_shells` (joins `E8Fold.two_shells_vendored`, `roots_G_count_*`; sum 2, product 4/5, none zero)] On the 240 roots: |x∥|² + |x⊥|² = 2 and |x∥|²|x⊥|² = 4/5 on every root; shells 1 ∓ 1/√5, 120 each, ratio φ²; no root in the kernel.
12. [L] E₈ ⊕ E₈: the same, with (x² + x − 1)⁸. D₁₆⁺: charpoly(C) = (x + 1)²Φ₆Φ₁₀Φ₃₀, minpoly(M) = (x − 2)(x² + x − 1), so no golden fold. Criterion: charpoly(C) is a power of Φ₃₀.
13. [L] Leech: an order-5 automorphism of trace −6 gives (x² + x − 1)¹²; minimal shells 37800 + 120960 + 37800 (ratio 5 : 16 : 5). An order-5 coordinate permutation of 24 points has at least 4 fixed points.

## The seam (three programmes on one curve)

14. [done at 167: `SmallItems.elliptic_167` (joins `CMCorners.jacobi_values_167`, `stabI_card`, `stabρ_card`, `SupersingularJ.jss_cm`); every p open (Deuring's criterion in general)] ν₂(Γ₀(p)) = 0 ⇔ (−1/p) = −1 and ν₃ = 0 ⇔ (−3/p) = −1; ν₂/2 + [1728 supersingular at p] = 1 and ν₃/2 + [0 supersingular] = 1. [tree?: Deuring criteria in `Dec23/DeuringBridge`, `Nov21/ClosedPolynomial`]
15. [tree, in part: `CMCorners.trace_formula` at n = 1, 2, 3, 4, 6, 8, 9, 12; n = 5, 7, 10, 11, 13, 14, 15 open (the tree's `brandt167q5`, `q7`, `q11`, `q13` and `FrameworkJoins2`'s B14, B15 give the traces; the Hurwitz side is open)] The elliptic row: tr B_n(167) = Σ_s H₁₆₇(4n − s²) for non-square n ≤ 15 (values 4, 6, 8, 4, 14, 18, 16, 12, 30, 18, 22, 22). [tree: `CMCorners.trace_formula` for n = 2, 3, 6, 8, 12: extend]
16. [tree: `RicciBrandt.nb6_is_144`; `Signatures.nb6_cascade`; `FrameworkJoins.Constants.NB₆_eq`] The hyperbolic row: N_B6 = σ₆ − 10σ₄ + 24σ₂ − 8H = 144. [tree: `nb6_is_144`]
17. [done: `GoldenCore.frob_fixed_eleven`, `Cascade.class_numbers` (h(−167) = 11), `Cascade.fricke_fixed_hurwitz` (= H(668)/2)] Fricke fixed points = tr U₁₆₇ = 11 = h(−167) = (h(−167) + h(−668))/2.
18. [tree: `SupersingularJ.jss_cm` (the j's), `CMCorners.eichler_two_terms` (tr B₂ = H(8) + 2H(7) + 2H(4)); loops `Leftovers.loop_support` (cells 0, 12, 14: 1, 2, 1)] The four CM cells at 167: loops (1, 0, 2, 1) at cells 0, 11, 12, 14 (j = 1728, 0, −3375, 8000), Eichler weights (2, 3, 1, 1); tr B₂ = 4 = H(8) + 2H(7) + 2H(4). [tree: `SupersingularJ.jss_cm`, `CMCorners.eichler_two_terms`]
19. [done in part: `SmallClosures.golden_frobenius` (X² + X + 2, discriminant −7, roots of norm 2); that they are the only norm-2 elements of ℤ[(1 + √−7)/2] and the two loops at cell 12 open] Receipt 87: the golden pair's Frobenius polynomial X² + X + 2 (discriminant −7); its roots are the only norm-2 elements of ℤ[(1 + √−7)/2], which are the two loops at cell 12.
20. [done] The golden vectors are zero on the four CM cells (`golden_off_cm`).
21. [done: `SmallItems.conjugates_bounded_iff`, `golden_elements`, `five_shapes` — **correction: five shapes, not four**; x² − 3x + 1 (the shape of φ²) is missing from the chapter's list] The ℚ(√5) shapes of a₂ at weight 2 are exactly x² + x − 1, x² − x − 1, x² + 3x + 1, x² − 5, forced by |a₂| ≤ 2√2 (elements of ℤ[φ] with both conjugates in the bound: ±φ^{±1}, ±φ^{±2}, ±√5).
22. [done: `SmallItems.cm_loops` — B_q[v, v]·|O^×| = #{norm q in O} at cells 0, 11, 12, 14 for q = 2 … 13, on the tree's B_q] The loop B_q[v, v] at a CM cell counts the norm-q elements of its ring (q ≤ 13): the cells' rings ramify at 2, 3, 7.

## §4.1.4c–d Parity, Krein ladder, Kerr/CFT

23. [done: `Phi.i23`] H(p) = (p − 1)/12 + (1 − (−4/p))/4 + (1 − (−3/p))/3, so the parity of H(p) is fixed by p mod 24 (H odd ⇔ p ≡ 5, 7, 13, 23).
24. [L] Krein ladder of B_q(167): q = 2 (8, 7), 3 (9, 6), 5 (8, 7), 7 (8, 7), 11 (7, 6) with two zero modes, 13 (8, 7) (needs B₅, B₇, B₁₁, B₁₃ at 167).
25. [D] Kerr/CFT closed forms for equal spins: S = 2πJ r₀/a, 2πT = n_s a/r₀, c = 12J/n_s (r₀/a)²; at the cell T = 3√5/(2π) and c/J = 4/5.
26. [D] c = 4/5 is the p = 5 member of the unitary minimal series c = 1 − 6/(p(p + 1)), and 12/(k(k + 2)) = 2(k − 1)/(k + 2) only at k = 3.

## §4.1.5–4.1.6 Kerr landmarks

27. [done: `Phi.i27`, `i27_freq`] BPT: retrograde photon orbit and ISCO from y³ − 3y − 2 = (y − 2)(y + 1)² and y⁴ − 6y² − 8y − 3 = (y − 3)(y + 1)³, so x = 4, 9; MΩ₋ = −1/7, −1/26; prograde periods x^{3/2} + 1 = 2, 9, 28.
28. [tree: `Thesis.Ramanujan167.brandt167_ramanujan` (λ² ≤ 8 on every eigenvector orthogonal to the masses); Satake |z| = √2 follows] The 14 cuspidal eigenvalues of B₂(167) lie in [−2√2, 2√2]; each Satake root of z² − λz + 2 has |z| = √2. [tree: `GapSurvival`, `Ramanujan167`]
29. [done in part: `Phi.i29` (the profile values); Ψ⁶ open] Kerr–Schild profile φ_KS = 2r̃/(r̃² + cos²θ): values 2, 1, 1/2, 2/9 equatorial and 1, 4/5, 8/17, 9/41 polar; at extremality Ψ = 2/(r̃ + i cos θ) has Ψ⁶ = (4/3)m⁴(I₁ + iI₂).
30. [done: `Phi.i30`] Kerr T_H = ε/(4πM(1 + ε)), ε = √(1 − a²/M²).

## §4.1.7–4.1.8 The fifteen-state primon and the transverse shadow

31. [done: `CharPoly.charpoly_eq`, `charpoly_roots`] charpoly B₂(167) = (T − 3)(T² + T − 1)Q_b; kernels of dimensions 1, 2, 12.
32. [done in part: `Leftovers.loop_support`, `asymmetry_support`; rank [P_C, B₂] = 4 open] The 4 + 11 coordinate split is not B₂-invariant (rank [P_C, B₂] = 4); loop support {0, 12, 14} ≠ enhanced-automorphism support {0, 11}.
33. [done: `SmallItems.projectors`, `miller_frame`, `a2_metric` (over ℤ, scaled by 3); q × q̇ = (aḃ − bȧ)n open] Transverse projectors P∥ = J/3, P⊥ = I − J/3; p_i = P⊥d_i with Σp_i = 0, p_i·p_j = −1/3; the A₂ metric G⊥ = [[2, −1], [−1, 2]], UG⊥⁻¹Uᵀ = P⊥; q × q̇ = (aḃ − bȧ)n.
34. [L] Face-to-Brandt intertwiner: any 𝓘 with 𝓘A_ant = W𝓘 has rank ≤ 4 + 2; the explicit rank-6 witness (𝟏₈ ↦ 𝟏₁₅, x − y ↦ e₄ − e₆, y − z ↦ e₇ − e₈, x + y + z, xyz ↦ 0); the space of intertwiners has dimension 60.
35. [done] B[d₁ d₂] = [d₁ d₂]M_g with M_g² + M_g − I = 0 (tree: `brandt_on_golden_vendored`); [B_g, 𝒥_g] = −√5 [[0, 1], [1, 0]] in the golden eigenbasis [L].
36. [done in part: `QMatrix.moving_involution_sq` (J_φ² = I), `moving_involution_winds` (WQW = −Q ⇒ J_φ = e^{2iφQ}W), `receipt_173_Q`, `active_block`, `active_golden`, `rate_lock_defect` (4(ω₁ − ω₂)²), second zero `QMatrix.resonance_det`; E_flip = ω₁² + ω₂² open: the chapter's A in Tr_G([A, W]†[A, W]) is not fixed by the text] Moving involution: J_φ = e^{iφQ}We^{−iφQ} has J_φ² = I whenever WQW = −Q; on cells {4, 6, 7, 8}, E_flip = ω₁² + ω₂²; the driven operator's second zero at ω² = 165/29 (needs receipt 173's Q).
37. [done: `Leftovers.ward_kills_constants` (every weighting), `Spectrum167.H_photon` (3I − B at 167)] The Ward operator: L = D(A) − A has L𝟏 = 0 for every weighting; 3I − A does not once row sums split.
38. [D] Spin shear: V⊥ = (κ/6)Σ(J_i − J_j)² = (κ/2)JᵀP⊥J, gradient κP⊥J, Hessian eigenvalues κ, κ, 0; an S₃-equivariant flow keeps the equal-spin line; G_anti − G_par = 6ωj.
39. [done in part: `Leftovers.e8_second_moment`, `e8_fourth_moment` on the tree's `e8RootsDbl`; Σ(α·β)⁴ = 144 at every root is the contraction, not enumerated] E₈ moments: Σ_β β_iβ_j = 60δ_ij, the fourth moment 12(δδ + δδ + δδ), Σ_β (α·β)⁴ = 144 at every root.
40. [D] The stencil H_a f = (1/30a²)Σ[f − f(x + aβ)] = −Δf − (a²/20)Δ²f + O(a⁴); E_a(σ) → −(Δσ + λ|∇σ|²), with the remainder coefficients −1/10, −1/20.
41. [L] Wick continuation W = diag(1, 1, 1, i): WWᵀ = η, Σzz = 60η, fourth moment 12(ηη + ηη + ηη).

## §4.1.8b 240 = 15 × 16 and §4.1.9

42. [done: `RootGraph.root_field` (XᵀX = 60I, A𝟏 = 56·𝟏, AX = 28X, L𝟏 = 0, Xᵀ𝟏 = 0, LX = 28X, XᵀL²X = 47040I), `neighbours_card`, `neighbours_sum`, `block_average_kills_field` (CX = 0), `block_quotient` (CAZ = 4(J − I), the complete graph, not B₂); structural: E₈ integrality (`dot_dvd`) and the second moment, no pair enumeration] The root field X: XᵀX = 60I₈, AX = 28X, CX = 0; L = 56I − A has LX = 28X; XᵀL²X = 47040I₈; the block quotient CAZ = 4(J − I) ≠ B₂.
43. [done: `RootGraph.partition` (15 disjoint blocks covering the 240), `blk_card`, `block_moment` (each block an orthogonal frame, Σγγᵀ = 16I), `block_independent`, `other_block_neighbours` (4 in every other block); the blocks are the 15 frames: 7 from the 1-factorisation of K₈, 8 Hamming-code cosets; the 8 + 8 for every frame and any trace-4 two-shell fold: `frame_shell_split`, on Moxness's fold `FoldShells.frames_split_by_fold`] The 15 × 16 independent-set partition of the 240 roots; each block 8 + 8 in the two shells.
44. [done in part: `Spectrum167.T4_photon`, `T4_golden`, `Cascade.norm_sum_27`, `norm_sum_ward`; T₄ = B² − 2I as `FrameworkJoins2.t2_sq_eq_t4_plus_two`] T₄ = B² − 2I, T₄𝟏 = 7𝟏, T₄ = −I − B on the golden sector; (3I − M)² + (4I + M)² = 27I and (3I − M)² + (8I + M)² = 75I + 8M for M² + M − I = 0.
45. [L] Folded Coxeter element C_f = (s₂s₅)(s₄s₆)(s₃s₇)(s₁s₈): order 30, Φ₃₀ = q₊q₋ over ℚ(√5), restricted traces φ⁻¹ and −φ; the Weyl element w = s_{β₁}s_{β₂}s_{β₃} carries V₋ to the row plane of R.
46. [done: `FoldShells.chapter_normalisation` (R∥ = rows of the tree's `foldMat ψ`, R⊥ = rows of `foldMat φ`: R∥R∥ᵀ = (5 + √5)I, R⊥R⊥ᵀ = (5 − √5)I, R∥R⊥ᵀ = 0), `shells` (γᵀPγ = 4(1 ± 1/√5), so t± sum 2, product 4/5), `mirror_kernel` (‖R∥r‖²‖R⊥r‖² = 256 doubled = 16 true, every root)] R∥R∥ᵀ = (5 + √5)I, R⊥R⊥ᵀ = (5 − √5)I, R∥R⊥ᵀ = 0; t₊ + t₋ = 2, t₊t₋ = 4/5, ‖R∥r‖²‖R⊥r‖² = 16 on every root. [tree?: `H4Fold`]
47. [D] F(k) = Σ_α e^{k·α} = 240 + 30|k|² + (3/2)|k|⁴ + O(|k|⁶).
48. [D] The local factor 1 − a_q u + q u² = (1 − re^{iθ})(1 − re^{−iθ}) with a_q = 2√q cos θ, r = √q u; a twist by χ_D(q) = −1 sends θ ↦ π − θ.
49. [done: `Cascade.class_numbers` through the tree's `RH.Gross23.hurwitz12`] h(−167), h(−788), h(−263), h(−1396) = 11, 10, 13, 14.

## §4.2 The plaquette

50. [done in part: `Leftovers.plaquette_gram` (Gram I + 𝟏𝟏ᵀ, det 4, ‖r₁ + r₂ + r₃‖² = 12 on three tree roots); A₂ faces, A₃ edges open] Three roots at pairwise inner product 1: Gram I + 𝟏𝟏ᵀ (eigenvalues 4, 1, 1, det 4, volume 1/3); face differences are roots forming A₂; the twelve edge roots form A₃; ‖r₁ + r₂ + r₃‖² = 12.
51. [done: `FrameworkJoins3.plaquette_from_roots` (60480 = 240·56·27/6), `RootGraph.neighbours_card` (56, from the second moment), `RootGraph.common_neighbours` (27, from the fourth moment `fourth_moment_dbl`, the tree's `ThesisCh8.Sept.design_moments`, polarised: `mixed_fourth`)] Each root has 56 neighbours and each adjacent pair 27 common neighbours, so 60480 = 240·56·27/6 plaquettes.
52. [done in part: `Cascade.tetra_det`, `tetra_flat`; F² − R² left] The deformed tetrahedron: G_T(t) = (t² − t + 1)I + t𝟏𝟏ᵀ, det (1 + t³)², F² − R² = (t − 1)²; at t = −1 the Gram spectrum (0, 3, 3).

## §4.3 Cuboctahedron, jitterbug, sheet

53. [done: `FrameworkJoins2.cubocta_grounded` (12, 24, 8 on the FCC shell), `FrameworkJoins3.cubocta_neighbours` (4 and 7 at every vertex); bipartite faces and the Voronoi cell open] Cuboctahedron V, E, F = 12, 24, 14 with χ = 2; face adjacency bipartite with Tr A_F^{2k+1} = 0; the Voronoi cell is the rhombic dodecahedron.
54. [done in part: `Substrate.contact_switch` (tie at t² + t − 1 = 0), `twist_at_phi`; his integers `FrameworkJoins3.twist_cos_sq_*`; cos²θ₀(1/φ) = 5/8 open] Jitterbug v(t) = (±1, ±t, 0) cyclic: the contact switch d²_min = min(4t², 2(t² − t + 1)) ties exactly at t² + t − 1 = 0, i.e. t = 1/φ; second moment 4(1 + t²)I; twist cos²θ = (1 + t)²/(4(t² − t + 1)), (7 + 3√5)/16 at φ; cos²θ₀(1/φ) = 5/8.
55. [done in part: `Phi.i55` (det R(s) = −2s)] Sheet height: G_s = I + ((4s² − 1)/3)𝟏𝟏ᵀ, det R = −2s, the mirror R(−s) = S_nR(s), h⊥ = −2s/√3, ℓ_c² − ℓ_c²(0) = 4s²/3.
56. [done in part: `Phi.i56`, `i56_hessian`] Phase free energy: ε₅ = 0, ε₃ = 2(μ − u), ε₂ = 2μ + 1 − 3u; the lower envelope 5 → 3 → 2; completing the square for F_s; the sheet Hessian −4(√3 − 1)δ_KN/(1 − μ); the stiffness 4√3(y*² − 1)/y*³; replicator dissipation dF/dt ≤ 0.
57. [D] Released face (SP-02): force balance fixes ℓ_f; the Hessian eigenvalues λ_h = Γ − 4k_s(√3 − 1), λ_br = k_s + 3k_f and a doublet with trace (3/2)k_f + (9/2 − 2√3)k_s and determinant (6 − 3√3)k_sk_f − (1 + √3)k_s²; stable ⇔ Γ > 4k_s(√3 − 1), k_f/k_s > √3 + 5/3.
58. [D] SP-03: spec H_sync = {0, 2, 2, 4}; the first variation κJᵀH_syncψ₀ = 0 at the ground ray.
59. [done in part: `Phi.i59`, `i59_six`] SP-04 collective sheet: ‖mp₁ + jp₂‖² = (2/3)(m² − mj + j²) with minimum at six vectors; det g_s = s²; transport ε_s(k) = (|k⊥|² + s²k_n²)/3 + O(k⁴); acoustic c_T² = (3a²/8)(k + 3t), c_L² = (3a²/8)(3k + t); the buckle D(q_K)n̂ = 9(1 − √3)n̂.
60. [done: `Substrate.clock_obstruction`] Clock obstruction: a real 2 × 2 commuting with R₃ = [[−1, 1], [−1, 0]] is aI + bR₃ with discriminant −3b² ≤ 0; the golden block has discriminant 5, so [B_g, R₃] ≠ 0.
61. [done: `H4Items.rung_operator` — M_φ is the tree's E₈ clock (`H4FoldClock.clock_spec`, `clock_boost`): integer, invertible over ℤ, C² = C + 1, self-adjoint, trace 4; charpoly (x² − x − 1)⁴ read from trace 4 in the docstring] M_φ = φP∥ + φ̄P⊥: M_φ² = M_φ + I, charpoly (x² − x − 1)⁴, maps shell 1 onto shell 2 and preserves E₈.
62. [done: `FrameworkJoins2.t15_eq_t3_mul_t5 … t3_sq_eq_t9_plus_three`, `golden_composites`] T_{2^a3^b5^c} = T_{2^a}T_{3^b}T_{5^c} from T_pT_{p^r} = T_{p^{r+1}} + pT_{p^{r−1}}.
63. [D] Euler–phase energy balance (dissipation of ∫½|v|² + F); Maxwell stress identity ∇^μT^EM_{μν} = F_{νρ}∇_μ(ZF^{μρ}) − ¼F²∇_νZ; Killing currents ∇_μ(T^{μν}k_ν) = 0.
64. [done: `Phi.i64`] Perfect square: B² = 4AC for −½X², X = □σ + λ(∇σ)²; the auxiliary field f = −X.
65. **[the counts: done, `RH.ThesisCh12.Moments.radius_classes`]** The five-shell map [I | φI]: populations 24, 24, 144, 24, 24; the central 144 are the roots with equal parallel and perpendicular norms. [tree: `ElserSloaneShells`, `nb6_is_144`]
66. [done: `SmallItems.face_gram` (𝒞ᵀ𝒞 = I + J), `miller_frame` (Σp_ip_iᵀ = P⊥, Σn_in_iᵀ = 3P⊥)] Miller normals: the A₂ hexagon; the channel map 𝒞ᵀ𝒞 = I + eeᵀ, an isometry on the transverse plane; Σp_ip_iᵀ = P⊥, Σn_in_iᵀ = 3P⊥.
67. **[done and corrected 2027-01-02: the icosahedron is at `3φ²` and `7φ²`, `RH.NightSpace.ShadowStretch`, join 1090]** The cuboctahedron's 12 roots go 6 to each shell under R; the octahedron to 2 + φ, the icosahedron to 7 + 8φ and 11 + 16φ.
68. [done: `Cascade.three_four_five`, over all integer triples, not only primitive ones] (3, 4, 5) is the unique primitive triple with area-doubled = perimeter.
69. [done: `Cascade.inert_primes`] {2, 3, 5} = first inert, second inert, ramified in ℚ(√5); the first four inert primes 2, 3, 7, 13.

## §4.4 The tower

70. [done: `FrameworkJoins2.ladder_grounded` (the tree's Leech, BW16, E8, D4 shells), `Cascade.tower_counts`] Laminated kissing numbers 2, 6, 12, 24, 240, 4320, 196560 (4320 = 240·18, 196560 = 240·819, 819 = 7·9·13).
71. [L] Theta trilogy: r_{A₂}(2n) = 6Σ_{d|n}χ₃(d), r_{D₄}(2n) = 24σ₁(n_odd), r_{E₈}(2n) = 240σ₃(n). [tree?: `E8Theta`, Eisenstein files]
72. [done: `Cascade.tower_counts`] dim SU(n) at n = 3, 7, 11 gives 8, 48, 120; at n + 1 gives 15, 63, 143.

## §4.5 Projection, Wick, Weyl–Ricci, two shells, Boyle–Turok, Fricke

73. [done: `Cascade.h4_exponents`] E₈ and H₄ share h = 30; m ↦ 7m mod 30 sends the H₄ exponents {1, 11, 19, 29} to {7, 17, 13, 23}.
74. [done in part: `H4Items.shell_incidence`, `shell_pairs` (antipodes stay; 60, 1920, 3240, 1920 per shell); R's entries as units and the 56 + 64 types open] Every nonzero entry of R is a unit of ℤ[φ]; both shells have 56 type-1 and 64 type-2 roots; antipodes stay in their shell; inner-product counts 60, 1920, 3240, 1920 per shell.
75. [L] No static ℚ(φ)-linear Hecke-equivariant 15 → 8 → 4 reduction: the irreducible B₂ dimensions over ℚ(φ) are 1, 1, 1, 12. B₇ commutes with B₂ (needs B₇).
76. [done: `H4Items.shell_incidence`, `shell_pairs` (32 and 24 per root; 3840 and 2880, 4 : 3)] Per root: 32 neighbours in its own shell and 24 in the other; 3840 intra and 2880 cross pairs (4/7 and 3/7).
77. [done] No eigenvalue of B₂(167) on |λ| = 2; the orbit-b 4 + 8 as eigenvalue counts (`orbitB_four_eight`); resonance window.
78. [done: `Substrate.wick_magic_gap` (tan²-gap 1/φ, item 107); cos²θ_W = (3 − φ)/5 with it] Wick vs magic: tan²θ_W − tan²θ_magic = φ² − 2 = 1/φ; cos²θ_W = (3 − φ)/5; 1/φ + 1/φ² = 1.
79. [done: `HeckeLadder.weyl_ricci_table`, `ricci_seven_sigma3` (R(5) = 12, R(7) = 34); earlier parts `GoldenCore`] Weyl–Ricci: det(q − M_g²) = q² − 3q + 1 [done]; R(2) = −2, R(3) = 0 [done]; R(5) = 12, R(7) = 34, R(11) = 89 (needs B₅, B₇, B₁₁ at 167); Σ Ricci over 2, 3, 5, 7 = 4.
80. [done in part: `Phi.i80`, `i125`, `i126`] Two-shell states: A_shell = 32I + 24σ_x with eigenvalues 56, 8; the [111] odds (1 + 1/√3)/(1 − 1/√3) = 2 + √3 = cot(π/12); at cos θ = 1/√5 the odds φ²; the dephased entropies in closed form.
81. [D] Reverse relative entropy: dR/dt = −½Σc_ij(f_i − f_j)²/(f_if_j) ≤ 0 for a reversible generator. [tree: `ChargedGas.second_law`: join]
82. [tree, in part: `E8Theta.e8_theta_eq_E4_of_modular` (conditional on modularity), `E8ThetaModular.thetaE8_slash_S`, `_T`; the unconditional join and Θ_{E8³}, Θ_{Λ24} open] Theta at the rungs: Θ_{E₈} = E₄; dim S₄ = dim S₈ = 0; Θ_{E₈³} = E₁₂ + (432000/691)Δ, Θ_Λ₂₄ = E₁₂ − (65520/691)Δ.
83. [D] Satake chemical potentials: cuspidal pair ½ log p ± iθ_p, Eisenstein (log p, 0); Deligne ⇔ equal real parts.
84. [done: `SmallItems.fricke_split` (15 = 13 + 2, the −1 space is the golden pair)] W₁₆₇ convention: 15 = 13 + 2 under U₁₆₇ = a₁₆₇; the W = −1 sector is the golden pair [done in part: `frob_on_golden`].
84b. [done: `Spectrum167.fricke_plus`, `fricke_minus`] Tom 12-31 "two polynomials orbit a and b, the Frobenius Fricke involution": the Fricke W = (4 6)(7 8) is −1 on orbit-a = image of (B − 3)Q_b(B) and +1 on orbit-b ⊕ photon = image of B² + B − 1, so 15 = 2 + 13 is read off the two factors of the characteristic polynomial.
85. [done: `Substrate.btv_nullspace`] The BTV anomaly system has a one-dimensional nullspace with ray (1 : 4 : 0 : 3), giving (12, 48, 0, 36).
86. [done in part: `krein_signature` (8⁺, 7⁻)] Krein: BD = DBᵀ for D = diag(|Aut|/2); D^{−1/2}BD^{1/2} symmetric; sign(B)² = I, tr sign(B) = 1 [after item 31]. [tree: `Exchange167.photon_balance_two`]
87. [done: `SmallItems.energy_by_sector`, `golden_costs` (7, 9, 14, 21 from the golden Hecke table)] H = 3I − B: H𝟏 = 0, Tr H = 41 = 0 + 7 + 34, Tr H² = 161 = 0 + 27 + 134 [golden parts done]; across q = 2, 3, 5, 7 the golden Σ((q + 1) − λ) = 7, 9, 14, 21.
88. [L] The Fricke three-pair lift: U₈ = Π(I − 2n_in_iᵀ) with U₈² = I, det U₈ = −1; the Clifford lift c(n₁)c(n₂)c(n₃) anticommutes with Γ* and squares to −I; Q₈U₈ = −Q₈; WF = FU₈ with rank F = 2.
89. [D] The Dirac exchange: e^{−itH₀} = cos(m_pt)I + sin(m_pt)S with S² = −I; Pr(+ → −) = ((m_s² + m_p²)/E²)sin²(Et); [H₀, S] = 2m_sχ + 2hγ⁰.
90. [L] Phase family 𝒲_θ = cos 2θ W₄ − i sin 2θ S; D_n = mW + ν_nQ with D_n² = (m² + ν_n²)I.
91. [done: `QMatrix.det_complement` (det(3I − C) = 1044, exact LU), `self_energy` (Σ(3)), `resonance_det` (det(3I − B − qQ) = 36q²(29q² − 165), by `det_fromBlocks₂₂`), `schur_blocks` (K₊, K₋), `schur_mechanism`] Schur at z = 3: K₊ = (33/29)[[1, −1], [−1, 1]], K₋ = [[3, 1], [1, 4]], det(3I − C) = 1044, det(3I − B − qQ) = 36q²(29q² − 165) (needs Q).
92. [done: `Substrate.golden_chemical_factor`] Golden chemical factor det(I − uB_g + 2u²I) = 1 + u + 3u² + 2u³ + 4u⁴.

## §4.6 The arrow, defects, Ricci flow, Hecke profile

93. [done in part: `Substrate.colour_hop`, `imbalance_energy`] Colour hop P_color = ½(J − I) = P₁₁₁ − ½Q₁₁₁: eigenvalue 1 once, −1/2 twice; (1/6)Σ(e_j − e_i)(e_j − e_i)ᵀ = Q₁₁₁; imbalance energy ½Σ(r − g)²; hexagon energies 0, 1, 1, 3, 3, 4.
94. [L] r_{A₂}(2p) = 6(1 + χ₃(p)) at every prime.
95. **[done for every wave above `2√q`, 2027-01-02: `RH.NightSpace.TreeDefect.whole_tree`, join 1099]** Trapping threshold on the (q + 1)-regular tree: an attractive defect V binds iff V > (q − 1)/√q.
96. [done: `SmallClosures.braid_full_twist`, `full_twist_central`, `full_twist_ne_one` (image −I in SL₂(ℤ), `full_twist_to_SL2`), `lcm_429`] Braid: (σ₁σ₂)³ = (σ₁σ₂σ₁)² is central and nontrivial in B₃; lcm(3, 143) = 429.
97. [done in part: `Phi.i97`, `i97_flip`] Mode gas: Z_p(1/x) − H = Tr[x(xI − B)⁻¹] − H = Σuλ/(1 − uλ) = Tr[B(βI − B)⁻¹] at β = 1/u; the photon pole at u = 1/3; x_q(s) = q^s + q^{1−s} gives u = 1/(q + 1) at s = 1 and 2√q at s = ½.
98. [L] Ollivier curvature on 3-regular graphs lies in (1/3)ℤ with |κ| ≤ 2/3; Theorem C: the exact values on the 19 edges of B₂(167).
99. [done: `Spectrum167.stationary`] Stationary measure of B/3: π ∝ 1/w = (3, 6, …, 6, 2, 6, 6, 6)/83; conductances symmetric.
100. [done: `FlowLemmas.lemmaA`, `lemmaA_const`, `lemmaB`, `theoremP_loop`, `theoremP_edge`] Lemma A (fixed points of the normalized flow are constant-curvature weightings); Lemma B (log w_e/w_f changes by Σ log((1 − δκ_e)/(1 − δκ_f))); Lemma L (a loop-free leaf's bridge has κ = μ_u(u)); Theorem P (κ̄_w < 0 throughout ⇒ every self-loop decays and every loop-free leaf is shed).
101. [done: `Spectrum167.core_charpoly`, `core_det`, `GoldenCore.core_trace`] Surgery data: core {1, …, 10, 13, 14} has trace 1, det 21, no triangles, charpoly (T² + T − 1)Q₁₀; shed trace 3 [done]; golden vectors zero at 14; the starting means −3/20, −5/18, −26/99, −13/42.
102. [L] Proposition D: the automorphism group of the 2-isogeny graph at 167 has order 2.
103. [done: `Spectrum167.miller_independent`, `miller_edges`; the one in-plane entry is the loop at 14] The Miller colouring of the core: P0 {1, 4, 7, 10}, P1 {2, 3, 5, 13}, P2 {6, 8, 9, 14} are independent sets with inter-plane edge counts 6, 5, 5.
104. [done: `Cascade.fricke_fixed` and `fricke_fixed_hurwitz`: tr W_p = H(4p)/2 at all seven levels; the T₂-on-W polynomials left] Tr W_p as class numbers: 3, 2, 6, 11, 5, 13, 7 at 23, 67, 107, 167, 197, 263, 349; T₂ on W = −1 is T² + 3T + 1 at 67 and T² + T − 1 at 107 and 167.
105. [L] (2/3)/λ₁ ≤ 6 + 4√2 from |κ| ≤ 2/3 and the Ramanujan gap.

## The φ identities, one per item (Tom 12-31: "all the phi identities as well, we need these weird ones to prove Langlands and the physics"; "again you have a habit of flattening things")

Each item: the identity, where the chapter has it, and what it is used for there. φ = (1 + √5)/2, ψ = (1 − √5)/2 = −1/φ.

106. [done: `Substrate.phi_add_inv`] φ + 1/φ = √5. §4.1.2: the golden extremality ratio r₊/a = 1/(φ + 1/φ) = 1/√5, which selects d = 8.
107. [done: `Substrate.wick_magic_gap`] φ² − 2 = 1/φ. §4.5.2c: the tan²-gap between the Wick angle (tan θ_W = φ) and the magic angle (tan² = q = 2) is the golden eigenvalue 1/φ.
108. [done: `Substrate.golden_partition`] 1/φ + 1/φ² = 1. §4.5.2c: the golden fold divides the unit Hecke step EM → YM (tan² 2 → 3) into 1/φ (EM → Wick) and 1/φ² (Wick → YM).
109. [done: `Substrate.norm_q_sub_phi_sq`] (q − φ²)(q − ψ²) = q² − 3q + 1 = (q − 2)² + (q − 2) − 1. §4.5.2c: the norm of each force's gap from the fold is the orbit-a polynomial at T = q − 2, giving −1, 1, 11, 29, 89 at q = 2, 3, 5, 7, 11 (the Weyl part of R(q)).
110. [done: `Phi.i110`] cos²θ_W = 1/(1 + φ²) = (3 − φ)/5, from (1 + φ²)(3 − φ) = 5. §4.5.2c: the Wick angle's cosine is the Galois conjugate of the coplanar count over that count.
111. [L] θ_W − θ_magic = arctan φ − arctan √2 ≈ 3.55°, with tan²-gap 1/φ (item 107). §4.5.2c, the angular form of the crystallographic restriction.
112. [done: `Phi.i112`] |x∥|² = 1 ∓ 1/√5 on the two shells (normalised): sum 2, product 4/5, ratio (1 + 1/√5)/(1 − 1/√5) = φ². §4.1.4c and §4.1.9: the golden operator's two shells; the product 4/5 is constant on all 240 roots.
113. [done: `Phi.i113`] The raw shells 4 and 4φ² = 6 + 2√5, ratio φ² = φ + 1. §4.5.2b: Elser–Sloane's R sends the 240 roots to these two norms.
114. [done: `Phi.i114`] 4φ² − 4 = 4φ. §4.5.2c: the Newman–Janis shift between the shells is σ₁·φ.
115. [done: `Phi.i115`] (5 + √5)(5 − √5) = 20 and 20 · (4/5) = 16. §4.1.9: the mirror kernel ‖R∥r‖²‖R⊥r‖² = 16 on every root.
116. [done: `Phi.i116`] (6 + 2√5)(6 − 2√5) = 16. §4.5.6 point 5: the field norm of the golden shell's momentum is σ₁² = 16 (receipts 51–53).
117. [done: `Phi.i117`] The trace of the field norm: (6 + 2√5) + (6 − 2√5) = 12 and 4 + 4 = 8. Rewrite of §4.5.6: the Galois trace distinguishes the shells where the norm does not.
118. [done: `Phi.i118`] N(a + bφ) = a² + ab − b² with N(2) = 4, N(2 + φ) = 5, N(3 + 2φ) = 11. §4.5.2c: the inflation norms σ₁, S, β₀.
119. [done: `Phi.i119`] The nonzero entries of R are units: N(±1) = 1, N(φ) = −1, N(1/φ) = −1, N(φ²) = 1. §4.5.2b: "the entries are units of ℤ[φ]".
120. [done: `SmallItems.golden_elements` (the ten elements ±φ^{±1}, ±φ^{±2}, ±√5), with item 21] The elements of ℤ[φ] whose two conjugates both lie in [−2√2, 2√2] and which generate ℚ(√5) are exactly ±φ^{±1}, ±φ^{±2}, ±√5. Seam (xiv): the four shapes of the weight-2 Hecke field ℚ(√5), x² + x − 1, x² − x − 1, x² + 3x + 1, x² − 5, forced by Deligne.
121. [L] The a₅ pairs on the golden lines: 23 {2φ − 2, −2φ}, 67 {3 − 2φ, 1 + 2φ}, 107 {−φ − 1, φ − 2}, 167 {−1, −1}. §4.1.3b: T₅ = −I on the golden sector only at 167 (needs B₅ at the four levels).
122. [done: `Cascade.golden_T2_T3`] On the golden plane at 167: T₃ = −1 − T₂, so T₂ + T₃ = −1 and T₂T₃ = −T₂ − T₂² = −1 = T₅. Seam and §4.5.2c: a₃ is the Galois conjugate of a₂, and the Ricci part at q = 3 is −1.
123. [done: `HeckeLadder.golden_hecke_table` on the tree's `B3_167`, `brandt167q5 … q97` (with `ThesisCh7.GoldenAngles` at 3, 5, 7), `golden_norm`] The golden newform's a_q at 167: a₂ = −φ (or 1/φ), a₃ = 1/φ (or −φ), a₅ = −1, a₇ = −√5φ, a₁₁ = 0, a₁₃ = −√5/φ, with norms −1, −1, 1, 5, 0, 5. §4.5.2c: the Ricci parts of R(q) (needs B₅, B₇, B₁₁, B₁₃ at 167).
124. [done: `HeckeLadder.golden_hecke_table` (47: a = 7, b = 0; 19: a = 2, b = 4)] a₄₇ = 7 at 167, norm 49; a₁₉ = 2√5, norm −20. §4.5.2c and the fence-post list of §4.7.1.
125. [done: `Phi.i125`] cot(θ/2) = φ at cos θ = 1/√5: odds p₀/p₁ = φ², p₀p₁ = 1/5, sin²θ = 4/5, bias 2 log φ. §4.5.2d: the cell's extremality direction is the golden Bloch direction and its Gibbs bias is the height rung 2 log φ.
126. [done: `Phi.i126`] cot(θ/2) = 2 cos(π/n) gives Beraha odds 4cos²(π/n): n = 12 at the magic angle (odds 2 + √3), n = 5 at the golden direction (odds φ²). §4.5.2d.
127. [done: `SmallClosures.binary_entropy_split`, `entropy_111`, `entropy_golden`] The dephased entropies in closed form: S_[111] = ½ log 6 − (1/(2√3)) log(2 + √3), S_golden = ½ log 5 − (1/√5) log φ. §4.5.2d.
128. [done: `Phi.i128`] The jitterbug contact switch at t² + t − 1 = 0, t = 1/φ [done: `contact_switch`]; the twist cos²θ(φ) = cos²θ(1/φ) = (7 + 3√5)/16 [done at φ: `twist_at_phi`]; cos²θ₀(1/φ) = 5/8. §4.3.2.
129. **[done and corrected 2027-01-02: `3φ²` and `7φ²`, `only_cuboctahedron`, join 1090]** The icosahedron's projected norms 7 + 8φ and 11 + 16φ; the octahedron's 2 + φ. §4.3.3c: the cuboctahedron alone touches both shells.
130. [done: with 61, `H4Items.rung_operator` (inner shell to outer: physical ×φ, internal ×ψ)] M_φ = φP∥ + ψP⊥: M_φ² = M_φ + I and charpoly(−M_φ) = (x² + x − 1)⁴; it maps the inner shell onto the outer. §4.5.2c, the icosian rung operator (needs R in Lean).
131. [tree: `Dec30/TwinLink/CoxeterThirty`, `Nov01/E8Arithmetic.goldE8_eq_vendored`] M = C⁶ + C⁻⁶ on E₈ has eigenvalues 2cos(2π/5) = 1/φ and 2cos(4π/5) = −φ. §4.1.4c.
132. [done: `Cascade.folded_coxeter` against Mathlib's `cyclotomic 30`] The folded Coxeter factors q₊ = x⁴ − φ⁻¹(x³ + x² + x) + 1, q₋ = x⁴ + φ(x³ + x² + x) + 1 with q₊q₋ = Φ₃₀. §4.1.9.
133. [done: `SmallClosures.golden_frobenius` (trace −1, X² + X + 2, discriminant −7, norm 2, the quartic)] The golden block's Hashimoto quadratics: X² + X + 2 (trace −1 against q = 2), discriminant −7; the two-mode local determinant 1 + u + 3u² + 2u³ + 4u⁴ [done: `golden_chemical_factor`]. Seam receipt 87 and §4.7.3.
134. [done: `GoldenCore.golden_energy_two`, `golden_energy_four` (7, 27)] The golden pair's energies: (3 − 1/φ) + (3 + φ) = 7 and (3 − 1/φ)² + (3 + φ)² = 27 [done: `GoldenCore`]. §4.5.6 point 5.
135. [done: `Cascade.norm_sum_27`, `norm_sum_ward`, `goldBlock_golden`] T₄ = −1 − B on the golden plane, and (3 − M)² + (4 + M)² = 27 for M² + M − 1 = 0, against the Ward-correct (3 − M)² + (8 + M)² = 75 + 8M. §4.1.8b.
136. [done: `Phi.i136`] F₁₂ = 144 = 12², the only nontrivial Fibonacci square n² = F_n (tree: `fib_squares_upto_vendored`); L₈ = φ⁸ + ψ⁸ = 47. §4.3.3 (shells 24 = 2·12, 144) and the thermal depth 47.
137. [done: `Cascade.fibonacci_hopping`] The Fibonacci hopping T = [[0, 1], [1, 1]] has eigenvalues φ and −1/φ; T = −M_g. §4.5.7 (the induced hopping on the active cells).
138. [done: `SmallClosures.exchange_ratio` (t = π/(2|λ|) on λ = φ, −1/φ)] The two exchange times in the Fricke Dirac model have ratio φ² (from the two channels λ = φ, −1/φ). §4.5.7.
139. [L] The ergosurface split at A = φ^{−1/2}: T_S = 4π/φ and δ = 2π/φ², closing by 1/φ + 1/φ² = 1. §4.1.5 (registered candidate).
140. [done: `Phi.i140`] SU(2)₃ quantum dimensions 1, φ, φ, 1 (φ = 2cos(π/5)); Fibonacci fusion ε × ε = 1 + ε; D² = 1 + φ² = φ√5. §4.1.4d.
141. [done: `Phi.i141`] The Pentagon: 2cos(72°) = 1/φ, 2cos(144°) = −φ; the pentagon-hexagon mismatch 72° − 60° = 12° and 360°/12° = 30 = h(E₈). §4.3.7.
142. [done: `Cascade.log2_167_convergents`] log₂ 167 has continued-fraction convergent denominators 2, 3, 5, 8, 13 (Fibonacci). §4.3.7 (the vacuum prime is maximally non-commensurate with the octave).
143. [done: `SmallItems.cube_root_phi_not_lehmer` (joins `LehmerMahler.lehmerNumber_bounds`, λ₀ = Mahler measure of E₁₀'s Coxeter element)] The Salem number λ₀ = 1.17628… has degree 10, while φ^{1/3} satisfies x⁶ − x³ − 1 = 0; so they differ. Rewrite of §4.5.4 (a negative identity, kept).
144. [done: `Phi.i144`] α_G = (25/27)φ^{−214} with 214 = 2·107; 25/27 = (25/21)(21/27). §4.1.9 and §4.6.6 (the height law h₁φ^{2n} + h₂φ^{−2n}).

## Missed on the first pass (found checking the section notes against this list, 12-31)

145. [done: `Network167b.fricke_traces`, `fricke_sums`, new certificate `c349` with `c349_good`; VERY IMPORTANT (Tom)] With the tree's Frobenius convention the sums are **28 on +1 and −14 on −1, total 14**; the chapter prints 42 and −28 with the same total, and the chapter's 42 is Σ tr(T₂W) itself (`fricke_sums`: 2 + 7 + 3 + 6 + 5 + 6 + 13 = 42) and its −28 is Σ(tr T₂ − tr(T₂W)) = 14 − 42, the −1 sum without the ½; both readings give 14. §4.1.3b: the seven-prime sums of tr T₂ on the two Fricke signs: Σ_{p ∈ {23, 67, 107, 167, 197, 263, 349}} tr(T₂|W=+1) = 42 and tr(T₂|W=−1) = −28, total 14 (needs B₂ at the seven levels; the tree has certificates c23 … c293, check for 349).
146. [done: `Network167b.golden_eigenvectors`, `golden_vector_entries`; VERY IMPORTANT] Seam (xi): the golden eigenvectors exactly, v_{1/φ} = (0, 0, 0, 0, 1, 0, −1, −1/φ, 1/φ, 0, …, 0) and v_{−φ} = (0, 0, 0, 0, 1, 0, −1, φ, −φ, 0, …, 0) over ℚ(√5), Galois conjugates; the ±φ entries sit on cells 7, 8, the ends of the triangle edge the flow kills (tree: `GoldenPlane.brandt_wave`, `wave`: join).
147. [L] Seam (xviii): the weight-3/2 Kohnen form of the golden sector vanishes at every discriminant inert at 167 (Kohnen's sign condition with w₁₆₇ = +1) (cited theorem; check the tree's GKZ and Kohnen files).
148. [done: `QMatrix.exit_amplitude` (Π_out H𝟏 = Π_out H²𝟏 = 0, Π_out H³𝟏 = −2(ω₁²u + ω₂²v), u = e₃ + e₅, v = e₁₃, no ω₁ω₂; over any commutative ring)] §4.1.8: the exit amplitude Π_out e^{−z[(3I − B) − ω₁Q₁ − ω₂Q₂]}𝟏 = (z³/3)(ω₁²u + ω₂²v) + O(z⁴) on the cells {3, 5} and {13}, with no ω₁ω₂ term (needs Q₁, Q₂ from receipts 173–180).
149. [done: `Network167b.channel_stress`, positive and Fricke-invariant; VERY IMPORTANT] §4.5.2b: the q = 7 channel stress T_ch = CCᵀ with C = (a b)/3, a = e₂ + e₅ + e₁₀ + e₁₃ + e₁₄, b = e₁ + e₃ + e₁₃ + e₁₄: rank 2, trace 1, diagonal (1/9)(0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 2), WT_chWᵀ = T_ch.
150. [L] §4.5.2b: the B₇ ↔ D₄ intertwiner space is one-dimensional with rank-one witnesses; their only common characteristic factor is T − 8 (needs B₇).
151. [done in part: `Phi.i151` (the norm)] §4.1.8b: the digit vector c* = (1, −2, 16, −8, −97, 113, 35, −26) has norm 24404; the derivative moments g′(1) = 243, g′(−1) = −625.
152. [done: `Network167b.colour_chain`: stationary (11, 11, 10)/32, eigenvalues 1, −6/11, −5/11, so the gap is 16/11 and the mixing time 11/16, exactly the chapter's 1.455 and 0.6875; VERY IMPORTANT] §4.6.8: the colour Markov chain on the three Miller planes, T_ij = (edges i ↔ j)/(edges out of i) from the counts 6, 5, 5: its stationary law (11, 11, 10)/32 and its spectral gap.
153. [done: `Phi.i153`] §4.3.3: the Kerr–Newman discriminant Δ_KN(r) = r² − 2Mr + a² + Q² = (r − M)² − Ξ, Ξ = M² − a² − Q², roots M ± √Ξ.
154. [done: `Network167b.eigenvalue_bound`; VERY IMPORTANT] §4.5.6 (Ward, Gershgorin): every eigenvalue of B₂(167) lies in [−3, 3], 3 the only one at the edge; now provable from `charpoly_roots` and the placed roots (the extremes λ₂ ∈ (5/2, 3) and λ_min ∈ (−3, −5/2)).
155. [done: `Leftovers.photon_core_weight`] §4.6.6: the photon's ℓ² weight on the core is 12/15 = 4/5.
156. [done: `Leftovers.core_degrees`, `core_top_root` (a root in (2.9005, 2.9006)); that it is the largest root open] §4.6.7: the core's Perron eigenvalue 2.900519… (it lies in an interval cut by Q₁₀ sign changes) and the core is not regular (degrees 2 and 3).
157. [done: `Leftovers.loop_support`, `asymmetry_support`] Seam (x)/§4.1.7: the loop vertices {0, 12, 14} with diagonal (1, 2, 1) are not the enhanced-automorphism vertices {0, 11} (orders 4, 6); the antisymmetric support of B − Bᵀ is {0, 1, 2, 11}.

## [out]

The 1 + 2 + 4 + 8 = 15 cascade shells and "4 super-flip modes = 4 Bekenstein bits"; Salem λ₀ ≈ φ^{1/3}; the QED denominator rule from log₂3; α as an RH certificate; "the resolvent bands by p mod 12" (the saved scan refutes the bands); "15 = cascade fold count"; the Higgs-saddle, Bekenstein, colour-charge, gravity and force readings of the counts; the Ecker–Grumiller, Chronon and Ledner convergences; the orbit-radius squares 16, 49 (OB-02, OB-03 refute them).

## Joins to Tom's thesis Lean (12-31, Tom: "why are we doing certs vs. joining in lean")

The chapter's own Lean is `intake/raw/thesis_lean_framework/Framework` (239 files, not built here; `by sage` is `sorry`, `native_decide` is not standard). Found so far, to port under his names with proofs from the tree:
- `Brandt/CrossLevelAtkinLehner.alTable_traces` ([11, 5, 13, 7]) ↔ `Cascade.fricke_fixed`.
- `Brandt/FourLevelPackage.classNumber`, `classNumber_vacuum_eq_H_167`, `classNumber_electron_eq_H_197` ↔ `Cascade.class_numbers`, `fricke_fixed_hurwitz`.
- `Brandt/BrandtDet197.det_B197_breached` (156, by LU and `native_decide`) ↔ `Signatures.dets`.
- `Brandt/LevelSignatureTower` (`class_number_chord` 11 + 10 + 13 + 14 = 48, by sage).
- `Brandt/HeckeMultiplicativity167` (`t15_eq_t3_mul_t5`, `t14_eq_t2_mul_t7`, `t21_eq_t3_mul_t7`, `t35_eq_t5_mul_t7`, `t2_sq_eq_t4_plus_two`, `t3_sq_eq_t9_plus_three`, by `native_decide`) ↔ item 62.
- `Brandt/WalkCountsToDeterminant` (`det167_from_walkCounts`, `trace167_from_walkCounts`) ↔ `Spectrum167.det_B`, `Cascade.rung_walks`.
- `Substrate/Ch4/{BPTOrbits, CollectiveClosure, FCCPythagoras, GoldenExtremality, TowerMcKay}` (63 theorems, none `by sage`): read whole and map item by item next.

### Ported and joined (`Vendor/Whole/Dec31/ThesisCh4/FrameworkJoins.lean`, standard axioms)
- `Bedrock/Constants`: the walk counts are now `σ k := tr B167^k` (`σ_values`), `NB₆` from `nb6_is_144`; every framework integer has a tree source: `n_c_photon`, `H_167_cert`/`H_197_cert` (good certificates), `β₀_fricke` (Fricke-fixed cells = h(−167)), `N_plus_fricke`, `S_golden` (with `golden_extremality_iff`), `roots_E8_card` (`e8RootsDbl_card`), `h_E8_order` (`coxE8_orderOf_vendored`), `L₈_lucas`, `Z_A_mul_Z_B_trace` (`b3_167_sq_trace`); all 21 cross-identities proved (there `by sage`).
- `Substrate/Ch4/*` (63 theorems, there `native_decide`): all under his names; joins `golden_unique_real` (item 1), `area_doubled_unique` (item 68, his "unique" proved), `class_chord_48` (item 49).
- `Brandt/CrossLevelAtkinLehner`: `alTable_from_fricke` — his table is the Fricke data of `c167, c197, c263, c349` (items 17, 104, 145).
- `Brandt/LevelSignatureTower`: `orbit_a_chord`, `orbit_b_chord`, `genus_chord` from the table; `class_number_chord`, `muon_class_number_is_vacuum_AL` (there `by sage`) from the class numbers.
- `Brandt/FourLevelPackage` (tree copy `Framework.FrameworkLevel`): `classNumber_cert` — each class number is the dimension of a good certificate.

### Ported and joined, second set (`FrameworkJoins2.lean`, standard axioms)
- `Brandt/HeckeMultiplicativity167` (item 62): his `B4_167 … B35_167`; `T₁₅ = T₃T₅`, `T₁₄ = T₂T₇`, `T₂₁ = T₃T₇`, `T₃₅ = T₅T₇`, `T₂² = T₄ + 2`, `T₃² = T₉ + 3`, commutation, regularity; `hecke_same` (his `B5_167`, `B7_167` are the tree's `ThesisCh7` and `brandt167q5`, `q7`); `golden_composites` (`a₁₅ = a₃a₅`, `a₄ = a₂² − 2`, `a₉ = a₃² − 3`, `a₁₄ = a₂a₇` on the golden plane).
- `Cascade/LaminatedLadder`, `LeechKissing` (item 70): `ladder_grounded` — 196560, 4320, 240, 24 are the tree's Leech, Barnes–Wall, E₈, D₄ minimal shells.
- `Substrate/E8CoxeterExponents`, `Cascade/E8H4GoldenFold` (item 73): `exponents_are_units`, `exponents_coxeter` (charpoly `Φ₃₀`, order 30), the `7m` fold.
- `Substrate/LucasFibonacciFramework` (φ identities): `fib_eq` (his `fib` = `Nat.fib`), `lucas_eq` (= the tree's `lucas`), `lucas_5_class_number` (`L₅ = 11 = h(−167)`).
- `Substrate/FCCCuboctahedron` (item 53): `cubocta_grounded` — 12 vertices, 24 edges, 8 triangles counted on the FCC shell `|v|² = 2`.
- `Substrate/KerrExtremalityGolden`: `golden_only_at_d8_real`.

### Next to map
`Substrate/JitterbugTwist` (54; his `6/7` is the Fibonacci approximation `89/55` of the exact `(φ + 1)/(8(2 − φ))`, to check against §4.3), `PlaquetteCount` (50, 51), `TetrahedralCompression` (52), `KerrOrbitStructure` (§4.1.5), `TightFrameLorentz` (33, 41), `InvolutionInteraction` (§4.5.7), `Cascade/ElserSloaneShells` (65, needs the H₄ projection `R`), `Brandt/WalkCountsToDeterminant` (join `Nov15/NewtonBridge.elemList_getLast_vendored`), `Brandt/BrandtDet197`.
