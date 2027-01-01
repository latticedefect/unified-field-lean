# Thesis chapter 7 (September text, `df9e46f0c`) into Lean: every exact statement, derivation and piece of physics logic, section by section

Tom, 2026-12-31: chapter 7 mined the way chapters 4, 5 and 6 were ("the agent who read it does it"; "why are we doing certs vs. joining in lean"; "not by name by related field concept").
Source: `thesis_final/07_mass_spectrum/chapter.md` at `new-physics@df9e46f0c` (5,122 lines, 409 kB, read whole; private). Saved at `docs/thesis_ch7_mass_spectrum_september_2026-09-25.md`, in `.git/info/exclude`.
Tom's Lean for it: `intake/raw/thesis_lean_framework/Framework/Brandt/{MassBackbones, HadronBackboneGaps, HadronSpectrum, LeptonPhiDepth, LeptonBanachClosedForm, LeptonDegreeLadder, LeptonG2ForcedDegree, DiracResonance, PMNSAngle, WeakMixingAngles, ElectroweakBosons, QuarkSector, MonsterFirstIrrep, ...}`.
The tree's earlier chapter-7 work: `Vendor/Whole/Dec30/ThesisCh7/` (12-30, from the November "Astra" text: `QuarkDynkin`, `GoldenAngles`, `PairInterference`, `HiggsDepth`, `QuarkStaircase`, `TopPair`).

**Speculative.** Every mass ratio, PDG match, ppm figure and α reading of this chapter is speculative (Tom 2026-12-29 on α work); they are [out] here. What is built is the exact arithmetic and algebra the chapter stands on.

Marks: **[done]** built in `Vendor/Whole/Dec31/ThesisCh7/` with standard axioms, ported there under Tom's name, or joined to the tree's theorem by name (the found-table says which; joins record §700) · **[L]** an exact statement to prove · **[D]** a derivation (an argument with steps) to prove · **[out]** identification, numerical only, or withdrawn by the chapter itself, so no Lean · **[fix]** the chapter is wrong here; the corrected statement is given.
After each item: **tree:** the built Lean that proves it (joined), **Tom:** his statement where it is not the tree's, **missing** if in neither.

## Status (12-31)

Of 293 items: **191 done** (built in `Vendor/Whole/Dec31/ThesisCh7/`, ported under Tom's names, or joined by name; 266
`#print axioms`, all standard, build of `Vendor.Whole.Dec31.ThesisCh7.Axioms` passed; joins §700, §714), **17 corrections to the chapter**
(most built as theorems), about **25 [L]/[D] still missing** (the found-table's "missing" and "in part" rows), the rest [out].

Second pass (12-31, Tom: "work on those please"): built 41 (a fix), 65, 72, 108, 124, 137, 138, 146, 150, 214, 228 and 276
(fixes), 57 in part. Still missing: Kohnen's `g₆` (71; needs the ternary Gross lattices of the maximal orders of
`B(167, ∞)`), the kernel of `B₃ → PSL₂(ℤ)` (57; needs the presentation `ℤ/2 ∗ ℤ/3`), the flip-orbit regrouping and the
Hartnoll–Yang expansion (130, 141), the era-cylinder limit (142), the `log`/`1/q` forms of the g-2 stationarity (175),
`σ₂^(b) = 38` (55), `tW(t) = −1/167` (245).

Third pass (12-31, Tom: "okay let keep going on 7"): built 55, 130 (the counts), 141, 142, 175, 212, 245 (`Remaining.lean`).
Left: Kohnen's `g₆` (71) and the kernel of `B₃ → PSL₂(ℤ)` (57, needs `PSL₂(ℤ) = ℤ/2 ∗ ℤ/3`); in part: 95 (the norms are built,
`det(I − B − B²)` itself is not), 139 (per mode only).

Fourth pass (12-31, Tom: "do the open items"): built 57 (`BraidKernel`: `B₃/Z ≅ PSL₂(ℤ)` by normal form and ping-pong) and 95
(`GoldenDet`: `det(I − B − B²) = (−1)ᴴ(s² − rs − r²)`, the chapter's `−319, 142351, 7684864`). Left: Kohnen's `g₆` (71).

Fifth pass (2027-01-01, Tom: "Build it"): 71 (`Kohnen.lean`) on Tom's own g₆ (receipt 110f) and `RH.GrossLattice`: the table in ℤ[φ] to n = 1000, T(p²) for p = 3…13, the plus space and Kohnen's sign condition by kernel; a correction: c(67) = −φ², not φ². g₆ is not Gross's ternary sum Σᵢ vᵢθᵢ/wᵢ, which vanishes on root-number −1 forms (Sage check 2027-01-01); it is the Gross–Kohnen–Zagier form. (H167) (`H167.h167`, Tom's receipt 362): the golden block of B(167) (`golden_hecke_table`), its endpoint W = −1 (`frob_minus_space_vendored`) and g₆'s T(q²) carry the same coefficients for q = 3…13 (join 764).

Sixth pass (2027-01-01, Tom: "do all four"): 139 (`Closing.ihara_167`: det(I − uB₂(167)) = (1 + 2t²)^{−15}(1 − t)(1 − 2t)·t¹⁴((x² + x − 1)q_b)(x)), the fixes 203, 246, 264, receipt 359's Heegner rows (`heegner_rows`, `heegner_values`), and `GoldenSurface.kohnen` retyped to ℤ[φ] with `kohnen_table`, `kohnen_values`. Nothing of the chapter's [L]/[fix] items is left. Then (Tom: "Fix and add it"): Gross–Kohnen–Zagier as `Surface.gkz`, with the contradictory `heegner_multiplier` removed (join 793).

## §7.0 The question

1. [out] The master equation m/m_anchor = backbone + Σ_{k=1}^8 c_k/base^k, base 240 for particles, 12 for the Higgs, anchor m_e (hadrons) or m_p (bosons); m_e the one measured input. Speculative mass reading.
2. [done] [L] The digits solve A c = rhs with the chapter-6 matrix, det A = −768 = −|Φ(F₄)|·σ₁² = −48·16.
3. [out] The chapter's six-stage plan (items below).

## §7.1 The master equation and the engine

4. [out] Running coupling vs bound state: α carries a resolvent term, bound states do not. Reading.
5. [done] [L] Proton backbone 1836 = σ₃·Q_b′(1) = 34·54.
6. [done] [L] Pion backbone 273 = σ₄ − S = 278 − 5.
7. [done] [L] Neutron backbone 1839 = σ₃Q_b′(1) + e₁ = 1836 + 3.
8. [done] [L] Constraint values g_α(1) = 32 = 2^S, g_p(1) = 40 = rank(E₈)·S.
9. [out] α through the bound-state formula gives 137.004, 232 ppm off; "the engine diagnoses a running coupling". Numerical.

## §7.2.1 The five backbones

10. [done] [L] σ₂ = Tr B² = 50, σ₃ = 34, σ₄ = 278 for B = B₂(167).
11. [done] [L] charpoly B₂(167) = (T − 3)(T² + T − 1)Q_b(T), deg Q_b = 12, Q_b′(1) = 54.
12. [done] [L] N_B6 = 144 by f_k = Bf_{k−1} − 2f_{k−2}.
13. [done] [L] Z backbone 97 = σ₂ + L₈ = 50 + 47; L₈ = 47.
14. [done] [L] Higgs backbone 133 = N_B6 − β₀ = 144 − 11.
15. [out] The five PDG matches to 0.001 ppm (pion 139.57039, proton 938.27208816, neutron 939.56542052, Z 91187.6, Higgs 125250 MeV). Speculative.

## §7.2.2 The readings

16. [out] Pion as a 1D confined string, σ₄ counting four-step returns, S = 5 coplanar free modes removed. Reading.
17. [done] [L] Q_b′(1) = σ₁ + σ₂ = 4 + 50 = 54.
18. [done] [L] 54 = 2·27 with 27 = dim J₃(𝕆) = |det B₂(167)|.
19. [out] The 105-prime scan: Q_b′(1) = 54 only at 167 (fails at 197, 263, 349). Sage scan.
20. [out] 34·54 is the only walk-count product within ±50 of the measured ratio; next 38·47 = 1786. Numerical.
21. [out] Neutron − proton = one Eisenstein quantum e₁ = 3 ("isospin shift"). Reading.
22. [done] [L] The Lucas numbers are the trace powers of the orbit-a eigenvalues {1/φ, −φ}: (1/φ)^k + (−φ)^k = (−1)^k L_k; L₈ = 47.
23. [done] [L] 196883 = 47·59·71.
24. [done] [L] The Higgs–α cavity pairing 144 − 7 = 137, 144 − 11 = 133 (Tom's `higgs_alpha_cavity_pairing`).
25. [out] 133 = dim E₇ = dim conf(J₃(𝕆)); "level-167-exclusive". Identification.

## §7.2.3 The 0.000 ppm match

26. [out] Tree-level deviations (pion 485 ppm, proton 83 ppm) closed by the digits. Numerical.
27. [done] [L] g_n(1) = dim E₈ − Z_A Z_B = 248 − 72 = 176; the digit difference c_n − c_p = A⁻¹(rhs_n − rhs_p) = [−113, 105, −18, 27, −134, 13, 235, 21], sum 136 = 8·17.

## §7.2.4 The backbone selection rule

28. [out] The dimension ↔ walk order table (0D α at k = 6, 1D meson k = 4, 2D baryon k = 3, bulk boson k = 2, lattice Higgs). Identification.
29. [done] [L] σ₁σ₃ + 1 = 4·34 + 1 = 137. [out]: "the only walk-count product plus one that is prime in [100, 200]" (Sage).
30. [done] [L] N_B6 = 144 = (1/|Φ(E₈)|) Σ_{α,β} (α·β)⁴.
31. [out] Forward: 2 f_RR(14) = 144 at k = 14 = dim G₂ (chapter 10); σ_k generic under Erdős–Kac (chapter 13).

## §7.2.5 Inter-particle sum rules

32. [done] [L] The four class numbers of the framework levels sum to 48 = |Φ(F₄)|; muon class number = N₊ = 13; tau orbit-b dimension = H(197) = 17 (from chapter 5 §5.4).
33. [done] [L] g(1) sums: 32 + (−32) = 0 (α + Λ); 40 + 176 = 216 = 6³ (p + n); 143 + 1 = 144 = 12² = F₁₂ (Z + H); −4 + 248 = 244 = 248 − σ₁ (π + K).
34. [out] Jacquet–Langlands as "the deepest reason"; 12 of 66 pairs (18%) hit; vocabulary density. Identification and statistics.

## §7.2.6 The exceptional-algebra chain

35. [done] [L] Generalized pentagonal numbers GP(k) = k(3k − 1)/2: 7 = GP(−2), 12 = GP(3), 15 = GP(−3), 22 = GP(4), 57 = GP(−6); they are the exponents of Euler's ∏(1 − xⁿ) = Σ(−1)^k x^{GP(k)}.
36. [done] [L] genus X₀(167) = 14 = dim G₂.
37. [done] [L] Re g_α(i) = −(52 − 7) = −45 (the α digits, on x = i).
38. [out] The chain table (E₆ in the Z's odd digit sum 78, E₇ in the kaon's Im g(i), g_K(1) = 248) as exceptional algebras in particles. Identification.
39. [out] G₂ = Der 𝕆, F₄ = Der J₃(𝕆), E₆ = str₀ J₃(𝕆) (built in chapter 8).
40. [done] [L] |det B₂(167)| = 27.
41. [done] [L] N_B6 − β₀ at 197, 263, 349 is 99, 85, 121.
42. [done] [L] D₄(167) = 240 = |Φ(E₈)|, D₄ + rank E₈ = 248.
43. [out] The 104-prime scans (|det| = 27 at {71, 113, 167}, N_B6 − 11 = 133 at {167, 431}); the E₇ 56 check null; Singh's octonionic programme. Scans and comparison.

## §7.2.7 Frustration conservation f(1) = 0

The chapter's objects, made exact: each particle has eight digits c₁…c₈, its generating function g(x) = Σ c_k x^k, and the eight constraint functionals of chapter 6's matrix A: g(1), g(−1), g′(1), g′(−1), Re g(i), Im g(i), and the two mod-3 sums Σ_{k≡1 (3)} c_k, Σ_{k≡2 (3)} c_k. The backbone–frustration split is g(x) = a·x(1 + x)^k + f(x).

44. [done] [L] f(1) = 0 ⇔ g(1) = a·2^k, per particle: α 32 = 1·2⁵, pion −4 = −2·2, proton 40 = 5·2³, neutron 176 = 22·2³, Λ −32 = −4·2³, kaon 248 = 124·2, J/ψ −438 = −219·2, Z 143 (k = 0), Higgs 1, muon −1, tau −148 = −37·2².
45. [done] [L] The f-arrays, each summing to zero: f_α = [0, −7, 6, −18, −102, 112, 35, −26]; f_π = [34, −49, −116, 20, 13, −69, 82, 85]; f_p = [32, −101, −52, 32, 119, 55, −120, 35]; f_μ = [1, −1, −22, 35, 9, −85, −53, 116]; f_τ = [37, 53, 3, −49, 89, −103, −116, 86]. And f = c − a·x(1 + x)^k against the digit arrays of §7.2.9, §7.2.12 (checked here for α, π, p: consistent).
46. [done] [L] The cross references in the arrays: σ₂(197) = 53 at μ f₇ = −53 and τ f₂ = +53; Sb = 35 at α f₇, μ f₄, p f₈; 2^S = 32 = g_α(1) = f_{p,1}; c_{α,8} = −26 = g_π(−1); Z_B² + 1 = 37 = f_{τ,1}.
47. [done] [L] 112 = rank E₈ · dim G₂ = 8·14 = 56·2 = 248 − 2·56 − 2·12.
48. [done] [L] Σ m_i over the E₈ exponents {1, 7, 11, 13, 17, 19, 23, 29} = 120 = |Φ(E₈)|/2 = |2I|; F₁₀ = 55, F₁₁ = 89, F₁₂ = 144.
49. [done] [L] genus X₀(263) = 22; σ₂(197) = Tr B₂(197)² = 53.
50. [out] The Freudenthal–Tits ladder "inside the frustration arrays", the FTS rank as entanglement classifier (Borsten–Dahanayake–Duff–Rubens), "the vacuum is a rank-4 GHZ attractor", "the proton encodes J₃(𝕆) and its automorphism group". Identification.

## §7.2.8 The triple link

51. [done] [L] c_{α,8} = g_π(−1) = g_τ(−1) = −26 = −2N₊ (N₊ = 13). Checked here on the digit arrays: g_π(−1) = −26, g_τ(−1) = −26 with c_τ = f_τ − 37·x(1 + x)² = [0, −21, −34, −49, 89, −103, −116, 86].
52. [out] The Monte Carlo control (3%, 0.008%). Statistics.

## §7.2.9 The light hadrons in full

53. [done] [L] Pion: digits [32, −51, −116, 20, 13, −69, 82, 85] give constraint values [−4, −26, 567, 79, 225, 79, 134, 47] (A c = rhs). Readings as arithmetic: 567 = 7·3⁴, 79 = 72 + 7, 225 = 15², 134 = 278 − 144, 47 = L₈; digits −51 = −3·17, −69 = −3·23, 82 = 120 − σ₂^(b), 85 = 5·17, −116 = −(120 − 4), 20 = 4·5, 13 = 12 + 1.
54. [done] [L] The pion degeneracy g′_π(−1) = Im g_π(i) = 79.
55. [done] [L] σ₂^(b) = 38: the orbit-b part of Tr B² (50 = 9 + 3 + 38, photon and golden removed).
56. [out] The pion "between the outer lepton exponents", "no fixed point, a bound state". Reading.
57. [done] [L] B₃/Z(B₃) ≅ PSL(2, ℤ); in B₃, (σ₁σ₂σ₁)² = (σ₁σ₂)³ (central). [theorem in the chapter]
58. [out] Bilson-Thompson's helons; colour = the order-3 generator; proton as a knot, error-corrected time crystal; the formation-storage pattern (429 = 3·143, 2π/143). Identification.
59. [done] [L] Q_b(1) = −47 = −L₈; Q_b′(1)/Q_b(1) = −54/47 is the resolvent trace Tr (I − M_b)⁻¹ on orbit-b (P′/P = Σ 1/(z − r_i)); 34·(−47)·(−54/47) = 1836.
60. [out] Primon counts (8.7 volumes, 130, 510, ratio ≈ σ₁). Numerical.
61. [done] [L] Proton: digits [37, −86, −37, 37, 119, 55, −120, 35] give constraint values [40, 42, 267, −905, 103, 313, −46, 68]. Arithmetic: 42 = 7·6, 267 = 3·89, 905 = 30² + 5, 103 = 120 − 17, 313 = 2·12·13 + 1, 46 = 50 − 4, 68 = 2·34; 37 = 34 + 3, 86 = 120 − 34, 119 = 17·7.
62. [done] [L] The proton's ℤ₃ pattern c₁ = c₄ = −c₃ = 37; c_{p,8} = 35 = c_{α,7}.
63. [done] [L] det B₂(167) = −27, Q_b(0) = 9 = h^∨(F₄), Q_b′(1) = 2|det B₂(167)| = 54.
64. [done] [L] Neutron: digits c_p + Δ with Δ = [−113, 105, −18, 27, −134, 13, 235, 21], i.e. [−76, 19, −55, 64, −15, 68, 115, 56]; g_n(1) = 176, g_n(−1) = 238, Im g_n(i) = −151 = −(144 + 7) (checked here). Δ sums to 136 = 8·17; −113 = −c_{α,6}.
65. [done] [L] 238 = #E(𝔽₂₆₃) for the curve of conductor 197. **missing**: needs the curve; the chapter does not name it.
66. [out] The isospin splitting 3 + ε = 2.531, the masses m_p, m_n, m_n − m_p; g_A = (5/3)(13/17) = 65/51 and its "sea-quark deficit 4". Speculative.

## §7.2.10 The strange sector

67. [done] [L] Backbone arithmetic: Λ 2183 = 34·8² + 7 = 15·144 + 23; Σ⁺ 2328 = 8·3·97 = 4²·144 + 24; Ξ⁰ 2573 = 31·83; Ω⁻ 3273 = 3·1091 = 22·144 + 105; K 966 = 2·3·7·23 = 6·144 + 102; J/ψ 6060 = 12·5·101 = 42·144 + 12. With h(167) = 15, h(263) = 23.
68. [out] The strange masses; g and Im g(i) of Λ, Σ, Ξ, Ω, K, J/ψ (no digit arrays given, so not checkable); the ratios m_Λ/m_p = 19/16 etc. Speculative.
69. [done] [L] g_K(−1) = 334 = 2·167. The J/ψ rule g(−1) = 2g(1) ⇔ even sum / odd sum = −3 (with g(1) = E + O, g(−1) = E − O).
70. [done] [L] The Heegner discriminants: (−d/167) = −1 for d ∈ {1, 2, 3, 7, 11, 19} and +1 for d ∈ {43, 67, 163}. [Deuring: inert ⇔ the CM point reduces to a supersingular cell, external.]
71. [done] [L] Kohnen's weight-3/2 form g₆ at 167: c(3) = c(4) = c(7) = c(8) = c(11) = c(19) = 0, c(43) = −1/φ, c(67) = φ², c(163) = 2. `RH.ThesisCh7.Kohnen`: `chapter_values`, `inert_zero`, `hecke_3`…`hecke_13`; [fix] `c67_correction`: c(67) = −φ² in Tom's table.
72. [done] [L] Q_b^(p)(±1): 167: −47, +1 (difference 48); 197: −4, −4; 263: 41, −163; 349: −56, 344 = 8·43 (difference 400). The level-197 "reflection balance".
73. [out] "67 is an unoccupied resonance slot or absent"; the 7.3σ estimate (retired by the chapter itself). 
74. [done] [L] The phonon polynomial Q_b(3 − W): Q_b(3) = 8217 = 9·11·83, Q_b(2) = 13, Q_b(1) = −47, Q_b(0) = 9, Q_b(−1) = 1.
75. [done] [L] L = 3I − B₂(167) has a one-dimensional kernel (the photon); the other 14 eigenvalues of L are positive.

## §7.2.11 The master cross-particle table

76. [done] [L] From the digits: α g(−1) = 122, Im g_α(i) = −147 = −3·7²; Z g(−1) = −13, Im g_Z(i) = 234 = 18·13; Higgs g(−1) = 7, Im g_H(i) = 13.
77. [done] [L] Backbones mod 144: 273 = 144 + 129, 1836 = 12·144 + 12·9, 1839 = 12·144 + 3·37, 2183 = 15·144 + 23, 966 = 6·144 + 102.
78. [out] The constructive / destructive regimes of g(1); "every backbone is structured by 144". Reading.

## §7.2.12 The electroweak bosons and the Higgs

79. [done] [L] Z: digits [45, −44, −27, 55, 111, 101, −51, −47] give constraint values [143, −13, 524, −200, −49, 234, 49, 20]; 97 = 144 − 47; 524 = 2·262, 200 = 8·5², 45 = 52 − 7, 44 = 4·11, 27 = 3³, 111 = 3·37, 101 = 120 − 19.
80. [done] [L] The Z's odd-index digit sum 78 = dim E₆, even-index sum 65 = 5·13.
81. [out] m_W from the on-shell relation with Δr = 5/144; sin²θ_W^eff = 0.23122 vs on-shell 0.2232. Speculative.
82. [done] [L] Z_A = |Φ(E₈)|/(σ₁·S) = 240/20 = 12.
83. [out] The Higgs as condensate, base 12, Connes' ξ₀ = 1/12, the BCS analogy, the saddle reading. Identification.
84. [done] [L] Higgs: digits [6, −1, −5, −2, −1, 4, −3, 3] give constraint values [1, 7, 3, −73, −2, 13, 1, 1].
85. [out] The second scalar m_S = m_H √(7/12) = 95.66 GeV; v = 263 m_p; v = m_e φ^{136/5 − 1/137.036}. Speculative.

## §7.2.13 The vacuum-digit fine structure

86. [done] [L] Sign rules on the arrays given: c₁ > 0, c₂ < 0 for α, π, p, n, Z, H; at positions 3–5 α's signs are opposite to π, p, Z.
87. [done] [L] Shared digits: 35 = c_{α,7} = c_{p,8}; −51 = c_{π,2} = c_{Z,7}; 55 = c_{p,6} = c_{Z,4}.
88. [done] [L] Odd-index sums: α −45, π 11, p −1, Z 78. Group I (c₁…c₄) sums: α 7, p −49, Z 29; proton group II 89 = F₁₁.
89. [done] [L] 137 = F₁₂ − 7.

## §7.2.14 Channel-wise consistency

90. [done] [L] α: digits [1, −2, 16, −8, −97, 113, 35, −26] (chapter 6) give constraint values [32, 122, 243 = 3⁵, −625 = −5⁴, −145 = −(12² + 1), −147, 28 = 4·7, −125 = −5³] (checked here).
91. [done] [fix] §7.2.6's "Re g_α(i) = −(52 − 7) = −45" (item 37): Re g_α(i) = −145 (this section's own table); −45 is α's odd-index digit sum (§7.2.13, item 88).
92. [out] The channel types, Schimmrigk's Fano periods, Conjecture C3, the anti-fitting argument. Identification.

## §7.3.1 The golden ladder; mass as the failure of golden closure

93. [done] [L] charpoly B₂(p) mod (T² + T − 1): 0 at 167; −93T + 59 at 197; −392T − 419 at 263; −59456T + 36688 at 349.
94. [done] [L] det(I − uB) = u^H charpoly(1/u); with remainder rT + s, det(I − φB) = φ^H(r(φ − 1) + s), det(I + B/φ) = (−1)^H φ^{−H}(s − rφ), Galois conjugates; their product det(I − B − B²) = (−1)^H ∏(λ² + λ − 1).
95. [done] [L] det(I − B − B²) = 0 at 167, −319 = −11·29 at 197, 142351 = 11·12941 at 263, 7684864 = 2⁸·11·2729 at 349; 11 = 3² + 3 − 1 divides it at every level (the photon λ = q + 1 = 3 is an eigenvalue at every level). The census 74/74 is [out].
96. [done] [L] T² + T − 1 is the minimal polynomial of the fundamental unit of ℤ[φ]; its roots 1/φ, −φ are units of norm −1, swapped by √5 ↦ −√5.
97. [out] ℤ[φ]-module E₈ (the icosian ring) as "one ring for leptons, quarks and CPT"; "mass is the remainder". Identification.
98. [done] [L] n_e = Z_A n_c² − 1 = 12·9 − 1 = 107; saturation Z_A + Z_B − 1 = 17; depths n_μ = 144/13, n_τ = 305/18 (the gaps ≈ 11 and 6 are [out]).
99. [out] Leptons as the wave-like orbit-a sector next to the photon. Reading.
100. [out] L(f₆, 1) = 0, L′ = 0.8196, 1.1167 on the two places; A_f(ℚ)/tors = ℤ[φ]·P (Kolyvagin–Logachev, cited). Computation on cited theorems.
101. [done] [D] A symmetric form on ℤ[φ] self-adjoint under multiplication by φ has Gram matrix [[a, b], [b, a + b]] in (1, φ); the height of φⁿP is a F_{2n−1} + b F_{2n} = h₁φ^{2n} + h₂φ^{−2n}, h_{1,2} = (√5/10)(a(√5 ∓ 1) ± 2b).
102. [done] [L] The trace form Tr(w x²) = σ₁(w)σ₁(x)² + σ₂(w)σ₂(x)²; the norm form Tr(w x x̄) = N(x)Tr(w) = −Tr(w) at x = φ (N(φ) = −1), so it is not a height.
103. [done] [L] With r = h₂/h₁ > 0, φⁿ √((1 + rφ^{−4n})/(1 + r)) < φⁿ for every n ≥ 1 (the full height is below the ladder). The muon at 1.0390 φ¹¹, the spacing 5.867 and the rung scan are [out].
104. [done] [L] tr(B₂(167)^{2n} on the golden plane) = L_{2n} = φ^{2n} + φ^{−2n}: 3, 7, 18, 47, 123, 322 for n = 1…6.
105. [done] [L] If c ∈ ℤ[φ] has |σ₁(c)| = |σ₂(c)| = 1 then c = ±1; if (|σ₁(c)|, |σ₂(c)|) = (1/φ, φ) then c = ±φ^{±1} (a unit of norm ±1, the units of ℤ[φ] being ±φ^k).
106. [out] The Gross–Zagier place heights and their numbers (D = −15, −20, −23, −35; 0.318023, 0.437045; the crossing rung −0.1174; 37a1 control), the Heegner census below 200 and to 5000, Kohnen–Zagier to 10⁻¹⁷. Computation on cited theorems. The Kohnen vanishing at n = 3, 4, 7, 8, 11, 12 is item 70–71.

## §7.3.1b The arithmetic home, link by link

107. [out] Link 1: the golden pair as one Hecke eigenvalue a₂ ∈ ℚ(√5) at two real places (Jacquet–Langlands, cited); the places as matter/antimatter (C). Identification.
108. [out] Link 2: root number −1 (w₁₆₇ = +1, a₁₆₇ = −1), rank A_f(ℚ) = 2 by Kolyvagin–Logachev on the computed L′; ℤ[φ] a PID (h(ℚ(√5)) = 1), so A_f(ℚ)/tors is free. Cited theorems on a computation. [L] inside it: ℤ[φ] is a PID. **missing** unless Mathlib has it.
109. [done] [D] Link 3 = item 101 (the Rosati-fixed form has the (a, b, a + b) shape; the idempotents of ℤ[φ] ⊗ ℝ split the height).
110. [done] [L] Link 3b: for w = x₀ + y₀√5 the Gram matrix of Tr(w x²) in (1, φ) is [[2x₀, x₀ + 5y₀], [x₀ + 5y₀, 3x₀ + 5y₀]], with determinant 5x₀² − 25y₀² = 5N(w) = 5σ₁(w)σ₂(w) = 5h₁h₂ (checked here).
111. [done] [L] If f, g both vanish simply at s₀ then (fg)″(s₀)/2! = f′(s₀)g′(s₀) (L^{(2)}(A_f, 1)/2 = L′L′).
112. [out] The regulator 0.124824…, L′L′ = 0.915295…, the ratio 7.33267199…, the three normalisations (κ = 1, ½, 2), Ω_{A_f} = 7.3326719902867… to 40 digits, BSD for A_f with Ш trivial and index 1. Computation, conditional on BSD for A_f.
113. [out] Link 4: the full height forces integer rungs; spacing 5.867. Numerical (the exact part is item 103).
114. [done] [L] Link 5 / Link 14 table: (D/167) for the fifteen fundamental discriminants −3 ≥ D ≥ −43: −1 at −3, −4, −7, −8, −11, −19, −24, −31; +1 at −15, −20, −23, −35, −39, −40, −43. [Deuring and the definition of a Heegner point, cited.]
115. [done] [L] Link 7 = item 105.
116. [out] Links 8–9 (Gross–Kohnen–Zagier; Kohnen–Zagier; PARI's `mfkohneneigenbasis` pitfall). Cited theorems on computation.
117. [out] Link 10 / Link 14: Kohnen's sign condition and ε(f ⊗ χ_D) = ε(f)χ_D(−N) = (D/167). Cited theorems.
118. [out] Link 11 (Turok's CM universes, the ramified 5 with no cell), Link 12 (i)–(iii) and its (a)–(c) (Planck rung 107.079330, integer-rung masses 0.195…1.338 MeV, log_φ h₁ = −3.59965). Identification and numbers.
119. [done] [L] Link 12: the minimum of h₁φ^{2n} + h₂φ^{−2n} (h₁, h₂ > 0) is at n₀ = ¼ log_φ(h₂/h₁), where the two ladders cross.
120. [done] [L] Link 13 (ii): the twist by χ_D(p) = −1 sends a_p = 2√p cos θ_p to −a_p = 2√p cos(π − θ_p). The gas reading and θ₂/π = 0.6939, 0.4299 are [out].
121. [out] Link 14's central values and the rung squares φ^{∓2} read off them. Computation.

## §7.3.1c The Banach equation in the gas's variables

122. [done] [L] The lepton equation n* = F(n*), F(n) = b + δ + c[Z_p(x) − H], Z_p(x) = Tr[x(xI − B)⁻¹], x = φⁿ: muon p = 263, b = 144/13, c = 3/13, digits [0, −1, −22, 35, 9, −85, −53, 116]; tau p = 349, b = 305/18, c = 33/46, digits [0, −21, −34, −49, 89, −103, −116, 86]; δ = Σ_{k=0}^7 d_k/240^{k+1}. The digits are the f-arrays of item 45 plus a·x(1 + x)^k (muon a = −1, k = 0; tau a = −37, k = 2), sums −1 and −148.
123. [done] [L] Z_p − H = Σ_a λ_a/(x − λ_a) = −u ∂_u log P(u), P(u) = det(I − uB), u = 1/x.
124. [done] [D] V(n) = ½(n − b − δ)² − (c/log φ) log P(φ^{−n}) has V′(n) = n − F(n); F_n = −c log φ · x Σ_a λ_a/(x − λ_a)², V″ = 1 − F_n; the iteration n ↦ F(n) is the unit gradient step n ↦ n − V′(n).
125. [done] [L] On the lepton domain u < 1/3 every factor 1 − uλ_a is positive (|λ_a| ≤ 3); at u = 1 the Ward factor 1 − 3u = −2 and det(I − B₂(197)) = −24 < 0.
126. [out] n*_μ = 11.07952565046654, n*_τ = 16.94470160162334, the masses 105.6583755, 1776.86 MeV, F_n, the interval-arithmetic contraction on b ± 0.01. Computation conditional on the inputs; speculative.
127. [done] [L] x = t⁻¹ + 2t, u = t/(1 + 2t²): 1 − uλ = (1 − λt + 2t²)/(1 + 2t²), so det(I − uB) = det(I − tB + 2t²I)/(1 + 2t²)^H; the Eisenstein factor 1 − 3t + 2t² = (1 − t)(1 − 2t); with λ = 2√2 cos θ and r = √2 t, 1 − λt + 2t² = 1 − 2r cos θ + r².
128. [done] [L] The occupation form Z_p − H = (Σ_a N_a + 4Ht²/(1 + 2t²))/((1 − 2t²)/(1 + 2t²)), D_a = 1 − λ_a t + 2t², N_a = (λ_a t − 4t²)/D_a (= chapter 6 item 12).
129. [done] [L] Hartnoll–Yang's occupation: Σ_± re^{±iθ}/(1 − re^{±iθ}) = (2r cos θ − 2r²)/(1 − 2r cos θ + r²), which is N_a at r = √2 t, λ = 2√2 cos θ.
130. [done] [D] The prime flip-orbit regrouping: with Tr B^k = Σ_{d|k} d π_d (Bowen–Lanford, 1/det(I − uB) = ∏_γ (1 − u^{|γ|})⁻¹), Σ_a λ_a/(x − λ_a) = Σ_d d π_d/(x^d − 1). The π_d values (2, 35, 8, 77, 46 at 263; 3, 43, 6, 97, 42 at 349) and the shares are [out].
131. [done] [L] t = 2^{−s}: x = 2^s + 2^{1−s}, invariant under s ↦ 1 − s, minimum 2√2 at s = ½, x = 3 at s ∈ {0, 1}; for |x| ≤ 2√2, s = ½ + iτ with 2√2 cos(τ log 2) = x; θ_a = τ_a log 2.
132. [done] [L] The electron anchor x = 1 is on the critical line with cos²(τ log 2) = 1/8.
133. [out] s_μ = 7.6918, s_τ = 11.7637, τ at the golden points 1.9484, 3.1448, θ₂ = 1.3505, 2.1798. Numbers.
134. [done] [L] At level 197: det(I − B₂(197)) = −24 = −2Z_A, P′(1) = −4 = −σ₁, Z₁₉₇(1) − H(197) = −1/6 = −1/Z_B.
135. [done] [L] At 167: cp′(1)/cp(1) = −½ + 3 − 54/47 = 127/94 (Eisenstein, Q_a′(1)/Q_a(1) = 3, Q_b′(1)/Q_b(1) = −54/47).
136. [out] The unit-fraction census (only 23 and 197 among 63 primes). Census.
137. [done] [D] The Ricci response: dn*/dρ = c x Tr(R Ṫ R)/(1 − F_n), R = (xI − T)⁻¹; per phase ∂n*/∂θ_a = −2√2 c x sin θ_a/((x − λ_a)²(1 − F_n)). The numbers are [out].
138. [done] [L] The Ward-normalised Ollivier–Ricci tangent Ṫ_ij = B_ij[Σ_k P_ik κ_ik − κ_ij], P = B/3, has zero row sums on a 3-regular B, so the constant mode at 3 is kept; it differs from the flow's tangent by diag(local_i − κ̄_w)B.
139. [done] [L] 1 − 3u = (1 − t)(1 − 2t)/(1 + 2t²) identically; det(I − φ^{−n}B₂(p)) = (1 + 2t²)^{−H}/Z₂^{(p)}(s) with Z₂^{(p)}(s) = [(1 − t)(1 − 2t)∏_f(1 − a_f(2)t + 2t²)]⁻¹, so V(n) = ½(n − b − δ)² + (c/log φ)[H log(1 + 2t²) + log Z₂^{(p)}(s)]. Values [out]. `Closing.ihara_det`, `ihara_167`.
140. [done] [L] The Wilson-fermion form I − uB = (1 − 3u)I + u(3I − B), critical hopping 1/3.
141. [done] [L] The Hartnoll–Yang average: (1/H_c) Σ_cusp log(1 − λ_a t + 2t²) + ½ log(1 − t²) = −(tr B − 3)t/H_c + t²[3/2 − (tr B² − 9)/(2H_c)] + O(t³); at 167 (H_c = 14, tr B = 4, tr B² = 50) the t² coefficient is 1/28 (checked here); tr B₂(349) = 3.
142. [done] [L] The Gauss map G(x) = 1/x − ⌊1/x⌋ fixes 1/φ with |G′(1/φ)| = φ² (Lyapunov exponent 2 log φ); the n-golden-era cylinder has measure 1/(F_{n+1}F_{n+2}) and φ^{−2n}F_{n+1}F_{n+2} → φ³/5 = (2 + √5)/5.
143. [done] [L] M = [[0, 1], [1, 1]], Mⁿ = [[F_{n−1}, F_n], [F_n, F_{n+1}]]; j(Mⁿ, 1/φ) = F_n/φ + F_{n+1} = φⁿ, j(Mⁿ, −φ) = (−1/φ)ⁿ; d(γz)/dz = det γ/(cz + d)².
144. [done] [L] h₁e^ℓ + h₂e^{−ℓ} = 2√(h₁h₂) cosh(ℓ − ℓ₀), ℓ₀ = ½ log(h₂/h₁); with ℓ = 2n log φ the minimum is at n₀ = ¼ log_φ(h₂/h₁) (item 119).
145. [done] [L] Stiffness arithmetic: c/b = 3/144 (muon), (33/46)/(305/18) = 297/7015 (tau), k = 6 gives c_τ = 305/432; (H(p) − H(197))/2 = 0, 3, 6 at 197, 263, 349 (H = 17, 23, 29). The "integer rule" and m_τ = 1776.8515 MeV are [out].
146. [out] The place/weight/hadron tests, the 74- and 164-prime censuses (263 alone for the muon; ten tau levels), #E₁₉₇(𝔽_p) = 370 singling out 349 and 238 singling out 263. Census. (The point counts themselves are [L], **missing**: item 65.)
147. [out] The cell-action audit (Grassmann multiplet), the BKL reading. Identification.

## §7.3.2 The depths are framework integers

148. [done] [L] n_e = 107 three ways: 12·9 − 1 = 144 − 37 = 2F₁₀ − F₄ = 110 − 3; 107 is prime.
149. [out] n_μ − n_e ≈ 11, n_τ − n_μ ≈ 6. Approximate.
150. [done] [L] In the temperature coordinate 2^s = (x + √(x² − 8))/2, so with x = φⁿ, ds/dn = (log φ/log 2)(1 − 8/x²)^{−1/2}; the gas's correction to s is log₂[(x* + √(x*² − 8))/(x_b + √(x_b² − 8))]. The numbers (1.807 × 10⁻³, 1.785 × 10⁻⁴, 9.357 × 10⁻⁵) are [out].

## §7.3.3 The saturation cap

151. [done] [L] Z_A + Z_B − 1 = 12 + 6 − 1 = 17 = m₅; the E₈ exponents are {1, 7, 11, 13, 17, 19, 23, 29}, the last 29. "No fourth generation" is [out].
152. [done] [L] The Jacobian pieces H = 1 + 2 + 12 = 15: N₊ = 15 − 2 = 13, genus 14 = 15 − 1, 3 = 15 − 12 = n_c. The resonance rules R₂ at {191, 263}, R₃ at {349}, R₄ empty (no p with H(p) ∈ {17, 19, 23, 29} and h(ℚ(√−p)) = 3) are [out] (census).

## §7.3.4 Koide

153. [out] K = 2/3 for the computed pole masses to 9 × 10⁻⁶; κ = √(m_e m_μ m_τ)/(Σ√m)³ = 1/486 to 0.28%; the tau four-way test (Koide 1776.9688, Kosinov, Wilson's 5m_n = 3m_p + m_e + m_μ + m_τ); K = 2/3 solved for n_τ = 16.944829 against 16.944702. Speculative.
154. [done] [L] Brannen: ρ = √(6K − 2) = √2 at K = 2/3; 486 = 2·3⁵.
155. [done] [L] All 14 cuspidal Hashimoto eigenvalues of B₂(167) lie on |μ| = √2 (the 28 roots of det(I − Bu + 2u²I) on |u| = 1/√2).
156. [done] [L] cos² of the angle between [111] and [110] is (1 + 1 + 0)²/(3·2) = 2/3. The other "2/3"s (β₀ = 11 − 2n_f/3, the Kerr latitude) are [out].

## §7.3.5 The subtractive family and β₁ = 102

157. [done] [L] 137 = 144 − 7, 133 = 144 − 11, 107 = 144 − 37, 97 = 144 − 47; 7 + 11 + 37 + 47 = 102 = 2·3·17.
158. [out] The 2351 partitions, 7 admissible, 1 of particle backbones; "closed set". Depends on an undefined vocabulary.
159. [done] [L] 7 = L₄, 11 = L₅, 37 = p₁₂ (the 12th prime), 47 = p₁₅ (the 15th prime).
160. [done] [L] χ₅: 7, 37, 47 ≡ 2 (mod 5) are inert in ℚ(√5), 11 ≡ 1 splits; 137, 107, 97 are prime, 133 = 7·19.
161. [done] [L] Pairwise sums: 7 + 11 = 18 = h(E₇), 7 + 47 = 54 = Q_b′(1), 11 + 37 = 48 = |Φ(F₄)|, 37 + 47 = 84 = 12·7.
162. [out] "Each subtraction removes one vacuum sector", the 2 × 2 cross pairing. Identification.

## §7.4 The Dirac resonance

163. [done] [L] The chiral-vertex count is a function of p mod 12: 0 at 1, 2 at 5 (j = 0 supersingular), 2 at 7 (j = 1728), 4 at 11 (both): j = 0 is supersingular iff p ≡ 2 (mod 3), j = 1728 iff p ≡ 3 (mod 4) [Deuring, cited]. 167, 197, 263, 349 ≡ 11, 5, 11, 1 (mod 12).
164. [out] The muon "parity with the vacuum"; the chiral count deciding whether a g-2 array carries digits. Identification.

## §7.5.1 The forced-degree Banach polynomials

165. [done] [L] Degrees H(p) + 1 = 18, 24, 30 at 197, 263, 349, with h_ss(p) = ⌊p/12⌋ + (0, 1, 1, 2 for p ≡ 1, 5, 7, 11 mod 12) = 17, 23, 29 = m₅, m₇, m₈; steps of 6 = rank E₈ − rank G₂; 288 = 2·144 = 139 + 149.
166. [out] a_e, a_μ, a_τ from the polynomials; μ = 288π/α universal; the g-2 digit arrays not det-A-forced (the chapter's own honest line). Computation and identification.

## §7.5.2–7.5.4 The electron, muon and tau

167. [out] a_e to CODATA precision, the root to 247 digits; a_μ = 0.00116592059 against the stored 0.00116592061; a_τ = 0.0011614388036638737582… with zero source, its spectral response 0.0036044. Computation on supplied arrays (the chapter's own tier).
168. [out] Schwinger α/2π = α/(N_chiral π) with N_chiral = N₋ = dim orbit-a = 2; the universal g = 2. Identification.
169. [done] [L] The required source for a target root: δ_required(a) = μa − 144 + a P_p′(a)/P_p(a) (the g-2 equation solved for δ).

## §7.5.5 The two Banach classes; the g-2 fixed point is algebraic

170. [out] Class A (masses) transcendental: no polynomial of degree ≤ 18 at 500 digits. Negative computation.
171. [done] [L] Z_p(q) = Σ_i 1/(1 − qλ_i) = H − qP_p′(q)/P_p(q), P_p(q) = det(I − qB₂(p)).
172. [done] [D] The g-2 Banach equation a = (α/2π)(1 + (Z_p(a) − H + δ)/144) ⇔ qP_p′(q) + μqP_p(q) − (144 + δ)P_p(q) = 0 at q = a (P_p(a) ≠ 0), μ = 288π/α, a polynomial of degree H(p) + 1 (the three steps).
173. [done] [L] g-2 digits: electron [−53, 97, 60, 87, 52, 14, −45, 94] (−53 = −σ₂(197)); muon [134, −85, 19, 6, 59, 90, −70, 9] (134 = σ₄ − 144); tau δ = 0.
174. [out] The g-2 digits as the same Fano-channel objects as α's; the Pfaffian mod p_α giving 143. Identification.
175. [done] [L] The stationarity form: A(q) = log det(I − qB) + μq − (144 + δ) log q has A′(q) = 0 ⇔ the polynomial of item 172 (q ≠ 0, P ≠ 0); in z = 1/q, A = log det(zI − B) + (144 + δ − H) log z + μ/z.
176. [done] [L] μ·(α/2π) = 144 exactly, so F(α/2π) = [qP_p′(q) − δP_p(q)]_{q = α/2π}: the Schwinger point is a root iff δ equals the level's occupation there.
177. [out] A″ = +1.07 × 10⁸ (minima), det(I − q*B) = 0.99881, 0.99762, 0.99646, the log z coefficients 126.78, 121.56, 115, x = 1/a_ℓ = 862.3, s_g2 = 9.752…; F(α/2π) = +0.2177, −0.5580, −0.0036 (the chapter's own corrected values). Numbers.
178. [out] The primon-gas reading; "α and α_s two fixed points of one gas at T₂, T₃"; "the four forces are four condensates of one primon gas"; every C_n a coefficient of one root. Identification.
179. [done] [fix] "The spectral gap Δ = (q + 1) − 2√q … gravity (T₇, gap 3.19) … EM (T₂, gap 0.36)": (q + 1) − 2√q = (√q − 1)² is 0.172 at q = 2 and 2.708 at q = 7; the chapter's 0.36 and 3.19 are not values of that formula. The exact statement: (q + 1) − 2√q = (√q − 1)² > 0, increasing for q ≥ 1.

## §7.5.6 The degree ladder

180. [done] [L] Degrees H(p) + 1 = 16, 18, 24, 30 at 167, 197, 263, 349; increments 0, 2, 8, 14; inter-lepton step 6; 16 = 2⁴, 18 = h(E₇), 24 = 2·12 = 2 + 6 + 5 + 11, 30 = h(E₈).
181. [done] [L] K_ℓ = ℚ(√−H(p_ℓ)): discriminants −68, −23, −116 for H = 17, 23, 29, and (D_K/167) = +1, +1, −1.
182. [out] The E₈ → G₂ staircase reading (rank G₂, rank E₈, dim G₂; 6 = dim G₂/SU(3)); the tau zero source from the inert symbol; the leading digits as self/cross/zero resonance; "the same 53 in Petermann's C₂". Identification.

## §7.5.7 Electron stability and J₀(197)

183. [done] [L] genus X₀(197) = 16 = 1 + 5 + 10 (J₀(197) ∼ E₁₉₇ × A₁^{(5)} × A₂^{(10)}).
184. [out] The three uniqueness properties (rational orbit-a newform, reflection balance, double Gross–Zagier), the quintic x⁵ − 5x³ + x² + 3x − 1 with unit norms of a_p at 2, 23, 29. Newform computation (the reflection balance is item 72).

## §7.6 Mixing angles

185. [done] [L] sin²θ₁₂ = det B₂(349)/det B₂(197) = 48/156 = 4/13, gcd(48, 156) = 12, 4/13 = σ₁/N₊.
186. [done] [L] The other ratios as arithmetic: 11/20 with 20 = 4·5; 2/91 with 91 = 7·13; Δm²₃₁/Δm²₂₁ = F₇²/F₅ = 169/5. The angles 33.68°, 47.87°, 8.51° and the fits are [out].
187. [done] [L] sin²θ_W = σ₃/(n_c b²) = 34/147, 147 = 3·7². The corrected 0.23122, the Josephson and Austermann readings are [out].
188. [done] [L] Tr(B₃(167)²) = 72 = 12·6 = 8·9. α_s = 1/√72 is [out].
189. [done] [L] CKM arithmetic: sin θ_C = (φ² + 1/12)/12; δ_CP = π/φ²; |V_cb| = 47/1152, 1152 = 144·8; |V_ub| = 11/2880, 2880 = 240·12; |V_td| = 3/377, 377 = 13·29 = F₁₄. The chapter itself supersedes 3/377 by 0.008569 from the four-parameter matrix [the chapter's own fix]; values and PDG comparisons are [out].
190. [done] [L] |V_cb| = |Q_b(1)₁₆₇|/(σ₂(263)·|cusp(349)|) = 47/(72·16): σ₂(263) = Tr B₂(263)² = 72.
191. [out] Wolfenstein in φ, first-row unitarity 0.97432, Jarlskog 3.19 × 10⁻⁵, the unitarity triangle (β at 2.6σ), the Arkani-Hamed et al. textures, Singh–Patel. Speculative.
192. [done] [L] 192 = 4·48 = 2⁶·3 = 12·6·8/3 (muon phase space). Reading [out].

## §7.7 The quark sector (regimes)

193. [out] The four regimes (chiral, coordination m_c = 12 m_μ, Freudenthal m_b = 12 m_μ·56/17, Higgs threshold m_t = m_H φ^{2/3}). Speculative mass readings.
194. [done] [L] 2cos(π/n) at n = 4, 5, 6 is √2, φ, √3.

## §7.7.1 The bridge formula for quarks

195. [done] [L] For every E₈ root α: Σ_β (α·β)^{2k} = 2·4^k + 112 for k ≥ 1 (inner products ±2 twice, ±1 112 times, 0 the rest); 144 at k = 2, 120 at k = 1; 112 = 56·2.
196. [out] Quarks as matter tetrahedra in a compressed cuboctahedron; one plane's 2·4^k, "112 is the confinement cost". Identification.

## §7.7.1b Quarks are the inter-plane edges

197. [done] [fix] "Every in-plane submatrix is identically zero": B₂(167) vanishes on P_R × P_R and P_G × P_G, but on P_B × P_B it has the loop B[14, 14] = 1 (which the chapter itself names two paragraphs later). The core is proper save that one loop.
198. [done] [L] Edge census of the 12-core: in-plane 0 (save the loop at 14), between-plane 32 = 2·(6 + 5 + 5), core → shed 3, shed → core 6.
199. [done] [fix] The inter-plane matrix: with the zero diagonal the chapter prints, [[0, 6, 5], [6, 0, 5], [5, 5, 0]] has trace 0, determinant 300 and eigenvalues −6, 3 ± √59. The stated spectrum {11, −4, −6}, trace 1 and determinant 264 are those of the plane matrix with the loop: [[0, 6, 5], [6, 0, 5], [5, 5, 1]] (the B–B entry 1). Checked here: charpoly (λ + 6)(λ − 11)(λ + 4).
200. [out] "A quark is an inter-plane edge", confinement as the colouring, the Krein signature (1⁺, 2⁻) as strong/gravity/EM, 6/5 as the Kerr shadow ratio. Identification.
201. [done] [L] The coarsened walk matrices M_k (B₂(167)^k on the 12-core, summed over the plane blocks): k = 1 diagonal (0, 0, 1), off-diagonal 32; k = 2 (19, 20, 18), 42; k = 3 (19, 15, 27), 232; k = 4 (133, 144, 124), 474; 19 + 20 + 18 = 57 = 3·19.
202. [out] The meson as the Atkin–Lehner round trip; "the Higgs (133) and the cavity (144) on different planes". Identification.
203. [done] [fix] "The poles {+11, −4, −6} … all sitting inside the cuspidal band [−2√2, 2√2]": all three lie outside it (|−4|, |−6|, 11 > 2√2). They are eigenvalues of the 3 × 3 plane matrix, not of B₂(167). `Closing.poles_outside`.
204. [out] The D₄ triality reading of M₃. Identification.
205. [out] The light-quark φ-depths 15/5, 23/5, 54/5 and their masses; m_d/m_u = φ^{8/5}, m_s/m_d = φ^{31/5}; GMOR; the heavy fractions 56/3, 133/5. Speculative (the differences 8/5, 31/5 are arithmetic).

## §7.7.1c The inter-plane blocks

206. [done] [L] Singular values of the 4 × 4 blocks: R↔B {φ, √2, 1/φ, 0}; G↔B {√2, √2, 1, 0}; R↔G {2cos(π/7), 2cos(2π/7), 1, 2cos(3π/7)} (the chapter's 1.802, 1.247, 1, 0.445); ranks 4, 3, 3; entry sums 6, 5, 5.
207. [done] [L] On the core B|_{P→Q} = (B|_{Q→P})ᵀ; the directed asymmetry lives at the shed vertices 0, 11, 12.
208. [done] [L] The meson propagators B|_{P→Q}B|_{Q→P}: R↔B eigenvalues {φ², 2, 1/φ², 0}; G↔B {2, 2, 1, 0}; G↔R {(2cos π/7)², (2cos 2π/7)², 1, (2cos 3π/7)²}, det 1, trace 6.
209. [done] [fix] The G↔R meson's first eigenvalue is printed "φ² + 1/φ²" (= 3): it is (2cos(π/7))² = 3.2470 (1.802²), as the trace 6 and det 1 require.
210. [done] [L] The baryon circuit B|_{R→G}B|_{G→B}B|_{B→R} (and its two rotations): charpoly T⁴ − T³ − 3T² = T²(T² − T − 3), nonzero eigenvalues (1 ± √13)/2 = 2.3028, −1.3028, discriminant 13; trace 1, rank 2 (the chapter says rank 3 in one sentence and rank 2 in the other: the kernel has dimension 2 iff rank 2; decide on the matrix).
211. [done] [fix] "Its exact form is the largest root of T⁴ − T³ − 4T² + T + 1": the exact form is (1 + √13)/2, the root of T² − T − 3. And the ratio |2.3028/1.3028| = (7 + √13)/6 = 1.7676 is not √π = 1.7725 (the chapter leaves it open): ((7 + √13)/6)² = (31 + 7√13)/18 < π.
212. [done] [L] The 12-core submatrix: signature (6⁺, 6⁻), det 21 = 3·7, Q_b′(1) of the core 3, T² + T − 1 divides the core charpoly; full B₂(167) has 8 positive and 7 negative eigenvalues.
213. [out] The 24 proper 3-colourings of the core, all with counts (6, 5, 5); colour as gauge. Enumeration (3¹² colourings, too heavy for the kernel) and identification.

## §7.7.1d The compression ladder

214. [done] [L] The edge census of T_q(167) on the colouring: in-plane 0, 10, 18, 14, 24, 50 and between-plane 32, 26, 38, 64, 92, 80 at q = 2, 3, 5, 7, 11, 13; M₁ trace 1, 15, 24, 25, 34, 64; M₁ det 264, −48, −420, −408, −1101, 1840.
215. [out] The compression ladder as the quark mass hierarchy (strange at q = 3, charm at 5, bottom at 7, top at 11); in/between ratios; "each heavier quark is more gravitationally compressed". Identification.
216. [done] [L] At every Hecke place q: u = t/(1 + qt²), x = 1/t + qt, t = q^{−s}: 1 − uλ = (1 − λt + qt²)/(1 + qt²), x = q^s + q^{1−s}, minimum 2√q at s = ½, x = q + 1 at s = 1.
217. [done] [L] The photon's x = 3 is inside the Deligne disc of q = 3 (3 < 2√3), the gluon's x = 4 outside that of q = 2 (4 > 2√2). The values s = ½ + 0.4766i, 1.7716 are [out].

## §7.7.1e The quark is the Hecke transition Δ = B₃ − B₂

218. [done] [L] [B₂(167), B₃(167)] = 0.
219. [done] [L] Tr Δ = Tr B₃ − Tr B₂ = 6 − 4 = 2.
220. [done] [L] Tr M₁(Δ) = 15 − 1 = 14 (the plane-diagonal of B₃ minus that of B₂).
221. [done] [L] Tr(B₂B₃) = 4.
222. [done] [L] The in-plane parts of Δ: eigenvalues {√2, 0, 0, −√2} on R and on B, {1 + √2, 1, 0, 1 − √2} on G.
223. [done] [L] Δ adds 10 in-plane and removes 6 between-plane edges on the core (net 4).
224. [done] [L] ±√5 are eigenvalues of Δ: on the golden plane B₂ acts as −μ and B₃ as μ − 1 (μ² = μ + 1), so Δ acts as 2μ − 1 = ±√5; T² + T − 1 does not divide charpoly Δ. Δ has 8 positive and 7 negative eigenvalues.
225. [out] "Quarks carry charge and colour because the two operators commute"; "the quark's cost is the flip"; "the gauge algebra". Identification.

## §7.7.1f Entropy and curvature of the transition

226. [done] [fix] The gap column is headed (√q − 1)², with values 0.361, 0.635, 1.793, 3.194; (√q − 1)² is 0.172, 0.536, 1.528, 2.708 at q = 2, 3, 5, 7. The printed numbers are presumably the actual gaps (q + 1) − λ₂(T_q(167)); the formula label is wrong (see item 179).
227. [out] The heat-kernel entropies (2.00, 1.25, … bits), ΔS ≈ −0.74 bits at t ≈ 2, the transition probabilities from vertex 6. Computation.
228. [done] [L] The Ollivier–Ricci curvatures on B₂(167) and B₃(167): (1,2), (1,3): −2/3 → 0; (6,7): −1/3 → 0; (7,8): 1/3 → 0; (4,5): 0 → 0; (9,10): −2/3 → −3/4. **missing** (needs the Ollivier curvature, optimal transport; chapter 4 item 98).
229. [done] [L] −1/((q₁ + 1)(q₂ + 1)) at 2 → 3, 3 → 5, 5 → 7, 7 → 11 is −1/12, −1/24, −1/48, −1/96, summing to −5/32; ζ(−1) = −1/12.
230. [out] "Δκ(9, 10) = −1/12 is ζ(−1), the Casimir curvature"; the curvature-value table (−3/4 … 5/6) as Bekenstein, critical line, α_s/α; curvature as entropy density; the Münch W-entropy as the second law; per-level entropies 2 + 6 + 5 + 11 = 24. Identification.

## §7.7.1g The Elser–Sloane projection

231. [done] [L] The golden angle 360°/φ² = 360(2 − φ)° = 137.508°.
232. [out] m_u = m_e φ³ = 2.165 MeV with 3 = 1/|κ|; F = 10.12 ≈ β₀; m_e exp(144·0.515/12) = 247 MeV ≈ Λ_QCD; the path-integral reading. Speculative.

## §7.7.1h The complex-time partition function

233. [done] [L] The Hashimoto eigenvalues of the sector with trace −1 at q = 2: μ² + μ + 2 = 0, μ = (−1 ± i√7)/2, |μ| = √2.
234. [out] m = |Tr e^{−tΔL}|·m_e at t = iπ/6 (u, 2.097 MeV), ½ + iπ/4 (d, 4.640), 2 (c, 1241); the Elser–Sloane φ-periodicity reading. Speculative.

## §7.7.1h2 The Wick closure mechanism

235. [done] [L] Periods 2π/(π/6) = 12, 2π/(π/4) = 8; gap ½·8 = 4, 4/8 = ½; 7/4 and 7 = 3 + 4; 429 = lcm(3, 143).
236. [done] [L] The Chebyshev values 2cos(π/n) at n = 3, 4, 5, 6, 7: 1, √2, φ, √3, and the root of c³ − c² − 2c + 1. The crystallographic restriction: 2cos(2π/n) ∈ ℤ iff n ∈ {1, 2, 3, 4, 6} (Niven).
237. [done] [fix] "φ is the unique irrational in {1, √2, φ, √3, 2cos(π/7)} that is not a square root of an integer": 2cos(π/7) is not one either ((2cos π/7)² = 3.2470…, a root of c³ − 5c² + 6c − 1, not an integer). The two non-square-roots are φ (n = 5) and 2cos(π/7) (n = 7), the two non-crystallographic orders in the list.
238. [out] The tiling hierarchy as the light-quark masses; t_s = 2 log φ; the Fano partition as entropy + colour; stored gap energy. Identification.

## §7.7.1h3 The Euler–Noether theorem

239. [done] [L] THEOREM (photon phase closed): if B_{q₁}, B_{q₂} have constant row sums q₁ + 1, q₂ + 1, then ΔL = (q₂ − q₁)I − (B_{q₂} − B_{q₁}) kills the constant vector, so the Eisenstein eigenvalue of ΔL is 0 and its term in Tr e^{−tΔL} is 1 for every complex t.
240. [done] [L] At 2 → 3 on level 167 every cuspidal eigenvalue of ΔL is nonzero, i.e. ker ΔL is the constant line. (The chapter's argument, "Ramanujan and Sato–Tate prevent" a_{q₂} − a_{q₁} = q₂ − q₁, is not a proof; it is a finite check on the level, as the golden plane shows: there μ = 1 ∓ √5 ≠ 0.)
241. [done] [fix] "For any t ≠ 0 and μ ≠ 0, e^{−tμ} ≠ 1": false. e^{−tμ} = 1 iff tμ ∈ 2πiℤ, so every μ ≠ 0 closes at t = 2πik/μ, k ∈ ℤ∖{0}. The chapter's "either Re(t)μ ≠ 0 or Im(t)μ ∉ 2πℤ" omits Re(t) = 0 with Im(t)μ ∈ 2πℤ. Correct statement: the cuspidal phases are broken at every t off the discrete set ⋃_μ 2πiℤ/μ.
242. [out] The 14 eigenvalues (−3.691 … 5.710), the quark times and masses from |Z_broken|, the per-mode deficits; the Noether/Euler reading. Computation and identification.

## §7.7.1h4 The curvature-period formula

243. [done] [L] With R(q) = (q² − 3q + 1) + Norm(a_q) on the golden form: R(2) = −2, R(3) = 0, R(5) = 12, R(7) = 34, R(11) = 89 (a₁₁ = 0), R(13) = 136 (Norm a₁₃ = 5); periods ΔR + 14 = 16, 26, 36, 69, 61 at 2 → 3, 3 → 5, 5 → 7, 7 → 11, 11 → 13.
244. [out] Period 26 giving the down quark at 0.20%; the Freudenthal-dressed periods for heavy quarks. Speculative.

## §7.7.1i The geometric mean and the Atkin–Lehner fixed point

245. [done] [L] For W(t) = −1/(167t): t·W(t) = −1/167 for every t ≠ 0, so √(tW(t)) = ±i/√167; τ₀ = i/√167 is the fixed point of W in the upper half plane (τ₀² = −1/167).
246. [done] [fix] "This identity explains why the prime is 167": t·W(t) = −1/N holds for every t and every level N, so it carries no information about t_d = 1/6 + iπ/13 or about 167 (the chapter concedes the algebra holds for any prime two paragraphs later; the remaining claim is the numerical one, [out]). `Closing.tW_every_level`.
247. [done] [L] e^{2 log φ} = φ² = φ + 1.
248. [out] |Z(4τ₀)|m_e = 4.559 MeV; the light-quark triad around τ₀; "this forces p = 167". Speculative.

## §7.7.1j The golden spiral crossing the Miller planes

249. [done] [L] φ^{1/3} per 120°, φ per turn; φ⁸ = 21φ + 13 = 46.98.
250. [out] The quark and hadron masses at spiral crossings (Σ 0.6%, Σ* 0.3%, bottom 2.1%); Gell-Mann spacing as the linearised golden step; m_b/m_s ≈ φ⁸. Speculative.

## §7.7.1k0 Perfect squares

251. [done] [L] With S = (d − 2)/2 at d = 8, 16, 24, 32 (S = 3, 7, 11, 15): (S + 1)² = 16, 64, 144, 256 and (2S + 1)² = 49, 225, 529, 961; 137 = (S₂₄ + 1)² − (2S₈ + 1).
252. [out] The orbit readings (photon sphere, ISCO); the chapter marks them open and the tree's OB-02/OB-03 refute the orbit squares (chapter 4 [out]); the Ono–Saad 1/144 (cited).

## §7.7.1k00 The d = 24 photon sphere, Leech and the Monster

253. [done] [L] 196560 = 144·1365, 1365 = 3·5·7·13 (the Leech kissing number).
254. [done] [L] 196884 = 196883 + 1, 196883 = 47·59·71, 196884 = 4·49221; 1/(S + 1) = 1/4, 1/8, 1/12, 1/16 at d = 8, 16, 24, 32.
255. [done] [L] a₅₉(E₁₉₇) = 0. **missing** (the curve, as item 65).
256. [out] The Monster as the symmetry of the matter per cavity mode, the moonshine doubling 24/12, Bekenstein and ξ₀ as one formula; the sphere, the Fano centre and the outward spiral (§7.7.1k0b). Identification.

## §7.7.1k0c Three bidirectional throats and the time cone

257. [done] [L] [110] + [101] + [011] = (2, 2, 2) ∝ [111]; cos²([111], [110]) = 2/3, the angle arccos(1/√3) = 54.74°.
258. [done] [L] 6 + 4 + 2 = 12; Z_B + σ₁ = 10 = T₄ = h_ss(107) (107 ≡ 11 mod 12: ⌊107/12⌋ + 2 = 10). The fold distribution 107/3 ≈ 35.7 ≈ 35 and the time-cone readings are [out].

## §7.7.1k0d The Dirac spinor

259. [done] [L] The two Clifford blocks of B₂(167): the {0, 1} block has det −2, the {2, 11} block det −3, ratio 2/3; the antisymmetric part A of the chiral 4 × 4 block has A² = diag(−1/4, −1/4, −1, −1); the {0, 1} block of B₃(167) has det 0.
260. [done] [L] 56 = 7·8; |PSL(2, 7)| = 168 = 167 + 1; √(2·3) = √6.
261. [done] [L] h(ℚ(√−p)) at p = 167, 197, 263, 349 is 11, 10, 13, 14, summing to 48 = |Φ(F₄)| (the "four class numbers" of §7.2.5 item 32; the chapter's "11 + 10 + 13 + 14").
262. [out] γ⁵ as the golden pair, the mass as tension between expanding and contracting motions, confinement as expansion matching, the Dirac–Kerr–Fano–Hartnoll–Moore pentagon. Identification (the cited theorems are the authors').

## §7.7.1k0f 240 = 15 × 16

263. [done] [L] 240 = 15·16; 16·(1 + 2 + 12) = 16 + 32 + 192; 3·16 = 48; 12·16 = 192 = Tr(B₇(167)²) = 48·4; log₂ 16 = 4.
264. [done] [fix] The SO(10) 16 under SU(3) × SU(2) × U(1) is Q_L (6) + u_R^c (3) + d_R^c (3) + L (2) + e_R^c (1) + ν_R^c (1); the chapter lists only Q_L + u_R^c + L + e_R^c = 12 and then says "… actually 12 complex degrees of freedom, which is Z_A": the missing d_R^c and ν_R^c make 16. `Closing.sixteen`.
265. [done] [L] N₋(p) = 2, 6, 5, 11 at 167, 197, 263, 349 (the W = −1 dimensions), summing to 24; N₊ + N₋ = 15 at 167.
266. [out] "The 16 roots per curve are the generation / microstates", the shed as three generations, the core as gravity, the W-entropy thermalising 240 states, k_B = m_e(19/17)φ^{−47}, the chain 240 → 16 → 4 → 1/4 → 24 → 47, the effective microstates 2^{S(2)} and |ΔS|·16. Identification and numbers.

## §7.7.1k0h2 Backbones from the M₁ eigenvalues

267. [done] [L] With (e₁, e₂, e₃) = (11, −4, −6), the spectrum of item 199's corrected plane matrix: 2e₂e₃ + 2 = 50 = σ₂, e₁ + 2 = 13 = N₊, e₁ + e₃ = 5 = S, (e₁² − e₂² − e₃²)/3 = 69/3 = 23 = H(263); backbones 50/13, 9, 8·23 = 184, 50² − 5 = 2495; 337711 = 11²·2791.
268. [out] The bottom and top backbones 8180.04, 337711 from Z_A m_μ·56/17 + … (Freudenthal dressing); "the Lorentzian norm of the M₁ spectrum". Speculative.

## §7.7.1k0h3 Complex times from the spiral

269. [out] The spiral crossings t_n = r₀φ^{n/3}e^{2πin/3} do not give the scanned times (5–83% errors; the chapter's own negative); the phase families 0, 2π/3, 3π/4, π/13. Computation and identification.

## §7.7.1k0h The continuum limit

270. [done] [L] The Deligne floor at every level: for B₂(p) at every prime p every cuspidal eigenvalue satisfies |λ| ≤ 2√2, so the gap 3 − λ_max^cusp ≥ 3 − 2√2 = (√2 − 1)² = 0.1716; at q: (q + 1) − 2√q = (√q − 1)². This is the correct form of items 179 and 226: (√q − 1)² is the floor, and the printed 0.361 (167), 0.203 (349), … are the gaps above it.
271. [done] [L] Reflection positivity per level: L = (q + 1)I − B_q has nonnegative spectrum (the Perron eigenvalue q + 1 bounds the cuspidal ones).
272. [out] The 40-prime gap table (2.382 at 23, … 0.361 at 167, 0.203 at 349), the cuspidal ranges, Z(α) = H(p) + O(0.03), s₂ = 7.0982574503808. Computation.
273. [out] "The continuum limit is established … a quantum field theory with positive mass gap via Glimm–Jaffe"; "the Yang–Mills mass gap is the Deligne floor at q = 3, 0.536". Identification: the tree's Yang–Mills gap is a theorem on the 4D lattice at strong coupling (`RH.PatchWide.uniformGap_wide`, `RH.CurvatureGap.gap_ranges`), and the gap at weak coupling is open there (CLAUDE.md); the Deligne floor is a gap of the isogeny-graph Laplacian, a different operator.

## §7.7.1k The Kerr throat

274. [done] [L] h_ss(p) at the cascade primes 23, 67, 107, 167 is 3, 6, 10, 15, the triangular numbers T₂…T₅ (steps 3, 4, 5).
275. [out] r₀ = 1/√p, √(167/23) = 2.695 ≈ φ² (2.7%), the BPT radii as quark depths (log_φ 4 = 2.881, log_φ 9 = 4.566), the spiral table, φ^{23.5} ≈ m_t/m_u; the chapter's own correction that the ISCO does not define a plunging regime. Speculative.
276. [done] [L] Mean Ollivier–Ricci curvature of T_q(167): −0.175, −0.750, 0.233, 0.313 at q = 2, 3, 5, 7. **missing** (Ollivier). [fix?] §7.7.1f has most edges flat at q = 3 (κ(B₃) = 0 on five of six listed edges, "the transition flattens the curvature"), which does not sit with a mean of −0.750 at q = 3; one of the two tables is wrong or the six edges are unrepresentative. To decide with the computation.
277. [out] The entropy-cost ladder (−0.74, −0.83, −0.39, −0.04 bits). Computation.

## §7.7.2 The light quarks

278. [done] [L] Backbones 50/13, 9 = h^∨(F₄), 8·23 = 184; frustration amplitudes 82 = 120 − 38, 133 = dim E₇, −37 = −(6² + 1).
279. [done] [fix] "50/13 + δ_u = φ³ exactly, 9 + δ_d = φ⁴σ₁/n_c": δ = Σ_{k=1}^8 c_k/240^k is rational, so backbone + δ is rational, and φ³ = 2φ + 1, (4/3)φ⁴ are irrational; the equality can only be approximate. The sentence "an integer backbone plus a rational digit series produces an irrational golden power" is false for a finite series.
280. [done] [L] m_s/m_c = 11/149 = 33/447 with 149 = 144 + 5 = 32 + 112 + 5; 33 = Q_b[T⁹] and 447 = Q_b[T⁵] as coefficients of the orbit-b polynomial; 33 = 3·11, 447 = 3·149.
281. [out] c_{s,6} = −33 = −c_{d,1} (the s and d digit arrays are not printed); the up and the muon sharing N₊; the strange as the 2D → 3D quark. Not checkable / identification.

## §7.7.3 The heavy quarks

282. [out] m_c = Z_A m_μ + m_π/m₆ = 1275.2, m_b = Z_A m_μ·56/17 + b m_π/17² = 4180.0, m_t = Z_A m_μ·56·248/(17·6) − S m_π/(Z_A − 1) = 172570 MeV. Speculative (2495 = 50² − 5 is item 267).

## §7.7.4 The quark sector and the force structure

283. [done] [L] a_u + a_d = 82 + 133 = 215 = 5·43, a_d + a_s = 133 − 37 = 96 = 8·12, a_u + a_d + a_s = 178 = 2·89; 370 = 2·5·37; 36 = 3·12 = 6²; 72 = 40 + 16 + 16.
284. [out] Each quark "carries a force" (u: −β₁, d: E₇, s: the electron's 37, c: 23 and 11, b: −147, t: 72); 215/24·ζ(5) in Laporta–Remiddi; the Fradkin–Tseytlin slot 36. Identification.

## §7.7.5–7.7.6 The gauge group, three generations, leptoquarks

285. [out] Wilson's real form of E₈; three generations at the colour-root level, not Brandt triality (Jacobian signatures (1, 5, 10), (5, 17), (11, 17)). Identification and cited.
286. [done] [L] The E₈ roots ±e_i ± e_j with i ∈ {0, 1, 2}, j ∈ {3, …, 7} number 60 = 3·4·5 = |A₅|; their Gram matrix has eigenvalues 20 (×3), 12 (×5), 0 (×52), rank 8 (Σ vvᵀ = diag(20, 20, 20, 12, 12, 12, 12, 12)).
287. [done] [L] X₀(167) has no elliptic points (167 ≡ 11 mod 12: (−1/167) = (−3/167) = −1, so ε₂ = ε₃ = 0) and genus 1 + 168/12 − 2/2 = 14.
288. [out] Four leptoquark flavours (orbits of size 15 under C₃ × S₅), the Kerr latitude, the candidate mass scales; the chapter marks the scale open.

## §7.8 The prediction table

289. [done] [L] The signature integers: 11 = L₅ = m₃ = h(ℚ(√−167)) = the number of 𝔽₁₆₇-rational supersingular j; 13 = F₇ = h(ℚ(√−263)); 29 = L₇ = m₈ = h_ss(349); 10 = h(ℚ(√−197)); 48·16 = 768. (mod deg E₁₉₇ = 10 is **missing**: the curve.)
290. [out] The scoreboard (48+ observables, 39 within 1σ); the 19 integer mass identities (m_μ + m_π + m_K + 3m_p = 2m_τ); the Chamseddine–Connes–Marcolli relation at pole masses ≈ 8√3 M_W², 3^{1/4}. Speculative.
291. [done] [L] Q_a′(1) = 2·1 + 1 = 3; 3·54 + 3 = 165 = 3·5·11.
292. [out] The Yukawa dictionary (Tr k_u*k_u + k_d*k_d ↔ Q_b′(1), …), the chapter's own "structural, not yet rigorous"; the forward connections; the summary.
293. [out] §7.11's open problems, as the chapter lists them: the leptoquark mass scale, the a_τ measurement, the mass values in Lean (`MassFormula.lean`), the g-2 wobble, the Heegner rung.

---

## Found-table (12-31): item → Tom's statement → the tree's Lean → status

Searched by object, not by the chapter's words: the constraint matrix is chapter 6's `RH.AlphaDigits.cornerA`; the level
matrices are `RH.FillM8.c197, c263`, `RH.ThesisCh4.c349` with `Signatures.charpoly_197/263/349` and `dets`; the tower traces
are `RH.ThesisCh5.HeckeTable.tower_walks`; the class numbers `RH.ThesisCh4.Cascade.class_numbers` (Gross's `hurwitz12`);
the Fricke involution `Cascade.fixCount`; the orbit-b factor `RH.ThesisCh4.qbZ`, `cpZ_factor`; the colouring
`RH.ThesisCh4.plane` (= Dec30's `colour`); the golden vectors `RH.ThesisCh7.goldVec`; the Legendre symbol
`RH.CMCorners.legendre167`; the E₈ profile `RH.ThesisCh8.row_sum`; `E₁₉₇` is `RH.Connect.OrderLadder.E197`,
`RH.Connect.CoxeterFrobenius.numPoints`. "built" = `Vendor/Whole/Dec31/ThesisCh7/` (this pass); "port" = Tom's statement
under his name there; "joined" = the tree had it. Tom's files: `Framework/Brandt/…` in `intake/raw/thesis_lean_framework`
(most closed `by sage`, a `sorry`).

| item | Tom | tree Lean | status |
|---|---|---|---|
| 2 | — | `AlphaDigits.det_cornerA` (−768 = −48·16) | joined |
| 5–8, 10–14, 24 | `MassBackbones.*` (sage) | `RH.Thesis.Framework.Brandt.MassBackbones.*` on `Constants.σ`, `qbPrimeAtOne_grounded` | port |
| 17, 18, 40, 59, 63, 74 | `HadronSpectrum.proton_resolvent_L8_cancellation`, `ElectroweakBosons.goldstone_phonon_product` (sage) | `ThesisCh7.Backbones.orbit_b_values`, `HadronSpectrum.proton_resolvent_L8_cancellation`; `ThesisCh4.det_B` | built + port |
| 22, 104 | — | `ThesisCh7.Golden.golden_traces` | built |
| 23 | `MonsterFirstIrrep.*` (sage) | `RH.Thesis.Framework.Brandt.MonsterFirstIrrep.*` | port |
| 27, 64 | `HadronBackboneGaps.neutron_proton_digit_diff_sum` (sage) | `ThesisCh7.Particles.neutron_constraints`, `neutron_readings` | built |
| 29 | — | `Backbones.walk_counts`; `AlphaDigits.backbone` | joined |
| 30, 195 | — | `ThesisCh7.Roots.bridge_formula` on `ThesisCh8.row_sum`; `ThesisCh8.fourth_moment` | built (joined at k = 2) |
| 32, 261, 289 | — | `Backbones.class_numbers` on `Cascade.class_numbers`, `HeckeTable.rational_ssj` | joined |
| 33, 47, 157, 161 | `QuarkSector.confinement_cost` (sage) | `Backbones.sums_and_family` | built |
| 35 | — | `Backbones.pentagonal` | built |
| 36, 49, 152, 183, 274, 287 | `LeptonPhiDepth`, genus (ch5 ports) | `Backbones.genera_and_counts` on `Brandt.genusX0`, `supersingularCount` | joined |
| 37 → 91 | — | `Particles.alpha_re_gi` (`Re g_α(i) = −145`) | fix, built |
| 41 | — | `ThesisCh7.Levels.nb6_levels` (`Tr T₆₄ = 85, 84, 115`, so `N_B6 − 11 = 74, 73, 104`) | fix, built |
| 42 | `Chapter6.D4_167_eq_roots_E8` | `ThesisCh6.FrameworkAlpha.D4_167_eq_roots_E8` | joined |
| 44–46, 51, 53–54, 61–62, 76, 79–80, 84, 86–88, 90, 122, 173 | `HadronBackboneGaps.*` (sage) | `ThesisCh7.Particles.*` (every vector `A c` decided on `cornerA`) | built |
| 48, 89, 159 | — | `Backbones.lucas_fib`, `subtracted_primes` | built |
| 49 (σ₂(197)) | — | `Particles.sigma2_197` on `HeckeTable.tower_walks` | joined |
| 55 | — | `ThesisCh7.Remaining.orbitb_sigma2` on `ThesisCh6.Sectors.spec_sum`, `sum_pow_spec167` | built |
| 57 | — | `ThesisCh7.Braid.{braid_square, braid_central, toSL2, toSL2_surjective}`; `ThesisCh7.BraidKernel.{nf_exists, nontrivial, kernel_iff_centre, centre_iff}` (normal form and ping-pong) | built |
| 65, 146 | — | `ThesisCh7.Points.{points_263, points_349, traces}` on `CoxeterFrobenius.numPoints` (kernel count, 825 s) | built |
| 255 | — | `CoxeterFrobenius.trace_59_vendored` (`a₅₉ = 0`) | joined |
| 67, 69, 77 | `HadronSpectrum.*` (sage) | `RH.Thesis.Framework.Brandt.HadronSpectrum.*` | port |
| 70, 114 | — | `ThesisCh7.Spectral.heegner_symbols` on `CMCorners.legendre167_eq` | built |
| 71 | Tom's receipt 110f (g₆ itself); `RH.GrossLattice` (`Lam1 m`, `grossQ`); `MaximalLam0`; `Gross23` | `RH.ThesisCh7.Kohnen` | built on the table; Gross's lattice sum waits on the other 13 left orders |
| 72 | — | `ThesisCh7.Levels.{factorisations, reflection_table}` on `Signatures.charpoly_197/263/349` | built |
| 75, 271 | — | `ThesisCh5.DiracKernel.ker_dE`, `ThesisCh4.eigenvalue_bound` | joined |
| 82 | `ElectroweakBosons.higgs_base_conversion` | `Backbones.za_from_roots` | built + port |
| 93–95 | — | `Spectral.golden_remainders`, `rem_of_aeval`, `remainder_norms`; `GoldenDet.{golden_det, lepton_dets}` | built |
| 96, 102 | — | `Golden.golden_units` (Mathlib) | joined |
| 98, 145, 148, 151, 154 | `LeptonPhiDepth.*` (ch5 ports) | `Backbones.lepton_integers` | joined + built |
| 101, 109, 110 | — | `Golden.gram_shape`, `trace_form_gram` | built |
| 103, 105, 111 | — | `Golden.full_height_below`, `abs_one`, `product_second_derivative` | built |
| 108 | — | `ThesisCh7.GoldenPID.isPrincipalIdealRing` (Mathlib `QuadraticAlgebra ℤ 1 1`, norm-Euclidean) | built |
| 119, 144 | — | `Golden.height_cosh` | built |
| 120, 123, 127–129, 131–132, 139–140, 216 | — | `Golden.twist`, `resolvent_mode`, `partition_mode`, `change_of_variables`, `occupation`, `occupation_form`, `temperature`, `critical_line`, `electron_anchor_cos` | built (128 = chapter 6 item 12) |
| 124, 137, 150 | — | `ThesisCh7.Potential.{potential_deriv, F_deriv, mode_deriv, phase_deriv, implicit_step, s_deriv, s_deriv_form}` | built |
| 130, 141 | — | `Remaining.{flip_orbits, orbit_occupation}` (π_d at 263, 349 from the traces); `Remaining.{hy, hy', hy_deriv, hy_first, hy_second, hy_167}` | built (the full rearranged series identity is not stated) |
| 125, 134 | — | `Spectral.electron_anchor` (det(I − B₂(197)) = −24, P′(1) = −4, −1/6) | built |
| 135, 291 | — | `Backbones.log_derivative_at_one` (127/94) | built |
| 138 | — | `ThesisCh7.Potential.ward_tangent_rows` | built |
| 142, 143 | — | `Golden.gauss_fixed`, `fib_matrix`, `automorphy`, `mobius_jacobian`; `Remaining.era_limit` (φ³/5) | built |
| 155 | — | `Thesis.Ramanujan167.ihara_root_on_circle_vendored` | joined |
| 156, 257 | `color_time_cos_sq_two_thirds` | `ThesisCh4.SmallItems.diag_cos_sq`, `diag_sum`; Dec30 `TopPair.colour_time_two_thirds` | joined |
| 160 | — | `Backbones.subtracted_primes` | built |
| 163 | `DiracResonance.*` | `RH.Thesis.Framework.Brandt.DiracResonance.*` (ch5 port) | joined |
| 165, 180 | `LeptonDegreeLadder.*`, `LeptonG2ForcedDegree.*` (sage) | `RH.Thesis.Framework.Brandt.LeptonDegreeLadder.*`, `classnums_grounded`; `Backbones.degree_ladder` | port |
| 169, 172, 176 | — | `Golden.g2_polynomial` | built |
| 175 | — | `Golden.g2_polynomial`; `Remaining.{stationarity, reversal}` | built |
| 179, 226, 270 | `YangMills.mass_gap_positive_at_q*` (ch5 port) | `Golden.misc` (`(q + 1) − 2√q = (√q − 1)²`); `Ramanujan167.brandt167_ramanujan_vendored` at 167 | fix, built |
| 181 | — | `Backbones.lepton_fields` | built |
| 185 | `PMNSAngle.*` (sage) | `RH.Thesis.Framework.Brandt.PMNSAngle.*`, `dets_grounded`, `pmns_ratio_grounded` on `Signatures.dets` | port |
| 186–192 | `WeakMixingAngles.*` (sage) | `RH.Thesis.Framework.Brandt.WeakMixingAngles.*`, `grounded` (σ₂(263) = 72, Q_b(1), Tr B₃² = 72) | port |
| 194, 236 | — | `Golden.chebyshev`; Niven in `ThesisCh6.Characters.rational_satake` | built + joined |
| 197–199, 201 | — | `Spectral.plane_matrix`, `plane_spectrum`, `printed_plane_matrix`, `walk_matrices` | fix, built |
| 203 | — | — | fix (4, 6, 11 > 2√2; no Lean needed) |
| 206–208 | — | Dec30 `QuarkDynkin.pair_edges`, `meson_red_blue`, `meson_red_green`, `meson_green_blue`, `core_undirected` | joined |
| 209 | — | `QuarkDynkin.meson_red_green` ((X − 1)(X³ − 5X² + 6X − 1): 4cos²(kπ/7)) | fix, joined |
| 210, 211 | — | `QuarkDynkin.baryon_circuit`; `Golden.baryon_roots`, `baryon_ratio_not_sqrt_pi` | fix, joined + built |
| 212 | — | `ThesisCh4.core_det` (21), `CharPoly.krein_signature` (8⁺, 7⁻), `core_charpoly`; `Remaining.core_signature` (6⁺, 6⁻, twelve simple real roots) | built |
| 213 | — | — | out (3¹² colourings) |
| 214 | — | `Spectral.plane_matrix`, `strong_planes`; `Levels.compression_ladder`, `compression_numbers` (q = 5, 7, 11, 13) | built |
| 218–221, 223 | — | `Spectral.transition_traces`, `strong_planes` | built |
| 222 | — | `Spectral.transition_planes` | fix, built |
| 224 | — | `Spectral.transition_golden`, `two_phi_sub_one` on `GoldenAngles.golden_values` | built |
| 228, 276 | — | `ThesisCh7.Ollivier.{certified, means, chapter_edges}` (112 integer plan + dual certificates, Bellman metric, `bellman_unique`, `dual_bound`) | fix, built |
| 229 | — | `Golden.zeta_neg_one` (Mathlib Bernoulli) | built |
| 231, 233, 247, 249 | — | `Golden.misc` | built |
| 235, 251, 253–254, 258, 260, 263 | — | `Backbones.misc` (Tr B₇² = 192 from `HeckeTable.hecke_traces`) | built |
| 237 | — | `Golden.seven_not_sqrt_int` | fix, built |
| 239, 240 | — | `Spectral.photon_closed`, `kernel_is_photon` (certificate `Ncert`) | built |
| 241 | — | `Golden.phase_closes_somewhere`, `phase_closes_iff` | fix, built |
| 243 | — | `Backbones.curvature_periods` on `HeckeLadder.R` | built (R(13) = 136 entered as a number) |
| 245 | — | `Remaining.atkin_lehner` | built |
| 246 | — | — | fix (no Lean) |
| 259 | — | `Spectral.clifford_blocks` | built |
| 264 | — | — | fix (no Lean) |
| 265 | — | `Backbones.w_odd` on `Cascade.fixCount` | built |
| 267, 278, 283 | `QuarkSector.*` (sage) | `RH.Thesis.Framework.Brandt.QuarkSector.*`; `Backbones.quark_integers` | port |
| 279 | — | `Golden.golden_power_irrational` | fix, built |
| 280 | — | `Backbones.strange_ratio` (Q_b[T⁹] = 33, Q_b[T⁵] = 447) | built |
| 286 | `QuarkSector.leptoquark_count`, `leptoquark_gram` | `ThesisCh7.Roots.leptoquark_count_gram` on `e8RootsDbl` | built + port |
| [out] | 1, 3, 4, 9, 15, 16, 19–21, 25–26, 28, 31, 34, 38–39, 43, 50, 52, 56, 58, 60, 66, 68, 73, 78, 81, 83, 85, 92, 97, 99–100, 106–107, 112–113, 116–118, 121, 126, 133, 136, 147, 149, 153, 158, 162, 164, 166–168, 170, 174, 177–178, 182, 184, 193, 196, 200, 202, 204–205, 215, 225, 227, 230, 232, 234, 238, 242, 244, 248, 250, 252, 256, 262, 266, 268–269, 272–273, 275, 277, 281–282, 284–285, 288, 290, 292–293 | Tom's numerology arithmetic where it exists | no Lean |

**The chapter's corrections** (each built as a theorem or checked against the tree): 41 (`N_B6` at the lepton levels is `85, 84, 115`, not `110, 96, 132`), 228 (at `q = 3` the listed pairs are not edges of the `T₃` graph; no flattening), 276 (the mean curvatures are `−10/57, −1/32, −1/45, 1/6`, the sign flips between 5 and 7), 91 (`Re g_α(i) = −145`), 179/226/270
(`(√q − 1)²` is the floor, not the printed gaps), 197 (the loop at 14), 199 (the plane matrix needs the loop for `11, −4, −6`),
203 (the plane eigenvalues lie outside the band), 209 (`(2cos π/7)²`, not `φ² + φ⁻²`), 211 (`(1 + √13)/2`; the ratio is not
`√π`), 222 (blue's in-plane `Δ` carries a `1`), 237 (`2cos π/7` is not a square root of an integer), 241 (phases close at
`t = 2πik/μ`), 246 (`tW(t) = −1/N` for every `t`), 264 (the 16 needs `d_R^c`, `ν_R^c`), 276? (the mean curvature at `q = 3`
against §7.7.1f's flat edges, to decide), 279 (a finite digit sum is never `φ³`).
