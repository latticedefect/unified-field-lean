# Thesis chapter 12 (September text, `df9e46f0c`) into Lean: every exact statement, derivation and piece of physics logic, section by section

Tom, 2027-01-01: chapter 12 mined the way chapters 4–11 were ("the agent who read it does it"; "join and not just build"; "not by name, by related field concept").
Source: `thesis_final/12_cosmology_gravity/chapter.md` at `new-physics@df9e46f0c` (commit of 2026-09-25 05:02 UTC; the file's next commits are 2026-10-03 onward, so this is the September text before the rewrite). 2,848 lines, read whole.
Saved (ignored, never committed: `.git/info/exclude` line 60) at `docs/thesis_ch12_cosmology_gravity_september_2026-09-25.md`.
Tom's Lean for it: `intake/raw/thesis_lean_framework/Framework/Cascade/{GoldenSpectrumGravity, GravitationalFixedPoint, ThermalShellDepth, CosmologicalConstant, SpectralIndex}`, `Substrate/SterileRootsDarkMatter`, `Alpha/BekensteinAtVacuum` (integer identities; their `by sage` is `sorry`, re-proved here).

**Speculative.** Every α, α_G, m_Pl, G, k_B, η_B, u_Λ, Ω value compared with measurement, the BFT dark-matter mass, `n_s`, `Σm_ν` and the Hubble number of this chapter is a speculative reading (Tom 2026-12-29 on α and mass work): marked **[spec]**. What is built is the exact arithmetic, the operator facts and the conditional cosmological algebra under them.

Marks: **[done]** proved in `Vendor/Whole/Jan01/ThesisCh12/` or joined to the tree's theorem by name · **[join]** the tree already has it, named here · **[L]** exact statement · **[D]** derivation · **[P]** physics logic · **[spec]** speculative numeric reading · **[out]** framing, citation or identification with no mathematical content to prove · **[corr]** a correction to the chapter · **[open]**.

Files (built, `Vendor/Whole/Jan01/ThesisCh12/`): `TreeJoins.lean` (TJ), `Stencil.lean` (St2), `Closing.lean` (Cl), `Moments.lean` (Mo), `Maxwell.lean` (Mx), `Stiffness.lean` (St), `TimeMirror.lean` (TM), `KreinGas.lean` (KG), `Bounce.lean` (Bo), `FreeFloor.lean` (FF), `FieldEq.lean` (FE), `Numbers.lean` (Nu), `Joins.lean` (Jo), `Axioms.lean`.

## Status (2027-01-01)

Of 242 items: **147 done** (built in `Vendor/Whole/Jan01/ThesisCh12/`, 120 `#print axioms` in `Axioms.lean`, all within `propext`,
`Classical.choice`, `Quot.sound`; the build of `Vendor.Whole.Jan01.ThesisCh12.Axioms` passed), **17 joined by name** to the tree,
the rest **[out]** (framing, cited theorems, identifications), **[spec]** (numerical matches with measurement) or **[open]**. Joins
record §785; `docs/ARCHITECTURE.md` Gravity folders line. Not committed.

**Corrections to the chapter** (beyond its own, which the Lean confirms: items 84, 146, 194, 195, 204, 209, 235):
- item 91: the 13 new modes of `BrandtModule(167, 2)` split `7 (+1) + 6 (−1)` under the tree's flip (`RH.EdgeModes.net167_split`) and
  `6 (+1) + 7 (−1)` under the chapter's `T₂`; two operators, one total 13, and `42 − 6 = 36` holds for the chapter's.
- item 211: the chapter's orbit-b `4 + 8` is the top four by value; the tree's `4 + 8` (`RH.ThesisCh4.OrbitThreshold`) is by `|λ| ≷ 2`
  (two positive, two negative above). Different splits.
- item 119: the §12.1.6 table's `H²` row is `100(x⁻³ − x⁻⁶)`; the unit is not stated.
- item 106: the §12.1.5 summary numbers two items "7.".

**Open after 01-01** (closed the same day: 16, 30, 149, 158, 159, 167, 170, 171, 173, 235; 175 theorems in `Axioms.lean`). [corr, 01-01 later] I had listed 68, 123, 157, 177 as open for want of definitions; the tree has them (`Dec29/TorsionBounce`, `Dec30/ShannonGravity/{LatticeStiffness, FlipIsJ}`, `Dec30/ThesisDirac/{SiteEquation, NearSites, TwoFields}`, `Dec25/HoleQuasicrystal`), joined in `TreeJoins.lean`; what is left of each is named at its row: the Brandt-derived stiff source (123), the spin-sector square (68), irreducibility of `Q_b` over `ℚ(√5)` (149), the
projected fourth moments and the five radius classes (171, 173), the covariance trace `27/121` (235), the tensor identities of
receipts 191–194 (158, 159, 167), the stencil remainder (170), the windowed operator (177), the rank-four Gram `167²` (30),
`N_{B₂} = 20` (16). Tom's Lean for the chapter (`Framework/Cascade/…`, `by sage` = sorry) is superseded item by item above.

## §12.0–12.1.1 The question, the cascade

1. [out] Gravity as the dimension-reducing force; cascade `24 → 16 → 8 → 3+1`; gravity produces spacetime. Identification.
2. [out] `[111]` as compression axis, time arrow, ABC chirality, photon mode ("why gravity bends time"). Identification (ch. 4 §4.6.2).
3. [L] Cascade dimensions: `24 = 3·8`, `16 = 2·8`, `8`, `3 + 1`. Nu `cascade_dims`.

## §12.1.2 Depth hierarchy

4. [done] `214 = 2 n_e`, `n_e = 107`. Nu `depth_double`; tree `RH.ThesisCh4` (FrameworkJoins2 `gravity_depth`) if present. **Built:** Nu `depths`. **Stiffness join (Tom 01-01 "we just defined lattice stiffness"):** St `electron_rung`: `214 = 2·107` is the exponent of shear/squeeze at rung 107.
5. [done] `n_e = 107 = Z_A·n_c² − 1 = 12·9 − 1`; `107` prime. Nu `ne_formula`. **Built:** Nu `depths`.
6. [spec] `φ^{−107} ≈ 10^{−22}`; `α ∝ φ^{−107}`.
7. [done] [spec] Hashimoto phase at `q = 7`: `cos²θ = 25/28`, at `q = 2`: `1/8`; `γ = 2√7/5 = 1.058`, `γ_EM = 2√2`. Arithmetic Nu `hashimoto_numbers` (`25/28 = S²/28`, `(2√7/5)² = 28/25`, `(2√2)² = 8`). **Built:** Nu `kerr_cft_8d`.
8. [join] Golden factor `T² + T − 1` has roots `1/φ`, `−φ`. join `RH.ThesisCh4.CharPoly` (`gp`, `gm` roots), tree `Real.goldenRatio` lemmas.
9. [done] Lepton expansion depths `Z_A − 1 = 11`, `Z_A + Z_B − 1 = 17`. Nu `lepton_depths`. **Built:** Nu `depths`.
10. [done] `α_G = φ^{−214}·S²/n_c³`, prefactor `25/27`, `27 = n_c³ = |det B₂(167)|`. Nu `alphaG_prefactor`; join `RH.ThesisCh4.Spectrum167.det_B` (det = −27). **Built:** Jo `det_over_three` (join `det_B`), Jo `ps_energy_27`.
11. [spec] `φ^{−214}·25/27 = 1.7507·10⁻⁴⁵` vs `1.7518·10⁻⁴⁵` (0.0611 %).
12. [spec] `m_Pl = m_e φ^{107} √(27/25) = 1.22126·10¹⁹ GeV` (0.03 %).
13. [done] `α_G = (m_e/m_Pl)²` inverts to `m_Pl = m_e·φ^{107}·√(27/25)` (exact algebra, positive reals). Nu `planck_from_alphaG`. **Built:** Nu `planck_from_alphaG`.
14. [out] Three routes to one scale (double copy, Sakharov, BTV running). Identification.
15. [done] `8π = 4π·2`; cutoff moments `1/(2n)`: `f(0)/f₂ = (1/4)/(1/2) = 1/2 = Z_B/Z_A`. Nu `eight_pi_split`, `moment_ratio`. **Built:** Nu `photon_cost`.
16. [done] `a₂ = N_{B₂} = 20` (Ch11 §11.6.8c). join: tree `N_B2`? (FrameworkJoins: `nb2`) — search; Nu `nb2_is_20` from `B₂²` trace: `tr B² = 3·15 + ...`. See item 16 status. **Closed 01-01:** Cl `nb2_table`: `N_{B₂}(B_q) = σ₂ − qH = 20, 27, 61, 87` on the tree's `B_q(167)`; [corr] Ihara's count is `σ₂ − (q+1)H = 5` (`ihara_two`).
17. [join] Thermal rung `−L₈ = −47`; `L₈ = 47`. join `RH.ThesisCh4.FrameworkJoins2.lucas_8_eq_47`, `Thm_Thermo47_lucas_values`.
18. [done] `L₈ = (1/φ)⁸ + (−φ)⁸` (the orbit-a Galois power sum). Nu `lucas_eight_golden`. **Built:** Nu `sigma4_and_L8`.
19. [spec] `η_B = [σ₁ + n_c/(4Z_A)]φ^{−47}` (0.09 %), `k_B = m_e c²(19/17)φ^{−47}` (0.25 %).
20. [done] `|V_cb| = 47/1152 = L₈/(Z_A²·rank)`, `1152 = 144·8`. Nu `vcb`. **Built:** Nu `counts`.
21. [done] `L_{2n} = Tr(φ^{2n}) = φ^{2n} + φ^{−2n}`. Nu `lucas_even_trace`. **Built:** Nu `lucas_binet`.
22. [done] `tr(B₂(167)^{2n}|odd) = L_{2n}`: on the golden (Frobenius-odd) plane the eigenvalues are `1/φ`, `−φ`. Nu `odd_trace_lucas` (from the golden eigenvalues; join `RH.ThesisCh7.H167.h167` for "odd = golden plane"). **Built:** Nu `odd_power_sum`; join `RH.ThesisCh7.H167.h167`.
23. [L] Néron–Tate form `Tr(w x²)` at `x = φⁿ`, `w = 1` gives `L_{2n}`; norm form `N(x)Tr(w) = ±Tr(w)` is not a height. Nu `trace_form_height`, `norm_form_sign`.
24. [P] A lepton mass is one place's component, the asymmetry the sum over both places. Identification.
25. [done] `47 = L₈` is the height of rung 4; the height of rung 47 is `L₉₄ = 44140595050111976643`. Nu `lucas_94`. **Built:** Nu `lucas_fib`, `lucas_94`.
26. [done] `N(φ^{−47}) = −1` (odd exponent); `φ^{−47} = φ^{2n}` at `n = −23.5`. Nu `norm_phi_odd`. **Built:** Nu `norm_phi_odd`, `half_depth`.
27. [done] `65/16 = σ₁ + n_c/(σ₁ Z_A) = S·N₊/σ₁² = 5·13/2⁴`; `4 + 3/48 = 65/16`. Nu `eta_prefactor`. **Built:** Nu `budget`.
28. [done] `19 = H(167) + σ₁ = 15 + 4`, `17 = H(197)`. Nu `kB_prefactor`; join `RH.FillM8.good197_vendored` (17 cells). **Built:** Nu `budget`.
29. [done] `214 − 47 = 167`, `214 + 47 + 1 = 262 = 263 − 1`; signed span `214 − (−47) = 261`. Nu `mirror_identities`. **Built:** Nu `depths`.
30. [done] Corner Gram `G = [[2,1],[1,84]]`, `84 = n_e − (L₈ − 1)/2`, `det G = 2n_e − L₈ = 167`; rank-four determinant `167²`; a unimodular change takes `G` to `[[84,167],[167,334]]`. Nu `corner_gram`. **Built:** Nu `corner_gram` (the rank-four `167²` not built). **Closed 01-01:** Cl `gram_four`, `block_min`: `det = 167²`, minimum 2 at `±e₁, ±e₂` only.
31. [done] `c₅ = −(σ₂ + L₈)`, `c₈ = −26 = 2n_e − 240`. Nu `c8_value` (σ₂ value from the tree's trace of B²: see 16). **Built:** Nu `depths`.
32. [out] Cost per flip `−log u = n log φ`, `x_q(s) = q^s + q^{1−s}`; cell extremal, Hawking temperature zero, no bath. Wording note.
33. [done] `196883 = 47·59·71`. Nu `monster_47`. **Built:** Nu `counts`.
34. [done] `47 = a₁₇(E₁₉₇)² − 17 = 8² − 17`. Nu `sym2_47` (the value `a₁₇ = 8` is the chapter's; arithmetic only). **Built:** Nu `counts`.
35. [L] Erdős–Kac falsification: `ln ln N = 47` needs `N = e^{e^{47}}`. [out] (no content beyond the definition).
36. [done] `a₄₇(f₆) = 7` (47 inert in ℚ(√5): `47 ≡ 2 mod 5`). join `RH.ThesisCh4.HeckeLadder.golden_hecke_table` (`B₄₇ = 7` on the golden plane); Nu `inert_47`. **Built:** Jo `golden_a47_a11`, Nu `counts` (`47 % 5 = 2`).
37. [done] `5 + 11 + 47 = 63 = 7·9 = b·h^∨(F₄)`; `3·4 + 3·5 + 4·5 = 47`. Nu `closure_primes`. **Built:** Nu `counts`.

## §12.1.3 The factor of 2

38. [out] AHH–O'Connell rapidity doubling `w → 2w`; `(1 + q̄·s/(2Sm))^{2S} → e^{q̄·a}`. Cited theorem; identification with `n_e → 2n_e`.
39. [L] `(1 + x/n)ⁿ → eˣ` (the classical limit of the spin factor). join Mathlib `Real.tendsto_one_plus_div_pow_exp`.
40. [out] GOV `J = 2S`; total `2·2 = 4`. Open problem (one or two factors of two). **Stiffness join (Tom 01-01 "we just defined lattice stiffness"):** for the stiffness route the 2 is the square of the metric: shear stiffness `2/y²` (`shear_stiffness`), `y² = φ^{2n}` on the golden rung; St `rung_stiffness`.
41. [done] UV cutoff shared: `√Z_A = 2√3`; `(1 + x/Z_B)^{Z_B}` expansion `e^{x − x²/(2Z_B) + …}`, `2Z_B = Z_A`. Nu `uv_cutoff` (`(2√3)² = 12`, `2·6 = 12`). **Built:** Nu `kerr_cft_8d`.
42. [out] Witten `c = 24`, `Z = j − 744`; Kerr/CFT `c_L = 12 J/ħ`. Cited.
43. [done] `c_moonshine/c_Kerr = 24/12 = 2`. Nu `central_charge_doubling`. **Built:** Nu `counts`.
44. [done] 8D cell per plane `c_i = Z_A J_i/(n_c S) = 4J_i/5`; `2πT_i = n_c√S = 3√5`; `J_i = 15` gives `c_i = 12`; `S_BH = 2πJ_i/√S`. Nu `kerr_cft_8d`. **Built:** Nu `kerr_cft_8d`.
45. [out] Brown–Henneaux `c = 3ℓ/(2G)`. Cited.
46. [join] Eichler: `tr B_n = Σ_s H₁₆₇(4n − s²)`. tree `RH.Gross23.hurwitz12`, `RH.ThesisCh4.Cascade.fricke_fixed_hurwitz`; the trace formula at 167: search `BrandtEichlerTrace` (intake port). [join in part]
47. [out] Moore attractor mechanism, `c_grav = 2c_gauge`. Cited + identification.
48. [done] `Σ h(ℚ(√−p)) = 11 + 10 + 13 + 14 = 48` at `p = 167, 197, 263, 349`. join `RH.ThesisCh4.Cascade.class_numbers` (`h(−167) = 11`, `h(−788) = 10`, `h(−263) = 13`, `h(−1396) = 14`); Nu `moore_sum`. **Built:** Jo `moore_sum`.
49. [done] `48 = |Φ(F₄)| = |2O| = 3·16 = σ₁·Z_A`; `−768 = −48·16`. Nu `forty_eight`. **Built:** Nu `counts`.
50. [out] Three-layer table (Maloney–Witten ensemble, attractor flow, level 167). Identification. The attractor property of the Ricci flow (28/28 at 167) is ch. 4 §4.6.7 (join `RH.ThesisCh4.FlowLemmas`).
51. [out] Witten 2026 inexact reconstruction. Cited.
52. [P] Vertex-content: Heegner discriminants label vertices; 9 vertices with several discriminants. Identification (ch. 5 §5.2.3).
53. [join] Algebraic moduli: orbit-a in ℚ(√5), orbit-b degree 12, ss `j` in 𝔽₁₆₇ or 𝔽₁₆₇². join `RH.ThesisCh4.CharPoly` (factorisation), `Vendor/Whole/Dec18/TurokCmHartnollMp/SupersingularJ` (`jss`).

## §12.1.3b The time mirror (Atkin–Lehner)

54. [join] `[W, T₂] = 0` at 167. join `Theorems/Thm_RH_Thesis_Ramanujan167_frob167_comm`, `RH.FillM8.BrandtCert.Good` (the `fr` field commutes with `B` at every level).
55. [done] The Frobenius-odd space of `B₂(167)` is exactly the golden plane; the 13 others are even. join `RH.Connect.BrandtGolden.frob_minus_space_vendored`, `RH.ThesisCh7.H167.frob_odd`. **Built:** TM `cross_table`.
56. [join] The eigenvalue table (3; twelve orbit-b; `1/φ`, `−φ`). join `RH.ThesisCh4.CharPoly.charpoly_roots`, `RH.ThesisCh4.OrbitThreshold.orbitB_roots`; values [spec/numeric].
57. [P] "Chirality is time-antisymmetry". Identification on item 55.
58. [done; the whole flow on the network: `RH.NightQuantum.NetworkKO.dirac_flow_reversed`, join 1033] Antiunitary `Θ U_s Θ⁻¹ = U_{−s}` for `U_s = e^{−isA}`, `A` real symmetric, `Θ` complex conjugation. FE `conj_reverses_time` (matrix exponential: `conj(e^{−isA}) = e^{isA}`). **Built:** FE `conj_reverses_time`.
59. [done] `J_g = [[0,−1],[1,0]]`, `J_g² = −I`. KG `jg_sq`. **Built:** KG `jg_sq`.
60. [L] Time reversal sends `ω_g ↦ −ω_g` (`φ(s) ↦ φ(−s)`). KG `omega_reverse` (derivative of `s ↦ f(−s)`).
61. [done] Locking `(I − P_g)Ω = 0` ⇔ `Ω ∥ n̂_g`. FE `lock_iff` (projector on a unit vector). **Built:** FE `lock_iff`.
62. [done] `u = (1,−1,0)`, `v = (0,1,−1)`: `q × q̇ = (aḃ − bȧ)[111]` for `q = au + bv`. KG `colour_cross`. **Built:** KG `colour_cross`.
63. [done] Colour balance: `c = c̄·1 + c_⊥`, `1ᵀc_⊥ = 0`. KG `colour_balance`. **Built:** KG `colour_balance`.
64. [done] The oriented area of the imbalance plane is invariant under the 3-cycle and odd under a reflection. KG `area_cycle`, `area_reflect`. **Built:** KG `area_cycle`, `area_reflect`.
65. [L] Tetrahedral compression `dc/ds = −(2/3)[111]`. [out] (a stated rate of a cited model).
66. [done] `V_⊥ = (κ/6)Σ_{i<j}(J_i − J_j)² = (κ/2)Jᵀ(I − P₁₁₁)J`; `∂V_⊥/∂J = 0` ⇔ `J₁ = J₂ = J₃`. KG `shear_square`, `shear_kernel`. **Built:** KG `shear_square`, `shear_kernel`.
67. [done] Every `S₃`-equivariant flow preserves the equal-spin line. KG `equivariant_line` (a permutation-equivariant map sends `(t,t,t)` to a fixed vector of every permutation, hence to the line). **Built:** KG `equivariant_line`.
68. [done] Spin-sector square from the scalar/Maxwell action; golden rate = Kerr angular potential. Open (chapter). **Joined to the tree (Tom 01-01, "we have this … search"):** TJ `chiral_is_flip` (`J_g` = the tree's flip `crossM` = `−i·2J`, `FlipIsJ.flip_is_J`; it swaps the horizons, `flip_swaps_horizons`), `shear_square_is_coupling`, `equal_spin_is_rest` (`V_⊥ = (κ/6)·` the lattice coupling `RH.GravityLaw.ManyPoints.coupling` on three points of the squeeze axis; squeeze stiffness 2, `LatticeStiffness.squeeze_stiffness`). Left: the golden rate as Kerr's `Ω`. **Rest closed (Tom 01-01, "close the rest, search the tree first"):** TJ `golden_rate_is_kerr`: at the golden rung `q = φ^{2n}` the tree's `ErgoHecke` hole has `2r₊Ω_H = 2/(φⁿ + φ⁻ⁿ)` (the walk's contraction, `contraction_eq_rotation`), and at the first rung `r₊Ω_H·(1/φ + φ) = 1` with `1/φ + φ = √5` the commutator's coefficient: the golden rate is the Kerr angular potential's inverse.
69. [done] `[B|_{V_g}, J_g] = −√5·[[0,1],[1,0]] ≠ 0`. KG `golden_commutator`. **Built:** KG `diag_comm`, `golden_commutator`.
70. [done] Photon `λ = 3` is `W = +1` at every level: the constant vector is fixed by every permutation and `B·1 = 3·1`. TM `photon_even` (level-free on `BrandtCert.Good`). **Built:** TM `photon_even`.
71. [done] `N₋ = 2, 6, 5, 11`, `N₊ = 13, 11, 18, 18` at 167, 197, 263, 349 (dimensions of the `W = ∓1` spaces). TM `sector_dims` from the level-free `odd_finrank`/`even_finrank` and `RH.ThesisCh4.Cascade.fricke_fixed` (fixed cells 11, 5, 13, 7). **Built:** TM `odd_finrank`, `even_finrank`, `dims_eq`, `counts`, `sector_dims`.
72. [done] `Σ N₋ = 24 = 2Z_A`; `Σ N₊ = 60 = |A₅| = n_c σ₁ S`; `24 + 60 = 84 = Z_A·b`. TM `sector_sums`. **Built:** TM `sector_sums`.
73. [P] 24 = Leech dimension = Witten `c` = `|2T|`; 60 = icosahedral group. Identification.
74. [done] [out] Factor-of-2 catalogue (288 Schwinger, 38 = 19 + 19, Born rule, Connes' `2k² = 32`). Readings; arithmetic `2·144 = 288`, `2·4² = 32` Nu `twos`. **Built:** Nu `counts`.
75. [P] BFT CPT-symmetric universe as the `W = ±1` decomposition. Identification.
76. [done] `N₊ − N₋ = 11` at 167. TM `asymmetry_table`. **Built:** TM `sector_sums`.
77. [out] Double copy = reflection in time (Born, double copy, BFT). Identification.
78. [done] `N₊ − N₋ = 11, 5, 13, 7`; `Σ = 36 = Z_B² = n_c Z_A`. TM `asymmetry_table`, `asymmetry_sum`. **Built:** TM `sector_sums`.
79. [P] 36 = BTV FT scalars. Identification.
80. [done] `{11, 5, 13, 7}` sorted `{5, 7, 11, 13}`. TM (part of `asymmetry_table`). **Built:** TM `sector_sums`.
81. [done] `tr(W_p T₂) = 6, 5, 6, 13`, `Σ = 30 = h(E₈)`. join `RH.ThesisCh4.fricke_traces`; TM `chord_30`. **Built:** TM `chord_30`.
82. [done] `Tr(T₂|W=+1) = 5, 3, 4, 8` (sum 20), `Tr(T₂|W=−1) = −1, −2, −2, −5` (sum −10). TM `sector_traces` (from `fricke_traces`: `(tr ± tr(TW))/2`). **Built:** TM `sector_traces`.
83. [done] `Tr(T₁₁|W=−1) = 0` at 167 (`a₁₁(f₆) = 0`). join `golden_hecke_table` (`B₁₁ = 0` on the golden plane). **Built:** Jo `golden_a47_a11`.
84. [corr] The Gram-uncorrected script prints `tr(W_p T₂)` under the sector-trace label (the chapter's own correction, confirmed by item 82).

## §12.1.4 BTV fixed point

85. [done] `β_{Λ/G} = β₁ = β₂ = β₃ = 0` forces `n_{1/2} = 4n₁`, `n₀' = 3n₁`, `n₀ = 0`. [out] cited (BTV 2025). The consequences: at `n₁ = 12`: `48, 36, 0`. Nu `btv_counts`. **Built:** Nu `btv`.
86. [P] FT scalars = Turok's dimension-zero scalar. Identification.
87. [done] `n₁ = 12 = 8 + 3 + 1`; `48 = σ₁Z_A`; `36 = n_c Z_A = Z_B²`; `n_c Z_A = Z_B²` holds only at `σ₁ = 4` (with `Z_A = σ₁ n_c`, `Z_B = 6`, `n_c = 3`). Nu `btv_integers`, `ft_only_at_four`. **Built:** Nu `btv`.
88. [done] Ratios `4 = L₃`, `3 = L₂`; `(3,4,5)` Pythagorean. Nu `btv_legs` (join `Thm_Thermo47_lucas_values` for `L₂ = 3`; `L₃ = 4` direct). **Built:** Nu `btv`.
89. [done] dof ratio `12 : 48 : 72 = 1 : 4 : 6 = 1 : σ₁ : Z_B`. Nu `btv_dof`. **Built:** Nu `btv`.
90. [done] `β_{1/G} ∝ n_{1/2} − 4n₁ + n₀' = 36` at the fixed point. Nu `btv_beta`. **Built:** Nu `btv`.
91. [done] `n₀' = dim BrandtModule(167, 2) − Z_B = 42 − 6 = 36`; the `T₂` orientation spectrum on the 13 new modes splits `(6, 7)`. join `RH.EdgeModes.net167_split` (`42 = 1 + 28 + 13`, the flip splits 13 as `7 + 6`), `RH.JLEveryLevel` Level334 (42 places); [corr]: the tree's split is by the flip, the chapter's by the `T₂` sign; Sage's `(x − 1)⁶(x + 1)⁷` factor (joins record 12-31) agrees with the chapter's (6 at +1, 7 at −1). **Built:** Jo `orientation_module`.
92. [done] `n₁ = 14`: `56 = 4·14`, `42 = 3·14`. Nu `btv_fourteen`. **Built:** Nu `btv`.
93. [out] Edinburgh triple. Identification.

## §12.1.5 Krein structure

94. [join] `B₂(167)` has 8 positive and 7 negative eigenvalues, none zero. join `RH.ThesisCh4.krein_signature`.
95. [P] `(8, 7) = (rank E₈, d − 1)`; ergosphere mixed-sign metric. Identification.
96. [done] Pontryagin space: `J = sign(S)`, `tr J = 8 − 7 = 1`, index `min(8,7) = 7`. KG `pontryagin_index` (from 94); Krein-unitary `U = e^{−iSt}`: join `Dec28/GhostField` (Krein space, Lee–Wick). **Built:** KG `krein_products`.
97. [join] Krein index `+1` at 167. join 94.
98. [done] Cross-level `(n₊, n₋)` = `(8,7), (9,8), (11,12), (15,14)`, index `+1, +1, −1, +1`. join `RH.ThesisCh4.krein_ladder`. **Built:** KG `krein_products` (join `krein_ladder`).
99. [P] The muon's inverted index and the HVP difficulty. Identification.
100. [done] `Z_A = n₊ + σ₁ = 8 + 4 = 12`. Nu `za_krein`. **Built:** Nu `btv`.
101. [done] Krein × W table at 167: `(W=+1): 7 positive, 6 negative; (W=−1): 1 positive (1/φ), 1 negative (−φ)`. TM `cross_table` (from 94, 55 and the golden signs). **Built:** TM `cross_table`.
102. [done] Occupation sign law: on `u < 1/3`, every `1 − uλ_a > 0` and `sign N_a = sign λ_a`, `N_a = uλ_a/(1 − uλ_a)`; at every level (`|λ| ≤ 3`). KG `occupation_sign` (level-free), `occupation_sign_167` (join `RH.ThesisCh4.eigenvalue_bound`). **Built:** KG `occupation_sign`, `occupation_sign_167`.
103. [spec] Muon / tau occupation numbers `+0.0918…`, `−0.0804…`, `0.00262…`, etc.
104. [done] Elser–Sloane shells: of the 56 neighbours of a root, 32 in its shell, 24 across; `4/7`, `3/7`. join `RH.ThesisCh4.H4.shell_incidence`, `shell_pairs`. **Built:** Jo `cross_shell`.
105. [P] Gravity = cross-shell couplings. Identification.
106. [out] The eight-item summary list (the chapter numbers two items "7."). [corr] numbering only.
107. [done] Resolvent trace vs product: `Z_res(q) − H = Σ qλ/(1 − qλ)` and `q·d/dq log Z_lin(q) = Σ qλ/(1 − qλ)`. KG `res_minus_dim`, `logderiv_product` (level-free). **Built:** KG `res_minus_dim`, `logderiv_product`.
108. [corr] The object is the resolvent trace, not Hartnoll–Yang's partition function (chapter's own precision note). Recorded.
109. [join] HY BKL states are odd Maass forms; on this module the odd sector is the golden pair. join item 55.
110. [done] The 7 negative modes never condense: `λ < 0`, `q > 0` ⇒ `0 < 1/(1 − qλ) < 1`. KG `never_condense`. **Built:** KG `never_condense`.
111. [done] First pole at `q = 1/3` (the photon). KG `first_pole` (for `0 < λ ≤ 3`, `1 − qλ > 0` when `q < 1/3`; join `eigenvalue_bound`). **Built:** KG `first_pole`.
112. [spec] `Z₊ − 8 = 0.105`, `Z₋ − 7 = −0.073`, net `0.032`.
113. [done] The photon's share at `q = 1/137`: `1/(1 − 3/137) − 1 = 3/134`. KG `photon_share`. [spec] "70 %". **Built:** KG `photon_share`.
114. [P] Big bang = BEC of the primon gas; BKL chaos = `S₁₂`. Identification.
115. [done] `c(Kerr/CFT) = n₊ + σ₁ = 12`, `c(moonshine) = ΣN₋ = 24`. Nu (items 100, 72). **Built:** Nu `btv`, TM `sector_sums`.

## §12.1.6 Bounce

116. [done] The two `Z`'s (item 107). KG. **Built:** KG.
117. [done] No positive-coupling pole for `λ < 0` (item 110); table `1/(1 + |λ|/3)` [spec numeric]. **Built:** KG `never_condense`.
118. [done] `H² = C(ρ_m a⁻³ − ρ_S a⁻⁶)` vanishes at `a_min = (ρ_S/ρ_m)^{1/3}` and is negative below. Bo `dust_bounce_sign`. **Built:** Bo `dust_sign`.
119. [done] The table's values are `100·(x⁻³ − x⁻⁶)` at `x = a/a_min` (unit `Cρ_m/a_min³ = 1/100`); stated scale. Bo `table_values`. **Built:** Bo `table_values`.
120. [done] Deligne: `|λ_cusp| ≤ 2√2`, so `3 − λ_min ≤ 3 + 2√2`; at 167 `3 − λ_min < 6`. join `Theorems/Thm_RH_Thesis_Ramanujan167_brandt167_ramanujan`, `RH.ThesisCh4.eigenvalue_bound`. **Built:** Jo `spectral_cap`.
121. [done] `R(0) = 24πGρ_m²/ρ_S` is unbounded across the family as `ρ_S → 0`. Bo `curvature_unbounded`. **Built:** Bo `curvature_unbounded`.
122. [done] Golden conjugation exchanges `1/φ` and `−φ`. KG `golden_conj_swap`. **Built:** KG `golden_conj_swap`.
123. [done] Brandt-derived source `ρ_S`, matching to the Planck floor. Open. **Joined to the tree (Tom 01-01, "we have this … search"):** TJ `bounce_is_torsion`, `curvature_is_cell`, `floor_from_spin`: the bounce is `Dec29/TorsionBounce` (Tom 12-29, from this chapter); with Popławski's coefficient and spin-½ dust the cell is `3/(32m²)` and `R(0) = 96m²`, the density `n₀` and `G` drop out (`cell_spinFluid`), so the floor and the cap are fixed by the particle mass. Left: the mass `m` from the seven negative modes. **Rest closed (Tom 01-01, "close the rest, search the tree first"):** TJ `planck_cell_mass`: with the Planck cell as floor, `m² = (3/32)m_Pl² = (81/800)m_e²φ^{214}` [spec as a value]; the tree has no map from the seven negative modes to a mass (searched `ghost mass`, `Pais–Uhlenbeck`, `negative norm`; `Dec28/GhostField` has the Krein index and Born rule, not a mass): that piece stays open.

## §12.1.6a Finite floor, free boundary

124. [done] `V = a³`: `V̇² = 9C(MV − S)`; exact `V(t) = S/M + (9/4)CMt²`; `a_min³ = S/M`; `Ḣ(0) = 3CM²/(2S) > 0`. Bo `dust_solution`, `dust_hdot`. **Built:** Bo `dust_solution`, `dust_hdot`. **Joined to the tree (Tom 01-01, "we have this … search"):** join: `RH.TorsionBounce.vol`, `friedmann_torsion` (Dec29), TJ `bounce_is_torsion`.
125. [done] Even continuation `V(−t) = V(t)`. Bo `dust_even`. **Built:** Bo `dust_even`.
126. [done] `(K^i_j − Kδ)μ̄ → 0 ⇔ K^i_j μ̄ → 0` (in 3D, trace of the left side is `−2Kμ̄`). FE `coframe_iff`. **Built:** FE `coframe_iff`.
127. [done] `Ha³ = (3/2)CMt → 0`. Bo `ha3`. **Built:** Bo `ha3`; FF `bounce_free` (the tree's `RH.FreeBoundary.SatisfiesFreeBoundary`). **Joined to the tree (Tom 01-01, "we have this … search"):** join: `RH.TorsionBounce.bounce_free` (Dec29) proves the same free-boundary statement as FF `bounce_free`.
128. [done] Radiation + vacuum: `Ma³ + R_r a² + (Λ/3C)a⁶ = S` has a unique positive root; `H² < 0` below; `Ḣ_min = 3CM/(2a³) + CR_r/a⁴ + Λ > 0`. Bo `turning_unique`, `hdot_min`. **Built:** Bo `turn_strictMono`, `turning_unique`, `hdot_min`.
129. [done] Radiation alone: `a_min² = S/R_r`. Bo `radiation_min`. **Built:** Bo `radiation_min`.
130. [done] Boyle–Turok `a_min² = (3κ + √(9κ² − 4λr))/(2λ)` is a root of `λa⁴ − 3κa² + r = 0`. Bo `bt_root`. **Built:** Bo `bt_root`.
131. [done] `R(0) = 6Ḣ(0) = 9CM²/S = 24πGM²/S`. Bo `bounce_curvature`. **Built:** Bo `bounce_curvature`. **Joined to the tree (Tom 01-01, "we have this … search"):** join: `RH.TorsionBounce.scalar_zero`, `metric_scalar` (Dec29), TJ `curvature_is_cell`.
132. [done] `K = diag(s, −s, 0)`: trace zero, momentum nonzero for `s ≠ 0`. Bo `traceless_counter`. **Built:** Bo `traceless_counter`.
133. [out] The 56-check receipt. Bookkeeping.

## §12.1.6b Matter data, shear

134. [done] ECKS: `s² = n²/8`, `ρ = −κs²/4` ⇒ `ρ = −(κn₀²/32)a⁻⁶` for `n = n₀a⁻³`. Bo `ecks_coefficient`. **Built:** Bo `ecks_coefficient`. **Joined to the tree (Tom 01-01, "we have this … search"):** join: `RH.TorsionBounce.cell_spinFluid` (Dec29).
135. [done] Scalar surrogate: `a³χ̇ = q` ⇒ `ρ = −χ̇²/2 = −q²/(2a⁶)`. Bo `surrogate_density`. **Built:** Bo `surrogate_density`.
136. [done] Dirac boundary: unrestricted spinor variations with invertible normal Clifford matrix force the spinor to vanish. FE `dirac_boundary` (a linear map with invertible matrix killing every variation forces zero). **Built:** FE `dirac_boundary`.
137. [done] Bianchi I: bounce for `S_eff = S − Σ²/(3C) > 0`; dust solution `a³ = (CS − Σ²/3)/(CM) + (9/4)CMt²`. Bo `bianchi_solution`. **Built:** Bo `bianchi_solution`, `bianchi_threshold`. **Joined to the tree (Tom 01-01, "we have this … search"):** join: `RH.TorsionBounce.friedmann_shear`, `sheared_einstein` (Dec29).
138. [done] `Π = a³(σ − 2Hδ)`, `‖Π‖² = a⁶(‖σ‖² + 12H²)` for traceless σ; vanishes iff `H = 0` and `σ = 0`. Bo `momentum_norm`. **Built:** Bo `momentum_norm`, `momentum_zero_iff`. **Joined to the tree (Tom 01-01, "we have this … search"):** join: `RH.TorsionBounce.sheared_free_iff` (Dec29): free at the turn iff every shear rate is 0.
139. [done] `σ = diag(Σ, −Σ, 0)/a³` has traceless momentum norm `2Σ²`. Bo `shear_norm`. **Built:** Bo `shear_norm`.
140. [done] Both sources scale as `a⁻⁶`: ratio constant (isotropy not an attractor). Bo `ratio_const`. **Built:** Bo `ratio_const`.

## §12.1.7 One Krein sector

141. [out] GR / Stelle / graviton / bounce ladder. Identification (ch. 11).
142. [done] `H² = (3I − B₂)²` on the Krein space; `3I − B ⪰ 0` on the spectrum. join `RH.ThesisCh4.eigenvalue_bound`. **Built:** Jo `spectral_cap`.
143. [out] Four faces of the seven. Identification.
144. [done] `b = 7 = σ₄(orbit-a)`: `(1/φ)⁴ + (−φ)⁴ = L₄ = 7`. Nu `sigma4_golden` (join `lucas_values`). **Built:** Nu `sigma4_and_L8`.

## §12.2.1 Elastic dual

145. [L] `α_G/α = φ^{−214}(25/27)α⁻¹`. [spec] value `2.399·10⁻⁴³`. **Stiffness join (Tom 01-01 "we just defined lattice stiffness"):** St `electron_rung`: the tree's `RH.LatticeStiffness.golden_stiffness` at rung 107 gives shear/squeeze `= φ^{−214}`; the chapter's `α_G/α` display is that ratio times `25/27·α⁻¹` (the value [spec]).
146. [corr] Old display `137φ^{−214}` was too large by `(27/25)(137/α⁻¹) = 1.0797…`. Chapter's own correction; arithmetic Nu `old_display_ratio` (`27/25·137/137.035999206`) [spec].
147. [done] Height ratio: `h₁φ⁰/(h₁φ^{214}) = φ^{−214}`, `h₁` cancels. Nu `height_cancel`. **Built:** Nu `height_cancel`. **Stiffness join (Tom 01-01 "we just defined lattice stiffness"):** St `rung_stiffness` (the same square, read as stiffness).
148. [spec] `107 + ½ log_φ(27/25) = 107.07997`; offsets.

## §12.2.1a Static obstruction and dynamics

149. [done] Invariant `K`-subspaces of an operator whose charpoly is squarefree with factor degrees `1,1,1,12` have dimensions in `{0,1,2,3,12,13,14,15}`: no 8 or 4 (and no 7 or 11 kernels). Nu `invariant_dims` (subset sums); the factor degrees over ℚ(√5): join `RH.ThesisCh4.CharPoly` (`(T − 3)(T² + T − 1)Q_b`, `Q_b` of degree 12). [join in part]: irreducibility of `Q_b` over ℚ(√5) not in the tree. **Built:** Nu `invariant_dims`. **Closed 01-01:** Cl `qb_golden`: `Q_b` irreducible over `𝓞_{ℚ(√5)}` and `ℚ(√5)` (mod 5 by Rabin, 5 ramified, Gauss), `golden_split`; with `invariant_dims` the obstruction's dimension list.
150. [done] `q = 7` channel covariance `T = C₇C₇ᵀ ⪰ 0`, rank 2, trace 1. join `RH.ThesisCh4.channel_stress`; KG `channel_rank` (the two channel vectors independent). **Built:** KG `channel_rank`.
151. [join] `L₇ = 8I − B₇`, `L₂ = 3I − B₂` (row sums 8, 3). join `RH.ThesisCh9` condensates (`condensate_perron_eigenvalues`).
152. [done] Weighted Laplacian `L(W)1 = 0`. FE `laplacian_const`. **Built:** FE `laplacian_const`.
153. [done] `γ_G(n) = (25/27)φ^{−2n}`; at `n = τ/log φ`: `(25/27)e^{−2τ}`. Nu `gammaG_time`. **Built:** Nu `gammaG_time`.
154. [done] Phase relaxation preserves the simplex: `Σ p_r(ζ_r − ζ̄) = 0` when `Σp = 1`. FE `simplex_preserved`. **Built:** FE `simplex_preserved`.
155. [done] Work identity: `Σ ζ_r ṗ_r = −M_p Var_p(ζ)` and `Var ≥ 0`. FE `relax_work`, `var_nonneg`. **Built:** FE `relax_work`, `var_nonneg`.
156. [done] Pressure/vorticity: `ω × ... ` and `∇ζ × ∇Φ` source vanishes iff gradients aligned. FE `misaligned_source` (cross product zero iff parallel, for nonzero vectors). **Built:** FE `misaligned_source`. **Joined to the tree (Tom 01-01, "we have this … search"):** join: `RH.ThesisDirac.push_is_area`, `area_is_vorticity`, `vortex_line` (Dec30/TwoFields).
157. [done] Transport coefficients from the Brandt graph. Open. **Joined to the tree (Tom 01-01, "we have this … search"):** TJ `relax_is_site_flow`, `gradient_from_roads`: `Dec30/ThesisDirac` (Tom 12-30) derives the phase law from the Ricci step (`site_flow`, `ζ = κ + m`, `M_p = 1`, rest = `site_still`) and `K_e = K/w_e` (`entropy_is_gradient`); the vortex source is `push_is_area`. Left: `ν`. **Rest closed (Tom 01-01, "close the rest, search the tree first"):** TJ `golden_viscosity` with `Jan01/FrictionJoin` (`viscosity_every_level_free`, no hypothesis): the network's viscosity is `(c²/r)⟨v²⟩(q+1)/(q+1−λ)` inside Ramanujan's band; at 167 the golden factors `3/(3+φ)`, `3/(4−φ)` have product `9/11`, sum `21/11`. The streaming speed `c` and rate `r` are put in by hand there; the fluid's `ν` is that, not a number from the graph alone.
158. [done] `∇^μ T^Φ = −W_{,u}∇u` if `u` is prescribed. [out] tensor-calculus identity, not formalised (receipt 191). Logic: conservation needs `u` dynamical. **Closed 01-01:** Mx `scalar_div`, `fields_div`: `∂^μT^Φ_{μν} = Σ_a (K_a□Φ_a − W_{,a})∂_νΦ_a` at the jet level; a prescribed `u` leaves `E_u∂_νu`.
159. [done] Maxwell–phase Bianchi closure (receipt 192): tensor identities, not formalised. **Closed 01-01:** Mx `maxwell_div`, `bianchi_holds`: `∂^μT^{EM}_{μν} = F_{νρ}∂_μ(ZF^{μρ}) − ¼F²∂_νZ` with `dF = 0` solved, flat jets.
160. [done] Killing current: `T` symmetric, `∇k` antisymmetric ⇒ `Σ T^{μν}∇_μ k_ν = 0`. FE `sym_antisym`. **Built:** FE `sym_antisym`.
161. [done] `k = ξ + Ωψ` Killing for constant Ω (Killing vectors form a vector space). FE `killing_combo` (antisymmetric parts add). **Built:** FE `killing_combo`.
162. [L] Varying Ω leaves `ℓ^μ∇_μΩ`. FE `varying_omega` (product rule: `∇_μ(T^μ_ν Ωψ^ν) = Ω·div + ℓ·∇Ω`).
163. [done] `G = H − ΩJ − Φ_Q Q`, `t = −iβ`: `e^{−itG} = e^{−βG}`. FE `wick_exponent`. **Built:** FE `wick_exponent`.
164. [done] Perfect square `X = □σ + λ(∇σ)²`, `L = −X²/2`: `A = −1/2`, `B = −λ`, `C = −λ²/2`, `B² = 4AC`. FE `perfect_square`. **Built:** FE `perfect_square`.
165. [done] `Z₃r = 1`, `Z₄r² = 1` ⇒ `Z₃² = Z₄`. FE `ward_locus`. **Built:** FE `ward_locus`.
166. [done] Auxiliary field: `fX + f²/2` is stationary in `f` at `f = −X`, with value `−X²/2`. FE `aux_field`. **Built:** FE `aux_field`.
167. [done] Off-shell PS divergence identity (receipt 194). Not formalised. **Closed 01-01 (second pass):** Mx `ps_div`: `∂^μT^{PS}_{μν} = E_σ∂_νσ + E_f∂_νf`, `E_σ = □f − 2λ∇(f∇σ) − W'`, `E_f = f + X`, at the jet level.
168. [done] E₈ second and fourth moments: `Σ r_ir_j = 60δ`, `Σ(r·u)⁴ = 36|u|⁴` (equivalent by polarisation to `12(δδ + δδ + δδ)`). join `RH.ThesisCh8.E8Moments.frame`, `design_moments`, `second_bilinear`. **Built:** Jo `stencil_norm`.
169. [done] Normalisation `1/(30a²)` and `1/(60a²)`: from the moment 60 (`Σ(r·∇f)²/2 = 30|∇f|²`). Nu `stencil_norm`. **Built:** Jo `stencil_norm`.
170. [done] Remainder coefficients `−1/10`, `−1/20`: from the fourth moment 12 with the normalisation (`12/(5!·…)`). [out] (series remainder, not formalised). **Closed 01-01:** Mo `affine_remainder`: `(E_a + λ|g|²)/a² → −λ³|g|⁴/20` for affine fields (the receipt's control); the Hessian terms for general fields not built. **Closed 01-01 (second pass):** St `hessian_remainder` (with `mixed_moment`, `sum_odd`, `remainder_eq`, `expand`): for every quadratic field `R_a/a² → −[(λ²/10)(|g|²trH + 2gᵀHg) + (λ³/20)|g|⁴]`, the chapter's coefficients; cubic Taylor terms enter only odd sums, which vanish.
171. [done] Projected moments for `R_∥` and `S_∥ = [I | φI]`: `60`, `12`. join `RH.ThesisCh4.FoldShells` (`rows_orthogonal`, `chapter_normalisation`); the projected fourth moment not in the tree. [join in part] **Closed 01-01:** Mo `lift_moment`, `moments_field`, `proj_moments`, `frame_moments`, `spar_gram`, `rpar_gram`, `spar_moments`: both maps give `60` and `36 = 3·12`.
172. [done] `S_∥` conformal factor `(5 + √5)/2`; `S_∥S_∥ᵀ = (1 + φ²)I`, `1 + φ² = (5 + √5)/2`. Nu `s_par_conformal`. **Built:** Nu `s_par_conformal`.
173. [done] Five radius classes `24, 24, 144, 24, 24` (sum 240). Nu `radius_classes_sum`; the classes themselves [open] (not in tree). **Built:** Nu `folds` (the sum; the classes themselves open). **Closed 01-01:** Mo `radius_classes`, `radius_norm`, `central_equal`: `k ∈ {−4,0,4,8,12}` on `24,24,144,24,24`, central equality.
174. [done] `144 = 12² = F₁₂`; `F_n = n²` only at `n = 12` (n ≥ 2). join `RH.OpenEnd.FractalInvariance.modulus`. **Built:** Jo `fib_square`.
175. [join] `15 = 12 + 3` (Ricci core and shed). join `RH.ThesisCh4.FlowLemmas` (shed three CM cells).
176. [done] `W = diag(1,1,1,i)`, `WWᵀ = η = diag(1,1,1,−1)`. FE `wick_metric`. **Built:** FE `wick_metric`. **Closed 01-01:** Mo `wick_moments`: `Σ(z·u)² = 60c·uᵀηu`, `Σ(z·u)⁴ = 36c²(uᵀηu)²`.
177. [done] Windowed quasicrystal operator. Open (chapter). **Joined to the tree (Tom 01-01, "we have this … search"):** TJ `golden_window`: the tree's cut-and-project is `RH.HoleQuasicrystal` (golden winding, window `U`, `returns`, inflation = cat map `golden_every_scale`). Left: the E₈→H₄ windowed local moments. **Rest closed (Tom 01-01, "close the rest, search the tree first"):** TJ `window_rule`: the perpendicular window accepts one Elser–Sloane shell of 120 roots and from every accepted root 32 accepted neighbours at inner product 1 (`H4.two_shells`, `shell_incidence`), one rule at every root. The isotropy of one 120-shell's moments is not in the tree (searched `600-cell`, `H4 design`).

## §12.2.2–12.2.4

178. [join] `Σ(α·β)⁴ = 144 = N_{B₆}`. join `RH.ThesisCh8.E8Moments.cavity` / tree `nb6_is_144`. [P] equivalence principle: identification.
179. [out] Shear = wave, compression = particle; quark/pion/proton tetrahedra. Identification.
180. [L] Compression depths `S, σ₁, S·σ₁ = 5, 4, 20`. Nu (trivial).
181. [done] Poisson ratio of an incompressible isotropic medium in `d` dimensions is `1/(d − 1)`; `1/2` at `d = 3`. Nu `poisson_incompressible` (from `K = ∞`: `ν = (dK − 2μ)/(d(d−1)K + 2μ)` → `1/(d−1)`). **Built:** Nu `poisson_incompressible`.
182. [done] `38 = 19 + 19`. Nu. **Built:** Nu `counts`.
183. [spec] `1.75″` deflection.

## §12.3 Cosmological constant

184. [done] `Ω_Λ = 13/19`, `13 = N₊(167)`, `19 = H(167) + σ₁`. TM (N₊) + Nu `omega_lambda`. **Built:** Nu `budget`, TM `sector_dims`.
185. [done] 19 prime; `19 = m₆`. Nu. **Built:** Nu `budget`.
186. [spec] `u_Λ = (S/n_c)φ^{−214}(m_p/π)/a³` (0.43 %); alternative `φ^{−213}` (3.3 %); `213 = 3·71`.
187. [done] `214 = 240 − 26 = |Φ(E₈)| − dim F₄ fund`; `2·107 = 240 − 26`. Nu `depth_two_readings`. **Built:** Nu `depths`.
188. [spec] `214 log₁₀φ − log₁₀(5/3) = 44.5`.
189. [done] `Z_A = σ₁·n_c = 12`; three-colour Gaussian `e^{−3x²/Z_A} = e^{−x²/σ₁}`. Nu `three_colour`. **Built:** Nu `folds`.
190. [done] Energy budget: `247 + 96 + 18 = 361 = 19²`; `247 = 13·19`, `96 = 32·3`, `18 = 17 + 1`. Nu `budget`. **Built:** Nu `budget`.
191. [spec] DESI σ-distances, `w`.
192. [done] `Ω_m = 6/19`, `Ω_Λ/Ω_m = 13/6 = N₊/Z_B`. Nu. **Built:** Nu `budget`.
193. [done] `Ω_m = (N₋ + σ₁)/(H + σ₁) = 6/19`; `Ω_b = (6/19)(3/19) = 18/361`, `Ω_DM = (6/19)(16/19) = 96/361`; sum 1. Nu `budget_from_W`. **Built:** Nu `budget`.
194. [done] `T₂` self-loops at 167: `1 + 2 + 1` at `j = 1728, −3375, 8000`; none at `j = 0`. [corr] (the chapter's own 09-04 correction). join: the diagonal of `RH.Connect.BrandtGolden.brandt167`; Nu `self_loops` (diagonal = that vector; total 4). **Built:** Jo `self_loops`.
195. [join] [corr] `Λ = κ* = −0.2176…` of the Ricci fixed point: negative, the cell's, not the universe's. join `RH.ThesisCh4.FlowLemmas` (`Λ = κ*`). [spec] no algebraic relation found.

## §12.4.1 Bekenstein

196. [done] `σ₁ = tr B₂(167) = 4`, `1/4 = 1/σ₁`. join `RH.ThesisCh4.fricke_traces` (`trB c167 = 4`). **Built:** TM `trace_split_167`.
197. [done] Eight readings of 4 (table). Identification; Fano `b = n_c + σ₁ = 3 + 4`. Nu. **Built:** Nu `folds`.
198. [out] Witten area-as-function. Cited.
199. [done] `n₊·n₋ = 56, 72, 132, 210`, sum `470 = 2·5·47`. KG `krein_products` (join `krein_ladder`). **Built:** KG `krein_products`.
200. [done] `144 = Z_A² = σ₁·Z_B² = 4·36`. Nu. **Built:** Nu `counts`.
201. [P] `F'''' > 0` because `8 > 7`; ratio `≈ −φ`. [spec] numeric Hessian; identification.
202. [done] `det A = −768 = −48·σ₁²`. Nu. **Built:** Nu `counts`.
203. [done] `Tr(T₂|W=+1) = 5`, `Tr(T₂|W=−1) = 1/φ − φ = −1`, `σ₁ = 3 + 2 − 1`, `tr(WT₂) = 6`. TM `trace_split_167` (join `fricke_traces`, golden eigenvalues). **Built:** TM `golden_trace`, `trace_split_167`.
204. [done] Each Galois orbit carries one sign, so `tr(WT₂) = 3 ± 1 ± 2 ∈ {0, 2, 4, 6}`; reachable splits `(2,2), (3,1), (4,0), (5,−1)`; `(+6, −2)` is not one. [corr] (chapter's own withdrawal of `1/σ₁ = 1/(2|Tr₋|)`). TM `reachable_splits`. **Built:** TM `reachable_splits`.

## §12.4.1b Time-mirror entropy

205. [done] A maximally mixed qubit has entropy `ln 2`; `N₋` bits per level; `Σ = 24 ln 2`. FE `qubit_entropy` (`−2·(1/2)ln(1/2) = ln 2`); TM sums. **Built:** FE `qubit_entropy`.
206. [done] Golay `[24, 12, 8]`, corrects `⌊7/2⌋ = 3` errors. join `.lake/ym_gap/YMGap/GolayCode` (`IsExtendedBinaryGolayCode`); Nu `golay_radius`. **Built:** Nu `folds` (radius 3).
207. [done] 24 cross-shell neighbours `= n_c·rank = 3·8`. join item 104. **Built:** Jo `cross_shell`.
208. [L] `Z(α) = 15.032`, `ln Z − ln 15`. [spec]; the identity item 107.
209. [corr] `δZ = 0.0319` is an occupation, not an entropy (chapter's own 09-07 note). Recorded; item 107 is the theorem.

## §12.4.1c Fold count

210. [done] `1 + 2 + 4 + 8 = 15 = 2^{σ₁} − 1 = H(167)`. Nu `fold_count`. **Built:** Nu `folds`.
211. [done] The 12 orbit-b eigenvalues: top 4 (mean +2.13) and 8 others (mean −0.81); orbit-b sum `σ₁^{(b)} = 2`. join `RH.ThesisCh4.OrbitThreshold.orbitB_roots`; [corr]: the tree's `4 + 8` split is by `|λ| ≷ 2` (2 positive, 2 negative above), the chapter's is by value — two different splits. TM `orbitB_sum` (`tr B = 3 + (1/φ − φ) + σ_b`, so `σ_b = 2`). **Built:** TM `trace_split_167` (σ_b = 2).
212. [done] Cuspidal `14 = 2 + 4 + 8 = dim G₂`. Nu. **Built:** Nu `folds`.
213. [L] `log₂ 2^{σ₁} = σ₁ = 4`. Nu.
214. [spec] `H(4/7, 3/7) = 0.985` bits.
215. [join] Topological entropy per flip `log 3` (row sums 3). join `RH.FillM8.BrandtCert.Good` (row sums).
216. [done] Stationary `π ∝ 1/w = (3, 6, …, 6, 2, 6, 6, 6)/83`; `3 + 2 + 13·6 = 83`. Nu `stationary_mass` (join `c167` masses). **Built:** Jo `stationary_mass`.
217. [done] `H(π) ≤ log₂ 15 < 4 = σ₁` (uniform maximises; `15 < 16`). KG `address_gt_shannon`. **Built:** KG `address_gt_shannon`.
218. [spec] `1.0220` nats, `3.8644` bits.
219. [done] `1/(S + 1)` at `S = 3, 7, 11`: `1/4, 1/8, 1/12`; `x_q(1) = q + 1`, so `u_γ = 1/(q + 1)`. Nu `photon_cost`. **Built:** Nu `photon_cost`.
220. [done] `log₂(q + 1) = 2, 3` at `q = 3, 7`. Nu. **Built:** Nu `photon_cost`.
221. [done] `σ₁ = n_c + 1`; `log₂ 8 = 3`, `+1`. Nu. **Built:** Nu `folds`.

## §12.4.2 KSS

222. [out] `η/s = 1/(4π)` KSS saturated. Cited; identification.

## §12.5.1 Dark matter, neutrinos, thermal

223. [done] Exactly 40 E₈ roots vanish on coordinates 0–2; they are `±e_i ± e_j`, `3 ≤ i < j ≤ 7` (`D₅`, `|Φ(D₅)| = 2·5·4 = 40`). Nu `sterile_forty` (decide on the tree's `e8RootsDbl`). **Built:** Jo `sterile_forty`.
224. [join] `72 = 40 + 16 + 16`; `240 = 72 + 6 + 162`. join `RH.ThesisCh8` colour counts (`Counts.lean`); Nu.
225. [L] `Ω_DM/Ω_b = 16/3`. [spec] vs Planck.
226. [done] `B₃` (coords 0–2) ⟂ `D₅` (coords 3–7). Nu `b3_perp_d5`. **Built:** Jo `b3_perp_d5`.
227. [P] Five properties (72 per channel, zero EM adjacency, time coupling 8, Gram 16, colour stabilisers). Identification on root counts; arithmetic `16 = 4²`.
228. [done] `det B₂(p) = −27, 156, 57, 48`; `det/3 = −9, 52, 19, 16`; `156 = 12·13`. join `RH.ThesisCh4.Krylov.dets`, `Spectrum167.det_B`; Nu `det_over_three`. **Built:** Jo `det_over_three`.
229. [spec] `Σm_ν ≈ 0.06 eV`; `√Δm²₂₁ + √Δm²₃₁ = 58.2 meV`.
230. [spec] `η_B = 6.115·10⁻¹⁰`, `k_B = 8.596·10⁻⁵ eV/K`.
231. [done] `T_f = √η_B·M_Pl` ⇒ depth `47/2`: `√(φ^{−47}) = φ^{−23.5}`. Nu `half_depth`. **Built:** Nu `half_depth`.
232. [spec] `n_s = 27/28` (0.14σ), `r = 25/729`.
233. [done] `28 = dim SO(8) = C(8,2) = σ₁·b`; `1 − n_s = 1/28`. Nu `ns_arith`. **Built:** Nu `inflation`.
234. [done] Orbit-a perfect-square energy `Σ(q + 1 − λ)² = (3 − 1/φ)² + (3 + φ)² = 27`. join `RH.ThesisCh4.Cascade.norm_sum_27`; Nu `ps_energy_27`. **Built:** Jo `ps_energy_27`.
235. [done] The golden covariance trace is `27/121`, not `27` (chapter 09-08 note). [open] (receipt 170; not in the tree's Lean). **Closed 01-01:** Cl `golden_covariance`: `(4 − φ)(3 + φ) = 11`, so `tr H⁻² = 27/121` on the golden plane.
236. [spec] Hubble `13/12`; DESI `H₀`.
237. [out] BFT convergences (sterile DM, neutrino structure, arrow). Identification.
238. [done] [spec] `m_dm/m_e = 3φ^{55}`, `55 = F₁₀`. Nu `fib_ten` (`F₁₀ = 55`). **Built:** Nu `inflation` (`F₁₀ = 55`; the mass [spec]).
239. [join] BFT cosmologies at `j = 0` (vertex 11) and `j = 1728` (vertex 0); shed set. join `RH.ThesisCh4.FlowLemmas`, `golden_vector_entries` (CM cells 0, 11, 12, 14).
240. [join] `W² = I`. join `BrandtCert.Good` (`fr` involution).

## §12.6–12.8

241. [done] [out] Collapse crystal (Ecker–Ecker–Grumiller); `Δ ≤ 2.496`, `log 2, log 3, log 5` admissible, `log 13` excluded. Numeric: Nu `flip_periods` (`log 5 < 2.496 < log 13`). **Built:** Nu `flip_periods`.
242. [out] Summary, open problems list. The open problems are carried as [open] above.
