# Thesis chapter 5 (September text, `df9e46f0c`) into Lean: every exact statement, derivation and piece of physics logic, section by section

Tom, 2026-12-31: "can you launch an agent for chatper 5 as well"; "why are we doing certs vs. joining in lean"; "I think its on the shitty astra version".
Source: `docs/thesis_ch5_brandt_hamiltonian_september_2026-09-25.md` (`thesis_final/05_brandt_hamiltonian/chapter.md` at `new-physics@df9e46f0c`, blob `5d2029188`, 3,640 lines, read whole; private, in `.git/info/exclude`). The blob is the same at `1edbc7bce`: the rewrite of 25 September touched chapter 4's text only. The 12-30 reading (join 533, memory note `thesis-final-ch5-brandt-hamiltonian`) was of the 6,111-line November text; this list is from the September one.

**Which Lean is Tom's.** `intake/raw/thesis_lean_framework/Framework` (239 files) is byte-identical (git blob hashes) to `thesis_final/lean/Framework` at `df9e46f0c`, at `1edbc7bce` and at the head `43fd40e84` (28 Nov); the head adds four files (`Alpha/AlphaFixedPoint`, `Relativity/NullConeEntropy`, `Substrate/HagedornGibbsBias`, `Substrate/SpinlessBootstrap`; the last two are in the tree as `Vendor/Whole/Nov17/ThesisFinalLean/Framework/Substrate/`). The compare `df9e46f0c...1edbc7bce` changes 38 files, none under `lean/`. So the intake copy is the September Lean and no other version is needed. Chapter 5's own files: `Framework/Brandt/*` (57 files), `Brandt/Ch5/{CP3Spectrum, FourLevelTower, HamiltonianGap, Theorem16L, WalkOrderDecomposition}`, `OrbitPolynomials/{OrbitAPolynomial, QbCoreIdentities, CharpolyFactorization}`, `Substrate/G2AsOctonionAutomorphism`, `YangMills/MassGapPositivityInteger`.

Marks: **[L]** an exact statement to prove · **[D]** a derivation (an argument with steps) to prove · **[out]** identification, numerical only, or withdrawn by the chapter itself, so no Lean · **[fix]** the chapter is wrong here; the corrected statement is given.
After each item: **tree:** the built Lean that proves it (joined), **Tom:** his statement where it is not the tree's, **missing** if in neither.
Tree names are built with the standard axioms unless marked. Tom's: `native` = `native_decide`, `sage` = `by sage` (a `sorry`), `std` = closed by `decide`/`norm_num`/`rfl`/`linarith`.

## §5.0 The question

1. [L] B₂(167) is a 15 × 15 integer matrix, 3-regular, with `charpoly = (T − 3)(T² + T − 1)Q_b(T)`, `Q_b` of degree 12. **tree:** `RH.Thesis.Framework.Brandt.B167` (Nov01/RicciBrandt/BrandtMatrix167, Tom's matrix under his name), `Dec31/ThesisCh4/CharPoly:charpoly_eq`, `cpZ_factor`; `Theorems/Thm_RH_Connect_BrandtCharpoly_charpoly_factor_annihilates`.
2. [out] "B₂(167) is the universe's Hamiltonian"; "its spectrum is the Standard Model spectrum" (identification, the chapter's own tier).
3. [out] The three-claim plan of the chapter (the claims are items 1, 158–170 and 44–60).

## §5.1.2 The formal anchor

4. [L] The Brandt entry `B_ij = (1/w_j)·#{x ∈ I_i⁻¹I_j : Nrd x = 2}` on the right-ideal classes of a maximal order of `B(167, ∞)`. **tree:** the definition via quaternions is not built; the matrix is built from the 2-isogeny side (item 6). **missing** (the quaternion-order definition; Mathlib has `QuaternionAlgebra`, and `OrderLadder:cm_orders_at_167` has two norm-167 elements `jA 55`, `jB 41`).
5. [done: `ThesisCh5.Quick.hss_167` (FLT's Eichler–Deuring count `ModularCurve.card_eq_of_ssJSet`, at every prime `Quick.supersingular_count`)] [L] `h_ss(167) = 15 = ⌊167/12⌋ + 2`, since `167 ≡ 11 (mod 12)`. **tree:** `ThesisCh4/FrameworkJoins3:class_number_167` (arithmetic), `Nov01/MassFormula:eichler167_vendored` (Eichler's mass `Σ 1/|Aut| = (167 − 1)/24` on the 15 cells), `FrameworkJoins:H_167_cert` (dimension of a good certificate). **Tom:** `EichlerDeuringFormula:hss_167` (native).

## §5.1.3 The Deuring correspondence

6. [done (wire): `ThesisCh5.Wires2.isogeny_graph`] [L] The Brandt entry counts 2-isogenies between the supersingular curves: row `i` is the factorisation of `Φ₂(j_i, X)` over the 15 supersingular j's. **tree:** `Dec30/ThesisCh5/Network:phi_two_correspondence` (from `RH.Thesis.FLT167.fibrePoly_phiTwo_ssJ_vendored`), `is_isogeny_graph`; `Nov01/Brandt167Isogeny:brandt167_eq_card_isoNbr_vendored`.
7. [L] Deuring: the supersingular j's are in bijection with `Cl(O)`. [external theorem] **missing** (the tree has the curve side, not the ideal side).
8. [L] `B(167, ∞) ⊗ ℝ ≅ ℍ`; the Hecke operators are commuting correspondences, not inner automorphisms, so no Standard Model spectral-triple theorem is inherited. [the chapter's own caution] **missing** (the isomorphism; small in Mathlib).

## §5.1.4 Pizer's algorithm; the explicit matrix

9. [done (wire): `ThesisCh5.Wires2.isogeny_graph`] [L] The explicit matrix (eq. b2-167-explicit), entries in `{0, 1, 2, 3}`, equal to Sage's `BrandtModule(167).hecke_matrix(2)` from `QuaternionAlgebra(ℚ, −1, −167)`. **tree:** `B167`; `Network:same_matrix` (the three frozen copies are one matrix); `Nov01/Connect167:brandt167_eq_thesisB167`.
10. [done (wire): `ThesisCh5.Wires2.network_shape`] [L] `B[0,1] = 2 ≠ 1 = B[1,0]`, `B[11,2] = 3 ≠ 1 = B[2,11]`, and these four are the only asymmetric entries. **tree:** `Dec14/Exchange167:chiral_two` (exactly `{(0,1),(1,0),(2,11),(11,2)}`); `RicciBrandt/BrandtMatrix167:b167_not_symmetric`, `b167_chiral_1728`, `b167_chiral_0` (Tom's names).
11. [out] The asymmetries as "the shadow of the Wilson–Dirac chiral vertices".

## §5.1.5 3-regularity

12. [done (wire): `ThesisCh5.Wires2.network_shape`] [L] Every row sums to 3: `B·1 = 3·1`; the column sums are not all 3. **tree:** `RicciBrandt/BrandtMatrix167:b167_photon_eigenvector`; `MassFormula:rowSum167_vendored`; `Exchange167:rowsum_two`.
13. [L] In general the supersingular `q`-isogeny graph is `(q + 1)`-regular. **tree:** `YangMills.HalfStepFamily` (Ward's `q + 1`, `Definitions/Def_U64_LatticeClasses`), `RH.FltInputs.ramanujan_every_level` (every prime level, every `ℓ ≠ p`).

## §5.1.6 Symmetry up to multiplicity

14. [L] `B_ij w_j = B_ji w_i` with `w` the unit-group orders; B is self-adjoint after the `√w` similarity, so its spectrum is real. **tree:** `Connect167:thesis_eichler_relation` (`B·diag(w) = diag(w)·Bᵀ`), `MassFormula:selfAdjoint167_vendored`, `Exchange167:detailed_balance_two`, `RicciClip:H167_isSymmetric`; real spectrum `ThesisCh4/CharPoly:charpoly_real`.
15. [D] Why the dynamics is reversible: detailed balance ⇒ self-adjoint in `ℓ²(1/w)` ⇒ totally real spectrum. **tree:** as item 14 (`Exchange167:detailed_balance_of`).

## §5.1.7 The undirected multigraph

16. [done: `ThesisCh5.Quick.multigraph` (19 support edges, 22 with multiplicity, loops {0, 12, 14} of weight 4; cycle ranks 5, 8, 12)] [L] Convention `max(B_ij, B_ji)`: 15 vertices, 19 support edges, 22 edges with multiplicity; cycle ranks 5, 8, 12 (with the 4 loop units). **missing**.
17. [L] Loops at `{0, 12, 14}` with weights `{1, 2, 1}`, total `σ₁ = 4`. **tree:** `ThesisCh4/FrameworkJoins3:self_loops`.
18. [done (wire): `ThesisCh5.Wires2.network_shape`] [L] The multi-edges are exactly `(0,1) × 2` and `(2,11) × 3`, the two chiral pairs. **tree:** `Exchange167:chiral_two` (the asymmetric pairs); the multiplicities **missing** as a statement.
19. [L] Exactly one bridge, the edge `(9, 12)`; the 14-vertex block (21 edges with multiplicity) is bridgeless. **missing**.
20. [D] A bridge lies on no cycle, so every closed walk crossing `(9, 12)` crosses back: "the always-open edge". Graph fact [L]; the physical identity of the edge is open in the chapter. **missing** (Mathlib `SimpleGraph.IsBridge`).
21. [L] The cycle double cover theorem (external, 2026) gives the block a CDC; the full graph has none. **missing** (named statement; the bridge half is item 20).
22. [L] An explicit cover: 9 faces of lengths `[2,2,2,2,3,4,6,10,11]`, sum 42 = 2E, every edge twice; `V − E + F = 14 − 21 + 9 = 2`. **missing** (a finite check on the listed faces).
23. [out] The 𝔽₂³ family labels, the Krein 8⁺ and octonion readings; the genus-0 reading (the chapter: the cover is not canonical).
24. [out] Forward threads: discrete Gauss–Bonnet, a plaquette set, closed-geodesic selection (the chapter: none closed).

## §5.2.1 What "supersingular" means

25. [done (wire): `ThesisCh5.Wires3.ogg_wire`] [L] Three senses: ss curves at p; ss primes of `E/ℚ` (`a_p = 0`); Ogg's 15 Monster primes, where `X₀⁺(p)` has genus 0. **tree:** Ogg: `RH.OggTheorem.ogg`; `MassFormula:ogg_membership_vendored`.
26. [done (wire): `ThesisCh5.Wires3.e197_wire`] [L] `E₁₉₇` has supersingular primes `{3, 5, 59, 317, 467}` below 500. **tree:** `Theorems/Thm_RH_Connect_CoxeterFrobenius_traces_first_ten` (`a₃ = a₅ = 0`), `CoxeterFrobenius_trace_59` (`a₅₉ = 0`); 317, 467 **missing**.
27. [done (wire): `ThesisCh5.Wires.deuring_every_level`; the mod-12 table at every prime `ThesisCh5.Quick.supersingular_count`, `hss_mod_twelve`] [L] Eichler–Deuring: `h_ss(p) = ⌊p/12⌋ + ε(p mod 12)` with `ε = 0, 1, 1, 2` at `1, 5, 7, 11`; j = 0 ss iff `p ≡ 2 (3)`, j = 1728 ss iff `p ≡ 3 (4)`. **tree:** `FrameworkJoins3:class_number_167 … class_number_349` (the four values, arithmetic); `Dec29/DeuringCount` (Deuring's count of curves of a given trace, `deuringCount_proved`) is the deep form; the mod-12 table as a theorem **missing**. **Tom:** `EichlerDeuringFormula:eichlerDeuringEpsilon`, `supersingularCount` (def), `hss_*` (native), `p167_mod12` (sage).

## §5.2.2 The Dirac connection

28. [done: `DiracResonance.chiralCount, chiral_at_*, chiral_167_grounded`] [L] The chiral count equals `2ε` in each residue class mod 12. **Tom:** `DiracResonance:chiral_at_one … chiral_at_eleven`, `dirac_resonance_unique` (sage). **missing** in the tree (definitional once `chiralCount` is defined).
29. [done: `Brandt.vacuum_muon_mod12_match`] [L] `263 ≡ 167 ≡ −1 (mod 12)`. **Tom:** `EichlerDeuringFormula:vacuum_muon_mod12_match` (sage). **missing** (one `decide`).
30. [out] "the Dirac resonance" and the muon's mass-formula parity.

## §5.2.3 The 15 j-invariants

31. [done (wire): `ThesisCh5.Wires2.network_shape`] [L] 11 of the 15 supersingular j's lie in 𝔽₁₆₇ and 4 in 𝔽₁₆₇² \ 𝔽₁₆₇ (two Frobenius pairs); 11 = h(−167). **tree:** `Connect167:card_frob167_fixed` (11 Frobenius-fixed), `frob167_swaps`, `ThesisCh4/GoldenCore:frob_fixed_eleven`; `RH.Thesis.FLT167.ssJ` (the 15 values in 𝔽₁₆₇[i]); h(−167) = 11: `ThesisCh4/Cascade:class_numbers` (`hurwitz12 167 = 12·11`).
32. [done: `HeckeTable.rational_ssj`] [L] The rational j's are `{0, 15, 27, 30, 58, 59, 89, 112, 131, 132, 151}`, and `1728 ≡ 58 (mod 167)`. **tree:** `RH.Thesis.FLT167.ssJ` (values); the set equality **missing** (one `decide` on `ssJ`).
33. [done (wire): `ThesisCh5.Wires2.network_shape`] [L] `|Aut| = 6` at j = 0, 4 at j = 1728, 2 at the other 13. **tree:** `Exchange167:w_census` (`w 0 = 2`, `w 11 = 3`, thirteen 1's, i.e. `|Aut|/2`); `MassFormula:mass_aut167_vendored`.
34. [done (wire): `ThesisCh5.Wires2.network_shape`] [fix] "self-adjoint with respect to the mass weights `w_i = 6/|Aut_i|`" is inverted. The weights with `B_ij r_j = B_ji r_i` are `r = |Aut|/2 = (2 at j = 1728, 3 at j = 0, 1 else)` (the chapter's own §5.5.10), and the inner product is `μ = 1/r = 2/|Aut|`. **tree:** `Exchange167:w_census`, `detailed_balance_two`; `Connect167:thesisEichlerWeights`.
35. [done in part: the j = 1728 form `ThesisCh5.Quick.gaussian_gram_det` (det 167²), `gaussian_minimal` (minimum 2, exactly ±e₁, ±e₂); the j = 0 Gram matrix is not given in the chapter: open] [L] The j = 0 order's norm form has 12 minimal vectors (hexagonal) and det 167²; the j = 1728 Gram matrix is `[[2,0,1,0],[0,2,0,1],[1,0,84,0],[0,1,0,84]]`, det 167², 4 minimal vectors. **missing** (the 4 × 4 det and the minimal-vector count are finite).
36. [done: `Ch5.dim2_eq_ZA_mul_b`] [L] `84 = (p + 1)/2 = 12 · 7 = dim₂ CP³`. **tree:** arithmetic; `dim₂` is Tom's `CP3Spectrum:dim2_eq_ZA_mul_b` (native). **missing** in the tree (one `decide`).
37. [out] `ζ(−1) = −1/12 = −1/Z_A`, the Bekenstein `1/4 = 1/σ₁`, the BDL qutrit and Fano readings of the Gram defects.
38. [done: `HeckeTable.cm_j_mod_167`] [L] CM j-invariants mod 167: `j(−3) = 0 → 0`, `1728 → 58`, `−3375 → 132`, `−884736 → 30`, `j(−163) = −262537412640768000 → 60`. **missing** (integer reductions; `decide`).
39. [out] "six of nine class-number-one CM values reduce to framework constants"; the Moore attractor reading.
40. [done: `HeckeTable.cm_j_mod_167, e197_invariants`] [L] `j(E₁₉₇) = 13824000/197 ≡ 47 = L₈ (mod 167)`; `Q_b(1) = −47`; `196883 = 47·59·71`; `214 − 47 = 167`. **tree:** `Theorems/Thm_RH_Connect_BrandtCharpoly_qb_evals` (`Q_b(1) = −47`), `ThesisCh4/FrameworkJoins2:lucas_8_eq_47`; `Def_RH_Lattice_OrderLadder:E197` (the curve); the j-reduction **missing**. **Tom:** `MonsterFirstIrrep:monster_first_irrep_factorization` (sage).
41. [out] "the sharpest cross-level identity"; the thermal `φ⁻⁴⁷` readings.

## §5.2.4 The 15 = 1 + 2 + 12 split; CP³

42. [L] `15 = 1 + 2 + 12` are the degrees of the three factors. **tree:** `FrameworkJoins:H_167_split` (arithmetic); the degrees from `CharPoly:cpZ_factor` with `qbZ` of degree 12 (`OrbitThreshold:qb_natDegree`).
43. [done: `Ch5.cp3Mult, dim0–dim3`] [L] CP³ Laplace spectrum `λ_k = 4k(k + 3)` with multiplicities `(k+1)²(k+2)²(2k+3)/12 = 1, 15, 84, 300, 825`. **Tom:** `Ch5/CP3Spectrum:cp3Mult`, `dim0 … dim3`, `dim1_eq_H167` (native). **missing** in the tree (the formula as an SU(4)-irrep dimension; the values one `decide`).
44. [out] "The 15 supersingular curves ARE the first vibrational mode"; the horizon-is-S⁶ relabelling (the chapter's own, 09-05).
45. [done: `ThesisCh5.Quick.hss_173_181`] [L] `H(p) = 15` also at 173 and 181 (the chapter's calibration: the match does not single out 167). **missing** (arithmetic).
46. [out] The two meanings of 6 (the chapter's own: KO-dimension is not manifold dimension); the 15 curves as Kerr orbital topologies; photon/chirality-pair/matter orbit readings; supersingular = inside the ergosphere.
47. [done: `Ch5.su4_adjoint, branch_15_eq_1_plus_14, cuspidal_su3 (numbers)`] [L] The SU(4) ⊃ U(3) branching `15 → 1 + 8 + 3 + 3̄`. **tree:** `FrameworkJoins:su4_branching` (`1 + 14 = 15`, arithmetic only). **Tom:** `CP3Spectrum:su4_adjoint`, `branch_15_eq_1_plus_14`, `cuspidal_su3` (native). The representation-theoretic branching **missing**.
48. [done: `VacuumPrime.genus_167, cusp_dims (Riemann–Hurwitz, FLT port); Tom's genus_167 via genusX0_is_riemann_hurwitz`] [L] `g(X₀(167)) = 14 = dim G₂ = 2b`. **tree:** `FrameworkJoins:dim_G2_eq_genus` (`14 = 15 − 1`, i.e. `dim S₂ = h − 1`), `dim_G2_eq_2b`. **Tom:** `GenusFormula:genus_167` (native), `genus_eq_twice_b` (sage). The genus formula itself **missing**.
49. [out] "orbit-b 12 = 8 gluons + 4 matter qutrits" (the chapter: a conjecture, testable by comparing `T₂` eigenvectors with SU(3) weight spaces).
50. [done: `Ch5.cubicHodgePrim, hodge_43, hodge_52, hodge_cubic_fourfold`] [L] Griffiths: primitive middle Hodge numbers of the cubic sevenfold `P⁸[3]` are `(1, 84, 84, 1)`; cubic fourfold `h²·²_prim = 20`; quartic sixfold `h³·³_prim = 1107`, from the Jacobian-ring Hilbert series `((1 − t^{d−1})/(1 − t))^{n+2}`. **Tom:** `CP3Spectrum:hodge_43`, `hodge_52`, `hodge_cubic_fourfold` (native). **missing** in the tree (a power-series coefficient; `decide` on a polynomial).
51. [out] The Hopf reading (six observable dimensions, the S¹ fibre as time).

## §5.2.4b 240 = 15 × 16

52. [done (wire): `ThesisCh5.Wires3.counts`] [L] `240 = 15 × 16`, `16 = dim S⁺(D₅)`. **tree:** `FrameworkJoins:roots_per_curve` (`240/15 = 16`).
53. [fix] The branching `16 → (3,2) + (3̄,1) + (1,2) + (1,1)` with "6 + 3 + 2 + 1 = 12 complex degrees of freedom" omits two pieces: the SO(10) 16 is `(3,2)_{1/6} + (3̄,1)_{−2/3} + (3̄,1)_{1/3} + (1,2)_{−1/2} + (1,1)_{1} + (1,1)_0`, `6 + 3 + 3 + 2 + 1 + 1 = 16`. The 12 is the count without `d^c` and `ν^c`. [L] as corrected. **Tom:** `E8ColorDecomposition:spinor_16_split` (sage). **missing**.
54. [L] An explicit partition of the 240 E₈ roots into 15 blocks of 16, each an independent set of the inner-product-1 graph; all 6720 = 240·28 edges between blocks; each root's 56 neighbours meet each other block in exactly 4; the block-incidence matrix is `16·4·(J − I)`. **missing** (the E₈ roots are in the tree: `e8RootsDbl`, `E8Fold`; the partition is a finite certificate).
55. [done (wire): `ThesisCh5.Wires3.counts`] [L] Shed/core: `3·16 = 48 = |Φ(F₄)|`, `12·16 = 192 = 4·48`; the shed cells' `|Aut| = 4, 6, 2` multiply to 48. **tree:** `FrameworkJoins:phi_F4_eq_sigma1_ZA` (arithmetic). The Aut product **missing** (one line on `w_census`).
56. [out] Three generations as the shed vertices; BTV's 48; `log₂ 16 = 4 = σ₁` as the Bekenstein bit count; "the substrate is the stage, B₂(167) is the play".
57. [D] The uniform block matrix shows that the E₈ geometry does not encode B₂(167)'s pattern; the pattern is the level's arithmetic. (Follows from item 54 for this partition; the chapter does not show every partition is uniform.) **missing**.

## §5.2.5 The Petersen graph

58. [L] Petersen `K(5,2)`: 10 vertices, 15 edges, girth 5, chromatic number 3, independence number 4 (Erdős–Ko–Rado; the chapter corrects the legacy 7), `Aut ≅ S₅` (order 120), spectrum `{3, 1⁵, (−2)⁴}`, line graph on 15 vertices. **missing** (Mathlib has `SimpleGraph` and Kneser-type constructions; all finite).
59. [L] Petersen is not a subgraph (induced or not) of the 2-isogeny graph at 167. **missing** (finite search).
60. [out] The readings; Open Problem (Petersen–isogeny connection).

## §5.3.1 The factorisation

61. [L] `Q_b = T¹² − 2T¹¹ − 17T¹⁰ + 33T⁹ + 103T⁸ − 189T⁷ − 277T⁶ + 447T⁵ + 363T⁴ − 433T³ − 205T² + 120T + 9`. **tree:** `ThesisCh4/OrbitThreshold:qb_eval`, `CharPoly:qbZ`, `charpoly_eq`. **Tom:** `OrbitPolynomials/QbCoreIdentities:Qb` (def), `CharpolyFactorization:charpoly_factorization` (std), `flCoeffs_are_faddeevLeVerrier_charpoly` (native).
62. [out] "Every coefficient is a framework integer" (9, 120, −189 readings).

## §5.3.2 The photon sector

63. [L] The constant vector is the eigenvector of 3; 3 is the Perron eigenvalue: every other eigenvalue has `|λ| < 3` (indeed `≤ 2√2`). **tree:** `b167_photon_eigenvector`; `RH.GapSurvival.abs_spec167_le`, `Ramanujan167:brandt167_ramanujan_vendored`; `Network:cusp_in_band`.
64. [out] "lattice light-speed"; "the photon is the resolved Fano structure"; `144 − 7` as a leak rate (chapter 6).

## §5.3.3 The golden sector and its abelian surface

65. [done: `OrbitPolynomials.qa_at_*`] [L] The roots of `T² + T − 1` are `1/φ` and `−φ`; `Q_a(−1) = −1`, `Q_a(0) = −1`, `Q_a(1) = 1`, `Q_a(2) = 5`; disc = 5. **tree:** `AlphaDigits:golden_poly`, `CharPoly:golden_split`, `gp`, `gm`. **Tom:** `OrbitAPolynomial:qa_at_*` (std). The four evaluations: port (std).
66. [done (wire): `ThesisCh5.Wires.golden_odd`] [L] The golden pair is the Frobenius-odd sector: on the span of `e₄ − e₆`, `e₇ − e₈` the matrix is `[[0, −1], [−1, −1]]`-type with `B² + B − I = 0`. **tree:** `Network:golden_is_frobenius_odd`, `Theorems/Thm_RH_Connect_BrandtGolden_frob_minus_space` (Frobenius-odd vectors are exactly the golden span), `GoldenCore:golden_off_cm`, `frob_on_golden`.
67. [done at 167 (Lean): `Dec31/JL167/JL:jl167_charpoly` (`charpoly(T₂ | S₂(Γ₀(167)))·(X − 3) = charpoly(B₂(167))`), `jl167_charpoly_explicit` (`= (X² + X − 1)Q_b`), `jl167_eigenvalue`; no hypothesis; the `q ≤ 43` clause done for every prime `q ≠ 167`: `Dec31/JL167/AllPrimes:jl167_every_prime` (`charpoly(T_q)·(X − (q + 1)) = charpoly(B_q(167))`), `jl167_joint` (one eigenform per cusp tone, matched at every `q`), join 715] [L] Jacquet–Langlands at 167: `charpoly(B₂(167))/(T − 3)` is the Hecke polynomial of `T₂` on `S₂(Γ₀(167))`, and the same at every `q ≤ 43`. **tree:** `Dec25/EichlerNew/DimTwo:eichler_jacquet_langlands_two'` (a level-free statement under hypotheses `MultOne`, `EichlerBasisAt2`); at 167 **missing** as a theorem.
68. [done (Brandt side, no hypothesis): `ThesisCh5.GoldenSurface.golden_commutant` (every operator commuting with B₂(167) and W acts on the golden plane through exactly one element of ℤ[φ], every element occurs, sums and products match), `goldenRep` (injective, `det = norm`), `index_one` (ℤ[a₂] = ℤ[φ]), `hecke_elements`; the abelian surface itself named (`GoldenSurface.Surface`, Shimura)] [L] The golden newform `f₆` has coefficient field `ℚ(√5)` (disc 5, totally real), `ℤ[a₂] = ℤ[φ]` of index 1; Shimura gives a simple abelian surface `A_f` with real multiplication by `ℤ[φ]`. **tree:** `.lake/ym_gap/YMGap/GoldenCurve.lean`, `GoldenJacobian.lean` (the golden surface as `J(C)`, `C = 27889.a.27889.1`: point counts, Euler factors, `golden_weil`, the sextic); RM by the maximal order **missing**.
69. [L] ℚ(√5) has narrow class number 1, so `A_f` gives a point on the one Hilbert modular component; the Galois involution swaps `(τ₁, τ₂)`. [external] **missing**.
70. [L] The polarization from `J₀(167)` is not principal: `A ∩ B ≅ (ℤ/2)⁴`, modular degree 4. **missing** (the 12-30 memory records it as principally polarized via `A ∩ B = A[2]`; to reconcile).
71. [L] The period: Cremona's series at each real place; `Ω_{A_f} = covol(Λ⁺)/√5 = 7.33267199028673986…`, covol Λ = 105.895…, `c_∞ = 1`, integral differentials `𝔡⁻¹f₆ = (1/√5)ℤ[φ]f₆`, change of basis determinant `−1/√5`. [computation, 200 bits] **missing** (the series is a theorem; the numbers are numerics: [out] as Lean).
72. [L] The BSD ratio `R(D)` equals `Ω` at `D = −15, −20, −23, −35, −39, −40, −43` (40 digits); `κ²|Ш(A_f)| = [ℤ[φ]P : ℤ[φ]y_K]²` with `c₁₆₇ = 1`, torsion 1. The bookkeeping [L]; the numbers [out]. **missing**.
73. [done on named statements: `ThesisCh5.GoldenSurface.root_number` (a₁₆₇ = −1, w = +1, ε = −1 from the tree's `frob_on_golden`), `analytic_rank_one`, `rank_two`, `sha_finite` (Kolyvagin–Logachev named), `mordell_weil_golden` (A_f(ℚ)/tors ≅ ℤ[φ], by `rank_one_of_finrank_two` on `GoldenPID.isPrincipalIdealRing`, proved)] [L] Root number −1 (`a₁₆₇ = −1`, Atkin–Lehner +1); `L(f₆, 1) = 0`, `L′(f₆, 1) = 0.81964…, 1.11670…`; Kolyvagin–Logachev ⇒ `rank A_f(ℚ) = 2`, Ш finite; `A_f(ℚ)/tors ≅ ℤ[φ]·P` up to finite index. **tree:** the AL sign `Theorems/Thm_RH_Connect_BrandtGolden_golden_in_AL_plus`, `Spectrum167:fricke_plus`; rank, Ш: LMFDB-level facts in the memory note (rank 2 and Ш = 1 proved there), not Lean; `Dec30/GoldenTwists/NoPoints` (join 572) has the twists. **missing** (as Lean statements; named outside theorems).
74. [done on named statements: `ThesisCh5.GoldenSurface.heegner_span` (the Heegner points span ℤ[φ]·y_K), `multiplier_norms`, `kohnen_inert` (zero at the ten inert d, on `ThesisCh7.Spectral.heegner_symbols`); the 36 points themselves are receipt 109] [L] Every Heegner point for the 36 discriminants below 200 is `±φᵏ`, `±√5 φᵏ` or `±2φᵏ` times one point; the multipliers are the weight-3/2 Kohnen coefficients (GKZ), zero at every inert discriminant. [computation] **missing** (join 572's note has the D = 43, 67, 163 ratios).
75. [L] Heights `h₁ = 0.176895449810` at the matter place `a₂ ↦ −φ`, `h₂ = 0.141127694506` at `a₂ ↦ 1/φ`. [out: numbers]
76. [done (wire): `ThesisCh5.Wires3.golden_side` (a₁₁ = 0; the search to 300 open`] [L] `f₆` is not CM: only `a₁₁ = 0` among `p < 300`. **tree:** `ThesisCh4/HeckeLadder:golden_hecke_table` (`a₁₁ = 0`, and no other zero to 97); 101–293 **missing**.
77. [done (named): `ThesisCh5.GoldenSurface.moduli_dims` (Hilbert modular moduli named)] [L] RM abelian surfaces have 2-dimensional moduli, elliptic curves 1-dimensional: the golden sector is not an elliptic modulus. **missing** (named).
78. [out] The golden sector as the jitterbug's quasicrystal inflation; the Elser–Sloane route; `m = m_e φⁿ` and Koide (chapter 7); the P⁵[3] motive reading; the adelic lift.

## §5.3.4–5.3.5 The wild sector and its Galois group

79. [done: `RH.DedekindGalois.Qb.galois_bijective`, `galois_S12`, `card_galois` (order 12!), on Dedekind's theorem `RH.DedekindGalois.dedekind_frobenius` (new, `Vendor/Whole/Dec31/DedekindGalois/`)] [L] `Gal(Q_b/ℚ) = S₁₂`, order 12!. **Tom:** `QbCoreIdentities:orbit_b_galois_order` (sage), `OrbitSmoothnessGeometry:galOrbitB_order` (native, a literal). **missing**.
80. [fix] "The 12 eigenvalues are algebraic integers in ℚ(√−167) + wild": the roots are real, `disc(Q_b) > 0` (Sage: squarefree part 42201142751074381537), so ℚ(√−167) is not a subfield of the splitting field; its quadratic subfield is ℚ(√disc). [L] as corrected: `disc(Q_b) > 0` and is not a square. **tree:** real roots `OrbitThreshold:orbitB_roots`, `CharPoly:qb_roots_eq`; the discriminant **missing**.
81. [L] h(−167) = 11; the 11-dimensional CM part of `S₃(Γ₀(167), χ₋₁₆₇)` is spanned by the Hecke characters of `Cl(ℚ(√−167))`. **tree:** h: `Cascade:class_numbers`. **Tom:** `ClassNumberOf167:classNumberMinus167` (an abbrev, placeholder by his own note). The CM dimension **missing**.
82. [done (wire): `ThesisCh5.Wires.deuring_every_level`, `class_relation_two`] [L] The Ono–Saad form of the Eichler–Selberg trace formula (Hurwitz class numbers `H(4q − s²)`). **tree:** `Dec29/DeuringCount/ClassRelations:classRelation_two_proved`, `towerOne_iff_eichlerSelberg_proved` (the class-number relations behind the trace formula). The level-4 denominator 1/144 reading [out].
83. [out] The perfect-square orbit radii `{16, 64, 144, 225, 529}` (chapter 4's OB-02/03 refute the radii); "wild = the reduction's maximal-disorder face".
84. [done: `Qb.qb_irreducible` (mod 5, Rabin), `Qb.eleven_cycle` (mod 11), `Qb.transposition` (mod 13, σ¹⁵ a swap); each factorisation a kernel-checked list identity (`fac11`, `fac13`)] [L] `Q_b mod 11 = (linear)(irreducible of degree 11)`; `mod 5` irreducible; `mod 13` cycle type `[1,1,2,3,5]`, odd. (Sage confirms all three.) **missing** (finite factorisations over `ZMod p`).
85. [done, corrected: the 11-cycle fixing a point (mod 11) + transitivity make the group primitive; the transposition σ₁₃¹⁵ and Jordan (Mathlib `subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`) give S₁₂ (`RH.DedekindGalois.eq_top_of_cycle_of_swap`); no list of 2-transitive groups, no 7-cycle needed] [fix][D] The chapter's Galois argument does not close: its candidate list omits **PGL(2, 11)** acting on 𝐏¹(𝔽₁₁), which contains a 12-cycle (odd) and an 11-cycle fixing one point; and M₁₁, M₁₂, PSL(2, 11) on 12 points do contain 11-cycles fixing a point. Corrected argument: mod 37, `Q_b` factors `[1, 4, 7]` (and mod 43 `[5, 7]`), so the Galois group has an element whose 20th power is a 7-cycle; the 11-cycle fixing a point makes the group 2-transitive, hence primitive; Jordan's theorem (a primitive group containing a `p`-cycle with `p ≤ n − 3`) gives `A₁₂` or `S₁₂`; the odd class mod 13 gives `S₁₂`. **missing**.
86. [out] "The 12 generations are structurally inseparable"; "no algebraic shortcut".

## §5.3.6 Three sectors, three projections

87. [out] The three-sector table as one picture (identification).
88. [L] The Elser–Sloane 4 × 8 rotation has entries in `{0, ±1, φ, 1/φ, φ²}`. **tree:** `Nov01/E8Fold` (the fold), `FrameworkJoins2:e8_h4_shared_coxeter`. The entry set **missing**. The Brandt readings of the entries [out].
89. [done (wire): `ThesisCh5.Wires3.e8_wire`] [L] The golden fold sends the 240 roots to two shells of 120, `|π∥|² = 4` and `4 + 4φ = 4φ²`, ratio φ²; each shell has 60 antipodal, 1920, 3240, 1920 pairs at inner products −2(…); antipodal pairs stay in one shell. **tree:** `Nov01/E8Fold:two_shells_vendored`; chapter 4 item 11 (`|x∥|²|x⊥|² = 4/5`). The pair distributions **missing**.
90. [L] The golden part over the rational part is `1/√2` on shell 1 and `√2` on shell 2. **missing** (check against the normalisation of item 89).
91. [out] The fold as a Wick rotation (Euclidean/Lorentzian shells), Newman–Janis `z → z + ia`.
92. [done: `ThesisCh5.Quick.golden_norms` (with `HeckeTable.hecke_six_traces`: 20 = tr T₄)] [L] `N(2) = 4`, `N(2 + φ) = 5`, `N(2φ + 3) = 11` in ℤ[φ]; `4 + 5 + 11 = 20 = N_B₂`. **tree:** `ThesisCh4/Substrate:norm_q_sub_phi_sq` (the norm form); the three values **missing** (one `norm_num` each). The Pythagorean and matter-prime readings [out].
93. [done (wire): `ThesisCh5.Wires3.golden_side`] [L] Weyl–Ricci: `R(q) = (q² − 3q + 1) + N(a_q(f₆))` = −2, 0, 12, 34 at q = 2, 3, 5, 7; the Weyl part is `T² + T − 1` at `T = q − 2`. **tree:** `HeckeLadder:weyl_ricci_table`, `ricci_seven_sigma3`, `GoldenCore:weyl_shift`, `ricci_three`, `weyl_ricci_two`, `weyl_ricci_three`.
94. [out] "The YM vacuum is Ricci-flat"; the proton cost `34 = 29 + 5`; "walk counts are curvature sums".
95. [fix] "The golden and wild sectors are algebraically disjoint because √5 is not in ℚ(√−167)": the wild splitting field does not contain ℚ(√−167) (item 80); disjointness has to be stated as `ℚ(√5) ⊄ splitting field of Q_b` (its only quadratic subfield is ℚ(√disc Q_b), and `disc Q_b` is not 5 times a square). [L] as corrected. **missing**.
96. [done in part: `Gal(orbit-b) = S₁₂` is `Qb.galois_S12`; orbit-a (C₂ = the golden pair) and the degree-26 weight-4 lift open] [L] `Gal(orbit-a) = C₂`, `Gal(orbit-b) = S₁₂`; the weight-4 lift of degree 26 has Galois group `S₂₆`. **Tom:** `OrbitSmoothnessGeometry:smoothness_gap`, `weight4_lift_rougher` (native, literals). **missing**.
97. [done (wire): `ThesisCh5.Wires3.golden_side`] [L] The chapter's own correction of 09-07: `f₆` is not dihedral (no CM; only `a₁₁ = 0` below 300). Joined with item 76.
98. [done (wire): `ThesisCh5.Wires2.fricke`] [fix] "exactly two cuspidal orbits because 167 is prime, one Galois orbit per Atkin–Lehner eigenspace": Galois orbits are not Atkin–Lehner eigenspaces in general (an AL eigenspace can hold several orbits; 173 and 181 are examples where the split is `(4, 10)`, `(5, 9)` and the orbit structure must be checked separately), and Maeda in the level aspect is a conjecture. At 167 the AL split `(2, 12)` coincides with the Galois orbits: [L] at 167. **tree:** `Spectrum167:fricke_plus`, `fricke_minus` (the AL split is the factor split).
99. [out] Smooth = shear, rough = compression; the F₄ matter side and G₂ gauge side of the bridge problem (chapter 13).

## §5.3.6b Hecke universality across q = 2, 3, 5, 7

100. [L] `charpoly(B₃(167)) = (T − 4)(T² + T − 1)Q_b⁽³⁾`. **tree:** `HeckeLadder:B3`, `GoldenCore:b3_on_golden`, `b3_block`, `Cascade:golden_T2_T3`; `RicciBrandt/BrandtMatrix167:b3_167_four_regular`. The full factorisation **missing** (a `charpoly_of_krylov` certificate as in `Signatures`).
101. [done (wire): `ThesisCh5.Wires2.hecke_algebra`] [L] `T₂, T₃, T₅, T₇` commute on the explicit matrices. **tree:** `FrameworkJoins2:t2_t3_commute`, `t5_t7_commute`; `Exchange167:hecke_commute`.
102. [L] On the golden plane `a₂ = 1/φ` (one place), `a₃ = −a₂ − 1`, `a₅ = −1`, `a₇ = a₂ − 2`; orbit-a factors `T² + T − 1`, `T² + T − 1`, `(T + 1)²`, `T² + 5T + 5`. **tree:** `HeckeLadder:golden_hecke_table` (to `q = 97`), `FrameworkJoins2:hecke_same`, `golden_composites`.
103. [fix] "roots `a₀ − 2` and `ā₀ − 2 = −φ − 1 = −φ²`": `ā₀ − 2 = −φ − 2 = −(φ² + 1) = −√5·φ`; the roots of `T² + 5T + 5` are `(−5 ± √5)/2 = −1.382, −3.618`. [L] as corrected.
104. [done (wire): `ThesisCh5.Wires2.hecke_algebra`] [L] Perron eigenvalue `q + 1` = 3, 4, 6, 8, and the orbit-b factor keeps degree 12 at each q. **tree:** regularity `b3_167_four_regular`, `FrameworkJoins2:b5_167_six_regular`, `b7_167_eight_regular`. The degree-12 factor at q = 3, 5, 7 **missing**.
105. [out] "The golden polynomial persists at the two forces closest to the golden fold" (the Wick-angle reading).
106. [done: `HeckeTable.hecke_traces`] [L] `Tr B_q = 4, 6, 8, 14` at q = 2, 3, 5, 7. **tree:** `b167_trace`, `b3_167_trace`; `FrameworkJoins2:B5_167`, `B7_167` (the matrices); the q = 5, 7 traces **missing** (one `decide +kernel` each).
107. [done: `HeckeTable.hecke_traces`] [L] `Tr B_q² = 50, 72, 136, 192`. **tree:** `b167_sq_trace`, `b3_167_sq_trace`; q = 5, 7 **missing**. [out] `α = 1/√50`, `α_s = 1/√72` (chapter 9's running is not Lean).
108. [done: `HeckeTable.hecke_traces`] [L] `Tr B₃³ = Tr B₃² = 72`; `Tr B₂³ = 34 ≠ 50`. **tree:** `b167_cube_trace`; `Tr B₃³` **missing**.
109. [done: `HeckeTable.cross_hecke`] [L] `Tr B₃² − 3·15 = 27 = |det B₂(167)|`. **tree:** `det_B` (−27), `b3_167_sq_trace`; the identity **missing** (one line).
110. [done: `HeckeTable.hashimoto_table`] [L] `Tr(a_q) = −1, −1, −2, −5`; `Δ_q = Tr² − 4q = −7, −11, −16, −3`. **tree:** `golden_hecke_table` (traces); `AlphaDigits:bFrust_eq` (q = 2). **Tom:** `HeckeBasisSplitting:hashimoto_discriminant_orbit_a`, `orbit_a_trace_is_neg_one` (std). q = 3, 5, 7 **missing**.
111. [fix] "All four discriminants are negative, forced by Deligne at every Hecke frequency": Deligne bounds each embedding, `|a_q^σ| ≤ 2√q`, so `|Tr a_q| ≤ 4√q`; `Tr² < 4q` does not follow (q = 7 has `Tr² = 25` against `4q = 28` by computation only). [L] as corrected: `Δ_q < 0` at q = 2, 3, 5, 7 by the table.
112. [done: `HeckeTable.hecke_six_traces`] [L] `N_B₆(B_q) := Tr T_{q⁶}` = 144, 1251, 19613, 136919; `N_B₂(B_q)` = 20, 27, 61, 87; minus `|Δ|`: 137, 1240, 19597, 136916. **tree:** q = 2: `nb6_is_144`, `AlphaDigits:NB6_eq`; q = 3, 5, 7 **missing** (the `heckeMat q` recursion of `AlphaDigits` at the three matrices).
113. [fix, carried from chapter 6 item 19] The recursion `p_k = λp_{k−1} − q·p_{k−2}` from `p₁ = λ` gives `Tr T_{q^k}`, the Hecke operators, not non-backtracking walk counts (those have `A₂ = B² − (q + 1)I`). Every "N_B_k" and "NB_k" in the chapter is `Tr T_{q^k}`.
114. [out] "Only at q = 2 does the backbone give a clean constant; the EM backbone is the Banach saddle".
115. [done: `HeckeTable.hashimoto_table`] [L] Hashimoto phases: `cos²θ_q = Tr²/(4q) = 1/8, 1/12, 1/5, 25/28`, `sin²θ_q = |Δ_q|/(4q) = 7/8, 11/12, 4/5, 3/28`; `θ₅ = arccos(1/√5) = arctan 2`. **missing** (field arithmetic).
116. [out] `1/12` as Connes' `ξ₀`; `1/8 = 1/rank E₈`; `θ₅` as the Kerr extremality angle; `4/5` as the Kerr/CFT central charge per quantum (the equality `c_i/J_i = 12/15` is chapter 4's).
117. [L] `Im μ = √|Δ_q|/2`: `√7, √11, 4, √3`; only q = 5 rational. **missing**.
118. [D] The fourteen cuspidal phases on the q = 2 circle sum to `6.857π`; is the deficit from 7π exactly π/7? (The chapter: open.) **missing** (the sum is `Σ arccos(λ_i/(2√2))`; a closed form would come from `charpoly_roots`).
119. [done (wire): `ThesisCh5.Wires3.golden_side`] [L] `2cos(π/n)` = 1, √2, φ, √3, `2cos(π/7)` at n = 3 … 7; the crystallographic orders are `{1, 2, 3, 4, 6}`. **tree:** `Theorems/Thm_Thermo47_two_cos_pi_div_five` (`2cos(π/5) = φ`), `Dec30/TwinLink/SpinFrames:cos_pi_div_five_gold`; Mathlib `Real.cos_pi_div_four`, `cos_pi_div_six`; crystallographic restriction: Tom's `YangMills/CrystallographicRestriction3D` (in the build as `Theorem_YM3`). n = 7 **missing** (its minimal polynomial `x³ − x² − 2x + 1`).
120. [done (wire): `ThesisCh5.Wires3.golden_side`] [L] `tan²(Wick) − tan²(magic) = 1/φ`. **tree:** `ThesisCh4/Substrate:wick_magic_gap` (chapter 6 item 38).
121. [out] Quark oscillation readings; "π generates the other irrationals".

## §5.3.6c The velocity angle

122. [L] Mass and momentum fractions `cos²θ_q`, `sin²θ_q` (item 115); Lorentz factors `secθ` = `2√2`, `2√3`, `√5 = φ + 1/φ`, `2√7/5`. **missing** (arithmetic; `√5 = φ + 1/φ` is `FrameworkJoins:golden_disc_eq_S`-type).
123. [L] The electron anchor: `x = 2^s + 2^{1−s} = 2√2 cos(τ log 2)`; `x = 1` gives `θ_e = arccos(1/(2√2)) = 1.2094292028881888…`, `τ_e = 1.7448375133130819…`, `cos²θ_e = 1/8`, equal to the EM orbit-trace phase because `−Tr a₂ = 1`. **tree:** `RH.GapSurvival.spectral_rapidity` (the coordinate). The identity **missing** (one line); the digits [out].
124. [done (wire): `ThesisCh5.Wires.golden_census`] [L] For p < 400, `T² + T − 1 | charpoly B₂(p)` exactly at 23, 67, 107, 167, 191, 199, 251, 383; at 251 the golden space is 4-dimensional. **tree:** `Nov20/LevelJoin/Phi4Cert:goldenSector_23 … goldenSector_251`, `finrank_goldenSector_251`, `noGolden_11 … noGolden_293` (every prime 11 ≤ p < 300). 307–397 (with 383) **missing**.
125. [L] Orbit phase against eigenvalue phases: `cos θ_orbit = −(cos θ₁ + cos θ₂)` in the chapter's normalisation; Satake angles 1.350511052940, 2.179813245556. [L] the identity (check the factor: with `cos θ_i = λ_i/(2√2)`, `Σ cos θ_i = Tr/(2√2)` while `cos θ_orbit = −Tr/(2√2)`). Digits [out]. **missing**.
126. [L] At the eigenvalue level the only rational `cos² = λ²/(4q)` in the tower are the photon at every level and `λ = −2` at 197 (`cos² = 1/2`, `θ = 3π/4`). **tree:** `Signatures:spectrum_197` (the spectrum at 197). The census statement **missing**.
127. [out] "Gravity is weakest because it is almost pure rest mass"; `2√2` as Tsirelson; "E² = p² + m² is Pythagoras on the Ramanujan circle" (the photon has θ = 0 in one sentence and 90° in the next: the reading is not consistent).

## §5.3.7 The four-level tower

128. [L] `dim S₂(Γ₀(p))^{W_p = +1} = g(X₀⁺(p))` (Atkin–Lehner, Ligozat); values 2, 6, 5, 11 at 167, 197, 263, 349; complements 12, 10, 17, 17. **tree:** `FrameworkJoins:alTable_from_fricke`, `orbit_a_chord`, `orbit_b_chord`; `Cascade:fricke_fixed`. **Tom:** `Ch5/FourLevelTower:orbit_a_dims`, `orbit_b_dims` (native). The cotangent identity **missing** (named).
129. [fix] The table heads the W = +1 column "dim(orbit-a)"; at 197, 263, 349 there is no golden factor (`Cascade:lepton_no_golden`), so "orbit-a" there means the W = +1 cuspidal space, not a golden sector.
130. [L] Chords `2 + 6 + 5 + 11 = 24`, `12 + 10 + 17 + 17 = 56`, `Σ g(X₀(p)) = 14 + 16 + 22 + 28 = 80`, `Σ h(−p) = 11 + 10 + 13 + 14 = 48`. **tree:** `FrameworkJoins:orbit_a_chord`, `orbit_b_chord`, `genus_chord`, `class_number_chord`, `class_chord_48`.
131. [done: `HeckeTable.det_197_is_points_167`] [L] `det B₂(167)/3 = −9`, `det B₂(197)/3 = 52 = #E₁₉₇(𝔽₁₆₇)`? (the chapter: `52 = #E₁₉₇(𝔽₁₆₇)`; `#E₁₉₇(𝔽₁₆₇) = 156`, so the equality is `det B₂(197) = 156 = #E₁₉₇(𝔽₁₆₇)`). **tree:** `Signatures:dets` (`det B₂(197) = 156`), `det_B` (−27), `Theorems/Thm_RH_Connect_CoxeterFrobenius_points_167` (156). [fix] the chapter's "52 = #E₁₉₇(𝔽₁₆₇)" should read "156 = 3·52 = #E₁₉₇(𝔽₁₆₇)"; join: `dets` with `points_167`.
132. [L] The weight-4 newform orbit of degree 26 at 167 and 263 has Galois group S₂₆ (no F₄ action). **missing**. [out] "do not re-open the F₄ question" (recorded).
133. [done: `ThesisCh5.Quick.prime_of_hss` (every prime, structural), `tower_degrees`] [L] Each tower prime is the unique prime with its `(H(p), p mod 12)`; degrees `H(p) + 1 = 16, 18, 24, 30`. **missing** (finite: `H(p) = ⌊p/12⌋ + ε` determines p up to the residue class).
134. [done (wire): `ThesisCh5.Wires3.counts`] [L] `Σ m_i(E₈) = h·rank/2 = 120`. **tree:** `FrameworkJoins2:e8_coxeter_sum`, `e8_coxeter_sum_formula`.
135. [out] Dechant's 3D origin of E₈ (cited theorem); the three-stage provenance; `n_e = 2F₁₀ − F₄ = 107` [L: `FrameworkJoins2:n_e_via_fibonacci`].

## §5.3.8 Walk counts and the tower

136. [done (wire): `ThesisCh5.Wires2.hecke_algebra`] [L] `σ₁ … σ₆ = 4, 50, 34, 278, 284, 1844`. **tree:** `RicciBrandt/BrandtMatrix167:b167_trace … b167_six_trace` (Tom's names), `FrameworkJoins:σ_values`, `AlphaDigits:sigma_values`.
137. [done (wire): `ThesisCh5.Wires2.hecke_algebra`] [L] Orbit-b power sums `p₃⁽ᵇ⁾ = 11`, `p₅⁽ᵇ⁾ = 52`. **tree:** `RicciBrandt/BrandtMatrix167:p3b_is_beta0`, `p5b_is_dimF4`; `FrameworkJoins:β₀_from_orbit_b`.
138. [out] `97 = σ₂ + L₈`, `1836 = 34·54`, `273 = 278 − 5` (chapter 7's backbones; `FrameworkJoins:proton_backbone`, `pion_backbone`, `z_boson_backbone` have the arithmetic).
139. [done in full: `ThesisCh5.BowenLanford.periodic_eq_orbit_sum` (#Fix(fⁿ) = Σ_{d∣n} d·π_d for any map), `card_fix`, `edge_trace` (periodic points of the edge shift = tr Bⁿ), `orbitWeight_eq_orbits_of`, **`prime_orbits_167_counted`** (the π_d are the numbers of prime closed orbits)] [done: `FlipOrbits.walks_are_orbit_sums, prime_orbits_167, det_as_orbits (the orbit-count meaning for all d open)`] [L] Bowen–Lanford: `1/det(I − uB) = Π_d (1 − u^d)^{−π_d}`, so `σ_k = Σ_{d|k} d·π_d`; at 167 `π_d = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881` (d ≤ 12). **missing** (the divisor sum is Möbius inversion of the traces; the product formula is a theorem for nonnegative integer matrices).
140. [done: `ThesisCh5.BowenLanford.pencil_rescale`] [L] `det(I − uB) = det(I − tB + 2t²I)/(1 + 2t²)^{15}` under `u = t/(1 + 2t²)`. **tree:** `Dec30/ThesisCh5/Hop:pencil_split` (`(1 + qt²)(1 − a·hop) = 1 − at + qt²`), `hop`; the determinant form **missing** (one step from `pencil_split` on the eigenvalues).
141. [out] The clean negative census (no framework integer among the `π_d` beyond the base rate).
142. [done: `HeckeTable.tower_walks`] [L] Tower walk counts: 197: `H = 17`, `σ = 1, 53, 13, 273`; 263: `23; 2, 72, 26, 380`; 349: `29; 3, 89, 21, 477`. **tree:** `Signatures:charpoly_197`, `charpoly_263`, `charpoly_349` (the traces follow by Newton, `Nov15/NewtonBridge`); the values **missing** as a statement.
143. [done: `HeckeTable.tower_chords`] [L] `σ₁σ₃ + 1 = 137` at 167; `2σ₂ + σ₁ = 107` at 197. **missing** (arithmetic on item 136, 142).
144. [done: `HeckeTable.tower_chords`] [L] `σ₁ + σ₂ = 54` at 167 and 197, 74 at 263, 92 at 349; `Q_b′(1) = 54`; excesses `20 = Tr T₄(167)`, `38 = Tr T₁₆(167)`. **tree:** `Theorems/Thm_RH_Connect_BrandtCharpoly_qb_deriv_evals` (`Q_b′(0) = 120`, `Q_b′(1) = 54`). The cross-level equalities **missing**.
145. [done: `HeckeTable.tower_chords`] [L] `Σσ₁ = 10`, `Σσ₂ = 264 = 8·3·11`; `det B₂(349) = 48`. **tree:** `Signatures:dets` (48). The sums **missing**.
146. [L] `Q_a′(1) + 3Q_b′(1) = 3 + 162 = 165 = 15·11`; `H(p)·h(−p)` = 170, 299, 406. **missing** (arithmetic). [out] Connes' 170 GeV.

## §5.3.9 Walk-order decomposition

147. [done: `Chirality.heckePowM_golden, golden_trace, orbitA_table`] [L] Orbit-a `Tr T_{2^k}` on the golden pair: −1, −1, 0, −3, 9, 4, −25, 7, 24, −11 (k = 1 … 10), the same at every level with the golden factor. (Sage confirms.) **tree:** `Spectrum167:T4_golden` (k = 2 on the golden vectors). **Tom:** `WalkOrderSectorDecomposition:orbitA_recurrence_k4 … k10` (std, literal arithmetic), `ArithmeticSkeleton:orbitA_powersum_is_signed_lucas` (native). Level-independence **missing** (it is a statement about `T² + T − 1` alone: prove for the 2 × 2 block `goldBlock`).
148. [done: `Chirality.orbitA_recurrence (k ≤ 40), orbitA_charpoly`] [L] The recurrence `P_k = −P_{k−1} − 3P_{k−2} − 2P_{k−3} − 4P_{k−4}`, `(P₀ … P₃) = (2, −1, −1, 0)`, characteristic polynomial `x⁴ + x³ + 3x² + 2x + 4 = (x² − x/φ + 2)(x² + φx + 2)`. **missing** (the factorisation and the recurrence for all k).
149. [done: `Chirality.sector_table`] [L] Orbit-b: 2, 14, 3, 10, −12, 13, 34, −72, 103, −274; cuspidal totals 1, 13, 3, 7, −3, 17, 9, −65, 127, −285; `4 + 13 = 17` at k = 6. **Tom:** `Ch5/WalkOrderDecomposition:nb*_eq`, `orbit_b_nb2_eq_dimG2`, `lucas_plus_fibonacci` (native); `WalkOrderSectorDecomposition:orbitB_nb2_is_14` (sage). **missing** in the tree (subtract the photon's `Tr T_{2^k}` from `heckeMat 2 B167 k`).
150. [out] k = 2 as "dynamical dim G₂"; "the sign change at k = 5 is pentagonal frustration".
151. [fix] Carried: these are Hecke traces (item 113), not non-backtracking counts.

## §5.3.10 The chirality identities

152. [done: `Chirality.fRR, fRR_eq`] [L] `f_RR(k) = a₊p_k(1/φ) + a₋p_k(−φ)`, `a± = (5 ∓ √5)/20`, `a₊/a₋ = 1/φ²`. **Tom:** `ChiralityTheorem` (27 theorems; all but `chebyshev_swap` are literal arithmetic placeholders by his own comments). **missing** in the tree.
153. [L] (i) Both golden eigenvectors have zero G-sector component, `(x, 0, −x)` on (R, G, B). **tree:** `Spectrum167:plane`, `miller_independent` (the Miller planes), `GoldenCore:golden_off_cm` (support `{4, 6, 7, 8}`). The sector statement **missing** (needs the chapter's R/G/B partition of the 15 cells).
154. [done: `Chirality.fRR_zero; Tom's chebyshev_swap, chebyshev_swap_sends_to_other`] [L] (ii) `p₂(1/φ) = −φ`, `p₂(−φ) = 1/φ` (the swap), so `f_RR(2) = 0`; k = 2 is the only zero for k ≤ 30 (Sage: also ≤ 20 checked here). **Tom:** `ChiralityTheorem:chebyshev_swap`, `chebyshev_swap_sends_to_other` (std, genuine). **tree:** `Spectrum167:T4_golden` (the swap on the vectors). Port `chebyshev_swap` under his name; uniqueness **missing**.
155. [done: `Chirality.two_fRR_int (2f ∈ ℤ, stronger)`] [L] (iii) `4f_RR(k) ∈ ℤ` for every k. **missing** (from `a± ∈ (1/20)ℤ[√5]` and the recurrence).
156. [done: `Chirality.fRR_values`] [L] (iv) `2f_RR(14) = 144`. (Sage: `4f_RR(14) = 288`.) **Tom:** `four_fRR_14_is_288` (literal). **missing**.
157. [L] (v) The aggregate weight matrix on {R, B} is `½[[1, −1], [−1, 1]]`. [fix] That matrix is `½(I − σ_x)`, a projector, not `½(I + σ_z) = [[1, 0], [0, 0]]`. [L] as corrected. **missing**.
158. [done: `Chirality.fRR_values`] [L] `4f_RR(11) = 56`, `4f_RR(12) = −42`, `4f_RR(17) = 488`, `f_RR(20) = 428` (Sage confirms all). **missing**.
159. [out] "The golden ratio IS the chirality operator"; "chirality enters through the weak vertex"; `428 = 429 − 1` and the `2π/143` electron.

## §5.4.1–5.4.2 Why 167: the six conditions

160. [done: `Ch5.c1_* (numbers); the ss criterion still named`] [L] C1: j = 0 ss ⇔ `p ≡ 2 (3)`; j = 1728 ss ⇔ `p ≡ 3 (4)`; both ⇔ `p ≡ 11 (12)`; `167 ≡ 11`, `163 ≡ 7`. **tree:** the two CM cells are supersingular at 167 as vertices of the network (`RH.Thesis.FLT167.ssJ_zero`, `Connect167:frob167_fixes_CM`). The mod-3/mod-4 criterion **missing** (named). **Tom:** `Ch5/Theorem16L:c1_*` (native), `Prime167Forced:p167_j0_supersingular` (sage).
161. [done: `HeckeTable.class_numbers_163`] [L] C2: `h(−167) = 11`, `h(−163) = 1`. **tree:** `Cascade:class_numbers` (167); 163 **missing** (one `decide +kernel` on `RH.Gross23.hurwitz12`). **Tom:** `Theorem16L:c2_class_number` (`11 = β₀`, a constant identity only).
162. [out] "Matter requires a nontrivial class group"; at 163 "no matter structure".
163. [done (wire): `ThesisCh5.Wires.golden_census`] [L] C3: `T² + T − 1 | charpoly B₂(167)`, and not at 163. **tree:** `Phi4Cert:goldenSector_167`, `noGolden_163`; `CharPoly:cpZ_factor`. **Tom:** absent from `Theorem16L`.
164. [done in part: C4 at 167 (`Qb.qb_irreducible`, `Qb.galois_S12`); 163 open (needs its matrix)] [L] C4: `Q_b` irreducible with Galois group S₁₂ at 167; at 163 the cuspidal charpoly factors `1 + 5 + 7`. **missing** (irreducibility: from item 84's mod-5 irreducibility; 163 needs its matrix). **Tom:** absent from `Theorem16L`; `VacuumPrimeForced:cond4_wild_matter_degree` (`rfl` on a literal).
165. [done: `VacuumPrime.genus_163, cusp_dims; Tom's c5_163_fails`] [L] C5: `g(X₀(167)) = 14`, `g(X₀(163)) = 13`. **Tom:** `Theorem16L:c5_genus` (`(167 + 1)/12 = 14`), `GenusFormula:genus_163` (native). **missing** in the tree (the genus formula; item 48).
166. [done (wire): `ThesisCh5.Quick.voronoi_genus` (tree `ThesisCh8.Sept.voronoi_vertices` = `VacuumPrime.genus_167`)] [L] 14 is also the vertex count of the rhombic dodecahedron (FCC Voronoi cell). **Tom:** `G2AsOctonionAutomorphism:dim_G2_eq_genus_eq_voronoi` (`rfl` on abbrevs). **missing** (a count on the FCC Voronoi cell). The other readings of 14 [out].
167. [done: `VacuumPrime.cavity_lock (144, 117, 159, 141)`; **the census over every prime, 01-01: `Tr B(64) = 144` exactly at 167 and 431 (`CavityPrimes.cavity_primes`, `gross_trace_144`), so "144 at 167 alone" fails at 431, and with the genus 14 it is 167 alone among every prime (`cavity_and_genus`); at 367 the value is 196 = 14², not 361 (Eichler's sum); join 888**] [L] C6: `N_B₆(B₂(p)) = Tr T₆₄` is 144 at 167, 117 at 163, 159 at 173, 141 at 181; `361 = 19²` at 367; 144 at 167 alone among the 74 primes `11 ≤ p < 400`. **tree:** `nb6_is_144`; `Signatures:nb6_cascade` (23, 67, 107 and the lepton levels); 163, 173, 181, 367 and the census **missing** (the certificates `c163 …` would be needed).
168. [done (wire): `ThesisCh5.Wires3.e8_wire`] [L] `M₄(E₈) = 144`: the E₈ fourth moment `Σ_β (α·β)⁴ = 144` (Bannai–Sloane 7-design constant). **tree:** `Dec30/ThesisCh8/Roots:fourth_moment`, `moments_along_a_root`.
169. [done in part: `ThesisCh5.Quick.census` (19 primes ≡ 11 (12) in [11, 400); H(p) = 15 exactly at 167, 173, 181, each of genus 14); open: golden at 8 (needs 307–397), σ₁ = 4 at 10 and the unit-fraction census (need B₂(p) at every p < 400)] [L] The census counts: `p ≡ 11 (12)` at 19 primes, golden at 8, genus 14 at 3 (167, 173, 181), `σ₁ = 4` at 10, `Z_p(1) − H` a unit fraction at 23 and 197 only; no named property has prime set exactly `{167, 197, 263, 349}`. **tree:** golden part item 124. The rest **missing** (finite).
170. [done (wire): `ThesisCh5.Wires2.fricke`] [L] The AL split of `S₂(Γ₀(p))`: (2, 12) at 167, (4, 10) at 173, (5, 9) at 181; `(2, 12) = (rank G₂, |Φ(G₂)|)`. **tree:** 167: `Spectrum167:fricke_plus`, `fricke_minus`. **Tom:** `Theorem16L:g2_split_rank` (native). 173, 181 **missing**.
171. [out] "167 is the unique prime where the supersingular arithmetic and the E₈ geometry become the same integer"; the G₂ Cartan-plus-roots reading.

## §5.4.2b The CM/wild split; the self-loops

172. [done: `HeckeTable.class_numbers_163 (the 163 count via 12H(652) = 48)`] [L] 𝔽_p-rational vs 𝔽_{p²} cells: `15 = 11 + 4` at 167 (two Frobenius pairs), `14 = 2 + 12` at 163. **tree:** `Connect167:card_frob167_fixed` (167). **Tom:** `Prime167Forced:cm_wild_split_167`, `cm_wild_split_163` (sage). 163 **missing** (equivalently `(h(−163) + h(−652))/2 = 2`, from `hurwitz12`).
173. [L] The golden eigenspace is supported on exactly the 4 non-rational cells. **tree:** `GoldenCore:golden_off_cm` (support `{4, 6}` and `{7, 8}`), `Network:golden_is_frobenius_odd`, `Thm_RH_Connect_BrandtGolden_frob_minus_space`.
174. [D] Why the golden pair sits there: Frobenius (`W₁₆₇`, the permutation `(4 6)(7 8)`) commutes with B; its −1 space has dimension = the number of conjugate pairs = 2, and at 167 that 2-dimensional B-invariant space carries `T² + T − 1`. **tree:** `Connect167:brandt167_frob_invariant_vendored`, `frobMat_comm`, `frobMat_trace`; `Spectrum167:Wmat`. Joined.
175. [L] Automorphism orders of elliptic curves in characteristic ≥ 5 lie in `{2, 4, 6}`: no order 5. **tree:** `Dec29/DeuringCount/AutBound:orderOf_le_card_aut`, `formAut_le_card_aut`; `Theorems/Thm_RH_Connect_OrderLadder_no_order_five_quaternion_Q` (no order-5 unit in a rational quaternion algebra). The `{2, 4, 6}` statement **missing** as one theorem.
176. [done (wire): `ThesisCh5.Wires2.network_shape`] [L] The automorphism census `1 + 1 + 13 = 15`. **tree:** `Exchange167:w_census`. **Tom:** `Prime167Forced:aut_census_167` (sage).
177. [L] `Tr B₂(167) = 4 = 3 + 1` (Eisenstein + cuspidal), by Eichler's trace formula with the discriminants `s² − 8 ∈ {−8, −7, −4}`. **tree:** `Theorems/Thm_RH_Connect_BrandtCharpoly_trace_B` (4); `FrameworkJoins3:self_loops` (`1 + 2 + 1`); the trace-formula form **missing** (via `Dec29/DeuringCount/ClassRelations`). **Tom:** `Prime167Forced:self_loop_trace_167` (sage).
178. [out] "The jitterbug's crystal/quasicrystal split IS the self-loop/orbit-a split".

## §5.4.3 Theorem 1.6.L

179. [done: `VacuumPrime.vacuum_prime_conditions, Tom's Ch5.theorem_16L_conditions (C1, C2, C3, C5, C6; C4 open)`] [L] Theorem 1.6.L as the chapter states it: each of C1–C6 holds at 167 and fails at 163. **Tom:** `Ch5/Theorem16L:theorem_16L_conditions`, `VacuumPrimeForced:vacuum_prime_forced` (over native/sage pieces; C3, C4 absent). **tree:** C3 (item 163) and C6 (`nb6_is_144`) at 167; the conjunction **missing** (assemble from items 160–167).
180. [out] The chapter's own caveats: not every prime is ruled out, the six are not shown minimal, degree 2 is not shown forced; Viazovska, Moore and Eichler–Shimura enter as motivation, not as steps.

## §5.4.4 Borcherds–Heegner

181. [out] The 5-vs-1 asymmetry (Open Problem; chapter 13).

## §5.4.4b The golden cascade and the φ-closure primes

182. [L] The golden levels 23, 67, 107, 167 have Brandt dimensions 3, 6, 10, 15 (triangular `T₂ … T₅`), each with `(T − 3)(T² + T − 1)`. **tree:** `Cascade:cascade_golden`, `w23 … w167`.
183. [fix] "φ = (1 + √5)/2 − 1" and "the invariant core {3, φ, −1/φ}": the core is `{3, 1/φ, −φ}`, the roots of `T² + T − 1` (`{φ, −1/φ}` are the roots of `T² − T − 1`).
184. [fix] "After 167 the golden primes have generalized-pentagonal dimensions (15, 22, 57)": the next golden primes 191 and 199 have dimension 17, which is not generalized pentagonal (0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40, 51, 57, …); 251 has 22 and 383 has 33 (not pentagonal). The transition claim does not hold. [L] as corrected: the dimensions of the golden levels below 400 are 3, 6, 10, 15, 17, 17, 22, 33. **tree:** `Phi4Cert` (the golden levels to 293); the dimensions are `⌊p/12⌋ + ε`.
185. [out] "Eigenvalues of smaller levels embed into larger ones" and "tunnelling" (numerical closeness).
186. [L] `a₅(f₆) = −1`, `a₁₁(f₆) = 0`, `a₄₇(f₆) = 7`, and these are the only rational `a_p` for p < 100; `|a₄₇| ≤ 2√47`. **tree:** `HeckeLadder:golden_hecke_table` (to 97: `OnGolden B5 (−1) 0`, `B11`, `B47`), `RH.FltInputs.ramanujan_every_level` (the bound).
187. [fix] "47 ≡ 2 (mod 5) makes 47 inert in ℚ(√5), so Frobenius acts as a scalar on the coefficient field, forcing a₄₇ ∈ ℤ"; likewise "5 ramifies, which kills the golden irrationality": the splitting of p in the coefficient field does not force `a_p ∈ ℤ` (the a_p of a non-CM form with no inner twist are not constrained this way). That a₅, a₁₁, a₄₇ are rational is a computed fact.
188. [done: `HeckeTable.closure_sums`] [L] `5 + 11 + 47 = 63 = 7·9`; for (3, 4, 5): `e₁ = 12`, `e₂ = 47`, `p₂ = 50`. **tree:** `Cascade:three_four_five`, `FrameworkJoins:pythagorean_345`. The sums **missing** (one `decide`). [out] deuteron, SEMF, baryon-asymmetry, Boltzmann readings.

## §5.4.5 The curve route: E₁₉₇

189. [done: `HeckeTable.e197_invariants`] [L] `E₁₉₇: y² + y = x³ − 5x + 4` (197a1): `#E(𝔽₂, 𝔽₃, 𝔽₅, 𝔽₇) = 5, 4, 6, 11`; `c₄ = 240`; `Δ = 197`; `a₃ = a₅ = 0`. **tree:** `Def_RH_Lattice_OrderLadder:E197`, `E197_Δ`; `Thm_RH_Connect_CoxeterFrobenius_traces_first_ten` (`a₂ … a₂₉ = −2, 0, 0, −3, 4, −2, −8, −3, −3, 7`). `c₄ = 240` **missing** (one `norm_num`).
190. [L] It is the only curve of conductor < 10⁴ with good reduction at 2, 3, 5, 7 and these four counts (225e1/e2 match without the good-reduction qualifier); among the 58 prime-conductor curves < 500 it is unique. [census] **missing** (needs the Cremona table; named).
191. [done (wire): `ThesisCh5.Wires3.e197_wire`] [L] `#E₁₉₇(𝔽₁₆₇) = 156`, `#E₁₉₇(𝔽₂₆₃) = 238`, `#E₁₉₇(𝔽₃₄₉) = 370`, `#E₁₉₇(𝔽₃₁₁) = 339`. **tree:** `Thm_RH_Connect_CoxeterFrobenius_points_167`. 263, 349, 311 **missing** (same `numPoints` method).
192. [L] Hasse windows: a prime with `#E(𝔽_p) = N` lies in `[(√N − 1)², (√N + 1)²]`; checking every prime there, 156, 238, 370 are met only at 167, 263, 349. **missing** (finite; the Hasse bound is in the tree through `ramanujan_every_level`-type bounds, or Mathlib's for elliptic curves over finite fields if present).
193. [out] The muon-mass census (conditional on inputs fixed at 263; the chapter: "a consistency statement, not a derivation"); the tau admits many levels; the audits of 09-08.
194. [L] α control: at level 167 the δ = 0 fixed point is 137.031867026726 (= chapter 6 item 15); "level 137" gives 137.006162786390. [numerical] **tree:** `RH.DressedLight.every_coupling` (existence); the windows **missing**.
195. [done (wire): `ThesisCh5.Wires3.counts`] [L] `167, 263 ≡ 3 (4)`, `197, 349 ≡ 1 (4)`: inert vs split in ℤ[i]. **tree:** `FrameworkJoins:tower_mod4_split` (Tom's name).
196. [fix] "cross-level partners (H(263) = 13 = N₊(167))": `H(263) = 23`; 13 is `h(−263)` (`Cascade:class_numbers`: `hurwitz12 263 = 12·13`). The partnership is `h(−263) = 13 = N₊(167)`.
197. [done: `HeckeTable.e197_sym2_and_euler`] [L] `Π_{p ≤ 29} p/#E₁₉₇(𝔽_p) = (7·17·19·29)/(2¹⁰·3³·23)`; the first four factors give `7/44`. **missing** (from `traces_first_ten`).
198. [done: `HeckeTable.e197_sym2_and_euler`] [L] The Coxeter exponents split `{7, 17, 19, 29}` (sum 72) and `{1, 11, 13, 23}` (sum 48), total 120. **missing** (arithmetic). [out] mass/mixing reading.
199. [done (wire): `ThesisCh5.Wires3.e197_wire`] [L] Coxeter-pair products `a₁a₂₉, a₇a₂₃, a₁₁a₁₉, a₁₃a₁₇ = 7, 9, −12, 16`; `e₁, e₂, e₃` of `{9, −12, 16}` = 13, −156, −1728; `e₂ = −#E₁₉₇(𝔽₁₆₇)`; differences `{21, −28, −7}`. **tree:** `Thm_RH_Connect_CoxeterFrobenius_coxeter_pair_products`, `coxeter_sym_functions`, `e2_is_minus_points_167` (Tom's `CoxeterFrobenius`, there `by sage`, here proved). Differences **missing**.
200. [done: `HeckeTable.e197_sym2_and_euler`] [L] `a_p² − p` for p ≤ 29: 2, −3, −5, 2, 5, −9, 47, −10, −14, 20. **tree:** from `traces_first_ten`; `Thm_RH_Connect_CoxeterFrobenius_ladder_first_ten` (a related ladder test). The list **missing** (one `decide`). **Tom:** `CoxeterFrobenius:sym2_at_coxeter_primes` (std), `sym2_at_17_is_L8` (sage).
201. [out] "Five of the six theorems of the E₁₉₇ ↔ E₈ bridge" (the sixth is Ogg: `RH.OggTheorem.ogg`).

## §5.4.6 The geodesic selection rule

202. [done: `ThesisCh5.Quick.geodesic_selection` (t² − 4 ≡ (a − d)² mod N on Γ₀(N), so (t² − 4 | N) ≠ −1), structural] [L] A closed geodesic of trace t on `X₀(N)` needs `(t² − 4 | N) ≠ −1`. **missing** (named; the hyperbolic classes of Γ₀(N) of trace t).
203. [done (wire): `ThesisCh5.Wires3.golden_primes`; the geodesic statement `ThesisCh5.Quick.no_golden_geodesic` (no element of Γ₀(167) has trace ±3)] [L] `(5 | 167) = −1` (167 ≡ 2 mod 5): the golden geodesic (t = 3, D = 5, length `4 log φ = 2 arccosh(3/2)`) is absent from `X₀(167)`. **tree:** `Theorems/Thm_RH_Connect_BrandtGolden_no_golden_root_167` (`T² + T − 1` has no root mod 167, which is the same symbol), `OrderLadder:golden_root_iff_mod_thirty`. The geodesic statement **missing**.
204. [done: `HeckeTable.kronecker_table`] [L] Kronecker table: `(t² − 4 | 167) = −1` at t = 3, 7, 8, 12, 13, 17, 167 and `+1` at 4, 5, 6, 15, 23, 29, 137 (Sage confirms all 14). **missing** (Mathlib `jacobiSym`, `decide`).
205. [fix] "the same congruence that makes 5 inert in ℚ(√5) and gives the golden sector": 5 is ramified in ℚ(√5); `(5 | p) = −1` says p is inert in ℚ(√5). And the golden factor is not governed by `(5 | p)`: 191 ≡ 1, 199 ≡ 4, 251 ≡ 1 (mod 5) carry it with `(5 | p) = +1`. [L] as corrected: at the golden levels below 300, `(5 | p)` takes both signs (`Phi4Cert` with `jacobiSym`).
206. [out] "The vacuum is the geometry defined by what it removes"; "α⁻¹ = 137 is present".

## §5.5.1 The Hamiltonian

207. [done: `Ch5.photon_zero_energy (Tom's H167)`] [L] `H = 3I − B`: `H·1 = 0`; H is self-adjoint and `≥ 0` in `ℓ²(μ)`; `ker H` is the photon line. **tree:** `RicciClip:H167_isSymmetric`, `H167_isPositive`, `H167_nonneg_form`, `H167_ker_eq_span_photon`; `Spectrum167:H_photon`, `H_traces` (`Tr H = 41`, `Tr H² = 161`). **Tom:** `Ch5/HamiltonianGap:photon_zero_energy` (native).
208. [done: `tree RH.Thesis.RicciFlow.orbitA_laplacian_sum, orbitA_laplacian_prod (sum 7, product 11)`] [L] Golden energies `3 − 1/φ` and `3 + φ` (sum 7, product 11); orbit-b energies in ≈ [0.36, 5.36]. **tree:** `GoldenCore:golden_energy_two` (trace 7), `golden_energy_four`; `OrbitThreshold:eigenvalue_places`. The product 11 **missing** (det of `3 − goldBlock`).
209. [done (wire): `ThesisCh5.Wires.hop_wires`] [L] `K = I − uB = (1 − 3u)I + uH`; `charpoly(3) = 0`; the critical hopping `1/3` at every level; `a·m_W = (x − 3)/2` vanishes at x = 3. **tree:** `Hop:hop_photon` (`1/(q + 1)`), `Readings:photon_two_horizons`; the identity is one `ring`. **missing** as stated (trivial).
210. [out] "H is the Wilson fermion's Laplacian"; κ/κ_c for muon and tau (numbers).
211. [D] "H = 3I − B is forced by locality and reversibility" (an identification: any `f(B)` with `f(3) = 0` would do as well). [out]

## §5.5.2 The Ramanujan–Deligne gap

212. [done (wire): `ThesisCh5.Wires.cusp_gap`] [L] `|λ_cusp| ≤ 2√2`; gap `≥ 3 − 2√2 = (√2 − 1)²`; at 167 the top cuspidal `|λ| ≈ 2.639`, gap 0.3607. **tree:** `Ramanujan167:brandt167_ramanujan_vendored`, `RH.GapSurvival.ramanujan_two`, `Network:cusp_in_band`; gap: `Dec30/ThesisCh5/Family:photon_first_167`, `RH.ThesisCh9.gap_ge`; `RicciFlowMassGap`. The value 0.36067 as a window **missing**.
213. [done (wire): `ThesisCh5.Wires.cusp_ihara_circle`] [L] All 14 cuspidal `T₂` eigenvalues give Hashimoto roots of modulus √2 (`μ² − λμ + 2 = 0`, `λ² < 8`). **tree:** `Ramanujan167:ihara_root_on_circle_vendored`, `brandt167_ihara_rh_vendored`.
214. [fix] "The golden eigenvalues φ, −1/φ are visible in this spectrum": they are `1/φ` and `−φ`.
215. [done: `ThesisCh5.SmallEigenvalue.smallest_eigenvalue` (Q_b has a root in (−0.069, −0.067), every other real eigenvalue of B₂(167) has |t| > 2/5), `near_right_angle` (|arccos(λ/(2√2)) − π/2| < 1.6°)] [L] `λ₇ ≈ −0.068`, the smallest `|λ|`, within 1.6° of θ = π/2. **tree:** `OrbitThreshold:root_between`, `eigenvalue_places` (the roots located). The window **missing**; the readings (Goldstone, glueball, BF) [out].
216. [done: `Ch5.gap_positive, gap_at_framework_primes; YangMills.mass_gap_positive_at_*`] [L] `Δ(q) = (q + 1) − 2√q = (√q − 1)² > 0` at every q; `(q + 1)² > 4q`. **tree:** `FrameworkJoins3:ramanujan_squared_lt_eisenstein_squared`, `mass_gap_integer_form`; `RH.ThesisCh9.gap_floor_isGLB`, `Hagedorn:photon_first_tower` (the tower's greatest lower bound). **Tom:** `HamiltonianGap:gap_positive` (std, `nlinarith`), `MassGapPositivityInteger` (std). Port `gap_positive` under his name.

## §5.5.3–5.5.4 't Hooft; energy as flip count

217. [done (wire): `ThesisCh5.Wires2.hecke_algebra`] [L] `T₂, T₃, T₅, T₇, T₁₁, T₁₃` commute on the Brandt module. **tree:** item 101 (2, 3, 5, 7); `HeckeLadder:B11`, `B13` (the matrices); commutation with 11, 13 **missing**.
218. [out] B₂(167) as 't Hooft's 1993 automaton (the chapter: "a structural identification, not a derivation"); Witten's area term; energy as flip count; mass as colour defect.
219. [done (wire): `ThesisCh5.Wires.hop_wires`] [L] At s = 1, `u = 1/3`: the cost per flip `log 3` equals the graph's entropy per flip. **tree:** `Hop:hop_photon`; `RH.GapSurvival.spectral_rapidity`. [out] the "temperature" wording (the chapter's own: the cell has T_H = 0).

## §5.5.5 The Weil anchoring and Theorem 1.6.K

220. [(4) done at 167: `Dec31/JL167/JL:jl167_charpoly`; (1)–(3) as below] [L] The four-theorem chain: (1) B₂(167) is the norm-2 matrix on `Cl(O)`; (2) the theta series of a positive even rank-4 form of level 167 is weight 2 on Γ₀(167); the Gram `[[84, 167], [167, 334]] ⊗ I₂` has block det `84·334 − 167² = 167`; (3) Eichler's basis theorem: `M₂(Γ₀(167))` has dimension 15 and is spanned by the Brandt theta series; (4) Jacquet–Langlands on the 14 cusp forms. **tree:** (3)–(4): `Dec25/EichlerNew/DimTwo:dimGammaZeroTwo`, `eichler_jacquet_langlands_two'` (level-free, under hypotheses); the block det **missing** (`norm_num`); (1), (2) **missing**.
221. [fix] (3) "the 15 theta series of the ideal classes span M₂": the basis theorem is about Brandt's theta matrix `θ_{ij}` of `I_i⁻¹I_j`; one row spans `M₂` only if that vertex is a cyclic vector for the Hecke algebra (at 167 the photon vertex `e₀` must be checked; `CharPoly:cyclic_injective` has `e₄` cyclic for B).
222. [L] The chapter's own caveat: the Heisenberg representation is `167²`-dimensional, not 167. [out]
223. [out] `Γ_eff = −z + log P(z) + 122 log z` is spectral data, not the Chamseddine–Connes action (the chapter's own).
224. [done: `ThesisCh5.Wires2.pencil`; the product over the 14 newforms `ThesisCh5.BowenLanford.pencil_newforms` (on `JL167.jl167_charpoly`)] [L] Sector factorisation of the Bass–Hashimoto pencil: `det(I − uB + 2u²I) = (1 − u)(1 − 2u) Π_{f ∈ 𝓕} (1 − a_f(2)u + 2u²)` over ℚ[u]. **tree:** `RicciBrandt/Ricci167:pencil_photon_factor_167`, `pencil_eigen_167`; `IharaRicciOperator:iharaPencil`, `pencil_photon_factor`; `Hop:pencil_split`. The product over the 14 newforms **missing** (from `charpoly_eq`: `Π(1 − λu + 2u²) = u^{15}·2^{15}·… `; a one-step identity from the charpoly).
225. [done: `ThesisCh5.BowenLanford.pencil_parity` (45 odd, row sums {3, 4, 5}, c₂ − c₁ = 2·(−7))] [L] The chapter's own correction: this is not `Z_I(u)⁻¹`; the Bass prefactor `(1 − u²)^{r−1}` has `r − 1 = |E| − |V| = 15/2` (out-degree sum 45 is odd; the symmetrised matrix has row sums {3, 4, 5}), so no undirected multigraph has these data; Möbius inversion of the pencil gives `π₂ = −7`. [L] the parity fact. **missing**.
226. [done: `FlipOrbits.prime_orbits_197`; as orbit counts `ThesisCh5.BowenLanford.prime_orbits_197_counted`, `prime_orbits_263_counted`, `prime_orbits_349_counted`] [L] `π_d` at 197: 1, 26, 4, 55, 30; at 263: 2, 35, 8, 77, 46; at 349: 3, 43, 6, 97, 42 (d ≤ 5). **missing** (as item 139).
227. [L] Under `u = 2^{−s}`, `1 − a_f u + 2u² = L₂(f, s)⁻¹`; the product over q of the local factors (Jacquet–Langlands at each q, checked q ≤ 43) assembles `Π_f L(f, s)`. **tree:** `Readings:one_quadratic`, `hop_exponent`; `RH.OneUnit`. The L-function assembly **missing** (named).
228. [L] Theorem 1.6.K in the chapter's own precise form: the local factor has the partition-function form `1 − c_p p^{−s} + p^{−2s}` under `v = √q·u`; the identification with Hartnoll–Yang's gas is an identification. [L] the local-factor identity. **tree:** `Readings:hop_sech`, `hop_band` (`2√q·hop = sech(η_q + log ρ)`), `Hop:critical_hop`.
229. [done (wire): `ThesisCh5.Wires2.pencil`] [L] Hartnoll–Yang's averaged law `⟨log(1 − cr + r²)⟩ = −((p − 1)/2) log(1 − r²/p)` and the finite-level departure `−(tr B − 3)t/H_c + t²[3/2 − (tr B² − 9)/(2H_c)] + O(t³)`. **tree:** `RH.OpenEnd.SerreExchange.shells_averaged` (join 501: Serre's law averages each Ihara factor to `((q − 1)/2) log(1 − t²)`), `Hagedorn:cusp_free_energy`. The departure expansion **missing** (check its quoted coefficients 1/28, 3/44, 4/56 against `H_c`).
230. [L] Their charged-fermion Witten index (eqs. 99–100) on the level's modes at 2 is the pencil `det(I − tB + 2t²I)`. **missing** (named).
231. [out] "The gas Hartnoll–Yang describe at the end of time is the gas of 2-isogeny flips" (identification; their states are weight-0 Maass forms of level 1 and do not transfer, the chapter's own precision note); the KS distances.
232. [L] Matsuura–Ohta: for a regular graph `log Z_I(u) = Σ_k N_k u^k/k` with `N_k` the non-backtracking closed walks. [external] **missing** (named). [fix, item 113] the chapter's `{20, 18, 38, 60, 144}` are Hecke traces, not the `N_k` of this theorem. [out] Kazakov–Migdal = the SM Lagrangian.
233. [done (wire): `ThesisCh5.Wires.cusp_ihara_circle`, `ramanujan_winding`] [L] Cor. 1.6.K.1: the roots of `1 − au + 2u²` lie on `|u| = 1/√2` iff `|a| ≤ 2√2`; strict at 167 (max 2.639). **tree:** `Ramanujan167:brandt167_ihara_rh_vendored`, `Readings:hop_edge_iff`, `RH.OpenEnd.Winding.ramanujan_iff_no_halfway`.
234. [done (wire): `ThesisCh5.Wires2.hecke_algebra`] [L] Hecke multiplicativity on B₂(167): `a₆ = a₂a₃`, `a₁₀ = a₂a₅`, `a₄ = a₂² − 2`, … (8 relations); `f₆` has every `a_n ∈ ℤ[φ]`. **tree:** `FrameworkJoins2:t15_eq_t3_mul_t5`, `t14_eq_t2_mul_t7`, `t21_eq_t3_mul_t7`, `t35_eq_t5_mul_t7`, `t2_sq_eq_t4_plus_two`, `t3_sq_eq_t9_plus_three`, `golden_composites` (Tom's `HeckeMultiplicativity167` names, proved). `T₆ = T₂T₃`, `T₁₀ = T₂T₅` **missing** (same method).
235. [done (wire): `ThesisCh5.Wires2.fricke`; the L-value side on named statements: `ThesisCh5.GoldenSurface.analytic_rank_one`] [L] Root numbers: ε = −1 on the golden pair (`L(f, 1) = 0`, rank 1 at each place), ε = +1 on the 12 (`L(f, 1) ≠ 0`, rank 0); the Fricke partition is the orbit partition. **tree:** `Spectrum167:fricke_plus`, `fricke_minus` (the partition). The L-values **missing** (named).

## §5.5.6 The level-2 Brandt module; the phonon polynomial

236. [done in part (Lean): `Dec31/JLEveryLevel/Level334:card_places` (42 places), `dim_334`, `split_334` (`42 = 1 + 41`, `41 = 2·14 + 13`), `jl_334` (Jacquet–Langlands at level 334, `U₂` at 2), on `JLEveryLevel.jl_every_level`; join 724. The eigenvalue list is Sage's normalisation at `2 ∣ N` (checked: `x − 5`, `(x − 1)⁶(x + 1)⁷`, `a_f ± 2`); the `(6, 7)` is `U₂` on the newforms. The multiplicities `1 + 28 + 13` and the `(6, 7)` on the edge model: `Dec31/EdgeModes/Network167:net167_split` (old `29 = 1 + 2·14`, new 13, reversal `+1` on 7, `−1` on 6), join 731; 197, 263, 349 from the same formula (in the join), not in Lean] [L] `BrandtModule(167, 2)` (the Eichler order of level 2) has dimension 42 = 1 + 28 + 13: `T₂` eigenvalues 5 (Eisenstein), `a_f + 2`, `a_f − 2` (14 each), and ±1 with multiplicities (6, 7); 197: 49 = 1 + 32 + 16, (8, 8); 263: 66 = 1 + 44 + 21, (10, 11); 349: 87 = 1 + 56 + 30, (15, 15). [computation] **missing** (check that "Eisenstein 5" is the right eigenvalue for the level-2 module).
237. [out] The interface/frustration readings of (6, 7); `42 = 3·14`; `open:orientation-symmetry-pattern`.
238. [done: `HeckeTable.phonon_product`] [L] The phonon polynomial `Q_b(3 − W)`; `Σω² = 36 − p₁⁽ᵇ⁾ = 34`; `Πω² = Q_b(3) = 8217 = 3²·11·83`; `ord(19 mod 167) = 83`. (Sage confirms.) **tree:** `OrbitThreshold:qb_eval` (evaluation); `FrameworkJoins:σ_values`. The identities **missing** (one `norm_num`; `orderOf` by `decide`).
239. [out] "The photon is the Goldstone mode"; the triple coincidence (automorphic, graph, E₁₉₇) as a reading; phonon elastic moduli (open).

## §5.5.7 The cross-level Atkin–Lehner table

240. [done (wire): `ThesisCh5.Wires2.fricke`] [L] `U_p` is an involution on the Brandt module; `(N₊, N₋) = (13, 2), (11, 6), (18, 5), (18, 11)` at 167, 197, 263, 349; traces 11, 5, 13, 7. **tree:** `FrameworkJoins:alTable_from_fricke`, `alTable_traces`, `hE7_is_Nplus_at_muon_and_tau`, `Nminus_197_is_ZB` (Tom's names, proved from `Cascade:fricke_fixed`).
241. [done (wire): `ThesisCh5.Wires2.fricke`] [L] The Jacquet–Langlands sign flip: cuspidal `U_p = +1` dimension plus the Eisenstein line = `N₊`; Sage's Fricke sign is `−U_p` on newforms. **tree:** `Spectrum167:fricke_plus`, `fricke_minus` (167). Other levels **missing**.
242. [fix] "N₋(197) = 6 = Z_B is the electron's golden eigenspace": `T² + T − 1` does not divide `charpoly B₂(197)` (`Cascade:lepton_no_golden`, `Phi4Cert:noGolden_197`); the 6 is the `U = −1` space, `g(X₀⁺(197)) = 6`.
243. [out] The chapter's own caveat: 63% of `|Tr U_p|` for p ≤ 500 are Fibonacci or Lucas, so the trace sequence is at baseline.

## §5.5.8 The closure dichotomy

244. [out] Photon / lepton / quark as exact closure / colour-neutral deficit / single-colour deficit of a 6π braid (identification).
245. [done (wire): `ThesisCh5.Quick.braid_psl` (tree `ThesisCh7.Braid`: (σ₁σ₂σ₁)² = (σ₁σ₂)³ central, B₃ → SL₂(ℤ) onto); kernel = centre named `Quick.BraidCentreKernel`] [L] `B₃/Z(B₃) ≅ PSL₂(ℤ) ≅ ℤ/2 * ℤ/3`; `(σ₁σ₂σ₁)² = (σ₁σ₂)³` is central. **missing** (Mathlib has `BraidGroup`? no; named).
246. [done (wire): `ThesisCh5.Wires3.golden_side`] [L] j = 0 and j = 1728 are the elliptic points of orders 3 and 2, both supersingular at 167. **tree:** item 160.
247. [out] "3 colours and 2 chiralities are the torsion orders of the modular group"; the phase-transition reading with the jitterbug coordinate as order parameter; gravity as the descent down the laminated ladder.
248. [done (wire): `ThesisCh5.Wires3.landau`] [L] The Mexican hat `F = −(a/2)|δ|² + (b/4)|δ|⁴`: minima `|δ| = √(a/b)`, radial mass² `2a`, phase mass² 0. **tree:** `Nov17/ThesisFinalLean/Framework/Substrate/HagedornGibbsBias:hp_landau_derivative`, `ordered_saddle`, `quartic_closed_form` (the thesis's own Landau Lean). The stated masses **missing** (calculus).
249. [done (wire): `ThesisCh5.Wires3.counts`] [L] `143 = N_B₆ − 1`; `v = 2π/143` gives `a/b = (2π/143)²`; the icosahedron's circumradius `√(φ + 2)/2` for unit edge. **tree:** `FrameworkJoins:cavity_144`, `coprime_3_143`, `one_short`. The radius **missing**.
250. [out] α as a duty cycle `1/(N_B₆ − b)`.

## §5.5.9 The velocity spectrum

251. [L] With `v(θ) = sinθ/√(1 + cos²θ)` on the roots' spatial parts against [111]: counts 40 (no spatial part), 32 (v² = 0), 6 (1/5), 60 (1/2), 96 (4/5), 6 (1). **Tom:** `VelocitySpectrum` (17 theorems, the counts `by sage`). **missing** (needs the chapter's choice of the three spatial coordinates in the E₈ roots).
252. [done: `VelocitySpectrum.magic_angle_velocity, face_diagonal_velocity, tetrahedral_velocity`] [L] The angles `arccos(2/√6) = 35.26°`, `arccos(1/√3) = 54.74°`, `arccos(1/3) = 70.53°`; `v²` there is `1/5`, `1/2`, `4/5`. **Tom:** `magic_angle_velocity`, `face_diagonal_velocity`, `tetrahedral_velocity` (std). Port.
253. [done: `VelocitySpectrum.velocity_sum_rule, families_partition_colored`] [L] `6 + 96 = 102 = 6·17`, `60 + 6 = 66`, `102 + 66 = 168`; `Σv² = 114 = 6·19`. **Tom:** `velocity_sum_rule` (sage). **missing** (arithmetic on item 251).
254. [out] "The magic angle is the critical line"; `168 = |Aut(Fano)|` reading.

## §5.5.10 The finite real Brandt-graph spectral triple

255. [done: `Triple.balanceQ, brandt_triple`] [L] Detailed balance `B·diag(r) = diag(r)·Bᵀ`, `r = (2, 1, …, 1, 3, 1, 1, 1)`; B and H self-adjoint on `ℓ²(V, μ)`, `μ = 1/r`. **tree:** `Connect167:thesis_eichler_relation`, `Exchange167:detailed_balance_two`, `pi167`, `RicciClip:H167_isSymmetric`.
256. [done: `Triple.incid_sq, dstar_mul_incid, brandt_dstar_mul_incid, brandt_incid_sq, oriented_edges`] [L] 38 oriented non-loop support edges; conductances `c_ij = μ_iB_ij = μ_jB_ji`; `(df)_ij = f_j − f_i`; `d*d = 3I − B` exactly. **missing** (a finite matrix identity; the core of the triple).
257. [done: `Triple.dirac_sq, grading_anticomm, weighted_dirac_symm, brandt_dirac_sq_vertex, brandt_triple`] [L] `𝒟_B = [[0, d*], [d, 0]]` on `K = H_V ⊕ H_E` (dim 53), grading γ, `γ𝒟 = −𝒟γ`, `𝒟²|_V = H`; `A_B = C(V)` acts faithfully, unital and *-preserving; an even spectral triple. **missing**. The tree's `Definitions/Def_RH_Triangle_Horn:SpectralTriple` (a structure; `Nov03/Horn`) is a different object: check it before adding one.
258. [done: `Triple.real_structure_sq, real_structure_dirac, real_structure_grading, order_zero, order_one`] [L] `J_B` (antilinear; `(Jω)_ij = −ω̄_ji`): `J² = 1`, `J𝒟 = 𝒟J`, `Jγ = γJ` (KO-dimension 0); order zero and order one `[[𝒟, a], b°] = 0`. **missing**.
259. [done in part: `ThesisCh5.DiracTriple.det_Q` (det Q = 9, by relabelling + triangular factors), `rank_Q`; the Hochschild cycle c_B open] [L] The orienting Hochschild cycle `c_B` with `π(c_B) = γ`; intersection form `Q_ij = δ_ij − 1{i ≠ j, B_ij > 0}`, rank 15, det 9. **missing** (the det is a finite check).
260. [done: `ThesisCh5.DiracTriple.lip_eq_zero_iff` (kernel = constants), **`connes_two_eleven`** (Connes distance across (2, 11) = √(2/3)), on the chapter's formula for ‖[𝒟, a]‖² taken as the definition (the operator-norm identity open); diameter 4.8628 numerical] [L] Lipschitz seminorm `‖[𝒟, a]‖² = max_j ½Σ_{i≠j} B_ji|a_j − a_i|²`; its kernel is the constants (connected support); the Connes distance across (2, 11) is `√(2/3)`. **missing**. The diameter 4.8628 at (0, 14) [out: numerical].
261. [done: `ThesisCh5.Wires.golden_odd` (vertex permutation); the edge lift `ThesisCh5.DiracTriple.frobenius_lift`, `dirac_lift`, `grading_lift`, `realStr_lift`, `weight_lift`, `repSource_lift`] [L] `W₁₆₇` is the vertex permutation `(4 6)(7 8)`; its edge lift `U_W` is unitary, `U_W² = 1`, commutes with `𝒟_B`, γ, `J_B`, normalises `A_B`; `ker(W + 1) = ker(B² + B − I)`, dimension 2. **tree:** the vertex part: `Connect167:frobMat`, `frobMat_sq`, `frobMat_comm`, `Spectrum167:Wmat`, `Thm_RH_Connect_BrandtGolden_frob_minus_space`. The edge lift **missing**.
262. [done: `tree RH.Thesis.RicciFlow.orbitA_laplacian_prod`] [L] On the golden sector `3I − B` has polynomial `x² − 7x + 11`. **tree:** `GoldenCore:golden_energy_two` (trace 7); the determinant 11 **missing** (item 208).
263. [D] Why the chapter 11 tests failed: 19 unoriented simple edges square to the simple graph Laplacian, not to H; the weighted oriented edges square to H. [L] the contrast: the simple Laplacian `≠ 3I − B`. **missing**.
264. [done (wire): `ThesisCh5.Wires.cusp_gap` (Δ₁₆₇ ≥ (√2 − 1)²)] [L] `Δ₁₆₇ = 0.360673320509…` (first positive eigenvalue of H) `≥ (√2 − 1)² = 0.171572875254…`. **tree:** the bound as item 212; the value **missing** (window).
265. [done: `Triple.rank_dE, rank_dstarE, finrank_ker_dstarE, dirac_zero_modes (1 + 24)`] [L] `rank d = 14`, so `dim ker 𝒟_B = 53 − 28 = 25` (the constant plus 24 edge modes). **missing**. [note] 24 = 38 − 14 counts the oriented edge space; the undirected cycle rank is 5 (item 16).
266. [L] Product with the Standard Model finite triple: `D² = 𝒟_B² ⊗ 1 + 1 ⊗ D_F²` (the cross terms cancel since `γ𝒟_B = −𝒟_Bγ`); KO 0 + 6 = 6; `A_B ⊗ A_F ≅ C(V, A_F)`. [L] the square identity (abstract algebra). **missing**.
267. [out] What does not follow (the chapter's own): no `A_F`, no SM representation, no KO-6 from the arithmetic; the t-dependent `𝒟_B(t)` is open.

## §5.6 Forward connections

268. [done (wire): `ThesisCh5.Wires3.alpha_backbones`] [L] α's fixed point `α⁻¹ = 137 + Tr[B(βI − B)⁻¹] + δ`. **tree:** chapter 6's list (`RH.AlphaDigits.alphaFull`, `alpha_theorem`). [fix] "matching CODATA to 15 digits … no measured α on the right-hand side": chapter 6's own §6.4.4–6.4.5 withdraw this (the digits are calibrated to CODATA 2018).
269. [done (wire): `ThesisCh5.Wires3.alpha_backbones`] [L] Backbones `273 = σ₄ − S`, `1836 = σ₃·Q_b′(1)`, `133 = N_B₆ − β₀`, `97 = σ₂ + L₈`. **tree:** `FrameworkJoins:pion_backbone`, `proton_backbone`, `higgs_backbone`, `z_boson_backbone`; `FrameworkJoins3:neutron_backbone`. [out] "matches PDG to 0.000 ppm" (the digits are the masses rewritten, chapter 7 memory).
270. [done: `LeptonPhiDepth.n_tau_saturation, tower_span`] [L] `n_τ^sat = Z_A + Z_B − 1 = 17`. **Tom:** `LeptonPhiDepth:n_tau_saturation` (sage). **missing** (arithmetic). [out] "caps the tower at three generations".
271. [done in part: `ThesisCh5.Quick.stab_complex_linear` (Stab(e) is J_e-linear, J_e² = −1, on the tree's octonions), `fano_b` (7 lines); `Stab_{G₂}(e) = SU(3)` named (`Quick.StabIsSU3`, the count `su3_dim`)] [L] `SU(3) = Stab_{G₂}(e)` for a unit imaginary octonion. [external, classical] **missing** (named). `n_c = 3`, `dim G₂ = 14`, `b = 7` (Fano lines). **Tom:** `FanoOctonion:fano_lines_eq_b` (sage).
272. [done: `E8F4G2.e8_branching_dim`] [L] `E₈ ⊃ F₄ × G₂`: `248 = (52, 1) + (1, 14) + (26, 7)`. **Tom:** `E8DecompositionF4G2:e8_branching_dim` (sage). **missing**.
273. [done (wire): `ThesisCh5.Wires3.golden_side`] [L] `Δ(3) = (√3 − 1)²`. **tree:** item 216 (`q = 3`). [out] glueballs at N = 7, 8, 11, 12 and `Λ_QCD ≈ 213 MeV` (numerics; join record's "three glueballs" are `Theorem_YM3`).
274. [done: `ThesisCh5.Quick.colour_split` (on the tree's `PackingE8.e8RootsDbl`: 72 orthogonal to an A₂, its 6 roots, 162 = 2·27·3 others)] [L] `240 = 72 + 6 + 162` (the C₃ colour decomposition). **Tom:** `E8ColorDecomposition:c3_color_decomposition` (sage). **missing**.
275. [out] Γ_eff's Taylor expansion as the Standard Model Lagrangian; chapters 11–13 forward notes.

## §5.7–5.8 Summary and open problems

276. [fix] The summary says each condition is "satisfied at 167 alone among nearby primes" and calls Theorem 1.6.L a theorem; §5.4.3 itself says not every prime was surveyed and the six are not shown minimal. The proved content is item 179.
277. [out] Open problems: Borcherds–Heegner witness; six conditions minimal; degree 2 forced.
278. [L] "Port the explicit matrix to Lean with a computable charpoly": done. **tree:** `B167`, `CharPoly:charpoly_eq` (kernel), `Nov01/RicciBrandt/BrandtMatrix167` (Tom's names, kernel-checked: `nb6_is_144`, `b167_*_trace`). Closed.

---

## Corrections to the chapter (collected)

Items 34, 53, 80, 85, 95, 98, 103, 111, 113/151/232, 129, 131, 157, 183, 184, 187, 196, 205, 214, 221, 242, 268, 276. The ones that change a statement:
- **The Galois group (item 85).** The argument for `Gal(Q_b) = S₁₂` misses PGL(2, 11), which has a 12-cycle (odd) and an 11-cycle fixing a point. Sage: `Q_b mod 37 = [1, 4, 7]`, `mod 43 = [5, 7]`; a 7-cycle with 2-transitivity and Jordan's theorem gives `A₁₂` or `S₁₂`, and the odd class mod 13 gives `S₁₂`.
- **ℚ(√−167) (items 80, 95).** `Q_b` has real roots and a positive discriminant; ℚ(√−167) is not in its splitting field.
- **Weights (item 34).** Detailed balance is with `r = |Aut|/2`, inner product `2/|Aut|`, not `6/|Aut|`.
- **`a₇` root (item 103).** `ā₀ − 2 = −φ − 2 = −√5·φ`, not `−φ²`.
- **Deligne and Δ_q (item 111).** `Δ_q < 0` is not a consequence of Deligne.
- **σ_z (item 157).** `½[[1, −1], [−1, 1]] = ½(I − σ_x)`.
- **The golden cascade (items 183, 184).** The core is `{3, 1/φ, −φ}`; 191 and 199 have dimension 17, not a pentagonal number.
- **Integrality of a_p (item 187)** and **(5 | p) (item 205).** Inertness does not force `a_p ∈ ℤ`; 5 is ramified in ℚ(√5), and the golden factor occurs with both signs of `(5 | p)`.
- **Mislabels (items 129, 131, 196, 242).** "orbit-a" at the lepton levels is the W = +1 space; `#E₁₉₇(𝔽₁₆₇) = 156 = det B₂(197)`; 13 is `h(−263)`, not `H(263)`; N₋(197) is not a golden space.
- **The SO(10) 16 (item 53)** has six SM pieces, 16 states.
- **The Walk counts (item 113)** are Hecke traces throughout.

---

## Found-table (12-31): item → Tom's Framework statement → tree Lean → status

Tom's Lean is `intake/raw/thesis_lean_framework/Framework/` = `new-physics@df9e46f0c:thesis_final/lean/Framework` (not built here; `by sage` is `sorry`, `native_decide` is not standard). Tree Lean is built with the standard axioms. Status: **done (join 669)** = built 12-31 in `Vendor/Whole/Dec31/ThesisCh5/` · **joined** = proved in the tree · **port** = in Tom's Lean only (or standard there and not yet under his name here) · **missing** = in neither (or only as a number in the chapter).

| item | Tom's Framework (file:theorem, closed how) | tree (module:theorem) | status |
|---|---|---|---|
| 1 | `Brandt/BrandtMatrix167:B167` (def); `OrbitPolynomials/CharpolyFactorization:charpoly_factorization` (std) | `RicciBrandt/BrandtMatrix167:B167`; `ThesisCh4/CharPoly:charpoly_eq`, `cpZ_factor`; `Thm_RH_Connect_BrandtCharpoly_charpoly_factor_annihilates` | joined |
| 4 | — | `OrderLadder:cm_orders_at_167` (two norm-167 elements) | missing |
| 5 | `EichlerDeuringFormula:hss_167` (native) | `FrameworkJoins3:class_number_167`; `MassFormula:eichler167_vendored` | joined |
| 6 | — | `ThesisCh5/Network:phi_two_correspondence`, `is_isogeny_graph`; `Brandt167Isogeny:brandt167_eq_card_isoNbr_vendored` | joined |
| 7 | `Brandt/Order167FromHurwitz:classNumber_eq_H167` (`rfl`) | — | missing |
| 8 | — | — | missing |
| 9 | `BrandtMatrix167:B167` | `Network:same_matrix`; `Connect167:brandt167_eq_thesisB167` | joined |
| 10 | `BrandtMatrix167:b167_not_symmetric`, `b167_chiral_*` (native) | `RicciBrandt/BrandtMatrix167:b167_not_symmetric`, `b167_chiral_*` (his names, kernel); `Exchange167:chiral_two` | joined |
| 12 | `BrandtMatrix167:b167_photon_eigenvector` (native) | `RicciBrandt/BrandtMatrix167:b167_photon_eigenvector`; `MassFormula:rowSum167_vendored` | joined |
| 13 | — | `HalfStepFamily`; `FltInputs:ramanujan_every_level` | joined |
| 14, 15 | `EichlerDeuringFormula:brandtWeight`, `weight_decomposition` (std) | `Connect167:thesis_eichler_relation`; `MassFormula:selfAdjoint167_vendored`; `Exchange167:detailed_balance_two`; `CharPoly:charpoly_real` | joined |
| 16 | — | — | missing |
| 17 | — | `FrameworkJoins3:self_loops` | joined |
| 18 | — | `Exchange167:chiral_two` | joined (multiplicities missing) |
| 19–22 | — | — | missing |
| 25 | `AllFifteenOggPrimes` (native/sage) | `RH.OggTheorem.ogg`; `MassFormula:ogg_membership_vendored` | joined |
| 26 | `CoxeterFrobenius:e197_at_59_supersingular` (sage) | `Thm_..._CoxeterFrobenius_traces_first_ten`, `trace_59` | joined (317, 467 missing) |
| 27 | `EichlerDeuringFormula:eichlerDeuringEpsilon`, `hss_*` (native), `p*_mod12` (sage) | `FrameworkJoins3:class_number_167 … 349`; `Dec29/DeuringCount:deuringCount_proved` | joined (values); mod-12 criterion missing |
| 28 | `DiracResonance:chiral_at_*`, `dirac_resonance_unique` (sage) | — | **done (join 683)**: `DiracResonance.chiralCount, chiral_at_*, chiral_167_grounded` |
| 29 | `EichlerDeuringFormula:vacuum_muon_mod12_match` (sage) | — | **done (join 683)**: `Brandt.vacuum_muon_mod12_match` |
| 31 | `Prime167Forced:cm_wild_split_167` (sage) | `Connect167:card_frob167_fixed`, `frob167_swaps`; `GoldenCore:frob_fixed_eleven`; `Cascade:class_numbers` | joined |
| 32 | — | `FLT167.ssJ` (values) | **done (join 669)**: `HeckeTable.rational_ssj` |
| 33 | `EichlerDeuringFormula:j0_weight`, `j1728_weight`, `generic_weight` (std) | `Exchange167:w_census`; `MassFormula:mass_aut167_vendored` | joined |
| 34 | as 33 | `Exchange167:w_census`, `detailed_balance_two` | joined (correction) |
| 35 | — | — | missing |
| 36 | `Ch5/CP3Spectrum:dim2_eq_ZA_mul_b` (native) | — | **done (join 683)**: `Ch5.dim2_eq_ZA_mul_b` |
| 38 | — | — | **done (join 669)**: `HeckeTable.cm_j_mod_167` |
| 40 | `MonsterFirstIrrep:monster_first_irrep_factorization` (sage) | `Thm_..._BrandtCharpoly_qb_evals` (`Q_b(1) = −47`); `FrameworkJoins2:lucas_8_eq_47` | **done (join 669)**: `HeckeTable.cm_j_mod_167, e197_invariants` |
| 42 | `SupersingularCurveCount:charpoly_factor_dim_sum` (sage) | `FrameworkJoins:H_167_split`; `CharPoly:cpZ_factor`; `OrbitThreshold:qb_natDegree` | joined |
| 43 | `CP3Spectrum:cp3Mult`, `dim0 … dim3` (native) | — | **done (join 683)**: `Ch5.cp3Mult, dim0–dim3` |
| 45 | — | — | missing |
| 47 | `CP3Spectrum:su4_adjoint`, `branch_15_eq_1_plus_14`, `cuspidal_su3` (native) | `FrameworkJoins:su4_branching`, `adj_SU4` (arithmetic) | **done (join 683)**: `Ch5.su4_adjoint, branch_15_eq_1_plus_14, cuspidal_su3 (numbers)` |
| 48 | `GenusFormula:genus_167` (native), `genus_eq_twice_b` (sage); `G2AsOctonionAutomorphism:dim_G2_eq_genus_eq_voronoi` (`rfl`) | `FrameworkJoins:dim_G2_eq_genus`, `dim_G2_eq_2b` | **done (join 683)**: `VacuumPrime.genus_167, cusp_dims (Riemann–Hurwitz, FLT port); Tom's genus_167 via genusX0_is_riemann_hurwitz` |
| 50 | `CP3Spectrum:hodge_43`, `hodge_52`, `hodge_cubic_fourfold` (native) | — | **done (join 683)**: `Ch5.cubicHodgePrim, hodge_43, hodge_52, hodge_cubic_fourfold` |
| 52 | — | `FrameworkJoins:roots_per_curve` | joined |
| 53 | `E8ColorDecomposition:spinor_16_split` (sage) | — | missing (correction) |
| 54, 57 | — | `E8Fold` (the roots) | missing |
| 55 | `OrbitSmoothnessGeometry:tower_chord_is_F4_roots` (sage) | `FrameworkJoins:phi_F4_eq_sigma1_ZA` | joined (Aut product missing) |
| 58, 59 | — | — | missing |
| 61 | `QbCoreIdentities:Qb`; `CharpolyFactorization:flCoeffs_are_faddeevLeVerrier_charpoly` (native) | `OrbitThreshold:qb_eval`; `CharPoly:qbZ`, `charpoly_eq` | joined |
| 63 | — | `b167_photon_eigenvector`; `GapSurvival:abs_spec167_le`; `Network:cusp_in_band` | joined |
| 65 | `OrbitAPolynomial:qa_at_*` (std) | `AlphaDigits:golden_poly`; `CharPoly:golden_split` | **done (join 683)**: `OrbitPolynomials.qa_at_*` |
| 66 | `HeckeBasisSplitting:atkin_lehner_split_167` (std) | `Network:golden_is_frobenius_odd`; `Thm_..._BrandtGolden_frob_minus_space`; `GoldenCore:golden_off_cm` | joined |
| 67 | — | `EichlerNew/DimTwo:eichler_jacquet_langlands_two'` (level-free, hypotheses) | missing at 167 |
| 68 | — | `.lake/ym_gap/YMGap/GoldenCurve`, `GoldenJacobian` (the surface as a Jacobian) | missing (RM by ℤ[φ]) |
| 69–72 | — | — | missing (named outside theorems; numbers out) |
| 73 | — | `Thm_..._BrandtGolden_golden_in_AL_plus`; `Spectrum167:fricke_plus`; `Dec30/GoldenTwists/NoPoints` | missing (rank, Ш) |
| 74 | — | — | missing |
| 76 | — | `HeckeLadder:golden_hecke_table` (to 97) | joined to 97 |
| 97 | — | as 76 | joined (with 76) |
| 77 | — | — | missing |
| 79 | `QbCoreIdentities:orbit_b_galois_order` (sage); `OrbitSmoothnessGeometry:galOrbitB_order` (native, a literal) | — | missing |
| 80 | — | `OrbitThreshold:orbitB_roots`; `CharPoly:qb_roots_eq` | missing (discriminant; correction) |
| 81 | `ClassNumberOf167:classNumberMinus167` (abbrev placeholder) | `Cascade:class_numbers` | joined (h); CM dimension missing |
| 82 | — | `DeuringCount/ClassRelations:classRelation_two_proved`, `towerOne_iff_eichlerSelberg_proved` | joined (the class relations) |
| 84, 85 | — | — | missing (correction) |
| 88 | — | `E8Fold`; `FrameworkJoins2:e8_h4_shared_coxeter` | missing (entry set) |
| 89 | — | `E8Fold:two_shells_vendored` | joined (pair counts missing) |
| 90 | — | — | missing |
| 92 | — | `ThesisCh4/Substrate:norm_q_sub_phi_sq` | missing (three values) |
| 93 | — | `HeckeLadder:weyl_ricci_table`, `ricci_seven_sigma3`; `GoldenCore:weyl_shift`, `ricci_three` | joined |
| 95 | — | — | missing (correction) |
| 96 | `OrbitSmoothnessGeometry:smoothness_gap`, `weight4_lift_rougher` (native, literals) | — | missing |
| 98 | — | `Spectrum167:fricke_plus`, `fricke_minus` | joined at 167 (correction) |
| 100 | `BrandtMatrix167:B3_167` | `HeckeLadder:B3`; `GoldenCore:b3_on_golden`, `b3_block`; `Cascade:golden_T2_T3` | joined (golden part); full charpoly missing |
| 101 | `HeckeMultiplicativity167:t2_t3_commute`, `t5_t7_commute` (native) | `FrameworkJoins2:t2_t3_commute`, `t5_t7_commute` (his names); `Exchange167:hecke_commute` | joined |
| 102 | — | `HeckeLadder:golden_hecke_table`; `FrameworkJoins2:hecke_same`, `golden_composites` | joined |
| 104 | `HeckeMultiplicativity167:b5_167_six_regular`, `b7_167_eight_regular` (native) | `FrameworkJoins2:b5_167_six_regular`, `b7_167_eight_regular`; `b3_167_four_regular` | joined (orbit-b degree missing) |
| 106 | `BrandtMatrix167:b3_167_trace` (native) | `b167_trace`, `b3_167_trace` | **done (join 669)**: `HeckeTable.hecke_traces` |
| 107 | `BrandtMatrix167:b3_167_sq_trace` (native); `YangMills/BrandtTraceSquaredAtQ` (sage) | `b167_sq_trace`, `b3_167_sq_trace` | **done (join 669)**: `HeckeTable.hecke_traces` |
| 108 | — | `b167_cube_trace` | **done (join 669)**: `HeckeTable.hecke_traces` |
| 109 | `DetB167JordanSeam:absdet_B167_is_ncubed` (sage) | `Spectrum167:det_B`; `FrameworkJoins3:det_brandt_abs_is_color_cubed` | **done (join 669)**: `HeckeTable.cross_hecke` |
| 110 | `HeckeBasisSplitting:hashimoto_discriminant_orbit_a`, `orbit_a_trace_is_neg_one` (std) | `AlphaDigits:bFrust_eq`; `golden_hecke_table` | **done (join 669)**: `HeckeTable.hashimoto_table` |
| 112 | `BrandtMatrix167:nb6_is_144` | `nb6_is_144`; `AlphaDigits:NB6_eq` | **done (join 669)**: `HeckeTable.hecke_six_traces` |
| 115, 117, 118 | — | — | missing |
| 119 | — | `Thm_Thermo47_two_cos_pi_div_five`; `TwinLink/SpinFrames:cos_pi_div_five_gold`; Mathlib `cos_pi_div_four`, `cos_pi_div_six` | joined (n = 7 missing) |
| 120 | — | `ThesisCh4/Substrate:wick_magic_gap` | joined |
| 122, 123 | — | `GapSurvival:spectral_rapidity` | missing (the identities) |
| 124 | — | `LevelJoin/Phi4Cert:goldenSector_23 … 251`, `finrank_goldenSector_251`, `noGolden_11 … 293` | joined to 293 (307–397 missing) |
| 125, 126 | — | `Signatures:spectrum_197` | missing |
| 128 | `Ch5/FourLevelTower:orbit_a_dims`, `orbit_b_dims` (native) | `FrameworkJoins:alTable_from_fricke`, `orbit_a_chord`, `orbit_b_chord`; `Cascade:fricke_fixed` | joined (cotangent identity named, missing) |
| 130 | `FourLevelTower:tower_chord_*`, `class_number_chord`, `genus_chord` (native); `LevelSignatureTower:orbit_a_chord`, `orbit_b_chord`, `genus_chord` (std), `class_number_chord` (sage) | `FrameworkJoins:orbit_a_chord`, `orbit_b_chord`, `genus_chord`, `class_number_chord`, `class_chord_48` | joined |
| 131 | `OrbitSmoothnessGeometry:f4_dims_from_det_over_three` (sage) | `Signatures:dets`; `Spectrum167:det_B`; `Thm_..._CoxeterFrobenius_points_167` | **done (join 669)**: `HeckeTable.det_197_is_points_167` |
| 132 | `OrbitSmoothnessGeometry:galF4Lift` | — | missing |
| 133 | `Brandt/FourLevelPackage` (class numbers, `rfl`) | — | missing |
| 134 | `FourLevelPackage:E_8_Coxeter_exp_sum` (std) | `FrameworkJoins2:e8_coxeter_sum`, `e8_coxeter_sum_formula` | joined |
| 136 | `BrandtMatrix167:b167_trace … b167_six_trace` (native) | `RicciBrandt/BrandtMatrix167:b167_*_trace` (his names); `FrameworkJoins:σ_values` | joined |
| 137 | `BrandtMatrix167:p3b_is_beta0`, `p5b_is_dimF4` (native) | `RicciBrandt/BrandtMatrix167:p3b_is_beta0`, `p5b_is_dimF4`; `FrameworkJoins:β₀_from_orbit_b` | joined |
| 139 | — | — | **done (join 683)**: `FlipOrbits.walks_are_orbit_sums, prime_orbits_167, det_as_orbits (the orbit-count meaning for all d open)` |
| 140 | — | `Hop:pencil_split`, `hop` | joined (the factor); det form missing |
| 142 | `Ch5/FourLevelTower:trace_chord` (native) | `Signatures:charpoly_197/263/349`; `NewtonBridge` | **done (join 669)**: `HeckeTable.tower_walks` |
| 143, 145, 146 | — | `Signatures:dets` (48) | missing (arithmetic) |
| 144 | `HadronBackboneGaps:qbPrime_is_sigma1_plus_sigma2` (sage) | `Thm_..._BrandtCharpoly_qb_deriv_evals` | **done (join 669)**: `HeckeTable.tower_chords` |
| 147 | `WalkOrderSectorDecomposition:orbitA_recurrence_k4 … k10` (std, literals); `ArithmeticSkeleton:orbitA_powersum_is_signed_lucas` (native) | `Spectrum167:T4_golden` | **done (join 669)**: `Chirality.heckePowM_golden, golden_trace, orbitA_table` |
| 148 | `WalkOrderSectorDecomposition:recurrence_coeffs` (sage) | — | **done (join 669)**: `Chirality.orbitA_recurrence (k ≤ 40), orbitA_charpoly` |
| 149 | `Ch5/WalkOrderDecomposition:nb*_eq`, `orbit_b_nb2_eq_dimG2`, `lucas_plus_fibonacci` (native); `WalkOrderSectorDecomposition:orbitB_*` (sage/decide) | — | **done (join 669)**: `Chirality.sector_table` |
| 152 | `ChiralityTheorem` (27, literal arithmetic) | — | **done (join 669)**: `Chirality.fRR, fRR_eq` |
| 153 | `ChiralityTheorem:orbita_support_is_sigma1` (`rfl`) | `Spectrum167:plane`; `GoldenCore:golden_off_cm` | missing (sector form) |
| 154 | `ChiralityTheorem:chebyshev_swap`, `chebyshev_swap_sends_to_other` (std, genuine) | `Spectrum167:T4_golden` | **done (join 669)**: `Chirality.fRR_zero; Tom's chebyshev_swap, chebyshev_swap_sends_to_other` |
| 155–158 | `ChiralityTheorem:four_fRR_*`, `fRR_20_electron_cells` (literals) | — | missing |
| 160 | `Ch5/Theorem16L:c1_*` (native); `Prime167Forced:p167_j0_supersingular`, `p167_j1728_supersingular` (sage), `prime_167_doubly_special` (std) | `FLT167.ssJ_zero`; `Connect167:frob167_fixes_CM` | **done (join 683)**: `Ch5.c1_* (numbers); the ss criterion still named` |
| 161 | `Theorem16L:c2_class_number` (native, constant only) | `Cascade:class_numbers` | **done (join 669)**: `HeckeTable.class_numbers_163` |
| 163 | — | `Phi4Cert:goldenSector_167`, `noGolden_163` | joined |
| 164 | `VacuumPrimeForced:cond4_wild_matter_degree` (`rfl`, literal) | — | missing |
| 165 | `Theorem16L:c5_genus`, `c5_163_fails` (native); `GenusFormula:genus_163` (native) | — | **done (join 683)**: `VacuumPrime.genus_163, cusp_dims; Tom's c5_163_fails` |
| 166 | `G2AsOctonionAutomorphism:dim_G2_eq_genus_eq_voronoi` (`rfl`) | — | missing |
| 167 | `Theorem16L:c6_cavity_lock` (native) | `nb6_is_144`; `Signatures:nb6_cascade` | **done (join 683)**: `VacuumPrime.cavity_lock (144, 117, 159, 141); 367 and the 74-prime census open` |
| 168 | — | `ThesisCh8/Roots:fourth_moment`, `moments_along_a_root` | joined |
| 169 | — | `Phi4Cert` (golden part) | missing (the rest) |
| 170 | `Theorem16L:g2_split_rank` (native); `HeckeBasisSplitting:cuspidal_dim_split` (std) | `Spectrum167:fricke_plus`, `fricke_minus` | joined (167); 173, 181 missing |
| 172 | `Prime167Forced:cm_wild_split_167`, `cm_wild_split_163` (sage) | `Connect167:card_frob167_fixed` | **done (join 669)**: `HeckeTable.class_numbers_163 (the 163 count via 12H(652) = 48)` |
| 173, 174 | — | `GoldenCore:golden_off_cm`; `Network:golden_is_frobenius_odd`; `Connect167:brandt167_frob_invariant_vendored`, `frobMat_comm`; `Thm_..._frob_minus_space` | joined |
| 175 | — | `DeuringCount/AutBound:orderOf_le_card_aut`; `Thm_..._OrderLadder_no_order_five_quaternion_Q` | joined (in part) |
| 176 | `Prime167Forced:aut_census_167` (sage) | `Exchange167:w_census` | joined |
| 177 | `Prime167Forced:self_loop_trace_167` (sage) | `Thm_..._BrandtCharpoly_trace_B`; `FrameworkJoins3:self_loops` | joined (trace-formula form missing) |
| 179 | `Theorem16L:theorem_16L_conditions`; `VacuumPrimeForced:vacuum_prime_forced` (over native/sage) | items 160–167 | **done (join 683)**: `VacuumPrime.vacuum_prime_conditions, Tom's Ch5.theorem_16L_conditions (C1, C2, C3, C5, C6; C4 open)` |
| 182 | — | `Cascade:cascade_golden`, `w23 … w167` | joined |
| 184 | — | `Phi4Cert` (golden levels to 293) | missing (dimension list; correction) |
| 186 | — | `HeckeLadder:golden_hecke_table`; `FltInputs:ramanujan_every_level` | joined |
| 188 | `NuclearBindingSEMF:nuclear_invariant_63` (sage) | `Cascade:three_four_five`; `FrameworkJoins:pythagorean_345` | **done (join 669)**: `HeckeTable.closure_sums` |
| 189 | `CoxeterFrobenius:aE197` (def) | `Def_RH_Lattice_OrderLadder:E197`, `E197_Δ`; `Thm_..._CoxeterFrobenius_traces_first_ten` | **done (join 669)**: `HeckeTable.e197_invariants` |
| 190, 192 | — | — | missing |
| 191 | — | `Thm_..._CoxeterFrobenius_points_167` | joined (167); 263, 349, 311 missing |
| 194 | — | `DressedLight:every_coupling` | missing (window) |
| 195 | `LevelSignatureTower:tower_mod4_split` (std); `FourLevelTower:tower_mod4` (native) | `FrameworkJoins:tower_mod4_split` (his name) | joined |
| 197, 198 | `ArithmeticSkeleton:inert_coxeter_sum`, `split_coxeter_sum` (std/sage) | — | port |
| 199 | `CoxeterFrobenius:coxeter_pair_products`, `coxeter_sym_functions`, `e2_e3_factor`, `coxeter_pair_diffs` (sage) | `Thm_..._CoxeterFrobenius_coxeter_pair_products`, `coxeter_sym_functions`, `e2_is_minus_points_167` | joined (differences: port) |
| 200 | `CoxeterFrobenius:sym2_at_coxeter_primes` (std), `sym2_at_17_is_L8` (sage) | `Thm_..._CoxeterFrobenius_traces_first_ten`, `ladder_first_ten` | **done (join 669)**: `HeckeTable.e197_sym2_and_euler` |
| 202 | — | — | missing |
| 203 | — | `Thm_..._BrandtGolden_no_golden_root_167`; `OrderLadder:golden_root_iff_mod_thirty` | joined (the symbol); geodesic missing |
| 204, 205 | — | — | missing |
| 207 | `Ch5/HamiltonianGap:H167`, `photon_zero_energy` (native) | `RicciClip:H167_isSymmetric`, `H167_isPositive`, `H167_ker_eq_span_photon`; `Spectrum167:H_photon`, `H_traces` | **done (join 683)**: `Ch5.photon_zero_energy (Tom's H167)` |
| 208 | — | `GoldenCore:golden_energy_two`, `golden_energy_four`; `OrbitThreshold:eigenvalue_places` | **done (join 669)**: `tree RH.Thesis.RicciFlow.orbitA_laplacian_sum, orbitA_laplacian_prod (sum 7, product 11)` |
| 209 | — | `Hop:hop_photon`; `Readings:photon_two_horizons` | joined (the identity trivial, missing) |
| 212 | — | `Ramanujan167:brandt167_ramanujan_vendored`; `Network:cusp_in_band`; `Family:photon_first_167`; `ThesisCh9:gap_ge` | joined (value window missing) |
| 213 | — | `Ramanujan167:ihara_root_on_circle_vendored`, `brandt167_ihara_rh_vendored` | joined |
| 215 | — | `OrbitThreshold:root_between`, `eigenvalue_places` | missing (window) |
| 216 | `HamiltonianGap:gap_positive` (std), `gap_at_framework_primes` (native); `MassGapPositivityInteger:*` (std) | `FrameworkJoins3:ramanujan_squared_lt_eisenstein_squared`; `ThesisCh9:gap_floor_isGLB`; `Hagedorn:photon_first_tower` | **done (join 683)**: `Ch5.gap_positive, gap_at_framework_primes; YangMills.mass_gap_positive_at_*` |
| 217 | `HeckeMultiplicativity167` | `FrameworkJoins2:t2_t3_commute`, `t5_t7_commute` | joined (11, 13 missing) |
| 219 | — | `Hop:hop_photon`; `GapSurvival:spectral_rapidity` | joined |
| 220 | `QubitFromIsogeny:cuspidal_quantum_modes` (std), `bass_ihara_poles` (sage) | `EichlerNew/DimTwo:dimGammaZeroTwo`, `eichler_jacquet_langlands_two'` | missing at 167 (block det: one line) |
| 224 | — | `RicciBrandt/Ricci167:pencil_photon_factor_167`, `pencil_eigen_167`; `IharaRicciOperator:iharaPencil`; `Hop:pencil_split` | joined (the product over newforms missing) |
| 225, 226 | — | — | missing |
| 227, 228 | — | `Readings:one_quadratic`, `hop_sech`, `hop_band`; `Hop:hop_exponent`, `critical_hop` | joined (local factor); assembly missing |
| 229 | — | `OpenEnd.SerreExchange.shells_averaged`; `Hagedorn:cusp_free_energy` | joined (the average); departure missing |
| 230, 232 | — | — | missing |
| 233 | — | `brandt167_ihara_rh_vendored`; `Readings:hop_edge_iff`; `OpenEnd.Winding.ramanujan_iff_no_halfway` | joined |
| 234 | `HeckeMultiplicativity167:t15_eq_t3_mul_t5 …` (native) | `FrameworkJoins2:t15_eq_t3_mul_t5`, `t14_eq_t2_mul_t7`, `t21_eq_t3_mul_t7`, `t35_eq_t5_mul_t7`, `t2_sq_eq_t4_plus_two`, `t3_sq_eq_t9_plus_three`, `golden_composites` (his names) | joined (`T₆`, `T₁₀` missing) |
| 235 | — | `Spectrum167:fricke_plus`, `fricke_minus` | joined (partition); L-values missing |
| 236 | — | — | missing |
| 238 | `ElectroweakBosons:goldstone_phonon_product` (sage) | `OrbitThreshold:qb_eval` | **done (join 669)**: `HeckeTable.phonon_product` |
| 240 | `CrossLevelAtkinLehner:alTable`, `alTable_traces`, `hE7_is_Nplus_at_muon_and_tau`, `Nminus_197_is_ZB` (native) | `FrameworkJoins:alTable_from_fricke`, `alTable_traces`, … (his names) | joined |
| 241 | — | `Spectrum167:fricke_plus`, `fricke_minus` | joined (167) |
| 245 | — | — | missing |
| 246 | — | as 160 | joined |
| 248 | — (the head Lean has it) | `Nov17/ThesisFinalLean/.../HagedornGibbsBias:hp_landau_derivative`, `ordered_saddle`, `quartic_closed_form` | joined (masses missing) |
| 249 | — | `FrameworkJoins:cavity_144`, `coprime_3_143`, `one_short` | joined (radius missing) |
| 251, 253 | `VelocitySpectrum:*` (sage) | — | port |
| 252 | `VelocitySpectrum:magic_angle_velocity`, `face_diagonal_velocity`, `tetrahedral_velocity` (std) | — | **done (join 683)**: `VelocitySpectrum.magic_angle_velocity, face_diagonal_velocity, tetrahedral_velocity` |
| 255 | — | `Connect167:thesis_eichler_relation`; `Exchange167:detailed_balance_two`, `pi167`; `RicciClip:H167_isSymmetric` | **done (join 669)**: `Triple.balanceQ, brandt_triple` |
| 256–260, 263, 265, 266 | — | — (`Def_RH_Triangle_Horn:SpectralTriple` is a different object) | missing |
| 261 | — | `Connect167:frobMat`, `frobMat_sq`, `frobMat_comm`; `Spectrum167:Wmat`; `Thm_..._frob_minus_space` | joined (vertex part); edge lift missing |
| 262 | — | `GoldenCore:golden_energy_two` | **done (join 669)**: `tree RH.Thesis.RicciFlow.orbitA_laplacian_prod` |
| 264 | — | bound as 212 | missing (value) |
| 268 | `Alpha/CavityBackbone`, `DetAForced` (sage) | `AlphaDigits:alphaFull`, `alpha_theorem` | joined (chapter 6 list) |
| 269 | `MassBackbones:pion_backbone`, `higgs_backbone` (std), `proton_backbone`, `neutron_backbone` (sage), `z_backbone` (`ring`) | `FrameworkJoins:pion_backbone`, `proton_backbone`, `higgs_backbone`, `z_boson_backbone`; `FrameworkJoins3:neutron_backbone` | joined |
| 270 | `LeptonPhiDepth:n_tau_saturation` (sage) | — | **done (join 683)**: `LeptonPhiDepth.n_tau_saturation, tower_span` |
| 271 | `FanoOctonion:fano_lines_eq_b` (sage); `MatterBridgeHecke:gluons_from_g2_stabilizer` (sage) | — | missing |
| 272 | `E8DecompositionF4G2:e8_branching_dim` (sage) | — | **done (join 683)**: `E8F4G2.e8_branching_dim` |
| 273 | — | as 216 | joined |
| 274 | `E8ColorDecomposition:c3_color_decomposition` (sage) | — | port |
| 278 | `WalkCountVector` ("open follow-up") | `B167`; `CharPoly:charpoly_eq`; `RicciBrandt/BrandtMatrix167` | joined (closed) |
| [out] | 2, 3, 11, 23, 24, 30, 37, 39, 41, 44, 46, 49, 51, 56, 60, 62, 64, 75, 78, 83, 86, 87, 91, 94, 99, 105, 114, 116, 121, 127, 135, 138, 141, 150, 159, 162, 171, 178, 180, 181, 185, 193, 201, 206, 210, 211, 218, 222, 223, 231, 237, 239, 243, 244, 247, 250, 254, 267, 275, 277 | Tom's numerology arithmetic: `ArithmeticSkeleton`, `SpectrumArchitecture`, `SpectrumConnections`, `HadronSpectrum`, `HadronBackboneGaps`, `WeakMixingAngles`, `PMNSAngle`, `NuclearBindingSEMF`, `LoopHierarchy`, `GrandSums`, `ThreeAlgebraDecomposition`, `RootSectorDecomposition` (mostly sage) | no Lean |
| [fix] | 34, 53, 80, 85, 95, 98, 103, 111, 113, 129, 131, 151, 157, 183, 184, 187, 196, 205, 214, 221, 242, 268, 276 | — | corrections (see above) |

Counts (278 items, every one in a row above): **[out] 60** (57 tagged [out], plus 75, 211, 222, whose content is numbers or an identification); **[fix] 23** corrections: 12 are corrections only (103, 111, 113, 129, 151, 183, 187, 196, 214, 221, 242, 276), 11 also carry a corrected statement counted in the status rows (34, 53, 80, 85, 95, 98, 131, 157, 184, 205, 268). The 206 statement items (60 + 12 + 206 = 278) by status: **joined 97** (94 rows; 41 of them with a named part still missing), **port 20** (in Tom's Lean only, or standard there and not yet under his name: 28, 29, 36, 43, 47, 48, 50, 147, 149, 154, 165, 197, 198, 200, 251, 252, 253, 270, 272, 274; plus the standard `qa_at_*` of 65 and `gap_positive` of 216 inside joined rows), **missing 89**.

The five most important missing items, in the chapter's terms:
1. **The graph Dirac operator (items 256–260, 265):** `d*d = 3I − B₂(167)` on the 38 weighted oriented edges, the 53-dimensional even real triple of KO-dimension 0 with order one, `ker 𝒟 = 25`, and the Connes distance `√(2/3)` across the triple edge. This is the chapter's one honest noncommutative-geometry object and the Hamiltonian's square root; the tree has the Hamiltonian (`RicciClip:H167_*`) and the detailed balance, not the factorisation.
2. **The Galois group S₁₂ of the wild sector (items 79, 84, 85, 164):** with the corrected argument (factor patterns mod 5, 11, 13, 37; Jordan), which Theorem 1.6.L's C4 and the 't Hooft "non-superposable" property rest on; Tom's Lean has it only as `by sage` and a literal.
3. **Theorem 1.6.L as a conjunction at 167 and 163 (items 160, 161, 163–167, 179), with the census (167, 169, 170):** the tree has C3 and C6 at 167 and the golden census to 293; missing are h(−163) = 1, the genus formula for X₀(p), the 163 matrix with its `Tr T₆₄ = 117` and `1 + 5 + 7` split, and `Tr T₆₄` at 173, 181.
4. **The Bass/Bowen–Lanford zeta of the directed isogeny graph (items 139, 140, 224–226):** `det(I − uB) = Π(1 − u^d)^{π_d}` with the prime flip-orbit counts, the pencil's factorisation through the 14 newforms, and the parity obstruction `r − 1 = 15/2` that the chapter itself found against calling the pencil an Ihara zeta. The tree has the photon factor of the pencil and graph RH, not the product or the prime-orbit side.
5. **The golden abelian surface (items 67–74):** Jacquet–Langlands at level 167 as a theorem, real multiplication by ℤ[φ], root number −1, rank 2 over ℚ with `A_f(ℚ)/tors ≅ ℤ[φ]·P`, the Heegner multipliers `±φᵏ, ±√5φᵏ, ±2φᵏ`. The tree has the surface as a Jacobian (`.lake/ym_gap/YMGap/GoldenCurve`, `GoldenJacobian`) and the twists (join 572), not these as named statements.

## Built 12-31 (join 669): `Vendor/Whole/Dec31/ThesisCh5/{GraphTriple, Chirality, HeckeTable}.lean`

44 theorems, `#print axioms` in `ThesisCh5/Axioms.lean`: 39 on `propext, Classical.choice, Quot.sound`, 4 on fewer, 1 on none. Items now done: 32, 38, 40, 106–110, 112, 115, 131, 142–145, 147–149, 152, 154–156, 158, 161, 172 (163 part), 188, 189, 197, 198, 200, 204, 208, 238, 255–258, 262 (36 items). Of the five most important missing items above, item 1 (the graph Dirac operator) is done except `ker 𝒟 = 25`, `det Q = 9` and the Connes distance (items 259, 260, 265); items 2–5 stay open.

## Built 12-31, second pass (join 683): `ThesisCh5/{DiracKernel, VacuumPrime, FlipOrbits, FrameworkPorts}.lean`

Items now done: 28, 29, 36, 43, 47, 48, 50, 65, 139, 160, 165, 167, 179, 207, 216, 226, 252, 253, 265, 270, 272 (with the first pass, 57 items). Searched by field, not by the chapter's names: the genus as Riemann–Hurwitz (found the FLT port's `ModularCurve.genusFormula` and `CuspForm.finrank_gamma0_weight_two_eq_genusFormula`), the flip orbits as the dynamical (Artin–Mazur) zeta (found `RH.GravityLaw.ClassicalLimit.det_one_sub_eq_exp`), the Galois group as Jordan / primitive groups / Dedekind reduction (Mathlib has `Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem` in `GroupAction.Jordan`; neither Mathlib nor the tree has Dedekind's theorem that Frobenius acts with the factorisation pattern mod p, so `Gal(Q_b) = S₁₂` stays open), the abelian surface as Eichler–Shimura / real multiplication / Jacquet–Langlands (only `.lake/ym_gap/YMGap/GoldenJacobian` point counts and `EichlerNew/DimTwo` under hypotheses: no Lean abelian variety to state RM on; open).
Still open of the five: `Gal(Q_b) = S₁₂` (needs Dedekind's reduction theorem), C4 at 163, the golden surface, the pencil's product over the 14 newforms; `det Q = 9` and the Connes distance.

## Found-table, third pass (12-31 evening): the open items of §§1, 3, 4 of the priorities, searched by field before any Lean

Searched by concept (`search_tree.sh` / grep of `Vendor`, `Definitions`, `Theorems`, `Ports`, `.lake/ym_gap`): abelian surface, real
multiplication, Kolyvagin, Heegner, Gross–Zagier, Voronoi/rhombic, Fano, stabiliser, closed geodesic, Elser, Connes distance,
Hochschild, Bowen, minimal period / periodic points, supersingular count.

| item | tree theorem that proves or nearly proves it | status before this pass |
|---|---|---|
| 5 `h_ss(167) = 15` | FLT `ModularCurve.card_eq_of_ssJSet` (Eichler–Deuring count `p/12 + [p ≡ 2 (3)] + [p ≡ 3 (4)]` at every prime ≥ 5), `Dec29/SupersingularQ/SsJ.ssCount`; `JL167/Bridge.placeEquiv` (`Fin 15 ≃` the supersingular places) | joined (wire to build) |
| 27 (the mod-12 table), 45 (`H = 15` at 173, 181), 133 (the tower primes unique by `(H, p mod 12)`) | the same FLT count | joined (wire) |
| 68 RM by `ℤ[φ]` | `ThesisCh4/HeckeLadder.golden_hecke_table` (every `B_q`, `q ≤ 97`, is `a + bB₂` on the golden plane), `ThesisCh7/GoldenPID` (`ℤ[φ]` = Mathlib `QuadraticAlgebra ℤ 1 1`, a PID), `JL167/JL.jl167_charpoly_explicit` | Hecke side joined; the abelian surface: no Lean abelian varieties (Mathlib, tree): named |
| 73 root number, rank 2, Ш finite, `A_f(ℚ)/tors ≅ ℤ[φ]P` | `ThesisCh4/Spectrum167.fricke_minus` (W = −1 on the golden plane); Kolyvagin in the tree only as GRH-compact's cyclotomic cocycles and OpenAI's elliptic BSD (`Ports/OpenaiErh/.../BSD/P6/CAL/Kol`), not for `A_f`; `GoldenPID.isPrincipalIdealRing` | sign joined; KL and Gross–Zagier named; the ℤ[φ]-module step missing (to build) |
| 74 Heegner multipliers | `ThesisCh7/Spectral.heegner_symbols` (`(−d/167)`, inert vs split); receipts 109/110 not Lean | named + the multipliers' norms (to build) |
| 77 moduli dimensions | none | named |
| 139, 226 the combinatorial half of Bowen–Lanford | `ThesisCh5/FlipOrbits.{orbitWeight, walks_are_orbit_sums, prime_orbits_167, prime_orbits_197}`; Mathlib `Function.minimalPeriod`, `IsPeriodicPt`; no periodic-point count by periods in the tree (GravityLaw `OrbitClasses` is the Gauss map, `VarietyZeros` defines closed points only) | missing (to build: periodic points of the edge shift = closed walks = `tr Bⁿ`, exact period `d` gives `d π_d`) |
| 140, 224 pencil, product over the 14 newforms | `JL167/JL.jl167_charpoly_explicit`, `B167_charpoly`; `Wires2.pencil` (the photon factor) | product missing (to build) |
| 225 the parity fact, `π₂ = −7` | none | missing (to build) |
| 259 `det Q = 9` | none (no LU/det certificate of `Q`) | missing (to build) |
| 260 Connes distance `√(2/3)` across (2, 11); kernel = constants | `ThesisCh5/DiracKernel.connected`, `GraphTriple`; no Connes metric in the tree | missing (to build, on the chapter's formula for `‖[𝒟, a]‖²`) |
| 92 norms in `ℤ[φ]` | `ThesisCh7/GoldenPID.norm_apply`; `HeckeTable.hecke_six_traces` (`N_B₂ = tr T₄ = 20`) | wire |
| 153 G-sector | the chapter's R/G/B partition of the 15 cells is not stated in the chapter text (only in Sage 03g) | open (data missing) |
| 166 rhombic dodecahedron 14 | `Dec31/ThesisCh8/Closures` (check) | to check |
| 169 census | FLT count (for `H`), `VacuumPrime.genus_*`, `Phi4Cert` (golden to 293) | part |
| 215 `λ₇ ≈ −0.068` | `ThesisCh4/OrbitThreshold.{root_between, orbitB_roots, eigenvalue_places}` | window to build |
| 245 `B₃/Z ≅ PSL₂(ℤ)` | `ThesisCh7/Braid.{braid_square, braid_central, toSL2_surjective, centre_image}` | joined; kernel = centre named |
| 271 `SU(3) = Stab_{G₂}(e)`, Fano lines | `Nov01/Octavians` (Fano) — check | named + Fano count |
| 274 `240 = 72 + 6 + 162` | `Nov01/E8Theta.e8RootsDbl`, `e8RootsDbl_card` | to build on the roots |
| 16 multigraph counts | `B167` | to build (finite) |
| 35 the two CM Gram forms | the chapter's `j = 1728` Gram; `j = 0` Gram not given | part (1728) |
| 202 closed geodesics need `(t² − 4 | N) ≠ −1` | Mathlib `legendreSym.eq_neg_one_iff`; `Thm_RH_Connect_BrandtGolden_no_golden_root_167` | to build (the congruence is structural) |
| 88, 90, 194 | `Nov01/E8Fold`; ch. 6's α windows | check |

## Built 12-31, third pass: `ThesisCh5/{GoldenSurface, BowenLanford, DiracTriple, Quick, SmallEigenvalue}.lean`

All theorems `propext, Classical.choice, Quot.sound` (each file ends with its `#print axioms`). Items now done: 5, 16, 45, 68, 73, 74,
77, 92, 133, 139 (in full), 140, 166, 202, 215, 224 (the product), 225, 226 (in full), 245, 260, 261 (the edge lift), 274; in part:
27 (the table at every prime), 35 (j = 1728), 169, 259 (det, rank), 271.
- **The golden surface.** On the network: the operators commuting with `B₂(167)` and `W` act on the golden plane exactly through
  `ℤ[φ]` (`golden_commutant`): real multiplication by the maximal order, proved. On the named statements (`GoldenSurface.Surface`:
  Shimura, JL at the ramified prime, Atkin–Lehner–Li, `ε = −w`, the functional equation, Dokchitser's `L′ ≠ 0`,
  Kolyvagin–Logachev, the Heegner and Kohnen data): `ε = −1` from the tree's Frobenius sign, `ord = 1`, rank 2, Ш finite,
  `A_f(ℚ)/tors ≅ ℤ[φ]` (the module step proved from `GoldenPID`). Joins ch. 6 item 153 (`analytic_rank_one`).
- **Bowen–Lanford.** The combinatorial half in general (any map; the edge shift of any nonnegative integer matrix) and at
  167, 197, 263, 349: the thesis's `π_d` are counts of prime closed flip-orbits. The pencil is the product over the 14 newforms
  (through `JL167.jl167_charpoly`).
- **Still open**: item 4 (the quaternion-order definition of the Brandt entry), item 35 at `j = 0` (Gram matrix not in the
  chapter), 88 and 90 (the Elser–Sloane matrix is not in the tree), 153 (the chapter's R/G/B partition is not stated),
  169's golden count to 400 and `σ₁ = 4` census, 194 (α windows, chapter 6), 259's Hochschild cycle, 260's operator-norm
  identity, 271's `Stab = SU(3)` and 245's kernel = centre (named), the abelian variety itself (no abelian varieties in
  Mathlib or the tree).

