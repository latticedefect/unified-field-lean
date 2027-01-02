# Thesis chapter 8 (September text, `df9e46f0c`) into Lean: every exact statement and derivation, section by section

Tom, 2026-12-31 (through the session that started this one): "get the older ones"; "not by name by related field concept", "make sure we search what is already in"; "why are we doing certs vs. joining in lean".
Source: `thesis_final/08_gauge_group_fcc/chapter.md` at `new-physics@df9e46f0c` (1,850 lines, read whole). Saved at `docs/thesis_ch8_gauge_group_fcc_september_2026-09-25.md` (private, in `.git/info/exclude`; Tom approved 12-31).
Tom's Lean for it: `intake/raw/thesis_lean_framework/Framework/` — `Substrate/{GaugeGroupFCC, GaugeGroupPhyslib, G2AsOctonionAutomorphism, StabilizerDimensionChain, SU3Convergence, MagicSquareColumn, F4AsMatter, FanoOctonion, E8DecompositionF4G2}`, `Brandt/{E8ColorDecomposition, RootSectorDecomposition, MatterBridgeHecke, ThreeAlgebraDecomposition}`, `YangMills/BetaZeroFactorization` (about 140 integer identities, almost all `by sage`).
The tree's chapter-8 work from 12-30 (on the later text): `Vendor/Whole/Dec30/ThesisCh8/{Roots, Octonion, Generations, F4}` (`RH.ThesisCh8`), read first and joined to.

Marks: **[done]** built in `Vendor/Whole/Dec31/ThesisCh8/` with standard axioms (12-31, joins record §701) · **[L]** an exact statement · **[D]** a derivation · **[out]** identification, numerical only, cited outside theorem, or speculative reading, so no Lean · **[fix]** the chapter's statement is wrong as written; the corrected one is what is proved.
After each item: **tree:** what proves it (joined), or **missing**.

## §8.0–8.1.1 The question, picture

1. [out] "The gauge group falls out of the cell's geometry"; the chapter's own tier note ("mostly identification-grade").
2. [done (2027-01-01): `DerOct.finrank_der`] [out] Octonions are the largest of the four normed division algebras (Hurwitz); `G₂ = Aut(𝕆)`, dim 14 (Cartan 1914). **tree:** the tree has `RH.Connect.Octavians.Oct`, no `Der(𝕆)`; dim 14 only as the constant `dim_G2` (`Constants.dim_G2_eq_genus`: `14 = H(167) − 1`, the genus of `X₀(167)`). **missing** (`Der 𝕆` in Lean). **Closed:** `dim Der(𝕆) = 14` on the tree's `Oct.mul`.

## §8.1.2 The formal anchor

3. [done (2027-01-01, in dimension): `DerOct.finrank_stab`, `e7_images`] [L] `Stab_{G₂}(e) = SU(3)` for every unit imaginary `e`; `G₂/SU(3) = S⁶`, `14 − 8 = 6`. [classical] **missing** (named). The complex structure it rests on is in the tree: `RH.ThesisCh8.colour_complex_structure` (`J_e² = −1` for every imaginary unit, from alternativity), `colour_preserves_plane`. **Closed in dimension:** the derivations killing `e₇` have dimension 8, and `D e₇` ranges over 6 directions (`14 − 8 = 6`, the tangent of `S⁶`). **Closed (01-01, second pass):** `Su3Stab.stab_eq_su3`: the derivations killing `e₇` are exactly the traceless anti-Hermitian maps of the complex 3-space `({1, e₇}^⊥, L_{e₇})` (`Jm_sq`: `L_{e₇}² = −1`): `Stab_{G₂}(e₇) = su(3)` as matrix Lie algebras.
4. [fix] "the alignment `e_time ↔ [111]` is forced": `G₂` is transitive on unit imaginaries, so `Stab(e)` selects no direction. **tree:** `RH.ThesisCh8.hurwitz_lines_meet_at_time` (the `E₈` octavians single out `e₇`: the one point on the three quaternion lines carrying 24 units).
5. [out] The GR route: equal-spin Myers–Perry isometry `U(1)ⁿ → U(n)` at `n = 3` (Emparan–Reall, Gibbons–Lü–Page–Pope). Cited.
6. [done: `FrameworkGauge.SU3Convergence.*` (Tom's `route_*`), `Lie.finrank_traceless`] [L] The seven routes to `dim = 8`: `3² − 1`, `14 − 6`, `15 − 1 − 3 − 3`, `32/4`, `8 = rank E₈`, `3·(3 − 1) + 2`. The content common to them is `dim su(3) = 8`, proved for every `n` as `n² − 1`.
7. [out] "Seven fields converge, so `SU(3)_C` is non-negotiable"; Singh's `E₈ × ωE₈` eighth route.

## §8.1.3 `1 ⊕ 3 ⊕ 3̄`

8. [done (wire): `RH.ThesisCh8.colour_frame`] [L] `Im 𝕆 = 1 ⊕ 3 ⊕ 3̄` under `Stab(e₇)`: `J_{e₇}` keeps `{1, e₇}^⊥` and pairs `e₁ ↦ −e₆`, `e₂ ↦ e₅`, `e₃ ↦ e₄`, a `ℂ³`. **tree:** `colour_frame`, `colour_preserves_plane` (Dec30).
9. [out] "the three quark colours are the 3 orthogonal to `[111]`".

## §8.1.4 Confinement from ℤ₃ triality

10. [done: `Lie.triality`, `Lie.centre_cube_roots`; both ways on the group itself, for every `SU(N)`: `RH.NightMatter.Triality.closes_iff`, join 1102] [L] Triality: quark `1`, meson `1 + 2 ≡ 0`, baryon `1 + 1 + 1 ≡ 0`, diquark `2 ≢ 0` (mod 3); the centre of `SU(3)` is `ωI`, `ω³ = 1`.
11. [out] Confinement "is forced by the ℤ₃ centre"; the single quark as a triality-1 defect on the Miller planes.
12. [done (wire): `RH.ThesisCh8.neutral_iff_orth`, docstring of `Roots`] [L] The centre appears only once an axis is pinned: `G₂` has trivial centre, `SU(3) = Stab(e)` has `ℤ₃`; `E₈ ⊃ (SU(3) × E₆)/ℤ₃`. **tree:** Dec30 `Roots` (the triality grading of the roots, numbers; the counts are item 52).

## §8.1.4b The ninth gluon is the photon

13. [done: `Cell.trace_ray`] [L] `[110] + [101] + [011] = [222] ∝ [111]`, orthogonal to every imbalance direction `(1, −1, 0)` and its cycles.
14. [done: `Lie.trace_split`, `scalar_central`] [L] `u(3) = su(3) ⊕ ℂ·I`: every `A` is its traceless part plus `(tr A/3)I`, and the scalar part commutes with every gluon (colourless). The singlet `(rr̄ + gḡ + bb̄)/√3` is `I/√3`.
15. [out] "The ninth gluon IS the photon", "the singlet exits the strong sector along the time direction", `Re s = ½` and the `19 + 19` as fixed loci. *Speculative identification.*
16. [out] Ward test: photon eigenvalue `q + 1 = 3` held to `1.7 × 10⁻¹³` under 160 random perturbations (numerical).
17. [done (2027-01-01): `Photon.photon_every_level`, `photon_is_eigenvalue`] [L] The photon is level-invariant: `B₂(p)` has the constant vector with eigenvalue 3 at every prime level. **tree:** at 167, `Constants.n_c_photon` (`B₂(167)·1 = 3·1`); at 197, 263, 349 by the certificates (`RH.FillM8`). **missing** at every level (the Brandt row sums are 3 for every `p`: each supersingular curve has three 2-isogenies). **Closed:** at every prime level `p` and good `ℓ`, `1ᵀB(ℓ) = (ℓ + 1)1ᵀ` and `det((ℓ + 1)I − B(ℓ)) = 0`, from `RH.SorryFill.sum_ssHeckeMatrixC_one_col` via `RH.BrandtCommute.B_col`.
18. [done: `Lie.colour_cycle`] [L] The colour 3-cycle is 2-regular: adjacency `J − I`, eigenvalues `2` (constant) and `−1, −1`; `q = 1`, `V_c(1) = (q − 1)/√q = 0`.
19. [out] "Confinement is recurrence, not dynamics"; "the strong force confines and RH is hard at ∞ for the same reason".
20. [out] The charge dictionary `429 ≡ 0`, `428 ≡ 2 (mod 3)` (ch. 4).
21. [out] Chamseddine–Connes–Marcolli unimodularity `Tr A = 0`, `V′ = −V − Λ/3·1₃`, `3·4·(Λ + Tr V′) = 0`, `12 = n_c σ₁` (cited; the linear algebra is item 14).

## §8.1.5 The FCC route `Z_A = 8 + 3 + 1`

22. [done: `Cell.nbr_orbits`] [L] The twelve FCC neighbours; the `C₃` about `[111]` permutes them with no fixed vector, four orbits of three; six are perpendicular to `[111]`.
23. [fix] [done: `Cell.invariant_dim`] `12 = 8 + 3 + 1` "under `C₃`": as a `C₃`-representation `ℂ¹² = 4·(1 ⊕ ω ⊕ ω̄)`, trivial part of dimension **4**, non-trivial part **8** (Burnside `(12 + 0 + 0)/3 = 4`). `C₃` has no 3-dimensional irreducible; "3 vectors → `SU(2)_L`, 1 mode → `U(1)_Y`" labels four invariant combinations. The chapter's own note "`[111]` is not a neighbour vector" agrees. **Tom:** `GaugeGroupFCC.gauge_decomposition` (integer, ported with the correction in its docstring).
24. [done (2027-01-01, joined): `DerOct.adQ_in_G2`; `RH.ColourTime.tri_lift`, `tri_time`] [out] The block-to-gauge-factor assignment; "the two routes are one argument seen twice". **Joined:** the tree's `RH.LisiTriality.adQ` is an order-3 automorphism of `𝕆` fixing `e₁ + e₃ + e₅` (a `C₃ ⊂ Stab_{G₂}`), and `Dec27/ColourTime` has `E₈`'s triality fixing the time root and acting on the lifted FCC colour displacements as the cyclic shift (`tri_lift`): the lattice `C₃` and the algebraic one are the same action there.
25. [done (2027-01-01): `Closures.neighbours_coloured`] [L] The twelve neighbours sit in the coloured 168 of `E₈`. **missing** (needs an embedding of the FCC shell in `E₈`; `D₃ ⊂ D₈` coordinates `0, 1, 2`: the 12 integer roots there are in `matter` since `x₀ = x₁ = x₂` fails; a one-line check on Counts' sets). **Closed:** the twelve neighbours as `D₃ ⊂ E₈` are coloured roots, six colour roots `eᵢ − eⱼ` and six matter `±(eᵢ + eⱼ)`.
26. [done: `FrameworkGauge.GaugeGroupFCC.su3_gluon_count_tree`, `Lie.gluon_count`] [L] `n_c² − 1 = 8` gluons: `dim su(3) = 8`.

## §8.1.6 Gell-Mann generators

27. [done: `Lie.gm`, `gm_traceless`, `gm_orth`, `gm_linearIndependent`] [L] The eight Gell-Mann matrices: six off-diagonal (three colour pairs × symmetric/antisymmetric), two diagonal (`λ₃`, `λ₈`), traceless, `Tr(λ_aλ_b) = 2δ_ab`, linearly independent, so a basis of `su(3)_ℂ` (item 26). **Tom:** `gellmann_total_count` (sage).
28. [out] The chapter's own correction: `[110] ∩ [101]` is undefined; the planes `(1̄10), (01̄1), (1̄01)` all contain `[111]` (receipt 197). The map from lattice channels to colours is [identification/open], as the chapter says.

## §8.1.7 Casimirs and the 2/3

29. [done (2027-01-01): `Casimir.casimir_adj`, `fierz`, `sandwich`] [done: `Lie.casimir_fund`] [L] `C₂(fund) = (n_c² − 1)/(2n_c) = 4/3`: `∑(λ_a/2)² = (4/3)I`. `C₂(adj) = 3` [L] **missing** (the adjoint Casimir from structure constants). **Closed:** `C₂(adj) = 3`: `∑[T_a,[T_a,X]] = 3X` on traceless `X`, from the Fierz identity.
30. [done: `Cell.two_thirds`] [L] `cos²([111], [110]) = 4/(2·3) = 2/3`.
31. [done: `Lie.betaZero`] [L] `β₀(n_f) = 11 − (2/3)n_f`: `11, 9, 7` at `n_f = 0, 3, 6`; `9 = n_c²`.
32. [out] "The same 2/3 is the QCD running coefficient and Koide's `Q = 2/3` because both are the `[111]` projection" (the QCD `2/3` is `4T_F/3` with `T_F = 1/2`, a Casimir of the fundamental, not a lattice angle).

## §8.1.8 On-shell consistency, Pati–Salam, NCG

33. [done: `Lie.jacobi`] [L] The Jacobi identity for the matrix commutator (the structure AHH derive from four-point factorisation).
34. [out] AHH 2017: spin 2 single graviton, no spin > 2 (cited theorem).
35. [out] Austermann: DeWitt supermetric signature (6, 4), `SO(6) × SO(4) ≅ SU(4) × SU(2) × SU(2)` (cited).
36. [out] Chamseddine–Connes–van Suijlekom 2013: the order-one condition selects `ℂ ⊕ ℍ ⊕ M₃(ℂ)` from Pati–Salam (cited).
37. [out] The order-one test on `B₂(167)` fails for 20 pairs (Sage; `W₁₆₇` as `J`). Numerical; what the algebra `𝒜` acting on the 15 classes is, is not fixed in the chapter.
38. [out] "The Ricci-flow surgery `15 = 12 + 3` IS the Pati–Salam → SM breaking"; `det(core) = 21`. The surgery numbers are ch. 4 items (`ThesisCh4/FlowLemmas`).
39. [out] The resolvent as the quadratic fluctuation `A⁽²⁾`; "the Banach iteration is the semigroup perturbation".
40. [out] Higgs representations `(2,2,1)`, `(2,1,4)`, `(1,1,1+15)` (cited); `15 → 8 + 3 + 3̄ + 1` under `SU(3) × U(1)` [L] dimension only.
41. [out] `m_S = m_H√(7/12) = 95.66` GeV, the 95.4 GeV excess. *Speculative mass reading* (ch. 7 §7.2.12).
42. [out] Spectral-action `a₄`: `(1/30)(−18C² + 11R*R*)`, `11 = β₀`, `18 = 3·6` (cited; integer readings).
43. [out] "Four programmes pass through Pati–Salam; the framework alone tested its order-one condition".

## §8.1.9 Confinement as frustration

44. [done: `Cell.trace_ray`] [L] Only the triplet sums to a multiple of `[111]`; a pair `[110] + [101] = (2, 1, 1)` does not.
45. [out] String tension `≈ 1 GeV/fm`, pair creation at `2m_q ≈ 300 MeV` (standard phenomenology).
46. [done (wire): `RH.ThesisCh8.confinement_split`, `E8Moments.rows`, `FrameworkGauge.GaugeGroupFCC.total_root_moment_tree`] [L] `144 = 2·4² + 112` in root-pair units: the fourth moment `∑_β(α·β)⁴ = 144` from every root, `32` from `±α`, `112` from the 112 roots at `60°`, `120°`; `112 = 2·56`, `56 = 8·7`. **Tom:** `total_root_moment`, `confinement_cost_cross_plane`, `cross_plane_as_e7`, `e7_fund_factor` (sage).
47. [fix] "On a single colour plane only σ₁ = 4 root vectors contribute, in-plane moment 32": the `32` is the self-pairing `±α` (two roots at `α·β = ±2`, `2·2⁴`), not four vectors on a plane. **tree:** `confinement_split`. Dec30 `Roots`' docstring: for a coloured root the 112 is exactly its coupling to the coloured sector (numbers).
48. [out] BDL reading of the 112 (`28 + 28` electric/magnetic, doubled); "quarks see 32, hadrons 144"; the Y-junction, the proton as a phase-locked loop.

## §8.1.10 Strong CP from O_h

49. [done: `Cell.Oh_facts`, `Oh_card_eq_f4`] [L] `|O_h| = 48 = |2O| = |Φ(F₄)|`, `−I ∈ O_h`, `O_h` keeps the twelve neighbours; the rotations number 24 = `|2T|`. **Tom:** `oh_order_as_sigma1_ZA`, `oh_order_as_2O` (sage), grounded as `oh_order_tree`.
50. [out] `θ_QCD = 0` without an axion "since left-handed paths cancel right-handed paths"; the chapter marks a rigorous derivation open. Weak CP from the chiral ABC interface; Alexander–Marcianò–Smolin precedent.

## §8.2.1 `E₈ = F₄ × G₂`, the cavity decomposition

51. [done (wire): `ThesisCh5.FrameworkPorts` `E8F4G2.e8_branching_dim`; (01-01) `F4G2.branching`, `phiF_root_system`, `phiG_root_system`] [L] `248 = 52 + 14 + 26·7`. **Closed at the level of characters (01-01):** on the torus of `F₄ × G₂` (the `σ`-fixed part of `E₆`'s torus, `σ` the diagram automorphism, and the colour plane), the 240 roots and 8 zero weights are exactly the weights of `(52, 1) ⊕ (1, 14) ⊕ (26, 7)`, with `Φ(F₄)` (48) and `Φ(G₂)` (12) proved root systems. The subgroup itself (Tits construction) stays **missing**; Mathlib has `LieAlgebra.e₈`, `f₄`, `g₂` as Serre algebras (`Mathlib/Algebra/Lie/SerreConstruction`), with no embedding `f₄ ⊕ g₂ → e₈` and no dimension count.
52. [done: `E8Moments.cavity`] [L] `248 = 144 + 104` with `144 = N_B₆` the tree's `Tr T₆₄` (`NB₆_eq`) and `104 = 8·13`; `496 = 288 + 208`; `288 = |Φ(E₈)| + |Φ(F₄)| = 240 + 48` on the tree's root systems; `288/12 = 24`.
53. [out] Singh's `104_matched + 144_residual`; "the 15-digit α settles the disagreement"; `μ = 288π/α` in the g−2 polynomials (ch. 7).

## §8.2.2 F₄ matter, G₂ gauge

54. [done (2027-01-01): `Closures.f4_frame`, `f4_dual_coxeter`] [done (wire): `RH.ThesisCh8.f4_root_system`, `cards`; `FrameworkGauge.F4AsMatter.F4_tree`] [L] `F₄`: 48 roots in rank 4, `dim = 48 + 4 = 52`, Coxeter number `h = 48/4 = 12`; `h^∨ = 9`. **tree:** Dec30 `F4` (the root system from the Hurwitz units). `h^∨ = 9` **missing** (needs the highest root). **Closed:** `∑ α_iα_j = 18δ_ij` on the tree's `F₄` (long roots norm 2) gives `h^∨ = 9` in the Killing normalisation (the same gives 30 for `E₈`).
55. [done (wire): `Constants.dim_G2_eq_genus`] [L] `dim G₂ = 14 = genus X₀(167) = H(167) − 1`.
56. [out] `F₄ = Aut(J₃(𝕆))`, its 26 the traceless Albert algebra (classical; the tree's `F4` docstring reads the 26's weights as 24 short roots + 2 zeros); "F₄(26)" a dimensional label (the chapter's own caveat).

## §8.2.3 Borcherds obstruction, Farnsworth–Boyle

57. [done (2027-01-01, the 14): `Closures.voronoi_vertices`] [out] "The obstruction of dimension 14 to the rootful Borcherds lift is `G₂`"; the five readings of 14; FCC Voronoi vertex count 14 [L] **missing** (rhombic dodecahedron: 8 + 6 vertices). The FCC Voronoi cell has exactly 14 vertices (6 + 8). The Borcherds-obstruction reading stays [out].
58. [out] Farnsworth–Boyle: the non-associative spectral action gives gravity + `G₂` (cited); "non-associativity IS frame-dragging".

## §8.2.3 (second) The Magic Square column

59. [done: `FrameworkGauge.MagicSquareColumn.magic_square_right_column`, `freudenthal_ladder`, `jordan_dim_27`, `fts_dim_56`] [L] `F₄, E₆, E₇, E₈ = 52, 78, 133, 248`; `27 → 56 → 133 → 248`. Dimensions only.
60. [done: `MagicSquareColumn.triality_corner`] [L] `e₈ = tri(𝕆) ⊕ tri(𝕆) ⊕ 3(𝕆 ⊗ 𝕆)`: `28 + 28 + 3·64 = 248`, and `120` without the 3.
61. [done (wire): `RH.ThesisCh8.f4_triality`] [L] The order-3 outer automorphism of `so(8)` as the colour `C₃` (`open:c3-as-so8-triality`). **tree:** Dec30 `F4`: left multiplication by `ω = (1+i+j+k)/2` cycles `8_v → 8_s → 8_c` and fixes `D₄`, `2T/Q₈ ≅ ℤ₃`, closing it at root level.
62. [done (wire): `RH.Connect.CayleyDickson` (Dec18); `MagicSquareColumn.cayley_dickson_dims`] [L] Cayley–Dickson dimensions `1, 2, 4, 8`; Hurwitz's theorem **missing** (not in Mathlib).
63. [done (wire): `MagicSquareColumn.mckay_tree`] [L] McKay: `|2T| = 24` (the tree's Hurwitz units), `|2O| = 48` (the `F₄` roots, `O_h`), `120 = ∑ E₈ exponents` (`RH.Connect.E8Arithmetic.e8Exponents_sum_vendored`, = `|2I|`, the icosians `RH.TwinLink`).
64. [out] The seam (ch. 7's three reach-through identities) as "three spectral readings of this column"; Boyle, Furey, Chester–Marrani–Rios.

## §8.3.1 `240 = 72 + 6 + 162`

65. [done: `Counts.colour_split`] [L] Under the colour `A₂` (coordinates `0, 1, 2`): 72 neutral (`x₀ = x₁ = x₂`), 6 colour roots, 162 matter; `72 = 40 + 32`. **tree:** the sets are Dec30 `Roots` (`neutral`, `colourA2`, `matter`, `neutral_iff_orth`); the counts are new (one kernel pass each). **Tom:** `c3_color_decomposition` (sage).
66. [done (port): `E8ColorDecomposition.neutral_from_E6`, `bifund_per_color`] [L] `72 = 78 − 6 = dim E₆ − rank E₆`; `162 = 27·6`, `162/6 = 27`.
67. [done (wire): `Constants.Z_A_mul_Z_B_trace`] [L] `72 = Tr B₃(167)² = Z_A Z_B`. The reading `α_s = 1/√72` [out].

## §8.3.2 The 27 and the weight-3 matter space

68. [L] `dim S₃(Γ₀(167), χ₁₆₇)^new = 27 = 11 (CM) + 16`. **missing** (searched 01-01: no weight-3 forms with character, no Cohen–Oesterlé dimension formula; the tree's `ModularForm` work is level 1 or weight 2; Eichler–Selberg is in the tree at level 1 only, `Dec29/EichlerSelberg*`). The CM 11 would come from weight-3 theta series of the binary forms of discriminant `−167` with a degree-2 harmonic polynomial; the same missing step (theta modularity for `Γ₀(N)` with character) blocks it. **Moved 01-01:** theta modularity on `Γ₀(N)` with character is now proved in every even rank (`LevelTheta.theta_multiplier`, join 837); the weight-3 law for the eleven binary forms of discriminant `−167` with `(v₁ + iv₂)²` is proved (`LevelTheta.weight_three_167`, join 841); their independence is proved (`LevelTheta.independent_167`, join 845), so the CM part has dimension ≥ 11; left: the 16 non-CM (a dimension formula).
69. [done (wire): `Constants` `β₀_fricke` (`h(−167) = 11` via `hurwitz12 167 = 12·11`)] [L] `h(−167) = 11`.
70. [done (wire): `RH.ThesisCh8.one_generation`, `gen16_roots`, `gen10_roots`, `singlet_root`] [L] `27 = 1 + 10 + 16` under `E₆ ⊃ SO(10) × U(1)`, on the roots: Dec30 `Generations` (one SM generation with its charges). **Tom:** `e6_so10_decomp`, `spinor_16_split` (sage).
71. [out] "The same 27 twice is evidence that B₂(167)'s matter lives on the 27".

## §8.3.3 72/72 is not a duality

72. [done (2027-01-01): `Tables.not_a_duality`] [L] The axis swap `(0↔3, 1↔4, 2↔5)` keeps `E₈` and sends 60 of the 72 neutral roots out; the integer coloured roots `12 + 60 = 72`. **missing** (the 60: one more kernel pass over `neutral`; the chapter's own negative result). **Tom:** `seventytwo_not_a_duality` (sage, ported as integers). **Closed:** the swap keeps `E₈` and sends exactly 60 of the 72 neutral roots out; `12 + 60 = 72` integer coloured roots.

## §8.3.4 SO(10) reading and the particle table

73. [done (2027-01-01): `Tables.chirality`] [done: `Counts.colour_split`] [L] `72 = 40 + 16 + 16`: 40 integer neutral roots (`D₅`), 32 half-integer (`S⁺ ⊕ S⁻`). The chirality split 16 + 16 **missing** (parity of minus signs, one pass). The `16 + 16` split by parity of minus signs: **closed**.
74. [done: `Counts.three_references`] [L] **The four sectors** `40, 96, 66, 38` by orthogonality to `[110], [101], [011]`: exact. **Tom:** `three_e7_intersection` (sage).
75. [out] "time and the photon are the same E₈ sector", `38 = 19 + 19`, "root-level origin of the double copy".
76. [done (port): `RootSectorDecomposition.brandt_sector_correspondence_tree`] [D] `240 = 1·40 + 2·16 + 12·14`: the multiplicities `1, 2, 12` are the degrees of the factors of the tree's characteristic polynomial (`charpoly_eq`). The assignment of root sectors to spectral sectors [out].
77. [out] The particle table (dark `D₅`, `S^±` matter/antimatter, leptoquarks, three generations).
78. [done (wire): `RH.ThesisCh8.gen16_roots`, Dec30 `Generations` docstring] [L] The colour-embedding follow-up (2026-09-08): the external `A₂` and colour inside `SO(10)` cannot both be colour. **tree:** `Generations` settles it: the outside `3` labels three copies of a generation; colour is inside `SO(10)` (coordinates 5–7).

## §8.3.5 The two interaction tables

79. [done (wire): `E8Moments.rows`, `RootSectorDecomposition.row_sums_tree`] [L] Every row of Table I sums to 56 and of Table II to 144: the per-root inner-product profile is the same for every root (`RH.ThesisCh8.row_sum`).
80. [done (2027-01-01): `Tables.tables`, `root_types`] [L] The individual table entries (`12, 24, 12, 8`; `10, 22, 17, 7`; …; `56, 48, 24, 16`; …) by sector. **missing** (double passes over 240 × 240: heavy in the kernel; Dec30 `Roots` notes a 16 GB peak; to be done on the small explicit sector sets). **Closed:** every entry of Tables I and II, for every root of each of the six types (40, 96, 6, 60, 6, 32), on 240 explicit roots proved equal to `e8RootsDbl` (`e8_eq`).
81. [done (2027-01-01): `Tables.neutral_to_coloured`] [L] Every neutral root has `∑_{β coloured}(α·β)⁴ = 72`; `NC = CN = 72²`. **missing** (same method). Dec30 `Roots` docstring: the uniform 72 is `E₆`'s own fourth moment `2·2⁴ + 40`, and `144 − 72`. **Closed:** every neutral root has `∑_coloured (α·β)⁴ = 72`; block sum `72²`.
82. [fix] "The equivalence principle is a theorem about the root distribution": what is a theorem is `row_sum` (the profile is root-independent by `E₈`'s symmetry); the physics reading is [out]. MICROSCOPE consistency [out].
83. [out] "Dark matter sees the universe as `(Z_A, 2Z_A, Z_A, rank)`"; "α⁻¹ = 144 − 7 subtracts frustration from the equivalence-principle total".

## §8.3.6 Sector Gram matrices

84. [done: `E8Moments.frame`, `rootMat_gram`, `gram`] [L] **Full `E₈` Gram**: `∑ α_iα_j = 60δ_ij` (tight frame), `G² = 60G`, `tr G = 480`: spectrum `60⁸ 0²³²`.
85. [done (2027-01-01): `Tables.sector_frames`, `blockMat_eigen`, `eigP_inv`, `sector_spectra`] [L] Sector Gram spectra (time-photon `32, 8, 2, 0`; leptoquark `20, 12, 0` with multiplicities `3, 5, 52`; dark `16⁵ 0³⁵`; matter `32, 24, 8, 0`). **missing**. **Closed:** the four sector frame operators with an explicit eigenbasis: time `32, 8⁵, 2²`, leptoquark `20³, 12⁵`, dark `16⁵`, matter `32², 24⁵, 8` (true units), nullities `30, 52, 35, 88`.
86. [out] The BDL qutrit test ("multiplicity 3 = gauge qutrits", "nullity 52 = dim F₄").

## §8.3.7 Structure factor, 7-design

87. [done: `E8Moments.structure_factor`] [L] `S(q) = 240 + 30|q|² + (3/2)|q|⁴ + (1/24)|q|⁶ + O(|q|⁸)`, odd orders zero, all isotropic.
88. [done: `E8Moments.design_moments`] [L] The moment table in every direction: `∑(x·u)² = 60|u|²`, `∑(x·u)⁴ = 36|u|⁴`, `∑(x·u)⁶ = 30|u|⁶`.
89. [done: `E8Moments.axis_cross_moments`] [L] Cross moments along axes: `12, 6, 2` (the "peeling hierarchy" `60 → 12 → 2`).
90. [done (wire): `RH.PackingJoins.e8_isDesign_seven`, `RH.GluedGenus.e8_not_isDesign_eight_vendored`, `RH.ThesisCh8.eighth_differs`] [L] The roots are a 7-design and not an 8-design (Bannai–Sloane).
91. [done (2027-01-01): `Closures.halves_not_designs`] [L] `D₈`'s 112 and the 128 spinors are each only 3-designs. **missing** (two degree-4 moments along `e₁`: 28 ≠ 16.8 and 8 ≠ 19.2). **Closed:** `D₈` (112) and the 128 half-integer roots are tight frames but not 4-designs.
92. [out] "Design strength 7 IS the frustration count b = 7"; `{3, 5, 7} = {n_c, S, b}`; "no other root system achieves 7" (false as stated for shells of other lattices; the tree's `RH.WaysJoins.e8Shell_isDesign_seven`: every `E₈` shell is a 7-design).
93. [done: `Sept.pentagonal` (in `FrameworkGauge`)] [L] `7 = GP(−2)`, `12 = GP(3)`, `15 = GP(−3)`, `22 = GP(4)`, `57 = GP(−6)` with `GP(k) = k(3k − 1)/2`. **Closed (01-01):** Euler's pentagonal theorem is Mathlib's (`Pentagon.euler_pentagonal`, with `gp_values`, `coeff_gp`). The GP census of Brandt dimensions [out].

## §8.4 `β₀ = 11`

94. [done: `Lie.betaZero`; `FrameworkGauge.BetaZeroFactorization.betaZero_factorization`] [L] `β₀ = (11/3)N_c = 11` at `N_c = 3`.
95. [done (port): `BetaZeroFactorization.β₀_is_orbit_b_3walk_tree`] [D] `β₀ = σ₃ − 27 + 4`: the orbit-b third power sum of `T₂` (`Hecke.orbitB_power_sums`).
96. [done (wire): `Constants.β₀_fricke`, `L₈_lucas`, `RH.Connect.E8Arithmetic.e8Exponents_eq_units_vendored`] [L] The readings of 11: `h(−167)`, `L₅ = 11` (Lucas), an `E₈` exponent, the 24D spin count `(24 − 2)/2`.
97. [fix] §8.4.1's table reads `N_c = 3` as "adjoint Casimir" and "`F₄ = 3`": `N_c` is the rank of the fundamental; `C₂(adj) = N_c` is the identity used. §8.4.2's own correction ("three" is not the count of all Miller planes through `[111]`) stands.

## §8.5.1 Fano = Kerr = colour

98. [out] The triple identification; "the Fano plane IS the 2D projection of the Kerr cell along `[111]`"; the element-by-element table.
99. [done: `Cell.axis_shadow`] [fix] "The horizon projects to a disk of radius `M√(2/3)`": a sphere of radius `M` projects to a disk of radius `M`; `√(2/3)` is the length of a cubic axis projected on the plane `⊥ [111]` (`cos² = 1/3`), the circle through the projected axes.
100. [done: `Cell.isco_extremal`; ch. 4 `FrameworkJoins3.prograde_retrograde_isco_gap`] [L] BPT: at `a = M` the ISCO is at `r = M` (prograde) and `r = 9M` (retrograde).
101. [out] Prograde/retrograde vertices and midpoints; AHH helicity terms; "colour charge IS orbital chirality"; confinement as the through-horizon / spatial-only partition; "non-associativity IS frame-dragging".
102. [done (wire): `Constants` `spin_d8/16/24`; `Cell.spin_ladder`] [L] Myers–Perry spin ranks `⌊(d − 1)/2⌋ = 3, 7, 11` at `d = 8, 16, 24`; `(d − 2)/2 = 12, 15` at `d = 26, 32`.
103. [out] "`b = 7` in `α⁻¹ = 144 − 7` is the 16D rung's spin count".
104. [done: `Cell.spin_ladder`] [L] The coordination gate: partial sums of `(3, 4, 5)` are `3, 7, 12`; `26 ≢ 0 (mod 8)`; `26 − 2 = 2·12`.
105. [done (2027-01-01): `Closures.rotation_classes`] [done: `Cell.shell_sections`] [L] The cuboctahedron's 12 vertices: 3 squares of 4 (coordinate planes), 4 hexagons of 6 (`{111}` planes), each vertex on one square and two hexagons; `3 + 4 = 7`. Rotation axes `3C₄ + 4C₃ + 6C₂ = 13` **missing** (the 24 rotations of `Oh_facts`, by order). **Closed:** rotations by trace `1, 6, 8, 9` (3 diagonal half turns), axes `3 + 4 + 6 = 13`.
106. [done: `Cell.string_dimension`] [L] `1 + (D − 2)ζ(−1)/2 = 0 ⇔ D = 26`, with the tree's `ζ(−1) = −1/12` (`RH.ThesisCh7.Golden.zeta_neg_one`).
107. [done (2027-01-01, the modular part): `FanoAut.weight_thirteen_zero`] [L] No Euclidean even unimodular lattice in dimension 26; `M₁₃(SL₂(ℤ)) = 0`; `II₂₅,₁ = Λ₂₄ ⊕ II₁,₁`. **missing** (odd-weight forms for `SL₂(ℤ)` vanish since `−I` acts by `(−1)^k`: Mathlib has the slash action; not joined). The Eisenstein shift `k − 1 = (d − 2)/2` [L] arithmetic. `M₁₃(SL₂(ℤ)) = 0` (Mathlib's odd-weight lemma). **Closed (01-01, third pass), joined:** `Lattice26.no_even_unimodular_26`, `no_even_gram_26`, from Tom's `RH.WittSixteen.rank_dvd_eight` / `RankN.gram_rank_dvd_eight` (`Dec24/WittSixteen/RankEight`, `8 ∣ n` from the theta series), found by `search_tree.sh find unimodular`. (The second pass wrongly recorded it as absent: the search then was by the words "theta", "Poisson", not the entry `@unimodular`.)
108. [out] `𝓗√167 ≈ Z_Aβ₀ = 132`, the vapor at `d = 32`, "15 = first composite spin count".

## §8.5.2 `b = n_c + σ₁ = 3 + 4`

109. [done (wire): `RH.ThesisCh8.fano_three_four`, `hurwitz_lines_meet_at_time`] [L] Three Fano lines through `e₇`, four missing it.
110. [done (wire): `RH.ThesisCh8.colour_frame`] [L] The three colour lines pair the six non-time units `{e₁, e₆}, {e₂, e₅}, {e₃, e₄}`.
111. [done: `Fano.colour_matter_incidence`] [L] Every non-time unit lies on one colour line and two matter lines.
112. [done (wire): `Constants.σ_values` (`Tr B₂(167) = 4`)] [L] `σ₁ = 4`. The other six readings of 4 [out] (`det A = −768`: ch. 6).
113. [out] Elser–Sloane shells: `3840` intra-shell, `2880` cross-shell of the `6720 = 240·56/2` neighbour pairs (Sage); `6720` [done: `E8Moments.rows`].
114. [done: `Fano.incidences`] [L] `7 × 3 = 21` point–line incidences (the BDL qutrit count). The four-way identification [out].

## §8.5.3 The non-associative triples

115. [done (wire): `RH.ThesisCh8.assoc_counts`] [L] 168 non-associative and 42 associative ordered triples of distinct imaginary units.
116. [done (2027-01-01): `FanoAut.aut168`, `perms_ok`] [done: `Fano.card_GL32`, `FrameworkGauge.FanoOctonion.fano_aut_order_tree`] [L] `|GL(3, 𝔽₂)| = 168 = 8·3·7`. `|Aut(Fano)| = 168` as permutations of the tree's seven points **missing** (5040 permutations; `GL(3, 2)` acts on `PG(2, 2)`, item 117). `PSL(2, 7) ≅ GL(3, 2)` (Klein) [out]. **Closed:** exactly 168 of the 5040 bijections of the seven points keep the tree's Fano lines.
117. [done: `Fano.fano_is_pg22`] [L] The tree's `fanoLines` is `PG(2, 2)`: point `i` is the binary `i + 1`, lines are `{a, b, a ⊕ b}`; `e₇` is `111`.

## §8.5.3b Hamming

118. [done: `Fano.hamming`] [L] The Hamming `(7, 4)` code: 16 words, minimum weight 3, seven weight-3 words, the all-ones word.
119. [done: `Fano.hamming_lines`] [L] The weight-3 words are exactly the tree's seven Fano lines.
120. [fix] [done: `Fano.lines_span`] "The Fano incidence matrix is the parity-check matrix": it is a generator matrix (the lines span the 16-word code, rank 4); the parity-check matrix is `3 × 7` (the nonzero vectors of `𝔽₂³`). Parity positions are points `1, 2, 4`, not the three lines through `e₇`.
121. [out] "The 4 data bits ARE the 4 cascade folds"; "15 nonzero codewords are the 15 supersingular curves"; syndrome = colour charge; confinement = error correction.

## §8.5.4 The other gauge factors

122. [done (wire): `RH.ThesisCh8.su2L_root`, `one_generation`] [L] `SU(2)_L` with doublets `Q_L`, `L`: the root `e₃ + e₄` of the neutral `E₆` (Dec30 `Generations`). The Atkin–Lehner reading [out].
123. [fix] (tree) `U(1)_Y` is not the `[111]` projection: that is the `U(1)` of `E₆ ⊃ SO(10) × U(1)`; hypercharge is `T₃R + (B − L)/2` (Dec30 `Generations` docstring, `charges_cancel`).

## §8.5.4 Three forces: the Hecke restriction

124. [done (2027-01-01): `HeckeCharpoly.charpoly_B3`, `charpoly_B7`, `factor5`, `hashimoto_T3_T7`, `hashimoto_T5`] [done: `Hecke.orbitB_hashimoto`] [L] `Q_b(2) = 13`, `Q_b(1) = −47` for `T₂`, with `Q_b` the degree-12 factor (`RH.ThesisCh4.charpoly_eq`). `Q_b^{(T₃)}(2) = −53`, `Q_b^{(T₇)}(2) = 137`, `Q_b^{(T₅)}(2) = 7168` **missing** (orbit-b polynomials of `B₃, B₅, B₇`). **Closed:** `Q₃(2) = −53`, `Q₅(2) = 7168`, `Q₇(2) = 137`, from the characteristic polynomials of the tree's `B₃, B₅, B₇` (Krylov certificates; `B₅` after splitting off its collapsed golden plane by a determinant-1 change of basis).
125. [done: `FrameworkGauge`… `Fano.primes_168`] [L] `168 = 2³·3·7`, prime factors `{2, 3, 7}`; `13 − 53 + 137 = 97` [arith].
126. [fix] [done: `Hecke.golden_split`, `golden_collapse`] "`T₅` excluded because 5 ramifies in `ℚ(√5)`": the golden pair of `T_q` has `(μ₁ − μ₂)² = 5b_q²` and collapses exactly when `b_q = 0`: at `q = 5` (`T₅ = −1`), **and at `q = 11` (`0`) and `q = 47` (`7`)**; 11 and 47 are unramified. No theorem ties `a₅ ∈ ℚ` to ramification for `167.2.a`.
127. [done: `Hecke.orbitB_power_sums`] [L] The orbit-b power sums `(p₁, p₃)`: `T₂ (2, 11)`, `T₃ (3, 12)`, `T₇ (11, 194)`, `T₁₁ (0, 36)`, `T₁₃ (9, 72)`, `p₃(T₁₇) = 192`, `p₃(T₂₉) = −168`: every entry of the two tables.
128. [done (2027-01-01, partly): `HeckeCharpoly.hashimoto_T3_T7`, `hashimoto_T5`] [L] `Q_b^{(T_ℓ)}(1)` at `T₃, T₇, T₁₃` (`7, −2639, 37423`), `p₃(T₆) = −168`. **missing**. `Q₃(1) = 7`, `Q₇(1) = −2639`, `Q₅(1) = −2612`. `T₁₃`: **closed** (`Hecke13.hashimoto_T13`: `Q₁₃(1) = 37423`, `Q₁₃(2) = −1024 = −2¹⁰`, `charpoly B₁₃ = (X − 14)(X² + 5X + 5)Q₁₃`). `p₃(T₆) = −168`: **closed** (`HeckeT6.p3_T6`, on `B₂B₃`, which commute; `T₆ = −1` on the golden plane, `t6_golden`).
129. [done: `Hecke.cross_level`] [L] `137 = σ₂(197) + σ₂(167) + L₈ − N₊ = 53 + 50 + 47 − 13` on the tree's traces.
130. [out] The Pfaffian family's Lie-dimension deltas `{1, 52, 133}`, the 143 plateau, Maps 1 and 2 (a scan, 20.1% hit rate).
131. [done (wire): `RH.FltInputs.ramanujan_every_level`] [L] Deligne at every prime level. The photon `q + 1` exact at every level: item 17. The vertical Sato–Tate [out] (Serre 1997; `Vendor/Whole/Dec29/{GLnWaves,…}` for GL_n).

## §8.6 The matter bridge

132. [done 01-01, the Brandt side: `RH.LevelTheta.Fricke.fricke_split`, the weight-4 module `41 = 26 + 15` under the Fricke involution, traces `5, 11, 34, 83` on the 26 and `−7, −13, −26, −85` on the 15, the 26 being `(41 + h(−167))/2` (`fricke_trace_eq`), join 887; the theta span based at the corner orders, and `W` as an operator, not built] [L] The degree-2 harmonic theta span at level 167 equals the 26-dimensional weight-4 newform orbit, with `T₃, T₅, T₇` traces `11, 34, 83`. **was missing** (searched 01-01: the tree has two of the fifteen maximal orders at 167, `Lam1 41` (`j = 1728`) and `Lam0 55` (`j = 0`) with their Gross lattices, `Nov07/GrossLattice`, `MaximalLam0`, and harmonic theta series only for `E₈` at level 1, `Dec29/DimensionVelocity/HarmonicTheta`; the degree-2 harmonic Brandt matrices need all fifteen ideal lattices); the chapter's open problem `open:orbit-b-F4-bridge-all-primes`. **Searched again 01-01 (Tom: "bruhat tits is in the tree"):** the Bruhat–Tits tree is in the tree as the Hecke tree (`Dec26/QUE/HeckeTree`: the `(q + 1)`-regular tree; `HeckeSpheres`: the tree of `PGL₂(ℚ_p)` as the sublattices of index `pᵏ`), Serre's ray (`Dec30/OpenEnd/Ray`) and `Nov17/YmGapNewer/PrimeTrees`; its level-167 quotient at 2 is `B₂(167)`. The weight-4 bridge needs more than the quotient graph: the quaternion norm forms of the fifteen orders (weight-4 Brandt matrices act on `Sym²` of the trace-zero part). The Poisson input for their theta series is in the tree for every lattice in every rank (`Dec24/WittSixteen/RankEight/SPn/ThetaTransform.thetaSeries_transform_S`: `Θ_L(−1/τ) = covol⁻¹ (τ/i)^{n/2} Θ_{L*}(τ)`); what is missing is the passage to `Γ₀(N)` with character (Schoeneberg) and the fifteen lattices. **Moved 01-01:** Schoeneberg is proved (`LevelTheta.theta_multiplier`, join 837) and the fifteen orders are in `LevelTheta/Orders167.lean`; left: the harmonic weight (degree-2 polynomial) and the 26-dimensional span.
133. [done (wire): `Constants.σ_values`] [L] `34 = σ₃`, `83 = 7² + 34`. The `83` of the 3-loop g−2 cross-term [out].
134. [out] "The matter bridge IS a harmonic-degree shift 0 → 2", the Howe correspondence; the `S₂₆` Galois caveat (the chapter's own).

## §8.7–8.9 Forward, summary, open problems

135. [out] `α_s = 1/√72`; the glueball `N ∈ {7, 8, 11, 12}`; the three-algebra decomposition (ch. 10); `13/19 = Ω_Λ`.
136. [open, chapter] `open:su2-u1-full-treatment`: partly closed by Dec30 `Generations` (items 122, 123).
137. [open, chapter] `open:orbit-b-F4-bridge-all-primes`: item 132.
138. [open, chapter] `open:theta-qcd-zero-rigorous`: item 50.
139. [open, chapter] `open:e8-f4-g2-lean-rep`: item 51.

## Found-table (12-31): item → Tom's Framework statement → tree Lean → status

| item | Tom (`Framework/…`) | tree | status |
|---|---|---|---|
| 3, 8 | `G2AsOctonionAutomorphism`, `StabilizerDimensionChain.coset_dim` (sage) | `RH.ThesisCh8.colour_complex_structure`, `colour_frame` | joined; `Stab = SU(3)` missing |
| 4 | — | `RH.ThesisCh8.hurwitz_lines_meet_at_time` | joined (correction) |
| 6, 26 | `SU3Convergence.route_*`, `GaugeGroupFCC.su3_gluon_count` (sage) | `Sept.finrank_traceless` (new, Mathlib rank–nullity) | ported + new |
| 10 | `GaugeGroupFCC.*_triality` (sage) | `Sept.triality`, `centre_cube_roots` | ported + new |
| 12 | — | Dec30 `Roots` | joined |
| 13, 44 | — | `Sept.trace_ray` | new |
| 14 | — | `Sept.trace_split`, `scalar_central` | new |
| 17 | — | `Constants.n_c_photon`, `RH.FillM8` certificates | partial |
| 22, 23 | `GaugeGroupFCC.gauge_decomposition` (sage) | `Sept.nbr_orbits`, `invariant_dim` | ported, corrected |
| 27 | `GaugeGroupFCC.gellmann_total_count` (sage) | `Sept.gm_*` | ported + new |
| 29 | `casimir_fund_cross_mult` (sage) | `Sept.casimir_fund` | ported + new |
| 30 | `projection_two_thirds` (sage) | `Sept.two_thirds` | ported + new |
| 31, 94 | `betaZero_nf3/6`, `BetaZeroFactorization` (sage) | `Sept.betaZero` | ported |
| 46, 47 | `total_root_moment`, `in_plane_moment`, `confinement_cost_cross_plane` (sage) | `RH.ThesisCh8.fourth_moment`, `confinement_split` | joined |
| 49 | `oh_order_*` (sage) | `Sept.Oh_facts`; `RH.ThesisCh8.cards` | ported + new |
| 51 | `E8DecompositionF4G2` (sage) | `ThesisCh5.FrameworkPorts` `E8F4G2` | already ported |
| 52 | — | `Constants.NB₆_eq`, `e8RootsDbl_card_vendored`, `RH.ThesisCh8.cards` | joined |
| 54 | `F4AsMatter.*` (sage) | Dec30 `F4` (`f4_root_system`) | ported + joined |
| 55 | `G2AsOctonionAutomorphism.dim_G2_eq_genus_eq_voronoi` | `Constants.dim_G2_eq_genus` | joined |
| 59–63 | `MagicSquareColumn.*` | `RH.ThesisCh8.f4_triality`, `e8Exponents_sum_vendored`, Dec18 `CayleyDickson` | ported + joined |
| 65, 73, 74 | `E8ColorDecomposition.c3_color_decomposition`, `RootSectorDecomposition.*` (sage) | Dec30 `Roots` sets; `Sept.colour_split`, `three_references` | ported + new counts |
| 67 | `neutral_eq_Z_A_mul_Z_B` | `Constants.Z_A_mul_Z_B_trace` | joined |
| 69 | — | `Constants.β₀_fricke` | joined |
| 70, 78, 122, 123 | `e6_so10_decomp`, `spinor_16_split` (sage) | Dec30 `Generations` | joined |
| 76 | `brandt_sector_correspondence` (sage) | `RH.ThesisCh4.charpoly_eq` | ported + joined |
| 79 | `adjacency_row_sum_*`, `moment4_row_sum_*` (sage) | `RH.ThesisCh8.row_sum`, `e8_inner_counts_vendored` | ported + joined |
| 84, 87–90 | — | `RH.PackingJoins.e8_isDesign_seven`, `e8_not_isDesign_eight_vendored` | joined (new consequences) |
| 95 | `β₀_is_orbit_b_3walk` (sage) | `Constants.σ_values`, `Sept.orbitB_power_sums` | ported + joined |
| 100 | — | ch. 4 `FrameworkJoins3` (integers) | new (the formula) |
| 102 | `MatterBridgeHecke.myers_perry_spin_rank` | `Constants.spin_d8/16/24` | joined |
| 106 | — | `RH.ThesisCh7.Golden.zeta_neg_one` | joined |
| 109–111 | `SU3Convergence.gauge_matter_partition` (sage) | `RH.ThesisCh8.fano_three_four`, `colour_frame` | joined + new |
| 115, 116 | `FanoOctonion.*` (sage) | `RH.ThesisCh8.assoc_counts`; Mathlib `Matrix.card_GL_field` | joined |
| 117–120 | — | `RH.Connect.Octavians.fanoLines` | new |
| 124, 127, 129 | — | `RH.ThesisCh4.charpoly_eq`, `qbZ`, `HeckeLadder.golden_hecke_table`, `B3 … B29`, `ThesisCh5.HeckeTable.tower_walks` | joined |
| 126 | — | `golden_hecke_table` | joined (correction) |
| 131 | — | `RH.FltInputs.ramanujan_every_level` | joined |
| 132 | `MatterBridgeHecke` (integers) | — | missing |
| 2, 3 (01-01) | `G2AsOctonionAutomorphism` (sage) | searched: no `Der 𝕆` in the tree; `RH.LisiTriality.adQ_mul` (an order-3 automorphism) | new (`DerOct`) + joined |
| 17 (01-01) | — | `RH.SorryFill.sum_ssHeckeMatrixC_one_col`, `RH.BrandtCommute.B_col` | joined |
| 24 (01-01) | — | `RH.ColourTime.tri_lift`, `tri_time`, `RH.LisiTriality.adQ_mul` | joined |
| 72–85 (01-01) | `RootSectorDecomposition.*` (sage) | Dec30 `Roots` sets, `e8RootsDbl` | new counts on the tree's set |
| 107 (01-01) | — | Mathlib `ModularForm.levelOne_odd_weight_eq_zero` | joined |
| 124, 128 (01-01) | — | ch. 4 `CharPoly` method, `HeckeLadder.B3, B5, B7`, `golden_hecke_table` | new certificates |
