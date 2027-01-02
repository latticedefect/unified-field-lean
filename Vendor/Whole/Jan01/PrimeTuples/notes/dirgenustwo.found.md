# DirGenusTwo (part C2b): found-table, 2027-01-01

Target: `RH.PrimeTuples.dir_genus_le_two` (`ringChar k = 2`): `2 g(M) ≤ 2 m² n² [M : K(t)]`, `M = dirCover k g v`.
Whole-disk search (`lean_tree_search`, `lean_local_search`) for: wild ramification, different exponent, Riemann–Hurwitz (every form),
`LocalHurwitzExponent`, `ordDiff`, `ord_differentialCoeff_D`, `sum_ordDiff`, `Derivation.map_aeval`, the ord API of places.

| need | found (name) | where |
|---|---|---|
| tame Riemann–Hurwitz over the line | `RH.PrimeTuples.LineCover.riemannHurwitz_line` (needs `(e_W : M) ≠ 0`: fails in char 2) | `Vendor/Whole/Jan01/PrimeTuples/LineCover.lean` |
| Riemann–Roch package for `M` (curve, canonical divisor, `DCoordGenerates`, `deg K = 2g − 2`, `genus = genusFF`, local unit regularity, a place exists) | `LineCover.exists_separating`, `isCurveOver_pkg`, `essFiniteType_pkg`, `hasCanonicalDivisor_pkg`, `dCoordGenerates_pkg`, `degree_canonical_pkg`, `genus_eq_genusFF_pkg`, `localUnitDerivativeRegular_pkg`, `stichtenothGenusExists_pkg` | same file |
| Riemann–Hurwitz with local exponents of the different | `LocalHurwitzExponent`, `hurwitzCanonicalDecomposition_of_localHurwitzExponent(_of_isCurveOver)`, `degree_eq_of_hurwitzCanonicalDecomposition`; the tame exponent `e − 1` from `ordDifferential_kaehlerMap_eq` + `ord_differentialCoeff_D_of_ord_eq` | `Vendor/FLT/P2M/Sol/S_AlgebraicCurve_map_ne_zero_of_tame.lean` (copy in `S_AlgebraicCurve_two_mul_genus_sub_two_eq_of_degree_canonical.lean`) |
| **the local computation that survives wildness**: `ord_W f = 1 ⇒ dω/dπ_W` of `D f` nonzero of order `0` (any characteristic, from local unit regularity) | `P2MW.S_AlgebraicCurve_map_ne_zero_of_tame.AlgebraicCurve.ord_differentialCoeff_D_of_ord_eq` (with `n = 1`, `(1 : M) ≠ 0`) | Sol above, line 993 |
| `2g − 2 = Σ_P ord_P(dx)` (degree of the divisor of one differential `dx`) | `ModularCurve.RiemannHurwitzCount.exists_sum_ordDiff_D_eq` (char 0 there; the same identity here from `canonicalDivisorOf_apply` and `degree_canonical_pkg`) | `Vendor/FLT/P2M/Sol/S_ModularCurve_two_mul_genusFF_add_card_fibres_le_finrank_add_two_of_gamma1_le.lean` |
| lower bounds only (wrong direction for a genus bound) | `sum_ordDiff_D_le_two_mul_genusFF_of_isSeparable`, `Place.sub_one_add_pow_sub_one_le_ordDiff_D_of_isGalois` (Hilbert), `ord_sub_one_le_ordDiff_D_of_perfectField` | `Vendor/FLT/Theorems/` |
| char-0 forms (not usable, `CharZero`) | `Place.ordDiff_D_eq_ord_sub_one`, `ordDiff_eq_ordDifferential`, `D_ne_zero_of_ord_ne_zero` | `Vendor/FLT/Theorems/` |
| differential coefficient, linear; `ordDifferential`; canonical divisor | `Place.differentialCoeff_smul_dCoord`, `differentialCoeff_smul`, `differentialCoeff_unique`, `dCoord_ne_zero`, `ordDifferential`, `canonicalDivisorOf_apply` | `Vendor/P2M/Definitions/Def_ModularCurve_CanonicalDivisor.lean`, `Def_AlgebraicCurve_CanonicalDivisor.lean` |
| chain rule for a polynomial | Mathlib `Derivation.map_aeval` (`D (aeval x P) = aeval x P' • D x`), `Derivation.leibniz` | Mathlib `RingTheory/Derivation/Basic.lean` |
| ord API | `Place.ord_mul`, `ord_inv`, `ord_coe_unit`, `ord_restrict`, `Place.ord_algebraMap` (constants), `Place.min_ord_le_ord_add`, `Place.ord_add_eq_of_lt`, `Place.mem_maximalIdeal_iff_ord_pos`, `P2M.Dup…Place.mem_iff_ord_nonneg` | `Vendor/FLT/Definitions/Def_AlgebraicCurve_DivisorClassGroup.lean`, `Def_AlgebraicCurve_PlacesOverDVR.lean`, `Vendor/FLT/Theorems/` |
| the line's places | `eq_placeOfPoint_or_eq_placeInfty`, `ord_placeInfty_X` (`= −1`), `ord_placeOfPoint_algebraMap` (root multiplicity) | `Vendor/FLT/Theorems/Thm_AlgebraicCurve_RationalFunctionField_*` |
| fibre count `Σ_{W|P} e_W f_W = N` | `Place.sum_ramificationIndex_mul_inertiaDeg`, `LineCover.inertiaDeg_eq_one_of_deg_eq_one` | FLT Thm; LineCover |
| stabilizer order `= e_W`; `e_W ≤ 2` (char-free) | `LineCover.card_stabilizer_eq`; `DirGenus.card_stabilizer_le_two` | LineCover; `DirGenus.lean` |
| block action, residues kept | `DirMonodromy.blockHom`, `blockHom_spec`, `dir_root_mem`, `finLift`, `map_residue_finLift`, `GenusBound.apply_mem_and_residue_eq`, `GenusBound.residue_X_of_restrict_eq`; `DirGenus.residues_of_restrict_eq` (its proof, with the residue relation kept), `DirGenus.eq_one_of_blockHom_eq_one` | `DirMonodromy.lean`, `GenusBound.lean`, `DirGenus.lean` |
| unramified at `∞` and at separable points; bad set | `DirInfinity.dir_stabilizer_infty`, `DirGenus.ramificationIndex_eq_one_of_forall`, `ramificationIndex_eq_one_of_separable`, `dirBadSet`, `mem_dirBadSet_of_not_separable`, `card_dirBadSet_le`, `natDegree_W_le` | `DirInfinity.lean`, `DirGenus.lean` |
| `W = g'v − gv' ≠ 0` in every characteristic; roots; transcendence of `t` | `DirLift.W_ne_zero`, `dir_exists_roots`, `dirFactor_eq`; `LineCover.transcendental_image_X`; `FrobeniusLift.not_isCoprime_of_common_root` | `DirLift.lean`, LineCover, `FrobeniusLift.lean` |

Not in the tree: an upper bound for a wild different exponent, or Riemann–Hurwitz without tameness over `K(t)`. Built here from
the rows above: `2g − 2 = Σ_W ord_W(dt)` (the divisor of `dt` on `M`); `ord_W(dt) = −2` over `∞`, `0` at unramified finite `W`;
at a ramified `W` over `c₀` with a transposition moving `ρ` in block `i`, residue `β`: `ord_W(ρ − β) = 1` (from
`ord_W(gᵢ + c₀v)(ρ) = mult_β · ord_W(ρ − β) = ord_W(t − c₀) = e_W ≤ 2`, `mult_β ≥ 2`), so by the chain rule
`v(ρ)² dt = −Wᵢ(ρ) dρ` and `ord_W(dt) = ord_W Wᵢ(ρ) = mult_β Wᵢ ≤ 2n − 2 = (n − 1) e_W`.
