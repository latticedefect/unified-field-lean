# Thesis chapter 6 (September text, `df9e46f0c`) into Lean: every exact statement and derivation, section by section

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹ (a prediction). "Speculative" stays only on readings as physics beyond that chain (the [out] rows, the primon-gas naming). Tom, 2026-12-31: "can you launch an agent to do the same thing with chatper 6 3 months ago please"; "why are we doing certs vs. joining in lean".
Source: `docs/thesis_ch6_alpha_september_2026-09-25.md` (`thesis_final/06_alpha/chapter.md` at `new-physics@df9e46f0c`, 1,796 lines, read whole; private, in `.git/info/exclude`).
Tom's Lean for it: `intake/raw/thesis_lean_framework/Framework/Alpha/` (10 files, 1,434 lines) and `Framework/Brandt/{BrandtMatrix167, WalkCountVector, WalkCountsToDeterminant}`.
The tree already holds the chapter's core, written fresh on 12-14: `Vendor/Whole/Dec14/AlphaDigits/AlphaDigits.lean` (`RH.AlphaDigits`, 72 theorems, standard axioms, built), on `Dec14/GapSurvival` (`spec167`, `alphaMap`), with `Dec26/LightCoupling` (`RH.DressedLight`, `RH.OneUnit`) and `Dec29/LightMass` (`RH.LightMass`).

Marks: **[done]** built in `Vendor/Whole/Dec31/ThesisCh6/` with standard axioms (12-31, joins record §674) · **[L]** an exact statement to prove · **[D]** a derivation to prove · **[out]** identification, numerical only, or withdrawn by the chapter itself, so no Lean.
After each item: **tree:** the built Lean that proves it (joined), or **missing**.

### Found-table, evening pass 12-31 (the open items: searched by concept over `Vendor/`, `Ports/`, Mathlib, `search_tree.sh`)

| item | what it needs | the tree / Mathlib has | verdict |
|---|---|---|---|
| 118 | `SL₂(ℤ)^ab ≅ ℤ/12`, `T ↦ 1`, `S ↦ 9` | Mathlib `SpecialLinearGroup.SL2Z_generators` (`closure {S, T} = ⊤`), `Abelianization`; tree `Characters.corner_images` (relations only). No abelianization of SL₂(ℤ) anywhere (`Vendor/Oct31/Dickson` uses `Abelianization` for another group) | fresh: generation + relations give `≤ 12`, the η² character gives `≥ 12` |
| 119 | `η²(τ+1) = ζ₁₂η²`, `η²(−1/τ) = −iτη²` | Mathlib `ModularForm.eta_comp_eq_csqrt_I_inv` (η(−1/z) = (√i)⁻¹√z η(z)), `eta`, `eta_ne_zero`; tree `Dec29/EraKnot/LogDelta.delta_S` (Δ only); `Dec14/LeechLattice/SP/ModularForms/Eta` (no law) | join Mathlib's S-law by name; T-law fresh (one line on `eta`) |
| 120, 138 | the six DFT rows of `A` are rows `m ∈ {0,3,4,6,8,9}` of `ρ(S)`; `ρ(S)² = 12·(m ↦ −m)`, `ρ(S)⁴ = 144` | `Characters.mod3_is_character_sum` (the colour rows); Mathlib `geom_sum_eq`, `IsPrimitiveRoot` | fresh (finite Fourier on `ZMod 12`) |
| 139, 140 | `(ℤ/12, x²/24) = disc A₃ ⊕ disc A₂(−1)`, Gauss sum `√12·e(1/8)`; `q′ = x(x+12)/24`, signature 5 | no discriminant forms in the tree (grep `discForm`, `Weil representation`: none); A₃ Gram matrix nowhere as a discriminant form | fresh (Gram inverses, q-tables, Gauss sum via `ζ₂₄`) |
| 131 | `ρ(S)v_η = e(−1/8)v_η`, `ρ(T)v_η = e(1/24)v_η`, `v_η = (12/n)`; split 6 + 3 + 2 + 1 | none | fresh (the η line and the four eigenspace dimensions; irreducibility stays open) |
| 94 | `det A = −2304/3` from the remainder map, resultants `16, 4, 9, 4, 1, 1` | Mathlib `Polynomial.resultant`, `resultant_mul_left/right`, `resultant_X_sub_C_left`; tree `AlphaDigits.det_cornerA` (LU) | fresh: remainder matrix, resultants by Mathlib's lemmas, `A = T·Rem` |
| 75 | δ ≠ q·(sector occupation) | `Degree16.geometry_degree` (degree 16 at δ = 0), `Algebraic.alpha_is_root`, `Sectors.golden_closed` | join: at the geometry point from `geometry_degree`; at β* the photon sector from the rational root theorem (Mathlib `den_dvd_of_is_root`) and the 10⁻²¹ window |
| 64, 126, 127 | Satake cosines; `cot(7π/12)`; `ℚ(√3)`, unit `2 + √3` | `PhiIdentities.i126` (odds), `Dec29/DimensionVelocity/Rungs.doppler_four` (2 + √3 as a unit); Mathlib `Pell.IsFundamental` | join + short fresh |
| 37 | Ollivier quantum `1/(q+1)` | `PhiIdentities.i97` (the cost); Ollivier κ in `Dec29/RicciMirror` is per-edge numerics | open (see item) |
| 123, 135, 136 | alternative-row det 216; `Pf(A_skew) = −621/16`; mod-n family | none (Mathlib has no Pfaffian) | fresh: a Pfaffian by expansion, LU determinants |
| 96, 99, 100, 106 | slot placements, the fold/Coxeter energies | `DigitStructure.balanced_iff`, `norm_kernel`, `Digits.corner_kernel`, the tree's `coxE8`/`goldE8` | 96 fresh; 99, 100, 106 done in `ThesisCh6/GoldenEnergies.lean` (01-01) |

## §6.0 The question

1. [L] The α map β ↦ 137 + Tr[B(βI − B)⁻¹] + δ, B = B₂(167), δ = Σ c_k/240^k: the chapter's one object (eq. alpha-three-terms). **tree:** `RH.AlphaDigits.alphaFull`, `alphaFull_eq_trace`.
2. [out] "α⁻¹ emerges", "coincidence is excluded at 15 digits": withdrawn by the chapter's own §6.4.4–6.4.5 (the fit target is CODATA 2018; the digit prescription is calibrated).

## §6.1.1 The Banach fixed point

3. [done: `RH.Thesis.Framework.Alpha.fIter_mapsTo`, `gIcc_contracting`, `alpha_iteration_has_fixedPoint`, `alpha_fixedPoint_unique` (his proof), `alpha_full_fixedPoint`] [L] Photon-sector reduction f(β) = 137 + 3/(β − 3) maps [135, 138] into itself, is Lipschitz with K = 3/132² = 1/5808, and has a unique fixed point (Mathlib `ContractingWith`). Used: existence and uniqueness of α⁻¹. **tree:** the full map supersedes it (items 4, 6); Tom's own proof is standard (no `sage`, no `native_decide`): port under his name.
4. [L] The full 15-pole map is a contraction on [135, 138] (chapter: |f′(β*)| = 2.52 × 10⁻⁴, Sage). **tree:** `alphaFull_maps`, `alphaFull_lipschitz`, `RH.GapSurvival.contraction167_le` (K ≤ 5/1936).
5. [L] Every cuspidal eigenvalue of B₂(167) has |λ| ≤ 2√2 (Deligne); the photon λ = 3 is the top pole. **tree:** `RH.GapSurvival.ramanujan_two`, `RH.Thesis.Ramanujan167.brandt167_ramanujan_vendored`, `RH.LightMass.mass_modes`, `RH.GapSurvival.abs_spec167_le`.
6. [done (wire): `ThesisCh6.Wires.fixed_point`] [L] Existence and uniqueness of the fixed point of the full map. **tree:** `RH.AlphaDigits.fixed_unique` (unique on all of β > 3, from `resolvent_strictAnti`), stronger than the chapter's [135, 138].
7. [done (wire): `ThesisCh6.Wires.fixed_point`] [L] **The value.** The chapter: "Lean certifies *that* the fixed point exists, Sage certifies *what* the digits are". **tree:** `alpha_fixed_point`, `alpha_theorem`: 137.035999083999997850019 < α⁻¹ < 137.035999083999997850020, kernel-checked, width 10⁻²¹. The chapter's split is closed: the digits are a theorem.
8. [done: `ThesisCh6.Open.iterate_error` (with the tree's K = 5/1936)] [D] Convergence speed: from β₀ = 137, |β_n − β*| ≤ 0.036·Kⁿ, so three steps give ~5.7 × 10⁻¹³ (15 significant figures). **missing** (Mathlib `ContractingWith.apriori_dist_iterate_fixedPoint_le` on `alphaFull`).
9. [done: `Alpha.Ch6.lipschitz_denom`, `lipschitz_denom_interval`] [D] The "attractor reading" 132² = (Z_A β₀)² = (12·11)². Content: 132 = 135 − 3, the left end of the chosen interval minus the photon pole; K = 3/(β − 3)² at β = 135. Arithmetic in Tom's `Chapter6.lipschitz_denom`, `contraction_rate`; the reading is [out].

## §6.1.3 The Banach equation is the lepton equation; s, the depth

10. [done (wire): `ThesisCh6.Wires3.steps_shares`] [L] Tr[B(βI − B)⁻¹] = Z₁₆₇(β) − H with Z_p(x) = Tr[x(xI − B)⁻¹], H = 15: α⁻¹ = b + δ + c[Z₁₆₇(β) − H], b = 137, c = 1. Used: α and the leptons are one equation. **tree:** `RH.OneUnit.steps_eq_shares` (steps β = βΣ1/(β − λ) − 15).
11. [done (wire): `ThesisCh6.Wires3.temperature`] [L] The temperature coordinate x = 2^s + 2^{1−s}; the photon x = 3 at s = 1; the domain s > 1. **tree:** `RH.GapSurvival.spectral_rapidity`, `alpha_domain_spectral`. The s-values (7.098257450380834 for α⁻¹, muon, tau) are [out] (numbers).
12. [L] Hartnoll–Yang occupation: with t = 2^{−s}, x = (1 + 2t²)/t, D_a = 1 − λ_a t + 2t², N_a = (λ_a t − 4t²)/D_a, per mode [N_a + 4t²/(1 + 2t²)]·(1 + 2t²)/(1 − 2t²) = λ_a/(x − λ_a); summed, Z₁₆₇ − H = (Σ N_a + 4Ht²/(1 + 2t²))/((1 − 2t²)/(1 + 2t²)). Checked by hand here: the per-mode identity holds. **missing** (field_simp lemma).
13. [done (wire): `ThesisCh5.Wires.gap_floor`] [L] The Eisenstein pole is the non-tempered mode: cosh(½ log 2) = 3/(2√2), i.e. arccos(3/(2√2)) = i log √2, chemical potentials (log 2, 0). **tree:** `RH.GapSurvival.floor_two` (1 − 1/cosh η₂ = 1 − 2√2/3, η_q = ½ log q).
14. [done (wire): `ThesisCh5.Wires.cusp_ihara_circle`] [L] Every cuspidal pole s_a = ½ + iθ_a/log 2 lies on the critical line ⇔ |λ_a| ≤ 2√2. **tree:** `RH.Thesis.Ramanujan167.ihara_root_on_circle_vendored`, `brandt167_ihara_rh_vendored`.
15. [done: `ThesisCh6.Open.geometry_fixed_point` (137.0318670267255 < β_geo < 137.0318670267256)] [L] The geometry-only fixed point (δ = 0): 137.031867026725520. **missing** (the window by `AlphaDigits`' `walkTrunc` method with δ = 0; `RH.DressedLight.every_coupling` gives existence and uniqueness).
16. [out] "temperature" is Hartnoll–Yang's word; s is the depth in bits, the cell has T_H = 0.

## §6.2.1 The backbone 137 = N_B6 − b

17. [done (wire): `ThesisCh6.Wires.cavity`] [L] 144 − 7 = 137. **tree:** `RH.AlphaDigits.backbone`, `RH.Thesis.Framework.Brandt.alpha_leading_is_nb6_minus_b`. Tom: `CavityBackbone.cavity_backbone` (`by sage`), `Chapter6.backbone_137` (`native_decide`).
18. [done (wire): `ThesisCh6.Wires.cavity`] [L] N_B6 = Tr p₆(B) = σ₆ − 10σ₄ + 24σ₂ − 8·15 = 1844 − 2780 + 1200 − 120 = 144 on the explicit matrix. **tree:** `RH.Thesis.Framework.Brandt.nb6_is_144` (Tom's `Brandt/BrandtMatrix167.nb6_is_144`, ported under his name, `decide +kernel`), `RH.AlphaDigits.NB6_eq`.
19. [done (wire): `ThesisCh6.Wires3.cavity_hecke`] [L] The recursion p₀ = I, p₁ = B, p_k = Bp_{k−1} − 2p_{k−2}, p₆ = B⁶ − 10B⁴ + 24B² − 8I. These p_k are the Hecke operators T_{2^k} (p₆ = T₆₄), not the non-backtracking walk matrices (those have A₂ = B² − 3I); the tree reads N_B6 as Tr T₆₄. **tree:** `RH.AlphaDigits.NB6` (`heckeMat 2 B167 6`), `trace_p6_two`.
20. [done: `RH.Thesis.Framework.Brandt.WalkCounts.nbVector_from_traces`] [L] The vector N_B = Tr p_k = [4, 20, 18, 38, 60, 144], k = 1…6 (checked here: 50 − 30 = 20, 34 − 16 = 18, 278 − 300 + 60 = 38). Used again in §6.8.2 (20 gauge kinetic, 18 cubic, 38 plaquette). **missing** for k ≤ 5 (one `decide` from `sigma_values`). Tom: `WalkCountVector` (`by sage`).
21. [done (wire): `ThesisCh6.Wires2.golden_b`] [L] b = |r² − 4q| = |(−1)² − 8| = 7 with r = −1 the trace of B on the golden plane. **tree:** `RH.AlphaDigits.rGolden_eq`, `bFrust_eq` (on the integer invariant plane `goldenV`, `golden_invariant`). Tom: `Chapter6.hashimoto_discriminant`, `b_positive` (`native_decide`).
22. [out] b = 7 is also the Fano line count, the 16D spin count 4·2 − 1, an E₈ exponent, the five-fold mode.

## §6.2.2 The 8D-minus-16D reading

23. [done (wire): `ThesisCh6.Wires.cavity`] [L] Z_A² = N_B6 = 144. **tree:** `RH.AlphaDigits.ZA_sq`. The reading "8D EM cavity" is [out].
24. [out] The five readings of 144 (Brandt, cuboctahedron kissing², M₄(E₈), Bannai–Sloane, Elser–Sloane central shell) and "forces p = 167"; the Elser–Sloane 144 is ch4 item 65.
25. [out] Leak rate: 137 of the 144 close coherently, 7 are stuck in the Fano frustration; "Fano is the resolved photon".
26. [out] Inter-rung reading (4·3)² − 7 and the AHH Gaussian e^{−x²/Z_A} removing the b modes (the binomial itself is ch4 item 4).
27. [done (wire): `ThesisCh6.Wires3.e8_fourth`] [L] The E₈ fourth moment: Σ_β (α·β)⁴ = 144 for every root α, with no Brandt input. **tree:** `RH.ThesisCh8.fourth_moment`, `moments_along_a_root` (`Dec30/ThesisCh8/Roots`).
28. [out] "144 forced two independent ways": two computations with one value; no map between them is claimed. The CM-trace route (receipt 23) is not in the chapter.
29. [out] Connes spectral action: N_B_{2n} as discrete Seeley–de Witt a_{2n}, 11/30 R*R*.

## §6.2.2b Weyl–Ricci at the EM scale

30. [done (wire): `ThesisCh6.Wires2.weyl_ricci`] [L] R(q) = (q² − 3q + 1) + Norm(a_q(f)): R(2) = −2, R(3) = 0, R(5) = 12, R(7) = 34. **tree:** `RH.ThesisCh4.HeckeLadder.weyl_ricci_table`, `ricci_seven_sigma3`.
31. [done (wire): `ThesisCh6.Wires3.golden_identities`] [L] The Weyl part is T² + T − 1 at T = q − 2. **tree:** `RH.ThesisCh4.Substrate.norm_q_sub_phi_sq`.
32. [done (wire): `ThesisCh6.Wires2.weyl_ricci`] [L] a₁₁ = 0 for the golden form: a second Ricci-flat point. **tree:** `RH.ThesisCh4.HeckeLadder.golden_hecke_table`.
33. [done: `ThesisCh6.Open.ricci_sum`] [L] The Ricci parts at q = 2, 3, 5, 7 sum to σ₁ = 4 (−1 − 1 + 1 + 5). **missing** (one line on `golden_hecke_table`).
34. [L] Weyl part > 90% of R(q) for 5 ≤ q ≤ 47. **missing** (needs a_q for q ≤ 47; the tree has `brandt167q5 … q97` and the golden table).
35. [out] EM "exact balance", YM Ricci-flat, gravity 85% conformal, R(7) = σ₃ gives the proton, R(5) = Z_A.

## §6.2.2c α⁻¹ as inter-dimensional orbit subtraction

36. [out] The candidate photon/ISCO labels (S_d + 1)², (2S_d + 1)² and α⁻¹ = (S₂₄ + 1)² − (2S₈ + 1): the chapter marks it open; OB-02/OB-03 refute the orbit squares (ch4 [out]).
37. [L] 1/(q + 1) is the photon's cost per flip at the Hecke place q and the Ollivier curvature quantum of a (q + 1)-regular graph: 1/4, 1/8, 1/12 at q = 3, 7, 11. **tree:** `RH.ThesisCh4.Phi.i97` (u = 1/(q + 1) at s = 1); the curvature quantum is ch4 item 98, **missing**.

## §6.2.2d b = 7 as angular gap

38. [done (wire): `ThesisCh6.Wires3.golden_identities`] [L] tan²θ_W − tan²θ_magic = φ² − 2 = 1/φ. **tree:** `RH.ThesisCh4.Substrate.wick_magic_gap`.
39. [done (wire): `ThesisCh6.Wires3.golden_identities`] [L] cos²θ_magic = 1/3, cos²θ_W = (3 − φ)/5. **tree:** `RH.ThesisCh4.Phi.i110'`.
40. [done (wire): `ThesisCh6.Wires3.golden_identities`] [L] 1/φ + 1/φ² = 1: the golden fold divides the unit Hecke step 2 → 3. **tree:** `RH.ThesisCh4.Substrate.golden_partition`.
41. [out] The 1/φ gap "rounds to b = 7 via Hashimoto"; the fold as the confinement transition. The gap 1/φ and |Δ| = 7 are separate evaluations; no map between them is stated.

## §6.2.3 The Hashimoto discriminant

42. [done (wire): `ThesisCh6.Wires2.golden_b`] [L] The orbit-a eigenvalues are (−1 ± √5)/2 = 1/φ, −φ, trace −1. **tree:** `RH.AlphaDigits.golden_poly`, `rGolden_eq`; `RH.ThesisCh4.CharPoly.charpoly_roots`.
43. [done (wire): `ThesisCh5.Wires.cusp_ihara_circle`] [L] The Hashimoto/Ihara lift μ² − λμ + q = 0 of each adjacency eigenvalue. **tree:** `RH.Thesis.Ramanujan167.ihara_root_on_circle_vendored` (in u = 1/μ: 2u² − λu + 1 = 0).
44. [done (wire): `ThesisCh5.Wires.cusp_gap`, `cusp_ihara_circle`] [D] Deligne ⇒ λ² − 8 ≤ 0 for every cuspidal λ, so the Hashimoto pairs are complex; the chapter's "Δ < 0 forced" for b uses the sector trace −1, i.e. the polynomial X² + X + 2 (item 47). **tree:** item 5.
45. [done: `ThesisCh6.Open.hashimoto_golden`] [L] μ± = (−1 ± i√7)/2, |μ±|² = 2 = q. **missing** (one line).
46. [done: `ThesisCh6.Open.delta_pm` (with the Δ₋ correction)] [L] Δ± = λ±² − 8 on λ = 1/φ, −φ: Δ₊ + Δ₋ = −13, Δ₊Δ₋ = 41 = 16 + 25. Correction: the chapter's closed form for Δ₋, "−(3 − √5)/2 − 3", should read −(3 − √5)/2 − 5 (= −5.382…); its decimals are right. The same 41 is Σ over the 14 cusp eigenvalues of λ² (`RH.LightMass.mass_traces`) and Tr(3I − B) (ch4 item 87): three objects, one value. **missing**.
47. [done: `ThesisCh6.Open.golden_frobenius`] [L] b = 7 = |disc(X² + X + 2)|, the golden pair's Frobenius polynomial, whose roots are the norm-2 elements of ℤ[(1 + √−7)/2], the two T₂ loops at the D = −7 cell 12 (§6.6.5, receipt 87; ch4 item 19). **tree:** the loops, `SupersingularJ.jss_cm`, `CMCorners` (ch4 item 18); the norm-2 count **missing**.
48. [done: `ThesisCh6.Open.forty_one`] [L] 41 is the smallest prime ≡ 1 mod 8 that splits in ℚ(√5) (17 is inert). **missing** (decide); its "structural" reading [out].
49. [out] −13 = −N₊, the Atkin–Lehner +1 count (N₊ = 13 is `RH.ThesisCh4.Spectrum167.fricke_plus`); the equality of the two values is numerology.
50. [out] "graph-RH forces α⁻¹ < 144".
51. [done: `RH.ThesisCh6.Sectors.cavity_by_sector`, `photon_is_sigma64`, `golden_p6`, `roots_eq_spec`] [D] **The sector split of the cavity (found here).** On the golden roots p₆(λ) = 1 − 2λ (from λ² = 1 − λ: λ⁴ = 2 − 3λ, λ⁶ = 5 − 8λ), so the golden pair contributes 4; the photon contributes p₆(3) = 127 = σ₁(64), the Eisenstein eigenvalue of T₆₄; the twelve orbit-b modes contribute 13. So 144 = Tr T₆₄ = 127 + 4 + 13: Eisenstein σ₁(2⁶) plus Σ a₆₄ over the two newforms. This is what "one polynomial, two evaluations" can mean exactly. **missing** (on `charpoly_roots` and the photon/golden eigenvectors).

## §6.2.4 Tier discipline

52. [out] The tier list; "the matrix-level port is closed" is item 18.

## §6.3.1 The closed-walk series

53. [done (wire): `ThesisCh6.Wires.resolvent_walks`] [L] Tr[B(βI − B)⁻¹] = Σ_{k≥1} σ_k/β^k, convergent for β > 3. **tree:** `RH.AlphaDigits.resolvent_hasSum`.
54. [done (wire): `ThesisCh6.Wires.steps_mean`] [L] = βP′(β)/P(β) − 15, P = charpoly B₂(167): the log-derivative. **tree:** `RH.DressedLight.steps_is_mean`, `log_gas` (as d/dβ log det(I − B/β)⁻¹); the `Matrix.charpoly` form **missing** (short, from `charpoly_roots`).
55. [done (wire): `ThesisCh6.Wires2.walk_counts`] [L] σ_k = 4, 50, 34, 278, 284, 1844, … for k ≤ 16 on the explicit matrix. **tree:** `RH.AlphaDigits.sigma_values`; `RH.Thesis.Framework.Brandt.b167_trace … b167_six_trace` (Tom's names, `decide +kernel`).
56. [out] The resolvent as the lattice's linear response to one flip. The chapter's "the residues … are forced by det A = −768" is wrong: the residues of (βI − B)⁻¹ are B's spectral projectors and do not involve A.
57. [done (wire): `ThesisCh6.Wires3.newton_det`] [L] Newton (Faddeev–LeVerrier) on σ₁…σ₁₅ gives the charpoly and det B₂(167) = −27; charpoly = (T − 3)(T² + T − 1)Q_b. **tree:** `RH.ThesisCh4.CharPoly.charpoly_eq`, `charpoly_roots`, `RH.ThesisCh4.Spectrum167.det_B`; the general bridge elemList = det (Tom's `open:fl-equals-det-bridge`) is `Vendor/Nov15/NewtonBridge.elemList_getLast_vendored`, `newton_esym_vendored`.
58. [done (wire): `ThesisCh6.Wires2.levels`] [L] det B₂(349)/det B₂(197) = 48/156 = 4/13. **tree:** `RH.ThesisCh4.Signatures.dets`.

## §6.3.2 The sector decomposition

59. [done: `Sectors.resolvent_sectors`, `at_137`] [L] Photon term 3/(β − 3) (3/134 at β = 137). **tree:** `RH.LightMass.light`, `split`.
60. [done: `Sectors.golden_closed`, `at_137`] [L] Golden term Σ_{λ² + λ − 1 = 0} λ/(β − λ) = (2 − β)/(β² + β − 1) (checked here), −135/18905 at β = 137; "the arrow-of-time sector lowers α⁻¹ by 135/18905". **missing** (algebra + `charpoly_roots`). Tom: `ResolventDecomposition` (`by sage` arithmetic only).
61. [done: `Sectors.wild_logDeriv`] [L] Wild term βQ_b′(β)/Q_b(β) − 12. **missing** (on `CharPoly.qb`).
62. [done: `Sectors.resolvent_137` (0.03187506 < R(137) < 0.03187507)] [L] The three sectors sum to 0.0318751 at β = 137. **missing** (window); at the fixed point the photon/rest split is `RH.LightMass.shares` (for the δ = 1/240 variant of 12-26, not the thesis δ).
63. [done: `Sectors.golden_places`, `gp_eq`, `gm_eq`] [L] The golden row over the two real places: −φ/(β + φ) and (1/φ)/(β − 1/φ), ratio −φ²(β − 1/φ)/(β + φ) → −φ² (checked here). **missing**.
64. [done: `ThesisCh6.Quick.golden_satake`, `golden_satake_sym`] [L] cos θ₂ = a₂/(2√2) with a₂ = −φ, 1/φ (θ₂/π = 0.6938…, 0.4298… are [out]).
65. [done (wire): `ThesisCh6.Wires2.levels`] [L] The golden pair divides the charpoly at 167 and at no lepton level: remainders −93T + 59, −392T − 419, −59456T + 36688 at 197, 263, 349. **tree:** `RH.ThesisCh4.Cascade.lepton_no_golden`; the explicit remainders **missing**.

## §6.3.3 The prime flip-orbits

66. [done: `ThesisCh6.Open.prime_orbits` (ch. 5's `prime_orbits_167`)] [L] π_d = (1/d)Σ_{e|d} μ(d/e)σ_e = 4, 23, 10, 57, 56, 294, 348, 1633 (checked here to d = 6 from σ). **missing** (decide on `sigma_values`).
67. [L] Bowen–Lanford regrouping Σ_k σ_k/β^k = Σ_d dπ_d/(β^d − 1): the resolvent is the Bose occupation of the prime flip-orbit gas at fugacity 1/β. **missing** (general rearrangement lemma).
68. [out] The shares 92.27% (loops), 7.69% (two-cycles); "α is the off-resonance flip rate".

## §6.3.4 Geometry alone

69. [done: `Sectors.resolvent_137`] [L] 137 + R(137) = 137.0318751. **missing** (window); see item 15 for the fixed point at δ = 0.

## §6.4.1 The base-240 expansion

70. [done (wire): `ThesisCh6.Wires.digit_system`] [L] δ = g(1/240) = 22747610304954587/5503765708800000000, 0 < δ < 1/200. **tree:** `RH.AlphaDigits.delta_eq`, `delta_eq_gval`, `delta_pos`, `delta_lt`.
71. [out] "Why base 240", the 1/N_roots suppression.
72. [done (wire): `ThesisCh6.Wires.action_minimum`] [L] The action A(ν) = e^ν − (137 + δ)ν − log det(I − e^{−ν}B) = −[−z + log det(zI − B) + (122 + δ) log z], z = e^ν; A′(ν) = 0 is the Banach equation. **tree:** `RH.DressedLight.steps_is_mean`, `RH.OneUnit.coupling_is_minimum` (the fixed point minimises the free energy, bare ≥ 15); this exact A(ν) **missing**.
73. [done (wire): `ThesisCh6.Wires.digit_system`] [L] 122 = g(−1) = σ₁σ₃ + 1 − H = 137 − H. **tree:** `RH.AlphaDigits.rhs_slots`. Tom: `Chapter6.saddle_shift` (`native_decide`), `DetAForced.rhs_gm1` (`by sage`).
74. [out] δ as a chemical-potential shift; A″(ν*) = 137.0706 (number).
75. [done: `ThesisCh6.Occupation.delta_not_occupation` (at the geometry fixed point, all four sectors, from `Degree16.geometry_degree`); at α⁻¹ itself `delta_not_occupation_alpha`, `alpha_irrational` (photon and total sectors; golden and wild at α⁻¹ need deg α⁻¹ > 4, open)] [L] δ is not q·(sector occupation) for any q ∈ ℚ: δ is rational, each occupation generates ℚ(β*) of degree 16. **missing** (rests on item 110).
76. [out] The `algdep`/`lindep` negatives.

## §6.4.2 The constraint system

77. [done (wire): `ThesisCh6.Wires.digit_system`] [L] The 8 × 8 matrix A: rows g(1), g(−1), g′(1), g′(−1), Re g(i), Im g(i), mod-3₁, mod-3₂ of g(z) = Σ c_k z^k. **tree:** `RH.AlphaDigits.corner`, `cornerA`, `cornerA_eq`, `cornerA_mulVec` (in ℤ[i]). Tom: `DetAForcedMatrix.constraintA` (same rows, same order).
78. [done (wire): `ThesisCh6.Wires.digit_system`] [L] det A = −768. **tree:** `RH.AlphaDigits.det_cornerA` (LU certificate). Tom: `ConstraintDetBreached.det_constraintA_breached` (LU, `native_decide`).
79. [done (wire): `ThesisCh6.Wires.digit_system`] [L] 768 = 48·16 = 3·2⁸. **tree:** `det_cornerA` (−n_c·2⁸ = −48σ₁²). Tom: `DetAForced.detA_factorization`, `detA_factorization_color_rank` (`by sage`), `Chapter6.det_A_factorization_1/2/3` (`native_decide`). "|2O| = 48" is [out].
80. [done (wire): `ThesisCh6.Wires.digit_system`] [L] rhs = (2^S, σ₁σ₃ + 1 − H, n_c^S, −S^{σ₁}, −(Z_A² + 1), −n_c b², σ₁b, −S³) = (32, 122, 243, −625, −145, −147, 28, −125). **tree:** `rhs_eq`, `rhs_slots`. Tom: `DetAForced.rhs_g1 … rhs_mod3b` (`by sage`), `CapstoneRHS.alpha_rhs_*`.
81. [done (wire): `ThesisCh6.Wires.digit_system`] [L] A·c = rhs for c = (1, −2, 16, −8, −97, 113, 35, −26). **tree:** `digits_solve`. Tom: `DetAForcedMatrix.alpha_digits_forced` (`native_decide`).
82. [done (wire): `ThesisCh6.Wires.digit_system`] [L] c is the unique solution over ℤ and ℚ; 768·A⁻¹ is an integer matrix. **tree:** `digits_unique_int`, `digits_unique_rat`, `digits_existsUnique`, `leftInv_mul`. Tom: `alpha_digits_unique`, `constraintA_left_inverse` (`native_decide`).
83. [done (wire): `ThesisCh6.Wires.digit_system`] [L] Parity sums 77 and −45, = (g(1) ± g(−1))/2, and 15 + 77 + 45 = 137. **tree:** `RH.AlphaDigits.digit_sums`. Tom: `ConstraintMatrixStructure.ck_parity_sums` (`decide`, standard), `Chapter6.even_parity_sum`, `odd_parity_sum`, `backbone_from_parity_sums` (`native_decide`), `DetAForced.digit_parity_sum` (`by sage`).
84. [out] The representation reading 77 = dim G₂^{[3,0]}, 45 = 52 − 14 + 7, 248 = (52, 1) + (1, 14) + (26, 7): the chapter itself says it is not independent of g(±1).
85. [out] The three sectors gauge/matter/photon and the {2, 3, 5} degrees; the four Fano sectors (`CapstoneRHS`).
86. [done (wire): `ThesisCh6.Wires2.three_four_five`] [L] (3, 4, 5) is the unique primitive triple with area/perimeter = 1/2, and 3⁵ = 243, 5⁴ = 625. **tree:** `RH.ThesisCh4.Cascade.three_four_five`. Tom: `Chapter6.pythagorean_triple`, `pythagorean_selfexp_*` (`native_decide`), `ConstraintMatrixStructure.pythagorean_dos` (`decide`).
87. [out] The rules R1–R3: the chapter's audit says R2 sets g(1) = 2⁵ before checking it and R3 restates it. Withdrawn.
88. [done (wire): `ThesisCh6.Wires2.route_two`] [L] Route 2: c = (σ₁^{(b)}/2, −σ₁^{(b)}, σ₁², −σ₁σ₁^{(b)}, −(σ₂ + L₈), σ₁σ₃ + 1 − 2e₁σ₁, S·b, −σ₁^{(b)}(e₁σ₁ + 1)) with σ₁^{(b)} = 2, e₁ = 3, L₈ = 47 read off the matrix. **tree:** `RH.AlphaDigits.route_two`, `sigma1b_eq`, `L8_eq`. Tom: `ConstraintMatrixStructure.ck_from_walk_polynomials` (`decide` on literals).
89. [done: `RH.ThesisCh6.Digits.corner_kernel`, `cornerA_kerVec`, `kernel_moments`] [L] Corner kernel: the integer variations keeping the six corner values are Δg = zQ(z)(a + bz), Q = (z⁴ − 1)(z² + z + 1) = Φ₁Φ₂Φ₃Φ₄, with Δg′(1) = 12(a + b), Δg′(−1) = 4(a − b) (checked here); the derivative rows close it (receipt 101 (f)). **missing**.
90. [done: `ThesisCh6.DigitStructure.balanced_iff`, `balanced_count` (7,645 by interval lengths), `sum_kernel`, `balanced_norm_24404` (the six listed), `smaller_norm`] [L] Balanced digits −120 ≤ c_k < 120 with the six corners: 7,645 solutions, all of sum 32; six of norm² 24404; (a, b) = (12, −27) has norm² 21650. **missing** (finite).
91. [done: `ThesisCh6.Open.photon_five`] [L] 3⁵ and 5⁴ are open-walk counts per start on the 3-regular Brandt graph and the 5-regular icosahedron (B⁵𝟏 = 243𝟏). **tree:** from `RH.AlphaDigits.photon_eigen`; one line **missing**.
92. [done: `Digits.c8_is_depth`] [L] c₅ = −97 and c₈ = −26 = 2n_e − 240 with n_e = 2tr(B₂(197)²) + tr B₂(197) = 107. **missing** (on the tree's certificate `c197`).
93. [done in part: `Digits.depth_closure` (the two assignments close the kernel; the det 8 and −96 left)] [L] On the corner kernel Δc₅ = a, Δc₈ = b: the two assignments close the kernel; the coefficient-row matrix has det 8, its transformation to A det −96. **missing**.
94. [done: `ThesisCh6.Resultants.det_A_from_resultants`, `det_remM` (2304), `res_values` (16, 4, 9, 4, 1, 1, by Mathlib's resultant lemmas), `det_is_resultants`, `remM_eq` (remM = T·A), `det_T` (−3), `remM_col_one/neg/i/omega`; the general CRT-determinant = Π Res theorem not proved] [L] det A = −2304/3: remainders mod (z − 1)², (z + 1)², z² + 1, z² + z + 1 give det 2304 = 16·4·9·4·1·1, the six pairwise resultants (checked here); the mod-3 conversion gives 3, the order the sign. **missing**.
95. [done: `ThesisCh6.DigitStructure.smith_form`, `integer_solution_iff`] [L] Smith form of A: diag(1, 1, 1, 1, 2, 2, 8, 24) (product 768). "16 = (tr B)² must not be called tr B² = 50". **missing** (unimodular certificate).
96. [done: `ThesisCh6.Quick.place_iff`, `place_counts` (56 = 16 + 40), `place_balanced` (5), `place_min` (24404 unique, then 29160, 30524)] [L] The 56 ordered slot placements of −97, −26: 16 inconsistent, 40 integer, 5 balanced; (5, 8) is the unique minimum of Σc_k² (24404, then 29160, 30524). **missing** (finite); as a principle [out].
97. [done (wire): `ThesisCh6.Wires3.golden_e8`] [L] M_R = √5P − φI, P = RᵀR/(5 + √5), and M_C = C⁶ + C⁻⁶ are symmetric with M² + M − I = 0. **tree:** M_C, `Dec30/TwinLink/CoxeterThirty` (goldE8), `Nov01/E8Arithmetic.goldE8_eq_vendored`; M_R **missing** (needs R, ch4 items 46, 130).
98. [done (wire): `ThesisCh6.Wires2.golden_norms`] [L] (3I − M)² = 10I − 7M, (4I + M)² = 17I + 7M, sum 27I. **tree:** `RH.ThesisCh4.Cascade.norm_sum_27`.
99. [done: `ThesisCh6.GoldenEnergies.fold_square_selects` (233722, next 313570), `cox_square_selects` (394092, next 450000), `fold_mixed_selects` (0 < t < 919/82; sharp: `fold_mixed_sharp`), `cox_mixed_selects` (every t > 0); the operators `fold_op`, `chapter_fold` (the chapter's R, M_R rational), `golden_cox` and `cox_conj_tree` (M_C·S = S·goldE8, the tree's `coxE8`); selects c* given the two depth values, without α] On the 40 slot solutions ‖(3I − M)c‖² has c* as unique minimum: 233722 (fold) and 394092 (Coxeter), next 313570, 450000; the fold's mixed energy selects c* for 0 < t < 919/82. **missing** (finite, needs R, C).
100. [done: `ThesisCh6.GoldenEnergies.corner_only_control` (balanced witnesses via `balanced_iff`: fold (4, −23) 200420 < 233722, Coxeter (16, −24) 367676 < 394092, Coxeter conjugate (12, −30) 213588 < 264816, Euclidean `smaller_norm`); the energies are exact quadratics in (a, b): `energy_*`] Corner-only control: 7,645 balanced vectors, and neither energy minimises at c*. **missing**.
101. [out] The Weil representation admits other invariant forms; symmetry does not choose the metric.
102. [done: `ThesisCh6.Open.golden_rank`] [L] BJ = JM cannot be injective: (B² + B − I)J = 0 and ker(B² + B − I) has dimension 2. **tree:** the kernel dimensions 1, 2, 12 (ch4 item 31, `CharPoly`); the rank lemma **missing**.
103. [done in part: `ThesisCh4.RootGraph.root_field` (XᵀX = 60I, AX = 28X, 56-regular, XᵀL²X = 47040I, structural), `ThesisCh4.FoldShells.mirror_kernel` (‖Rr‖²‖R^σr‖² = 16 on every root, Moxness's fold); the pullback Xᵀdiag(k)X = 960I is then 16·60, not stated as one matrix theorem] [L] The root matrix X (240 × 8): XᵀX = 60I₈; the mirror kernel ‖Rr‖²‖R^σr‖² = 16 pulls back to 960I₈; AX = 28X, the root graph is 56-regular, L = 56I − A has XᵀL²X = 47040I₈. **tree:** the per-root second moment 60 is `RH.ThesisCh8.moments_along_a_root`; the matrix statements **missing** (ch4 item 42).
104. [done: `ThesisCh4.RootGraph.block_average_kills_field` (CX = 0), `block_quotient` (CAZ = 4(J − I)), `partition`] [L] The 15 × 16 partition's averaging C has CX = 0; its root-adjacency quotient is 4(J − I) ≠ B₂(167). **missing** (ch4 items 42–43).
105. [done (wire): `ThesisCh6.Wires2.golden_norms`] [L] T₄ = B² − 2I has row sum 7; 7I − T₄ on the golden plane is 8I + M; (3I − M)² + (8I + M)² = 75I + 8M. **tree:** `RH.ThesisCh4.Spectrum167.T4_photon`, `T4_golden`, `RH.ThesisCh4.Cascade.norm_sum_ward`.
106. [done: `ThesisCh6.GoldenEnergies.ward_selects` (75I + 8M: 1842092, next 2132072; 1658812, next 1972216), `squares`] The Ward pair still selects c* in both realisations. **missing** (finite).
107. [out] "What both routes establish": two conditional variational constructions sharing inputs, by the chapter's own statement.

## §6.4.3 The digit vector is an E₈ vector

108. [done (wire): `ThesisCh6.Wires.digit_system`] [L] Σc_k = 32 (even), Σc_k² = 24404, so c ∈ D₈ ⊂ E₈. **tree:** the numbers, `RH.AlphaDigits.digit_sums`; the membership **missing** (a one-line `D8` predicate).
109. [out] Five of the sixteen Chapter 7 digit vectors (Ξ⁰, Σ⁺, b, Z, H) have odd sum: §6.4.3 holds for α and ten particles only.

## §6.4.4–6.4.5 Calibration and fitting

110. [done: `ThesisCh6.Open.shift_bounds`, `full_minus_geometry` (exact Lipschitz form: Δβ = Δδ within 1/(1 ± 5/1936); per digit through `delta_eq_gval`)] [D] Sensitivity ∂β*/∂c_k = 240^{−k}/(1 − R′(β*)): a unit in c₄ moves β* by 0.01435 of the 2018 error bar, in c₅ by 5.979 × 10⁻⁵. **missing** (implicit-function step on `alphaFull`); purpose [out].
111. [out] The CODATA 2018 target, the 7,645-vector family where only c* meets the α interval (selection by it would use α); "uniqueness does not rule out input selection".

## §6.4.6 The eight evaluation points

112. [done: `RH.ThesisCh6.Characters.rational_satake`, `satake_prime` (Mathlib `niven`)] [L] Rational Satake phases: if θ/π ∈ ℚ and cos θ = a_p/(2√p), then a_p²/p ∈ {0, 1, 2, 3, 4}; a² = 2p forces (p, a) = (2, ±2), a² = 3p forces (3, ±3), a² = p, 4p are impossible at a prime. **missing**; joins to Mathlib's Niven (`Mathlib/NumberTheory/Niven.lean`, `niven`, applied to cos 2θ = a²/(2p) − 1).
113. [done in part: `Characters.satake_prime`] [L] Doubled phases e^{2iθ_p} are −i (p = 2) and −1 (a_p = 0); an order-3 doubled phase needs a² = p, impossible at a prime. **missing** (from 112).
114. [L] For E₁₉₇: a₂ = −2 (θ₂ = 3π/4), a₃ = a₅ = 0, supersingular primes < 10⁴: 3, 5, 59, 317, 467, 659, 1459, 2063, 2447, 2659, 2939, 4231, 4703, 9209, 9719. **missing** (the curve's a_p; [out] for the "primon gas" naming).
115. [out] The three primon-gas channels; "(3, 4, 5) indexes its own density of states"; "resolves Weakness #3"; the Maaß ladder and De Clerck–Hartnoll–Yang analogy.
116. [L] E₁₉₇ has rank 1, root number −1, generator (1 : 0 : 1), modular degree 10; BSD holds (ratio 1 to 9.3 × 10⁻¹⁷). **tree:** rank = order of vanishing for every curve over ℚ, `RH.DensityFunctional.weakBSD_rat`, `order_curveL_eq_finrank`; the curve's own data **missing**; the decimals [out].
117. [L] Heegner multiples n_D on E₁₉₇ at split |D| ≤ 100 (1 at −7, −19, −23, −24, −43, −47; 2 at −39, −40, −51, −59; 3 at −83; 0 at −15, −55, −88 exactly where L(E ⊗ χ_D, 1) = 0); Gross–Zagier with κ = deg φ/2 = 5 (κ = 1 on 37a1). Cited theorem + computation; **missing**. The `algdep` negatives and the A_f polarisation caveat are [out].
118. [done: `ThesisCh6.EtaCharacter.abelianization_SL2Z` (≃* Multiplicative (ZMod 12), T ↦ 1, S ↦ 9, ST ↦ 10, (ST)² ↦ 8, −1 ↦ 6), `card_abelianization`, `orderOf_T`, `etaAb_injective`; Serre's amalgam not proved] [done in part: `Characters.corner_images` (the images satisfy the relations; the isomorphism left)] [L] SL₂(ℤ)^ab ≅ ℤ/12 with T ↦ 1, S ↦ 9, ST ↦ 10, (ST)² ↦ 8, −1 ↦ 6; SL₂(ℤ) = ℤ/4 *_{ℤ/2} ℤ/6 (Serre, Trees I.4.2). **missing** (Mathlib has the S, T generation, not the abelianization).
119. [done: `ThesisCh6.EtaCharacter.eta2_T`, `eta2_S` (joined: Mathlib `eta_comp_eq_csqrt_I_inv`), `slash_eq`, `etaChar`, `etaChar_T`, `etaChar_S`, `etaChar_values`] [L] η²(τ + 1) = ζ₁₂η²(τ), η²(−1/τ) = −iτη²(τ): the character of η² is the ℤ/12. **tree:** η itself in `Vendor/Whole/Dec14/LeechLattice/SP/ModularForms/Eta.lean` (product, non-vanishing, log-derivative); the transformation law **missing** there (check `Dec25/SymSqEntire/Shimura/ThetaMultiplier`).
120. [done: `ThesisCh6.Weil.corner_rows` (the six rows as χ_m, m ∈ {0,6,3,9,4,8}), `derivative_rows`, `chi_is_W_row`] [done in part: `Characters.mod3_is_character_sum`, `trivial_on_S`, `trivial_on_rho`] [L] The rows of A are characters χ_m(k) = ζ₁₂^{mk}: g(±1), Re/Im g(i) ↔ m ∈ {0, 3, 6, 9} (image of ⟨S⟩, trivial on ⟨(ST)²⟩); the mod-3 rows ↔ m ∈ {0, 4, 8} (trivial on Stab(i)); g′(±1) confluent at m ∈ {0, 6}. **missing**.
121. [done: `Characters.reflection_is_wick_sq`] [L] The digit reflection c_k ↦ (−1)^k c_k is m ↦ m + 6 (the centre −1 = S²); the Wick map c_k ↦ i^k c_k is m ↦ m + 3 (S); the reflection is the Wick map squared. **missing**.
122. [done: `Characters.trivial_on_S`, `centre_in_time_corner`] [L] The characters of ℤ/12 trivial on Stab(i) form ℤ/3, not ℤ/6, because −1 ∈ Stab(i): "why mod 3, not mod 6". **missing**.
123. [done: `ThesisCh6.Quick.alt_rows_det` (216), `altZ_det` (1152)] [L] Alternative rows: χ₂ in place of the derivatives gives det 216. **missing**.
124. [out] Stab(i) as the time torus, Stab(ρ) ⊃ ℤ/3 as the isotropy S₃; Z_A = 12 = |SL₂(ℤ)^ab|, 24 = |Mp₂(ℤ)^ab|.
125. [done (cot form): `ThesisCh6.Quick.cot_pi_div_12`] [done (wire): `ThesisCh6.Wires3.golden_identities`] [L] The [111] odds (1 + 1/√3)/(1 − 1/√3) = 2 + √3 = cot(π/12) = cot(π/3 − π/4), with cos θ₁₁₁ = 1/√3 = cot(π/3), cot(π/4) = 1. **tree:** the odds, `RH.ThesisCh4.Phi.i126`; the cot form **missing**.
126. [done: `ThesisCh6.Quick.cot_seven_pi_div_12`] [L] cot(7π/12) = −(2 − √3) = −1/(2 + √3), numerator 7 = b. **missing**.
127. [done: `ThesisCh6.Quick.fundamental_two_sqrt3`, `pell_three`, `no_neg_pell`, `units_sqrt3`, `disc_sqrt3` (maximality of ℤ[√3] not proved)] [L] disc ℚ(√3) = 12, fundamental unit 2 + √3. **missing**. The coincidence 12 = Z_A is [out].
128. [out] No g(ζ₁₂^m) equals ±(2 ± √3); no integer relation between log(2 + √3) and log φ below height 1.8 × 10¹⁹.
129. [done: `Digits.table_cells`, `rows_are_margins`, `margins`] [L] The 4 × 3 table k ↦ (k mod 4, k mod 3) with holes at (0,0), (1,0), (2,1), (3,2); row sums R = (−34, −96, 111, 51), column sums C = (129, 28, −125); g(1) = ΣR = 32, g(−1) = R₀ − R₁ + R₂ − R₃ = 122, g(i) = (R₀ − R₂) + i(R₁ − R₃) = −145 − 147i, C₁ = 28, C₂ = −125 (checked here). **missing** (decide).
130. [out] R₀ = −σ₃, C₁ = σ₁b, C₂ = −S³ "named"; R₁, R₂, R₃, C₀ unnamed (data).
131. [done in part: `ThesisCh6.Weil.eta_line` (the (−,−) piece is ℂ·v_η), `T_on_eta`, `W_on_eta` (Wv_η = √12·v_η), `W_units`, `q_units`, `negations`, `orbits` (dims 6, 3, 2, 1 by orbit count); irreducibility of the 6, 3, 2 pieces open] [L] The Weil representation on ℂ[ℤ/12] splits under the two negations into irreducibles of dimensions 6, 3, 2, 1; the line is v_η = (12/n), on which ρ(S), ρ(T) act by e(−1/8), e(1/24): Dedekind η's multiplier. **missing**.
132. [L] Euler's pentagonal identity η = θ_{6,1} − θ_{6,5}. **tree:** Mathlib `Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries` (`PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq`), used in `Dec24/LehmerClasses/TauTwentyThree`; the θ_{6,k} form **missing**.
133. [done in part: `Digits.eta_functional` (the functional and 63 = u·rhs; the four piece norms left)] [L] c along the four pieces: norms 57629/4, 18345/4, 17673/4, 3969/4 (sum 24404); ⟨c, v_η⟩ = c₁ − c₅ − c₇ = 63 = u·rhs with u = (1/8, −7/8, −1/6, −1/4, −1/4, −1/4, 2/3, 1/3). **missing**.
134. [out] 63 for α, −63 for the pion across the sixteen particles; the four negatives (Θ_c/η, the off-axis g(ζ₁₂^m), the corner cells' Brandt theta, the η functional is no constraint).

## §6.4.7 The Pfaffian family

135. [done: `ThesisCh6.Quick.pfaffian_A` (Pf(A − Aᵀ) = −621), `det_skew_A` (621²), `pfaff`, `pfaff_two`] [L] A_skew = (A − Aᵀ)/2 is non-degenerate with Pf = −621/16 (det A_skew = (621/16)²). **missing**. Tom: `ConstraintMatrixStructure.pfaffian_family` is the factor arithmetic only (`decide`).
136. [done: `ThesisCh6.Quick.mod_six` (det −1024, Pf −834/16 = −417/8), `mod_seven` (det −256, Pf −45), `Amod`, `Amod_three`] [L] The mod-n family: with mod-n rows in place of mod-3, det A = −1024 and Pf numerator 417 at n = 6, det −256 and 45 at n = 7. **missing** (the chapter does not define the mod-n rows exactly; take them from receipt 05).
137. [out] 621 = 27·23 = n_c³H(263), 417 = 3·139, 45 = 3·15; the Σ|Pf|² mod 167 table (3, 54, 43, 139, 102, 143); the Schimmrigk period reading; the symplectic reading (falsified by the chapter: A is not skew).
138. [done: `ThesisCh6.Weil.W_sq` (W² = 12·(m ↦ −m)), `W_four` (W⁴ = 144), `sum_e12_mul`, `chi_is_W_row`] [L] ρ(S) for b(x, y) = xy/12: the six DFT rows of A are rows m ∈ {0, 3, 4, 6, 8, 9} of ρ(S) on slots 1…8; ρ(S)² = 12·(m ↦ −m), ρ(S)⁴ = 144 (unnormalised). **missing**.
139. [done: `ThesisCh6.Weil.q_splits`, `A3_data`, `A2m_data`, `crt_bijective`, `q_values`, `q_well_defined`, `q_bilinear`, `gauss_sum` (G = √6(1 + i), |G|² = 12)] [L] (ℤ/12, x²/24) = disc(A₃) ⊕ disc(A₂(−1)): ℤ/4 = ⟨3⟩ with q = 0, 3/8, 1/2, 3/8; ℤ/3 = ⟨4⟩ with q = 0, 2/3, 2/3; b(3, 4) = 1; Gauss sum |G|² = 12, argument 2π/8, signature 1 mod 8 (values checked here). **missing**.
140. [done: `ThesisCh6.Weil.q'_splits`, `q'_well_defined`, `q'_bilinear`, `gauss_sum'` (−√6(1 + i) = √12·e(5/8))] [L] The other refinement q′(x) = x(x + 12)/24 is disc(⟨−4⟩ ⊕ A₂(−1)), signature 5 mod 8: the rows do not choose; the Jacobi index does. **missing**.
141. [out] "The constraint matrix of α is the S-matrix of the substrate's discriminant form"; the per-particle right sides have no corner regularity (gcd 1).

## §6.5 The closure

142. [done (wire): `ThesisCh6.Wires.fixed_point`] [L] At the fixed point the three terms are 137 + 0.031866 + 0.004133; α⁻¹ = 137.03599908399999785. **tree:** `RH.AlphaDigits.alpha_theorem` (the value); the term-by-term windows **missing** (corollary). CODATA comparison [out] (`dag/STATE.md`: within 10⁻⁷ of the 2018 uncertainty, 4.4σ below 2022).
143. [done (wire): `ThesisCh6.Wires.resolvent_shape`] [L] The resolvent is decreasing in β, so the naive sum overshoots (137.036008) and the fixed point corrects it. **tree:** `RH.AlphaDigits.resolvent_strictAnti`; the overshoot window **missing**.

## §6.6 What α is, physically

144. [done (wire): `ThesisCh6.Wires.resolvent_shape`] [L] |R(β)| ≤ 15·3/(β − 3) for β ≥ 135: α is small because β is far above every pole. **tree:** `RH.AlphaDigits.abs_resolvent_le`. The leak-rate, Fano and jitterbug readings are [out].
145. [done (wire): `ThesisCh6.Wires3.depth_214`] [L] 214 = 2·107; α_G = (25/27)φ^{−214}. **tree:** `RH.ThesisCh4.Phi.i144` (arithmetic). Tom: `Chapter6.gravity_depth` (`native_decide`). The ratio α_G/α as physics [out].
146. [done: `Alpha.Ch6.electron_phi_depth` (= `Constants.n_e_forced`)] [L] n_e = 107 = Z_A n_c² − 1 = 12·9 − 1, and φ^{−107} ≈ 10^{−22.36}. **missing** (trivial; the Chapter 5 derivation of n_e is item 92). Tom: `Chapter6.electron_phi_depth` (`native_decide`). The hierarchy reading [out].
147. [out] Flip-rate reading; e ∝ √α as one electron's duty cycle, α as a two-electron coincidence.
148. [out] Precession reading: 2π/137 ≈ 2.628° per hop, g − 2 as a precession, the QED coefficients as walks (Chapter 9). The precision split is items 15, 69, 143.
149. [done (wire): `ThesisCh5.Wires.gap_floor`] [L] Δ(q) = (√q − 1)² > 0, increasing in q (Δ(2) < Δ(3) < Δ(5) < Δ(7)); 3 − 2√2 = Δ(2). **tree:** `RH.GapSurvival.gap_floor_eq`, `gap_floor_pos`; the monotonicity **missing** (one line). "One theorem, many outputs" [out].

## §6.6.5 The derivation on the seam

150. [done: = item 51, `Sectors.cavity_by_sector`] [D] The backbone is the hyperbolic term of the trace formula (closed geodesics of length dividing 6) minus the discriminant of the D = −7 cell's ring: item 51 makes it exact as Tr T₆₄ = σ₁(64) + Σ_cusp a₆₄ = 127 + 4 + 13, and item 47 is the D = −7 part.
151. [done (wire): `ThesisCh6.Wires.digit_system`] [L] 137 = σ₁σ₃ + 1 = 4·34 + 1. **tree:** `RH.AlphaDigits.backbone`. Its reading as the elliptic (Eichler) side is [D], **missing**.
152. [L] By vertex, at β = 137 the self-energy diag B(βI − B)⁻¹ puts 70.6% of the resolvent on the three shed cells {0, 11, 12} and 29.4% on the twelve-cell core (ch4 item 101). **missing**.
153. [L] The golden sector is the root-number-odd one: its L-function vanishes at the centre (receipt 97). **missing** here (check the tree's Kohnen/GKZ files, ch4 item 147).
154. [done (wire): `ThesisCh6.FrameworkAlpha.full_contraction` / `GapSurvival.contraction167_le`] [L] The Lipschitz constant 3/(β − 3)² is the photon pole's derivative; every massive mode is at least 132 from β ∈ [135, 138]. **tree:** `RH.GapSurvival.alphaMap_lipschitz`, `contraction167_le`.
155. [out] The seam's names: Hartnoll's Dirichlet wall, Turok's CPT-odd sheet and three special universes, the de Sitter boundary; "α is a fixed point because the only mode with a real chemical potential is the photon".

## §6.7 The escape-cone retraction

156. [out] The escape-cone derivation was circular; retracted by the chapter (commit `4e26860`, R1).

## §6.8 Forward connections

157. [done in part: `Alpha.Ch6.proton_backbone` on `σ₃` (Q_b′(1) = 54 left)] [L] 1836 = σ₃·Q_b′(1) = 34·54. **missing** for Q_b′(1) = 54 (on `CharPoly.qb`). Tom: `Chapter6.proton_backbone` (`native_decide`), `CapstoneRHS.proton_backbone` (`by sage`).
158. [done: `Alpha.pion_backbone_matrix`] [L] 273 = σ₄ − S = 278 − 5. **tree:** σ₄ in `sigma_values`; the line **missing**. Tom: `CapstoneRHS.pion_backbone` (`by sage`).
159. [out] "The engine flags α as running" (137.004, 232 ppm).
160. [done (wire): `ThesisCh6.Wires.action_minimum`] [L] Γ_eff(z) = −z + log P(z) + (122 + δ) log z; Γ′ = 0 ⇔ the Banach equation, since zP′(z)/P(z) = Z₁₆₇(z) and 122 + δ + H = 137 + δ; the bare-122 saddle is the geometry-only value (the chapter's correction of 09-06). **tree:** as item 72.
161. [out] The SM Lagrangian as the Taylor expansion of Γ_eff with N_B2 = 20, N_B3 = 18, N_B4 = 38 (numbers: item 20); renormalisation finite at rate 2√2/137 (convergence: item 53).
162. [done: `Alpha.Ch6.higgs_backbone`, `Alpha.Cavity.higgs_from_same_cavity`] [L] Higgs 133 = 144 − 11 = 7·19, with β₀ = 11 = σ₃ − 27 + 4 read off the matrix. **tree:** `RH.Thesis.Framework.Brandt.p3b_is_beta0`; 144 − 11 **missing** (trivial). Tom: `Chapter6.higgs_backbone`, `cavity_shift_is_sigma1` (`native_decide`), `CavityBackbone.higgs_from_same_cavity` (`by sage`). The Mexican-hat reading [out].
163. [out] Chapter 9 (the QED coefficients as walks, C₅/C₄ = −n_c), Chapter 12 (the round trip 214 against the one-way 107).

## §6.10 Open problems

164. [out] Digits 4–8 are below CODATA precision ("forced predictions"); the Cs/Rb tension.
165. [done in part: `Alpha.pion_gminus1` (c₈ = the pion's g(−1))] [L] c₇ = 35 = S·b; c₈ = −26 = the pion's g(−1) (pion digits (32, −51, −116, 20, 13, −69, 82, 85): checked here). **missing**. Tom: `CapstoneRHS.pionDigits`.
166. [done in part: `Alpha.Ch6.D4_167_eq_roots_E8` (at 167; the other levels left)] [L] D₄(167) = 6σ₂ − 4H = 240 and D₄ + 8 = 248, and D₄(p) ≠ 240 at the other framework levels. **missing** (one line at 167 on `sigma_values`, `classH_eq`; the other levels on the certificates `c23 … c349`). Tom: `Chapter6.D4_167_eq_roots_E8` (`native_decide`).
167. [done: `ThesisCh6.Open.zeta_minus_seven` (`ZetaLadder`)] [L] ζ(−7)⁻¹ = 240 (ζ(−7) = −B₈/8 = 1/240). **missing**; joins to Mathlib `riemannZeta_neg_nat_eq_bernoulli`.
168. [L] The falsified readings: δ ≠ Tr[M(240I − M)⁻¹] (e₂ = 3/2 ∉ ℤ); |c∥|²/|c⊥|² = 7.22 is no φ-power. **missing** (the second needs R); [out] as readings.
169. [out] Seven margins and two moments stay underived: R = (−34, −96, 111, 51), C = (129, 28, −125), g′(±1) = (243, −625).
170. [done: irreducible, `ThesisCh6.Degree16.F0Z_irreducible` (mod 167, Rabin, `RH.DedekindGalois.irreducible_of_frob`)] [done in part: `RH.ThesisCh6.Algebraic.alpha_is_root`, `root_of_fixed`, `delta_denominator`; interlacing `ThesisCh6.InterlaceAlpha` (for every c = 122 + δ > 0) (irreducibility left)] [L] α⁻¹ is algebraic of degree 16: (β − 122 − δ)P(β) = βP′(β) clears to an irreducible integer polynomial with leading coefficient 240⁸/2 = 5503765708800000000; α⁻¹ is its largest real root and the other fifteen real roots interlace the spectrum of B₂(167) ("Banach uniqueness read algebraically"). **tree:** the interlacing follows from `RH.OneUnit.one_unit` ((bare − 15)/β + Σ1/(β − λ_i) = 1, one root in each gap); the polynomial and its irreducibility **missing**.
171. [done: `ThesisCh6.Degree16.F0Z_irreducible`, `geometry_degree` (minpoly = F₀, degree 16)] [done in part: `Algebraic.F0Z_eq`, `F0Z_monic`, `F0Z_natDegree`, `F0Z_coeffs`, `geometry_isIntegral`; **interlacing done**: `ThesisCh6.InterlaceAlpha.alpha_interlace`, `alpha_root_above`, `no_root_below`, on the level-free `Interlace.root_between`, `root_above`, with the simple spectrum `spec_injective`, `spec_ne_zero` (irreducibility left)] [L] At δ = 0 the polynomial is monic, z¹⁶ − 141z¹⁵ + 527z¹⁴ + … + 138336z² − 39825z − 3294, irreducible, so 137.031867026725520 is an algebraic integer; −3294 = −122·27 = −(137 − H)|det B₂(167)|, −141 = −(122 + σ₁ + H) (both checked here). **missing** (coefficients from `charpoly_eq`; irreducibility by a mod-p certificate).

## §6.11 Lean formalisation

172. [out] Tom's table (`Chapter6.lean`, 28 theorems) is closed by `native_decide`, which this tree does not accept; each row is mapped in the table below.

---

## Found-table (12-31): item → Tom's Framework statement → tree Lean → status

Tom's Lean is `intake/raw/thesis_lean_framework/Framework/` (not built here; `by sage` is `sorry`, `native_decide` is not standard). Tree Lean is built, with standard axioms, unless the row says otherwise.
Status: **joined** = proved in the tree · **port** = in Tom's Lean only (under `by sage` or `native_decide`, or standard but not yet ported under his name) · **missing** = in neither.

| item | Tom's Framework (file:theorem, closed how) | tree (module:theorem) | status |
|---|---|---|---|
| 1 | `Alpha/ResolventDecomposition.resolvent_no_alpha_input` (sage) | `Dec14/AlphaDigits:alphaFull`, `alphaFull_eq_trace` | joined |
| 3 | `Alpha/ResolventContraction:fIter_mapsTo`, `fIter_dist_le`, `gIcc_contracting`, `alpha_iteration_has_fixedPoint`, `alpha_fixedPoint_unique` (standard: `linarith`, Mathlib Banach) | superseded by item 4, 6 | joined: Dec31/ThesisCh6 |
| 4 | `Alpha/Chapter6:full_contraction_K_small` (native, `252 < 10000` only) | `AlphaDigits:alphaFull_maps`, `alphaFull_lipschitz`; `GapSurvival:contraction167_le` | joined |
| 5 | — (Deligne cited) | `GapSurvival:ramanujan_two`; `Nov01/Ramanujan167:brandt167_ramanujan_vendored`; `LightMass:mass_modes` | joined |
| 6 | `ResolventContraction:alpha_fixedPoint_unique` (photon map only) | `AlphaDigits:fixed_unique`, `resolvent_strictAnti` | joined |
| 7 | — (chapter: Sage only) | `AlphaDigits:alpha_fixed_point`, `alpha_theorem` (window 10⁻²¹) | joined |
| 8 | — | — | missing |
| 9 | `Chapter6:lipschitz_denom`, `contraction_rate`, `renorm_rate_from_selection` (native) | — | joined: Dec31/ThesisCh6 |
| 10 | — | `Dec26/LightCoupling:OneUnit.steps_eq_shares` | joined |
| 11 | — | `GapSurvival:spectral_rapidity`, `alpha_domain_spectral` | joined |
| 12 | — | — | missing |
| 13 | — | `GapSurvival:floor_two` | joined |
| 14 | — | `Ramanujan167:ihara_root_on_circle_vendored`, `brandt167_ihara_rh_vendored` | joined |
| 15 | — | `DressedLight:every_coupling` (existence); window | missing |
| 17 | `Alpha/CavityBackbone:cavity_backbone` (sage); `Chapter6:backbone_137`, `backbone_is_walk_minus_disc` (native); `Brandt/BrandtMatrix167:alpha_leading_is_nb6_minus_b` (decide) | `AlphaDigits:backbone`; `Nov01/RicciBrandt/BrandtMatrix167:alpha_leading_is_nb6_minus_b` | joined |
| 18 | `Brandt/BrandtMatrix167:nb6_is_144` (native); `Chapter6:nb6_from_matrix` | `RicciBrandt/BrandtMatrix167:nb6_is_144` (his name, kernel); `AlphaDigits:NB6_eq` | joined |
| 19 | — | `AlphaDigits:NB6` (`heckeMat`), `trace_p6_two` | joined |
| 20 | `Brandt/WalkCountVector:nb_vector_length` (sage) | `AlphaDigits:sigma_values` (inputs) | joined: Dec31/ThesisCh6 |
| 21 | `Chapter6:hashimoto_discriminant`, `b_positive` (native) | `AlphaDigits:rGolden_eq`, `bFrust_eq`, `golden_invariant` | joined |
| 23 | `CavityBackbone:nb6_eq_Z_A_sq`, `WalkCountVector:nb6_eq_Z_A_sq` (sage); `Chapter6:nb6_eq_za_sq` (native) | `AlphaDigits:ZA_sq` | joined |
| 27 | — | `Dec30/ThesisCh8/Roots:fourth_moment`, `moments_along_a_root` | joined |
| 30 | — | `Dec31/ThesisCh4/HeckeLadder:weyl_ricci_table`, `ricci_seven_sigma3` | joined |
| 31 | — | `ThesisCh4/Substrate:norm_q_sub_phi_sq` | joined |
| 32 | — | `HeckeLadder:golden_hecke_table` | joined |
| 33 | — | — | missing |
| 34 | — | `brandt167q5 … q97` (inputs) | missing |
| 37 | — | `ThesisCh4/PhiIdentities:i97`; Ollivier quantum | missing (in part) |
| 38 | — | `ThesisCh4/Substrate:wick_magic_gap` | joined |
| 39 | — | `PhiIdentities:i110'` | joined |
| 40 | — | `Substrate:golden_partition` | joined |
| 42 | — | `AlphaDigits:golden_poly`, `rGolden_eq`; `ThesisCh4/CharPoly:charpoly_roots` | joined |
| 43 | — | `Ramanujan167:ihara_root_on_circle_vendored` | joined |
| 44 | — | item 5 | joined |
| 45 | — | — | missing |
| 46 | — | `LightMass:mass_traces` (the other 41) | missing |
| 47 | — | `SupersingularJ.jss_cm`, `CMCorners` (the loops) | missing (norm-2 count) |
| 48 | — | — | missing |
| 51 | — | `CharPoly:charpoly_roots` (inputs) | joined: Dec31/ThesisCh6 |
| 53 | — | `AlphaDigits:resolvent_hasSum` | joined |
| 54 | — | `DressedLight:steps_is_mean`, `log_gas` | joined (det form) |
| 55 | `Brandt/BrandtMatrix167:b167_trace … b167_six_trace` (native) | `AlphaDigits:sigma_values`; `RicciBrandt/BrandtMatrix167:b167_*_trace` (his names) | joined |
| 57 | `Brandt/WalkCountsToDeterminant:elem167`, `det167_from_walkCounts`, `trace167_from_walkCounts` (native, σ₇…σ₁₅ literals) | `ThesisCh4/CharPoly:charpoly_eq`, `charpoly_roots`; `Spectrum167:det_B`; `Nov15/NewtonBridge:elemList_getLast_vendored`, `newton_esym_vendored` | joined |
| 58 | `Brandt/BrandtDet197:det_B197_breached` (native) | `ThesisCh4/Signatures:dets` | joined |
| 59 | `ResolventDecomposition:photon_denominator`, `photon_denom_factors` (sage) | `LightMass:light`, `split` | joined: Dec31/ThesisCh6 |
| 60 | `ResolventDecomposition:orbita_numerator`, `orbita_denominator`, `golden_denom_*` (sage) | — | joined: Dec31/ThesisCh6 |
| 61 | — | — | joined: Dec31/ThesisCh6 |
| 62 | — | `LightMass:shares` (other δ) | joined: Dec31/ThesisCh6 |
| 63 | — | — | joined: Dec31/ThesisCh6 |
| 64 | — | — | missing (trivial) |
| 65 | — | `ThesisCh4/Cascade:lepton_no_golden` | joined (remainders missing) |
| 66 | — | `AlphaDigits:sigma_values` (inputs) | missing |
| 67 | — | — | missing |
| 69 | — | — | joined: Dec31/ThesisCh6 |
| 70 | — | `AlphaDigits:delta_eq`, `delta_eq_gval`, `delta_pos`, `delta_lt` | joined |
| 72 | — | `DressedLight:steps_is_mean`; `OneUnit:coupling_is_minimum` | joined (in part) |
| 73 | `Chapter6:saddle_shift` (native); `DetAForced:rhs_gm1` (sage); `CapstoneRHS:alpha_rhs_gminus1` (sage) | `AlphaDigits:rhs_slots` | joined |
| 75 | — | — | missing |
| 77 | `Alpha/DetAForcedMatrix:constraintA` (def) | `AlphaDigits:cornerA`, `cornerA_eq`, `cornerA_mulVec` | joined |
| 78 | `Alpha/ConstraintDetBreached:det_constraintA_breached` (LU + native) | `AlphaDigits:det_cornerA` | joined |
| 79 | `DetAForced:detA_factorization`, `detA_factorization_color_rank` (sage); `Chapter6:det_A_factorization_1/2/3` (native) | `AlphaDigits:det_cornerA` | joined |
| 80 | `DetAForced:rhs_g1 … rhs_mod3b` (sage); `CapstoneRHS:alpha_rhs_g1` (native), `alpha_g1_power`, `alpha_gprime1_power` (sage) | `AlphaDigits:rhs_eq`, `rhs_slots` | joined |
| 81 | `DetAForcedMatrix:alpha_digits_forced` (native) | `AlphaDigits:digits_solve` | joined |
| 82 | `DetAForcedMatrix:constraintA_left_inverse` (native), `alpha_digits_unique` | `AlphaDigits:digits_unique_int`, `digits_unique_rat`, `digits_existsUnique`, `leftInv_mul` | joined |
| 83 | `ConstraintMatrixStructure:ck_parity_sums` (decide); `Chapter6:even_parity_sum`, `odd_parity_sum`, `backbone_from_parity_sums` (native); `DetAForced:digit_parity_sum` (sage) | `AlphaDigits:digit_sums` | joined |
| 86 | `Chapter6:pythagorean_triple`, `pythagorean_selfexp_*` (native); `ConstraintMatrixStructure:pythagorean_dos` (decide); `CapstoneRHS:pythagorean_selfexp_1/2` (sage) | `ThesisCh4/Cascade:three_four_five` | joined |
| 88 | `ConstraintMatrixStructure:ck_from_walk_polynomials` (decide, literals) | `AlphaDigits:route_two`, `sigma1b_eq`, `L8_eq` | joined |
| 89 | — | — | joined: Dec31/ThesisCh6 |
| 90 | — | — | missing |
| 91 | — | `AlphaDigits:photon_eigen` (input) | missing (one line) |
| 92 | — | certificate `c197` (input) | joined: Dec31/ThesisCh6 |
| 93 | — | — | joined in part: Dec31/ThesisCh6 |
| 94 | — | — | missing |
| 95 | — | — | missing |
| 96 | — | — | missing |
| 97 | — | `Dec30/TwinLink/CoxeterThirty` (M_C); `Nov01/E8Arithmetic:goldE8_eq_vendored` | joined (M_C; M_R missing) |
| 98 | — | `ThesisCh4/Cascade:norm_sum_27` | joined |
| 99 | — | — | missing |
| 100 | — | — | missing |
| 102 | — | `CharPoly` kernels (input) | missing (rank lemma) |
| 103 | — | `ThesisCh8/Roots:moments_along_a_root` (per root) | missing (matrix form) |
| 104 | — | — | missing |
| 105 | — | `ThesisCh4/Spectrum167:T4_photon`, `T4_golden`; `Cascade:norm_sum_ward` | joined |
| 106 | — | — | missing |
| 108 | `Chapter6:digit_sum`, `digit_sum_is_2_pow_S` (native); `CapstoneRHS:alpha_rhs_g1` (native) | `AlphaDigits:digit_sums` | joined (D₈ membership missing) |
| 110 | — | — | missing |
| 112 | — | Mathlib `NumberTheory/Niven:niven` (input) | joined: Dec31/ThesisCh6 |
| 113 | — | — | joined in part: Dec31/ThesisCh6 |
| 114 | — | — | missing |
| 116 | — | `RH.DensityFunctional.weakBSD_rat`, `order_curveL_eq_finrank` (general) | missing (the curve) |
| 117 | — | — | missing |
| 118 | — | — | joined in part: Dec31/ThesisCh6 |
| 119 | — | `Dec14/LeechLattice/SP/ModularForms/Eta` (η, not its law) | missing |
| 120 | — | — | joined in part: Dec31/ThesisCh6 |
| 121 | — | — | joined: Dec31/ThesisCh6 |
| 122 | — | — | joined: Dec31/ThesisCh6 |
| 123 | — | — | missing |
| 125 | — | `PhiIdentities:i126` (odds) | joined (cot form missing) |
| 126 | — | — | missing |
| 127 | — | — | missing |
| 129 | — | — | joined: Dec31/ThesisCh6 |
| 131 | — | — | missing |
| 132 | — | Mathlib `Combinatorics/Enumerative/Pentagonal/PowerSeries`; `Dec24/LehmerClasses/TauTwentyThree` | missing (θ₆ form) |
| 133 | — | — | joined in part: Dec31/ThesisCh6 |
| 135 | `ConstraintMatrixStructure:pfaffian_family` (decide, factors only) | — | missing |
| 136 | `ConstraintMatrixStructure:pfaffian_family` (factors only) | — | missing |
| 138 | — | — | missing |
| 139 | — | — | missing |
| 140 | — | — | missing |
| 142 | — | `AlphaDigits:alpha_theorem` | joined (term windows missing) |
| 143 | — | `AlphaDigits:resolvent_strictAnti` | joined (overshoot window missing) |
| 144 | `ResolventDecomposition:backbone_above_photon` (sage) | `AlphaDigits:abs_resolvent_le` | joined |
| 145 | `Chapter6:gravity_depth` (native) | `ThesisCh4/PhiIdentities:i144` | joined |
| 146 | `Chapter6:electron_phi_depth` (native) | — | joined: Dec31/ThesisCh6 |
| 149 | — | `GapSurvival:gap_floor_eq`, `gap_floor_pos` | joined (monotone missing) |
| 150 | — | — (= item 51) | joined: Dec31/ThesisCh6 |
| 151 | `Chapter6:cavity_shift_is_sigma1` (native) | `AlphaDigits:backbone` | joined |
| 152 | — | — | missing |
| 153 | — | — | missing |
| 154 | — | `GapSurvival:alphaMap_lipschitz`, `contraction167_le` | joined |
| 157 | `Chapter6:proton_backbone` (native); `CapstoneRHS:proton_backbone` (sage) | — (Q_b′(1) = 54) | joined in part: Dec31/ThesisCh6 |
| 158 | `CapstoneRHS:pion_backbone` (sage) | `AlphaDigits:sigma_values` (σ₄) | joined: Dec31/ThesisCh6 |
| 160 | — | as item 72 | joined (in part) |
| 162 | `Chapter6:higgs_backbone` (native); `CavityBackbone:higgs_from_same_cavity` (sage); `CapstoneRHS:higgs_backbone`, `higgs_backbone_e7` (sage) | `RicciBrandt/BrandtMatrix167:p3b_is_beta0` | joined: Dec31/ThesisCh6 |
| 165 | `CapstoneRHS:pionDigits`, `pion_rhs_g1` (native) | — | joined in part: Dec31/ThesisCh6 |
| 166 | `Chapter6:D4_167_eq_roots_E8`, `base_is_roots_E8` (native) | `AlphaDigits:sigma_values`, `classH_eq` (inputs) | joined in part: Dec31/ThesisCh6 |
| 167 | — | Mathlib `riemannZeta_neg_nat_eq_bernoulli` (input) | missing |
| 168 | — | — | missing |
| 170 | — | `OneUnit:one_unit` (interlacing) | joined in part: Dec31/ThesisCh6 |
| 171 | — | `CharPoly:charpoly_eq` (input) | joined in part: Dec31/ThesisCh6 |
| [out] | 2, 16, 22, 24–26, 28–29, 35–36, 41, 49–50, 52, 56, 68, 71, 74, 76, 84–85, 87, 101, 107, 109, 111, 115, 124, 128, 130, 134, 137, 141, 147–148, 155–156, 159, 161, 163–164, 169, 172 | Tom's numerology arithmetic: `Chapter6:weinberg_node`, `pmns_denominator`; `CapstoneRHS:proton_*`, `z_backbone*`, `alpha_rhs_total`; `ResolventDecomposition:golden_denom_lucas_twin`, `digit5_is_sigma2_plus_lucas`; `Alpha/BekensteinAtVacuum` (sage) | no Lean |

Counts (the 129 rows above with a statement; the [out] row excluded), after the 12-31 build of `Vendor/Whole/Dec31/ThesisCh6/` (joins record §674): **joined 85** (some in part, as the row says), **port 0** (all eight ported under Tom's names; four of them, n_e, proton, pion, Higgs, were already in `RH.Thesis.Framework.Constants`, `Dec31/ThesisCh4/FrameworkJoins`), **missing 44**. Before the build: joined 56, port 8, missing 65.

The five most important missing items, in the chapter's terms:
1. Item 51 (with 150): **the cavity by sector**, 144 = Tr T₆₄ = 127 (photon, σ₁(64)) + 4 (golden) + 13 (orbit-b): the exact content of "one polynomial, two evaluations" and of "the backbone is the hyperbolic term".
2. Items 60–63: **the resolvent's sector table** (photon 3/(β − 3), golden (2 − β)/(β² + β − 1) = −135/18905 at 137, wild βQ_b′/Q_b − 12, and the golden row over the two places), on the tree's `charpoly_roots`.
3. Items 170–171: **α⁻¹ is the largest root of an irreducible degree-16 integer polynomial**, monic at δ = 0 with −3294 = −122·27, the fifteen other roots interlacing the spectrum (from `OneUnit.one_unit`).
4. Items 89–96: **why the digits are what they are**: the corner kernel zQ(z)(a + bz), the depth closure c₅ = −97, c₈ = 2n_e − 240 with n_e = 107 from B₂(197), the resultant derivation of det A = −2304/3, and the Smith form (1, 1, 1, 1, 2, 2, 8, 24).
5. Items 118–122 with 138–140: **the rows of A are the characters of SL₂(ℤ)^ab = ℤ/12 sorted by the two corners**, ρ(S) of the Weil representation of (ℤ/12, x²/24) = disc(A₃) ⊕ disc(A₂(−1)); and item 112, the rational Satake phases, a corollary of Mathlib's Niven.
