# Reading: Lisi, *Division Algebras, Triality, and Exceptional Magic* (arXiv:2609.12112v1)

A. Garrett Lisi, 50 pp., submitted 10 Sep 2026 (arXiv comment: published in *Advances in Applied Clifford Algebras*,
originally submitted 24 Apr 2025); math-ph, hep-th. Fetched 2026-12-20 from `https://arxiv.org/html/2609.12112`. Copies:
`source/2609.12112.html` (as fetched), `source/2609.12112.txt` (text with the LaTeX of every formula, from
`scratch/ltx2txt.py`), and `source/displays.tsv` (all 139 displayed formulas, numbered `n` in reading order, with section
and equation tag; 32 carry a tag, (2.1)–(9.5)).

Read: §§1–12 in full, every display. Tables 1–10 (root tables with particle labels) were read as tables. Their entries
were not checked one by one; the root-level facts behind them were tested (below). Not read: the references.

Tests are quick tests (CLAUDE.md "Try it first"), not receipts:
- `scratch/division_triality.sage` covers §§2, 3, 4.3, 11 and the magic square;
- `scratch/triality_e8.sage` covers (5.1), (6.1) and the degree-8 invariants;
- `scratch/d8_basis_points.sage` gives the `W(D8)` basis and the points used by the Lean proof;
- `scratch/adt_tree_octavians.sage` puts §11's `Ad_t` on the tree's octavians.

Lean: `Vendor/Whole/Dec20/LisiTriality/{Triality, ShellClasses, DefectAll}.lean` (`RH.LisiTriality`, 74 theorems,
standard axioms, `axioms.out`).

## What the paper is

An explicit, coordinate-level account of the Freudenthal–Tits / Barton–Sudbery magic square built from triality.
1. Division-algebra multiplication tables give chiral Clifford matrices.
2. The trilinear form `T(v, ψ, χ) = (χ̃, vψ)` is cyclic.
3. Reflections through vectors and through spinors combine into triality automorphisms.
4. `tri(𝔻) + 𝔻 + 𝔻 + 𝔻` gives `su(3), sp(3), f₄` and their split forms.
5. Pairs give `e₆, e₇, e₈`, with explicit brackets and an explicit triality on each.
6. The triality eigenspaces (Vinberg Θ-groups) are listed.
7. The physics proposal (§10, §12): the mirror fermions forced into real forms of `e₈` are the second and third
   generations, mixed with the first by triality.

The mathematics is classical. The paper's own content is the explicit tables, the generalized reflections through
spinors, the explicit `e₈` triality matrix (5.1), and the Θ-decompositions (6.1)–(6.2), (9.4).

## Numbered equations

| eq. | display | content | status |
|---|---|---|---|
| (2.1) | 4 | multiplication tables of `ℂ, ℍ, 𝕆` and `ℂ′, ℍ′, 𝕆′` | Tested: each is a composition algebra under the metric read off the table, and alternative. The record has its own octonion table, `RH.Connect.Octavians.Oct.mul`, with other labels. In the tree, `{1, e₁, e₂, e₃}` is a quaternion line; in Lisi's table it is not (`e₁e₂ = e₄`). Lisi's 7 lines are {1,2,4}, {1,3,7}, {1,5,6}, {2,3,5}, {2,6,7}, {3,4,6}, {4,5,7}. With their complements they form the 16-word `[7,4]` Hamming code (checked). Composition is `Oct.normSq_mul` (`normSq_mul_vendored`); alternativity is `alternative_left_vendored`. Split octonions: `RH.CayleyDickson`. |
| (2.2) | 5 | `γ_c = [[0, ±ẽ_c], [e_c, 0]]`, `(Γ_c)^b_a = M_ca^{b̃}` | Tested through (2.3): the matrices built from each table by this rule. Not in the record (no Clifford algebra built from octonion tables). |
| (2.3) | 7 | `γ_a γ_b + γ_b γ_a = ∓2 n_ab` | Tested for all six algebras: true with the "−" sign. |
| (2.4) | 8 | cyclic identity of the structure constants | Tested as its consequence (3.1), the cyclic `T`, for all six algebras. |
| (2.5) | 9 | chiral bivectors `γ_cd` from bi-products | Used in the 28×28 test of display 80. Not tested alone. |
| (3.1) | 14 | `T(v, ψ, χ) = χ̄ v ψ = (χ̃, vψ)` | Tested: cyclic, `T(v, ψ, χ) = T(ψ, χ, v)`, for all six algebras, with `χ̃` the conjugate. A first encoding without the conjugate failed; that was my error, not the paper's. Record: the D4 glue-class face of triality is `RH.HawkingPage.triality` (`Θ_{D₄+v} = Θ_{D₄+s}`, via the order-2 isometry ½[[1,1,1,1],…]). The trilinear form itself is not in the record. |
| (3.2) | 18 | generalized reflections `R^u_v, R^u_m, R^u_p` on `(v, ψ, χ)` | Not tested one by one. Their four-fold composite (3.4) is tested. |
| (3.3) | 19 | the same in components | Not tested. |
| (3.4) | 25 | `t^{uw}`: `v′ = w̃(uψ)`, `ψ′ = (χu)w̃`, `χ′ = w(ũvũ)w` | Tested: `T(v′, ψ′, χ′) = T(v, ψ, χ)` for rational units `u = ½(1,1,1,1,0,0,0,0)` and `w = ½(0,1,0,−1,1,0,1,0)`, on 50 random triples. |
| (4.1) | 35 | `su(3)` element as a 3×3 complex matrix | Not tested (standard). |
| (4.2) | 38 | `su(3)` brackets in the basis `T₁, T₂, γ_a, Q^±_a` | Not tested. |
| (4.3) | 45 | `sl(3)` brackets | Not tested. |
| (4.4) | 46 | `sp(3) = su(3, ℍ)` matrix | Not tested (standard). |
| (4.5) | 53 | `sp(3)` brackets | Not tested. |
| (4.6) | 54 | `R⁰_p : A(M,P,V,v,ψ,χ) ↦ A(M,V,P,ψ̃,ṽ,−χ̃)` | Not tested. |
| (4.7) | 64 | `f₄ ∼ su(3, 𝕆)` schematic array | Not tested. |
| (4.8) | 66 | `f₄` brackets | Not tested. Their `so(8)` triality, display 80, is tested. |
| (4.9) | 73 | `f₄` brackets in compositional octonion form | Not tested. |
| (4.10) | 83 | `f₄(−52) = su(2)⁴ + (2,2,2,2) + …` | Dimension count only: 12 + 16 + 24 = 52. |
| (4.11) | 84 | `f₄(−52) = u(1)² + su(3) + 3·(3 + 3̄) + 3·(1 + 1̄ + 3 + 3̄)` | Dimension count only: 52. |
| (4.12) | 85 | triality eigenspaces of `f₄`: `[so(7) + u(1)]₀ + [7_{±1} + 8_{∓½}]_{±1}` | Dimension count only: 22 + 15 + 15 = 52. |
| (5.1) | 93 | `e₈` root-space triality `t = diag(t₁, t₂)` | **Tested and in Lean.** Sage: `t` is orthogonal with `t³ = 1` and `det 1`. It maps the 240 `E8` roots in `D8⁺` coordinates (even number of `−½`) to themselves; with the other glue (odd number) it does not. It is not a signed permutation, so not in `W(D8)`, and it sends 64 of the 112 integral roots to half-integral ones. It fixes 12 roots and a 4-dimensional subspace, and has 76 three-cycles on the rest. Lean: `RH.LisiTriality.tri` on doubled coordinates, with `tri_inE8`, `tri_normSq`, `tri_tri_tri`, `tri_mem_e8ShellDbl`, `sum_e8ShellDbl_tri`, `tri_glue`, `tri_leaves_D8`, `e8ShellDbl_moment_tri`. The degree-8 consequence is below. |
| (6.1) | 99 | Θ-decompositions; `e₈(−248)_Θ = [so(14) + u(1)]₀ + [14 + 64]₊₁` | Tested for compact `e₈` with (5.1): 4 fixed Cartan dimensions + 12 fixed roots + 76 three-cycles gives 92 = dim `so(14) + u(1)`, and `g₊₁` = 2 + 76 = 78 = 14 + 64. This assumes the 3-cycles carry trivial phase, which the dimension match supports but does not prove. `f₄(4)`, `e₆`, `e₇` and the split `e₈` forms: not tested. |
| (6.2) | 100 | five-gradings of `e₈(8)` and `e₈(−24)` | Dimension count only: 14 + 64 + 92 + 64 + 14 = 248, and `so(8,8) + 128 = 120 + 128`. |
| (7.1) | 102 | `e₆ = u(1)² + so(8) + 3·(1 + 1̄) ⊗ 8` | Dimension count: 78 (magic square, tested). |
| (7.2) | 108 | charges `W, W′, B, g³, g⁸, Y, X, Q` from `(U, V, x, y, z)` | Physics labels; not tested. |
| (8.1) | 109 | `e₇ = su(2)³ + so(8) + (2,2,1)⊗8 + …` | Dimension count: 133. |
| (9.1) | 118 | `e₈ ∼ su(3, 𝕆 ⊗ 𝕆)`, basis | Dimension count: 28 + 28 + 3·64 = 248. |
| (9.2) | 122 | Cartan generators compatible with the `e₈` triality eigenspaces, with signatures | Not tested (sign bookkeeping for real forms). |
| (9.3) | 123 | the mixed Cartan for the five-grading | Not tested. |
| (9.4) | 127 | Wick-rotated `e₈(8)`, `e₈(−24)` eigenspaces | Dimension count only. |
| (9.5) | 132 | `Ψ^m_j = (Ψ^{II}_j − Ψ^{III}_j)/(i√3)` | Algebra of display 131; consistent, not separately tested. |

## Unnumbered displays (by `n` in `source/displays.tsv`)

- 1–3 (conjugation, metric, `(e_a e_b)~ = ẽ_b ẽ_a`): the metric is tested within (2.1). The anti-automorphism of
  conjugation is not tested alone; it is standard, and the tree's `conj`/`mul_conj_self_vendored` carry it.
- 6 (index forms of `Γ`): used in the (2.3) test.
- 10–13 (the `Cl(0,2)` example; vector/spinor "confusion" `χ̃ = vψ`): 10 is the rule used in (2.2); 11–13 are not
  tested.
- 15–17 (`Tri(𝔻)` preserves `T`; reflections `v′ = −u v u⁻`): not tested alone.
- 20 (`T` is anti-invariant under a single generalized reflection): not tested.
- 21 (dualizing: `v = (ψχ)~/|ψχ|²`): not tested.
- 22 (twistor incidence `ψ = ṽ χ̃`): not tested.
- 23, 24, 27 (`t^{uw}` as four reflections): 24 is the form tested with (3.4).
- 26 (canonical `t : (v, ψ, χ) ↦ (ψ, χ, v)`): tested; it preserves `T`.
- 28–32 (rotations, rotors, the `tri(𝔻)` condition): not tested.
- 33 (`tri(ℂ) = u(1)²`, `tri(ℍ) = su(2)³`, `tri(𝕆) = so(8)`; split forms): dimensions 2, 9, 28 enter the
  magic-square count.
- 34 (`su(3), sp(3), f₄, sl(3), sp(6,ℝ), f₄(4)` as `tri + 3𝔻`): tested as the first row of the magic square:
  8, 21, 52.
- 36–45 (§4.1 `su(3)`): the `M` table, brackets, root vectors, `T` for `ℂ`, inner triality `g_t`, the 120° triality
  matrix on root coordinates, decomposition: not tested (standard `su(3)`).
- 47–63 (§4.2 `sp(3)`): brackets, Pauli representation, `R⁰_p`, triality as permutation matrix, `sp(6,ℝ)` real
  structure: not tested.
- 65, 67–72, 74–79 (§4.3 `f₄`): `Cl(0,8)` matrices, triality on `so(8)` bivectors, compositional brackets, `f₄(−20)`
  conjugation, `F₄` reflection matrices, real structure: not tested.
- 80 (`t^{cd}_{ab} = (½Γ^c Γ̄^d)_{ab}`, the 28×28 `so(8)` triality): tested. With the factor ¼ for unordered pairs it
  is orthogonal, `t³ = 1`, trace 7, so its fixed space has dimension 14 = `g₂`, as the text says.
- 81 (`t₁`, `t₂`): the two blocks of (5.1), in Lean as `triNum`'s rows.
- 82 (Cartan changes `c₁`, `c₂` toward `sp(3)` and `su(3)` triality): not tested.
- 86–92 (§5 compound Clifford algebra of `𝔻′ ⊗ 𝔻`; magic square; `e₆, e₇, e₈` compound decompositions): the
  magic-square dimensions were tested, giving the table `3 8 21 52 / 8 16 35 78 / 21 35 66 133 / 52 78 133 248`. The
  Clifford products 86–89 are not tested.
- 94–98 (Θ eigenspaces, real and imaginary pairs, triples `V^{I,II,III}`, the 3-symmetric space, the `su(3)`, `sp(3)`
  and `f₄` Θ-algebras): dimension counts for `f₄`, `e₈`; the rest not tested.
- 101 (the graviGUT `so(3,11) + 64 + 14` inside `e₈(−24)`): dimension 155, not tested further.
- 103–107 (`e₆` basis, brackets, triality; `e₆ = so(10) + u(1) + 16 + 16̄`; Standard Model branching): not tested.
- 110–116 (`e₇` basis, brackets, triality, `so(12)`, `e₇ = so(12) + su(2) + 2⊗32`, `g₀`, `g₁`): dimension checks
  only (66 + 3 + 64 = 133; `g₀ = 45 + 3 + 1`).
- 117, 119–121 (`e₈` from two `f₄`'s, brackets, triality, Cartans): 117 counted (248); 119–121 not tested.
- 124–126 (continuous Wick rotation `S_θ = e^{iθγ₄γ₁₅/2}`, `S_E`): not tested.
- 128–131, 133 (five-grading; Θ mixing fermions and mirrors by a 120° rotation in 64 planes; the `γ_{x 15}, γ_{x 16},
  γ_{x 4}` rotation): not tested.
- 134, 139 (`w = (γ₁ + Q⁻₁ + Q⁺₁)/√3`, `t = exp(−(2π/3) ad_w)`): not tested.
- 135 (`Aut(𝔻)`: `ℤ₂, SO(3), G₂`; split `SO(1,2), G₂(2)`): standard. The record has `|G₂(𝔽₂)| = 12096`
  (`RH.GluedGenus.g2F2Order_eq`).
- 136 (`t = −½(e₀ + e₁ + e₂ + e₃)`, `t³ = e₀`, `t e₁ t⁻ = e₂ → e₃ → e₁` on `ℍ`): tested.
- 137 (`Ad_t` on Lisi's `𝕆`): tested. It is an automorphism of the paper's `𝕆` and of order 3, and its matrix agrees
  with the paper's row for row. In the tree's table the same literal `t = −½(1 + e₁ + e₂ + e₃)` gives an order-3
  automorphism that does **not** permute the 240 octavians (`2t ∉ Omega`, since `{0,1,2,3}` is not one of the 14
  octavian quadruples there). With a unit octavian of real part `−½` it does. Lean: `tOct = 2t` for
  `t = −½(1 + e₁ + e₃ + e₅)`, `tOct_mem`, `adOct_mem`, `adOct_cube` (kernel), `tQ_cube`, `adQ_mul`. That
  automorphism fixes a 2-dimensional subspace; (5.1) fixes a 4-dimensional one, so they are different classes of
  order-3 elements of `W(E8)`.
- 138 (`Ad′_t` on `𝕆′`): tested. It is an automorphism of order 3, with the matrix as printed. The split-quaternion
  `t′ = −½(e′₀ − √3 e′₂)`: tested; `t′³ = 1`, and it turns the `e′₁–e′₃` plane by 120°.

## What the paper gives the record

1. **The missing generator for the octavian rung's degree-8 question.** Tom's direction (2026-12-20,
   `turok_cm_hartnoll_mp/NOTES.md`) asked for the 1-dimensionality of the degree-8 harmonic `W(E8)`-invariants, with
   "`W(D8)` alone leaves 3 dimensions". Lisi's (5.1) is an explicit element of `W(E8)` outside `W(D8)`. It acts on the
   record's own shells (`RH.E8Anisotropy.e8ShellDbl`) and keeps every shell sum (`sum_e8ShellDbl_tri`). It cuts the
   six `W(D8)`-invariant forms of degree 8 to exactly `c₀ p₂⁴ + c₁ H₈` (`d8Form_tri_fixed_iff`).
   - `H₈ = p₂²p₄ − (8/5) p₂p₆ − p₄² + (12/7) p₈ − 96 x₀⋯x₇`, and `P8 = (45/2) p₂⁴ − 210 H₈` (`P8_eq`, `P8_tri`).
   - Sage: of the 3-dimensional space of `W(D8)`-invariant harmonics, `t` fixes exactly one line, and it is spanned by
     the record's `P8 = Σ_roots (r·x)⁸ − 30|x|⁸` (from `scratch/delta_harmonic_e8.py`). `P8` is harmonic; `H₈` is not,
     since `P8 = (45/2) p₂⁴ − 210 H₈` and `p₂⁴` is not. So in span{`p₂⁴`, `H₈`} the harmonic line is `P8`. The
     Laplacian is not formalized here, and the equality of the Lean `P8` with the root sum is a Sage check.
2. **`E8`'s degree-8 defect at every `n`.** `∑_{S_n} (y₀ − y₁ + y₂ + y₃)⁸ = 256 ∑_{S_n} y₀⁸`
   (`e8ShellDbl_moment_tri`) and one more triality relation, with `W(D8)` symmetry of shell sums, `|y|⁸ = (8n)⁴` and
   the harmonic theta series, give `D(n) = −(3/2) τ(n)` for every `n` (`RH.LisiTriality.e8_defect_eq_tau_all`;
   `E8Anisotropy` had `n ≤ 3`). See `NOTES.md`.
3. **§11 on the record's octavians.** An order-3 `G₂`-automorphism of the octavian ring (`adOct_mem`). This is the
   octonion-side face of the same triality: the record's `RH.HawkingPage.triality` is the order-2 glue isometry
   between the `D₄` vector and spinor classes, and this is an order-3 automorphism of the ring itself.

Not in the record and not built: the Clifford/spinor machinery of §§2–4 as Lean, the `f₄`/`e₆`/`e₇`/`e₈` brackets, the
real forms and Wick rotation of §9, and the physics assignments (§10).
