# Arkani-Hamed's papers, read whole: what each states, and what it meets in the tree

Tom, 2026-12-28: "should we dig in deep into Nima's work and do a through deep dive page on the viewer and start to link more stuff";
"you need to read nima's important work in full".

One section per paper, written after reading it from the first page to the last. "In Lean" names a theorem of the tree. "By hand" is a
computation made while reading and not in Lean.

## The Amplituhedron (Arkani-Hamed, Trnka 2013, arXiv:1312.2007, 36 pp.)

- §3, (3.7)-(3.10), pp. 7-8: `A_{n,k,m}(Z)`, `Y = C Z`, `C` in `G₊(k, n)`, `Z` in `M₊(k + m, n)`. In Lean: `RH.PositiveGeometry.amplituhedron`.
- §4, (4.4)-(4.5), pp. 9-10: `⟨Y i i+1 j j+1⟩ > 0`; full rank follows, for even `m` and positive `C`. In Lean: `bracket_four_nonneg`,
  `bracket_four_pos`; `finrank_of_mem` has every `m` and nonnegative `C`.
- §5, (5.2), p. 11: the cells `(1 i i+1 j j+1)` for `k = 1`, `m = 4`, the BCFW form of the NMHV tree. In Lean: `BlockCanonicalFour.canonical4`,
  `BCFWFour.bcfw_eq`, `PositiveFour.canonical4_pos`.
- §6, pp. 12-13: the form with logarithmic singularities on all boundaries; the area of the dual polygon. In Lean for the polygon: `Tri.form_eq`.
- §7, pp. 13-15: the superamplitude: `Y → Y₀`, the last `k` entries of `Z` are `φ · η`, integrate over `φ`. Weight zero only for `N = 4`. Not in Lean.
- §8-9, pp. 15-18: loops. Hiding adjacent pairs of columns gives 2-planes `D₍ᵢ₎` with every stack `(D₍ᵢ₁₎, …, D₍ᵢₗ₎, C)` positive.
- §10, (10.4)-(10.6), pp. 18-19: one loop, `k = 0`: `AB = D Z`, `D` in `G₊(2, n)`, `Z` positive in 4 dimensions; cells `[1 i i+1; 1 j j+1]`.
  **This is the tree's `amplituhedron 2 2 Z`.** So `finrank_of_mem` says `AB` is a line, and `bracket_two_nonneg`, `bracket_two_cyclic_nonneg`
  at `k = 2` are the loop poles `⟨AB i i+1⟩ ≥ 0`. The viewer page's "everything here is for tree diagrams" is wrong as it stands.
- §11, pp. 21-23: locality and unitarity: on `⟨Y i i+1 j j+1⟩ = 0` positivity makes `C` block triangular, `k_L + k_R = k − 1`; the single cut is the forward
  limit. Checked in the paper by examples, not proved there. Not in Lean.
- §12, (12.1)-(12.3), pp. 23-24: four particles at `L` loops: `D₍ᵢ₎ = [1 xᵢ 0 −wᵢ; 0 yᵢ 1 zᵢ]`, all positive, and for every pair
  `(xᵢ − xⱼ)(zᵢ − zⱼ) + (yᵢ − yⱼ)(wᵢ − wⱼ) < 0`. By hand: the 4 × 4 minor is minus that sum, and the sum is `RH.PositiveGeometry.interval` between the
  points `(x, y, w, z)`. So the all-loop four-particle amplituhedron is `L` positive points of a (2,2) space-time, every pair with interval of one sign,
  never light-like. (12.5): on `w = 0` the points are ordered, `x` up and `z` down, and the form is the ladder diagram.
- The paper calls the link between the shape and the amplitudes a conjecture with many checks (p. 4), and says a dual amplituhedron and a non-perturbative
  question are missing (p. 30).

## Kerr Black Holes as Elementary Particles (Arkani-Hamed, Huang, O'Connell 2019, arXiv:1906.10100, 6 pp.)

- (4)-(8), p. 2: Kerr-Schild `g = η + k k φ`. `φ_Schw = r₀/r`, `φ_Kerr = r₀ r/(r² + a² cos²θ)`; the shift `z → z + i a` is `r → r + i a cos θ`, and
  `φ_Kerr` is the real part of `r₀/(r + i a cos θ)`.
- (1), (24), pp. 1, 4: the minimally coupled three-particle amplitude of spin `S`; as `S → ∞` with `ħS` fixed the spin factor becomes `e^{± q·a}`, `a = s/m`.
- (26)-(28), p. 4: the ratio of the two `x` factors is `e^w`, `w` the rapidity; the electromagnetic impulse carries `Σ_± e^{±(w − q·a)}`.
- (35), p. 5: gravity squares the `x` factors: `w → 2w`, **with the spin factor `e^{± q·a}` unchanged**.
- Compare `RH.DoubleCopy`: `gravity_vacuum` is the rapidity doubled, as here at `a = 0`; `gravity_matter` doubles the angle too (`2q cos 2θ`). The paper's
  spin exponent does not double. So the tree's identity matches the spinless part of the paper, not the spin part. Say so wherever the two are put together.
- p. 6: three-particle amplitudes are real only in signature `(2, 2)`; the authors ask for the Kerr statement there. In the tree the positive data of
  `positive_never_light` are in that signature.
- Limits stated by the paper: leading order in the coupling, a light probe in a heavy background.

## Cosmological Polytopes and the Emergence of Time(s) (Arkani-Hamed, Figueiredo, Glew, Vazão, 30 Nov 2026, arXiv:2611.41424, 7 pp.)

- (7)-(9), p. 3: incidence coordinates `p_v = x_v + Σ_{e∋v} y_e`, `q_e = −2 y_e`; the cone of the cosmological polytope is spanned by `P_v − Q_e`, `Q_e`, `P_v' − Q_e`.
- (11)-(12), p. 3: the dual cone is `0 ≤ τ_e ≤ τ_v, τ_v'`, and `Ψ_G = ∫ e^{−p·τ_v − q·τ_e} ∏ Θ(τ_v − τ_e)`. By hand for two sites: `1/(p₁ p₂ (p₁ + p₂ + q))`,
  that is `1/((x₁ + y)(x₂ + y)(x₁ + x₂))`.
- (14)-(15), pp. 3-4: integrating the edges gives the propagator `(e^{−y|τ−τ'|} − e^{−y(τ+τ')})/2y` and the usual time integral. Time is the vertex variable of the dual cone.
- (16)-(17), p. 4: integrating the vertices gives a second time, on the edges, with `max` in the exponent: the tropical form of the graph associahedron.
- (19)-(20), p. 4: smallest vertex time: vertex deletion for the connected part. **(21), p. 5: smallest edge time: `Ψ_G = (1/E_tot) Σ_f Ψ_{G∖f}`. This is the recursion
  that defines `RH.PositiveGeometry.Diagram.psi`** (a sum over `cuts`, divided by the energy).
- p. 5: the chain of `n` sites with equal energies grows like `(2/(x j_{2y/x,1}))^{2n}`, `j` the first zero of a Bessel function.
- **p. 6: the cosmohedron's canonical form "does not give directly the wavefunction".** The tree's open item "the wavefunction read off the cosmohedron as its canonical
  form" (`docs/record/open.md`, the amplituhedron page) has to be reworded after reading 2412.19881.
- Not in Lean: the Laplace integral (12) for a tree diagram, equal to `psi`.

## Cosmological Polytopes and the Wavefunction of the Universe (Arkani-Hamed, Benincasa, Postnikov 2017, arXiv:1709.02813, 69 pp.)

- (2.15)-(2.16), p. 10: the residue at zero total energy is the flat-space amplitude. (2.41), p. 18: `E_tot ψ = Σ_e` (cut the edge, give its energy to both ends). In
  Lean: `Diagram.psi`, `residue_tendsto` for every tree diagram.
- (2.56), p. 24: a second recursion: collapse an outer site, two terms, one spurious pole `y² − x²`. Not in Lean.
- §3, pp. 28-32: the definition. A triangle for each edge, two of its sides may be glued at midpoints, the third never; hull of `x + x' − y`, `x + y − x'`, `x' + y − x`.
  p. 28-29: the three sides are past, future and space-like. Not in Lean.
- (3.16)-(3.17), pp. 37-38: one facet for each connected subgraph, `Σ x_v + Σ y_e` over the edges leaving it.
- §3.3, (3.24), pp. 41-43: for a tree the scattering facet is a simplex with `2E` vertices, so the residue is one product of propagators: the geometric reason for `residue_tendsto`.
- §4, pp. 43-48: old-fashioned perturbation theory triangulates the dual without new vertices; the time integral uses the outside points `Y_e`, hence `1/y`.
- §7, (7.5), (7.10): integrated in `dS₄` the two-site graph is a dilogarithm; the symbol of any graph is read off paths through projections of the polytope (stated, not proved there).
- p. 66: one polytope for one graph; combining graphs is left as the large open question. The cosmohedron is the later answer.

## Hidden zeros and the unity of colored scalars, pions and gluons (Arkani-Hamed, Cao, Dong, Figueiredo, He 2023, arXiv:2312.16282, 57 pp.)

- (2.4), p. 5: the mesh: `c_{ij} = X_{ij} + X_{i+1,j+1} − X_{i,j+1} − X_{i+1,j}`, `c = −2 p_i·p_j`. (2.6)-(2.7): at 4 points a segment, at 5 a pentagon.
- §3.2, (3.8), pp. 14-16: set every `c` in a maximal causal diamond to zero and the `Tr φ³` amplitude vanishes; turn one back on and it is
  `(1/X_B + 1/X_T) × A_up × A_down`. Reason: the associahedron is a Minkowski sum and collapses. Proved there from the polytope and again from the string integral.
- (6.2)-(6.3), pp. 22-23: `u_{ij} = z_{i−1,j} z_{i,j−1}/(z_{ij} z_{i−1,j−1})` and `u_{ij} + ∏_{crossing} u = 1`. (6.10): four points is the Beta function `Γ(X)Γ(Y)/Γ(X + Y)`, zero
  when `X + Y` is a whole number `≤ 0`.
- (7.1)-(7.2), §7.1, pp. 32-35: `X_ee → X_ee + δ`, `X_oo → X_oo − δ` is the only shift that keeps every `c`: `δ = 0` scalars, `0 < α'δ < 1` pions, `α'δ = 1` scalars with gluons.
- p. 48: that the zeros determine the amplitude is an experiment (`n = 5, 6, 7`; pions `6, 8`), not a theorem.
- By hand, against the tree: with unit boundary minors the three-term Plücker relation gives `1 − u_{ij} = 1/(z_{ij} z_{i−1,j−1})`. So each triangulation, a whole point of `Gr₊(2, n)`
  (`exists_unique_tri`), is a rational point inside the string's moduli space, and Conway and Coxeter's frieze rule is the multiplicative form of the mesh (2.4). At the regular
  pentagon all `u` are equal, `u + u² = 1`, `u = 1/φ`. Not in Lean.

## Correlators are simpler than wavefunctions (Arkani-Hamed, Glew, Vazão, Dec 2025, arXiv:2512.23795v4, 8 pp.)

- (3)-(6), p. 1: the wavefunction integrates over half of time with `G_BB = (e^{−y|t−t'|} − e^{−y(t+t')})/2y`; the correlator over all of time with `e^{−y|t−t'|}/2y`.
- (13)-(15), p. 2: poles with `2y` are gone. (16): at tree level the residue is amplitude times shifted correlators.
- (32)-(33), p. 4: near zero total energy the leading term is `(2/Σx) ∏ 2/y_e` and **the next term is zero**, because the integrand is odd in time. (35): the term after is a
  differential operator on the amplitude. The vanishing holds at every pole (p. 5).
- By hand, one prime: at whole times, `y = σ log p`: the half-time sum is `1/(1 − p^{−s})`, Euler's factor, `= 1/ε + 1/2 + ε/12 + …`; the full-time sum is
  `Σ_k e^{−y|k|} e^{ikθ} = sinh y/(cosh y − cos θ) = (1 − p^{−2σ}) |1 − p^{−s}|^{−2}`, at `θ = 0` `coth(y/2) = 2/ε + 0 + ε/6 + …`. To be matched with `DensityFabric` by name.

## Binary Geometries, Generalized Particles and Strings, and Cluster Algebras (Arkani-Hamed, He, Lam, Thomas 2019, arXiv:1912.11764, 8 pp.)

- (1), (3), pp. 1-2: for each facet `a` a variable `u_a` with `u_a + ∏ u_b^{b||a} = 1`; `n` dimensions of solutions for a Dynkin diagram of rank `n`; when `u_a = 0` every incompatible `u_b` is 1, over ℂ too.
- (6), p. 3: type A: the `u` are cross-ratios `(ad)(bc)/((ac)(bd))` of a point of `G(2, n)`; positive ones are `G₊(2, n)` modulo the torus, the open string's moduli space.
- (15), p. 5: `((1 − u_{ij})/u_{ij}) ((1 − u_{i+1,j+1})/u_{i+1,j+1}) = (1 − u_{i,j+1})(1 − u_{i+1,j})`: the Y-system.
- p. 4: type `D₄` has 50 vertices, facets 12 `A₃` and 4 cubes; type `D_n` is the one-loop integrand of cubic scalars. The tree's `Gr(3, 6)` seed is `D₄` (`gr36_star`), `Gr(3, 7)` is `E₆`, `Gr(3, 8)` is `E₈`.
- §VI, p. 6: points over `𝔽_q`: type `A_{n−3}`: `(q − 2)(q − 3)…(q − n + 2)`; `|N(−1)|` counts the real pieces, `|N(1)|` the saddle points. `G₂` and `D₄` depend on `q mod 3`. Stated there, proofs in 2005.11419.
- Compare `tori_eq_moment`: it counts the toric variety of the associahedron, a different space with the same faces. At the pentagon `q² + 3q + 1` against `(q − 2)(q − 3)`.

## The String Landscape, Black Holes and Gravity as the Weakest Force (Arkani-Hamed, Motl, Nicolis, Vafa 2006, hep-th/0601001, 20 pp.)

- (19) and I-III, p. 10: a conjecture: some charged state has `M/Q ≤ 1`, the ratio of a large extremal black hole. Form I fails in string theory; II and III stand as conjectures. Evidence, not proof.
- (20)-(25), pp. 12-14: heterotic string on a torus: charges are an even self-dual lattice of signature `(22, 6)`; the light state is a vector with `Q_L² − Q_R² = 2`, a root.
- (30), p. 16: `M² = Q² − 2a/5` at first order in the coefficient `a` of `(F²)²`, and `a > 0` is what causality asks.
- Tree: searched `weak gravity`, `extremal`; no statement of the conjecture. The meeting point is the lattice: `e8_roots_card_vendored`, `gluedG` (Leech, rootless).

## Unwinding the Amplituhedron in Binary (Arkani-Hamed, Thomas, Trnka 2017, arXiv:1704.05069, 42 pp.)

- §2, pp. 3-7: project the data through `Y`: `⟨Z_a1 … Z_am⟩ = [Y Z_a1 … Z_am]`. For `m = 2`, `k = n − 2 = 2` the boundary inequalities do not suffice: `[Y13][Y24]` is fixed, not its two signs (2.1).
- (5.1), p. 13: `m = 1`: `⟨1⟩, …, ⟨n⟩` has exactly `k` sign flips. **(5.6), p. 14: `m = 2`: `⟨i i+1⟩ > 0` and `⟨12⟩, …, ⟨1n⟩` has exactly `k` sign flips.** (5.13), p. 15: `m = 4`: the same with `⟨123i⟩`.
- §5, pp. 13-16, is titled "The Amplituhedron As Binary Code". None of the titles arXiv lists under his name (151 on 2026-12-28) has the word "code". In Lean on the zeros of L-functions: `RH.ArkaniHamedJoin.block_flips_two`, `block_flips_four`, `block_word`, and at `m = 4` `block_word4`.
- (3.9), p. 11: winding number `⌊(k+1)/2⌋` for `m = 2`. Proved for `n = k + m`, checked numerically otherwise.
- §5.3, p. 18: `k` is the largest number of flips positive data allow. In Lean: `RH.ArkaniHamedJoin.flips_le`. §5.4, pp. 18-19: `Y = C Z` gives the right flips. In Lean, by another proof, for `m = 2` and `m = 4`: `flips_two`, `flips_four`. **The converse, right flips imply `Y = C Z`, is left open there (p. 40).**
- §6, pp. 19-22: factorization, `k_L + k_R = k − 1`, from the flips.
- §8, p. 26: one loop is the intersection of the `m = 2`, `k + 2` and the `m = 4`, `k` tree amplituhedra; "1-loop (same as m=2 tree)" at `k = 0` (pp. 26-27). So the tree's `amplituhedron 2 2 Z` is the one-loop
  object, as found by hand from 1312.2007. Loops with each other: `⟨(AB)_i (AB)_j⟩ > 0` only.
- (10.11), p. 32: the `m = 2` form for any `k` is the `k`-th power of the `k = 1` form over `k!`. Stated, not proved there. The `k = 1` form is the polygon of `Tri.form_eq`.
- p. 36: planes with `⟨L_i L_j⟩ > 0` for every pair are proposed as the geometry of correlation functions; no form is known.
- **Against the tree** (now in Lean: `plane_bracket`, `helicity_is_index`, `amplituhedron_index`): in two dimensions scale the vectors so that `⟨i i+1⟩ = 1`. Then `z_{j+2} = c_j z_{j+1} − z_j`, a chain of lenses, and `⟨z_0 z_j⟩` is the height `solR c j` of its ray.
  `RH.LensSturm.chain_index` counts the sign changes of the heights as the negative squares of the chain's form. So the helicity sector `k` is a Morse index; a triangulation's row, once round, has `k = 1` (`tri_index_one`).

- Re-read whole 2026-12-29 for the codes (Tom: "CAN YOU FUCKING READ NIMA's papers on this"). What bears on the codes:
  - §7, (7.1)-(7.4), pp. 22-23: the `m = 1` amplituhedron is triangulated by the slots of its flips: the cell with flips at `i₁ < ⋯ < i_k` is
    `Y = ∏ (Z_{iα} + x_α Z_{iα+1})`, `x_α ≥ 0`, with form `∏ dlog x_α`; the full form sums over `1 ≤ i₁ < ⋯ < i_k ≤ n − 1`. So the cells of `A_{n,k,1}` are the
    words of weight `k` in `F₂^{n−1}`, the flip words. `m = 2`, (7.5)-(7.7): the same with the slots of `⟨12⟩, …, ⟨1n⟩`. "Starting with `m = 3, 4`, there
    isn't a simple relation between the image of a particular cell of `G₊(k, n)`, and any one sign pattern" (p. 24).
  - §11, p. 33: `Z_a → (−1)^a Z_a` turns every agreement of consecutive signs into a flip and back, so `k → n − m − k`: on flip words it adds the all-ones
    word. The second `Z₂` is `Z → W = (Z_{a−1} Z_a Z_{a+1})` at the same `k`, (11.1)-(11.3), proved by the shifted-row Plücker argument of §5.
  - §15, p. 40: equivalence of the flip definition with `Y = C Z` is left open (the tree has the forward direction, `flips_two`, `flips_four`).
  - The paper never mentions error-correcting codes; "binary code" is the sign-flip description. By hand, against the tree (now in Lean,
    `Dec29/AmplituhedronCodes`): with 8 brackets the flip words have length 7, the cells with `k ≤ 1` are the Hamming ball of radius 1, `8 = 2³`, and the
    16 words of the Hamming code tile all 128 flip words by translates of it; with 24 brackets the cells with `k ≤ 3` are `1 + 23 + 253 + 1771 = 2048` words
    and the 4096 Golay words tile `2²³`. Both codes contain the all-ones word, so §11's parity is a translation by a codeword.

## Scattering Amplitudes and the Positive Grassmannian (Arkani-Hamed, Bourjaily, Cachazo, Goncharov, Postnikov, Trnka 2012/2014, arXiv:1212.5605v2, 142 pp.)

Read whole 2026-12-29, text of all 17 sections (the figures are not in the text).

- §2, pp. 7-19: on-shell diagrams glued from the two three-particle amplitudes (2.12); BCFW bridge (2.18)-(2.19) adds `dα/α`; all-loop recursion (2.26);
  merger, square move (2.29), bubble deletion (2.36). The one-loop four-particle integrand is `dlog α₁ ⋯ dlog α₄` times the tree (2.33), (2.35).
- §3, pp. 20-27: left-right paths give a decorated permutation, `a ≤ σ(a) ≤ a + n`, `k = (1/n) Σ (σ(a) − a)`; mergers and square moves keep it; a BCFW bridge
  is an adjacent transposition (3.9); reduced iff faces − 1 = number of bridges.
- §4, pp. 28-46: a white vertex is `W ∈ G(1, 3)`, a black one `B ∈ G(2, 3)`; `k = 2n_b + n_w − n_I` (4.35), `dim = n_F − 1` (4.42). **§4.4, (4.43)-(4.47): gluing
  is amalgamation, two operations: direct product, minors multiply (4.45); projection, identifying legs `A, B`, `(a₁⋯a_k)|_Ĉ = (A a₁⋯a_k)|_C + (B a₁⋯a_k)|_C`
  (4.47).** Boundary measurements are sums over paths of edge weights (4.57); face variables, `∏ (−f_i) = 1`; the square move is a cluster `X` mutation (4.68).
- §5, pp. 47-60: the positroid stratification by ranks of cyclically consecutive columns; `σ(a)` is the first column with `c_a ∈ span{c_{a+1}, …, c_{σ(a)}}`;
  `dim = Σ r[a; σ(a)] − k²` (5.9); Grassmann necklace (5.11). Positive part = all ordered minors positive; twisted cyclic symmetry (5.18). **Amalgamation
  preserves positivity, (5.23)-(5.24).** Signed bridge shifts (5.30) make the bridge coordinates positive.
- §6, pp. 61-65: boundaries are transpositions that remove one crossing of hooks (6.2); the poset is Eulerian; `∂² = 0` only mod 2, a signed `∂` is
  "an open and important problem" (p. 64).
- §7, pp. 66-69: the top form is `d^{k×n}C / ((1⋯k)(2⋯k+1)⋯(n 1⋯k−1))` (7.4), equal to `∏ dlog α` (7.5), checked by the Jacobian (7.11)-(7.14).
- §8-9, pp. 70-79: twistors make `SL(4|4)` manifest (8.15); momentum twistors, `Ĉ = C·Q` maps consecutive chains to consecutive chains (8.24), `σ̂(a) = σ(a−1) − 1`
  (8.25), the Parke-Taylor factor is the Jacobian (8.26); positive diffeomorphisms at quadratic order are the level-one Yangian generators (9.7)-(9.12).
- §10-12, pp. 80-93: `Γ_m(C)`, the number of points of `C ∩ Z^⊥`, by the recursion over distinguished boundaries (10.6); the four-mass box has `Γ₄ = 2`; residue
  theorems give all identities (11.1); NMHV invariants are the 5-bracket (12.1); 14 cyclic classes of N²MHV invariants, 24 classes of identities (Tables 1-3).
- **§13, pp. 94-100: (1+1) dimensions: a blown-up four-point vertex is `C = (1₂ | R₁₂)` (13.3), a diagram is `C = (1_n | R)` (13.4), Yang-Baxter from moves
  (13.6). ABJM: the vertex is a null 2-plane in `G(2, 4)`, `C·C = 0` (13.9), `C = (1 0 is ic; 0 1 ic is)` (13.10), `n = 2k` always; external data is a point of
  the null Grassmannian because `Σ λ_a λ_a = 0` (13.13); gluing projects relative to `c_A + i c_B`, (13.23); amalgamation keeps every minor relation of a null
  plane (13.24), so gluing null `G(2, 4)`s gives the null Grassmannian `G(k, 2k)` with measure `∏ dlog z_v` over vertices (13.25); top measure (13.26); every
  diagram is `C = −i(i1_k | R)` with `R ∈ SO(k)` (13.30), built from rotations in 2-planes, Euler angles; the square move is Yang-Baxter.**
- §14, pp. 101-105: for `N < 4` the measure gains `J^{N−4}`, `J = det(1 − A)` (14.7), the ultraviolet singularities; `J` is regular on the positive part.
- §15, pp. 106-117: the dual of an on-shell diagram is a quiver (15.1); square move = Seiberg duality = Fomin-Zelevinsky mutation (15.12); cluster `A` and `X`
  coordinates (15.14)-(15.15); **cluster amalgamation (15.23)-(15.27): direct product of seeds, then reduce along a pair of frozen vectors `f_a + f_b`, defrost
  if integral.** Positive cluster varieties and their quantization (15.28)-(15.31).
- §16, pp. 118-137: diagrammatic proof of BCFW (16.1); number of BCFW terms (16.8), (16.22); every integrand is a wedge of dlogs (16.24), so MHV amplitudes
  are pure of weight `2L` (16.25); elliptic functions from N³MHV at ten points (16.26).
- §17, pp. 138-141: totally positive `n × n` matrices are `C = (1_n | M) ∈ G₊(n, 2n)` (17.1); six dimensions gives a null symplectic Grassmannian (17.4).
- **Against the tree** (in Lean, `Dec29/AmplituhedronCodes/NullGrassmannian.lean`): over `F₂` a null `k`-plane in `F₂^{2k}` is a self-dual binary code. The
  gauge (13.30) at `F₂`, where `i = 1`: `(1 | R)` is null iff `R Rᵀ = 1`. The tree's Golay generator `golayGen` is literally `(1₁₂ | A)` with `A Aᵀ = 1`; the
  Hamming code is `(1₄ | B)` after one swap of coordinates, `B` the transvection `x ↦ x + (Σx)·1` followed by a reversal. The vertex (13.10) over `F₂` has
  `c + s = 1`, so it is the identity or the swap, and gluing vertices builds only permutation `R`: the E₈ code is not an on-shell diagram over `F₂`. Huang–Wen's
  branch relation `M_σ / M_σ̄ = ±i^k` becomes at `F₂` `Δ_σ = Δ_σ̄`: an information set's complement is one. Gluing two legs (13.23) at `F₂` keeps a self-dual code self-dual
  with one dimension less (`Glue.lean`, `glue_selfDual`). The tree's own gluing is §15.3 cluster
  amalgamation: `GrassmannCluster.Seam` (`grid 2 4` is two `grid 2 2` and a seam, `E₈` is two `D₄` and a glue).

## Cosmohedra (Arkani-Hamed, Figueiredo, Vazão 2024, arXiv:2412.19881, 55 pp.)

- (4)-(5), p. 6: `Ψ = Σ over Russian dolls ∏ 1/perimeter`. (7): the recursion by cuts, for a sum over graphs. In Lean for one graph: `Diagram.psi`, `leaf_formula`.
- (16)-(18), pp. 12-14: faces are the nested subpolygons; a facet is a product of smaller cosmohedra and a graph associahedron.
- (20)-(26), p. 19: the inequalities `Σ_{c∈C} X_c ≥ ε_C`, `ε_C = Σ δ_P`, `δ_P + δ_P' < δ_{P∩P'} + δ_{P∪P'}`. The tree's choice is one of these (`bfun`, from 2603.03425).
- p. 21: f-vector at 6 points `44, 114, 72`, as on the viewer page. p. 18: not a simple polytope.
- **§8, (34)-(35), pp. 23-25: the wavefunction is not the canonical form of the cosmohedron.** Blow it up to the simple "permuto-cosmohedron"; give each facet `C` the function `1/X_C`, a sum of products of two
  poles over neighbouring polygons; take the canonical function and keep only the terms with simple poles; divide by the total energy. Called a claim; worked out at 5 points and for one pair of vertices at 6 points.
  p. 37: the authors ask what this means and whether a larger shape has one pole for each facet.
- §10, pp. 32-36: the correlahedron for the full correlator: associahedron at the top, cosmohedron at the bottom, one more dimension. Checked at `n = 6`, vertex counts to `n = 8`.

## To come back to (abstract read, paper not read)

Tom, 2026-12-28: "lets get the important one and work we can come back to the other ones later".
Downloaded: 1212.5605 positive Grassmannian; 0907.5418 duality for the S-matrix; 1412.8478 positive amplitudes; 2012.15849 EFT-hedron; 1812.07739 positive geometry of CFT; 2109.13937 causality
and weak gravity; 2201.11575 unitarity of string amplitudes; 2401.00041 scaffolded gluons; 2309.15913, 2311.09284 all-loop counting; 2412.21027 cut equation; 2405.09608 splits; 1912.08707 stringy
canonical forms; 2003.03904, 2005.11419 configuration spaces; 2512.24870 finite representation type (Rogers dilogarithms); 1811.00024 cosmological bootstrap; 1811.01125 scattering facet; 2312.05300
kinematic flow; 1503.08043 cosmological collider; 1712.09991 one-loop integrals; 2012.04208 celestial amplitudes; 0808.1446 simplest quantum field theory; 2606.28280 hydrotope.
On disk: 1709.04891 all masses and spins (`intake/raw/thesis_other/Refs/notes/arkani_onshell.md`), 1703.04541 positive geometries, 1711.09102 scattering forms, 2603.03425 combinatorics of the cosmohedron
(the last three were used for `Dec25/PositiveGeometry`; not re-read this time).
