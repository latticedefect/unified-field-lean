# Positive geometry

The amplituhedron, the cosmohedron, the associahedron and the Grassmannian.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [The amplituhedron](https://latticedefect.github.io/unified-field-lean/amplituhedron.html) and
[Arkani-Hamed](https://latticedefect.github.io/unified-field-lean/arkanihamed.html), his papers against the Lean.

**On this page**

- [The amplituhedron](#the-amplituhedron)
- [The amplituhedron's defect is the class number's angle weight](#the-amplituhedrons-defect-is-the-class-numbers-angle-weight)
- [The cosmohedron is a polytope, and its faces are the Matryoshkas](#the-cosmohedron-is-a-polytope-and-its-faces-are-the-matryoshkas)
- [The amplitude is the residue of the wavefunction of the universe](#the-amplitude-is-the-residue-of-the-wavefunction-of-the-universe)
- [The faces of the associahedron count the Hecke gap](#the-faces-of-the-associahedron-count-the-hecke-gap)
- [Arkani-Hamed's poles are Penrose's light cone](#arkani-hameds-poles-are-penroses-light-cone)
- [Every tree diagram is a bench of Penrose's lenses](#every-tree-diagram-is-a-bench-of-penroses-lenses)
- [The Grassmannian](#the-grassmannian)
- [His k is a Morse index, and his loops are events](#his-k-is-a-morse-index-and-his-loops-are-events)
- [His binary code is the Hamming code at eight brackets and the Golay code at twenty-four](#his-binary-code-is-the-hamming-code-at-eight-brackets-and-the-golay-code-at-twenty-four)

## The amplituhedron

Arkani-Hamed and Trnka's tree amplituhedron as a definition (`RH.PositiveGeometry.amplituhedron`), and three theorems
about it. It is a set of `k`-planes, for every `k`, `m` and `n ≥ k + m`, from the positivity of the maximal minors of
the external data alone (`finrank_of_mem`). Locality from positivity: the brackets `⟨Y i i+1 j j+1⟩`, where the planar
amplitude has its poles, are nonnegative on it (`bracket_four_nonneg`). For a polygon the canonical form is the same
for every triangulation (`Tri.form_eq`).

## The amplituhedron's defect is the class number's angle weight

The points of the positive Grassmannian `Gr(2, n)` with unit boundary minors are the triangulations of the polygon
(`RH.PositiveGeometry.exists_unique_tri`), and their lens powers add to `6 − n`, the angle excess of the triangle `(2, 3, n)`
(`total_power_eq_excess`). The vectors of the point are built by a recursion (`Tri.vec`): the left subtree of a triangle on the
base `(u, w)` gets `(u, u + w)`, the right gets `(u + w, w)`. Written as matrices with those columns, these are exactly the two moves
`T, T′` by which Popa and Zagier descend the tree of `PSL₂(ℤ)` in their proof of the Kronecker–Hurwitz relation above (in
[arithmetic](arithmetic.md)), and the swap of the two columns is their `S`. So every triangle of every triangulation is a triangle
of their tiling, the point's vectors are its cusps, and walking once around the polygon by `S T^{count_j}` is the Conway–Coxeter
relation.

The two bookkeepings are one Gauss–Bonnet. In Popa–Zagier the weights `12, 6, 3` (inside, on an edge, at a corner) close up around
every vertex of the tiling, `1/6 + 1/6 + 1/6 + 1/2 = 1` and `1/4 + 1/4 + 1/2 = 1`, so all the curvature sits at the cone points `i` and
`ρ` of the modular group, where the class number counts with weights `1/2` and `1/3`. In a triangulated polygon the same closing at
the interior vertices leaves the whole defect at the corners, `6 − n`; the modular group is its `n = ∞` case, the triangle `(2, 3, ∞)`
with excess `−π/6`. Deuring's count by trace counts curves by these defect weights.

In Lean (`RH.DefectJoin`): the sides of a triangulation's chain of tree matrices are the consecutive vectors of the
amplituhedron point (`sideQuads_eq`), every triangle is a node of the tree with its third vertex the mediant (`nodes_spec`), and
the vertex count is the number of tree triangles at that cusp (`count_eq_cusps`). Walking once round the polygon multiplies by
`S T^{count_j}` at each vertex and gives `−1` (`boundary_word`): Conway–Coxeter's relation, now read off the tree. Popa–Zagier's
cone identity telescoped along any triangulation closes at every interior point and leaves the shortfall on the cones over the
sides (`chain_cone`, `chain_closes`); a deep enough polygon carries each Hecke coset's full weight, so the Kronecker–Hurwitz sum is
the angle count of one triangulation (`chain_hurwitz`). At a triangle's centre the weights read `12 = 6 + 2 + 2 + 2`, at an edge
`6 = 3 + 3` (`centre_weights`, `edge_weights`), and the `(2, 3, n)` excess tends to `−π/6` (`excess_tendsto_pz`). The
identification is combinatorial: no map from Popa–Zagier's plane to the upper half-plane is built.

## The cosmohedron is a polytope, and its faces are the Matryoshkas

The polytope of the cosmological wavefunction, from the inequalities of Ardila-Mantilla, Arkani-Hamed, Figueiredo and
Vazão (2026) with one choice of their constants, for every `n ≥ 1` and `0 < ε < 1/(n + 2)⁵`: it is the convex hull of
finitely many points (`RH.PositiveGeometry.Cosmo.cosmohedron_eq_convexHull`), and its faces, ordered by inclusion, are
the nested polygons of the `(n + 2)`-gon, reversed (`cosmohedron_faces`). The proof is not the paper's: with this
choice the correction term counts the pairs of vertices a subdivision separates (`sum_bfun`), and tight inequalities
uncross by the algebra of sets.

## The amplitude is the residue of the wavefunction of the universe

For every tree diagram, the flat-space cosmological wavefunction of Arkani-Hamed, Benincasa and Postnikov, the sum
over nested pieces that the cosmohedron organises, has residue `∏ 1/(y² − E²)` over the edges at total energy zero, as
long as none of its proper nested pieces has energy zero (`RH.PositiveGeometry.Diagram.residue_tendsto`).

## The faces of the associahedron count the Hecke gap

The associahedron is the polytope of tree scattering for `Tr φ³` in Arkani-Hamed's programme, and its faces are the
dissections of a polygon. For every `q ≥ 0` and every `n`, `Σ_F (q − 1)^{dim F}` over the faces of the associahedron
of the `(n + 3)`-gon is the `n`-th moment of `q + 1 − 2√q cos θ`, the vacuum eigenvalue of a Hecke step less that of
matter, under Sato and Tate's measure (`RH.PositiveGeometry.faces_weight_eq_moment`); over a finite field the left
side counts the points of the tori of its faces (`tori_eq_moment`). On the Hurwitz quaternions the count is exact,
with no hypothesis: for every odd prime `p` and `n ≤ 5`, `Σ N(x − 1)ⁿ` over the `24(p + 1)` quaternions `x` of norm
`p` is `24(p + 1) Σ_F (p − 1)^{dim F}` (`sum_nrm_sub_one_pow`). At `n = 6` the two differ by exactly `24 a(p)`, `a`
the coefficients of an eigenform of weight 8 on `Γ₀(2)`, the first cusp form there is
(`sum_nrm_sub_one_pow_six_form`).

## Arkani-Hamed's poles are Penrose's light cone

On the twistors of two points of space-time the bracket `⟨i i+1 j j+1⟩`, the amplituhedron's boundary bracket at
`k = 0`, is the interval between the two points, times a factor from the light rays chosen
(`RH.PositiveGeometry.bracket_eq_interval`), so it vanishes exactly when one light ray joins them
(`bracket_eq_zero_iff`). The propagator left by the wavefunction of the universe is one over twice the same interval
(`amp_eq_interval`). For positive real data, signature `(2, 2)`, the interval is never zero (`positive_never_light`).

## Every tree diagram is a bench of Penrose's lenses

Take a triangulation of a polygon, that is a tree diagram of `Tr φ³`, and put at each vertex a thin lens of power 2
less the number of triangles there, at unit distances. Every ray comes back upside down (`tri_bench`), and a ray that
leaves the axis meets it again only after the whole turn (`tri_focus`). These diagrams are exactly the whole-number
points of the positive Grassmannian `Gr(2, n)` with boundary minors 1 (`exists_unique_tri`; Conway and Coxeter's
friezes of 1973, read as optics). The powers add up to `6 − n`, the sign of the angle excess of the triangle
`(2, 3, n)` (`total_power_eq_excess`). With `n` equal lenses the power is `2 − 2cos(π/n)` (`regular_bench`); at
`n = 5` it is `1/φ²`, and Penrose's tiles inflate by that focal length (`inflate_focal`).

Frobenius turns or scales every lens of these benches: the corner with `t` triangles, the matrix
`[[t − 1, 1], [t − 2, 1]]`, has order dividing `p + 1` or `p − 1` mod `p` by the Legendre symbol of `t² − 4`, as over
the reals it turns or scales by the sign of `t² − 4`, and the trace of a partial bench is a difference of two Plücker
coordinates of the amplituhedron point (`frob_root`, `corner_frob`, `tri_bench_trace`, `amplituhedron_frob`). Through
the companion matrix it is Lucas's congruences of 1878, `p ∣ F(p ∓ 1)` (`lucas_frob`, `fib_frob`); the corners with 0,
1 and 3 triangles all turn at `p` exactly when `p ≡ 23, 47 (mod 60)`, by quadratic reciprocity (`three_inert_iff`,
`three_corners_turn`), and at 167, one of those, the corners with 4, 5 and 6 triangles scale (`corners_turn_167`,
`corners_scale_167`). In a row the lenses' quadratic form has exactly one negative square, the bench's one focus: the
frieze's ground ray makes the ring closed with the bench's sign `−1` positive semidefinite, with the ray as its null
vector (`RH.LensIndex.tri_index_one`, `picone`, `row_form_ge`).

Every Plücker coordinate of the triangulation's point of `Gr(2, n)` is at most `F(n − 1)`, attained by the zigzags
(`tri_plucker_le_fib`, `fib_attained`). Its determinant is `−1`, the sign of the bench, and `(−1)^m` taken `m` times
around, with `m` negative squares (`RH.LensDet.row_det`, `lap_det`). For every chain of lenses whose ray is never on
the axis at a lens the negative squares are the times the ray crosses the axis, the discrete Morse index
(`RH.LensSturm.chain_index`; Jacobi and Sturm), and raising the powers lowers it, from `m` to `0` on the row taken `m`
times around (`shift_antitone`, `lap_index_moves`); the tree's Frobenius lemmas are one rule, with `√−2` split at
`p ≡ 1, 3 (mod 8)` new (`RH.LensCM.sqrt_neg_two_split`).

## The Grassmannian

The Grassmann–Plücker relations for the maximal minors of a matrix over any commutative ring
(`RH.GrassmannJoin.grassmannPlucker`), and the Euler product over a set of primes as the alternating sum, over the
Grassmannians `Gr(k, S)`, of the trace of one torus element (`eulerDet_eq_sum_trace_compound`). A proof of the `m = 4`
positive-geometry conjecture for the amplituhedron, with a Lean library, was posted on 24 December 2026; the project
proves that the library's main theorem holds of any true statement (`RH.AmplituhedronCheck.exists_foundations_iff`),
that one relation displayed in the paper is not the Plücker relation (`henry_relation_fails`), and the lemma that
relation was for (`interior_zero_loop`). The amplituhedron's Grassmannians are lattices: six Fomin–Zelevinsky
mutations take the seed of `Gr(3, 8)` to `E₈`, whose companion is the `E₈` lattice, determinant 1 and 240 roots;
`Gr(4, 7)` is `E₆`; `Gr(4, 8)` and `Gr(3, 9)` are the elliptic `E₇^(1,1)` and `E₈^(1,1)` (`gr38_typeE8`,
`gr38_lattice`, `gr47_typeE6`, `gr48_elliptic_E7`, `gr39_elliptic_E8`).

Triality is the shift by two of the six columns of `Gr(3, 6)`, and Lisi's `E₈` triality is that shift on each `D₄`
(`lisi_tri_eq_rot2`); `Gr(3, 8)` is two `Gr(3, 6)` and a seam, `E₈` two `D₄` glued, and triality turns the three glue
classes, `240 = 48 + 3 · 64` (`halves_D4`, `glueClass_tri`, `glue_root_counts`); up the ladder `Gr(3, b + 4)` the
determinant of the all-plus form repeats with period 6, `1, 3, 4, 3, 1, 0`, through `A₂, D₄, E₆, E₈` and the elliptic
form (`ladder_periodic`, `ladder_det_mod6`). Each six more particles add `E₈ ⊕ U ⊕ U` orthogonally, so the rungs
`Gr(3, 6χ + 2)` are the frame lattices `E₈^χ ⊕ U^(2χ−2)` of elliptic surfaces (`ladder_step`, `frame_step`), and for
`χ = 1` the map is proved: eight points of the plane give the rational elliptic surface, whose frame is the `Gr(3, 8)`
lattice and whose lines through three of the points are its 56 Plücker coordinates (`gr38_is_frame`, `plucker_roots`).

The ladder is also a ladder of singularities: for every `b` the Milnor lattice of `z² + x³ + y^(b+1)`, Sebastiani and
Thom's tensor product of the Seifert forms of `A₂` and `A_b`, is the seed's form up to the signs `(−1)^(i+j)`
(`milnor_ladder`), so `x³ + y², …, x³ + y⁵` are `A₂, D₄, E₆, E₈`, `x³ + y⁶` the simple elliptic one and `x³ + y⁷`
Arnold's `E₁₂` (`milnor_base`, `milnor_det`); the `E₈` singularity's lattice is the lattice of the 120 unit icosians,
and Klein's invariants of the icosahedral group satisfy its equation, `T² + H³ = 1728 f⁵` (`milnor_icosian`,
`klein_relation`). Gompf's nucleus decomposition `E(n) = N(n) ∪ M(2, 3, 6n − 1)` is proved on second homology for
every `n`: the nucleus `[[0, 1], [1, −n]]` and the Milnor lattice of `Σ(2, 3, 6n − 1)`, which is
`E₈ ⊕ (E₈ ⊕ U ⊕ U)^(n−1)`, glue to a unimodular form of rank `12n − 2` and signature `(2n − 1, 10n − 1)`, even exactly
for even `n`, and for `n = 1` it is the lattice of `Bl₉ℙ²` (`milnor_frame_all`, `gompf_split`, `gompf_det`,
`gompf_one`); the smooth decomposition needs 4-manifolds Mathlib does not have.

## His k is a Morse index, and his loops are events

For `m = 2` the amplituhedron's sector `k` is read off plane vectors with `⟨i i+1⟩ > 0`: the sequence `⟨12⟩, …, ⟨1n⟩` changes
sign `k` times (Arkani-Hamed, Thomas and Trnka, arXiv:1704.05069, (5.6)). After a positive scaling that sequence is the height
of a ray through a chain of lenses, so the number of flips is the number of negative squares of the chain's form
(`RH.ArkaniHamedJoin.height_eq`, `helicity_is_index`, on `RH.LensSturm.chain_index_heights`).

Every point of the tree's amplituhedron has exactly `k` flips, wherever no term of the sequence is zero: for `m = 2`
(`flips_two`, `amplituhedron_flips_two`) and for the physical `m = 4` (`flips_four`, `amplituhedron_flips_four`). There are at
most `k` because the data are positive (`flips_le`), at least `k` because the sequence is orthogonal to the rows of `C`
(`le_flips`), and the interior is dense in the whole shape (`mem_closure_posMinors`). The projection through `Y` to the plane
carries one bracket to the other (`plane_bracket`), so off the walls the chain of `n − 2` lenses of the projected data has
exactly `k` negative squares: `k` is a Morse index (`amplituhedron_index`). The converse, that the flips put a plane in the
shape, is open in the paper and not in Lean.

**The binary word of a block of zeros.** Section 5 of the same paper is called "The Amplituhedron As Binary Code". On the
tree's points made from zeros of L-functions (`RH.SyntheticRR.BlockAmplituhedron`), the flips are exactly `k` for every
window that sees at least `k` of the zeros, wherever no term of the sequence is zero (`RH.ArkaniHamedJoin.block_flips_two`,
`block_flips_four`), and at `m = 2` each has a meaning. `x ↦ ⟨Y Z_0 Z(x)⟩` is a polynomial orthogonal to the powers below
`k` for the window's weights on the zeros (`linePoly_orth`). For a window that sees every zero of the piece it has `k + 1`
real roots, all different, the first zero among them, with a zero of the piece strictly between any two (`block_roots`; no
condition on the sequence). If no later zero is a root, the letter `j` of the word is a one exactly when a root lies between the
zeros `j + 1` and `j + 2` (`block_word`), and the chain of lenses of the zeros has exactly `k` negative squares
(`block_index`). The `k + 1` roots with positive weights make the same point `Y` as all the zeros (`block_same_point`),
because `Y` holds the moments up to degree `2k`. The roots are Radau's nodes (1880) and the separation is Chebyshev's, Markov's
and Stieltjes's; both are proved in `RadauNodes.lean`, from one lemma (`no_nonneg_factor`). Nothing here says where the zeros
are: that they are on the line is an input.

The same holds in the physical case `m = 4`, seen through three points. `x ↦ ⟨Y Z_0 Z_1 Z_2 Z(x)⟩` vanishes at the first three
zeros and at `k` free roots, real and different, all after the fourth zero, with a zero of the piece between any two
(`radau4_roots`, `block_roots4`). If no zero after the third is a root, the letter `j` of the word of `⟨Y Z_0 Z_1 Z_2 Z_j⟩` is a
one exactly when a free root lies between the zeros `j + 3` and `j + 4` (`block_word4`); at five zeros and `k = 1` that
condition always holds (`word_met4`). The `k + 3` roots also reproduce `Y` with suitable weights, but the weight at the
second zero can be negative (computed, not in Lean).

The one-loop amplituhedron at `k = 0` is the tree's `amplituhedron 2 2 Z` (`oneLoop_line`, `oneLoop_poles`). For four particles
at any number of loops each loop is a point of a real space-time of signature `(2, 2)`, and the bracket of two loops is the
interval between their points, zero exactly when one light ray joins them (`loop_eq_interval`, `loops_meet_iff`).

For one mode of a prime the sum over half of time is Euler's factor, and the density is `1 − r²` times its square (`halfTime`,
`born`); the sum over all of time is odd in the energy and has no constant term (`half_split`, `full_odd`), the analogue for one
mode of a statement of Arkani-Hamed, Glew and Vazão (arXiv:2512.23795). The string's `u` variables satisfy `u₁₃ + u₂₄ u₂₅ = 1`
for any five plane vectors (`pentagon_u`), are rational on every triangulation by Conway and Coxeter's rule (`frieze_rule`),
and are `1/φ` at the regular pentagon (`golden_u`). With his work on Kerr the match is for
rapidity only: his double copy doubles the rapidity and leaves the spin factor, and the tree's step has no spin factor; it
doubles the angle of matter (`gravity_matter`), which has not been shown to be a spin.

## The throat as a point of the amplituhedron

The throat tower of rank `n` is a Jacobi matrix, and its moments are the throat's derivatives: `dʲ/duʲ (1/√cosh u)ⁿ |₀ = iʲ ⟨e₀, Jʲ e₀⟩`, read off the coherent state with no integral (`RH.ThroatNodes.iteratedDeriv_throat`). Cut at level `N`, the tower keeps the first `2N + 1` moments; its eigenvalues are distinct and the first components of its eigenvectors are nonzero, because its Krylov matrix is triangular with diagonal `b₁ ⋯ bₘ > 0` (`eig_injective`, `weight_ne_zero`). So the eigenvalues are an `(N + 1)`-point Gauss rule for the throat (`cut_tower_gauss`, `throat_gauss`): at rank 2 it reproduces the Euler numbers `1, 1, 5, 61`, the moments of `sech`. Those nodes and weights make a positive point of the amplituhedron whose entries are the throat's moments (`throat_point`), and its word along the moment curve has exactly `k` flips (`throat_flips`, through `nodes_flips_two`). Arkani-Hamed's binary code and the throat are one Hankel matrix. At rank 2 they are the moments of the measure itself: `|Γ(½ + it/2)|² = π/cosh(πt/2)` by the reflection formula, the Fourier transform of `1/cosh(πr)` is `1/cosh(πw)` (`sech_fourier`), and differentiating it `j` times gives `⟨e₀, Jʲ e₀⟩ = (1/2π) ∫ tʲ |Γ(½ + it/2)|² dt` (`RH.ThroatNodes.gaussian_moments`). So the rank-2 cut tower is the Gauss rule of `(1/2π)|Γ(½ + it/2)|² dt` (`gaussian_cut_gauss`), and the amplituhedron point is the Hankel matrix of that measure's moments, `1, 1, 5, 61, 1385, …` (`gaussian_point`). At ranks 4 and 8 the same holds for `|Γ(1 + it/2)|²` and `|Γ(2 + it/2)|²` (`hurwitz_moments`, `octavian_moments`): the rank-4 weight is the rank-2 weight convolved with itself, by the elementary integral `∫ sech a · sech(B − a) da = 2B/sinh B` (`integral_sech_conv`), and Leibniz on `sech² = sech · sech` matches the convolution's binomial moments; rank 8 follows from `|Γ(2 + it/2)|² = (1 + t²/4)|Γ(1 + it/2)|²` and `(sech²)'' = 4 sech² − 6 sech⁴`. The moments are `1, 2, 16, 272, 7936` and `1, 4, 56, 1504, 64256`. At rank 1, the integers, the tree's Plancherel identity `throat_spectral_gamma` and its vertical bound `CohnElkies.complexGamma_vertical_polynomial_bound` (`|Im z|ᵏ |Γ(z)| ≤ Γ(Re z + k)`) give every moment: `⟨e₀, Jʲ e₀⟩ = (√2/(4π√π)) ∫ tʲ |Γ(¼ + it/2)|² dt` (`integers_moments`), `1, 1/2, 7/4, 139/8, 5473/16`. So on all four rungs the Jacobi tower is the three-term recurrence of `|Γ(n/4 + it/2)|²`, and its cut towers are that measure's Gauss rules. Above the division algebras the tower goes on, and one step climbs four ranks: `|Γ(n/4 + 1 + it/2)|² = ((n/4)² + t²/4)|Γ(n/4 + it/2)|²`, and on the throat that factor is `(n/4)² − ¼ d²/du²`, which takes `sech^{n/2}` to `(k(k + 1)/4) sech^{n/2+2}` (`deriv_deriv_thrN`, `ladder_step`). From the bases 1, 2, 4 every rank `n ≢ 3 (mod 4)` is closed (`ladder_moments`, `ladder_cut_gauss`), the lattice ranks 16, 24, 32 among them (`lattice_rungs_gauss`); and the rank-`n` Plancherel identity closes every rank directly. The tree's rank-1 Mellin–Plancherel proof goes through at every rank with the Gaussian replaced by the half-line profile `v^{(n−1)/2} e^{−πv²}` of the `n`-dimensional Gaussian: its Mellin spectrum is `Γℝ(s + (n − 1)/2)/2`, its multiplicative autocorrelation is `cosh^{−n/2}` in closed form, and so `cosh(x)^{−n/2} = (2^{n/2}/(4πΓ(n/2))) ∫ e^{−ixt} |Γ(n/4 + it/2)|² dt` (`RH.ThroatNodes.throatN_spectral_exp`). With it, at every rank `n ≥ 1`, `⟨e₀, Jʲ e₀⟩ = (2^{n/2}/(4πΓ(n/2))) ∫ tʲ |Γ(n/4 + it/2)|² dt` and the cut tower is that measure's Gauss rule (`allrank_moments`, `allrank_cut_gauss`), the ranks `3, 7, 11, …` included. And the code it reads is a code: with 9 Gauss nodes and `k ≤ 1` the throat's point reads a Hamming coset leader, with 25 and `k ≤ 3` a Golay one (`throat_leader_nine`, `throat_leader_twentyfive`), joining it to the tilings of the amplituhedron's binary code by the perfect codes (`RH.AmplituhedronCodes.amplituhedron_leader_nine`, `amplituhedron_leader_twentyfive`). And the throat's gap is the strip of that measure: `cosh(x)^{−n/2}` dies at the rate `n/2`, and `Γ(n/4 + iz/2)Γ(n/4 − iz/2)`, the density continued off the line, is holomorphic on `|Im z| < n/2` and unbounded at `i·n/2` (`RH.ThroatNodes.gap_eq_strip`), so the strip widens by `½` per dimension, while the throat's own strip `|Im x| < π/2` is the same at every rank (`throat_strip_fixed`). The tower's spectrum is all of `ℝ`: the throat dies with no gap in it, by the analyticity of its spectral density. The density's poles form a ladder: a simple pole at every `±i(n/2 + 2k)`, holomorphic everywhere else (`RH.ThroatNodes.throat_ladder`). In GapStrip's strip form the throat's strip is exactly `n/2` above a vacuum of value `1` and exactly `2` with its own leading level as the vacuum (`connected_strip_iff`, `throat_strip_iff`): the gap moves with the dimension, the spacing of the poles of `Γ` does not. And the throat is the sum of those residues: for `x > 0`, `cosh(x)^{−n/2} = Σₖ 2^{n/2} C(−n/2, k) e^{−(n/2+2k)x}`, with weights alternating in sign, each the residue at `−i(n/2 + 2k)` times `−2πi` and the Plancherel constant (`RH.ThroatNodes.throat_residue_sum`, `fourier_eq_residue_sum`). Over the lattice of a doubly-even self-dual code of length `8l` the same integrand sums to the integral throat `cosh(a − b)^{−4l}` times the lattice's theta function at `i/(e^{2a} + e^{2b})`, by the theta function's `S` law (`RH.ThroatNodes.lattice_throat_poisson`): the integral is the zero shell, and level by level the lattice throat is a double series over the ladder's levels and the lattice's shells (`lattice_throat_levels`; `E₈` and Golay in `e8_lattice_levels`, `golay_lattice_levels`). Over the Leech lattice, which is not Construction A of a binary code, the throat is `cosh(a − b)^{−12} (E₄³ − 720Δ)(i/s)` with shells `1, 0, 196560`, and every rank-24 code lattice gives the Leech throat plus `cosh(a − b)^{−12} r(1) Δ(i/s)` (`RH.ThroatNodes.leech_throat_poisson`, `code_minus_leech`). Since `Δ` is a positive real on the imaginary axis (`RH.ThroatNodes.discriminant_imag`), the Leech throat is strictly below every one of those code lattice throats, by at least `48 cosh(a − b)^{−12} Δ(i/s)`, which Golay attains (`leech_throat_lt_code`, `golay_minus_leech_real`). Over every even unimodular lattice `L` of `ℝ²⁴` the throat is the Leech throat plus `cosh(a − b)^{−12} r_L(1) Δ(i/s)`, so it is the minimum exactly when `L` is rootless, at every `(a, b)` at once (`RH.ThroatNodes.lat_minus_leech`, `lat_throat_minimal_iff_rootless`). By the tree's Niemeier theorem (`RH.NiemeierClasses.niemeier_class23`) the rootless lattice is the Leech lattice, so the minimum is Leech alone, and among the 24 Niemeier classes it is class 23, the one whose packing is optimal (`RH.ThroatNodes.lat_throat_minimal_iff_leech`, `niemeier_throat_class23`). Weighted by `1/|Aut|`, the 24 Niemeier theta series average to the Eisenstein series `E₁₂` (Siegel–Weil, as functions), so the mean throat is `cosh(a − b)^{−12} E₁₂(i/s)` and the Leech throat lies exactly `(65520/691) cosh(a − b)^{−12} Δ(i/s)` below it (`RH.ThroatNodes.siegel_weil_throat`). And the cusp part is Galois data: shell by shell a lattice exceeds Leech by `r τ(m)`, and on constantterm/gln's statements each prime shell's excess is `r` times a Frobenius trace of `Δ`'s `ℓ`-adic representation, at most `2 r p^{11/2}` (`RH.ThroatNodes.shell_tau`, `shell_frobenius`, `shell_deligne`). And the throat's rank is a code's length: summed over the Construction A lattice of a code of length `n` instead of integrated over `ℝⁿ`, the throat's integrand `(U_a ξₙ)(U_b ξₙ)` gives the code's weight enumerator in the even and odd lattice sums `Qₑ`, `Qₒ` of one coordinate (`RH.ThroatLattice.throat_lattice`, from Broué and Enguehard's formula in product form, `constrA_hasSum`): `Qₑ⁸ + 14Qₑ⁴Qₒ⁴ + Qₒ⁸` on `E₈` at rank 8 (`throat_e8`), the Golay enumerator `1, 759, 2576, 759, 1` at rank 24 (`throat_golay`), against `(Qₑ + Qₒ)ⁿ` on `ℤⁿ` (`throat_Zn`) and `(1/√cosh(a − b))ⁿ` on `ℝⁿ`. The code's weight distribution replaces the binomial expansion; the degree `n` is the throat's `½` per dimension. And the defect acts on that lattice through its cosets: the throat over a coset of `2ℤⁿ` is `(Qₑ + Qₒ)ⁿ` times the weight of a word of ways of the cell defect at the place `x = Qₑ/(Qₑ + Qₒ)` (`RH.ThroatLattice.cosetWeight_eq_word`). So the code's lattice keeps the share of the `ℤⁿ` throat that is the chance that `n` free cells obey the code (`throat_rule`), and four points of the throat share a coset as often as four copies of the cells agree: at most `exp(−7(m(1 − m))⁴)` on `E₈` (`throat_e8_agree`, `throat_golay_agree`). A narrow throat puts `x` near `1` and the copies agree; a wide one puts it near `½`, where they agree with chance `1/|C|³`. The modular involution exchanges the two ends: the `S` law of `θ₃` acts on a coordinate's even and odd halves as the Hadamard transform, so the odds `r` of a flipped cell go to `(1 − r)/(1 + r)` at the dual width (`RH.ThroatLattice.kramers_wannier`), Kramers and Wannier's duality, with fixed point `√2 − 1` at `s = 1` (`self_dual_odds`). The throat's parity correlation over `d` coordinates is the dual width's odds to the power `d` (`throat_parity_dual`): the gap at one width is the cost of one flip at the dual width.

## His binary code is the Hamming code at eight brackets and the Golay code at twenty-four

Write the signs of a sequence of brackets over `F₂`; their differences are the flip word, and the number of flips is its weight (`RH.AmplituhedronCodes.nflips_eq_wt`), so on the tree's amplituhedron the flip word of every point has weight `k` (`amplituhedron_word_two`, `amplituhedron_word_four`); for `m = 1` the cells of Arkani-Hamed, Thomas and Trnka's triangulation (arXiv:1704.05069, (7.1)) are exactly the flip words of weight `k`. A code with distance `2t + 1` whose size times the ball fills the space tiles it (`perfect_of_card`, `card_ball`). With 8 brackets the Hamming code does (`ham7_perfect`, `16 · 8 = 2⁷`), with 24 the Golay code (`golay23_dist` from the tree's `golay_minWeight`, `golay23_perfect`, `4096 · 2048 = 2²³`): every word of 8 signs is a word with at most one flip re-signed by a word whose flips are a Hamming word, uniquely, and 24 signs with at most three flips and Golay (`eight_signs`, `resign_eight`, `twentyfour_signs`, `resign_twentyfour`). The paper's parity `Z_a ↦ (−1)^a Z_a` adds the all-ones word, a codeword of both (`parity_flips`, `ones_ham7`, `ones_golay23`); the deleted coordinate is the parity, so the extended codes are the tree's `E₈` and Golay codes (`ham7_extend`, `golay23_extend`). At `m = 2` with 9 and 25 particles the points read the coset leaders (`amplituhedron_leader_nine`, `amplituhedron_leader_twentyfive`).

ABJM's on-shell diagrams (arXiv:1212.5605, §13.2) live on the null Grassmannian, which over `F₂` is the space of self-dual codes: `(1 | R)` is null exactly when `R Rᵀ = 1` (`gauge_null_iff`), the tree's Golay generator is `(1 | A)` (`golay_gauge`, `golayA_orth`), the `E₈` code is `(1 | B)`, `B` the all-ones transvection with a reversal (`ham_gauge`, `hamB_eq`). A maximal minor of a null plane vanishes exactly when its complement does, over any field, and over `F₂` the two are equal (`det_ne_zero_compl`, `det_eq_compl`, `golayA_det`). The vertex is null at every angle (`abjm_vertex_null`); over `F₂` it is the identity or the swap (`vertex_angles`), so on-shell gluing over `F₂` builds permutation codes and not the `E₈` code, while the tree's cluster gluing (`RH.GrassmannCluster.seam`, `halves_D4`) reaches `E₈`. Gluing two legs, ABJM's projection at `q = 2` (keep the words with `x_A = x_B`, delete both), takes a self-dual code of length `n + 2` to a self-dual code of length `n` with one dimension less (`glue_selfDual`, `finrank_glue`); the Golay code glued at its last two coordinates is a self-dual `[22, 11]` code (`golay_glue`). With these codes as the rule for what glued cells of `Gr(2, 4)` exchange, the cell defect of `RH.CellDefect` adds one factor for each free move (`RH.CellDefect.code_lose`): 8 cells bound by the `E₈` code agree with chance at most `exp (−7 (m (1 − m))⁴)`, 24 cells bound by the Golay code at most `exp (−(21/2)(m (1 − m))⁸)`, and 22 cells bound by the glued Golay code at most `exp (−7 (m (1 − m))⁸)` (`e8_cells_lose`, `golay_cells_lose`, `glued_cells_lose`). All of it is drawn on the [amplituhedron page](https://latticedefect.github.io/unified-field-lean/amplituhedron.html#code-s). The tiling holds at every power of two brackets: at 4 by the repetition code `{000, 111}`, where the four letters are the ways of four copies of a cell and the tiling sorts the cell's 14 defect words into 6 one change from agreeing and 8 one change from alternating (`rep3_perfect`, `four_signs`, `four_split`), and at 16 by Hamming's `[15, 11, 3]` (`ham15_perfect`, `sixteen_signs`).

The paper's other null Grassmannian, the symplectic one of six-dimensional data (§17), is over `F₂` the space of stabilizer codes: `(1 | S)` is null exactly when `S` is symmetric (`RH.SymplecticCodes.gauge_symp_null_iff`), against ABJM's `R Rᵀ = 1` (`orthogonal_vs_symplectic`), and every Lagrangian transverse to the vertical is such a graph, with `S` unique (`eq_rowSpace_of_transverse`). Doubling joins the two exactly: `C × C` is Lagrangian iff `C` is self-dual (`css_lagrangian_iff_selfDual`), so Golay, every ABJM point and every glued code give Lagrangians (`golay_css_lagrangian`, `abjm_css_lagrangian`, `glue_css_lagrangian`). The tree's Hamming code read on this side is Steane's code, distance exactly 3 (`orthogonal_steane`, `steane_distance_attained`). The tree's toric code is the CSS stabilizer code, with distance `L` and two logical qubits (`toric_stabilizer_code`, `toric_two_logical`). In six dimensions `Λ J Λᵀ = Σ_a p_a`, so momentum conservation is the isotropy of `Λ`'s rows (`momentum_conservation_iff_isotropic`), the commuting condition of a stabilizer group; each `p_a` has determinant `0` (`mom_det`). The cell defect's two moves (`e8_cells_lose`) are the two `D₄` of `E₈`: they span `rep₄ ⊕ rep₄` with glue `(ℤ/2)²` in the code, their lattice is `D₄ ⊕ D₄` of index 4 (`RH.CodeSeam.moves_lattice`, `moves_relIndex`), and through the tree's gluing map the code class is the cluster seam's glue class (`glueClass_had`), with roots `48/64/64/64` (`code_root_counts`). Each `Gr(3, 6)` half of the `Gr(3, 8)` seed is a move's `D₄` taken alone (`left_half_to_move`), but the seam vertex couples the two halves (`seam_not_orth`), and no isometry makes both halves the moves at once (`halves_not_moves`). The defect is the decoupled picture of the lattice whose coupling is the seam. The two parities of §11 act on these words. Re-signing `Z_a` by `(−1)^a` takes `k` flips to `n − 4 − k` (`RH.AmplituhedronParity.resign_flips_four`), which is translation by the all-ones word, a codeword of every perfect code here, so each tiling goes to itself. The dual twistors obey (11.1) over any ring (`parity_bracket`), and on the tree's amplituhedron they are positive data whose flips are those of the sequence (11.2) (`amplituhedron_W_pos`, `amplituhedron_W_flips`). That (11.2) has exactly `k` flips is a theorem (`consecutiveFlips`), so the dual twistors flip `k` times at every point (`amplituhedron_W_flips_k'`). The paper's row comparison has a coefficient that changes sign (`row_coefficient_changes_sign`). Comparing instead through the row `⟨b b+1 b+2 a⟩`, which shares a consecutive pair with each neighbour, makes both coefficients boundaries, and the flips telescope from the first sequence's `k` (`consecutive_of_twistors`). Projective duality keeps the winding.

