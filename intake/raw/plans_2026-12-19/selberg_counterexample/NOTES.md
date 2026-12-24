# selberg_counterexample: hexagon:2612.03876v1 read against the tree (2026-12-19)

Tom, 2026-12-19: the link `https://hexagonmath.org/2612.03876v1`, nothing else.

Adam Henriksson, "A counterexample to the generalized Riemann hypothesis for the full Selberg class", Hexagon
2612.03876v1, 18 December 2026, 10 pages, read end to end (the PDF). The page labels it "Primarily AI-generated text",
"Human understanding: no parts", tool GPT-6.3 Astra; the paper says "The results have not been independently reviewed."
Then (Tom: "download SelbergZerosFull.lean and build it on our pin"): their Lean is in the tree and builds on our pin
(section "Their Lean on our pin"). Not a receipt.

## What it claims

**Main Theorem.** A function `F` of degree 25 in the Selberg class, real Dirichlet coefficients, with a conjugate pair of
zeros `ρ, ρ̄`, `1/2 < Re ρ < 1`, `Im ρ > 0`; at every prime the Euler factor is `1/P_p(p^{-s})` with `P_p` of degree 25 and
all roots on the unit circle.

The proof has two branches. If `ζ` has a zero with `Re > 1/2`, `F = ζ^25`. If not, Lemma 6.1 gives primes in intervals
`(x, x + x^{4/5}]` from an integrated Perron formula, and Theorem 1.1 builds entire `F_N`:

- local denominators `P_t(X) = 1 − tX + tX^24 − X^25`, `−1 ≤ t ≤ 1`: `P_0 = 1 − X^25` at every prime up to `Y = N^25`
  except `N^9` chosen primes just above `N^16`, where `t = −1`; small `t = c_p` at primes above `Y`, found as a fixed
  point so that the measure `Σ a(n) σ_{r_n}` on `ℝ^25`, `r_n = n^{1/25}/N²`, is Fourier invariant (Gu's radial Fourier
  method);
- that invariance is the functional equation `s ↔ 1 − s` with one factor `Γ(25s/2)`, `Q = (N⁴/π)^{25/2}`, root number 1;
- `F_N(s) = ζ(25s)(1 − N^{9−16s}) + O(N^{−5/2})` on `11/20 ≤ Re s ≤ 23/40`, `|Im s| ≤ 3` (Proposition 5.2), and Rouché
  puts one zero in each disc about `9/16 + 2πij/(16 log N)`.

The Dirichlet series converges absolutely for `Re s ≥ 3/5`. The coefficients below `N^25` are `a(k^25) = 1` and
`a(p k^25) = −1` at the chosen primes, zero otherwise.

Formalization claimed (§7): Lean 4.28.0, Mathlib v4.28.0, `SelbergZeros.Paper.degree25_counterexample`, the Selberg
conditions written out in `SelbergZeros.Review.expanded`, axioms `propext`, `Classical.choice`, `Quot.sound`. Files on
Zenodo record 25378276 (v2, 18 Dec 2026, CC BY 4.0): `SelbergZerosFull.lean` 339.0 kB, `SelbergZeros-Project.zip`
561.6 kB, `SelbergZeros-Guide.pdf` 714.2 kB, `SelbergZeros-Guide.zip` 672.7 kB. Not downloaded.

Around it, found by one web search and two page reads: Gu and Iskander, Hexagon 2612.02573 (v4, 75 pages, same labels),
"The Riemann hypothesis, the orthogonality conjectures and the degree conjecture fail in the Selberg class";
`github.com/FireflySentinel/selberg-class-counterexamples` (a Lean file stating the results over Mathlib alone, by the
search result); the Tau Ceti roadmap commit `c04d95e1` ("Add Selberg class roadmap and Lean signatures", 2 files, 930
lines). No independent review found.

## Their Lean on our pin

`upstream/SelbergZerosFull.lean`: 338,965 bytes, 7,879 lines, md5 `b6bee4dd3daf28aa48114a159372a80b` (the value on the
Zenodo record), CC BY 4.0. It has no `#eval`, axiom, `sorry` or metaprogramming, and its 48 Mathlib imports exist at our
pin. Unchanged it fails on our pin in 31 places (`build_upstream.out`); it was written for Lean 4.28.0.

In the tree: `Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean`, written by `prepare.py` from `edits.py`.
`lake build Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull` succeeds on Lean v4.33.1 / Mathlib `0df444a`, and
its own five `#print axioms` lines (`axioms.out`) give `propext`, `Classical.choice`, `Quot.sound` for
`SelbergZeros.Review.expanded`, `SelbergZeros.not_selbergGRH`, `SelbergZeros.Paper.degree25_counterexample`,
`SelbergZeros.Paper.counterexample`, `SelbergZeros.Paper.not_GRH`.

- 31 upstream lines differ, all inside proofs or comments (`PORT_LOG.md` lists the 29 edits): `convert` is `convert!` at
  our Lean (9 places); 9 `simpa` steps split into `simp only … at` and `exact`; 4 added `change` lines; two renamed
  lemmas; two changed hypotheses; two steps that are now already closed; and the word "axiom" in two module comments,
  which `scripts/forbidden-scan.sh` matches, now reads "condition".
- One block is added: Mathlib v4.28's structure `StrongFEPair`, which our pin replaced by the predicate
  `IsStrongFEPair`, is restated inside `namespace SelbergZeros` with its v4.28 statements, each proved from the pin's
  lemmas, so the lines that use it are unchanged.
- No statement changed: `scratch/port/check_statements.py` compares all 771 upstream declarations (theorems to their
  first `:=`, definitions in full) and finds no difference. That covers `IsSelberg`, `GammaData.Equation`, `EulerLog`,
  `SelbergGRH` and the five theorems.
- The repair loop was run by an Opus agent under the port rules. Checked here afterwards: rebuilt, scan clean, each of
  the 31 changed lines read against upstream, the added block read, and the module's 910 declarations (all under
  `SelbergZeros`) compared with `dag/graph.jsonl` and `dag/intake_graph.jsonl` (none in common; `scratch/names.lean`).

What the kernel has checked, then, is `SelbergZeros.Review.expanded` as written: a function `F`, a point `z` with
`1/2 < Re z < 1`, `Im z > 0`, `F z = F z̄ = 0`; real coefficients `a` with `a 1 = 1` and `‖a n‖ ≤ C n^ε`; 25 local
parameters of modulus one at every prime with the Euler product and its logarithm for `Re s > 1`; `(s − 1)^m F` entire
with `‖H s‖ ≤ exp(A(1 + ‖s‖)^k)`; and gamma data `Q > 0`, `λ_j > 0`, `Re μ_j ≥ 0`, `‖ω‖ = 1`, `2 Σ λ_j = 25` with
`Λ(s) = ω · conj Λ(1 − s̄)` near every point. Read here: that statement (upstream lines 7795–7825) and the definitions
`IsSelberg`, `GammaData`, `EulerLog` (lines 66–116). I read it as the Selberg class as the paper's §1.1 states it. The
proof body splits on whether `ζ` has a zero off the line; the 7,000 lines of proof were not read by me.

## What it does and does not touch

- It says nothing against the Riemann hypothesis for `ζ`, Dirichlet, Dedekind, Hecke or Artin `L`-functions, or for
  `L(E, s)`. With `ζ`'s zeros on the line, the example is the second branch: `F_N`, which is not of arithmetic origin (its
  prime coefficients vanish up to `N^25` off the chosen block).
- What it says: an Euler product whose local roots all lie on the unit circle, a functional equation `s ↔ 1 − s`, the
  Ramanujan bound and entire continuation do not put the zeros on the line. The line needs the arithmetic.

## Against the tree (read off the Lean)

- The tree has no Selberg class: no definition, no statement (the words occur once, in a docstring of
  `Vendor/P2M/Definitions/Def_DeBruijnNewman_Dobner.lean`). Nothing in the tree asserts the line for a class given by
  axioms, so nothing in the tree is contradicted.
- The doors that take local data only: `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages` and the `ConnectLeeYang` /
  `VitaliLeeYang` family take `a_p² ≤ 4p` (local roots on the circle) and then a convergence hypothesis (`hconv`: the
  stages tend to `L` locally uniformly on `Re s > 1/2`) and `hLζ`. `stage_ne_zero` is the finite statement. The paper is an
  instance where the local hypothesis holds at every prime and the conclusion fails, so for `F_N` the analogue of `hconv`
  must fail; that agrees with `RH.ConnectLeeYang.stages_not_tendsto_xi`. The hypothesis carrying the content in those
  doors is the convergence, not the Hasse bound.
- `RH.GeneralSeat` (every strip zero seated for Dedekind, finite-order Hecke, Artin) is about named arithmetic
  `L`-functions, proved from the two outside proofs; untouched.
- For `plans_2026-12-19/mordell_weil`: the Goldfeld / Kuo–Murty / Conrad statement for `∏ N_p/p` needs `L(E, s)` itself
  (modularity and a prime-sum bound for its traces). No argument from the shape of the Euler product can supply it.
- Method: Fourier-invariant radial measures on `ℝ^25` with nodes `n^{1/25}/N²`. The tree's radial Fourier material is in
  `intake/` (`plans_2026-11-02`, `openai_bridge`, `thesis_rh`; found by grep, not opened here).

## What the degree says, in the record's ladder (Tom: "167 … tells us something is degree 25 tell us something")

The paper needs two things to be large: the degree (my reading of Lemma 2.1's integrals: the weight `w` must satisfy
`(d+3)/2 < w < d`, so `d > 3`; Gu and Iskander's abstract says "every real `d > 3`") and the conductor
(`Q = (N⁴/π)^{25/2}`, `N` sufficiently large). The coefficients below `Y = N^25`, which is `√Q` up to a constant, are
chosen freely; the functional equation is repaired above `Y`. So the statement is about a threshold: past it, one
functional equation does not determine the Dirichlet series.

The record already has that threshold in degree 2, as its ladder.

- `RH.EisensteinPoint.heckeWidth q = 2 cos(π/q)` (`Definitions/Def_RH_Rung_EisensteinPoint.lean:57`) is the cusp width of
  Hecke's triangle group, and `RH.HornWick.Cusp.ladderS n = 4 cos²(π/n)` (`Def_RH_Triangle_HornWick.lean:212`) is its
  square. `ladderS_three, four, five, six` are `1, 2, φ², 3`; `ladderS_lt_four`; `ladderS_tendsto` (limit 4).
  `LadderStatement` (proved, `ladderStatement_holds`): a finite order occurs for `t² < 4d` exactly at
  `t²/d = 4 cos²(kπ/n)`, and never for `t ≥ 2√d`.
- Hecke (1936; literature, not in Lean): Dirichlet series with the functional equation of signature `(λ, k, γ)` form a
  space that is zero for `λ < 2` unless `λ = 2 cos(π/q)`, finite-dimensional at those values and at `λ = 2`, and
  infinite-dimensional for `λ > 2`. In the record's variable `s = λ²`: rigid on the rungs below 4, the cusp at 4, free
  above 4.
- The rungs with integer `s` are `n = 3, 4, 6`, `s = 1, 2, 3`: Hecke's groups there are the modular group and the Fricke
  extensions of `Γ₀(2)`, `Γ₀(3)`, levels 1, 2, 3, and `s = 4` is the theta group. `n = 5`, `s = φ²`, is the first rung that
  is not arithmetic (literature: Hecke's group is arithmetic only for `q = 3, 4, 6, ∞`), so it has no Hecke operators and
  no Euler product. That is the record's 2, 3, 5: the three arithmetic rungs and the golden one.
- Level 167 in this variable is `s = 167`, far above the cusp: the one functional equation of a weight-2 form of level
  167 has infinitely many solutions. What cuts them down to a finite space is the arithmetic: the functional equations
  of all the twists (Weil's converse theorem, literature), which in the record is the Hecke algebra on the 15
  supersingular classes. So 167 says where the rigidity comes from when the shape no longer gives it, and degree 25 says
  what happens when nothing supplies it: Euler product, unit-circle roots and the functional equation all hold and the
  zeros sit where the chosen block puts them.
- The inequality is the same one at both places: `t² ≤ 4d` is the Hasse bound `a_p² ≤ 4p` at a prime (elliptic, roots on
  the circle; `RH.ErgoTemp.ergo_outside_iff_ramanujan`) and `λ² ≤ 4` for the functional equation (rigid). The paper keeps
  the first at every prime and breaks the second.

Nothing in Lean states Hecke's dimension theorem or the arithmeticity of the rungs; both are cited from memory of the
literature and should be checked before being relied on.

## Quick test (not a receipt)

`scratch/LocalFactor.lean`, run with `lake env lean` on our pin, output `scratch/LocalFactor.out`: for real `t` with
`|t| ≤ 1`, every root of `1 − tX + tX^24 − X^25` has modulus one (`SelbergTest.root_on_circle`), by the paper's own two
steps (`normSq_identity`: `|1 − tX|² − |X − t|² = (1 − t²)(1 − |X|²)`; `reciprocal`: `X^25 P_t(1/X) = −P_t(X)`). Standard
axioms. This is §3's first claim only.

By hand, the exponents of Proposition 5.2 at `σ = 11/20`: `25 − 50σ = −5/2`, `10 − 25σ = −15/4`, `43 − 84σ = −16/5`; and
`9 − 16s = ±1/5` at the two sides. They are as printed.

## The fives, and the local factor on the inversion path (2026-12-24)

Tom, 2026-12-24: "there is something werid with degree 25 and every 5 after.. might be linked here" (the link again, in
the inversion-path session). Quick test `scratch/fives.py`, `fives.out` (not a receipt), my reading of the paper's
inequalities with its numbers as functions of the degree `d`, the interval exponent `1 − 1/k` and the weight `w`:

- `k = 5` is the first `k` with `1 − 1/k > ¾`, and `¾` is what Lemma 6.1's second difference needs once the line is moved
  to any `σ > ½` (`2θ > 1 + σ`);
- Lemma 2.1 is uniform in the radius at `w = 3d/5` and converges for `d > 15`;
- with `w` an integer the degrees are 20, 25, 30, 35, …; with `d` odd 25, 35, 45, …; with the block `N⁹` primes above
  `N¹⁶` (`16 < d < 32`) only 25.

This corrects the earlier line above ("the weight `w` must satisfy `(d+3)/2 < w < d`, so `d > 3`"): with the paper's
uniform weight the bound is `d > 3k`, `15` at `k = 5`; `d > 3` is the limit `k → ∞`.

In Lean, `Vendor/Whole/Dec24/InversionPath/Degree25.lean` (`RH.InversionPath`): `selberg_generic_factor` (`P 0 X` is
`(1 − X)` times the two golden quadratics `X² + φX + 1`, `X² − φ⁻¹X + 1` times `X²⁰ + X¹⁵ + X¹⁰ + X⁵ + 1`),
`golden_trace_poly` (their traces are the roots of `λ² + λ − 1`, the quadratic `brandt167` satisfies on the golden plane),
`golden_divides_iff` (they divide `1 − X^d` exactly when `5 ∣ d`), `turokX_root_of_unity` (a root of unity `e^{2πi/n}`,
as Turok's modulus, has `x = ladderS n`), `fold_of_golden_root` and `e8_fold_in_local_factor` (the order-5 part `C⁶` of
the `E8` Coxeter element is a root of `P 0` and folds to the same `λ² + λ − 1`, by the tree's
`golden_of_cyclotomic_five`), `degree25_golden`. Notes: `../../plans_2026-12-24/inversion_path/NOTES.md`.

Checked the same day (Tom: "can you fucking check?"): is the paper's five forced by that fold? No. `fives.py`, second
part, evaluates every exponent inequality of the paper at `(d, w)`: all hold at `(25, 15)`, `(26, 15)`, `(27, 16)`,
`(29, 17)`, `(30, 18)`, `(31, 18)`, and `1 − X^d` has a fifth root of unity only at 25 and 30. The Lean in the tree
names no root of unity, cyclotomic polynomial or `√5` (grep count 0). Below 25 the only failure is the printed constant
`2⁻¹³`.

## The nodes against the `E8` shells and a cut-and-project set (2026-12-24)

Tom: "Compare the nodes n^(1/25)／N² with the E8 shells and a cut-and-project set". Quick test `scratch/nodes.py`,
`nodes.out` (not a receipt); Lean `Vendor/Whole/Dec24/InversionPath/Nodes.lean`; the table and the reading are in
`../../plans_2026-12-24/inversion_path/NOTES.md`. In short: the nodes have 25th powers in an arithmetic progression (one
per unit of volume of `ℝ²⁵`), irrational squared ratios `p^(2/25)` of degree 25 that are not in `ℚ(√5)`, and no least
gap, so they are neither `E8` shells (squares `2m`) nor radii of the `E8` fold (squares in `ℚ(√5)`) nor a
cut-and-project set; below `Y` they are `k` and, tightly clustered at `N^(16/25)`, the `N⁹` values `p^(1/25)`. What
matches is the module: `E8` under `C⁶` is two copies of the companion of `X⁴ + X³ + X² + X + 1`
(`e8_two_copies_of_phi5`), the polynomial of the golden part of `P 0`; and in logarithm both node sets are the exponent
lattice of the primes projected by one linear form.

## The local factor as a level of the icosian tower (2026-12-24)

Tom: "its glued copies of it", "its a fractal latitice". `Vendor/Whole/Dec24/InversionPath/Tower.lean`: `1 − X^(5^(n+1))`
is `1 − X^(5^n)` times the fivefold block at `X^(5^n)` (`layer_factor`), `P 0` is the level `5²` (`selberg_factor_layer`),
the golden pair is at the bottom of every level (`golden_pair_every_layer`), and on the level of degree `5^n` of the
tree's `RH.IcosianTower` the Frobenius of 2 has order `5^n` (`frobenius_two_order`), so its Euler factor at the second
level is `1 − X²⁵`. Reading (classical, not in Lean): the paper's function is that level's zeta function with every prime
made to run the full cycle; the real one is a product of Dirichlet `L`-functions. Notes:
`../../plans_2026-12-24/inversion_path/NOTES.md`.

## Not read, not checked

- The proof part of their Lean, line by line (the kernel has; I have not), and the other three Zenodo files.
- The paper's lemmas against the Lean's: which Lean declaration is Lemma 2.1, 2.2, 5.1, 6.1.
- Gu and Iskander's 75 pages; the FireflySentinel repositories; the Tau Ceti roadmap files.
- Whether the Selberg class as the paper states it (§1.1) is the class as the literature defines it, condition by
  condition.

## Resume here

Done: fetched, built, statement read. Open: a second reader for whether `IsSelberg` is the literature's class condition
by condition; the join to `RH.HeckeDimension` (`plans_2026-12-19/hecke_dimension`), where the degree-2 threshold is
stated.
