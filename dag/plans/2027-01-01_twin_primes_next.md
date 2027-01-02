# 2027-01-01: twin primes, where it stands after the whole-tree search

Tom, 2027-01-01: "fuck the bounded gaps we have the solution", "dude you are not looking its time ot go to bed". Then: "solve the twin
primes we should have the material you need to understand where we are with twin prime and what we need and serach the repo (throughly
all folders) for math to close it.. don't just use keywords use the math and the concepts".

## Stands

- `RH.TwinParity.twinParityZ` (join 838): `(1/x) Σ_{m < x} μ(m² − 1) → 0`, from OpenAI's two-point Chowla. `frey_ranks_average`, `epoch_ranks_average`.
- `RH.BoundedGaps.prime_gap_le_246` (join 834), and now `exists_polignac_le_246` (join 848): some even `h ≤ 246` is a difference of primes infinitely often.
- `RH.ChowlaAll.chowla_two_point`, `RH.ChowlaMany.chowla_many_point` (joins 817, 839): Chowla over `𝔽_q[t]`, fixed degree, large `q`.
- New (join 848): `RH.TwinFq.twinPrimeStatementFq`, the twin prime theorem over `𝔽_q[t]` for every `q ≥ 7` and every constant shift; `infinite_isTwinPairFq`; `tuples_of_odd_prime`.
- Open: `RH.TwinPrime.TwinPrimeStatement`, the statement over `ℤ`.

## The four readings the earlier pointer listed, now read

| file | what it holds on twin primes | an argument that they are infinite? |
|---|---|---|
| `docs/DERIVATION_CHAIN_CLEAN.md` (60 mentions; read: lines 340–452, 1880–1895, 3018–3102, 35395–35432, and every other mention) | Structure 3: the kissing numbers sit between twin pairs, `6` between `(5, 7)`, `12` between `(11, 13)`, `138` between `(137, 139)`; `K_d² − 1 = 35, 143` are the twin products; "`K_d` stable ⇔ `(K_d − 1, K_d + 1)` twin primes"; "twin primes = geometric frustration"; the cofactors `c_n = (144ⁿ − 7ⁿ)/137` have twin prime factors. §17.9E.3, a conjecture: "RH and the Twin Prime Conjecture may be dual aspects of the same structure", RH vertical and spectral, twins horizontal at gap `2 = K₁`, joined by `K₂ = 6 = 3 K₁`. | No. §17.9F lists it under conjectured. |
| `intake/raw/thesis_other/13_engagements_open_conclusions/chapter.md` §§13.1.7, 13.4b, with `sage/_out/05_twin_prime_equation_in_the_one_family.txt` | The same three brackets; `199 = L₁₁` is the twin of the electron's level `197`. The "twin prime equation" is the `g − 2` member of the one Banach family, run at `199` with the electron's digits and the parity `(−1)^k`: `a₁₉₉` within `0.78` ppm of `a_e`. The load is carried by equal `H(p)`, not by the distance `2` (`(349, 347)` fails). | No. It is about four levels. |
| `intake/raw/thesis_other/Refs/notes/OVERLAP_with_DERIVATION_CHAIN.md`, `dag/plans/2026-12-25_big_picture.md` (joins 420–517), `dag/plans/2027-01-01_derivation_chain_work_list.md` | The twin link `b(p) b(p + 2) = b((p + 1)² − 1)`, the pair hole, Kuznetsov's terms at a pair, the Coxeter and icosian arithmetic of `143`, `144`. The work list grades the origin document's twin claims: fit, wrong (`47`), proved arithmetic (`K_d² − 1`), open conjecture (17.9E.3). | No. Each takes the pair as given; join 13650 says the infinitude of twin rungs is the twin prime conjecture. |
| the Turok notebooks' `160_g2_equation_in_the_one_family.txt` and write-ups | The `g − 2` equation again. | No. |

## The search, by route (five readers, every folder; the Lean on the subject read whole)

| route | where it was looked for | the strongest thing found | why it does not reach the pairs |
|---|---|---|---|
| a lower bound for `Σ Λ(n) Λ(n + 2)`, or any count of pairs over `ℤ` | `Dec30/TwinLink` (81 files), `Dec30/TwinPrime`, `WindowAverage`, `FreyChain`, `SpinningTop`, `LeadJoins`, `compute/pair_primes_2026-12-29` | identities at a given pair (`twin_link`, `pair_hole_chain`, `twin_square_counts`); three twin rungs by computation (`ladder_twin_chain`) | every statement has `p`, `p + 2` prime as a hypothesis; `WholeChain` lists "that `p + 2` is prime" as open |
| level of distribution | `Dec26/PrimesInAP`, `Jan01/BoundedGaps`, the ports | `psiAP_bound_uniform` (square-root error, every modulus), `bombieriVinogradov` at `θ < ½`, `least_prime_AP_sharp` | level `½` gives 246; Elliott–Halberstam (not in the tree or the catalogue) would give 12, its generalised form 6; no level gives 2 |
| Möbius randomness | `Jan01/TwinParity`, `ChowlaAll`, `ChowlaMany`, `Dec24/PrimeErrors`, `Dec25/ZetaDirac`, `Dec31/PrimonGas` | `twinParityZ`; `mertensSqrt`; `thetaChi_bound` | fixed forms and a fixed character; `o(x)` statements, and the pairs have density `0` |
| bilinear sums, large sieve, sieves | `Ports/GrhCompact`, `Ports/OpenaiErh`, `Vendor/P2M`, PNT+ in `intake/raw/thesis_rh/lean_rh_final` | Heath-Brown's quadratic large sieve (`TwistMoment.quadratic_sieve`); Selberg's `Λ²` sieve and Brun–Titchmarsh (upper bounds); Pólya–Vinogradov; `RowSieve` (Deshouillers–Iwaniec, a named input) | the large sieve's kernel is the Jacobi symbol `(m/n)`, not `1[mn + 2 prime]`; no Vaughan identity, no Type II sum over primes, no lower-bound sieve, no Chen |
| circle method | `intake/raw/plans_2026-11-22/hecke_touch` (`even_barrier.py`), `Nov22/ScratchHeckeTouch` | measured: the minor arcs at one shift are `0.03` of the main term at `N = 2²¹`; Parseval's bound is 300 times larger and exceeds the main term | no bound for `∫_minor |S|² e(2α)` anywhere; the notes: "No route from GRH to binary Goldbach is known, and none was found here." |
| zeros and pairs | `Theorems/`, `Solutions/`, `Vendor/P2M` (Zeta23), `RiemannHypothesis/PairCorrelation*.lean`, `Dec31/DeepLine` | `Zeta23.PrimeSide.prop_PP`: the one place `Σ Λ(n) Λ(m)` occurs, with the off-diagonal (the pairs `m = n + 2` among it) bounded above by the Montgomery–Vaughan inequality; Montgomery's identity on an abstract multiset (`pairSum_eq`, `keyProposition_holds`) | every explicit formula in the tree is linear in `Λ`; no two-point formula; the pair correlation is not tied to `ζ`'s zeros, and with it one gets only averages over the shift |
| primes with a second condition | `Dec29/FormalConjectures` (Hooley, Mills), `Dec25/InputJoins` (effective Chebotarev), `Dec24/CyclotomicStitch`, `Jan01/CurveSatoTate` | `hooleyHypothesis`, `ChebotarevBound`, `frobenius_law` | each constrains Frobenius at `p`; "`p + 2` prime" is a condition at every `q ≤ √x`, with local densities `1/(q − 1)` whose sum diverges, so the sieve cannot be cut |
| trace formulas, the primon gas, holes | `Dec24/GravityLaw/ClassicalLimit/TraceAdm`, `Dec25/TorusJoins/HoleOrbit`, `Dec31/PrimonGas`, `Dec29/TrappedLight/PairPrimes` | `odd_trace_formula`, `prime_holes`, the gas's one-point functions, `pairs_unlinked` (all pairs, no shift) | one-point; `PairPrimes` says of `Σ λ(p) λ(p + h)`: "open for every Hecke eigenform" |
| the Frey curves | `FreyChain`, `TwinForced`, `SpinningTop/TwinRule` | `twin_parity_nodes`: `μ(n) μ(n + 2)` is the product of the node signs; with `TwinFreySign`, the rank parity | parity is `+1` for two odd bad primes and for four, six, …: it cannot pick out "exactly two" |
| over `𝔽_q[t]` | `Dec30/TwinPrime`, `ChowlaAll`, `ChowlaMany`, `Dec13/TwinGoldFqt` | exact counts in degrees 2, 3, 4; Chowla at large `q`; Lichtman's pole step | fixed degree, large `q`; the integers are `q` fixed, degree large. `no_polynomial_character` proves `m ↦ μ(m² − 1)` is `g(D(m) mod M)` for no polynomial `D`: Pellet has no counterpart over `ℤ` with a bounded conductor |
| accepted outside proofs | OpenAI's catalogue, all 372 results (`intake/raw/openai_bridge/CONTENTS.md`); AxiomMath; Prove2me; calr3 | 003 (no Landau–Siegel zeros: this closes Heath-Brown's route from a Siegel zero), 007 (two-point Chowla, fixed forms), 011 (`μ(p − 1) = 1` infinitely often), 029 (Artin, `≥ c x/log² x`) | no twin primes, k-tuples, Bateman–Horn, Schinzel, Sophie Germain, binary Goldbach or Elliott–Halberstam among them |

## What is missing, exactly

With `Λ = μ * log`: `Σ_{n ≤ x} Λ(n) Λ(n + 2) = −Σ_d μ(d) log d · Σ_{m ≤ x/d} Λ(dm + 2)`. The part `d ≤ x^{1/2−ε}` is primes in the progressions
`2 mod d`, which `psiAP_bound_uniform` gives with the Hardy–Littlewood main term `2C₂ x`. The part `d > x^{1/2−ε}` has `m < x^{1/2+ε}` and is

  `Σ_{m ≤ x^{1/2+ε}} Σ_{d ≤ x/m} μ(d) log d · Λ(dm + 2)`.

So `TwinPrimeStatement` follows from the tree's theorems and any one of:

1. `Σ_{m ≤ x^{1/2+ε}} |Σ_{x^{1/2−ε} < d ≤ x/m} μ(d) log d · Λ(dm + 2)| = o(x)`: the Möbius function on shifted primes, in progressions to moduli
   past `√x`. (This is the second part itself; with it the sum is `2C₂ x + o(x)`.)
2. Two-point Chowla `Σ_{t ≤ T} μ(ft + a) μ(mt + b) = o(T)` with a saving summable over `f`, `m` up to powers of `T` (apply `Λ = μ * log` to the
   second factor too). `LiouvilleLogSaving` has one constant for each pair of forms, and most of the mass is where `T` is bounded.
3. `∫_minor |S(α)|² e(2α) dα = o(x)`, `S(α) = Σ_{n ≤ x} Λ(n) e(nα)`.
4. OpenAI's marked Type II estimate (next section) with no marks: `Σ_{m,n} α_m β_n 1[mn − 2 prime] ≪ x L^{−D}` for `α_m = 1[m prime] − 1[m rough]/(V(W) log m)`
   and every bounded `β` on rough `n`. It is proved for `K ≥ K₀` marks on the shifted number.

None of the three is a statement about zeros of `L`-functions; GRH enters only through the first part.

## The two leads, fetched and read (Tom: "chase this hard")

Source: `openai/math` at `a2bbc6fd79ca`, `preprints/`. Copies in `literature/papers/openai_2026-*.pdf`. Four manuscripts; none has a Lean proof in
OpenAI's catalogue, so none is an accepted Lean proof and nothing in the tree may rest on them as proved.

| paper | read | what it proves |
|---|---|---|
| *Prime predecessors with an even number of prime factors* (17 Sept 2026, 45 pp.) | §§1, 2, 4.1, 5, 8; statements of Thms 4.1, 6.1, 7.1 | Thm 1.1: infinitely many primes `p` with `p − 1` squarefree and `Ω(p − 1)` even. The weight `A(u)` on `u = (p − 1)/2` (§5, (5.3)) has exactly `r₀(j_x + 1)` primes in the bands `Q_j` (`j_x ≈ log₂ log x` bands) and an odd number of primes from about `0.2 log log x / log 2` groups `P_g`. So `Ω(p − 1) ≍ log log p`. |
| *The Poisson–Dirichlet law for prime predecessors* (24 Sept 2026, 74 pp.) | §1, §3 to (3.9), Prop 4.1 and its choice of `K`, Thm 7.1 and §7.2 | Thm 1.1: for a prime `p ≤ x` chosen uniformly, the logarithms of the prime factors of `p − 1` follow `PD(1)` (Ford–Konyagin–Luca; Granville's `#{p ≤ x : P⁺(p − 1) ≤ x^{1/u}} ~ π(x) ρ(u)`). **Thm 3.1, the engine of all four papers** (below). |
| *Primitive roots for every admissible integer base* (4 Oct 2026, 92 pp.) | §§1, 2 to Lemma 2.4, §10 to Prop 10.3, §12.1 | Prop 2.1: `≫ x/log² x` primes `p ∈ (x, 2x)` in a fixed class with `p − 1 = c r Q`, `c ∈ {2, 4}`, `Q > x^{0.9}` prime, `r` a product of primes in `(exp(L^{0.1}), exp(L^{0.3}))` with at least one from each of `K` groups. Thm 1.2: no zero of any finite-order Hecke `L` of a cyclotomic field with `μ₁₂` in `Re s > 1 − 10⁻⁶`. With them, Artin's conjecture in the form `≥ c_a x/log² x`. |
| *Weighted dilation graphs, smooth shifted primes and totient fibers* (24 Sept 2026, 68 pp.) | abstract and its use in the other three | `x^{1−o(1)}` primes with smooth predecessors; the graph transference the others import. |

**The engine: the one-sided marked Type II estimate** (Poisson–Dirichlet paper, Thm 3.1; quoted as Thm 10.1 in the primitive-roots paper). `L = log x`,
`W = exp(L^{0.24})`. Fix `K` groups `P_i = {p : exp(L^{a_i}) ≤ p ≤ exp(2L^{a_i})}`, `0.1 < a₁ < ⋯ < a_K < 0.2`, and the marked weight
`𝒲(h) = q^{ω(h) − K} ∏_i ω_i(h)/V_i`, which is `0` unless every group has a prime dividing `h`. For `H_m, H_n ≥ x^δ`, `H_m H_n ≍ x`, any `F` with
`|F| ≤ 1` and `F(ph) = F(h)` for the group primes, `α_m = m^{iv}(1[m prime] − 1[m rough]/(V(W) log m))` on an interval of `[H_m, 2H_m]`, and any
`β_n` on rough `n ∈ [H_n, 2H_n]` with `|β_n| ≤ L^C`:

  `Σ_{m,n} α_m β_n F(mn − 1) 𝒲(mn − 1) ≪ x L^{−D}`,  **if `K` is sufficiently large in terms of `δ, C, D, q`**.

In words: inside a bilinear sum over `d = mn`, "m is prime" may be replaced by "m is rough" times its density, provided the shifted number `d − 1`
carries `K` marks. With Bombieri–Vinogradov for the first divisors and a sieve, that yields primes `d` with `d − 1` of any prescribed shape `F` on its
unmarked part: `F(h) = 1[h/h_P = cQ, Q prime]` gives Prop 2.1.

**How the marks are used** (§3.1). Choose one prime from each group dividing `mn − 1`, product `b₀`, and write `mn − 1 = b₀ h`. Cauchy's inequality in
`h` gives the square `Q_Y = Σ α_m ᾱ_r β_n β̄_s` over `mn − 1 = ah`, `rs − 1 = bh` for a common `h`, with `a`, `b` each a product of `K` marks: the
determinant relation `b·mn − a·rs = b − a`. Its minor arcs are an operator moment (Prop 4.1, `(1/UV) Σ ⟨u_P, (AA*)^R u_P⟩ ≤ L^{−E₀N}`), and the
number of marks is fixed there by "choose `K` so that `.005K > G + 2`" for a saving `L^{−G}` (p. 28). The major arcs use only the cancellation of `α`
against characters of modulus `≤ L^{A₀}`.

**Where it meets the twin statement.** The missing estimate of the section above is this theorem with **no marks**: `K = 0`, every `F` is then
invariant, and `F = 1[h prime]` gives `Σ_{m,n} α_m β_n 1[mn − 2 prime] ≪ x L^{−D}`, the Type II estimate for the sequence `{d : d − 2 prime}`. OpenAI
prove it for `K ≥ K₀`, with each mark worth about `(log x)^{−0.005}`; at `K = 0` the Cauchy step has no `a`, `b` to sum over (the only solutions of
`mn − 1 = h = rs − 1` are `mn = rs`), and the method says nothing. A twin pair has no marks: `p` and `p + 2` are prime. Marks on the middle `p + 1`
do not help, since then two shifted numbers must be prime and `F` would have to depend on the marks.

**The same thing as an average.** `P⁺(p − 1) > x^{1−ε}` means `p = mQ + 1` with `Q` prime and `m < x^ε`. So the Poisson–Dirichlet law counts pairs of
primes `(Q, mQ + 1)` summed over every multiplier `m < x^ε`, for each fixed `ε > 0`: `(log(1/(1 − ε)) + o(1)) π(x)` of them, which is the
Hardy–Littlewood count averaged over `m`. Sophie Germain's primes are the single term `m = 2`, and twin primes the single term of the same average
for `p + 2 = mQ`. One term has probability about `C/log x`, and a limit law at fixed `ε` does not see it. Almost every `m` has marks; `m = 1, 2` have
none.

**So.** OpenAI's way past parity is through extra small prime factors on the shifted number. It reaches every shape of `p − 1` that has `K₀` of them,
with the parity of `Ω` prescribed (Thm 1.1 of the first paper) or one large prime cofactor (Prop 2.1). It does not reach a shifted number that is
itself prime. Nothing in these papers, and nothing in the tree, lowers `K` to `0`.

## The structural route (Tom: "not on bounds but the cyclotomic fields, the two twisting fields, and the triality"; "you're missing connections we have already built")

The search above was organised by estimate and passed over what the tree had built on structure. Read whole since: `Dec28/TrialityJoin`,
`Dec30/FreyChain/{Chain, TwinFrey}`, `Dec30/TwinPrime/{TwinFrey, FrickeCharacter}` and the headers of `QuarticTwinFrey`, `QuarticOctic`, `OcticSums`,
`Dec31/SpinningTop/{TwinEpochs, TwinRule}`, `Jan01/EpochTwist/*`, `Jan01/ChowlaMany/{TwinFrey, Legendre}`, join 850 (`Jan01/PrimeTuples`).

| object | what the tree has | Lean |
|---|---|---|
| the two twists | a quadratic twin pair is two non-squares `d`, `d − 4`; over `ℤ` the twin parity is the product of the node signs `−(2/p)` at `p ∣ n`, `−(−2/p)` at `p ∣ n + 2`; the twin Frey curve and its twist by `−2` (the epoch at `u = n/2`) differ in parity by `χ₈′(n)` | `twin_quadratic_iff`, `four_card_nonsq_pair`, `twin_parity_nodes`, `twin_twist_chi` |
| the twin Frey family `y² = x(x − n)(x + 2)` | it carries the twin parity over `ℤ` and the degree-4 twin count over `𝔽_q`; its fibre `n = 2` has the Gaussian trace, its fibre `n = −1 − √2` the form of `ℚ(√−2)`; the octic part is there exactly when `2`, `−2` are squares | `tf_two`, `tf_theta_sq`, `degreeFour_twinFrey` (`DegreeFourCount` is proved, join 876), `chi4_part` |
| the cyclotomic characters | degree 2: `χ₋₄(q)`; degree 3: cubic Jacobi sums; degree 4: quartic and octic Jacobi sums | `card_twin_quadratic_chi4`, `nine_card_twin_cubic_one`, `sixteen_card_twin_quartic` |
| the three shifts | the three-point sum of degree 2 at `0, n/4, −1/2` is `q tf(n)`; the shifts permute as the anharmonic group; `D₄`'s triality is the triple product at one prime | `tripleQuad_twinFrey`, `shifts_fix_j`, `RH.TrialityJoin.triple_decomp` |

Joined in join 859 (`Jan01/TwinFq/Cyclotomy.lean`): two twists decide the tower `X^{2^k} − β` in every degree and count it exactly, `(q − 1)/4`; the two nodes of
the twin Frey family carry the twists by `2` and `−2`; the step `n ↦ n + 2` is a quarter turn on `χ₈, χ₈′`; the three shifts fix the fibres `n = 2` (`j = 1728`)
and `n² + 2n + 4 = 0` (`j = 0`).

Confirmed by Tom: the two twisting fields are `ℚ(√2)` and `ℚ(√−2)`. Also already built and found on the second pass: `Dec31/RootTriangle` (`three_forms`,
`splits_and_adds`: every odd prime splits over `−1`, `−2` or `2`; `ChainTwins`; `TrialityPlanes`, `TrialityColours`; `CyclotomicLattice`). Joined in join 860
(`Jan01/TwinFq/TwoFields.lean`): the step in `Gal(ℚ(ζ₈)/ℚ)` is `×3` or complex conjugation; Frobenius at `p` on `√2` and at `p + 2` on `√−2` are one sign; the pair's
members are norms from `ℚ(√−2)`, `ℚ(i)`, `ℚ(√2)` in turn; over `𝔽_q` exchanging the pair exchanges the two nodes and twists by `χ(−1)`.

Tom, 2027-01-01: "what if the twin primes tell us where the particle and forces are", "what about the sqr3". Join 866 (`Jan01/TwinFq/VacuumCircle.lean`): with `K = p + 1` the twin
step is complex conjugation on the roots of unity of order `2K`; the pair is one circle of `K` points, compact at `p` (the elements of `𝔽_{p²}` that Frobenius inverts) and
split at `p + 2` (all of `𝔽_{p+2}ˣ`). `√3` never tells the twins apart (`12 ∣ 2K`), `i` and `√−3` always do, `√2` and `√−2` record whether `4 ∣ K`. Of ym_gap's points
`x_N = (√N − 1)/(√N + 1)` of `ℤ_N` (`DiagonalBisector`, `BisectorWick`: the cusp at `N = 2`, the gauge field's Hagedorn point on `[111]` at `N = 3`, `su(1,1|1)` at `N = 5`) a
twin pair shares `x₃` always, `x₂` exactly when `4 ∣ K`, `x₅` exactly when `5 ∣ K`. Middles the tree names: `6`, `12` (`kissing_twins`), `18`, `30` (Coxeter numbers), `138`
(origin document), `240` (kissing number of dimension 8, all three points shared). Not proved: that a particle or a force sits at a middle.

Tom, 2027-01-01: "can you prove for all z", "the cycles continue we have for all N", then "degrees above 4, and the twin prime statement over ℤ is what we need to solve". Join 877 (`Jan01/TwinFq/AllFields.lean`): for every `N` at once, `n`, `n + 2` are twin primes exactly when Euler's criterion holds in every quadratic field at both (`twin_iff_all_fields`). Over `𝔽_q[t]` two fields decide primality up the whole tower; over `ℤ` no finite set does (`no_polynomial_character`) and all of them do. What is left over `ℤ` is unchanged: infinitely many `n` passing, equivalently the marked Type II estimate with no marks (join 852).
Degrees above 4 over `𝔽_q[t]`: for `q` large against the degree, the twin count in every degree is the case `k = 2`, `h = (0, c)` of `RH.PrimeTuples.prime_tuples_every_degree` (Bary-Soroker), being built now by another session (`dag/plans/2027-01-01_prime_tuples_every_degree.md`: steps 1 and 2a done, 2b–3b running). For fixed `q` and every degree (Sawin–Shusterman; Lichtman's short proof, read 2026-12-13 in `intake/raw/plans_2026-12-13/twin_gold_fqt/NOTES.md`) the inputs not in the tree are Deligne's Weil II for `H^i_c` of affine varieties and the Betti bound for intersections of quadrics; the tree has Weil I in every dimension for smooth proper varieties (`RH.WeilDischarge.weilConjectures`) and Pellet.
Tom then chose "Fixed-q every degree". The plan is `dag/plans/2027-01-01_twins_fixed_q_every_degree.md` (the paper, downloaded and read whole; Weil II `LAdicSheaf.weightBound` and the trace formula in every dimension are in the AxiomWeil port, unconditional). Join 890: the statements (`Jan01/TwinEveryDegree/Defs.lean`, `Statements.lean`) and the main term, proved (`mainTermBound`). Left: Props. 1 and 2 from the two cohomological inequalities, the assembly, and the inequalities themselves. Join 911: Props. 1 and 2 and the Section 1 assembly proved, `twinCount_of : ClassComparison F → ShortComplete F → TwinCountEveryDegree F`; left: (I) and (II).

Where the structure stands over `ℤ`: it places the sign `μ(n) μ(n + 2)` on the two twists. It does not yet say that `n` and `n + 2` are prime. In `𝔽_q[t]` one
twist being non-trivial makes `X^{2^k} − β` prime; for a whole number no character of a fixed field does (`no_polynomial_character`).

Closed 2027-01-01 (join 876, `Jan01/DegreeFour`, `RH.TwinPrime.QuarticNu.degreeFourCount`): `DegreeFourCount` for `q ≡ 1 (mod 4)`; degree 4 is counted exactly for every odd `q`.
Open in the tree's own line: the count of the `ℓ`-tower in Jacobi sums of order `ℓ`;
the trace at the fibre `n² + 2n + 4 = 0` as the cubic Jacobi sum.

## Built this pass (join 848)

`Vendor/Whole/Jan01/TwinFq/Infinite.lean`, `Vendor/Whole/Jan01/BoundedGaps/Polignac.lean`: standard axioms, built.

## The waves at `h = 2`, and the Frobenius phase of 163 and 167 (Tom, 2027-01-01: "apply the waves interference and new math to twin primes", "has something to do with phase of the forbenius 163 167")

**The interference route is being built** in `Vendor/Whole/Jan01/AlmostEveryGap/` (another session, same day; plan `2027-01-01_almost_every_gap.md`): the pair count at gap `h`
is the `h`-th harmonic of `|S|²` (`harmonic_eq`), the bright fringes give `𝔖(h)` (`singSeries_even`), GRH makes the rest faint, and Parseval gives every gap but
`C x^{3/4} log¹⁶ x`. At one named gap it stops: the faint part carries energy `x log x`, the signal at `h = 2` is `x`, and nothing known sets the phase of the faint
part at `h = 2`. Among even gaps `h = 2` has the smallest singular series (`𝔖(h) = 2C₂ ∏_{p ∣ h, p > 2} (p − 1)/(p − 2) ≥ 2C₂`, equality exactly at powers of 2):
of all even gaps, the twin gap gets the least help from the clocks.

**The Frobenius phase of 163 at 167** (computed 2027-01-01, point count over `𝔽_q`, not Lean). On the curve with CM by `ℚ(√−163)`, `j = −640320³`, the trace of
Frobenius at `167` is `a = 4`: `a² − 4·167 = −4·163`, so Frobenius is `π = 2 + √−163`, `|π|² = 167`, phase `cos θ = 2/√167`. The pair `163, 167` is one Frobenius:
the gap `4 = 2²` is `(Re π)²`. The law (Deuring; class number one): for `D ∈ {3, 7, 11, 19, 43, 67, 163}` and a prime `q = D + h²`, Frobenius at `q` is `h ± √−D`,
trace `±2h`. At Euler's primes `n² + n + 41` the same curve has `4q = (2n + 1)² + 163`, trace `±(2n + 1)` (computed at `41, 43, 47, …, 373`).

**What it gives twins.** The gap `2` is not a square, so no twin pair is of that form. The nearest reading is `2(p + 2) = |2 + √−2p|²` in `ℤ[√−2p]`: Frobenius at
`p + 2` in the ring class field of `ℚ(√−2p)` is the class of the ramified prime over `2`. That holds for every `n` with `n + 2` prime, `n` prime or not: the phase
is read off after the pair is given, and it does not say that `p` is prime (as every structural reading so far). Within one CM field two twin Frobenius traces
satisfy `t′² − t² = 8 − D(u′² − u²)`; at `u = u′ = 1`, `D = 163` the only solution is `41, 43`.

Open, as before: infinitely many `n` with both prime; the phase would have to act on the pair, not be read from it.

Built 2027-01-01 (join 923, `Vendor/Whole/Jan01/Frobenius163/Frob167.lean`, standard axioms): `RH.Frobenius163.trace_eq` (`a₁₆₇ = −4` on LMFDB 26569.a1), `twist_trace_eq` (`+4` on its twist by `−1`), `frobenius_root` (`π = −2 + √−163`).

On the shtuka (join 935, `Frobenius163/PlaceSteps{,Join}.lean`): across every cousin pair the supersingular places go up by exactly one (`cousin_places`); across twins they stay (`p ≡ 5 mod 12`) or drop by one (`p ≡ 11 mod 12`, `twin_places`). At a given pair, no count of pairs.
By Deuring (join 938, `PlaceCorners.lean`): the place that enters across a cousin pair is the corner `j = 0`; across twins `j = 0` leaves and `j = 1728` changes sides.
The Frobenius at 167 is `π = −2 + √−163` (join 971, `Frob167Deuring.lean`): `φ² + 4φ + 167 = 0` on the points, `(φ + 2)² = −163`, and Deuring lifts it to characteristic zero.
The Frobenius at 167 fixes `Ē[2]` and `φ + 3` kills it (join 994, `TwoTorsion167.lean`); left for identifying the lift with 26569.a1: the division by 2, the Deuring-lattice form of the class, `j((1 + √−163)/2) = −640320³`.
