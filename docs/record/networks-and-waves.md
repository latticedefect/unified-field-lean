# Networks of curves, and Hecke waves

The supersingular networks, Serre’s law, one statement for both open targets, and the Hurwitz quaternions.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Light and matter on the networks](https://latticedefect.github.io/unified-field-lean/cusp.html), [New in Lean: 27 and 28 December](https://latticedefect.github.io/unified-field-lean/dec28.html), [Hysteresis and condensation](https://latticedefect.github.io/unified-field-lean/hysteresis.html).

**On this page**

- [A mass gap at every prime level, and what a gap is](#a-mass-gap-at-every-prime-level-and-what-a-gap-is)
- [One root for both targets: every state above the vacuum is past extremal](#one-root-for-both-targets-every-state-above-the-vacuum-is-past-extremal)
- [The network's root carried over: to the lattice through one box, to the waves through closure](#the-networks-root-carried-over-to-the-lattice-through-one-box-to-the-waves-through-closure)
- [The one box at the network's ratio, and the network filling the band from Serre's moments](#the-one-box-at-the-networks-ratio-and-the-network-filling-the-band-from-serres-moments)
- [The trace of the supersingular step is bounded independently of the level](#the-trace-of-the-supersingular-step-is-bounded-independently-of-the-level)
- [The Hecke relation for the modular polynomials, and Serre's law for the supersingular networks](#the-hecke-relation-for-the-modular-polynomials-and-serres-law-for-the-supersingular-networks)
- [Averaged over every flux, a network has no condensate and no metastable hole](#averaged-over-every-flux-a-network-has-no-condensate-and-no-metastable-hole)
- [Supersingular curves from one polynomial](#supersingular-curves-from-one-polynomial)
- [What the Ricci flow sheds is mirror-symmetric, at every prime level](#what-the-ricci-flow-sheds-is-mirror-symmetric-at-every-prime-level)
- [The quaternions of norm ℓ and the covers of degree ℓ](#the-quaternions-of-norm-ℓ-and-the-covers-of-degree-ℓ)
- [The Hurwitz walk on SU(2), and the forms of level 2 as theorems](#the-hurwitz-walk-on-su2-and-the-forms-of-level-2-as-theorems)
- [Eichler's link at every weight: the sums of the gauge group over the lattice are a Hecke algebra](#eichlers-link-at-every-weight-the-sums-of-the-gauge-group-over-the-lattice-are-a-hecke-algebra)
- [The walk of a genus in the transfer operator's shape](#the-walk-of-a-genus-in-the-transfer-operators-shape)
- [Hecke operators on hyperbolic five-space](#hecke-operators-on-hyperbolic-five-space)
- [One eigenform for all primes, at every prime level](#one-eigenform-for-all-primes-at-every-prime-level)
- [The network at 167 and the forms of level 167: one list of tones, at every prime](#the-network-at-167-and-the-forms-of-level-167-one-list-of-tones-at-every-prime)
- [The forms of level 334 are the modes of the network's edges](#the-forms-of-level-334-are-the-modes-of-the-networks-edges)
- [Frobenius as a measurement, and the golden qubit at 167](#frobenius-as-a-measurement-and-the-golden-qubit-at-167)
- [The Eisenstein series of the modular surface, and Maass and Selberg's relation](#the-eisenstein-series-of-the-modular-surface-and-maass-and-selbergs-relation)
- [Classical theorems first proved in Lean here](#classical-theorems-first-proved-in-lean-here)

## A mass gap at every prime level, and what a gap is

The walk on the supersingular elliptic curves modulo `p` has a vacuum and a gap, `2√ℓ/(ℓ+1) < 1`, in the definition
the Yang–Mills transfer operator uses, for every prime `p` and every prime `ℓ ≠ p`
(`RH.PictureJoins.brandt_hasRatio_every_level_supplied`). Between the two even unimodular lattices of rank 16 the gap
is `691·t(p)`, proved for the lattices themselves (`RH.WittSixteen.massGap_691`), and it is positive at every prime
(`RH.D16Rung.massGap_lattices_every_prime`). A step contracts everything off its vacuum by `r` exactly when it
contracts the area spanned by every pair of states by `r²` (`eigen_ratio_iff_area` in
[GrassmannLevels](../../Vendor/Whole/Dec25/GrassmannLevels/)). The gap is a boost against a rotation:
`(q + 1) − λ = 2√q (cosh η − cos θ)` (`RH.BoostRotation.gap_eq`).

## One root for both targets: every state above the vacuum is past extremal

A step with a vacuum, read at `q`, makes a state of value `l` the hole of value `(q + 1) l / vac` and spin `√q/2`; the
vacuum itself is the photon `q + 1`, the one state with two horizons (`RH.PastExtremal.Step.vacuum_two_horizons`). The
root asks that every other state be in the band, no two horizons (`Step.Root`), or strictly, none (`Step.StrictRoot`).
Three instances. Proved on the network of curves: every half-step family with the Ramanujan bound, so the
supersingular curves of every prime level `p` with the step at every prime `ℓ ≠ p`, no hypothesis left (`brandt_root`,
`every_level_root`). Root I's `RamanujanPetersson` is the root on the odd Hecke waves, vacuum the constant of value
`p + 1` (`rp_iff_root`). The volume-uniform gap of the 4D `SU(N)` lattice is the strict root at one `q` in every large
volume (`uniformGap_iff_root`), proved in this form for `SU(2)` up to `β = 2/5` and every `SU(N)` up to `β = 1/14`
(`root_two_fifths`, `root_fourteenth`), and through the same equivalence as far as the gap is known since 31 December: `11/25` for `SU(2)`, `9/40` for
`SU(3)`, `N²/40` for `N ≥ 4`. The two open instances restate the tree's `rp_iff_band` and
`uniformGap_iff_past`; what is new is that they are one statement with a proved case, uniform over the primes on one
side and over the volumes on the other. Not covered: `WaveZerosOnLine`, `LimitsAreArea` and Root II.

## The network's root carried over: to the lattice through one box, to the waves through closure

At the coupling matched to `q`, one `SU(2)` link has the network's ratio `2√q/(q + 1)` by the choice of that coupling
(`RH.PastExtremal.link_is_network`); that the network is made of unit quaternions, which are SU(2), is a reading and
not a theorem. In every volume of side at least 4 the eigenvalue of every state above the vacuum of the `SU(2)`
lattice is then at most that ratio to the fourth power (`eigen_low`, `excited_at_network`). This is the eigenvalue
itself, not divided by the vacuum's, so it is not yet a gap. If one box of side `L₀` is pure enough,
`160 · low^{L₀−2} · Z(2) ≤ r^{L₀} · Z(L₀)` with `r` below the network's ratio, the lattice is a strict root at `q` at
every side from `2L₀` (`su2_root_of_box`, `su2_root_of_orbits`). For `SU(N)`, `N ≥ 3`, and `β ≤ ½` the same holds with
the quark's link as the ratio (`colour_root_of_orbits`, `exists_matched`); there the match is a number only, and the
network behind it would be the definite `U(N)`, whose root is the Hecke-root condition of
`RH.GLnPolarized.Compact.zeros_on_line_of_unitary`. Since 2026-12-31 that root holds on constantterm/gln's purity theorem at every
place where Frobenius has different eigenvalues (`RH.GLnRoots.unitary_root`), and the ratio of the `U(N)` network,
`N q^{(N−1)/2}/(1 + q + … + q^{N−1})`, is below one at every level (`uRatio_lt_one`).

To the waves the root passes through closure: the band is closed, so a wave whose `λ_p` is a limit of network values
at `p` is a root there, and if every wave is, `RamanujanPetersson` holds (`wave_root_of_network_limit`,
`rp_of_network_limits`); if the network's values fill the band (`NetworkDense`) it is an equivalence
(`rp_iff_network_limits`). They do, at every prime (`RH.SerreLaw.networkDense_supersingular`), so the equivalence has
no hypothesis (`RH.SerreLaw.rp_iff_supersingular`). Open: the one-box inequality at weak coupling, and the `U(N)`
network.

## The one box at the network's ratio, and the network filling the band from Serre's moments

For every `SU(N)` and `β ≥ 0`, one box of side `L₀` with defect `u`, `80u < netRatio(q)^{L₀}`, makes every side
`L ≥ 2L₀` a strict root at `q` (`RH.PastExtremal.root_of_box_defect`); from a condensate of fraction `1 − ε` with
`160ε < netRatio(q)^{L₀}`, the same and the volume-uniform gap (`root_of_condensed_box`, `uniformGap_of_condensed_at`;
at the matched coupling of `SU(2)` with the excitations bounded by the network, `matched_root_of_condensed_box`). As
the coupling weakens the demand tends to `160ε < 1`, the tree's own `uniformGap_of_condensed_box`. On the waves' side,
`NetworkDense` follows from Serre's moments (`networkDense_of_serre`): the step `√mᵢ countᵢⱼ/√mⱼ` is symmetric by
Eichler's balance (`symStep_isHermitian`), its eigenvalues other than the vacuum's are network values (`netEig_mem`),
and if their normalized moments tend to those of Serre's law (`RH.HeckeAngleLaw.plancherel`), Weierstrass and the
law's positivity put a network value within any distance of every point of the band (`dense_of_moments`). So with
`SerreMoments p` at every prime, `RamanujanPetersson` holds exactly when every wave's `λ_p` is a limit of network
values (`rp_iff_of_serre`). `SerreMoments` is proved at every prime (`serreMoments_supersingular`, below). Open: the
condensed box at weak coupling.

## The trace of the supersingular step is bounded independently of the level

At every prime level `p ≥ 5` and every prime `ℓ ≠ p`, the Ramanujan network that `RH.FltInputs.ramanujan_every_level`
builds has `Σᵢ countᵢᵢ ≤ (ℓ + 1) · deg Φ_ℓ(X, X)` (`RH.PastExtremal.TraceBound.every_level_trace_le`, `trace_le`). A
diagonal entry counts places `W` of the degeneracy roof `k(j(q), j(q^ℓ))` over `(x, x)`; each puts `j(x)` on the
diagonal of the modular curve, `Φ_ℓ(j(x), j(x)) = 0` in characteristic `p` (`diag_root`, from the FLT body's
`ModularPolynomialData.eval_jqNModC_mul_eq_zero` evaluated at `W`); the diagonal keeps its degree mod every `p`
(`diagPoly_map_ne_zero`, its leading coefficient a unit); and at level one a supersingular place is determined by its
`j`-value (`ss_evalAt_injOn`, from the moduli-point counts at level one). The network has about `p/12` classes, so the
normalized trace tends to 0: the first of Serre's moments, the law's mean. The higher moments are the next item.

## The Hecke relation for the modular polynomials, and Serre's law for the supersingular networks

For every prime `ℓ` and `m ≥ 1`, `Res_Z(Φ_ℓ(X, Z), Φ_{ℓ^m}(Z, Y)) = Φ_{ℓ^{m+1}}(X, Y) · Φ_{ℓ^{m−1}}(X, Y)^c` in
`ℤ[X][Y]`, `c = ℓ + 1` at `m = 1` and `ℓ` after (`RH.PastExtremal.HeckeRelation.resultant_eq`):
`T_ℓ T_{ℓ^m} = T_{ℓ^{m+1}} + ℓ T_{ℓ^{m−1}}` as an identity of modular polynomials. From the FLT body: `Φ_{ℓ^{m+1}}`
divides the resultant (`ModularPolynomialData.dvd_resultant_of_mul`); at `j(q)`, sent by `q ↦ q^{ℓ^{m+1}}` into the
cyclotomic Laurent series, every fibre splits over the cosets (`minpoly_jqN_map_eq_prod_slots`), and a level-`ℓ` coset
followed by a level-`ℓ^m` coset is a level-`ℓ^{m+1}` coset or backtracks to a level-`ℓ^{m−1}` one
(`HeckeCoset.compose`, three cases, Mathlib only); every `Φ_N` is irreducible (`phiIrreducible_all`), so the quotient
is a power of `Φ_{ℓ^{m−1}}` and the degrees fix the exponent. The square levels: `Φ_N(X, X)` is a nonzero integer
polynomial at every `N ≥ 2` (`SquareDiag.diagPoly_ne_zero`, `j(q^N) = j(ζ^{ab}q^{a²})` only at `N = 1`), so it keeps
its degree mod every prime above its leading coefficient.

On the spectral side, `SerreMoments q` follows from the traces of the Hecke polynomials alone
(`serreMoments_of_trace`: `Tr p_k(count)/h → [k even]`, by the spectral theorem, the Hecke polynomials as a basis, and
the vacuum's multiplicity `o(h)`), and those from bounded loops of the cyclic matrices `c_m` (`trace_limit_of_loops`,
`p_{k+2} = c_{k+2} + p_k`); on the supersingular networks of every level, with `h ≥ (p − 1)/12` classes
(`card_ssPlaces_ge`), `SerreMoments ℓ` holds once a loop of `c_m` sits at a root of `Φ_{ℓ^m}(X, X)`
(`SupersingularSerre.serreMoments_of_cycDiag`). That diagonal follows from the relation read mod `p` on the
supersingular roots: the root-multiplicity matrices `N_k(y, x) = mult_{j(y)} Φ_k(j(x), Y)` satisfy
`N_{ℓ^m} N_ℓ = N_{ℓ^{m+1}} + c N_{ℓ^{m−1}}` (`HeckeMatrix.nmat_rel`), so `N_{ℓ^m}` is the cyclic matrix `c_m` of `N_ℓ`
(`nmat_eq_cycMat`), and `SerreMoments ℓ` holds once the network's entry is the root multiplicity of `j(y)` in
`Φ_ℓ(j(x), Y)` at every large level (`serreMoments_of_entryMult`, `cycDiag_of_entryMult`).

That entry is proved (`EntryMult.entry_eq_rootMult`): along `κ(j) ⊂ κ(j, j_ℓ)`, `ord_W(j_ℓ − j(x))` is `e_β(W)` over
`x` and `0` elsewhere, the norm formula sums it to `ord_y N(j_ℓ − j(x))`, the roof is `κ(j)(j_ℓ)` of degree `ℓ + 1`
with minimal polynomial `Φ_ℓ(j, T)`, and `ord_y` of a polynomial in `j` is its root multiplicity at `j(y)`. So
**Serre's law holds for the supersingular networks** (`EntryMult.serreMoments_supersingular`, and on the networks of
every level `RH.SerreLaw.traceLimit_supersingular`): for every prime `ℓ`, with no hypothesis.

Wired (`Dec28/SerreLaw/Joins.lean`): Eichler's trace limit `Tr p_k(T_ℓ)/h → [k even]` on the networks
(`traceLimit_supersingular`); the closed walks `Tr T_ℓ^{2k}/h → ℓ + 1, (ℓ + 1)(2ℓ + 1)`, and at `ℓ = 2` the thesis's
measured `87, 543` (`walks_six_two`, `walks_eight_two`, against `Theorem_YM2.tree_walks_q2_len*`); the Ihara zeta's
closed cycles `N_m/h → 0` (`iharaCycles_small`: the networks' normalized Ihara zeta tends to the tree's);
`NetworkDense` and `closure (networkVals ℓ) = band` at every prime; and the thesis's continuum limit, stated there
only as `∃ S, S = RamanujanBand q`, as a theorem: `SerreMoments q` with the closure equal to `RamanujanBand q`
(`continuumLimit_genuine`, at `q = 3` `continuumLimit_three`). Two primes at once (`Dec28/SerreLaw/Coprime.lean`): at
coprime levels the Hecke relation has no backtracking term, `Res_Z(Φ_M(X, Z), Φ_N(Z, Y)) = Φ_{MN}(X, Y)` over `ℤ`
(`resultant_coprime`, from the FLT body's `dvd_resultant_of_mul` and `ψ(MN) = ψ(M)ψ(N)`).

Mod `p` the roots of `Φ_{q^a}(j, Y)` at a supersingular `j` stay supersingular (`ss_roots_pow`), so
`N_{r^b} N_{q^a} = N_{q^a r^b}` on the classes (`nmat_mul`) and `c_a(T_q) c_b(T_r) = N_{q^a r^b}ᵀ` on the networks
(`cycMat_mul_eq`), whose trace is at most `ψ(q^a r^b) · deg Φ_{q^a r^b}(X, X)` at every level above the leading
coefficient of that polynomial (`trace_nmat_le`). So for primes `q ≠ r`, `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]`
(`pairTrace`): walks alternating steps at two primes close up as on the product of the two trees. That is the content
of the thesis's `ss_fixedPair_limit` at `q ≠ r` (its `V_{q^a}` is `c_a(T_q)`), a `sorry` there.

**The joint law** (`Dec28/SerreLaw/JointLaw.lean`, `jointLaw`): the two steps are symmetrized by one diagonal (the FLT
body's masses `1/w(x)` are the same at every prime) and commute, so they have an orthonormal basis of joint
eigenvectors (`exists_joint_basis`, from Mathlib's joint eigenspaces). On it the traces are the joint moments, the
cyclic polynomials span, and Stone–Weierstrass in two variables (`exists_ev_near`, `tendsto_of_jointLim`) gives, for
every continuous `f`, `(1/h) Σᵢ f(λᵢ/2√q, μᵢ/2√r) → ∫∫ f(cos θ, cos φ) μ_q(θ) μ_r(φ)`. The eigenvalues at `q` and at
`r` become independent, each with its own Plancherel law: Serre's 1997 joint equidistribution, for the supersingular
networks.

**The thesis's fixed-pair input, on the actual networks** (`Dec28/SerreLaw/FixedPair.lean`, `fixedPair_error`): at the
thesis's own levels (the least prime `≥ j + 5`), for every two prime-power teeth `(q, a)`, `(r, b)`,
`12/(p − 1) · Tr c_a(T_q) c_b(T_r) → q^{a−1} + q^a` if `(q, a) = (r, b)` and `→ 0` otherwise. That is its
`ss_fixedPair_limit` (a `sorry` there), with its own `massInnerVAll` as the limit. One prime twice comes from the
recursion `T c_b = c_{b+1} + w_b c_{b−1}` (`same_trace`: the diagonal value is the number of non-backtracking walks of
length `a` on the tree), the normalization from the class-number formula (`ratio_tendsto`, `12h/(p − 1) → 1`). The
thesis's consumer `finiteResidual_tendsto_cutoff_of_ssFixedPairs` has no arithmetic hypothesis left; its tower is a
`sorry` definition, so the chain is run below on the networks in its place; the positivity of its residual is still
open there.

**The consumer, wired on the networks** (`Dec28/SerreLaw/TwistedGram.lean`). The one step of that chain which uses the
tower, `TwistedVFixedPairLimit.twistedClassError_tendsto_zero_of_fixedPairs`, is ported tower-free (its Tannery lemma
verbatim) and run on the supersingular networks. The networks satisfy a Ward bound, `|vClassError(m, n)| ≤ 20mn` for
prime powers below `p` (`abs_netError_le`: `V_{q^a} = N_{q^a}ᵀ` is nonnegative with column sums `ψ(q^a)`). So for
every family of edge vectors with `Σ n‖e(n)‖ < ∞` and every sequence of phases, the networks' twisted `V`-trace Gram
tends to the diagonal prime packing `Σ_{n prime power} ‖e(n)‖²` (`twistedTraceGram_tendsto`). For the thesis's Pólya
edges (`primeEdgeLp`, summable by its `summable_pow5_primeEdge_norm`) that limit is its `fullWeightedPrimeEnergy f`,
the prime side of Weil's explicit formula in Pólya's form.

**The Pólya edges, ported** (`Dec28/SerreLaw/PolyaEdge.lean`): on the tree's own kernel `RH.Thesis.Polya.Phi`, with
its facts (`Phi_pos`, the evenness `polya_even_vendored`, `Phi_bound`, continuity through `PhiC_eq_Phi`), `Φ` beats
every exponential on both sides (`phi_tail`), the weighted jump `∫ Φ(w)Φ(w + u)(f(w) − f(w + u))² dw` decays like
`e^{−20u}` (`weightedJump_le`), and the edges `e(n) = √(Λ(n)/√n) · √(Φ(w)Φ(w + log n))(f(w) − f(w + log n))` satisfy
`Σ n‖e(n)‖ < ∞` (`summable_primeEdge`). So **the networks' twisted V-trace Gram on the Pólya edges tends to the Pólya
prime energy** `Σ_n (Λ(n)/√n) ∫ Φ(w)Φ(w + log n)(f(w) − f(w + log n))² dw`, the prime side of Weil's explicit formula
(`twistedTraceGram_tendsto_polya`), for every continuous compactly supported `f`, in particular every window of the
tree's Weil form (`twistedTraceGram_tendsto_window`). Left to the thesis's Weil form: its archimedean and horizon
limits.

**The networks joined to the Weil form** (`Dec28/SerreLaw/WeilJoin.lean`): one line of algebra per prime,
`(a − b)² = a² + b² − 2ab`, turns the Pólya prime energy into the tree's own prime comb:
`E(f) = diagEnergy f − 2 primeComb x (Φf)` on a window (`primeEnergy_eq`; the window forces the comb's cutoff
`n ≤ x`), so **the Weil form of every window is the networks' limit plus the pole and archimedean terms, less a
diagonal**, `W_x(g) = archPart g + E(g/Φ) − diagEnergy(g/Φ)` (`weilForm_eq_primeEnergy`), and the networks' Gram on
the edges of `g/Φ` with `archPart g − diagEnergy(g/Φ)` added tends to `RH.Thesis.weilForm x g` (`weilForm_network`).
The diagonal is a potential: each prime contributes `(Λ(n)/√n) ∫ g(w)² (Φ(w + log n) + Φ(w − log n))/Φ(w) dw`
(`weilForm_eq_potential`), so the Weil form reads as archimedean form plus the networks' jump energy less a one-body
potential. The Riemann hypothesis is the statement that the jump energy pays for the potential beyond the archimedean
part, `diagEnergy(g/Φ) − archPart g ≤ E(g/Φ)` on every window (`rh_iff_network`, through `RH.Hub.hub`), and that holds
(`network_bound`, from `RH.riemann_hypothesis`).

**One potential** (same file): the primes' potentials add to a single function,
`V(w) = Σ_n (Λ(n)/√n)(Φ(w + log n) + Φ(w − log n))/Φ(w)`, finite at every point, nonnegative and even
(`primePotential`), its terms `O(n^{−2})` uniformly on compact sets because `Φ` sits under one exponential
`D e^{−3|t|}` on the whole line (`phi_exp_bound`, `primePot_le`), so the sum passes under the integral
(`tsum_integral_primePot`) and **`W_x(g) = archPart g + E(g/Φ) − ∫ g(w)² V(w) dw`** for every window
(`weilForm_eq_primePotential`). RH is `∫ g² V − archPart g ≤ E(g/Φ)` on every window (`rh_iff_potential`,
`potential_bound`).

## Averaged over every flux, a network has no condensate and no metastable hole

A `ℤ₂` flux on every edge of a network (the centre flips of the Yang–Mills box, on a graph) averages `det(x − A)` to
the matching polynomial (`RH.FluxAverage.flux_average`, Godsil–Gutman, over any commutative ring). Heilmann and Lieb's
half-plane theorem, the Lee–Yang theorem of the monomer–dimer gas, makes its roots real (`halfPlane`, `real_roots`),
and their bound puts them in `[−2√k, 2√k]` for degree at most `k + 1`, `k ≥ 1` (`bound`, `root_bound`), with no
arithmetic input. Joined to the band: for a network of degree at most `q + 1` every root of the flux average is real,
inside Ramanujan's interval, with one well (`no_hole`), and the average is positive in the hysteresis band and at the
vacuum (`band_free`, `no_condensate`); at level 167 for the graph under `B₂(167)` (`brandt167_no_hole`). The project's
receipts 316 and 317 found the first half on the Brandt networks in September.

## Supersingular curves from one polynomial

The diagonal of the modular polynomial of level 2 is `Φ₂(X, X) = −(X − 8000)(X − 1728)(X + 3375)²` (`phi2_diag`): its
roots are three fixed curves with complex multiplication. At every prime `q ≥ 5`, `q ≠ 7`, twice the number of roots,
with multiplicity, that are supersingular mod `q` is the coin formula `(1 − χ₋₈) + 2(1 − χ₋₇) + (1 − χ₋₄)`
(`ssRootsTwo_eq_coins`, by Hasse invariants), and at each of the 58 certified levels the number of roots itself, half
the coin formula, is the trace of the Brandt matrix `B₂` (`trace_eq_ssRoots_167` and its fellows).

## What the Ricci flow sheds is mirror-symmetric, at every prime level

Let Ollivier's Ricci flow run on the supersingular network of a prime level `p ≥ 5`. At each step the weight of every edge is multiplied by `1 − hκ`, `κ` its
curvature at that moment; the edges whose weight is under a threshold are cut, and the cells outside the largest piece are shed. The map `j ↦ j^p` exchanges the
two sheets of the network. It keeps the Hecke matrix of every prime `ℓ ≠ p`, because the edges are roots of a polynomial with integer coefficients (`entry_mirror`),
and so it keeps every step of the flow, every cut, and the set of the cells that are shed, whenever one piece is larger than every other (`ricciFlow_perm`,
`shed_perm`, `ricci_mirror_supplied`). The thesis had this as a computation at the 76 prime levels from 5 to 397, provisional at 16 of
them; there one piece always holds more than half of the cells. Which cells are shed is not a theorem, and where
every supersingular `j` lies in `𝔽_p` the map is the identity and nothing is said. The names are in
[RicciMirror](../../Vendor/Whole/Dec29/RicciMirror/RicciMirror.lean).

## The quaternions of norm `ℓ` and the covers of degree `ℓ`

At an odd prime `ℓ` the Hurwitz quaternions of norm `ℓ`, up to units, are in bijection with the `ℓ + 1` points of the
projective line over `𝔽_ℓ`, which index the `ℓ + 1` covers of degree `ℓ` of the symmetry torus of a universe
(`hurwitz_covers`). The sums written over that bijection (`quaternion_wave`, `three_hecke_sums`) are relabellings: the
independent check found that any 24-to-one labelling gives the same identities. The first statements that are not: the
period lattice of the cover of a quaternion of norm `ℓ` is the kernel of that quaternion modulo `ℓ`, and its left
ideal is the annihilator of its line (`kernel_lattice`, `leftIdeal_eq_ann`). That the covers are matched to the Brandt
neighbours by a map that carries the Hecke action is not yet proved. The Yang–Mills programme's step on the classes
is, letter for letter, the Hecke operator of the theta lifts, and the bound it assumed at every prime level is
supplied (`hecke_eq_step`, `icosian_every_level`).

## The Hurwitz walk on SU(2), and the forms of level 2 as theorems

Each Hurwitz quaternion of norm `N` acts on the spin-`n/2` space as `√Nⁿ` times a unitary, so the Hecke operators of
the link are sums of rotations (`ρU_conjTranspose_mul_self`, `inner_step_self`). Ramanujan's bound for the forms of
level 2 is exactly the bound `2√p/(p + 1)` for this walk, a real angle, roots of one modulus, the local zeros on the
line, and a hole with no two real horizons (`eichler_link_ramanujan`, `ramanujanAtTwo_iff_angle`,
`ramanujanAtTwo_iff_roots`, `ramanujanAtTwo_iff_local_rh`). From Deligne's bound at level 2 alone the Hurwitz points
equidistribute and their angles follow the Sato–Tate law (`deligne_at_two_gives_all`, `hurwitz_satoTate`,
`law_of_moments`). The numbers of the database of modular forms become theorems about actual cusp forms: the forms of
weights 10 and 16 with `a(2), a(3) = 16, −156` and `−128, 6252`, and the two forms of weight 14 separated one from the
other (`eigenform_eight`, `eigenform_fourteen`, `eigenform_twelve`). The dimension of the cusp forms of every even
weight `k ≥ 4` on `Γ₀(2)` is `⌊k/4⌋ − 1`, and it is the vectors fixed by the 24 units plus two copies of level 1
(`dimGammaZeroTwo`, `finrank_eq_new_add_old`); every form of the link has `a(2)² = 2ⁿ`, the mark of a new form at 2
(`eichler_link_atkinLehner`, `eichler_link_ops`).

## Eichler's link at every weight: the sums of the gauge group over the lattice are a Hecke algebra

Take the `n`-th symmetric power of a quaternion as a 2 × 2 matrix (the spin-`n/2` representation of SU(2), at every
norm) and sum it over the Hurwitz quaternions of norm `m`. One twenty-fourth of these sums, `T(m)`, multiply as Hecke
operators of weight `n + 2`: `T(m)T(m′) = T(mm′)` for coprime `m, m′`, and
`T(p)T(p^{k+1}) = T(p^{k+2}) + p^{n+1}T(p^k)` at every odd prime; they all commute and are self-adjoint
(`T_mul_coprime`, `T_prime_pow`, `T_comm`, `commute_TU`). Every matrix entry, as a series in `m`, is a cusp form of
weight `n + 2` on `Γ₀(2)` (`eichler_matrixCoeff`, `eichler_theta`), by one Poisson summation with a weight `ℓ_a(x)ⁿ`,
`a` isotropic, in any dimension (`fourier_isoKer`, `iso_transform_S`). The traces of the sums are 24 times the sums of
the coefficients of Hecke eigenforms, for every `n ≥ 1` and every `m` (`eichler_link`). The spins the lattice cannot
see are exactly the odd `n` and `n = 2, 4, 10`: there the 24 units fix no vector, and every sum is zero at every norm
(`finrank_range_P`, `B_eq_zero`). The characters of the gauge group on the half-steps of the lattice are modular
forms.

## The walk of a genus in the transfer operator's shape

A reciprocal gluing walk with Kneser's row sums whose second eigenvalue is bounded by `r` has the ratio `r` in the
same definition as the Yang–Mills transfer operator (`glued_hasRatio`), and the walk between the two lattices of rank
16 has such an `r < 1` at every prime with no hypothesis (`rank16_hasRatio`).

## Hecke operators on hyperbolic five-space

For an order of Hamilton's quaternions with division with remainder, the quaternionic modular group has finitely many
cosets at every level, so its Hecke operators exist and send invariant functions to invariant functions
(`exists_isReps`, `heckeOp_automorphic`): the operators of the quaternionic billiard.

## One eigenform for all primes, at every prime level

At every prime level `p` the supersingular Hecke matrices `B(ℓ)`, `B(ℓ')` commute for all primes `ℓ, ℓ' ≠ p` (`RH.BrandtCommute.ss_hecke_comm_every_level`): one
bijection carries them to the Brandt matrices of a maximal order of the quaternion algebra ramified at `p` and infinity, and those commute at every pair of
primes (`brandt_comm_primes`). So when `X₀(p)` has genus at least one there is one nonzero vector of sum zero that is an eigenvector of every `B(ℓ)` at once
(`common_cusp_eigenvector`). Its eigenvalues `c_ℓ` are algebraic integers in one number field (`hecke_field_every_level`), each is `α + ᾱ` for a root `α` of
size `√ℓ` of an integer polynomial that a Frobenius at `ℓ` satisfies on torsion of `J₀(p)`, and `c_ℓ` is real with `c_ℓ² ≤ 4ℓ` (`eigenform_every_level`). Hence
every zero of the local factor `1 − c_ℓ ℓ^{−s} + ℓ^{1−2s}` is on `Re s = ½` (`local_rh_every_level`). On Anthropic's Fermat library.

By constantterm/gln's theorem on eigenforms (`RH.GLnWaves.EigenformSource`, proved in its accepted Lean), each of these levels carries an `L`-function with all its zeros
on the line, and one self-adjoint operator has the ordinates of all of them, over all levels, as its eigenvalues (`RH.LatticeHP.lattice_hilbert_polya`). The
operator is built on the zeros once they are on the line.

Open: that the number field is the classical Hecke field of a newform; an operator defined from the lattices alone whose spectrum is then the zeros.

**One curve, one set of speeds, one fluid at every prime** ([CurveFluid](../../Vendor/Whole/Jan01/CurveFluid/), join 821; [FrictionJoin](../../Vendor/Whole/Jan01/FrictionJoin/), join 809). Let quanta run along a line with a speed for each room of the network and hop by the step at `ℓ`. They are a viscous fluid (`RH.Friction.kinetic_limit`), and Ramanujan's bound is a bound on the viscosity at every prime level (`viscosity_every_level_free`). At the levels 11, 17 and 19 the one eigenvector belongs to the curve of that conductor, and the viscosity at `ℓ` is `(ℓ + 1)/#E(𝔽_ℓ)` up to one constant (`RH.CurveFluid.curve_fluid`; for `y² + y = x³ − x²`, `fluid_eleven`). Open: the levels with more than one wave, from 37 on.

## The network at 167 and the forms of level 167: one list of tones, at every prime

In full, with every Lean name: [Jacquet–Langlands on the network](jacquet-langlands.md).

At every prime level each tone of the network is a tone of the forms (`RH.Physics.brandt_hecke_exact_every_level`). At 167 the two lists are equal, and matched once for all primes (`Vendor/Whole/Dec31/JL167/`, joins 705 and 715, no
hypothesis). The step at 2 has fourteen different tones on the patterns other than the even one, and so has `T₂` on `S₂(Γ₀(167))` (`jl167_charpoly`). A relation of `T_q + k T₂` on the forms holds for the same mixture of steps
(`brandt_kill_pair`), so `c_q(r) + k r` is a number of the forms for every whole `k` (`brandt_pair_eigen`). Two lines with different slopes meet once, so for all but finitely many `k` only the right partner fits: `c_q(r) = d_q(r)`
(`cq_eq_dq`). Each eigenform has one pattern, with the same number at every `q ≠ 167` (`jl167_joint`), and `charpoly(T_q) · (X − (q + 1)) = charpoly(B_q(167))` (`jl167_every_prime`).

Not here: the same with multiplicities at other levels, where the step at 2 may have a tone twice. [The page](https://latticedefect.github.io/unified-field-lean/jl167.html) sets the network's numbers against PARI's forms at the 25 primes below 100.

## The forms of level 334 are the modes of the network's edges

The whole line of work, from the bridge at 167 to `W_ℓ` at every pair of primes, is on [its own page](jacquet-langlands.md).

Thesis chapter 5, item 236: the Brandt module of the Eichler order of level 2 at 167 has dimension `42 = 1 + 28 + 13`, with the
operator at 2 equal to `±1` on the thirteen new forms with multiplicities `(6, 7)` (joins 724 and 731, 2026-12-31; Lean in `Vendor/Whole/Dec31/EdgeModes/`).

A point of the level-2 structure is a supersingular curve with a subgroup of order 2, that is an edge of the 167 network: one of
the `Φ₂`-edges `B₂(167)` counts, taken once where an automorphism moves it (the double edge out of `j = 1728`, the triple edge out
of `j = 0`). There are 42 (`RH.EdgeModes.edges_are_B167`; FLT's count of the supersingular places of `X₀(2)` mod 167 gives the
same 42, `RH.JLEveryLevel.card_places`). Reversing an edge, `E → E/C` to `E/C → E`, is the Fricke involution `W₂`. It fixes two
edges (`flp_fixed`): the loop at `j = 1728`, whose 2-isogeny `1 + i` is its own dual up to a unit, and the loop at `j = 151`,
which is `8000 = j(√−2)` mod 167.

A function on the edges is *old* if it comes from the nodes, `e ↦ h₁(source) + h₂(target)`, and *new* if its sum out of and into
every node is zero. For any network that is connected and not bipartite (`RH.EdgeModes.EdgeData.flip_split`, no hypothesis on the
network beyond those two): the old functions have dimension `2V − 1`, the new ones `P − 2V + 1`, and on the new ones reversal is
`+1` on `E − V` and `−1` on `(E − f) − (V − 1)`, where `P` is the number of oriented edges, `E` of unoriented ones and `f` of
self-dual loops. At 167 (`net167_split`): old `29 = 1 + 2 · 14`, new **13**, reversal `+1` on **7** and `−1` on **6**. So the
thesis's `1 + 28 + 13` is the constants, two copies of the fourteen tones of the nodes, and thirteen modes that live on the edges
alone; `dim S₂(Γ₀(334)) = 41 = 2 · 14 + 13` is the same count on the forms side (`RH.JLEveryLevel.split_334`).

On the thirteen newforms of level 334, `W₂` has characteristic polynomial `(x + 1)⁶(x − 1)⁷` (Sage, 12-31), exactly that of reversal
on the new edge modes, and `U₂ = −W₂` there gives the thesis's `(6, 7)`. The sign of `W₂` on a newform of level `2p` is the parity
of an edge mode under reversal, and the two signs differ by `f − 1`: `tr(W₂ | new) = f − 1`, with `f = [p ≡ 3 mod 4] + [p ≡ 5, 7
mod 8]` counting the curves `j = 1728` and `j = 8000` that are supersingular at `p`, the two places where 2 ramifies in the
endomorphism ring. This is the classical count of the fixed points of an Atkin–Lehner involution, read on the network. The same
formula gives every row of the item: at 197, 263, 349, `(V, P, f) = (17, 49, 1), (23, 66, 2), (29, 87, 1)`, new parts 16, 21, 30
split `(8, 8)`, `(10, 11)`, `(15, 15)`, as the thesis has.

The modes on which reversal is `−1` are currents: they run round the loops of the network and pile up nowhere, one for each independent loop. The other seven are tensions, which cancel at every curve. [The page](https://latticedefect.github.io/unified-field-lean/jl167.html#link-s) draws both.

**At every level** (join 740, `Vendor/Whole/Dec31/EdgeModes/EveryLevel.lean`). The two conditions the count needs hold for every
network: at every prime `p` and prime `ℓ ≠ p` the supersingular `ℓ`-isogeny network is connected and not bipartite
(`ss_connected`, `ss_nonBipartite`). A mode equal at the two ends of every step, or opposite at them, would be an eigenvector of the
step for `ℓ + 1` or `−(ℓ + 1)`, and Ramanujan's bound keeps every other eigenvalue within `2√ℓ < ℓ + 1`. So every edge model of
every network splits the same way (`split_every_level`): old `2V − 1`, new `P − 2V + 1`, reversal `+1` on `E − V` and `−1` on
`(E − f) − (V − 1)`. With the edge model taken as the supersingular points of `X₀(ℓ)` mod `p` and reversal as `W_ℓ`, this is
`tr(W_ℓ | new) = f − 1`, `f = ν(ℓ)` (the fixed points of `W_ℓ` on `X₀(ℓ)`, a class number) when `(−ℓ/p) = −1` and `0` otherwise:
Sage finds no exception for `ℓ ≤ 13`, `p < 120`.

**`W_ℓ` built** (join 754, `Vendor/Whole/Dec31/EdgeModes/Fricke.lean`). The FLT tree already proves that the function field of
`X₀(ℓ)`, the roof `κ(j, j_ℓ)`, has an automorphism exchanging its two maps from `κ(j)`; nothing had used it. It squares to one,
since it fixes `κ(j)` and `j_ℓ`, which generate. On the places of `X₀(ℓ)` it exchanges the two ends of every point, so the
supersingular points of `X₀(ℓ)` mod `p` are an edge model of the network with `W_ℓ` as its flip (`ssNet`, `ssNet_edge`). So at
every pair of primes, on the new modes, `dim(W_ℓ = +1) − dim(W_ℓ = −1) = f − 1`, with `f` the supersingular points fixed by `W_ℓ`
(`fricke_split`).

Not here: `f` counted by class numbers (`f = ν(ℓ)` when `(−ℓ/p) = −1`, else 0: Sage), and the new modes as the newforms of level
`ℓp`, which needs the forms-to-Brandt direction of Jacquet–Langlands.

## One prime decides, and the mass as one turn (joins 742, 743, 2026-12-31)

On the supersingular network of every prime level, a common state of the steps at two primes is in the band at both or is the vacuum at both (`RH.OnePrimeDecides.every_level`): what decides is its weighted sum, which no prime enters. The mass of the network is a twelfth of one turn of length `log p`, `(1/12) ∫₀^(log p) e^s ds` (`RH.DatedLeg.mass_is_a_turn`); the turn's weight `p − 1` is that of the Hasse invariant, whose zeros are the network's points. Both start from statements in OpenAI's release of 31 December.

## Frobenius as a measurement, and the golden qubit at 167

Frobenius is an involution `W` of the supersingular places at every level prime to `p`. Reading its outcome sends a state `ρ` to `½(ρ + WρW)`: the two outcomes'
blocks stay and the block between them is erased (`RH.MeasurementFrobenius.readout_eq_proj`, `measurement_level_one`). At level 1 this changes no state exactly
when `p` divides the order of the Monster, from Ogg's theorem (`readout_trivial_iff_monster`). At 167 the odd outcome is a plane on which the step at 2 is a block
`A` with `A² + A = 1` (`brandt_goldenR`); with `Z = (2A + 1)/√5` and the exchange `X` of its two eigenvalues, `T₄ = X T₂ X` and `T₈ = −√5 Z` (`T4_eq_conj`,
`T8_eq_Z`). Any two symmetric involutions that anticommute obey `⟨Z⟩² + ⟨X⟩² ≤ 1` in every real unit state (`anticomm_uncertainty`), and on the golden plane the
state is on the circle (`golden_circle`).

A reading: that this is a quantum measurement. Not proved: that the 15-class table used at 167 is the operator on the curves.

## The Eisenstein series of the modular surface, and Maass and Selberg's relation

Built from the sum over the lattice and continued to the plane. `E(z, s) = φ(s) E(z, 1 − s)` wherever `Λ(2s)` and `Λ(2 − 2s)` are not zero
(`RH.WaveSystem.eisCont_functional`). At every `s ∉ {0, ½, 1}`: `−y²(∂ₓ² + ∂ᵧ²)E = s(1 − s)E` (`RH.WaveSystem.TrackC1.lap1_eisCont`), and the constant term of
`E* = Λ(2s)E` is `Λ(2s) y^s + Λ(2s − 1) y^{1−s}` (`RH.WaveSystem.TrackA.integral_eisStar_eq`). In the cusp the rest is at most `C √y e^{−2πy}`, uniformly in `x`
and in vertical strips of `s` (`cusp_bound`). The truncated series have the Maass–Selberg kernel as their inner products at every height `T ≥ 1`, for `s`, `t` with
real part above `½` and positive imaginary part (`RH.WaveSystem.TrackC2.inner_truncEis`, `maassSelbergRealisation`), so the Maass–Selberg inequality on the line holds with no hypothesis
(`ms_line_nonneg`), and the scattering function obeys `|φ(s)| ≤ 1 + (2 Re s − 1)/|Im s|` for `Re s > ½`, `Im s ≠ 0` (`RH.WaveSystem.norm_phi_le`).

`E*` is continuous in `z` and `s` together off `s = 0, 1`, so the equation holds for it at every `s ≠ 0, 1` (`RH.WaveSystem.continuousOn_eisStar_all`,
`lap1_eisStar_all`). At the centre `ΔE*(·, ½) = ¼ E*(·, ½)`, and the constant term is `√y (log y + 2Λ₀(1) − 2)`, where the two waves `y^s` and `y^{1−s}` become one
(`lap1_eisStar_half`, `integral_eisStar_half`). For profiles `g`, `h`, smooth with compact support in `log y`, the contour form of their pseudo-Eisenstein series on
`Re s = σ > 1` equals `(3/π) ĥ_h(1) conj ĥ_g(1)` plus `1/4π` times the integral of their transforms on the critical line (`RH.WaveSystem.TrackD2.ipLine_eq`), and for
`g = h` it is real and not negative (`ipLine_self`).

Half of that form is the inner product of the two series on the surface (`RH.WaveSystem.TrackD1.inner_pseis`), so Plancherel's formula holds for them:
`⟪Ψ_g, Ψ_h⟫ = ⟪Ψ_g, 1⟫⟪1, Ψ_h⟫/(π/6) + (1/2π) ∫ conj ⟪E_t, Ψ_g⟫ ⟪E_t, Ψ_h⟫ dt`, with `E_t` the Eisenstein series at `½ + it` (`RH.WaveSystem.plancherel_pseis_spectral`, `norm_sq_pseis`).
And the even functions of `L²` are the closed span of these series plus the functions whose constant term vanishes at almost every height (`decomp_pseis`, `mem_cusp_iff`).

The Laplacian acts on these series through the profile: `ΔΨ_P` is the series of the profile `k′ − k″`, `k` the profile in `log y`, at every point
(`RH.WaveSystem.TrackE2.lap_pseisS`), and in the transform it is multiplication by `¼ + t²` (`eisCoeff_lap_pseisS`, `eisT_lap`), so
`⟪Ψ_g, ΔΨ_h⟫ = (1/8π) ∫ (¼ + t²) eisT_h conj eisT_g dt` (`plancherel_lap`; all of it in `laplacian_eisenstein_transform`). It is symmetric on them (`inner_lap_symm`), and off the
constants it is at least `¼` (`inner_lap_ge_norm`).

**The even continuous spectrum, diagonalised.** The constants are limits of pseudo-Eisenstein series (`RH.WaveSystem.TrackE1.oneH_mem_closure`), so the even functions of `L²` are
the constants, a space `H_c`, and the functions of no constant term, at right angles to each other (`TrackE1.decomp_three`). The transform extends to all of `H_c`: onto the
functions on the line with `F(−t) = φ(½ + it) F(t)` (`TrackE1.range_eisTransform`), which are free for `t > 0`. So `H_c` is one copy of `L²(ℝ₊)` (`TrackE1.eisHalf`), and on it the
Laplacian of the dense family is multiplication by `¼ + t²` (`RH.WaveSystem.continuous_spectrum`): each value from `¼` up once. The zeros of `ζ` enter only as the phase `φ(½ + it)`.

**The wave group there.** Multiplication by `e^{iτt}` is a strongly continuous unitary group on `H_c` (`RH.WaveSystem.TrackF1.halfWave`, `continuous_halfWave`). Its even part carries a
profile along the cusp, half of it up and half down, as d'Alembert's formula does on a string (`dAlembert`). For data in the dense family `u″ = −(Δ − ¼)u` (`wave_equation`), and
the energy does not change (`energy_norm`). On the series themselves the constant part goes with `cosh(τ/2)` (`dAlembert_pseis`), so `H_c` is where the motion is unitary.

**The same group as a shift.** On the energy space of that equation the group is translation on `L²(ℝ)` by exactly `τ` (`RH.WaveSystem.TrackF2.transRep_wave`), and the norm there is
the conserved energy `Re⟪u₀, Δu₀⟫ − ¼‖u₀‖² + ‖v₀‖²` (`norm_sq_energyData`). There are two such pictures, each a translation. In the incoming one a wave that comes down the cusp is its
own profile, reflected (`inRep_inData`), and in the outgoing one a wave that goes up is its own profile (`outRep_outData`), with the support where the data sits (`inRep_mem_Dm`,
`outRep_mem_Dp`). What comes in goes out as `𝓕⁻¹ φ(½ + i·) 𝓕` of its profile (`outRep_inData`), and that operator commutes with every shift (`scat_transl`). The two pictures are
defined with `φ` between them (`outRep_eq_scat`); that they are the right ones is what the two statements on the cusp's own waves say.

**Lax and Phillips' system of the surface** (layer L5: `RH.WaveSystem.TrackG1`, `TrackG2`, `Resonances.lean`). Scattering keeps incoming data incoming:
`𝓕⁻¹ φ(½ + i·) 𝓕` maps the functions on `(−∞, 0]` that are orthogonal to `e^{u/2}` to functions on `(−∞, 0]` (`TrackG1.scat_mem_DmL2`), by the contour pushed to
`Re s = +∞`, whose one residue, at `s = 1`, that constraint kills. So the outgoing and the incoming spaces are at right angles (`TrackG1.Dp_orth_Dm`). They are
the closed spans of the cusp waves leaving and entering the cusp, the second with the profile's mean zero (`TrackG2.closure_span_outData`, `closure_span_inData`),
and with the wave group they make a Lax–Phillips system with no hypothesis (`TrackG2.surface`). For every nontrivial zero `ρ` of `ζ` an exponential profile lies
in what is left between them, because `φ(1 − ρ/2) = 0` cancels the pole of its transform (`TrackG1.res_mem_K`), and the compressed wave group acts on it by
`e^{conj(ρ/2 − ½)τ}` (`RH.WaveSystem.Z_resVec`). So every pole `s` of `φ` in `0 < Re s < ½` is an eigenvalue `s − ½` of the system's semigroup
(`surface_isEigen_of_pole`, `surface_modularSpectrum_mpr`), dying at exactly `e^{−τ/4}` (`surface_resonance_decay`), and if every eigenvalue has real part `−¼`,
the Riemann hypothesis follows (`surface_vertical_imp_rh`).

And there are no others (`RH.WaveSystem.surface_modularSpectrum`, tracks H1 and H2). On what is left the compressed group is the truncated shift, so an eigenvector is an
exponential `1_{u<0} e^{−μu}` with `Re μ < 0` (`TrackH1.isEigen_iff_orth`); it stays in what is left exactly when `φ` vanishes at its point (`TrackH2.orth_iff_phiT_eq_zero`); at
`s = 1` the residue `3/π` survives, so the constant mode is never one (`TrackH2.inner_expL_scat_gT`); and a zero of `φ` right of the line is the reflection of a pole. So the
eigenvalues are exactly `ρ/2 − ½` over the nontrivial zeros `ρ` of `ζ` (`surface_isEigen_iff_zeta`), there are infinitely many by Hardy's theorem
(`TrackH1.exists_isEigen_hardy`), and the Riemann hypothesis is equivalent to all of them lying on `Re μ = −¼`, every mode dying like `e^{−τ/4}`
(`surface_rh_iff_vertical`, `surface_rh_iff_decay`). The open statement `laxPhillips_modular_exists` of the scattering file of 1 November is now a theorem, word for word.

**The three roads to `ρ/2 − ½`, one operator** (`RH.WaveSystem`, `Wired.lean`). The lattice generator's resonances are exactly the surface's eigenvalues shifted by `½`,
and each eigenvalue `μ` is an eigenmode `e^{μt}` of the lattice model's semigroup (`surface_isEigen_iff_res`, `surface_eigen_lattice_mode`, `lattice_mode_surface`), which
closes that model's "not here". Every eigenvalue has `Re μ = (r₋ − M)/2` for the photon rung's Kerr hole, so the inner-horizon identity of `KerrComplexTime` is about an
operator (`surface_spectrum_inner_depth`, `resonances_inner_horizon`). The resonance vectors have the Cauchy kernel `(1 − ρ/2 − ρ̄′/2)⁻¹` as Gram matrix and no two are
orthogonal (`inner_resVec`, `inner_resVec_ne_zero`), while the lattice model's are: it has the right spectrum and the wrong geometry. The diagonal of the Maass–Selberg
kernel is nonnegative at every height `T ≥ 1` outright (`msKernel_self_re_nonneg`).

**Every wave dies, and the even cusp forms split** (Track J1, `EvenCoeff`). In the surface's Lax–Phillips space `‖Z(τ)x‖²` is the outgoing profile still beyond `−τ`, so
it decreases to `0` and every eigenvalue has `Re μ < 0` from leakage alone (`RH.WaveSystem.TrackJ1.norm_Z_sq`, `tendsto_Z`, `isEigen_re_neg`). The point-pair smoothing
passes the constant term through and keeps the even cusp forms (`ct_op`, `KopE_mem_cusp`); with Wirtinger's bound above `y = 1` its square is compact there
(`tail_cusp`, `PopC_compact`), so the even cusp part is the closed span of finite-dimensional eigenspaces of smooth even automorphic functions
(`cusp_eigenspaces_dense`, `finiteDimensional_eigenspace_KopC`, `smooth_of_eigen`). Their Fourier coefficients are square-integrable beyond `y = 1`, so `EvenCoeffL2`,
the field `NoEscape` named on 25 December, holds for them, and they are symmetric waves (`RH.WaveSystem.EvenCoeff.evenCoeffL2_eigen`, `evenCoeffL2_psiE`,
`symWave_eigen`). The Laplacian and the Hecke operators of the even sector commute with
the smoothing operator and with each other and keep the cusp part (`RH.WaveSystem.TrackK2.ct_heckeOp`, `HopE_mem_cusp`), so every nonzero eigenspace holds a joint
eigenvector, an even Hecke–Maaß wave with `EvenCoeffL2` and no escape of mass, with no hypothesis (`exists_joint_in_eigenspace`, `evenWave_of_eigenvalue`); given one
cusp vector the smoothing does not kill, an even wave exists (`exists_evenWave`).

Open: the Laplacian as a self-adjoint operator on all of `H_c`; the completeness of the resonance vectors in what is left (not needed for the spectrum; with the Cauchy
Gram matrix it would give a similarity to the lattice model, not a unitary equivalence). **The even cusp forms exist** (the odd ones exist and are counted, `T²/24` up to `23 T^{5/3}`, by the tree's Weyl law on the table,
`RH.GravityLaw.WeylLaw.table_weyl_law`; for the even ones it is Selberg's theorem, through the
trace formula or Weyl's law), entered as `SelbergEven` (`RH.WaveSystem.EvenSector`). **Selberg's even count is proved** (join 570): the even cusp forms span an
infinite-dimensional space, at least `c T² − C T log T − 1` dimensions below `T` (`RH.WaveSystem.TrackL4.even_cusp_count`, `cusp_infinite`, `cusp_ne_bot`); its inputs are the test space's transform and Plancherel (`RH.WaveSystem.TrackL2.test_transform`, `plancherel_pairF`, `eisTransform_ae_pairF`, `energy_tvec`,
`dense_lap`), Maaß–Selberg on the critical line and the Bessel bound (`RH.WaveSystem.TrackL3.bessel_truncLine`, `integral_bessel_le`,
`integral_norm_truncLine_sq_le`), and `φ`'s winding from `t = 0` (`phase_integral_zero`);
and **the even Hecke–Maaß waves exist, with no hypothesis** (join 579, `RH.WaveSystem.Bump.even_waves`): as the smoothing bump shrinks it tends to the identity
(`approx_identity`), so some shrunk bump does not kill a nonzero even cusp form (`selbergEven_bump`), and the eigenwave chain, rebuilt for any bump
(`exists_evenWaveB`), turns that form into a wave. `SelbergEven` itself fixes one bump, whose Selberg transform could vanish at every even eigenvalue. Also open: the symmetric square on the
critical line directly (below), and the boundedness of each even wave on the table, which the cusp part of the classical limit needs.

**The even sector in one theorem** (`RH.WaveSystem.EvenSector`). `even_sector` states, clause by clause from proved theorems, the constants plus the continuous part
(`¼ + t²` through the Eisenstein transform) plus the cusp part, which splits into finite-dimensional eigenspaces each holding an even Hecke–Maaß wave with no escape of
mass, with the cusp end's Lax–Phillips eigenvalues the zeros of `ζ`; `even_waves_of_selberg` gives the even waves from Selberg's theorem, and `RH.WaveSystem.Bump.even_waves` gives them with no hypothesis. It closes link B4's "the even
sector with Eisenstein series is not stated" of `LIVE_PROOF.md`.

**The classical limit, and the symmetric square** (`Vendor/Whole/Dec30/QueEisenstein/`, `RH.QueEisenstein`, 16 modules, 95 theorems, standard axioms). Of the three
named statements the Eisenstein part of quantum unique ergodicity had been reduced to, two are theorems: `profileApprox` (smooth profiles squeeze every test profile)
and `mellinShift` (the unfolding at complex `w` and the shift of the line past the pole at `1`, with the `1/ζ` bound from the proved Riemann hypothesis,
`RH.PrimeErrors.inv_zeta_bound`). So the Eisenstein part follows from QUE (`eisensteinPartR_of_que`), hence from Lindenstrauss's named theorem with the proved no
escape of mass (`eisensteinPartR_of_lindenstrauss`), and it is equivalent, with no hypothesis, to the decay of the symmetric square's critical-line integrals
`∫ M h(−½ − it) R_j(½ + it)/Λ(1 + 2it) dt → 0` (`eisensteinPartR_iff_symSqLine`). Read the other way, QUE forces that decay (`que_forces_symSq`,
`lindenstrauss_forces_symSq`): a statement about `L(½ + it, Sym² ψ_j)` that analytic number theory otherwise gets from subconvexity or Lindelöf. The line can be any
`½ < σ′ < 1` (`symSqLineSmooth_iff_right`). Not here: the symmetric square on the line directly, from GRH for `Sym²` (constantterm/gln's
`RH.GLnGalois.wave_symmetricPower_zeros`) through Lindelöf, by the Borel–Carathéodory route `RH.PrimeErrors.InvZeta` uses for `ζ`.

## The open end: echoes, Serre's ray and the 167 network opened at a loop

Open one cell `c` of a finite network into an end and send a wave in at `E = t(z + z⁻¹)`: what comes back is `S = −D(z⁻¹)/D(z)`, with
`D(w) = det(E − H − κ w P_c)` (`RH.OpenEnd.echo`), and for a real network `|S| = 1` on `|z| = 1` (`echo_unit`). In `u = z/t` the
determinant is the closed network's `det((1 + qu²) − uB)` plus one cofactor (`ihara_form`, `open_closed`), and that closed determinant
is `det(1 − uT)` for the transfer `T = [[B, −q], [1, 0]]` (`det_one_sub_transfer`), whose powers are the Hecke operators
(`transfer_pow`), whose traces are Ihara's weights and the sums over closed paths (`trace_transfer_pow`, `rounds_are_paths`), and which
is Wilson's loop determinant and the Kazakov–Migdal vacuum factor on a regular graph (`wilson_transfer`, `km_transfer`).

Serre's ray of `GL₂(𝔽_q[t])` is a one-cell network with one end (`serre_rescale`). Its echo is `ξ(2s − 1)/ξ(2s)` with
`ξ(w) = q^{−w}/((1 − q^{−w})(1 − q^{1−w}))`, the scattering matrix of `𝔽_q(t)` (`ray_zeta`), with `S(1 − s) = S(s)⁻¹` and `|S| = 1` on
`Re s = ½` as for `φ` on the modular surface (`two_echoes`). Its wave is `(qˢ)ᵏ + S(q^{1−s})ᵏ` (`ray_constant_term`): the two rays of the
Hecke value, `qˢ` in and `q^{1−s}` back, with energy `RH.LightCone.lam q s` (`ray_energy`). For trapped light at the latitude `θ`,
Serre's law of the latitudes is Haar over the echo's determinant, `μ_q(θ) = Haar(θ)(1 + 1/q) q³/|D(e^{iθ})|²`
(`ray_plancherel_D`, `serre_law_of_rays`). The pole at `s = 1` is the bound state, constant on the ray; divided by `qᵏ` it is the
tree's vacuum bound state `ψ_r = q^{−r}` (`photon_is_vacuum_bound_state`).

At 167, opened at a loop class `0`, `12` or `14`, the vacuum stays bound at `z = 1/√2` and the golden pair never leaks: it lives on the
four classes the flip swaps and vanishes where the network is opened, the same fact that carries it through the Ricci flow's
surgery (`RH.OpenEnd.At167.opened_167`, `golden_dark`; `RH.ClosedLine.Surgery.golden_shed`).

Where the leaking resonances at 167 lie is one equation. Opening a cell multiplies the closed determinant by `1 + (u − qu²) G_c(u)`, `G_c` the closed network's
Green function at that cell (`RH.OpenEnd.Resonances.open_green`, `secular`), whose Taylor coefficients are the Hecke operators' diagonal entries there
(`green_taylor`); and the echo is the ratio of that function at the two mirror points (`echo_green`). At 167, `G_c` is the Stieltjes transform of the spectral
measure at the cell, a probability measure with weight `U_{ci}²` on mode `i` (`weight_eq`), every pole but the photon's on the Ramanujan range (`leaking167`).

Where those roots lie: every non-real resonance has `q|u|²(N − M) = N` for a null vector, `N` its weight and `M` its weight at the opened cell, so it sits at
`Re s ≤ ½`, on the critical line exactly when it is dark at the cell (`RH.OpenEnd.ResonanceLocation.resonance_outside`, `resonance_left_of_line`, at 167
`resonance_167`): each at its own radius, which is why they do not line up on one circle. None of this is special to 167: for every half-step family, opened at any cell, the
resonances are the roots of one secular equation whose weights are a probability measure on the eigenvalues, and every non-real one sits at `Re s ≤ ½`
(`RH.OpenEnd.ResonanceEveryLevel.family_secular`, `family_resonance`), so at every prime level `p` and every `ℓ ≠ p` for the supersingular Hecke family
(`every_level_resonances`). Open: the real resonances, several ends, genus above `0`.
On the line exactly the modes dark at the opened cell: such a mode keeps its roots, on the critical circle for a Ramanujan mode, at every prime level
(`RH.OpenEnd.CuspForms.dark_stays`, `every_level_cusp_forms`). A network opened at one cell is the graph form of a surface with one cusp and a dark mode its cusp
form. The modular surface's echo `Λ(2s − 1)/Λ(2s)` is lossless across the line and every resonance of it in the strip lies on `Re s = ¼`, and the same for every
number field (`RH.OpenEnd.ArithmeticEcho.echo_mirror`, `modular_resonance` by the tree's RH, `number_field_resonance` by OpenAI's ERH); `RH.OpenEnd.OneSide.one_side`
states the three scatterers together: every echo leaks to the same side, the finite networks to many depths, the arithmetic ones to one.
How fast each leaks: `½ − Re s = −log(1 − f)/(2 log q)`, `f` the fraction of the mode's weight at the opened cell, the golden rule of decay and exact
(`RH.OpenEnd.LeakRate.leak_rate`, `family_leak_rate`, `every_level_leak_rate`); the arithmetic echoes' one rate `¼` is `f = 1 − q^{−1/2}` for every mode.

**The chain's shell corrections** (`RH.OpenEnd.Shells`). The derivation chain's shell phase `2cos(kπ/5)` is the
golden step's closed round of length `k`, Ihara's weight at `λ = φ`, `q = 1` (`phase_rounds`), and the chain's own coefficients do not follow that phase law
(`off_phase`). Summed over all closed rounds, `Σ_m ihPow q λ m · uᵐ/m = −log(1 − λu + qu²)` (`rounds_log`), so with `u = 1/12` and the phase law the shells
together are `−log((145 − 12φ)/144)`, minus the log of one closed determinant of the golden step's transfer (`shells_golden`). These golden shells do not give `α`; it is derived from the network at 167 (`RH.OneLagrangian.light_between`).
Ihara's weight is Tom's Lucas `V`-sequence, `ihPow q λ m = lucasV λ q m` (`RH.OpenEnd.ShellJoins.ihPow_eq_lucasV`), so the Lucas numbers are the closed rounds of the
step with `λ = 1`, `q = −1` (`lucas_rounds`) and their shells sum to `−log(1 − u − u²)`, minus the log of the Fibonacci denominator (`lucas_loops`). At 167 the golden pair's
shells sum to `−log(1 + u + 3u² + 2u³ + 4u⁴)`, a rational factor of the network's closed determinant at `q = 2` (`golden167_loops`). Averaged over Serre's law every closed
round of length `k + 2` is `1 − q` for even `k` and `0` for odd `k` (`serre_round_mean`), and the averages with the shells' weights sum to `((q − 1)/2) log(1 − u²)`, Ihara's
factor for a `(q + 1)`-regular graph (`serre_shell_mean`); the whole sum averages to the same factor, by dominated convergence
(`RH.OpenEnd.SerreExchange.shells_averaged`).

**The chain's pentagon and its winding** (`RH.OpenEnd.Pentagon`, `RH.OpenEnd.Winding`). The pentagon of the derivation chain (§3.0.9) and its Möbius ring have one characteristic
polynomial, `ihPow 1 x 5 − 2ε` for the seam `ε = ±1` (`rim_det`), so the shell phase `2cos(kπ/5)` is an eigenvalue of the ring with seam `(−1)ᵏ` (`phase_on_rim`): even shells
on the ring, odd shells on the Möbius ring, closing after two turns. The ring is the photon and two copies of the 167 golden block (`golden_planes`), mapped into `B₂(167)` hop
to hop (`to167_hop`); the Möbius ring is the Fibonacci matrix on its golden plane (`mobius_hops`). The chain's SSH loop winds once for `σ < ½` and not at all above
(`ssh_winding`), and the Ihara factor's winding round `|u| = q^{−σ}`, a contour integral, is `2` below `σ = ½` and `0` above exactly for a Ramanujan mode, `1` at the critical
circle past the bound (`ihara_winding_sigma`, `ramanujan_iff_no_halfway`); at 167 every cusp mode jumps at `σ = ½` (`cusp_winding`) and the photon at `σ = 0` and `1`
(`photon_walls`). No map takes `ζ` to the loop. The chain's Dedekind–Weber, Dehn–Niven and twelve-vertex closure were already proved:
`RH.EisensteinTorus.hasSum_lattice`, `RH.TwinNode.tet_irrational`, `RH.TwistedNode.sky_nodes`.
The half-infinite SSH chain has a normalisable state of zero energy exactly when its bulk loop winds once, and that state is the loop's root raised to the site
(`RH.OpenEnd.Winding.bulk_edge`, `edge_root`, `zero_mode_eq`): the chain's edge states, for its own toy. The pentagon's breathing modes are `0`, `3 − φ` and `2 + φ`
(`RH.OpenEnd.Pentagon.breathing_modes`). The chain's fractal invariance `144ⁿ ≡ 7ⁿ (mod 137)` holds with its cofactors `137 cₙ + 7ⁿ = 144ⁿ`, each the complete
homogeneous sum of the two numbers, and modulo 137 the scale 144 has order 68 and reaches `−1` at 34 (`RH.OpenEnd.Fractal.fractal_invariance`, `cof_sum`, `orbit`).
The golden angle is `360/φ² = (5/2)(F₁₀ + φ⁻¹²) = 540 − 180√5` (`RH.OpenEnd.GoldenAngle.golden_angle`), from `F(n + 2)/φ² = F(n) + ψⁿ⁺²` (`fib_div_phi_sq`):
its 137.5 is `360 · 55/144`, the remainder `(5/2)φ⁻¹²` is the error of the Fibonacci convergent, and its floor is `137 = F₁₂ − 7` (`golden_angle_floor`). The chain's
reading of it as `α⁻¹ + ½` is speculative and misses the measured value by 0.028.
At every prime level `p` and for every prime `ℓ ≠ p`, every eigenvalue of the supersingular Hecke family is the vacuum's `ℓ + 1`, whose Ihara factor winds `2, 1, 0`
round `|u| = ℓ^{−σ}` with walls at `σ = 0` and `1`, or its factor winds `2` below `σ = ½` and `0` above (`RH.OpenEnd.WindingEveryLevel.every_level_walls`, from
`RH.FltInputs.ramanujan_every_level` through `RH.OpenEnd.WindingFamily.mode_walls`): the walls are at `0`, `½`, `1` and nowhere else.

**Lax and Phillips for the 167 network with a cusp** (Track J2, `RH.WaveSystem.TrackJ2`). A discrete-time Lax–Phillips structure holds the surface, sampled in time,
and the graph alike (`surfaceZ_isEigenZ`). With one loop of the class `12` opened into Serre's ray, the compressed wave operator in the ray's translation
representation is the truncated shift, and its eigenvalues are exactly the zeros of the network's echo `−D(z⁻¹)/D(z)` inside the disc (`modularSpectrum_167`,
`echo_model`): the theorem of the modular surface, with the echo in place of `φ`. The photon at `z = 1/√2` is a pole and imposes one constraint,
`Σ_j 2^{−j/2} g(−1 − j) = 0`, the discrete `∫ g e^{u/2} = 0` (`photon_pole_167`, `photon_constraint_167`, `photon_not_eigen_167`); the golden pair cancels out of the
echo and is never an eigenvalue (`golden_points_167`, `golden_not_eigen_167`); every nonzero eigenvalue solves the secular equation (`secular_of_isEigenZ_167`); and
the ray alone has none (`ray_no_eigen`). `dim K = 25` at the cell `12` is a Sage count, not a theorem. **Bound states of an opened network** (Track K1, `RH.WaveSystem.TrackK1`). For a Ramanujan network
opened into Serre's ray, at every prime level and every cell, the bound energies are real, the vacuum is a simple pole of the echo that never cancels, and
there is at most one bound state below the band and one between the band and the vacuum, decided by the signs of `Pz(±1)`: Levinson's count
`1 + [Pz(−1) < 0] + [Pz(1) > 0]`, matched on 168 cells in Sage; one mode outside the band forces a second bound state, and the ray and the network make one
system (`fk_at_root`, `conv_below`, `conv_above`, `second_bound_state`, `ray_and_network`). At 167 the vacuum is the only bound state at the loop cells
`0, 12, 14`. "Ramanujan implies only the vacuum is bound" is false, and the edge-sign count replaces it.

## The spanning trees of the supersingular networks (1 January, joins 889, 891, 910)

Kirchhoff's theorem for any network whose rows have one sum (`RH.NetworkTrees.matrix_tree`), on the `ℓ`-isogeny network of the `h` supersingular classes at a prime level `p`, `ℓ ≠ p`:

- their number, summed over the roots, is between `(√ℓ − 1)^{2(h−1)}` and `(√ℓ + 1)^{2(h−1)}` at every prime level (`RH.HoleNetwork.trees_every_level`, no hypothesis). In the photon's Kerr hole, `M = (ℓ + 1)/4` and `a = √ℓ/2`, the two ends are `4(M ∓ a)` to the power `h − 1` (`trees_bounds`), and the walk has no gap
  exactly when that hole is extremal (`no_gap_iff_opening`);
- the numerator of the mass divides it (`RH.NetworkTrees.trees_every_level`);
- at 167 the trees toward each class number 1089 times its mass, `90387 = 83 · 1089` in all, so Mazur's 83 counts trees (`RH.NetworkTrees.Level167.trees_167`, `mazur_counts_trees`).

Lean: [NetworkTrees](../../Vendor/Whole/Jan01/NetworkTrees/), [HoleNetwork](../../Vendor/Whole/Jan01/HoleNetwork/).

## Supersingular curves across a pair of primes (1 January, joins 935, 938)

At a prime `q ≥ 5` they number `(q − 1)/12 + ½[q ≡ 3 (4)] + ⅔[q ≡ 2 (3)]` (`RH.Frobenius163.ssCount_prime`). So from a prime `p` to a prime `p + 4` there is one more (`cousin_places`), and from `p` to `p + 2` as many if `p ≡ 5 (mod 12)` and one fewer if `p ≡ 11` (`twin_places`). Across `p`, `p + 4` the curve
`j = 0` enters and `j = 1728` keeps its type (`cousin_corners`); across `p`, `p + 2` the curve `j = 0` leaves and `j = 1728` is supersingular at exactly one of the two (`twin_corners`). Lean: [Frobenius163](../../Vendor/Whole/Jan01/Frobenius163/).

## `Tr B(64) = 144` at 167 and 431 (1 January, join 888)

Among all primes `p ≥ 5` the trace of the step of size 64 is 144 at exactly two, 167 and 431 (`RH.CavityPrimes.cavity_primes`, on Eichler's trace formula), and with the genus 14 of `X₀(p)` at 167 alone (`cavity_and_genus`). Lean: [CavityPrimes](../../Vendor/Whole/Jan01/CavityPrimes/).

## Density functional theory on the network (1 January, joins 934, 954, 962)

Let `F` be a network with Ramanujan's bound, as the supersingular network is at every prime level `p` and every prime `ℓ ≠ p` (`RH.DensityShtuka.shtuka_every_level`). It has `h` classes and `h − 1` modes beside the constant one (`card_cusp`), each with `λ_k = 2√ℓ cos θ_k` (`cusp_cone`, `heckeVal_eq`).

**One mode.** Give the mode `k` the density `P_r(θ − θ_k)`, Poisson's kernel of a radius `0 < r < 1` turned to its angle. Its eigenvalue is the first moment (`eigenvalue_of_density`), two modes whose densities agree at the angle 0 have the same eigenvalue (`hohenberg_kohn`), and the density is the one minimiser of an entropy in the
potential of its angle (`mode_minimizes`).

**All of them.** The mean of these densities is the family's Kohn–Sham density. It is the Gibbs state of the effective potential and the one minimiser of its functional (`shtuka_ks`), and its first moment is `2πr (Tr B − (ℓ + 1))/(2√ℓ (h − 1))` (`first_moment`). Its `n`-th Fourier coefficient is `2πrⁿ` times the mean of `cos nθ_k` (`fourier_ks`), so
at one radius it fixes the share of every Satake root `e^{±iθ_k}` among the modes: two networks with the same density have the same roots in the same proportions, and with as many modes the same multiplicities (`hohenberg_kohn_family`).

**What the modes are.** Each `λ_k` is an eigenvalue of `T_ℓ` on the cusp forms `S₂(Γ₀(p))` (`modes_are_cusp_forms_every_level`, by Jacquet–Langlands). Not proved here: that every eigenvalue of `T_ℓ` is met by a mode, with its multiplicity, and that the density tends to its mean over Serre's law as the level grows. The density of one wave of the
billiard, and the rank as a density functional, are in [arithmetic](arithmetic.md#the-rank-is-a-density-functional). Lean: [DensityShtuka](../../Vendor/Whole/Jan01/DensityShtuka/).

## Classical theorems first proved in Lean here

Mathlib at the version used here had none of these.

- A radial bound state above the band exists on a regular tree exactly when the defect exceeds `(q − 1)/√q`
  (`RH.TreeTrapping.bound_state_iff`).
- Ramanujan's bound for the supersingular Hecke family at every prime level (`RH.FltInputs.ramanujan_every_level`).

## Thesis chapter 5: the Brandt Hamiltonian at the Hagedorn point (join 533, 2026-12-30)

`Vendor/Whole/Dec30/ThesisCh5/Hagedorn.lean` (`RH.ThesisCh5`, 12 theorems, standard axioms). Chapter 5 reads `H = 3I − B₂(167)` as the Hessian of a free holonomy model on the isogeny quiver at its Hagedorn point. In the pencil variable `t = q^(−s)` the hopping at which a mode condenses is `1/(q^s + q^(1−s))`: the exponent object, inverted, invariant under `s ↦ 1 − s`. The photon (`s = 1`) condenses at `1/(q + 1)`; real hopping never passes `1/(2√q)` (`s = ½`), and the twisted sectors condense on the image of the critical line. At the photon's point every cusp mode keeps a Hessian of at least `(√q − 1)²/(q + 1)`, the exact infimum over the supersingular tower and the AdS window. Over Serre's law the free energy per twisted sector is `log(1 + qt²) + ((q − 1)/2) log(1 − t²)`, `log(3√3/4)` at the photon's point for `q = 2`. In Lean: `hop_exponent`, `hop_symm`, `hop_le`, `critical_hop`, `photon_first`, `photon_first_tower`.

## Thesis chapter 5: one quadratic, four readings (join 537, 2026-12-30)

`Vendor/Whole/Dec30/ThesisCh5/Readings.lean` (`RH.ThesisCh5`, 13 theorems, standard axioms).

**The identification.** The hopping at which a mode condenses in the holonomy model is the inverse temperature, in Hecke units, of the AdS black hole whose horizon equation has degree `q`: `hop q ρ = 1/hecke(2q/(q − 1), ρ)`. The tree's `RH.HorizonFreeEnergy.inv_hecke` already stated this at `q = degree d`.

**Consequences.**
- The holonomy Hessian of a mode of eigenvalue `a` is, up to a positive factor, the slope of the black hole's off-shell free energy at temperature `a`. A mode condenses exactly at a horizon.
- For a cusp mode, Deligne's bound is three statements at once: the Hessian stays positive at real hopping, the off-shell free energy is monotone, and the mode's temperature is below `T_min`.
- The photon's hopping `1/(q + 1)` comes from the two black holes at `T_HP` (`ρ = 1` and `ρ = 1/q`).
- In Ramanujan units the hopping is `sech(η_q + log ρ)`, the spinless bootstrap's band relation.
- The stability margin `(√q − 1)²/(q + 1)` is `1 − a/M` for the Kerr hole of the rung (`M = (q + 1)/4`, `a = √q/2`): its distance from extremality.

In Lean: `hop_eq_inv_hecke`, `offShell_slope_is_hessian`, `condenses_iff_horizon`, `no_condensation_below_edge`, `hop_edge_iff`, `photon_two_horizons`,
`two_horizons_one_hopping`.

**Open.** Which side of `u = 1/3` is hot is left open, as chapter 5 leaves it.

## Thesis chapter 5 on the actual network (join 543, 2026-12-30)

`Vendor/Whole/Dec30/ThesisCh5/Network.lean` (`RH.ThesisCh5`, 8 theorems, standard axioms). It joins the tree's November Lean of the 167 network to the chapter. B₂(167) is the Φ₂-correspondence on the 15 supersingular j-invariants of 167 over 𝔽₁₆₇[i]. Frobenius, which moves exactly the four j's outside 𝔽₁₆₇, is a symmetry, and the golden pair is its odd sector. Graph RH puts every cusp eigenvalue in the band |λ| ≤ 2√2, which is the hypothesis of joins 533 and 537. At the photon's Hagedorn point the holonomy Hessian is at least 1 − 2√2/3 on the cusp space.

## Thesis chapter 5 laid out by what it needs (join 551, 2026-12-30)

The hopping algebra of chapter 5 is in `ThesisCh5/Hop.lean`, 0.4 GB of compiled imports. The photon-first statement now holds for every Ramanujan half-step family (`ThesisCh5/Family.lean`, through join 536's `eigen_sq_le`): the 167 network is one instance, and the families of `ramanujan_every_level` give it at every prime level (`ThesisCh5/EveryLevel.lean`). The Serre chain is imported only by the two theorems that use Serre's law, and `adsDim` moved to `ThesisCh9/AdsDim.lean`, so Readings no longer loads it (9.2 GB to 6.0 GB).

## The cusp bridge: two waves, Rankin–Selberg on the line (1 January, join 867)

Every constantterm/gln cusp of rank `≥ 2`, over every number field, is a cusp in OpenAI's sense for every sound atlas
(`RH.CuspBridge.Irred.globalRep_cusp_of`), with the same Satake parameters, which are unique (`SatJoin.satakeMatch_of_sat`,
`SatakeUnique.satakeMatch_unique`). So OpenAI's grand Riemann hypothesis applies to the billiard's waves at their own phases: for any
two waves `ψ₁, ψ₂`, `L^S(s, ψ₁ × ψ₂)` has its zeros in `Re s > 0` on `Re s = ½` (`RH.CuspBridge.WaveRS.wave_pair`, on OpenAI's
`GrandRiemannHypothesisStatement` and gln's `EigenformRepresentationVector`, `RepresentationRamanujan`). `Vendor/Whole/Jan01/CuspBridge/`.

## Selberg's ¼ at every level (1 January, join 909)

Every nonzero Maass cusp form of weight 0 on `Γ₀(N)`, for every level `N` and character `χ`, has Laplace eigenvalue `λ ≥ ¼`
(`RH.GLnGalois.Congruence.selberg_quarter`, on constantterm/gln's `SelbergClassical`: their `Hyperbolic.real` and `Rational`, fields
dropped). `Vendor/Whole/Jan01/GLnSelberg/`.
