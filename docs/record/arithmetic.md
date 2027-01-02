# Elliptic curves, abc and the arithmetic theorems

Rank, congruent numbers, abc, Beal, isogenies and point counts.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Birch and Swinnerton-Dyer](https://latticedefect.github.io/unified-field-lean/bsd.html), [Density functionals](https://latticedefect.github.io/unified-field-lean/density.html), [The Frey curve over Spec ℤ](https://latticedefect.github.io/unified-field-lean/frey3d.html).

**On this page**

- [The rank is a density functional](#the-rank-is-a-density-functional)
- [A right triangle of area n](#a-right-triangle-of-area-n)
- [The congruent number problem is a genus with two classes](#the-congruent-number-problem-is-a-genus-with-two-classes)
- [abc over every number field, and two routes to it](#abc-over-every-number-field-and-two-routes-to-it)
- [Factorials, and problems that follow from abc](#factorials-and-problems-that-follow-from-abc)
- [The L-series of an elliptic curve, from its primes](#the-l-series-of-an-elliptic-curve-from-its-primes)
- [Birch and Swinnerton-Dyer on the shtuka](#birch-and-swinnerton-dyer-on-the-shtuka)
- [Beal on the shtuka](#beal-on-the-shtuka)
- [The curve of discriminant −7 carries (1 + √−7)/2](#the-curve-of-discriminant-7-carries-1--72)
- [The inputs of the two sets of proofs, joined](#the-inputs-of-the-two-sets-of-proofs-joined)
- [The zeta function of a curve: three proofs on three lines](#the-zeta-function-of-a-curve-three-proofs-on-three-lines)
- [Artin representations, the corners, and curves without complex multiplication](#artin-representations-the-corners-and-curves-without-complex-multiplication)
- [Thresholds, and one lemma for three bodies](#thresholds-and-one-lemma-for-three-bodies)
- [Arithmetic](#arithmetic)
- [The Monster](#the-monster)
- [Deuring's count of curves by trace, and the Kronecker–Hurwitz relation](#deurings-count-of-curves-by-trace-and-the-kroneckerhurwitz-relation)
- [Classical theorems first proved in Lean here](#classical-theorems-first-proved-in-lean-here)

## The rank is a density functional

In chemistry, Hohenberg and Kohn's theorem says the density of the electrons fixes the whole system. Here each prime
has a density, and the densities of the primes fix an odd Hecke wave that satisfies Ramanujan's bound at every prime
(`RH.DensityFunctional.hohenberg_kohn`); the `L`-function of such a wave is, for `σ > 1`, `ζ(2σ)` times one functional
of them (`wave_functional`); and the rank of an elliptic curve over ℚ is minus the residue, at the centre, of the
excess of its densities, with no hypothesis (`rank_density_curve_unconditional`). As stated that theorem says only that
some sequence of densities has this residue; that the sequence is the curve's own, its Frobenius traces at all but finitely
many primes, is `exists_presentation`, from which it is proved. `RH.DensityFabric.rank_density_curve_frobenius` states it
with that clause carried, and `curve_density_product` below carries it too.

The functional has a value right of the line as well, in the order of the primes: each density is the pair of squares `1 − p^{−2σ}` times
the factor of the charged gas (`RH.GasCharge.density_eq`), so for a wave with Ramanujan's bound and its zeros on the line
`∏_{p ≤ x} ρ_p(0) → L(ψ, σ)/ζ(2σ)` at every `σ > ½` (`wave_density_right`, every wave on constantterm/gln: `every_wave_density_right`), and for
every elliptic curve over ℚ the product of its densities tends to `L(E, σ + ½)/ζ(2σ)` times a correction at the bad primes, a nonzero limit
(`curve_density_right`, 2027-01-01, `Vendor/Whole/Jan01/GasCharge/Density.lean`, join 884). At `σ = ½` the same product is
`densityCentreProduct` (`curveDensity_centre`), which falls like `(log x)^{−(rank + 1)}` under the deep form at the centre.

The `+1` of that `rank + 1` is the primon gas's counterterm. The neutral condensate at the photon's point is the density of the species at
`s = 1`: `∏_{p ≤ x}(1 − 1/p) · e^{E_{x+1}(1)} → 1` (`RH.GasCharge.photon_is_counterterm`, `mertens_is_counterterm`), and the counterterm summed to
infinity, `s/(s − 1)`, has the photon's simple pole at `s = 1` (`counterterm_is_photon_pole`). For every curve, with no hypothesis, the product of its
densities at the centre is that counterterm over Birch and Swinnerton-Dyer's product (`centre_is_photon_over_bsd`); under the deep form
`∏_{p ≤ x} ρ_p(½) · (log x)^r · e^{E_{x+1}(1)} → 1/C` (`rank_and_photon`, 2027-01-01, `Vendor/Whole/Jan01/GasCharge/Photon.lean`, join 896).

**The density, the chemical potential and the fabric's hole are one formula** (`RH.DensityFabric`): the density of a
prime is the tree's charged gas at the imaginary potential `i(θ − θ_p)` (`density_pairZ`, `density_charge`), and it is
`S_R/(S_L − 2πJ cos(θ − θ_p))` for the fabric's hole of `p^{σ+½} + p^{½−σ}` (`density_fabric`). The gas's mean charge
at a real potential is the same ratio of temperatures (`meanCharge_temps`). Under Ramanujan's bound the gap never
closes off the critical line (`gap_pos_of_ramanujan`). At a real potential, Mermin's minimum principle holds, and its
minimum is `log F′(ρ) − (d − 3) log ρ`, `F′` the force of the hole's off-shell free energy (`mermin_fabric`). A
tempered gas condenses only on the critical line: its Euler factor vanishes on the real axis only at `s = ½`
(`tempered_real_zero_iff`), against `|s − ½| log q = |m|` for a real potential (`real_potential_zero_iff`). There the
density is a delta at `θ_p` (`density_tendsto_delta`), and the energy's hole is extremal (`extremal_at_line`).

**The product of the densities over all the primes vanishes at the centre to order `rank + 1`**: for every elliptic
curve over ℚ, with no hypothesis, every meromorphic continuation of `∏_p ρ_p(0)` from `σ > 1` has a zero of order
exactly `rank E(ℚ) + 1` at `σ = ½` (`curve_density_product`; the `+1` is the pole of `ζ(2σ)`). For an odd Hecke wave
within Ramanujan's bound at every prime the order is `waveRank + 1 ≥ 2` (`wave_density_product`). At `σ → 0` the joint
law of the angles of all the primes, a probability measure on the torus `∏_p S¹`, **converges weakly to the point mass
at the wave's Satake point** (`jointLaw_tendsto_dirac`, against every bounded continuous function on `ℂ^ℙ`).

**The densities satisfy a minimum principle at their imaginary potential.** On the circle, the functional
`Ω[q] = ∫₀^{2π} q (log q + v)` has two parts. The entropy part is the same for every wave. The potential
`v(θ) = log(1 − 2r cos(θ − θ_p) + r²)` is minus the logarithm of the charged gas's partition function at the imaginary
potential `i(θ − θ_p)` (`extPot_eq_pairZ`). Over continuous trial densities of mass `2π`, the density of each prime,
`r = p^{−σ}` with `σ > 0`, is the unique minimiser (`density_minimizes`, `grandFunctional_eq_iff`). The minimum is
`2π log(1 − p^{−2σ})`, minus the logarithm of the gas's neutral sector `1/(1 − r²)`. At the angle `0` the density is the minimum
times the Euler factor
(`density_zero_split`), and for `σ > ½` the exponentiated minima multiply to `1/ζ(2σ)` (`minima_hasProd`). That
product is the `+1` of `curve_density_product`. The principle is Gibbs's, relative entropy `≥ 0`, proved on the circle;
the trial densities are continuous.

**A Kohn–Sham equation, with interaction between two primes.** For one wave the primes do not interact: Hecke's
relations make the joint law a product. They interact in a family of states, such as a network's eigenvectors or the
states of Hartnoll and Yang's level model. The family's joint density at two primes,
`avg_a P_r(θ − α_a) P_s(φ − β_a)`, is a mixture. Its one-prime densities are the family's averages
(`famDensity_marginal_left`, `famDensity_marginal_right`). Each is the unique minimiser of the entropy plus the effective
potential `ksPot = −log avg_a e^{−v_a}`, with minimum `2π log(1 − r²)` (`ks_equation`, `ks_minimizer`). The
exchange–correlation potential `ksPot − avg_a v_a` is never positive (`ksPot_le_mean`). What the product of these
densities misses of the joint density, at the first harmonics, is `(2π)² r s` times the covariance of the two primes'
normalised eigenvalues over the family (`connected_correlation`). That covariance is the gas's mixed response
`joint_response` over `4√q√r` (`covariance_eq_response`). On the supersingular networks it tends to `0` with the level
(`network_interaction_vanishes`, from Serre's joint law `RH.SerreLaw.jointLaw`): the primes stop interacting and the
Kohn–Sham system becomes exact. The Kohn–Sham equation holds by the definition of the effective potential; the content is
the marginals, the sign of the exchange–correlation potential, the form of the interaction and its limit.

**The ground state of all the primes is at the critical line.** Adding each prime's minimum `2π log(1 − p^{−2σ})` over
all the primes gives the ground-state energy of the whole system, `2π Σ_p log(1 − p^{−2σ})`. Here `σ` is the analytic
variable of the wave's `L`-function, with critical line `σ = ½`. For `σ > 0` the sum is finite exactly when `σ > ½`
(`summable_groundEnergy_iff`, from Euler's divergence of `Σ_p 1/p`). On `σ > ½` it increases strictly
(`totalGround_strictMonoOn`), and it falls to `−∞` as `σ → ½` (`totalGround_tendsto_atBot`). It equals `−2π log ζ(2σ)`
(`exp_totalGround`). So the lowest energy the system reaches is at the critical line and nowhere else
(`ground_state_at_critical_line`), by the same pole of `ζ(2σ)` that adds one to the rank in `curve_density_product`.
The minima do not depend on the wave, so this locates the ground state of the density functional. It says nothing about
where a wave's own `L`-function vanishes. That sharper sense, the zeros of a ground state's transform on the line, is
Connes and van Suijlekom's theorem in the tree (`RH.ConnesVS.theorem_6_1`), whose spectral gap (H2) and approximation
(H3) are hypotheses there.

**The densities in Connes and van Suijlekom's form.** Their Proposition 4.1 turns a density on `[0, L]` into a matrix
`q_{mn}` (`RH.ConnesVSQuad.qDensity`). A density symmetric under `y ↦ L − y` has a diagonal matrix, with the cosine
coefficients on the diagonal (`RH.DensityFabric.qDensity_reflect_off`, `qDensity_reflect_diag`). The density of the
unordered Satake pair, `(ρ_p(θ) + ρ_p(−θ))/2`, is such a density on the circle `L = 2π`, and its matrix is
`q_{nn} = 2π p^{−σ|n|} cos(nθ_p) = 2π p^{−σ|n|} T_{|n|}(λ_p/2√p)`, the traces of the powers of the Satake matrix
(`qDensity_class`, `qDensity_class_chebyshev`); the first entry is `π λ_p p^{−σ}/√p` (`qDensity_class_one`). The trace is
`2π ρ_p(0)` (`class_trace`), so the wave's `L`-function is `ζ(2σ)` times the product over the primes of the traces over
`2π` (`wave_trace`). For `−Q_p` every hypothesis of Theorem 6.1 is proved, at the ground state `e₀` with the gap
`2π(1 − p^{−σ})` (`class_specialQ`, `class_H1`, `class_H2`, `class_H3`, `class_theorem_6_1`). The conclusion is
elementary there: the transform of `e₀` is `(e^{−iz} − 1)/(−iz)`. It goes no further, for a structural reason: every level
`n ≠ 0` is paired with `−n` at the same height, so the gap fails at every other even state (`class_odd_partner`,
`class_H2_fails`, `negClass_H2_fails`). The ground state is `e₀` for every prime, so it does not feed the door from ground
states of densities to RH (`riemannHypothesis_of_density_ground_states`).

**σ is the defect.** The purity of a prime's density, the mean of its square round the circle, is
`(1 + p^{−2σ})/(1 − p^{−2σ}) = coth(σ log p)` for every wave (`RH.DensityFabric.integral_sq_poissonK`, `purity_eq`,
`purity_eq_coth`): Parseval for Poisson's kernel. It is the doubling defect `2 log Z(t) − log Z(2t)` of one Bose mode of
energy `log p` at `t = 2σ` (`bose_doubling`), and the tree's `RH.GapSurvival.doublingDefect` of that mode cut off at `N`
quanta tends to it (`doublingDefect_bose_tendsto`). It falls off like `2e^{−2σ log p}` (`log_purity_le`), the gap bound of
`GapSurvival` for a gap `log p`, and is unbounded as `σ → 0`, where the density is a point mass. Over all the primes the
purities multiply to `ζ(2σ)²/ζ(4σ)` (`purity_hasProd`), so the defects add up to the doubling defect of the primon gas,
`Σ_p log coth(σ log p) = 2 log ζ(2σ) − log ζ(4σ)` (`totalDefect_eq_doubling`), infinite at `σ = ½`. At `σ = 1` the sum is
`log(5/2)`. The same `σ log p` opens the Connes–van Suijlekom gap `2π(1 − e^{−σ log p})`. The purity does not see the wave.

**The defect is the Yang–Mills box defect.** The tree's one-box criterion for the mass gap,
`RH.OneBox.boxDefect = 1 − Z(2L₀, …)/Z(L₀, 2L₀, …)²`, is `1 − e^{−D}` with `D` the doubling defect of the slice's transfer
spectrum (`RH.DensityFabric.boxDefect_eq_exp`). One prime's Bose mode is a transfer spectrum in the tree's sense
(`spectral_bose`), its box defect at the period `2σ` is `1 − tanh(σ log p) = 1 − 1/purity` (`boseBox_defect_tanh`), it passes
the test `< 1/80` exactly when `p^{2σ} > 159` (`bose_smallBox_iff`), and the test's rate `−log(80u)/2σ` tends to the true gap
`log p` (`bose_box_rate_tendsto`). The primon gas in a box, `ζ(s·tabc)`, is an `RH.OneBox.Box` for `s > 1` (`box_primonBox`),
so `Box.purity_cube` runs on it; its box defect at the side `L₀` is `1 − ∏_p tanh(σ log p)` with `σ = 4sL₀⁴`
(`primonBox_defect_prod`). The primon box is not Yang–Mills; the functional and the criterion are shared.

**The defect is a function of the condensate fraction.** The prime's Bose mode at `β = 2σ` is a condensate in the sense of
`RH.Condensation.Condensed`, its empty state carrying the fraction `c_p = 1 − p^{−2σ} = 1/Z_p(2σ)`
(`RH.DensityFabric.bose_condensed`, `condFrac_eq_weight`). The Gibbs minimum is `2π log c` (`min_eq_log_condFrac`), the
purity `(2 − c)/c` (`purity_condFrac`), the box defect `2(1 − c)/(2 − c)` (`boxDefect_condFrac`), the Connes–van Suijlekom gap
`2π(1 − √(1 − c))` (`gap_condFrac`), and `ρ_p(0) = c ×` the Euler factor (`density_zero_condFrac`); only the Euler factor sees the
wave. The tree's bound `defect_le_of_condensed` gives at most `2(1 − c)` (`tree_bound`), and the ratio tends to `2`
(`defect_ratio_tendsto`). Over all the primes `∏_p c_p = 1/ζ(2σ)` (`hasProd_condFrac`), the primon gas's condensate in the tree's
sense (`primon_condensed`), and it tends to `0` as `σ → ½⁺` (`condensate_evaporates`): the condensate of all the primes evaporates at
the critical line.

**The condensate and the photon at `s = 1`.** In Hartnoll and Yang's variable `s = σ + ½`, the condensate lives in the neutral
channel of their charged gas: `n` quanta of each charge weigh `(αβρ²)ⁿ`, and `αβ = q` for every wave, so a neutral pair weighs one
photon of each charge (`RH.DensityFabric.neutral_eq_photon`); at `ρ = q^{−s}` the neutral sector is `Z_q(2s − 1) = 1/c_q`
(`neutral_is_bose`). The photon's empty state `(1 − q^{1−s})(1 − q^{−s})` vanishes as `s → 1⁺` at every prime (`photon_vacuum`,
`photon_vacuum_tendsto`), and the neutral condensate of all the primes, `1/ζ(2s − 1)`, vanishes at the same point
(`neutral_hasProd`, `neutral_condensate_tendsto`): at `s = 1` a pair weighs one photon of charge `−1`, `1/q`
(`neutral_at_photon_point`). For every prime `q` the photon's gas at `q` converges exactly when the energies `log c_p` of all the
neutral channels are summable (`photon_iff_neutral`). The pair's exponent is `2s − 1 = (s − 1) + s`, so the pole of
`ζ(2s − 1) = zetaShift s` (`neutral_eq_zeta`), the `+1` of `rank + 1`, is the photon's `s − 1 = 0`.

**The photon condensing is the `+1` of `rank + 1`.** The photon's `L`-function `ζ(s) ζ(s − 1)`
(`RH.CascadeBridge.photon_carries_zeta`) has a simple pole at `s = 1` (`RH.DensityFabric.photonL_order`), the same order as the
neutral channel `ζ(2s − 1)` (`photonL_order_eq_zetaShift`), with ratio `ζ(s)ζ(s − 1)/ζ(2s − 1) → −1`
(`photonL_div_zetaShift_tendsto`). One prime's channel of charge `+1`, `(1 − q^{1−s})⁻¹`, whose divergence is `photon_condenses`, has
a simple pole there too (`plusChannel_order`), and the photon at level `q`, without it, has none (`photonLevel_order`,
`photon_carries_zeta_order`). For every elliptic curve over ℚ, `ord₁ ∏_p ρ_p(0) + ord₁ L(photon) = ord₁ L(E, s) = rank`
(`rank_plus_one_photon`), and the same with one prime's charge `+1` channel (`rank_plus_one_local`): the extra zero of the
product of the densities is one prime's worth of photon condensation.

**The deep Riemann hypothesis at the centre.** The Riemann hypothesis for `L(E, s)` is a theorem here
(`RH.DensityFunctional.curveL_zero_re_eq_one`). With it Birch and Swinnerton-Dyer's original `∏_{p ≤ x} N_p/p ~ C (log x)^r` is
the deep form at the centre, `ψ_E(x) = o(√x log x)`, stated as `RH.DensityFabric.DeepRHCentre`, beside the tree's
`RH.DRHDoors.DeepRHZeta`, `DeepRHChar`. At `σ = ½` each density splits exactly: `ρ_p(0) = (1 − 1/p)/(N_p/p)`, the condensate
fraction over `N_p/p` (`density_centre`, `density_centre_condFrac`), so the truncated product of the densities is Mertens' product
over the truncated Euler product for every `x` (`densityCentreProduct_eq`, `mertensProduct_eq_condFrac`). Under `DeepRHCentre` and
Mertens' product (`MertensProduct`, classical, not yet in the tree), `∏_{p ≤ x} ρ_p(0) · (log x)^{r+1} → e^{−γ}/C` and the exponent
is `−(r + 1)` (`density_centre_asymptotic`, `density_centre_exponent`); for every curve over ℚ, with its own coefficients and the
rank as exponent, the truncated product sees the same `rank + 1` as the continuation (`curve_density_centre`).

The sharp truncated explicit formula holds for every elliptic curve over ℚ (`RH.DeepCentre.explicitFormula_curve`, 2027-01-01,
`Vendor/Whole/Jan01/DeepCentre`), with the central zero of order the rank among its zeros. That zero contributes exactly `rank · log log x` to the
logarithm of `∏ N_p/p`, so if the product is `~ C (log x)^r` then `r` is the rank (`deepRHCentre_exponent`, Goldfeld, no hypothesis). The asymptotic
with the rank as exponent is `Σ_{n ≤ x} Λ_E(n)/√n = o(√x log x)` (`deepRHCentre_iff`, Kuo–Murty), with the prime number theorem for `Sym² L(E, s)`
(`SymSquarePNT`), which gives the prime squares' `−½ log 2`: proved for every curve from the Frobenius law inside OpenAI's rank proof, which
for every curve equidistributes the Frobenius phases in log windows for Haar measure on a full group (`RH.CurveSatoTate.curve_law`, `symSquarePNT`,
`deepRHCentre_iff_conrad`, join 843); it follows from the curve's moments (`deepRHCentre_of_subGaussian`). OpenAI's proof
has the smoothed form: the triangular count has the rank as its `T²/2` coefficient (`RampLaw`, their Corollary `cor:counts`).

Right of the centre nothing has to be taken off. Every elliptic curve over ℚ is a charged gas of the primes: at a good prime its two
charges are `e^{±iθ_p}`, `t_p = 2√p cos θ_p` (Hasse), at a bad one `t_p/√p` and `0`, and the Euler product
`∏_{p ≤ x}(1 − t_p p^{−s} + d_p p^{−2s})^{−1}` tends to `L(E, s)` at every `Re s > 1` (`RH.GasCharge.curve_gas`, `curve_euler_right`,
2027-01-01, `Vendor/Whole/Jan01/GasCharge/Curve.lean`, join 881), from the curve's square-root prime sum (`curve_primeSum_bound`). OpenAI's
Euler product, stated for `Re s > 3/2`, converges down to the centre (`openai_euler_right`). At a good prime the factor at `s = 1` is
`p/N_p`, so Birch and Swinnerton-Dyer's product is the curve's gas at its centre, the edge of the region where the gas has a limit.

**Mertens' theorems.** The PrimeNumberTheorem+ port gave Mertens' first theorem in von Mangoldt form (`Mertens.E1Lambda.ge`, `le`).
From it: the prime form `|Σ_{p ≤ t} log p/p − log t| ≤ C` (`RH.MertensProd.S_sub_log_le`, the prime powers bounded through
`vonMangoldt_regroup_vendored`), Abel's summation `Σ_{p ≤ x} 1/p = S(x)/log x + ∫ S(t)/(t log² t) dt` (`recipSum_eq`), the second
theorem `Σ_{p ≤ x} 1/p − log log x → M₂` (`mertens_second`) and `Σ_{p ≤ x} −log(1 − 1/p) − log log x → K` (`mertens_log`). The
constant is `γ` (`K_eq_gamma`): Euler's product and the pole of `ζ` give `log ζ(1 + ε) + log ε → 0` (`zetaLog_add_log_tendsto`),
the comparison with `Σ_p p^{−ε}(−log(1 − 1/p))` goes to `0` by dominated convergence (`zetaLog_sub_weighted_tendsto`), that sum is
`ε ∫₀^∞ e^{−εu} B(e^u) du` by Tonelli (`weighted_eq_laplace`), and `ε ∫₀^∞ e^{−εu} log u du = −γ − log ε` from `Γ'(1) = −γ`
(`integral_log_exp`, `laplace_log`). So `∏_{p ≤ x}(1 − 1/p) · log x → e^{−γ}` (`mertens_third`, `mertens_product`). This discharges
`MertensProduct` (`RH.DensityFabric.mertensProduct_holds`): at the centre the photon's `(log x)^{−1}` needs no hypothesis, and every
curve's truncated product falls like `(log x)^{−(rank + 1)}` under the deep form alone (`curve_density_centre_deep`).

**Strong BSD on the densities** (`Vendor/Whole/Dec29/StrongBSD/`, `RH.StrongBSD`, standard axioms). OpenAI proves strong BSD over ℚ
in Lean (`OAI.NumberTheory.EllipticCurve.BSD.strong_bsd`, December 25). Its comparator statement is in the tree word for word as
`StrongBSD E`, proved, with their Mathlib's `naiveHeight` restated as `logHeight P.xRep`. The tree's `curveL E` is an
entire continuation in their sense (`curveL_continues`), so by strong BSD `L(E, s)/(s − 1)^r → Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`
(`leading_curveL`, `curveL_div_pow_tendsto`, through Taylor at a zero of order `r`, `tendsto_div_pow_of_order`). The photon
`1/ζ(2u − 1)` has `(u − 1) ζ(2u − 1) → ½` (`zetaShift_residue`), so the product of the densities, of order `rank + 1` at the
centre, has leading coefficient `2 · Ω R |Ш| ∏ c_p / (|T|² G(1))` (`density_leading`). The curve gives the BSD quotient and the
photon gives `2`. OpenAI's proof (15,523 modules, of which the SAC and pole ports' 3,442 are built) is not compiled here.

The order clause needs no hypothesis: every entire continuation of `L(E, s)` is `curveL E`, so its order at `1` is the rank and its leading coefficient there is not zero, for every
elliptic curve over ℚ (`RH.FiveProved.continues_eq_curveL`, `strongBSD_order_clause`). What strong BSD adds is the value of that coefficient.

**Ш from the densities** (`ShaDensities`, `ResidualEntropy`, `TopologicalOrder` in `Vendor/Whole/Dec29/StrongBSD/`, standard axioms).
The order of `L(E, s)` at `1` is exactly the rank, so its leading coefficient is nonzero (`leading_ne_zero`). With strong BSD every
factor of `Ω R |Ш| ∏ c_p / |T|²` is then nonzero: the real period, the regulator (the Néron–Tate pairing is nondegenerate on every basis),
`|Ш|` and the Tamagawa product (`bsdQuotient_factors_ne_zero`). So `|Ш| = L*(E, 1) · |T|² / (Ω R ∏ c_p)` (`sha_eq`). One value of a
density at one time fixes `a_p` (`coeff_eq_of_density`, Hohenberg–Kohn at one prime). Two curves with the same densities outside a finite
set of primes and the same local factors on it have the same `L`-function, the same rank and the same BSD quotient
(`sha_from_densities`, `curveL_eq_of_den`). Cassels' invariance follows in that form (`bsdQuotient_eq_of_den`). The critical free energy
splits as `log |Z(u)| = (rank + 1) log |u − 1| + S₀ + o(1)`, with `S₀ = log 2 + log |Ω| + log |R| + log |Ш| + log ∏ c_p − 2 log |T| − log |G(1)|`
(`residual_entropy`). The BF partition function counts flat fields (`bf_partition`, the mechanism of Carlson–Kim, arXiv:1911.02236). For a
BF theory with Carlson and Kim's counts at a level that kills Ш, it is `|E(ℚ)/n|² · L*(E, 1) · |T|²/(Ω R ∏ c_p)` (`sha_topological`): Ш is the
arithmetic ground-state degeneracy, and the densities fix it. Carlson and Kim's counts over ℚ, with the real place, are a hypothesis
here (`BFTheory`).

**Cassels–Tate and the toric code** (`Vendor/Whole/Dec29/StrongBSD/CasselsTate.lean`, standard axioms). An alternating perfect pairing
`G × G → ℝ/ℤ` on a finite abelian group makes `|G|` a square. A maximal isotropic subgroup `L` is its own orthogonal
(`exists_lagrangian`), and `|L^⊥| = |G/L|` (`card_orth`, on the circle characters of the Leech-lattice port's `FinitePairing`), so
`|G| = |L| · |G/L| = |L|²` (`card_eq_sq`). This is the toric code's ground-state count `|e| · |m|`, with `L` the electric sector and `G/L`
the magnetic. With the Cassels–Tate pairing on Ш, `|Ш| = |L|²` (`sha_card_eq_sq`). By strong BSD the analytic order
`L*(E, 1) · |T|²/(Ω R ∏ c_p)` is that square (`analytic_sha_square`), and the BF partition function is `(|E(ℚ)/n| · |L|)²`
(`bf_partition_square`). OpenAI's Lean has `Ш ≅ M × M` for every elliptic curve (`Double.alternating`, `square_sha_of_dim_one`),
in its strong-BSD proof; here the pairing is the input `CasselsTatePairing`.

**Ш ≅ M × M** (`OAIDouble.lean`, `CasselsDouble.lean`, standard axioms). OpenAI's `Double.alternating` (an alternating pairing into
`ℚ/ℤ`, nondegenerate, splits a finite abelian group as `M × M`) is ported unchanged from their December 25 files, with the `ℚ/ℤ`
lemmas and `KilledBy.card` it uses, and compiles on our pin. With the Cassels–Tate pairing in `ℚ/ℤ`, `Ш ≃ M × M` and `|Ш| = |M|²`
(`sha_double`): two copies, the charges and the fluxes of the toric code. The same pairing in `ℝ/ℤ` (`qToR_injective`) has a Lagrangian
`L` with `|M| = |L|` (`sector_sizes`), and under strong BSD `L*(E, 1) · |T|²/(Ω R ∏ c_p) = |M|²` (`analytic_sha_double`).
OpenAI's pairing for elliptic curves is named as their theorem, `CasselsTateAlternating` (every curve over ℚ has an alternating
Cassels–Tate pairing on Ш), and gives `Ш ≃ M × M` and `|Ш|` a square for every curve (`sha_double_all`, `sha_isSquare_all`).

**Two layers.** The strong-BSD joins are proved for any continuation `L` of `L(E, s)`. The light layer (`Vendor/Whole/Dec29/StrongBSD/`:
`DensityLeading`, `ShaDensities`, `ResidualEntropy`, `TopologicalOrder`, `CasselsTate`, `CasselsDouble`, `CasselsTateAlternating`, with
`Axioms.lean`, 47 theorems) has only Mathlib, `Statement.lean`, the Leech-lattice port's `IsotropicBound` and OpenAI's `Double` beneath it,
and compiles in 21 s at 3.3 GB. `Curve.lean` (`AxiomsCurve.lean`, 16 theorems) specializes it to `curveL` with the presentation of the
densities and weakBSD; it imports the density fabric (about 28,000 modules) and compiles in about 4 minutes at 15 GB. The outside
theorems (`StrongBSD`, `CasselsTateAlternating`) are named statements, to be discharged when their proofs are compiled.

The densities in this statement are the curve's own point counts at all but finitely many primes (`RH.CurveFluid.rank_of_counts`, join 821), where `rank_density_curve_unconditional` had them behind an `∃`.

## A right triangle of area `n`

Every squarefree `n ≡ 5, 6` or `7 mod 8` is the area of a right triangle with rational sides, with no hypothesis
(`RH.CongruentNumber.isCongruent_of_mod_eight`). The proof is the dictionary run forwards. The curve `y² = x³ − n²x`
is the twist of `y² = x³ − x`, or of `y² = x³ − 4x`, by a quadratic character, and the twist multiplies the sign of
the functional equation by `χ(−N)` (`twistF_fricke`, `isCompletion_of_cusp`, `twistAtlas_poly`). The sign is `(−1)` to
the rank (`sign_eq_neg_one_pow_rank`). In those three classes the sign is `−1`, so the rank is odd and there is a
point of infinite order (`exists_infinite_order_of_sign`), and that point is the triangle. The signs of the base
curves are fixed by descent: Fermat's proof that 1 is not such an area, and the same for 2, 3 and 10
(`not_isCongruent_one`, `not_isCongruent_two`, `not_isCongruent_three`, `not_isCongruent_ten`). In the classes
`1, 2, 3 mod 8` the sign is `+1` and parity does not decide; descent settles families, for example that no prime
`p ≡ 3 mod 8` is such an area (`not_isCongruent_prime`). In the dictionary's words the sign is the parity of the wave
under the exchange of the two horizons: the triangle exists because the wave of its curve is odd under that exchange.

## The congruent number problem is a genus with two classes

A positive integer `n` is the area of such a triangle exactly when `L(y² = x³ − n²x, 1) = 0`, with no hypothesis
(`isCongruent_iff_curveL_eq_zero`). Tunnell's criterion replaces the `L`-value by a count: for odd squarefree `n`,
that `x² + 2y² + 8z² = n` has exactly twice as many solutions as `x² + 2y² + 32z² = n`, and a like count for even `n`.
It is a theorem here for every squarefree `n ≡ 5, 6, 7 mod 8`, where both sides are true, and at every prime
`p ≡ 3 mod 8`, where both are false (`isCongruent_iff_tunnellCondition_of_mod_eight`,
`isCongruent_iff_tunnellCondition_of_prime`), and for all squarefree `n` it is equivalent to one open statement, the
vanishing half of Tunnell's formula, which is needed only in the classes `1, 2, 3` (`tunnellVanishing_iff`,
`tunnellVanishing_iff_classes`). Tunnell's coefficient is half the difference between the counts of two lattices of
rank 3 (`two_mul_coeff_tunnellSeries_genus`), and by a computation in Sage those two are the whole genus.

The step on such a lattice is Kneser's: summed over the neighbours at an odd prime `p` that does not divide the form,
the counts are `r(p²n) + χ(−abc·n) r(n) + p·r(n/p²)`, Eichler's relation, which is Hecke's operator at half-integral
weight (`sum_nbrCount`, each neighbour counted `p − 1` times). So the arithmetic is in the difference between two
classes of one genus, as `691 t(p)` is at rank 16 between `E8 ⊕ E8` and `D16⁺`. One theorem serves both genera with
two classes: whenever the two rows of neighbour counts have one sum, the difference of the classes is an eigenvector
of the step, with eigenvalue the row sum less the two cross counts (`two_class_eigen`). At rank 16 that eigenvalue is
`N − 691 t(p)` at every prime (`rank16_difference`). At rank 3 the difference is twice Tunnell's form, and it is an
eigenvector of `T(9)` with eigenvalue `0 = a₃` of `y² = x³ − x`, with nothing assumed (`tunnell_eigen_three`: the four
3-neighbours of each class found and certified); at every other odd prime it is one finite check of the neighbours
(`tunnell_difference`, `TunnellNeighbours`).

Certificates for every odd prime up to 17 give `GenusHeckeEigen` there with nothing assumed
(`genusHeckeEigen_le_seventeen`). Not proved: the primes above 17, and the formula for the `L`-value
(`GenusRatioFormula`), from which the full criterion follows (`isCongruent_iff_tunnellCondition_of_genusRatio`). The
curves' Frobenius sits on the first rung of the code tower: over every finite field of odd order `q ≡ 1 mod 4` the
trace of `y² = x³ − d²x` is `2 Re π` for a Gaussian integer `π` of norm `q`, a vector of `ℤ²`, so
`1 − aX + qX² = (1 − πX)(1 − π̄X)` (`congruent_frobenius`, `frobenius_in_rung_one`); for `q ≡ 3 mod 4` it is `0`. For
`y² = x³ − x` eight divides the number of points, and at a prime `q` that fixes which leg of `q = A² + B²` the trace
is and with which sign (`eight_dvd_card`, `frobenius_pinned`): at `p = 13` it is 6 (`trace_thirteen`). For
`y² = x³ − d²x` the sign is multiplied by the character of `d` (`congruent_trace_zmod`).

Put on the `SU(2)` torus as a turn, the Frobenius has the Higgs mass `4 − a²/q = 4B²/q`, which is `0` or at least
`16/q`; at a prime it is never `0`, at 13 it is the floor `16/13`, and for `q ≡ 3 mod 4` the turn is the vortex, of
mass 4 (`frob_mass_eq_sq`, `frob_mass_dichotomy`, `frob_mass_thirteen`, `frob_vortex`).

## abc over every number field, and two routes to it

For every `ε > 0` and every degree `d` there is one `A` with
`ht x ≤ (1 + ε) · logarithmicRadical x + A (1 + log |disc F|)` for every `x ≠ 0, 1` in every number field `F` of
degree `d` (`RH.AlpogeP05Bridge.uniformImpl`). That is Alpöge's proof, his project 05, all 2,254 of its modules
compiled here; its statement is the tree's own `UniformImpl` by unfolding. It gives his Hall–Lang bound
(`logMaxCondition_2`), and so the integral points lose their last hypothesis: one `C` bounds the integral points of
every scaling-minimal `y² = x³ + Ax + B` by `C^{1 + rank}`, and with OpenAI's rank statement by `C^{1 + r}`, `r` the
order of `L(E, s)` at `s = 1` (`RH.FourRows.integralPoints_le_of_abc`,
`RH.InputJoins.MordellWeilInput.integralPoints_le_order_bsd`). OpenAI's proof gives a second route, from its finite
obstruction through its one-target criterion: abc over every number field follows from one named construction,
`NFProbes` (`uniformImpl_of_probes`), which is OpenAI's own at `ℚ`, where the chain closes (`rat_probes`,
`relativeAbc_rat`).

At an imaginary quadratic field the construction is rebuilt over the field's integers with the discriminant to the
power 201 (`NFProbesOnePlace 201`); its seven steps compile (`exists_triple_small`, `exists_frame`,
`exists_replacement`, `frame_fits`) and assemble (`probesOnePlace_201`), so OpenAI's method alone gives abc over every
imaginary quadratic field, with `(1 + log |disc F|)^201` (`RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`), and over
every field with one infinite place (`relativeAbc_onePlace_201`): a second proof there, independent of Alpöge's. The
power is set by one size fact: an integer `β` of the field outside `ℤ` has `|disc F| + Tr(β)² ≤ 4 N(β)`, so it is
never smaller than `√|disc F|/2` (`abs_discr_add_trace_sq_le`). Alpöge's proof is linear in `log |disc F|` at every
degree; OpenAI's forms, by an argument on paper, need a power above 200.

## Factorials, and problems that follow from abc

A factorial is large and has only small primes. abc says those cannot both hold next door: if `x + d = y` and every prime of
`x d y` is at most `n`, then `y < K d 16ⁿ` (`RH.FormalConjectures.lt_of_close`). So `n!` is not a product of close numbers:
for each `m`, once `n` is large, distinct numbers with product `n!` include two more than `m` apart (`factorial_spread`). That
is Erdős problem 393 (`erdos_393`), and with it `n!` is a product of two consecutive integers only finitely often
(`not_erdos_393_infinitely_often_one`) and `n! + 1 = m²` has finitely many solutions (`brocard_finite`). The largest prime of
`n! + 1`, over `n`, tends to infinity (`erdos_977_factorial`). Finitely many `n` have one of `n, n + 1` 2-full and the other
3-full (`full_pairs_finite`). The input is OpenAI's abc, with no hypothesis.

The Fermat–Catalan conjecture, Darmon and Granville's finiteness and Beal's conjecture hold as the Formal Conjectures
repository states them (`fermatCatalan`, `darmonGranville`, `beal`), from `RH.AbcRow` and OpenAI's Beal. Its weak Hall conjecture,
`|y² − x³| > C |x|^{1/2 − ε}`, holds too (`weak_hall_conjecture`, from `RH.FourRows.hall_of_abc`).

## The `L`-series of an elliptic curve, from its primes

Mathlib's `L`-series of an elliptic curve over ℚ is the product of its local factors (`hasProd_localFactor_lSeries`);
every curve is presented by the densities of its primes (`exists_presentation`); and the logarithmic derivative of the
Euler product is minus the sum over the primes of `log p` times the excess of each prime's density (`hasDerivAt_logL`,
`logDeriv_density`).

## Birch and Swinnerton-Dyer on the shtuka

The savings of OpenAI's rank proof at all the primes are one change of the lattice `ℤ²`, balanced with infinity as a
place exactly at the scale `1/N` (`quotInf_balancedInf_iff`). Its moduli is the points of the curve modulo `p`, glued
by the graph of Frobenius, so the proof's local model is a shtuka with one leg at `p` whose Frobenius is the curve's
own (`frobShtuka`, `frobModuli_pointFrobeniusAt`). The intersection numbers of the graphs of Frobenius are the traces
of its Hecke powers (`trace_heckeOp_pow`), and Hasse's bound `a² ≤ 4p` is the positivity of those graphs
(`ramanujan_iff_graphPositive`).

## Beal on the shtuka

A flag of OpenAI's proof of Beal is a one-leg change of the lattice `ℤ²`, and fitting a flag is lying in its lattice
(`flagMod_degChange`, `fits_mem`). Beal's conjugation branch inverts a Satake ratio exactly when the Riemann
hypothesis holds for that Euler factor (`conj_inv_ratio_iff_local_rh`). Deligne's bound for `Δ` is that local Riemann
hypothesis at every prime (`deligneBound_iff_local_rh`), and Lehmer's conjecture `τ(p) ≠ 0` is the one residue class
`p ≡ −1 mod 691` (`lehmerTau_iff_class`). With congruences for `τ` proved here from Ramanujan's three differential
equations in `ℤ[[q]]` (`theta_e2Z`), at every `n` modulo `3⁴`, `5³` and 7, and modulo `2¹¹`, `3⁷` and `7²` after
multiplying by `n⁴`, `n³(n − 1)` and `n(n³ − 1)` (`tauZ_mod81`, `tauZ_mod125`, `tauZ_mod2048`, `tauZ_mod2187`,
`tauZ_mod49`), a zero of `τ` at a prime is confined to three residue classes modulo
`18956706048000 = 2¹¹·3⁷·5³·7²·691` (`lehmerTau_iff_residual2187`), and those classes hold no prime below
`113740236287999` (`lehmer_lt_113740236287999`).

Kolberg's congruence is proved the same way, from Ramanujan's equations: `2¹⁹ ∣ M(n)(τ(n) − F(n))` for every `n`, with
`M(x) = x⁵(x − 4)(x − 1)²(x − 3)(x − 5)` and `F` a combination of divisor sums (`tauZ_kolberg_mod`), so
`τ(n) ≡ 705 σ₁₁(n) mod 2¹⁴` on `n ≡ 7 mod 8` (`kolberg705`) and a zero at a prime forces `p ≡ −1 mod 2¹⁴`
(`tau_zero_mod16384`). The classes, now modulo `151653648384000 = 2¹⁴·3⁷·5³·7²·691`, hold no prime below
`396156469247999`: Lehmer's statement holds for every prime below `3.96 × 10¹⁴`, from the congruences alone, with no
value of `τ` computed (`lehmer_lt_396156469247999`). The same powers of 2 come from the Leech lattice: its shells
split into the octad count and two sheets (`golayShell_sheets`), `τ(n) ≡ σ₁₁(n) − 600 C(n) mod 2¹¹` at odd `n` with
`C(n)` the octad count (`tau_octad_mod2048`), `τ(m)` is a signed count of tetrad vectors of `ℤ²⁴` (`tau_tetrad`), and
Kolberg's congruence is a statement about the shells (`kolberg705_iff_shells`).

And Lehmer's statement sits at the centre of the band: a real matrix of determinant 1 squares to `−1` exactly when its
trace is `0`, the step of `Δ` at `p` has the trace `τ(p)/p^{11/2}`, so Lehmer's statement is that no prime step of `Δ`
is a quarter turn, and the boost `τ(p)²/(4p¹¹) − 1` never takes its least value `−1` (`sq_eq_neg_one_iff_trace`,
`lehmerTau_iff_no_quarter_turn`, `lehmerTau_iff_boost`); with Deligne's bound it is `|τ(p)| = 2p^{11/2}/cosh u` for a
finite real rapidity `u` (`deligne_lehmer_iff_rapidity`). The file calls these Lehmer's statement in other words; the
placement is new.

## Lehmer's number is the stretch of `E₁₀`

Lehmer's 1933 question, a different statement from the `τ` one above: is there a gap between 1 and the Mahler measures of integer polynomials, with
`λ = 1.17628…` the least above 1? Lehmer's polynomial `L(x) = x¹⁰ + x⁹ − x⁷ − x⁶ − x⁵ − x⁴ − x³ + x + 1` is `x⁵ T(x + 1/x)` with
`T(y) = y⁵ + y⁴ − 5y³ − 5y² + 4y + 3`; four roots of `T` lie in `(−2, 2)` and one near `2.0264`, so `L` is five quadratics `x² − yx + 1`, four with
roots on the unit circle, and `M(L) = λ`, `1.17628 < λ < 1.17629` (`RH.LehmerMahler.lehmer_factor`, `mahler_lehmer`, `lehmerNumber_bounds`). `L` is
the characteristic polynomial of the Coxeter element of `E₁₀` (`coxStar_charpoly`), so `λ` is its Mahler measure and spectral radius
(`coxStar_mahler`, `coxStar_spectral`). Along the family `(x − 1)E_n = x^{n−2}(x³ − x − 1) + x³ + x² − 1`, `E₈ = Φ₃₀` turns and every `E_n` with
`n ≥ 10` has measure at least `λ` (`En_lehmer`). The conjecture itself is the named statement `LehmerConjecture`, not proved; `lehmer_sharp`: no
uniform bound can exceed `λ`. Join 411.

## The curve of discriminant −7 carries `(1 + √−7)/2`

`y² = x³ − 35x − 98` has a 2-isogeny to itself: its kernel is `(t, 0)` with `t² + 7t + 14 = 0`, and scaling by
`u² = 2 + t` brings the quotient back. The map `ω` has degree 2, and one point of order 2 makes its trace odd, so
`ω² − ω + 2 = 0` and `2ω − 1` squares to `−7` (`RH.OggShtuka.exists_cm7_omega`, `exists_cm7_sqrt_neg_seven`), over
every algebraically closed field where 2 is not zero and the curve is elliptic. So Deuring's criterion holds in both
directions for `j = −3375` and `16581375`: in characteristic `p ≠ 2, 7` such a curve has no point of order `p` exactly
when `−7` is not a square mod `p` (`deuring_criterion_neg3375`, `deuring_criterion_16581375`), as it did for
`j = 8000, 287496, 54000`.

## The inputs of the two sets of proofs, joined

OpenAI's modularity theorem gives the Fermat route's first input as a theorem, so that route rests on Mazur and
Ribet's statement alone, and `X₀(11)` is an actual instance (`semistableModularity`, `no_freyPackage_of_mazurRibet`,
`x011_modular`). The completed Dedekind zeta function of every number field has Hecke's functional equation in the
tree's own object, its Weil form is the sum over its zeros, and it is nonnegative on every window at every level
(`completedDedekind_one_sub`, `explicit_formula_field`, `weil_nonneg_field`); at `ℚ` and `ℚ(i)` it is the Weil form
the tree already had (`weilFormField_rat`, `weilFormField_gaussian`). The two statements of abc, OpenAI's and Alpöge's
qualitative one, are one statement (`conjecture_iff_qualitative`). The analytic bundle of Alpöge's Zilber–Pink proof,
six statements, holds with nothing assumed (`RH.InputJoins.ZilberPinkInput.bundle`).

## The zeta function of a curve: three proofs on three lines

Build the zeta function of an elliptic curve `E` over ℚ the way Weil and Serre do, from the number of points of `E`
mod `p` over every finite field `𝔽_{pⁿ}`. Those counts are `pⁿ + 1 − αⁿ − βⁿ` with `α + β = a_p`, `αβ = p`, for every
`n` (`RH.CurveZeta.count_eq`): on the Fermat tree's Tate module the Frobenius of `𝔽_{pⁿ}` is the `n`-th power of the
Frobenius of `𝔽_p` (`rep_frobN`), and the counts follow from its trace and determinant. So the Euler product of the
counts is `ζ(s) ζ(s − 1) / L(E, s)` (`hasProd_zetaFactor`; at the finitely many bad primes the factor is the
motive's). Its three factors are the curve's three cohomology groups `H⁰`, `H²`, `H¹`, and each line is placed by a
different proof: Alpöge's Riemann hypothesis puts the zeros of `ζ(s)` on `Re s = ½` and, the same theorem shifted by
one, the zeros of `ζ(s − 1)` on `Re s = 3/2`; OpenAI's Riemann hypothesis for `L(E, s)` puts the poles on `Re s = 1`
(`zeros_on_lines`, `poles_on_line`).

This is the consequence John Baez draws from his first post-millennium problem, reciprocity with the Grand Riemann
hypothesis (25 December 2026), now a theorem for every elliptic curve over ℚ: for the curve's `H¹` both halves of his
problem are theorems here, reciprocity as OpenAI's modularity and the Grand Riemann hypothesis as their Riemann
hypothesis for `L(E, s)`. The rank statement of Birch and Swinnerton-Dyer then reads the rank off the zeta function of
the curve: the pole at `s = 1` has order `rank E(ℚ) + 1` (`pole_one`). One correction to the statement as Baez gives
it: there is also a simple pole at `s = 2`, at the edge of the strip of `H²`, as `s = 1` is the edge of the strip of
`H⁰` (`pole_two`).

## Artin representations, the corners, and curves without complex multiplication

Every Euler factor of an Artin representation is a product over roots of unity (`eulerFactor_rung`); in dimension two,
at an unramified prime, it is a rung on the unit circle with no photon, Ramanujan's bound at weight zero
(`artin_rung_two`). The two shapes of OpenAI's Beal proof, the square and the hexagon, are the quarter turn and the
third turn at the two corners of the modular table, with the orders 4 and 6 of the corners' stabilisers
(`corner_order`). A curve over `ℚ` whose `j` is not an integer has no complex multiplication, with no hypothesis, so
the Frey curve of coprime `A + B = C` has none as soon as an odd prime divides `ABC` (`withoutCM_of_j_not_int`,
`freyAB_withoutCM`).

## Thresholds, and one lemma for three bodies

On a minimal model every rational point of an elliptic curve has height `0` or at least `c log H(E)`, one `c` for
every curve (`canon_threshold`, Lang's bound through abc). The area of a hyperbolic triangle group is at least `π/21`,
sharp at Klein's `(2, 3, 7)` (`groupArea_ge_klein`), and the same integrality gap `1/42` gives Hurwitz's bound
`84(g − 1)` and a floor on the identity term of Selberg's formula (`degree_le_84`, `identityKernel_ge`). Another
integrality, a whole trace and a degree that is not a square, gives `4p − t² ≥ 3` for an endomorphism of prime degree
(`endo_disc_ge_three`). The supersingular Hecke step has the energy gap `(√ℓ − 1)²/(ℓ + 1)` at every prime level, the
graphs grow like `p/12`, and a gap fixed per step leaves no continuum limit with anything in it but the vacuum
(`brandt_energy_gap_every_level`, `card_ssPlaces_ge`, `brandt_excludes_continuum`), the same exclusion as for
Yang–Mills at a coupling with a uniform gap (`gap_excludes_continuum`).

One lemma serves the Brandt walk, the gravity lattice and Yang–Mills: the gap times the weight of a state off the
vacuum is at most what it loses in one step (`price_of_ratio`), and for a positive step this is the ratio itself
(`ratio_iff_price`, `uniformGap_iff_price`); with it, the Arrhenius bound on the thermal weight off the lowest state
at every prime level (`brandt_arrhenius_every_level`). The lemma transports a gap and creates none. The price at every
rung of the Riemann hypothesis is positive and at least `2 log 2 √n` (`price_at_every_rung`,
`sqrt_price_at_every_rung`; its content is the Riemann hypothesis, which is proved).

## Arithmetic

The Frey curve of `a + b = c` is the quotient of a two-sheeted universe by the same swap (`frey_is_sheet_quotient`);
at a prime dividing `abc` it collapses to a node on which `P ↦ −P` is `u ↦ u⁻¹` (`frey_switch`, `uOf_neg`); Szpiro's
inequality is the bound on how far its shtuka is from balanced (`frey_szpiro_legs`); and every cold price of OpenAI's
proofs gives one of Alpöge's (`toFlat`); that the two are one engine is claim 6, not proved.

The closing steps of the zeros, the rank, abc and Beal are stated on one object, a lattice changed at finitely many places, in one theorem (`RH.FiveProved.one_balance`). Its
change of degree is the sum of the local changes and is zero exactly when every place balances. The total price drop in OpenAI's proof for the zeros is at most minus the change
of degree of the quotient modification at `|Z|` (`erh_drop_le_degChange`, new here); the other clauses are theorems of the tree put beside it. They are not one inequality: abc and
Beal are the two sides of Szpiro's line on the Frey modification, and the zeros' bound is on another one. At many sites the product formula of OpenAI's proof for the zeros, over `ℚ`, is a bound by the
Arakelov degree of the line through the tensor (`RH.ZerosBalance.zeros_arakelov`), and multiplying by a whole number the price lost at the primes is exactly the degree lost (`scalar_balance`). The same holds over every number field `K`, with the line `𝓞_K · T`
as a lattice of `ℝ^{r₁} × ℂ^{r₂}` (`RH.ZerosBalance.Fields.zeros_arakelov_field`, `field_balance`: the loss is `log |N(a)| / [K : ℚ]`).

## The Monster

The primes that divide the order of the Monster group are exactly the primes at which the shtuka's Frobenius flip is
trivial: Ogg's theorem, proved here (`RH.OggTheorem.ogg`, `dvd_monsterOrder_iff_flipTrivial`).

## Deuring's count of curves by trace, and the Kronecker–Hurwitz relation

For every prime `p ≥ 5` and every integer `t` with `t² < 4p`, the elliptic curves `y² = x³ + Ax + B` over `𝔽_p` with trace of
Frobenius `t` number `(p − 1)/2 · H(4p − t²)` models, with `H` the Hurwitz class number; equivalently
`Σ_{E/𝔽_p, a_E = t} 1/#Aut_{𝔽_p}(E) = H(4p − t²)/2` (`RH.DeuringCount.deuringCount_proved`, `deuringCount_classes`). The tree had
this only as a kernel check at `p ≤ 19` (`RH.LefschetzTau.deuring_count`).

The proof has two halves, each now a theorem.

**The class numbers.** The Kronecker–Hurwitz relation `Σ_{t² < 4p} H(4p − t²) = 2p` holds at every prime `p ≥ 5`
(`RH.DeuringCount.khPrime`). The proof is Popa and Zagier's combinatorial one (arXiv 1604.02822): the triangles of the tree of
`PSL₂(ℤ)` tile a half-plane, and with angle weights `1, 1/2, 1/4` inside, on an edge and at a corner, every one of the `p` Hecke
cosets `(p r; 0 1)Γ` carries weight exactly one (`pzCoset`), while the coset `(1 0; 0 p)Γ` carries none. The count of all
`p² − p` models then makes Deuring's count equivalent to its upper bound (`deuringCount_iff_deuringUpper`). From the tree's
modular polynomial, `deg Φ_p(X, X) = 2p` (`natDegree_diagPoly`), Kronecker's own form of the total.

**The curves.** Each curve of trace `t` is lifted, with the endomorphism `π + n`, to characteristic 0 by the Fermat tree's Deuring
lifting, re-proved so that every lift sits at one place of `Ω`, the algebraic closure of `Frac W(𝔽̄_p)` (`main_at`, `exists_lift`).
There `Ω ≅ ℂ`, the endomorphism is multiplication by `a` on a lattice with `a² − (t + 2n)a + (n² + tn + p) = 0`
(`exists_multiplier`), and the lattice, normalised into the fundamental domain, is a reduced form of discriminant `t² − 4p`
(`exists_reducedForm`). Equal forms give lifts isomorphic compatibly with the endomorphism (`exists_liftIso`); such an
isomorphism is integral at the place, reduces, and descends to `𝔽_p` (`cls_eq_of_liftIso`). So curve classes inject into forms,
with `#Aut(form) ≤ #Aut(E)` (`formAut_le_card_aut`).

Two `p`-adic facts fix the orientation, the sign of `a − n`: Frobenius kills the invariant differential, so `a ≡ n` at the place
(`multiplierMemMaximal`, through the Vélu identity `℘(wz) = w⁻² Σ ℘(z + g) + K`); and the place over `W(𝔽̄_p)` is unique
(`valuationSubring_eq_of_dominates`, after Alpöge's theorem that a domain finite over a complete local ring is local), so at
`t = 0` the swap `√−p ↦ −√−p` keeps a lift where it is (`swapLift`).

**One weighted tiling, every weight.** With Deuring's count, every weighted sum over the curves over `𝔽_p` is a weighted
class-number sum: `Σ_E h_k(a_E, p) = (p − 1)/2 · Σ_{t² < 4p} h_k(t, p) H(4p − t²)` for every `k`, with `h_k` the trace of `Sym^k` of
Frobenius (`RH.DeuringCount.lefschetzSum_eq_classSum_proved`). Weight 0 is Kronecker–Hurwitz, `Σ H = 2p`. In weights 4 and 6,
where there are no cusp forms, the curve sums were already counted by fibre products (`RH.WeilES.lefschetzSum_two`,
`lefschetzSum_four`, `−(p − 1)`), so `Σ_t (t² − p) H(4p − t²) = −2` and `Σ_t h₄(t, p) H(4p − t²) = −2` at every prime `p ≥ 5`
(`classRelation_two_proved`, `classRelation_four_proved`): the Eichler–Selberg trace formula for `T_p` on `S₄ = S₆ = 0`. In
weight 12 the same identity is `τ`'s first floor: `TowerOne p ↔ EichlerSelberg12 p` (`towerOne_iff_eichlerSelberg_proved`),
with `S₁₂ = ℂΔ` contributing `τ(p)`. The same tiling is the amplituhedron's (in [positive geometry](positive-geometry.md)).

**Weight 12: Eichler–Selberg for `τ`.** At every prime `p`,
`τ(p) = −½ Σ_{t² < 4p} h₁₀(t, p) H(4p − t²) − ½ Σ_{dd' = p} min(d, d')¹¹` (`RH.EichlerSelberg.eichlerSelberg12`). The proof is
Popa and Zagier's elementary one (arXiv 1711.00327), on period polynomials. On the polynomials of degree at most `w`, their Hecke
element `T̃_p` carries `ker(1 + U + U²)` into `ker(1 + S)` and back (`maps_A_B`, `maps_B_A`), so its trace there is its trace on
the period space `W_w`; computed coset by coset over the same tree of `PSL₂(ℤ)` that gives Kronecker–Hurwitz, it is
`24(−Σ h_w(t, p) H(4p − t²) + p^{w+1} − 1)` (`trace_W`). In weight 12, `dim W₁₀ = 3` (`finrank_W10`): the Eisenstein polynomial
`1 − X¹⁰`, with eigenvalue `24(1 + p¹¹)` (`hk_eisP`), and the even and odd periods of `Δ`. `T̃_p` carries the period polynomial
of a periodic function to that of its Hecke transform (`heckeA_poly`), and the Eichler integral `Σ τ(n) n⁻¹¹ qⁿ` of `Δ` is a
Hecke eigenfunction with eigenvalue `τ(p)` (`gsum_eichlerΔ`). Its period polynomial comes from `Δ` on the imaginary axis
(`period_I_mul`, `period_eq_on_upper`), with the moments `∫₀^∞ Δ(it) tʲ dt` as coefficients; `Δ(it)` is real and keeps one sign
for `t > 0`, so none vanishes (`ρR_ne_zero`), and both periods are independent of the Eisenstein line (`periodDataΔ`). The trace
is then `24(1 + p¹¹ + 2τ(p))`, which is the formula. At `p = 5` the class sum is `−9662`, and `τ(5) = 4830`.

With Deuring's count this is the first floor of `τ`'s tower over the curves: `towerSum p 1 = (p − 1)(−1 − τ(p))`, the `Sym¹⁰`
Lefschetz sum over `y² = x³ + Ax + B` over `𝔽_p`, at every prime `p ≥ 5` (`RH.EichlerSelberg.towerOne`); the tree had it as a
kernel check at `p ≤ 19`. The tower identity over every `𝔽_{pⁿ}` is then equivalent to the shape of `H¹_c` alone, the
Eisenstein root and a rank-2 piece of determinant `p¹¹` (`towerLefschetz_iff_shape`).

**Every level: `τ`'s tower over every `𝔽_{pⁿ}`.** At every prime `p ≥ 5` and every `n ≥ 1`, over the models `y² = x³ + Ax + B` over
`𝔽_{pⁿ}`, `Σ h₁₀(a_{A,B}, pⁿ) = (pⁿ − 1)(−1 − γ₁ⁿ − γ₂ⁿ)` with `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹` (`RH.TowerShape.towerLefschetz`,
`towerShape`): Ihara's theorem, here from point counts and class numbers. Popa and Zagier's argument runs at every level `n`
(`RH.EichlerSelbergLevel`): Kronecker–Hurwitz `Σ_{t² < 4n} H(4n − t²) = 2σ(n) − λ(n) + [n = □]/6` and Eichler–Selberg for `τ(n)` and in
weights 4 and 6 (`classSum_zero_level`, `tau_level`, `classSum_two_level`, `classSum_four_level`), the cosets of the determinant-`n`
matrices sorted by a Hermite normal form and tiled by the same tree. The Hurwitz relation `H(p²N) + (−N/p)H(N) + pH(N/p²) = (p + 1)H(N)`
(`RH.HurwitzP2.hurwitzH_p2`, a double count of index-`p` sublattices) moves the class sums of the traces divisible by `p` two levels down,
so the combination `O^{(10)} − 2q⁴O^{(2)} − q³O^{(4)}` of the sums over the traces prime to `p` is `4q⁴ + 2q³ − 2 − 2(τ(pⁿ) − p¹¹τ(pⁿ⁻²))`
(`classIdentity`). On the curves: Deuring's upper bound for traces prime to `p` holds over every `𝔽_q` by the same lifting at the one
place (`RH.DeuringQ.deuringUpperQ`); `p ∣ a` exactly when the Hasse invariant vanishes, the supersingular models are `q − 1` times the
`d_p` supersingular `j`, and their traces have `a² ∈ {0, q, 4q}` (`RH.SupersingularQ`), where `h₁₀ = 2q⁴h₂ + q³h₄`
(`symTrace_ten_split`); counting the `q² − q` models then makes Deuring's count exact (`exact_of_mass`). With the tower, Ramanujan for
`τ` at `p` is exactly the square-root cancellation of the curve sums over the `𝔽_{pⁿ}` (`RH.TowerShape.ramanujan_iff_cancellation`), and
the Weil side of Deligne's bound needs only the `Sym¹⁰` sheaf (`ramanujan_of_sym10Sheaf`).

## Eichler's trace formula at prime level

On the class set of a maximal order in the definite quaternion algebra ramified at a prime `p ≥ 5`, for every `m ≥ 1`: `Σ_{[x]} #{γ ∈ O_x : nrd γ = m}/|O_x^×| = Σ_{s² ≤ 4m} H_p(4m − s²)` (`RH.EichlerTrace.eichler_trace_formula`, no hypothesis, 2027-01-01,
`Vendor/Whole/Jan01/EichlerTrace`, 40 files). So `Tr B(ℓ) = Σ_{s² ≤ 4ℓ} H_p(4ℓ − s²)` at every prime `ℓ` (`brandt_trace`), `Tr B(ℓ)² = Σ_{s² ≤ 4ℓ²} H_p(4ℓ² − s²) + ℓ h` for `ℓ ≠ p` (`brandt_trace_sq`), and the class number is the case `m = 1` (`card_classSet`).
The elements of norm `m` are sorted by trace, each trace by conductor, and Eichler's embedding theorem counts them over the classes. At the thesis's levels 167, 197, 263 and 349 the trace of `B₅²` is 136, 124, 178 and 200 (`trace_B5_sq_levels`).

**The roots of `E₈` fix the level of α's network** (2 January, join 990). By the formula, `6 tr B(2)² − 4h = 6E_p(4) + 8E_p(1)` at every
prime level `p ≥ 5` (`RH.E8Level.twoStep_eq_trace`). Every term of Eichler's sum is `≥ 0` and the two with `s² = 4m` are `(p − 1)/24`, so the count is
at least `7(p − 1)/6` (`twoStep_ge`), and below 207 a kernel check leaves one level (`twoStep_small`). So `6 tr B(2)² − 4h` is the number of roots of
`E₈`, 240, exactly at `p = 167` (`e8_roots_fix_the_level`), where it is the base of α's digits (`alpha_level`). It is a count and not a map from the
roots to the walks; what it shows is that the root count selects the level. `Vendor/Whole/Jan02/E8Level/`.
It is one algebra on both sides (join 992): `(−1, −167)`, whose ring `ℤ⟨ι, π⟩` of the curve `y² = x³ − x` acts on `E₈` and turns the roots
(`RH.CuspDressing.CurveOnRoots.curve_and_roots`, `turn_roots`), and whose maximal orders' network has the count 240
(`RH.E8Level.network_counts_roots`, `roots_on_both_sides`).
Over all prime levels the chapters' other two readings are not exclusive (join 1001): `tr B(5)² ≥ (p − 1)/2` and `tr B(3)² ≥ (p − 1)/3`, and
chapter 9's `tr B(5)² + 1 = 137` holds exactly at 167 and 191 (`RH.E8Level.plus_one_137_iff`), chapter 8's `tr B(3)² = 72` exactly at
167 and 179 (`trace_B3_sq_iff`). The check against the lepton levels above is right; at 191 the identity holds as well. Of the three
counts only the `E₈` one selects 167 (`readings_at_167`).
So the level of α's derivation is an output (join 1007): a prime level whose network has `6 tr B(2)² − 4h` equal to the number of roots
of `E₈` is 167, and `alpha_chain` holds on its network (`RH.E8Level.alpha_at_root_level`); the tree's `B₂(167)`, on which the chain is
read, has that level's counts `tr B(2)² = 50` and `h = 15` (`tree_has_the_levels_counts`).

## Birch and Swinnerton-Dyer over number fields (1 January, join 921)

On OpenAI's theorem, named here on this tree's own abelian varieties: for every abelian variety `A` over every number field the order of `L(A, s)` at `s = 1` is the rank of `A`, and Ш is finite (`RH.NumberFieldBSD.rank_eq_order`, `sha_finite`). Lean: [NumberFieldBSD](../../Vendor/Whole/Jan01/NumberFieldBSD/).

## Classical theorems first proved in Lean here

Mathlib at the version used here had none of these.

- Ogg's theorem on the primes of the Monster (`RH.OggTheorem.ogg`).
- A prime is a sum of two squares in one way, up to order and signs (`RH.GaussianFrobenius.two_sq_unique`); Mathlib at this
  pin has the existence only.
- Weil's theorem for an elliptic curve over `𝔽_p` in its point-count form, `#E(𝔽_{pⁿ}) = pⁿ + 1 − αⁿ − βⁿ` for every `n`
  (`RH.CurveZeta.count_eq`), and the local zeta function it gives, with no bound of Hasse's assumed
  (`RH.CurveZeta.localZeta_eq`). Mathlib at this pin has neither.
- The Kronecker–Hurwitz class number relation `Σ_{t² < 4p} H(4p − t²) = 2p` at every prime `p ≥ 5` (`RH.DeuringCount.khPrime`), and
  Deuring's count of elliptic curves over `𝔽_p` by trace (`RH.DeuringCount.deuringCount_proved`).
- The Eichler–Selberg trace formula for `τ` at every prime (`RH.EichlerSelberg.eichlerSelberg12`).
- `τ`'s tower over every `𝔽_{pⁿ}` (Ihara), Eichler–Selberg for `τ(n)` and Kronecker–Hurwitz at every `n` (`RH.TowerShape.towerLefschetz`, `RH.EichlerSelbergLevel.tau_level`, `classSum_zero_level`), and the Hurwitz class number relation at `p²` (`RH.HurwitzP2.hurwitzH_p2`).
