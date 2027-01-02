# Primes and the zeta function

What the proved Riemann hypotheses give, and the forms the statement takes here.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Zeros and the Weil form](https://latticedefect.github.io/unified-field-lean/zeros.html), [The proof as mathematics](https://latticedefect.github.io/unified-field-lean/math.html).

**On this page**

- [For the first object, every statement of the picture is a theorem](#for-the-first-object-every-statement-of-the-picture-is-a-theorem)
- [The Riemann hypothesis, zero by zero, is Ramanujan's bound at every prime](#the-riemann-hypothesis-zero-by-zero-is-ramanujans-bound-at-every-prime)
- [The Riemann hypothesis as a count, over every global field](#the-riemann-hypothesis-as-a-count-over-every-global-field)
- [Primes in arithmetic progressions with square-root error, from the tree's GRH, with one constant for every modulus](#primes-in-arithmetic-progressions-with-square-root-error-from-the-trees-grh-with-one-constant-for-every-modulus)
- [The least prime in an arithmetic progression, at the classical GRH size](#the-least-prime-in-an-arithmetic-progression-at-the-classical-grh-size)
- [The Dedekind zeta function on the line Re s = 1](#the-dedekind-zeta-function-on-the-line-re-s--1)
- [The values of zeta at the negative integers](#the-values-of-zeta-at-the-negative-integers)
- [The two families of proofs meet on the same factors](#the-two-families-of-proofs-meet-on-the-same-factors)
- [The two sets of proofs count one thing](#the-two-sets-of-proofs-count-one-thing)
- [One engine under two families of proofs](#one-engine-under-two-families-of-proofs)
- [Over the rationals every prime is its own clock, and the angles are independent of the circle](#over-the-rationals-every-prime-is-its-own-clock-and-the-angles-are-independent-of-the-circle)
- [The primes as boosts: every rational speed, and the product 2/5](#the-primes-as-boosts-every-rational-speed-and-the-product-25-1-january-join-931)
- [The zeros of ζ as eigenvalues, and Hilbert–Pólya as the question of simple zeros](#the-zeros-of-ζ-as-eigenvalues-and-hilbertpólya-as-the-question-of-simple-zeros)
- [The operator side: Berry and Keating's H = ½(xp + px)](#the-operator-side-berry-and-keatings-h--xp--px)
- [One half: the leg balanced at ∞, the critical line, and the sphere between the horizons](#one-half-the-leg-balanced-at--the-critical-line-and-the-sphere-between-the-horizons)
- [Every prime needs its own dimension](#every-prime-needs-its-own-dimension)
- [De Bruijn's flow: the pull, and no margin](#de-bruijns-flow-the-pull-and-no-margin)
- [The Weil form has a gap in every box, and the gap closes in infinite volume](#the-weil-form-has-a-gap-in-every-box-and-the-gap-closes-in-infinite-volume)
- [The primon gas right of the line: deep RH for ζ](#the-primon-gas-right-of-the-line-deep-rh-for-ζ)
- [Twin primes among polynomials over a finite field](#twin-primes-among-polynomials-over-a-finite-field)
- [Classical theorems first proved in Lean here](#classical-theorems-first-proved-in-lean-here)

## For the first object, every statement of the picture is a theorem

On 25 December the tree held 86 theorems of the form "the Riemann hypothesis holds exactly when `X`", written from
October to December, with `X` a statement about holes, light cones, lattices, heat or the gauge kernel. With the root
proved each `X` is a theorem; a check of all 86 against the tree found six not yet stated, and they are now
(`RH.RootFill`, `RH.TieOutFill`, `Vendor.Whole.Dec25.PictureJoins.TieOutRest`). Read by the four hubs, at every
nontrivial zero `ρ` of `ζ`: its Hecke eigenvalue `p^ρ + p^{1−ρ}` is real and within Ramanujan's bound at every scale
`p > 1` (`RH.RootFill.KerrOfRH.zeros_confined`); its boost `(Re ρ − ½) log x` is zero and its flow `t ↦ e^{(ρ−½)t}` is
periodic, a clock (`RH.TieOutFill.PrimeLayer.boosts`, `RH.TieOutFill.ModeClock.zeros_clocks`); on the table its
Casimir `ρ(1 − ρ)` is real and at least `¼`, the eigenvalue `¼ + γ²` of the Laplacian, and the resonances of the table
lie on `Re s = ¼`, that is `Re 2s = ½`, the inner horizon of the hole of rung 4
(`RH.TieOutFill.Paths.Casimir.rh_iff_casimir_floor`, `RH.TieOutFill.SelbergHalf.zeros_time_reversal`,
`RH.TieOutFill.Paths.Scattering.rh_iff_resonances_quarter`,
`RH.TieOutFill.KerrComplexTime.rh_iff_resonances_inner_horizon`); and the inversion `ρ ↦ 1 − ρ` is complex conjugation
on it, so every zero is counted on the line (`RH.TieOutFill.Counting.D.rh_iff_count`).

On the gauge side Weil's kernel is a positive kernel in the sense of OpenAI's Yang–Mills proof, with a Hilbert space
above level `7/2` (`RH.TieOutFill.YMPositivity.weilKernel_nnKernel`, `gram_gt_seven_halves`), and the area transform
of the Yang–Mills torus vanishes in its strip only on `Re s = ¼` (`RH.TieOutFill.YangMillsTheta.ymTorus`). The
classical forms hold with it: Mertens's sums are `O(x^{½+ε})`, `Ξ` is a locally uniform limit of entire functions with
only real zeros, and every Jensen polynomial of `Ξ` is hyperbolic, which with its converse is Pólya's criterion in
both directions (`RH.PrimeErrors.mertensSqrt`, `RH.TieOutFill.ConnectLeeYang.rh_iff_realRooted_approximants`,
`RH.JensenHyperbolic.jensen_hyperbolic`, `riemannHypothesis_iff_jensen_hyperbolic`). These are the statements that are
open one object up.

Ramanujan's bound and the zeros on the line for a wave are the same sentences with the wave's Satake exponents in
place of the zeros; for the icosian operator at 3 they hold at the levels 31, 41 and 61, at every layer of its tower
(`RH.IcosianStitch.icosian_layer_pairWithin`, `ramanujan_level31`).

## The Riemann hypothesis, zero by zero, is Ramanujan's bound at every prime

The Hecke step at `q` multiplies a window's transform at a zero `ρ` by `q^ρ + q^{1−ρ}`; the Riemann hypothesis holds
exactly when every zero is within Ramanujan's bound at every prime (`rh_iff_pairsWithin`), the bound at one prime on
windows already gives it (`riemannHypothesis_of_ramanujanAt`), while the bound at one prime does not by itself put a
point on the line (`exists_offLine_pairWithin`). So every zero is within the bound, and on Weil's form the Hecke step
at `p` multiplies by at most `4p` and the dilation by any `t` by at most 4 (`RH.RootFill.KerrOfRH.pairs_within`,
`RH.RootFill.HeatRamanujan.ramanujanBound`, `RH.RootFill.OneSided.dilationRamanujan`).

## The Riemann hypothesis as a count, over every global field

For every curve over every finite field the Frobenius eigenvalues are on the light cone `|α| = √q`
(`RH.FFAllCurves.lightCone`), and over a function field von Koch's bound on the least common multiple of the divisors
of degree at most `n` holds exactly when they are (`lcmBound_iff_lightCone`). Over a number field the same bound on
the least common multiple of the ideals of norm at most `x` keeps the Dedekind zeta function free of zeros right of
`½` (`ne_zero_of_lcmBoundK`), and over ℚ it is the Riemann hypothesis (`lcmBound_iff_psiBound`,
`riemannHypothesis_of_psi_sub_le`). Von Koch's converse is proved from OpenAI's explicit formula, so the bounds hold:
over ℚ (`RH.RankCircuitsRH.psiBound`, `lcmBound`, `pnt_effective`) and over every number field, Galois or not:
`|ψ_K(x) − x| ≤ C √x log² x` and the same for `log N(lcm of the ideals of norm ≤ x)` (`RH.NFExplicit.psiBoundK_all`,
`lcmBoundK_all`; the Galois case first, from OpenAI's Chebotarev machinery, as `psiBoundK_galois`).

For every `K` the proof is the explicit formula of the *Riesz mean* `ψ₁(y) = Σ_{n ≤ y} Λ_K(n)(y − n)`, whose Perron
integral converges absolutely (`riesz_perron`), so no truncated Perron formula is needed: on the rectangle
`[¼, 2] × [−T, T]` at a good height `T ≈ y³`, `ψ₁(x + h) − ψ₁(x)` is `((x + h)² − x²)/2` minus one term
`m_ρ ∫_x^{x+h} u^ρ du / ρ` per zero, and ERH (`IsContinuation.zero_re`) with the zero density (`zero_density`:
`#{ρ : |γ − t| ≤ 1} ≤ C log(|t| + 2)`, Jensen's count at `2 + it` from Alpöge's polynomial growth) bounds them by
`h √y log² y` (`riesz_error`). Since `ψ_K` increases, `h ψ_K(x) ≤ ψ₁(x + h) − ψ₁(x) ≤ h ψ_K(x + h)`, and `h = √x`
squeezes `ψ_K(x)` to `x + O(√x log² x)` (`Vendor/Whole/Dec26/NFExplicit`).

Tested on three fields (`VonKochTests`): at `ℚ` it is von Koch's bound and gives Mathlib's `RiemannHypothesis` back
through von Koch's converse (`riemannHypothesis_of_numberFields`); `ℚ(i)` minus `ℚ` is the prime race mod 4,
`|Σ_{n ≤ x} Λ(n) χ₄(n)| ≤ C √x log² x` (`prime_race_four`); and `ℚ(∛2)`, proved not Galois (`not_isGalois_cbrt2`), is
covered (`psiBoundK_cbrt2`).

## Mills' theorem, and the Riemann hypotheses as Formal Conjectures states them

There is a real `A > 1` with `⌊A^{3^n}⌋` prime for every `n ≥ 1`, and a least such `A`, Mills' constant
(`RH.FormalConjectures.mills_exists`, `mills_exists_least`). The input is the prime number theorem with square-root error, which the tree
has from the Riemann hypothesis (`RH.PrimeErrors.theta_sharp`): it puts a prime between any two large consecutive cubes
(`exists_prime_between_cubes`), and Mills' nested intervals do the rest. The value `1.3063778838…` is not proved here.

Formal Conjectures' Riemann hypothesis and its GRH for primitive Dirichlet characters, every non-trivial zero on the line at every `s`, hold as
stated there (`riemannHypothesis`, `generalized_riemann_hypothesis`); so do its weak Birch and Swinnerton-Dyer over `ℚ` (`weakBSD`, OpenAI's proof of
that very declaration) and Hooley's hypothesis for every `a` (`hooleyHypothesis`), the input of Hooley's conditional proof of Artin's primitive root
conjecture.

Li's criterion and Weil's positivity criterion hold as Formal Conjectures states them, both sides (`li_criterion`, `weil_positivity_criterion`).
Li's numbers, summed over the zeros with positive imaginary part without multiplicity, are positive for every `n > 0`: on the line each term is
`|1 − (1 − 1/ρ)ⁿ|²`, at most `n²/|ρ|²`, and Hardy's zero above height `n` makes one of them nonzero. Weil's sum for `g ⋆ g(−·)`, with `g` smooth,
compactly supported and both pole moments zero, is minus the tree's Weil form of `g` shifted into `[0, L]`, which the Riemann hypothesis makes
nonnegative; matching the archimedean parts is the identity `log 4π + γ + k(0) + ∫₀^∞ w(x)(1 − e^{−x/2}) dx = 0`, which comes down to
`ψ(½) = −γ − 2 log 2`.

The tree's three Weil functionals are one: Connes's Weil distribution of a convolution square equals the Levinson door's
stationary form for every smooth function of compact support, of either parity (`phi_autocorr_eq_weilS`, through Wiener–Khinchin
for functions of no parity, `cosTransform_autocorr_bump`), and Formal Conjectures' sum is its negative (`fc_sum_eq_neg_phi`), so their
criterion also follows from Prove2me's sealed Connes criterion (`weil_positivity_criterion_rhs_of_connes`). Formal Conjectures' Li
number is at most the tree's Keiper–Li coefficient, which counts multiplicity (`lambda_le_liCoeff`).

Both criteria are also doors in Formal Conjectures' form, with neither direction using the proof of RH
(`weil_positivity_criterion_door`, `li_criterion_door`). Their Weil test condition is, on even windows, the thesis's
`poleMoment g = 0`, so their right side is photon-free positivity; their Li numbers are the Keiper–Li coefficients of the zeros of
`ξ` counted once, which carry the same door because `ζ` has no real zero in `(0, 1)`.

## Primes in arithmetic progressions with square-root error, from the tree's GRH, with one constant for every modulus

There is one `C` such that for every modulus `Q`, every unit `a` mod `Q` and every `x ≥ 16`,
`|ψ(x; Q, a) − x/φ(Q)| ≤ C (1 + log(Q + 1))² √x log² x`, `ψ(x; Q, a) = Σ_{n ≤ x, n ≡ a} Λ(n)`
(`RH.PrimesInAP.psiAP_bound_uniform`, `Vendor/Whole/Dec26/PrimesInAP`). The modulus enters in three places only: in
the size of `L(s, χ)` on Jensen's growth disc (`‖L‖ ≤ ‖s‖Q/Re s`), so the zeros near height `t` number at most
`C log((Q + 1)(|t| + 2))`; in the primes dividing `Q`, at most `2 log(Q + 1)` of them since `2^{ω(Q)} ≤ Q`; and in the
`φ(Q)` characters, which cancel the `1/φ(Q)` of orthogonality. The lower bound `|L(3/2 + it, χ)| ≥ m` holds with one
`m` for every `χ` of every modulus. The same Riesz route, one character at a time: for `χ ≠ 1` the Riesz difference of
`Σ χ(n)Λ(n)(y − n)` is bounded on the rectangle (`riesz_error_chi`); the zeros are on the line by the tree's GRH in
the strip (`dirichletCriticalLine`), and Jensen's disc sits at `3/2 + it` so that it never leaves `Re s > 0`, where
partial summation bounds `L(s, χ)`. The trivial character is von Koch over ℚ less the prime powers dividing a power of
`Q`; orthogonality (`residueClass_apply`) assembles the progression, and since `ψ(x; Q, a)` increases the squeeze
closes it. A single `ψ(x, χ)` does not increase, so the squeeze works only on the whole progression. Dedekind zeta
functions alone could not have done this: they see a prime's Frobenius only up to `a ↦ a^k`, so they isolate `a mod Q`
only when `a² ≡ 1`.

## The least prime in an arithmetic progression, at the classical GRH size

There is one `K` such that every progression `a mod Q`, `a` a unit, holds a prime `p ≤ K (φ(Q)(1 + log(Q + 1)))²`
(`RH.PrimesInAP.least_prime_AP_sharp`, `Vendor/Whole/Dec26/PrimesInAP/LeastPrimeSharp.lean`): the classical bound
`(φ(Q) log Q)²` under GRH. The Riesz mean `ψ₁(y; Q, a) = Σ_{n ≤ y, n ≡ a} Λ(n)(y − n)` is used as it stands. Its zeros
carry `1/(ρ(ρ + 1))`, and `Σ 1/|ρ|²` converges, at most `C (1 + log(Q + 1))` at every height (`recip_sq_bound`), so
`|ψ₁(y, χ)| ≤ C ((1 + log(Q + 1)) y^{3/2} + (1 + log(Q + 1))²)` for `χ ≠ 1` (`riesz_mean_chi`). The trivial character
gives `ψ₁(y) ≥ (3/8) y² − C₀ y^{3/2} log² y`, with no `φ(Q)` in front of its error; with no prime `p ≤ y` in the
class, the progression's Riesz mean is only its prime squares, cubes, …, at most `2 y^{3/2} log y` (Mathlib's
`Chebyshev.psi_sub_theta_le`). Orthogonality sets these against each other, and at `y = (k φ(Q)(1 + log(Q + 1)))²`
they cannot all hold. The first version, `least_prime_AP` (`p ≤ K Q² (1 + log(Q + 1))⁸`, `LeastPrime.lean`), went
through the squeeze, which differences the Riesz mean and so sums `1/|ρ|`, about `log² T`; that cost six logarithms.
Mathlib's Dirichlet theorem gives a prime in each progression with no bound; unconditionally the best known is
Linnik's `p ≪ Q⁵`.

## The primes in a four-dimensional shadow

The golden fold sends `E₈` one to one onto points of four-dimensional space, the icosian ring, and each point has a whole number, made of its length and its conjugate's (`RH.LightVortex.weigh_eq`). `240 σ₃(n)` points have the number `2n` (`shadow_shell`), so `n ≥ 2` is prime exactly if `240(n³ + 1)` do (`prime_iff_shell`). The sum of the powers of these numbers is `240 · 2^(−s) ζ(s) ζ(s − 3)` (`shadow_zeta`), Euler's product twice (`shadow_euler`), and by the Riemann hypothesis the zeros of the shadow's heat in the strip lie on `Re s = 1` and `Re s = 7`, with `s = 2` left out (`shadow_zeros`). In real time: each vector of `E₈` is one ray of light of `E₈ ⊕ U`, the sum of their energies to `−s` is `240 ζ(s) ζ(s − 3)` (`light_zeta`), and in space-time of `3 + 1` dimensions their shadows are massive, all go one way in time, and count the primes in the same way (`shadows_count_primes`). No hypothesis; [Shadow](../../Vendor/Whole/Jan01/LightVortex/Shadow.lean), join 826.

## The Dedekind zeta function on the line `Re s = 1`

Every entire continuation of `(s − 1)ζ_K` is nonzero on `Re s ≥ 1` (`ne_zero_of_one_le_re`), which with OpenAI's
theorem in the strip gives Alpöge's statement of the extended Riemann hypothesis (`alpoge_erh`).

## The values of zeta at the negative integers

For every even `k ≥ 2`, `ζ(1 − k)` is the reciprocal of an integer exactly when there is no cusp form of weight `k`,
which is `k = 2, 4, 6, 8, 10, 14` (`riemannZeta_inv_int_iff_no_cuspForm`); from weight 12 on the numerators, 691,
3617, 43867, …, are the primes that divide the gaps of the lattices.

## The two families of proofs meet on the same factors

OpenAI's Artin `L`-functions over `ℚ(ζ_N)` are Dirichlet's, and every Artin Euler factor of OpenAI's is one of
Alpöge's, so a nontrivial irreducible Artin `L`-function is entire with its zeros on the line in both languages at
once (`artinEulerFactor_galRep`, `artinL_entire_zeros_on_line`). Weil's positivity holds at every level for `ℚ(i)`,
`ℚ(√−3)` and `ℚ(√5)` (`pfLevelK`, `pfLevelE`, `pfLevelG`). The Hecke layers of the two are one: OpenAI's Hecke
characters trivial at infinity are grh-compact's algebraic Hecke characters of infinity type 0, with the same Euler
factors; OpenAI's Hecke statement over ℚ is the generalised Riemann hypothesis for Dirichlet characters; OpenAI's `ξ`
of a Galois field is the completed Dedekind zeta function; and the strip zeros of `L(s, χ₋₄)` are on the line from
each proof separately (`algHeckeCharEquiv`, `hasHeckeEulerFactors_iff`,
`heckeCriticalStripRat_iff_dirichletCriticalLine`, `RH.RankCircuitsRH.xi_eq_dedekindZeta`, `grhChi4`,
`grhChi4_openai`).

## The two sets of proofs count one thing

On `ℚ(ζ_N)`, OpenAI's weight of the primes whose Frobenius is a given element is Alpöge's sum over the Dirichlet
characters (`primeWeight_eq_charSums`, `gm_cyc_eq`). A divisibility `p^m ∣ Z` of Alpöge's proof is a drop of at least
`m log p` in OpenAI's price of `Z` at one site; at many sites the smallest exponent survives, less a term for their
number (`price_drop`, `manySite_drop`), and the code chain from one bit to the Hamming code is a pure tensor in that
price geometry (`code_eq_tpow`). A bound `C·R^s` on the power sums, with any `C`, puts every eigenvalue that occurs in
the disc of radius `R` (`pole_argument`); the same argument serves function fields and number fields
(`pole_argument_exponent`, `windowed_pole`).

## One engine under two families of proofs

OpenAI's proofs and Alpöge's run on the same object, a price on tensors placed at points of the plane, and the two
prices charge the same width (`RH.PictureJoins.width_eq_w844658`). More on this below.

## Over the rationals every prime is its own clock, and the angles are independent of the circle

Over a finite field every norm is a power of one `q`; over `ℚ` no finite set of lengths carries the logarithms of the
primes (`no_finite_frobenius`), and `iπ` with the logarithms of the primes is linearly independent over `ℚ`
(`pi_I_log_primes_linearIndependent`). The rapidity of the rung of a prime is `½ log p` (`touch_prime`), and at the
golden rung it is the regulator of `ℚ(√5)` (`golden_touch_eq_regulator`). The Hecke angles at distinct primes are
linearly independent over `ℚ` together with `π`, whenever Ramanujan's bound holds and `p^m ∤ t²` at each
(`heckeAngles_linearIndependent`, and for `Δ`, `deltaAngles_linearIndependent_of`): the boosts of different primes and
the rotations inside them share no period.

## The primes as boosts: every rational speed, and the product `2/5` (1 January, join 931)

Give a positive number `n` the speed `(n − 1)/(n + 1)` of light, the tree's `velocity n 1`. To multiply numbers is then to add speeds by Einstein's rule, and every rational speed below
that of light is one combination of prime boosts (`RH.PrimeSpeeds.rational_speed`). At the squares, where the time dilation is rational too (`rational_dilation_iff`), the primes `2, 3, 5, 7` have
the speeds `3/5, 4/5, 12/13, 24/25`, and the speeds of all the primes multiply to `ζ(4)/ζ(2)² = 2/5` (`prime_speeds`), the box purity of the primon gas at `σ = 1`. In `ℚ(√5)` there is one more boost, the
unit `φ`: every speed there is one combination of `φ` and the primes of `ℤ[φ]` (`Golden.golden_speed`). These are classical facts, unique factorisation and Euler's product, read on one function.

The ratio was in the derivation chain as a flow through a crystal: six channels forward and one back, `5/7` (19 January 2026), the speed of 6 (`RH.PrimeSpeeds.Crystal.crystal_flow`, join 945). It is what goes forward less what comes back. A walk with `q + 1` neighbours, one of them the way
back, and no closed loop has the speed `(q − 1)/(q + 1)` (`walk_speed`). On the crystal itself, with twelve neighbours and closed loops, the walk comes to rest (`crystal_stops`). What the crystal shares with the network of the prime 11 is the number of neighbours, and nothing more is proved.

The chain's split of six forward and one back is not in the crystal. Along every axis as many of the twelve neighbours lie ahead as behind, because `s` and `−s` are both neighbours (`RH.PrimeSpeeds.Diode.no_diode`, join 966); along the time axis `[111]` it is three ahead, a hexagon of six across, three behind (`time_axis`, `across_hexagon`). Six to one is forced on a network of seven neighbours with
no closed loop, where the seventh is the way back and the walk goes out at `5/7` (`six_one_on_a_tree`). A diode in the crystal needs something that tells `s` from `−s`, such as the chain's spin along `[111]`, which is not derived.
A spin cannot be that thing: it is unchanged when every step is turned round (`RH.PrimeSpeeds.Diode.spin_even`, join 969), so any rule that keeps it has no drift (`no_drift`), and a spinning hole is the same at both poles (`kerr_up_down`). A push along the axis does drift (`push_drifts`), and the chain's six to one is the push whose Doppler factor across
one step is six, with the net flow `5/7 = spd 6` (`six_one_push`, `push_is_boost`). What pushes along `[111]`, and why by six, is open.
Of the chain's three symmetries, cubic, hexagonal and pentagonal, only the pentagon lacks `s ↦ −s`. In the Taylor expansion of a hop over the `n`-fold star the terms below the order `n` are a circle's (`RH.PrimeSpeeds.Star.even_circle`, join 974), an even star has no odd term at any order (`odd_vanish`), and the pentagon's first odd term is at the fifth order,
`(5/16) cos 5θ` (`pentagon`), with three steps ahead of a vertex and two behind (`pentagon_sides`). The symmetry that cannot tile space is the one that can give a direction.

That walk is Hecke's operator. `T_p/(p + 1)`, one step to a cover chosen at random, moves the means over the Hecke spheres exactly as the walk moves its distance (`RH.PrimeSpeeds.Network.hecke_walk`, join 952), so it goes out at the speed `v = (p − 1)/(p + 1)` (`hecke_speed`), as the plain walk does on
every tree with `p + 1` neighbours (`tree_speed`). Ramanujan's bound `|λ| ≤ 2√p` says that a step leaves of a wave at most the share `√(1 − v²)` (`ramanujan_iff_dilation`). This is a reading of the bound and not a proof of it.

The `2/5` is a count. Under the weight `n^(−s)` a prime `p` divides a number an even number of times more often than an odd number, by the speed of `p^s` (`RH.PrimeSpeeds.Parity.one_prime`, join 956), and over all the primes the speeds multiply to the share of the numbers with an even number of prime factors less that with an odd one
(`speeds_are_parity`). At `1/n²` the shares are `7/10` and `3/10` (`seven_tenths`). As `s → 1`, at the pole of `ζ`, they balance (`balance`). This is Liouville's function, classical; the share up to `N` without a weight is not here.

Without the weight even is not ahead. Up to `N` the even less the odd, `Σ_{n ≤ N} λ(n)`, is the Mertens sums at `N` over the squares (`RH.PrimeSpeeds.Count.L_eq`, join 961), so the tree's Mertens bound gives `|Σ_{n ≤ N} λ(n)| ≤ C N^(½+ε)` for every `ε > 0` (`count_sqrt`), and half the whole numbers have an even number of prime factors (`half`).
The weighted lead is the product of the primes' speeds; the unweighted one is at most the square root of the Riemann hypothesis. Landau's theorem, classical; new in the tree is the proof from `mertensSqrt`.
The same product is a ratio of the Grassmannian's levels. Over a finite set `S` of primes the traces of `p ↦ p^{−s}` on the levels `Gr(k, S)` split into even `k` and odd `k`, and `∏_{p ∈ S} spd(p^s) = (E − O)/(E + O)`, the speed of `E/O` (`RH.PrimeSpeeds.Levels.speeds_levels`, join 999); at `s = 2` it tends to `2/5` as `S` grows
(`levels_two_fifths`). Among the whole numbers the prime factors are counted with repetition, in the levels without.

## The zeros of `ζ` as eigenvalues, and Hilbert–Pólya as the question of simple zeros

Laugesen's scalar operator (arXiv:2612.37040) is momentum dressed by Pólya's kernel, `T = Φ ∘ (−i d/dt) ∘ Φ⁻¹`; on the
hyperplane `∫ w = 0` it has an eigenfunction at `z` exactly when `Ξ(z) = 0`, by Riemann's Fourier formula, and with
the tree's Riemann hypothesis every eigenvalue is real (`RH.ZetaDirac.exists_eigenfunction_iff`, `spectrum_real`). A
Jordan chain exists at a zero exactly when `Ξ′` vanishes there, and `Ξ′ = ρ(ρ − 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`, so a Jordan
block is `ζ′(ρ) = 0` (`exists_chain_iff`, `deriv_xiLine_zOf`, `simple_iff_no_chain`). Any Hermitian form, positive or
indefinite, that makes `T` symmetric with no neutral eigenvector forces every zero real and simple (`real_and_simple`,
`hilbertPolya`), so for this operator the Hilbert–Pólya question is the arithmetic one of `ζ′(ρ) ≠ 0`; with the count
of distinct zeros on the line, for every `ε > 0` at least a proportion `1/3 − ε` of the zeros with height in
`(T, 2T]`, for large `T`, are eigenvalues with no Jordan chain (`third_chainFree`).

Laugesen's Dirac operator is self-adjoint for the indefinite form `[Y, Z]_J = ⟪J Y, Z⟫`, `J Y(x) = (v(−x), u(−x))`,
and his eigenfunction `u = √F e^{iλx}`, `v = (i/u) ∫_{−∞}^x u²` has `[Y_λ, Y_λ]_J = −Ξ′(λ)` at every real zero
(`krein_eq`; one integration by parts, `integral_WD`). On the tree's Riemann hypothesis that is
`−ρ(ρ − 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`, zero exactly at a multiple zero (`krein_at_zero`, `krein_eq_zero_iff`): the Krein
norm of the eigenfunction, the integral that decides a Jordan chain, and the order of the zero are one number, so his
own form is of the kind `real_and_simple` needs exactly when the zeros are simple. His selection of eigenvalues by
square integrability is a theorem: the log-concavity of Pólya's kernel (`phi_logConcave`) gives `∫_x^∞ F ≤ F(x)/(2κ)`,
so `|W| ≲ F` and `v ∈ L²` at every real zero (`tailF_le`, `memLp_vD`, `eigenfunction_memL2`), and for real `λ`,
`v_λ ∈ L²` exactly when `Ξ(λ) = 0` (`memLp_vD_iff`).

On the eigenfunctions the form is diagonal: at distinct real zeros the pairing is `(Ξ(c) − conj Ξ(c))/(λ − μ)` with
`c = (λ + μ)/2`, zero because `Ξ` is real on the line (`kreinPair_eq_zero`, `kreinForm_span`). The diagonal `−Ξ′(γ)`
is positive at the first zero and changes sign at each next simple zero (`krein_first_pos`, `krein_signs_alternate`),
so the sign that makes it positive is the parity of the zero count, Bender's `C` for this operator, and `[C Y, Z]_J`
is a positive metric `∑ |a_γ|² |Ξ′(γ)|` on every finite span of simple zeros (`hpForm_span_pos`): the Hilbert–Pólya
metric for Laugesen's operator is his own form times the parity of `N`. His eigenfunction solves his equation,
`−i(u′ + qu) = λu` and `u + i(v′ − qv) = λv` with `q = −F′/(2F)`, `F′` from Hardy's continuation of Pólya's kernel
(`dirac_first`, `dirac_second`), and `D` is symmetric for that metric on every finite span (`dirac_span`,
`hpForm_dirac_symm`): on any finite piece of the spectrum where the zeros are simple, Laugesen's operator is a
Hilbert–Pólya operator.

The passage to all zeros at once cannot stay in `L²`: every eigenfunction has `∫ |u_γ|² = Ξ(0)` while its weight
`|Ξ′(γ)| → 0` along Hardy's zeros (Riemann–Lebesgue for `sΦ(s)`), so no `c > 0` has `c ‖Y_γ‖² ≤ B(Y_γ, Y_γ)`
(`integral_norm_hD_sq`, `tendsto_deriv_xiLine_atTop`, `hpMetric_not_bounded_below`): the Hilbert–Pólya space is a
weighted `ℓ²` over the zeros with decaying weights, Laugesen's non-normality in his own metric. The weights vanish
exponentially, at every rate below `π/4`: Hardy's contour shift of Pólya's kernel to the line `Im w = ±y` gives
`|Ξ(z)| ≤ C e^{−y|Re z|}` on the strip `|Im z| ≤ ½`, and Cauchy's estimate gives `|Ξ′(t)| ≤ C e^{−y|t|}`
(`integral_shift`, `norm_xiLine_le`, `norm_deriv_xiLine_le`, `krein_weight_le`): the half-width `π/4` of the strip
where the kernel is analytic is the rate.

Exactly, the weight is `|Ξ′(γ)| = (γ² + ¼)/2 · |Γℝ(½ + iγ)| · |ζ′(½ + iγ)|` (`krein_weight_eq`), with
`|Γℝ(½ + iγ)| |Γℝ(3/2 + iγ)| = √2/√cosh(πγ)` exactly (`norm_Gammaℝ_mul`) and, from Zeta23's Stirling for the digamma
function on vertical lines, `|Γℝ(½ + iγ)|² = √(2π)/√(cosh(πγ)|γ|/2) · e^{θ}`, `|θ| ≤ 12/γ²` (`logratio`,
`log_norm_Gammaℝ_sq`): so the archimedean factor is `≈ |γ|^{7/4} e^{−π|γ|/4}`, the rate `π/4` is attained, and
normalised by it the metric is `∑ |b_γ|² |ζ′(ρ_γ)|` (`hpForm_span_arith`, `hpForm_span_zeta`): only the arithmetic
factor is left.

The tree has no bound or moment of `|ζ′(ρ)|` as such (Zeta23's Theorems B and C are stated, not ported; `mertensSqrt`
and `InvZeta` come through a zero-free region with no `1/ζ′(ρ)`), so two joins are built from its pieces: on RH at
least `(1/3 − 2ε) N(T, 2T)` zeros of each window have `ζ′ ≠ 0` and the normalised metric is positive definite on their
span (`third_positive_onRH`, from `Zeta23.thmA0`), and `|ζ′(½ + iγ)| ≤ K_δ e^{δ|γ|}` for every `δ > 0`
(`norm_zeta_deriv_subexp`): the archimedean factor carries the whole exponential rate, and nothing exponential is left
in the arithmetic weights. Those weights are the residues of Mertens' integrand `x^s/(sζ(s))`: `x^ρ/(ρ ζ′(ρ))` at a
simple zero and `1/ζ(0) = −2` at `0` (`residue_rho`, `residue_zero`), and on every rectangle `−2 < a < 0 < b` OpenAI's
residue theorem gives `(1/2πi) ∮ x^s/(sζ(s)) ds = ∑_ρ x^ρ/(ρ ζ′(ρ)) − 2` (`rect_explicit`; the full formula for `M(x)`
needs Perron's formula for `1/ζ` and small horizontal edges, the hypotheses of `explicit_formula_of_limits`, supplied
below).

Read backwards through the tree's `1/ζ(s) = s ∫₁^∞ M(t) t^{−s−1} dt`, the size of `M` bounds them: `|M(x)| ≤ A√x`
makes every zero on the line simple with `1/|ρ ζ′(ρ)| ≤ A` (`inv_norm_rho_deriv_le`) and bounds the normalised metric
below by `∑ |b_γ|²/(A|ρ_γ|)` (`hpForm_lower_of_weakMertens`). So no zero's wave `√x · x^{iγ}/(ρ ζ′(ρ))` is cancelled
by the others: `|M(x)| > A√x` for arbitrarily large `x` for every `A < 1/|ρ ζ′(ρ)|` (`mertens_omega_of_zero`), and
with Hardy's zeros that holds with no hypothesis, `M(x)` is not `o(√x)` (`mertens_not_littleO`,
`MertensResidue.lean`). The Möbius function is the operator's spectral signal: its size at `√x` is the size of the
Krein weights. With the Riesz mean the formula itself follows. The tree's Perron formula for `M(N)` already converges
absolutely (`RH.PrimeErrors.mertens_perron`, the first Riesz mean at `N + 1` minus at `N`), so no truncated Perron is
needed.

On RH every window `[j, j + 1]` holds a height `T` with `|1/ζ(σ + iT)| ≤ C_ε T^ε` for `½ ≤ σ ≤ 2`
(`inv_zeta_good_heights`, Titchmarsh 14.16): InvZeta's `T^ε` at `½ + δ`, carried down the height `T` by Zeta23's
partial fraction for `ζ′/ζ` (`zeta_horizontal_exp`), where each zero costs `½ log(1 + δ²/(T − γ)²)`, whose integral
over `T` is at most `2(2 + π)δ`, so a height of average cost exists. The functional equation carries the bound left of
the line (`inv_zeta_reflect`, from `|Γ(u + iτ)| ≥ Γ(u)|Γ(½ + iτ)|/√π` by Euler's product). On the rectangles
`[−½, 2] × [−T, T]` OpenAI's residue theorem gives the residues, and at those heights the edges converge. If every
zero is simple, for every `N ≥ 1` `M(N) = lim_j ∑_{|γ| < T_j} (∫_N^{N+1} x^ρ dx)/(ρ ζ′(ρ)) − 2 + L(N)`, with `L(N)`
the integral on `Re s = −½` (`mertens_explicit`, in `GoodHeights.lean` and `MertensExplicit.lean`; simplicity,
`AllZerosSimple`, is the one hypothesis). The sharp cutoff follows too.

The truncated Perron formula holds with no hypothesis: `|(1/2π) ∫_{−T}^{T} x^s/(s ζ(s)) dt − M(x)| ≤ K/T` on
`Re s = b > 1` for non-integer `x > 1` (`norm_perronInvZeta_sub_le`). Each term is
`|(1/2πi) ∫ y^s/s ds − [y > 1]| ≤ y^b/(πT|log y|)` by two rectangles (`perron_one_term`), and `|log(x/n)|` stays away
from `0` because `x` is not an integer. The left edge of `x^s/(s ζ(s))` at `Re s = −½` converges because
`Γ(3/2 + iτ) = (½ + iτ)Γ(½ + iτ)` gains a factor `|t|` (`inv_zeta_left_line_decay`), and the good heights kill the
horizontal edges. So `explicit_formula_of_limits` closes: if every zero is simple,
`M(x) = lim_j ∑_{|γ| < T_j} x^ρ/(ρ ζ′(ρ)) − 2 + L(x)` for every non-integer `x > 1` (`mertens_explicit_sharp`,
`PerronSharp.lean`).

## The operator side: Berry and Keating's `H = ½(xp + px)`

`H` generates the dilation flow, the Mellin transform diagonalises it with the multiplier `e^{x(½ − s)}`, and that
multiplier is unitary for every `x` exactly on the line `Re s = ½` (`hasDerivAt_dilate`, `mellin_dilate`,
`eigen_unitary_iff`). If a self-adjoint operator, bounded or not, has every zero as an eigenvalue in that
normalisation, the Riemann hypothesis follows (`riemannHypothesis_of_berryKeating`). The quadratic form of
Heisenberg's `ln|x| + ln|p|` on the Gaussian ground state is the archimedean kernel of Weil's form averaged over the
state's spectrum, and the overlap of the state with its dilate by `x`, which is `1/√cosh x`, is the cosine transform
of `|𝓜ξ(½ + it)|²` (`heis_xi`, `throat_spectral`). The Jacobi matrix of that spectral measure, `b_n = √(n(n − ½))`, cut at
`N`, has ground coefficient `⟨e₀, e^{iuJ_N} e₀⟩ → 1/√cosh u = (√2/(4π√π)) ∫ |Γ(¼ + it/2)|² cos(ut) dt`
(`RH.JacobiThroat.jacobi_throat`, `jacobi_throat_gamma`): the cut evolution stays within `|u|(N + 1) tanh(|u|)^{N+1}` of the
`su(1,1)` coherent state `c_m i^m tanh^m u/√cosh u` (`norm_evolution_sub_le`). Under the flip `u ↦ 1/u` the periodised state returns to itself up
to the photon, `1/(2u) − ½` (`packet_flip`). Hardy's theorem, that infinitely many zeros lie on the line, is proved
through Pólya's kernel (`RH.Hardy.hardy_zeta`).

## One half: the leg balanced at `∞`, the critical line, and the sphere between the horizons

Give the form at `∞` of a leg of index `N` the scale `|N^{−s}|²` of the Dirichlet weight. BSD's common quotient, the
Čerednik–Drinfeld shift and Beal's flags are each balanced with `∞` as a leg exactly when `Re s = ½`
(`RH.HalfBalance.quot_balanced_iff`, `cd_balanced_iff`, `flags_balanced_iff`); with the covers' weight `N^{−u}/√N`,
exactly when `Re u = 0` (`cover_balanced_iff`). At the radius `r = 1/(2|N^{−s}|)` of the Euler variable the mirror
`s ↦ 1 − s` is the inversion `r ↦ a²/r` of the vacuum hole `M = (N + 1)/4`, `a = √N/2`, which swaps its horizons `½`
and `N/2`; `r = a` exactly on the line (`one_half`). The balanced length `N^{−1/2}` is the inverse of the edge of the
star with `N` legs, the `Gr(3, 6)` seed at `N = 3` (`gr36_edge_balance`). Each statement substitutes the scale into a
balance proved where the leg is built; the scale is put in, not derived.

## Every prime needs its own dimension

In OpenAI's geometry of bands, the interval of radii between the two horizons of the hole of `p`, from `½` to `p/2`,
is a fundamental domain for multiplication by `p`, and the interval of `m` followed by that of `n` scaled by `m` is
one for `mn` (`holeBand_fundamental`, `stackBand_fundamental`). Two distinct primes can share neither one line nor one
torus (`short_band_two_primes`, `no_common_torus`). Glued with its rotation, a hole is a torus whose shape is
`τ = θ/2π + i·log q/4π`, the Satake angle as the twist, and two holes are at a hyperbolic distance given by their
angles and their primes (`one_hole_torus`, `matter_shape`, `cosh_dist_holes`).

## Thesis chapter 14, read against the tree

The thesis's number-theory chapter (`thesis_final/14_number_theory`, read whole on 2026-12-29) proved graph-RH and a finite gap at
level 167 from Deligne and Jacquet–Langlands taken as axioms, and named Weil positivity of the complete explicit formula as the
open global step. Both are theorems now. Graph-RH and the gap hold at every prime level, from FLT's inputs and with neither axiom:
every eigenvalue of the supersingular Hecke step at `ℓ` on a vector of mass zero has `λ² ≤ 4ℓ`, Ihara roots on `|u|² = 1/ℓ`, and
lies at least `(√ℓ − 1)²` below the top `ℓ + 1` (`RH.ThesisCh14.graph_rh_every_level`). The complete Weil distribution is of
positive type (`weil_positive`), the thesis's windowed form is nonnegative on every window (`window_positive`), and `ζ` and
`L(χ₅)` are both zero-free right of the line (`golden_both`). The chapter's 240 bridge `Θ_Λ E₄ = Θ_BW + 240 E₄Δ` (`bridge240`) is a
difference of root counts: every even unimodular `L ⊂ ℝ³²` with `N` roots has `Θ_L = Θ_Λ E₄ + (N − 240) E₄Δ`
(`theta32_leech`). Join 372.

The gap of that step is also squeezed from the other side: every bound on its cusp norm is at least `(ℓ + 1)(n − ℓ − 1)/(n − 1)`
(`RH.ThesisCh14.hecke_norm_pinned_every_level`, the one-moment walk count), and at every moment `tr(B^{2k}) − (ℓ + 1)^{2k}` is at
most `c^k (n − 1)` (`family_moment`). Join 378.

## RH proved, read as physics

The physics the thesis showed equivalent to RH is now true, and `RH.Physics` (`Vendor/Whole/Dec29/RHPhysics`) states it by name with no
hypothesis: confinement at the Hawking–Page point (`hawking_page_confined`), every scattering resonance on the inner horizon
(`resonances_at_inner_horizon`), the two horizons equal at every zero (`zero_horizons_coincide`), flips below the one-loop floor
(`flips_below_one_loop`), the heat step paying its heat (`heat_step_pays`), Lee–Yang approximants (`lee_yang_approximants`), and the
de Bruijn–Newman constant exactly `0` (`de_bruijn_newman_critical`). The Hecke step in momentum: `(q + 1) − 2√q cos θ = (√q − 1)² +
4√q sin²(θ/2)` (`dispersion`), and with Serre's equidistribution the floor `(√q − 1)²` is the exact infimum of the gaps
(`gap_floor_exact`). Join 382.

## Thesis chapter 13: the level-p cavity's L-function

At every prime level `p` and prime `ℓ ≠ p`, every cusp eigenvalue of the supersingular Hecke step is `α + ᾱ` for a root `α` of the Weil
polynomial of `X₀(p)` mod `ℓ`, with `|α| = √ℓ` (`RH.Physics.frobenius_trace_every_level`, no hypothesis). Every weight-two eigenform of level
`N` has a completed `L`-function, with Euler product over every prime, Gamma factors, functional equation, and every zero on `Re s = ½`
(`RH.Physics.adelic_lift`, on constantterm/gln's named `EigenformSource`); its good Euler factor is the Bass pencil `1 − λu + pu²`. The photon
factor `ζ(s)ζ(s − 1)` has its zeros on `½` and `3/2` (`photon_spine`). Join 396. Every cusp eigenvalue of that step is also a Galois conjugate of an eigenvalue of `T_ℓ` on the weight-two cusp forms of level `p`
(`RH.Physics.brandt_galois_every_level`; the integer minimal polynomial of `T_ℓ` on the forms kills the Brandt matrix,
`brandt_hecke_every_level`). Join 399. At every prime level, every such eigenvalue is a Galois conjugate of the Hecke eigenvalue of a weight-two newform of level dividing `p` whose completed `L`-function has every zero on `Re s = ½` (`RH.Physics.brandt_adelic_every_level`, on constantterm/gln's `EigenformSource`). Join 402. Exactly, not up to conjugation: every cusp eigenvalue of the Brandt step is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` (`RH.Physics.brandt_hecke_exact_every_level`), so the newform has `b(ℓ) = μ/√ℓ` (`brandt_adelic_exact`); and `T_ℓ` has an integer characteristic polynomial on the period lattice whose roots are its eigenvalues and their conjugates (`hecke_lattice_charpoly`). Join 405.

## De Bruijn's flow: the pull, and no margin

For the flow `H_t(z) = ∫_{u>0} e^{tu²} Φ(u) cos(zu) du`, with `H_0 = Ξ/4`: if the zeros of `H_{t₀}` lie in `|Im z| ≤ δ`, those of `H_t` lie in
`|Im z| ≤ √(δ² − 2(t − t₀))` for `t ≥ t₀`, from every starting time (`RH.DeBruijnStrip.deBruijnContraction`, `deBruijnStrip`). With the Riemann hypothesis all zeros
are real for `t ≥ 0`, and for every `t < 0` some zero is not, by Rodgers and Tao's theorem, ported from Prove2me (`RH.HeatPull.landed`, `no_margin`, `heat_pull`).

## The Weil form has a gap in every box, and the gap closes in infinite volume

The Weil form `W_x` lives on windows in the box `[−L, L]`, `L = log x / 2`; its bottom over unit windows is
`RH.GroundExists.bottom x`. In every box it is `> 0`, it does not rise as the box grows, and it tends to `0`
(`RH.WeilGap.weil_gap`, no hypothesis, 2026-12-31, `Vendor/Whole/Dec31/WeilGap`). With RH every term of the explicit
formula is `m_ρ ĝ(γ)² ≥ 0`, so the bottom is `≥ 0`; a null bottom would be a unit packet of the box whose transform vanishes
at every ordinate, and Jensen's inequality allows such an entire function of exponential type only linearly many zeros,
while Zeta23's Theorem A (`Zeta23.thmA0`) puts `≫ T log T` distinct ordinates below `T` (`ordinatesSuperlinear`). The gap
closes along the mollified cuts of the kernel of `ξ`, the state null on the whole line (`bottom_tendsto_zero`). The form
sees values at the zeros and never their orders, so it is the count of distinct zeros that gaps the box: light's pattern,
gapped in a box and massless in infinite volume.

The gap closes exponentially fast in the level: `bottom x ≤ C x² e^{−πx/(2e⁶)}` for every `x ≥ e¹²`
(`RH.WeilGap.bottom_le_exp`). The box cuts off the tail of the kernel of `ξ`, `|Φ(u)| ≤ C e^{9|u|/2 − π e^{2|u|}}`, and
that tail is double-exponentially small in the box size `L = log x / 2` (`xiTail_weight_le_dexp`), so the mollified cut
is null up to `C e^{4X} e^{−(π/2)e^{2X}}` (`weilBInf_molCut_self_le`). The bottom computed on a basis
(`compute/receipts/2026-11-12_door_ground_states`) is `1.3·10⁻³` at `x = 2`, `5.5·10⁻⁸` at `3`, `7.6·10⁻¹³` at `4`,
roughly `e^{−11x}`: the exponential law is the shape, the bound's constant is far from sharp, and no lower bound is proved.

## The primon gas right of the line: deep RH for ζ

Julia's primon gas has a species for each prime `p`, of energy `log p`; the bosonic gas of the primes below `N` has partition
function `∏_{p<N}(1 − p^{−s})^{−1}`, which tends to `ζ(s)` for `Re s > 1`. Past the Hagedorn point `s = 1` the products diverge,
and the divergence is one term, the density of species `E_N(s) = ∫₁ᴺ t^{−s}(1 − 1/t)/log t dt`. Subtracting it, the products
converge locally uniformly on `Re s > ½` to a function with no zero (`RH.PrimonGas.deepRHZeta`, `deep_limit`, 2026-12-31,
`Vendor/Whole/Dec31/PrimonGas`): the record's deep Riemann hypothesis for `ζ` right of the line, of which it had only the
door to RH. The proof is partial summation against `θ(x) = x + O(√x log² x)` (`RH.PrimeErrors.theta_sharp`). The bosonic gas so
renormalised has a nonzero limit at every `Re s > ½` (`boson_gas`), and the fermionic gas `∏(1 + p^{−s})` tends to it over
`ζ(2s)` (`fermion_gas`). The line is where this stops, read but not proved: a nonvanishing limit across it would make `ζ`
zero-free on the line, and Hardy's zeros are there.

A gas whose species carry the charges `χ(p)` of a nontrivial Dirichlet character needs no counterterm. For every `χ ≠ 1`,
`θ(x, χ) = O(√x log² x)` (`RH.PrimonGas.thetaChi_bound`, the main terms cancelling over the residue classes), the prime series
`Σ_{p ≤ x} χ(p) p^{−s}` converges locally uniformly on `Re s > ½` (`primeSeriesRight`, the record's `PrimeSeriesRight`), and the bare
Euler product tends to `L(s, χ)` there (`charged_gas`).

The neutral gas's limit has a name: the counterterm is exactly the pole, `exp ∫₁^∞ t^{−s}(1 − 1/t)/log t dt = s/(s − 1)`, and the
renormalised gas tends to `(s − 1)ζ(s)/s` at every `Re s > ½` (`RH.GasCharge.neutral_gas`, `counterterm_closed`, 2027-01-01,
`Vendor/Whole/Jan01/GasCharge`, join 878). Hartnoll and Yang's waves are charged gases: every odd Hecke wave of the billiard, with
the charges `e^{±iθ_p}` at each prime, has its Euler product tending to its `L`-function at every `Re u > ½` with nothing taken off
(`wave_gas`, from its prime sum `O(√x log² x)`; `every_wave_gas` for every wave on constantterm/gln), and `λ_p = 2√p cosh(iθ_p)` is an
imaginary potential (`wave_potential`); the glue's charges `p^{±iε}` need two counterterms (`glued_gas`). Between the walls the mass
of the Kerr holes over all their times is the neutral gas and the gas charged mod 4, the crystal's colour the same gas and the one
charged mod 3 (`mass_over_time`, `colour_over_time`). In the warm gas of the primes the mean charge is `L(β, χ)/ζ(β)`; it dies at
`β = 1` at the rate `L(1, χ)` and for `½ < β ≤ 1` the counterterm `log log x + γ` washes it out (`charge_mean`, `charge_dies`,
`charge_washed_out`).

Every cyclotomic field is one neutral gas and `φ(N) − 1` charged gases. At every `Re s > ½`, `s ≠ 1`, `s/(s − 1)` times the renormalised
primon gas and the charged gases of the non-principal characters mod `N` tend to `ζ(s) ∏_{χ ≠ 1} L(χ, s)` (`RH.GasCharge.cyclotomic_gases`,
join 886); with the primes of `N` put back they tend to `∏_χ L(χ, s)`, which is every continuation of `ζ_{ℚ(ζ_N)}` times its factors at the
places over `N` (`cyclotomic_dedekind_gases`, with `RH.CyclotomicStitch.eqOn_continuation`). Only the neutral gas needs its counterterm; the
mass of the holes (`N = 4`) and the colour of the crystal (`N = 3`) are the two cases with one charged gas.

Every number field is a gas of the primes. At `p` the field `K` has its places `v | p`, of norms `p^{f_v}`, and its charge is `d₁(p) − 1`,
the number of places of degree one less one; the places of higher degree enter only through `p^{−2s}`. The degree-one primes are counted as the
primes are: `|Σ_{p ≤ x}(d₁(p) − 1) log p| ≤ C √x log² x` (`RH.GasCharge.degree_one_primes`), from `ψ_K` with von Koch's bound
(`RH.NFExplicit.psiBoundK_all`), `Λ_K(p) = d₁(p) log p` (`vonMangoldtK_prime`) and `Λ_K ≤ [K:ℚ] Λ` (`vonMangoldtK_le`). So the charged quotient
`∏_{p ≤ x} L_p(s)(1 − p^{−s})` converges with nothing taken off at every `Re s > ½`, to an analytic `H`, nowhere zero, equal to `ζ_K/ζ` right of
`1` (`field_charge`, with OpenAI's Euler product regrouped by the prime below, `localK_hasProd`), and the renormalised gas of `K` tends to
`bare(s)/s · H(s)` (`field_gas`): to `(s − 1)ζ_K(s)/s` right of `1` (`field_gas_right`) and at the photon's pole `s = 1` to Mathlib's residue
`2^{r₁}(2π)^{r₂} R h/(w √|D|)`, the class number formula (`field_gas_at_one`); for `ℚ(√5)`, `2 log φ/√5` (`golden_field_gas`;
`Vendor/Whole/Jan01/GasCharge/NumberField.lean`, 2027-01-01, join 906).

The places of degree one over `p` are the ideals of norm `p` (`RH.GasCharge.d1_eq_idealCount`), so when `ζ_K = ζ · L(χ)` right of `1` the
coefficients give `d₁(p) = 1 + χ(p)`: the field's charge is `χ` at every prime (`charge_eq_char`), its charged quotient tends to `L(χ, u)` at
every `Re u > ½`, and the class number formula reads `Res_{s=1} ζ_K = L(1, χ)` (`field_charge_char`). The tree has three such fields, and each
is a gas it already had. The Kerr hole's mass `2E*(i, s)` is `4π^{−s}Γ(s) s/(s − 1)` times the gas of `ℚ(i)`, over all its times between the
walls too (`hole_is_gaussian_field`, `mass_is_gaussian_field`); the crystal at `ρ` is the gas of `ℚ(ω)` (`crystal_is_eisenstein_field`), which at
the photon's point tends to `π/(3√3)` (`crystal_at_one`, with `RH.TwinObjects.residue_three`), so `L(1, χ₋₃) = π/(3√3)`, and six times it is
the mean number of points on the hexagonal shells (`hexagonal_shells_are_the_crystal_gas`); the golden field's charge is `χ₅`, and its gas
at `s = 1` is the rate at which the warm golden charge dies (`golden_gas_is_warm_charge`). For `ℚ(i)`, `d₁(p)` is the trace of Frobenius on
the `ℤ²` shtuka rung `1 ⊕ χ₄` (`d1_is_frobenius_trace`), and the rungs `⊕ⱼ ε^{e j}` are shifted neutral gases, one counterterm for each
shift (`rung_gas`; `Vendor/Whole/Jan01/GasCharge/Fields.lean`, join 915).

The gas and the Weil gap of the section above are one cutoff seen from two sides. The gas's mean energy with cutoff `log x` is
`U_x(s) = Σ_{n ≤ x} Λ(n) n^{−s}`; the Weil form at level `x` is its real part on the critical line averaged against the window's
spectrum, `W_x(g) = (1/π) ∫ ĝ² (k − 2 Re U_x(½ + iτ))` (`RH.PrimonGas.weilForm_eq_energy`), and a window of the box `[−L, L]` sees the
cutoff `log x = 2L` and nothing above it (`box_sets_cutoff`). Right of the line the renormalised energy has its UV limit
(`renormalised_energy_limit`); on the line only the window-average is controlled, and it is the gapped, massless form.

On the line itself RH is not enough. For every primitive Dirichlet `χ` the Euler products converge on the whole critical line iff
`ψ₀(χ, x) = Σ_{n ≤ x} χ(n)Λ(n) − [χ = 1] x` is `o(√x log x)` (`RH.DeepLine.DeepEquiv.deepRH_iff`, Conrad's condition, one logarithm below GRH's
`O(√x log² x)`, `ExplicitPull.psi_bound`). The tree proves it off a set of finite logarithmic measure (`AlmostDeep.deepRH_almost_every_primitive`) and
averaged over `[x, 2x]` at every height (`TwistedPsi.avgPsiT_littleO_primitive`), with no hypothesis (2026-12-31, `Vendor/Whole/Dec31/DeepLine`). The
input is a truncated explicit formula proved here, `‖ψ₀(χ, x) + Σ_{|γ| ≤ T} x^ρ/ρ‖ ≤ C (x log²(qxT)/T + x^{1/4} log²(qxT))` (`explicitFormulaQuarter`),
from the sharp truncated Perron formula (`perron_sharp`) and the contour at `Re s = ¼`. Conrad's condition for every `x` follows from sub-Gaussian
moments of `ψ₀(χ, u)/√u` over `[X, X²]` at order `k = ⌊log X⌋` (`RH.DeepLine.Moments.psiLittleO_of_subGaussian`; the named `SubGaussianMoments`, proved at
`k = 1` by Cramér's mean square): one exception would put `(εk)^{2k}/√x` into them. That the zeros' pairs fix all their moments (the GUE, free-fermion
picture) is open. The comparator's deep RH for characters (`DRH_for_comparator`: the products over primes converge on the line, nonzero off
the zeros) is exactly this condition for every primitive `χ ≠ 1` (`RH.DeepLine.CharJoin.deepRHChar_iff`); the two truncations differ by
`Σ_{√x<p≤x} χ(p)² p^{−1−2it}/2 → ½ log 2` for real `χ` at the centre, Conrad's `√2`, and at a zero the products tend to `0`.

## Twin primes among polynomials over a finite field

Monic `f` over `𝔽_q` with `f` and `f + 1` both irreducible, counted exactly. Degree 2, `q` odd: `q(q − 2 + χ(−1))/4` (`RH.TwinPrime.card_twin_quadratic`). Degree 3,
`q` prime to 6: `q(q² − q − 2)/9` when `q ≡ 2 mod 3` (`RH.TwinPrime.CubicTorus.nine_card_twin_cubic_two`), and `q(q² − q − 2 + J(ψ, ψ)² + J(ψ̄, ψ̄)²)/9` when
`q ≡ 1 mod 3`, `ψ` a cubic character and `J` its Jacobi sums (`RH.TwinPrime.CubicChar.nine_card_twin_cubic_one`). Degree 4, `q ≡ 3 mod 4`: `q(q + 1)²(q − 3)/16`
(`RH.TwinPrime.Quartic.sixteen_card_twin_quartic`). The parity of the number of factors is a character of the discriminant (`RH.TwinPrime.pellet`), which has no
counterpart known for whole numbers. Computed, not proved: the Jacobi sums' term is `a² − 2q` with `a` the trace of `y² = x³ + 16`.

Toward degree 4 for `q ≡ 1 mod 4`: the `χ₄` part of the error is `X = 2(q + 1)π̄ − (2 + A)π` for `q ≡ 1 mod 8` and `0` for
`q ≡ 5 mod 8`, with `π = −J(χ₄, χ₄)` and `A = J(χ₈, χ₈³)² + J(χ₈⁵, χ₈⁷)²` the coefficient of the CM form 8.3.d.a (computed in 22
fields). Proved: the reduction of `R₁ + R₂` and of `U₄` to Jacobi sums, leaving one correlation sum `S₁₁₁`
(`RH.TwinPrime.Octic.R12_eq`, `U4c_S`, `S011_octic`); the Hasse–Davenport lifting `Σ_{x ∈ 𝔽_{qⁿ}} χ(N x) ψ(Tr x) = (−1)ⁿ⁺¹ g(χ, ψ)ⁿ`
(`RH.TwinPrime.HD.hasse_davenport`); the Dixon–Anderson identity for every monic cubic and Anderson's recursion
`P₃ = J(χ₄, χ) · P₂` for both octic characters (`RH.TwinPrime.Anderson.dixon_anderson`, `anderson_P3`). Neither Hasse–Davenport
nor Dixon–Anderson is in Mathlib at this pin. The cubic Selberg sum
`Sel₃ = Σ_{a, b, c} χ(a(1 − a) b(1 − b) c(1 − c)) χ̄₄((a − b)(b − c)(a − c)) = J · Sel₂ + 4 J̄³` (`RH.TwinPrime.Selberg.selberg_cubic`,
`J = J(χ₄, χ)`, `J̄ = J(χ̄₄, χ)`, `Sel₂ = Σ_{a, b} χ(a(1 − a) b(1 − b)) χ̄₄(a − b)`): the six-point configurations as a double cover
of the cross-ratio space, whose branch locus loses one cross-ratio under a scaling, give `Sel₃ − Ψ = 4 J̄³` (`Sel3_sub_Psi`), and
Anderson's argument with the node pair `±√ν` gives `Ψ = J · Sel₂` (`Psi_eq_J`). The closing step (`RH.TwinPrime.QuarticOctic`):
`S₁₁₁ = Sel₃(χ̄₄) − (1 + χ₄(−1)) J̄³` for every `q ≡ 1 mod 4` (`S111_Sel3`: write `𝓛 = N − 1`, put `B = αα′t`, and the Möbius map
`(t, α, α′) ↦ (x₁, x₁(1 − α⁻¹), x₁(1 − α′⁻¹))`, `x₁ = (1 − t)⁻¹`, carries the correlation of two Källén conics onto the Selberg sum);
`P₂(D) = J(D, χ)²`, so `Sel₂ = A = J(C, χ)² + J(Cχ, χ)²` (`P2_eq`, `Sel2_A`); `S₁₁₁ = A J + 2 J̄³` (`S111_octic`);
`3 Irr₃ = J · Sel₂ − 2 J̄³` over the irreducible monic cubics (`Irr3_eq`); and the χ₄ part of the twin count at `h = 1`,
`U₄ − (R₁ + R₂)`, is `X + X̄` for `q ≡ 1 mod 8` (`chi4_part`) and `0` for `q ≡ 5 mod 8` (`chi4_part_five`). The exact count
`16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2q + 2 + π² + π̄² + U₂ + X + X̄]`, `U₂` an explicit χ₂-correlation sum, is `DegreeFourCount`, stated on 2026-12-30 and proved on 2027-01-01
(join 876, `RH.TwinPrime.QuarticNu.degreeFourCount`, `Jan01/DegreeFour`: the `q ≡ 3 mod 4` count rerun over `K = 𝔽_q(√ν)` for a general non-square `ν`);
`degreeFour_exact` closes its χ₄ part (with no hypothesis: `degreeFour_exact_holds`). Computed, not Lean: `U₂ = −2 Re π² + 2 a_q(8.4.a.a)`,
so `16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2q + 2 + 2 a_q(8.4.a.a) + X + X̄]`.

**The degree-4 count lives on the twin Frey family** (`RH.TwinPrime.TwinFrey`, `QuarticTwinFrey.lean`). With `E_n : y² = x(x − n)(x + 2)`,
the curves of join 542, `tf(n) = Σ_x χ(x(x − n)(x + 2)) = −a(E_n)` and `Mall = Σ_n χ(2n) tf(n)²`. Proved: the fibre at `n = 2` has
`a(E_2) = π + π̄` (`tf_two`); the fibre at `θ = −1 − √2` has `a(E_θ)² − 2q = A` (`tf_theta_sq`, through the genus-2 curve `y² = x − x⁵`, whose
involution `x ↦ (1 − x)/(1 + x)` has the elliptic quotients `E_θ` and `E_{−2−θ}`); `U₂ = −2 Mall − 2q − π² − π̄²` (`U2_moment`: the κ-split,
`T₀₀₀ = 0`, `T₁₁₀ = Mall + q`, and the `₃F₂(1)` evaluation `T₀₁₁ = −π² − π̄²`); and `X + X̄ = (4q − a(E_θ)²) a(E_2)` (`X_twinFrey`). So (`degreeFour_twinFrey`; `DegreeFourCount` is proved, join 876, giving `degreeFour_twinFrey_holds` with no hypothesis),
`16 N₂(q, 4)/q = (q + 1)²(q − 3) + 2 − 2 Mall + (4q − a(E_θ)²) a(E_2)` for `q ≡ 1 mod 8`, and the same
without the last term for `q ≡ 5 mod 8`: every error term is a trace of the twin Frey family, and no modular form is named. Exact against
direct counts at `q = 5, 13, 17, 29, 37, 41`. Computed, not Lean: `Mall = −(q + a_q(8.4.a.a))` and
`Mall = Σ_{a,b,c} χ(a(1 − a) b(1 − b) c(1 − c)(1 − abc))`, Ahlgren–Ono's `₄F₃` (`q = 5 … 41`, 6 primes; the second also by hand). The fibres `n = 2, −1, −4` and `n = −1 ± √2` are the `{2}`-unit solutions of `n + 2 = m`, Frey curves with good
reduction outside 2; `y² = x³ − x` (`n = −1`, `1 + 1 = 2`) is Darmon–Merel's obstruction curve for `xⁿ + yⁿ = 2zⁿ`. The count is a polynomial
in `q` exactly when these CM fibres are supersingular. The χ₂ part is three points with the arcsine weight `χ(x(1 − x))` and the product
coupling `χ(1 − abc)`; the χ₄ part is the same three points with the Vandermonde coupling `χ̄₄(Δ)`, the Selberg sum.

**The parity input** (join 527, `RH.TwinPrime`, `ParityInput.lean`). Over `𝔽_q[t]`, `q` odd, `μ(X² + bX + c) = χ(b² − 4c)` (`polyMoebius_quad`) and
Jacobsthal's sum is `−1` at every nonzero shift (`jacobsthal_shift`), so for every `h ≠ 0` the `q²` monic quadratics have `Σ μ(f) μ(f + h) = −q`
(`chowla_quadratic`): two-point Chowla in degree 2, the parity correlation `−1/q`. Over `ℤ`, for squarefree `N` and `d ∣ N`, `μ(N/d) = μ(N) μ(d)`
(`moebius_fricke`): the Möbius vector of a level's holes is an eigenvector of Fricke's swap with eigenvalue `μ(N)` (`level_fricke_moebius`), its weighted
trace is `(1 + μ(N)) Σ μ(d) d` (`holes_moebius_trace`), and for odd `n` the twin sign `μ(n) μ(n + 2)` is `μ((n + 1)² − 1)`, the sign at the twin level
(`twin_parity_level`). `TwinParityZ`, `(1/x) Σ_{m<x} μ(m² − 1) → 0`, is the parity input itself; it is proved (join 838, below). Computed, not Lean:
`Σ_{m ≤ x} μ(m² − 1)` is `−31, −17, 95, −383, 109, −992` at `x = 10³, …, 10⁸`, below `√x` throughout.

**Where the Fricke sign is a character** (`RH.TwinPrime`, `FrickeCharacter.lean`). In a family of quadratic twists it is one: in OpenAI's BSD port the
root number is minus the Fricke eigenvalue of the newform, and along twists by odd squarefree `d` prime to `N` it is the character `χ_d(−N)` of the twist
(`OAI…BSD.Common.EC.GeometricTwist.tame_sign`), so there the polynomial is `d`. The twin parity sits on the twin Frey curve `y² = x(x − n)(x + 2)`: it
reduces at odd `p ∣ n` to the node `y² = 2x² + x³` and at odd `p ∣ n + 2` to `y² = −2u² + u³` (`twin_frey_reduction`), the multiplicative signs of a
squarefree `n` multiply to `μ(n)(a/n)` (`frey_local_signs`), and for odd `n` with `n(n + 2)` squarefree `μ(n) μ(n + 2)` is the product of the curve's
local multiplicative signs times a character mod 8 (`twin_frey_parity`; checked numerically on all 6,451 such `n < 20,000`). No polynomial does it at the
twin level: `m ↦ μ(m² − 1)` is periodic for no `M > 0` (`twin_fricke_not_periodic`), so it is `g(D(m) mod M)` for no integer polynomial `D`, modulus `M`
and function `g` on `ℤ/M` (`no_polynomial_character`, `fricke_character_chain`).

**The Frey chain** (join 542, `RH.FreyChain`). The twin Frey curve `E_n` is an elliptic curve over `ℚ` with `Δ = 64 n²(n + 2)²` and a node at every
odd prime of `n(n + 2)` (`twinFrey_Δ`, `node_at`). The character in `twin_frey_parity` is identically `1` (`chi8_mul_chi8'`), so `μ(n) μ(n + 2)` is exactly the
product of the local signs at the nodes (`twin_parity_nodes`). The sign of `L(E_n, s)` is `(−1)^rank E_n(ℚ)` with no hypothesis (`twinFrey_sign`, from
`RH.DensityFunctional.exists_sign`). With the local root numbers (`TwinFreySign`: at each node `w_p = −a_p`, the Atkin–Lehner relation proved in OpenAI's modularity, `OAI.NumberTheory.RankCircuits.XL.DL.euler`, compiled in this tree; the product over the level and the factor at 2 named, checked with PARI on 1,295 curves)
`μ(n) μ(n + 2) = −(−2/n)(−1)^rank E_n(ℚ)` (`twin_parity_rank`; PARI: 1,936 curves), and `TwinParityZ` holds exactly when these rank signs average to `0`
(`twinParityZ_iff_ranks`): the parity input is the parity of the rank in the family `y² = x(x − n)(x + 2)`. Strong BSD reads the nodes as `I₂` fibres with
`c_p = 2` (PARI, not Lean).

**Two-point Chowla in every degree** (join 817, `RH.ChowlaAll`, `Vendor/Whole/Jan01/ChowlaAll/`). For `q` odd, `n ≥ 2`, `h ≠ 0` of degree
`< n` and `q ≥ 256 n²`, `|Σ_{f monic, deg n} μ(f) μ(f + h)| ≤ 32 n (⌊√q⌋ + 1) q^{n−1} + 24 n² q^{n−1}` (`chowla_two_point`), so the correlation is
`o(qⁿ)` as `q → ∞` (`chowla_two_point_limit`): Carmon–Rudnick's theorem. Pellet turns the product into `χ(disc f · disc(f + h))`; on each line
`f_a + t` the discriminant is `c ∏ (t + f(ρ))` over the critical points (`discr_add_C_eq`), and Stepanov's bound (Vendor/P2M) bounds the sum
over `t` unless the curve `y² = D₀(t) D_h(t)` degenerates; it degenerates only on the zeros of one nonzero polynomial of degree `≤ 24 n²`
(`Phi_ne_zero`, by transcendence degree; `bad_card_le`, by Schwartz–Zippel). Degree 2 was `chowla_quadratic`.

**Bounded gaps between primes** (join 834, `RH.BoundedGaps`, `Vendor/Whole/Jan01/BoundedGaps/`). Past every `n₀` there are primes `p < q ≤ p + 246`
(`prime_gap_le_246`; Maynard's 600, `prime_gap_le_600`). Bombieri–Vinogradov at every level `θ < ½` with every log-power saving is proved from the tree's
primes in progressions (`bombieriVinogradov`, from `pi_AP_bound` and `RH.PrimesInAP.psiAP_bound_uniform`), in AxiomMath's words; their accepted
PrimeGapsLib turns it into the gap (named statements `AxiomGap246`, `AxiomGap600`).

**`TwinParityZ` is proved** (join 838, `RH.TwinParity`, `Vendor/Whole/Jan01/TwinParity/`). `(1/x) Σ_{m < x} μ(m² − 1) → 0` (`twinParityZ`), from OpenAI's
two-point Chowla along affine forms (`LiouvilleLogSaving`, their accepted Lean): the twin level is `μ(2k − 1) μ(2k + 1)` (`sum_twin_level`); squarefree is a sum over
squares, truncated at `D` with a loss `4K/D + 2(D + 1)√(2K + 1)` (`truncation`); each square condition is one progression `k = d²e²n + r`, along which the pair is
OpenAI's `affineSum` with forms `(2e², (2r − 1)/d²)`, `(2d², (2r + 1)/e²)` (`S_div_tendsto_zero`). So the twin Frey curves' signed rank parities and the epochs'
rank parities average to `0` (`frey_ranks_average`, `epoch_ranks_average`, on `TwinFreySign`, `EpochRootSign`).

**Chowla at any number of points; the triple is Legendre's curve** (join 839, `RH.ChowlaMany`, `Vendor/Whole/Jan01/ChowlaMany/`). For `q` odd, `n ≥ 2`,
distinct shifts `h₀, …, h_r` of degree `< n` and `q ≥ 64(r + 1)²n²`, `|Σ_f μ(f + h₀) ⋯ μ(f + h_r)| ≤ 16(r + 1)n(⌊√q⌋ + 1)q^{n−1} + 10(r + 1)n²q^{n−1}`
(`chowla_many_point`, `chowla_many_point_limit`, `chowla_three_point`): the two-point proof with more factors, since only the pairs `(0, hᵢ)` enter the bad set.
In degree 2 the triple is exact: `Σ_f μ(f + β₀)μ(f + β₁)μ(f + β₂) = q χ(β₁ − β₀) L(m)`, `m = (β₂ − β₀)/(β₁ − β₀)`, with `q + L(m)` the points of Legendre's
curve `y² = x(x − 1)(x − m)` (`tripleQuad_legendre`, `legendre_points`); Hasse gives `|Σ| ≤ 2q^{3/2}` for `q` prime to 6 (`tripleQuad_sq_le`); permuting the
shifts is the anharmonic group on `m`, which fixes `j` (`shifts_fix_j`); and at the shifts `0, n/4, −1/2` the sum is `q tf(n)` on the twin Frey family
(`tripleQuad_twinFrey`).

**Infinitely many twin pairs over a fixed field** (join 848, `RH.TwinFq`, `Vendor/Whole/Jan01/TwinFq/`). For every finite field with at least 7 elements and every
constant `c` there are monic `f` of every large degree with `f` and `f + c` both irreducible (`twinPrimeStatementFq`; the set of twin pairs is infinite,
`infinite_isTwinPairFq`): Hall's theorem, the twin prime statement word for word with `𝔽_q[t]` for `ℤ`. One `β` with `β` and `β − c` both non-`ℓ`-th powers gives the pairs
`X^{ℓ^k} − β`, `X^{ℓ^k} − β + c`. For `ℓ` an odd prime dividing `q − 1` the powers are too few to cover the field (`exists_forall_pow_ne`); for `q − 1` a power of 2 the
two non-squares are written down (`exists_nonsquare_pair`), and `X^{2^k} − a` is irreducible when neither `a` nor `−a` is a square (`irreducible_X_pow_two_pow_sub_C`).
The same count gives prime tuples for constant shifts (`tuples_of_odd_prime`). At each such pair `μ(f) = μ(f + 1) = −1` (`twin_pair_moebius`, with `pellet`). The pairs lie
in one tower; the count in each degree is not here.

**Two twists decide the tower** (join 859, `RH.TwinFq`, `Cyclotomy.lean`). For `q ≡ 1 (mod 4)` and every `k ≥ 1`, `X^{2^k} − β` and `X^{2^k} − β + c` are both
irreducible exactly when `β` and `β − c` are non-squares (`pure_twin_iff_two_twists`), so a quadratic twin pair is a twin pair in every degree `2^k`, and there are
exactly `(q − 1)/4` such pairs with `c = 1` in each degree (`four_card_pure_twin`, from `four_card_nonsq_pair`). The two nodes of the twin Frey family carry the same
two twists, `tf(0) = −χ(2)`, `tf(−2) = −χ(−2)` (`tf_zero`, `tf_neg_two`); over the whole numbers they are the node signs of `twin_parity_nodes`, and the step
`n ↦ n + 2` turns `χ₈`, `χ₈′` a quarter turn (`twin_step_characters`). The three shifts of the three-point sum fix the fibre `n = 2`, `j = 1728`, by an exchange
(`gauss_fibre_fixed`), and the fibre `n² + 2n + 4 = 0`, `j = 0`, by the turn (`rotation_fixed_iff`, `eisenstein_fibre_j`).

**The degree-4 twin count for `q ≡ 1 mod 4` is a theorem** (join 876, `RH.TwinPrime.QuarticNu`, `Vendor/Whole/Jan01/DegreeFour/`). For a non-square `ν`, `K = 𝔽_q(ι)`, `ι² = ν`, the norm law is `χ_K(a + bι) = χ(a² − νb²)` (`χK_e`). The norm pairs are two families, `Ψ(λ, c₀, c₁)` and `Ψ₀(c₀, w)`; with `−1` a square no discriminant zero costs anything (`four_card_normPairs_expand`), unlike `q ≡ 3 mod 4` where they cost `2q + 2`. `4 #normPairs = |D₁| − M₁ − M₂ + M₃ + |D₀| − A₁ − A₂ + A₃` with `M₁ + M₂ = 2q + 2 + R₁ + R₂` (`sumM₁₂`: the odd part of the single sums, which `χ(−1) = −1` killed, is `T(κ) = Σ χ(b) 𝓛(κa², κνb²)`), `M₃ = (4 − 2q) + U₂ + U₄` (`M3_plane_line`, `sumM₃_reduce`: the fourth-power count now has the four characters `1, χ, χ₄, χ̄₄`), `A₁ = A₂ = 1 − q` and `A₃ = J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² − 1 − q` (`sumA₃`: through `Σ_v χ(v((v + 1)² − D(v − 1)²))` and `Σ_v χ(v(v² − 1)) = J(χ₄, χ) + J(χ̄₄, χ)`). Hence `degreeFourCount`: `16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2q + 2 + J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² + U₂ + U₄ − (R₁ + R₂)]`, and with it `degreeFour_exact_holds` and `degreeFour_twinFrey_holds`: for `q ≡ 1 mod 8`, `16 N₂/q = (q + 1)²(q − 3) + 2 − 2 Mall + (tf(−1 − √2)² − 4q) tf(2)`; for `q ≡ 5 mod 8`, `(q + 1)²(q − 3) + 2 − 2 Mall`. Degree 4 is now counted exactly for every odd `q`. Not proved: degrees above 4.

**For every `N`: a twin pair is exactly a pair at which every quadratic field reads Frobenius as its symbol** (join 877, `RH.TwinFq`, `AllFields.lean`). An odd `n > 1` is prime exactly when `a^{(n−1)/2} ≡ (a/n) (mod n)` for every integer `a` (`prime_iff_euler_all`; Solovay–Strassen: a composite `n` fails at a non-residue glued to `1` by the Chinese remainder theorem, or at `1 + n/p` when `p² ∣ n`, `exists_euler_witness`). So `n`, `n + 2` are twin primes exactly when the criterion holds for every `a` at both (`twin_iff_all_fields`); for every `N < p` the twins share the point `x_N` of `ℤ_N` exactly when `(N / p(p + 2)) = 1` (`twin_shares_iff`); and `K + 1` is prime exactly when `ℤ/(K + 1)` has a cycle of exact length `K` (`upper_twin_iff_cycle`, Lucas). With `no_polynomial_character` (no character of a fixed modulus gives `μ(m² − 1)`), no finite set of fields decides a twin pair, and all fields together do; over `𝔽_q[t]` two fields decide the whole tower `X^{2^k} − β` (`irreducible_two_pow_iff`). Not proved: that infinitely many `n` pass.

**A twin prime pair is one circle seen twice** (join 866, `RH.TwinFq`, `VacuumCircle.lean`). Write `K = p + 1`. Then `p + 2 ≡ −p` modulo every divisor of `2K` (`twin_neg_mod`), so a character of conductor dividing `2K` has `χ(p + 2) = χ(−1) χ(p)` (`twin_character`) and on `ℚ(ζ_{2K})` the two Frobenius elements are complex conjugates (`twin_conj`). The group `𝔽_{p+2}ˣ` has `K` elements (`split_circle`); in `𝔽_{p²}` the elements that Frobenius inverts are the `K`-th roots of unity, `K` of them (`compact_circle`, `card_compact_circle`). At a twin pair `p ≥ 5` (`twin_seven_fields`): `√3` gives both twins the same symbol; `√−3` gives `−1` then `+1`; `i` gives opposite symbols; `√2`, `√6` give the same exactly when `4 ∣ K`, and `√−2`, `√−6` exactly when `4 ∤ K`. ym_gap's self-dual point of `ℤ_N`, `x_N = (√N − 1)/(√N + 1)` (`x₂ = 3 − 2√2` the cusp, `x₃ = 2 − √3` the gauge field's Hagedorn point on `[111]`, `x₅ = φ⁻²` the point of `su(1,1|1)`), exists modulo `p` exactly when `N` is a square modulo `p` (`bisectorPoint_iff_jacobi`); a twin pair has `x₃` at both twins or at neither, `x₂` so exactly when `4 ∣ K`, `x₅` so exactly when `5 ∣ K` (`twin_bisector_points`, `twin_golden_point`). `6, 12, 18, 30, 60, 138, 240` are twin middles (`twin_middles`); at `240`, the kissing number of dimension 8, the pair `239, 241` has all three points at both twins (`e8_twin`). Not proved: that a particle or a force sits at a twin middle; the infinitude of the pairs.

**A twin prime pair on `ℚ(√2)`, `ℚ(√−2)` and `ℚ(i)`** (join 860, `RH.TwinFq`, `TwoFields.lean`). In `Gal(ℚ(ζ₈)/ℚ)` the step `n ↦ n + 2` is `×3` for `n ≡ 1 (mod 4)` and
`×(−1)` for `n ≡ 3 (mod 4)` (`twin_step_frobenius`). For primes `p`, `p + 2`: `2^{(p−1)/2} ≡ χ₈(p) (mod p)` and `(−2)^{(p+1)/2} ≡ χ₈(p) (mod p + 2)`, one sign
(`twin_frobenius_signs`); and the members are norms from two of the three fields, in the order `√−2`, `√−1`, `√2` as `p` runs through `3, 5, 7 (mod 8)`
(`twin_pair_walks_fields`, from `RH.RootTriangle.exists_sq_sub_two_sq`, `RH.CongruentNumber.exists_sq_add_two_sq`). Over `𝔽_q`, `tf(−2 − n) = χ(−1) tf(n)`
(`tf_exchange`): exchanging the pair exchanges the two nodes and costs the character of `ℚ(i)`.

**Some even `h ≤ 246` is a difference of primes infinitely often** (join 848, `RH.BoundedGaps.exists_polignac_le_246`): the pigeonhole principle on `prime_gap_le_246`.
The twin prime statement is the case `h = 2` (`twinPrimeStatement_iff_polignac_two`).

**Many primes close together, in any class** (join 1020, `RH.PrimeClusters`, `Vendor/Whole/Jan02/PrimeClusters/`). The Maynard–Tao theorem, with no hypothesis: for every `m` there is
`k` such that every admissible set of `k` or more numbers, moved by infinitely many `n`, holds `m` primes (`maynard_tao`), and `n` may be kept in a class (`maynard_tao_class`). The sieve is
DeepMind's Lean, ported; what it asks for is Bombieri–Vinogradov, and the tree's error for primes in progressions gives that in a page (`thetaBombieriVinogradov`). The set can be taken with
all its members divisible by any `q`, and then the primes lie in one class and their differences in `qℤ`: for `a` prime to `q`, bounded intervals hold `m` primes `≡ a mod q` past every
bound (`primes_together`, `bounded_gaps_class`), and some multiple of `q` is a difference of primes infinitely often (`polignac_multiple`), so infinitely many numbers are
(`polignac_infinite`). Which ones is not said; for `h = 2` a set of two members is too short.

**Prime k-tuples of monic quadratics** (join 850, `RH.PrimeTuples`, `Vendor/Whole/Jan01/PrimeTuples/`). For distinct shifts `αᵢX + βᵢ` and odd `q ≥ 16k²`,
the monic quadratics `f` with every `f + αᵢX + βᵢ` irreducible number `N` with `|2ᵏ N − q²| ≤ 2ᵏ q (8k(⌊√q⌋ + 1) + k² + k)` (`prime_tuples_quadratic`), so
`N ~ q²/2ᵏ` (`prime_tuples_quadratic_limit`): the Hardy–Littlewood tuple conjecture over `𝔽_q[t]` in degree 2, Bary-Soroker's theorem at `n = 2`. An irreducible
quadratic is one whose discriminant is a non-square, so a prime tuple is a tuple of non-residues; Weil's bound for products of distinct linear factors
(`charSum_linear_prod`) counts those (`nonsqCount_bound`). For constant shifts `N = q · #{z : every z − βᵢ a non-square}` exactly (`tupleCount_const`), and for
three, `8N = q(q − 3 − χ(β₁ − β₀)L(m) − Σᵢ ∏ⱼ (1 − χ(βᵢ − βⱼ)))` with `L(m) = −a_q` of Legendre's curve (`prime_triples_quadratic`). 
**Prime k-tuples in every degree** (join 883, `RH.PrimeTuples.prime_tuples_every_degree`, `Vendor/Whole/Jan01/PrimeTuples/Assembly.lean`). For characteristic
`p > n ≥ 2` and distinct shifts `h₁, …, h_m` of degree `< n`, the monic `f` of degree `n` with every `f + hᵢ` irreducible number `N` with
`|nᵐ N − qⁿ| ≤ ((m²n + 1)((n!)ᵐ + nᵐ + 1) + 10m²n^{m+2}) q^{n−1} √q`, for every `q`: Bary-Soroker's theorem. Split `f = f_a + t` into lines. On a line the
count is a Chebotarev count on the splitting field `M` of `∏ᵢ(gᵢ + t)` over `𝔽̄_q(t)`: a Galois element `τ` with `ψ^*W = τW` at a place over `t = c` is the
inverse Frobenius on the residues of the roots, so it is an `n`-cycle on every block exactly when every `gᵢ + c` is irreducible (`frobenius_class_count`).
Each such count is within `2g√q` of `q + 1` (`twisted_weil`: P2M's Weil bound on the twisted model, built by Galois descent), and `2g ≤ (m²n + 1)|G|` by
Riemann–Hurwitz (`genus_familyCover_le`). On the lines where ChowlaMany's `PhiMany` does not vanish the discriminants are squarefree and coprime, every
inertia group is one transposition, a tame cover of the line is generated by its inertia (`closure_stabilizers_eq_top`), and the group is all of `S_nᵐ`
(`line_full`), so the class is `((n−1)!)ᵐ` of `(n!)ᵐ`. The other lines are at most `10m²n² q^{n−2}` (Schwartz–Zippel). Route and parts:
`dag/plans/2027-01-01_prime_tuples_every_degree.md`.

**Every odd `q`** (join 893, `RH.PrimeTuples.prime_tuples_odd`, `Vendor/Whole/Jan01/PrimeTuples/DirAssembly.lean`). The same count holds in every odd
characteristic, with `|nᵐ N − qⁿ| ≤ ((2m²n + 1)((n!)ᵐ + nᵐ + 1) + 16(m+1)²n^{m+2}) q^{n−1} √q`. Along the constant term the point `t = ∞` is wild when
`p ∣ n`; the lines here run along `v = X^{n−1} − 1` (or `X^{n−1} − X`), `f = f_a + t·v`. At `t = ∞` the roots tend to the `n − 1` distinct roots of `v`
and to one root at infinity, so `∞` is unramified (`dir_stabilizer_infty`), the fixed field of the finite inertia is unramified everywhere and so is
`𝔽̄_q(t)` (`closure_stabilizers_eq_top_of_unramified`), and on the lines off a nonzero `Φ` (`dir_good_lines`) every inertia group is one transposition:
the group is `S_nᵐ` (`dir_line_full`) and `2g ≤ 2m²n|G|` (`dir_genus_le`). Route: `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`.

In characteristic 2 the same count holds for every `n ≥ 3` (join 927, `RH.PrimeTuples.prime_tuples_char_two`): there `W = g'v + gv'` is a square, the
generic Morse conditions are read through the Hasse derivative (`dir_good_lines_two`), and the genus bound `dir_genus_le_two` holds with wild
ramification. Degree 2 in characteristic 2 has density `2^{−r}`, `r` the rank of the shifts' trace conditions, not `2^{−k}`.

**Prime pairs at almost every gap** (join 928, `RH.AlmostEveryGap`, `Vendor/Whole/Jan01/AlmostEveryGap/`). The pair count at gap `h` is the
`h`-th harmonic of the intensity of the prime wave `S(α) = Σ Λ(n)e(nα)` (`harmonic_eq`). The bright fringes at `a/q` carry `μ(q)/φ(q)` times the flat
wave (`bright_fringe`, from the tree's GRH through Gauss sums), and their share of gap `h` is the singular series
`𝔖(h) = 2C₂ ∏_{p∣h, p>2} (p−1)/(p−2)` (`singSeries_even`); off the fringes `|S| ≤ C x^{7/8} log⁴ x` (`faint_background`). So
`Σ_{h ≤ x} (Σ Λ(n)Λ(n+h) − 𝔖(h)(x − h))² ≤ C x^{11/4} log¹⁶ x` (`almost_every_gap`), and past `2⁴¹` all but `C x^{3/4} log¹⁶ x` of the even gaps
`h ≤ x/2` occur among the primes below `x` (`prime_pairs_almost_every_gap`). It does not name a gap: the faint part's phase at one harmonic is the
parity step.

On the shtuka of `ℤ` (join 967, `FreyLegs`): a pair at an even gap `h` is exactly the Frey shtuka of `n + h = n + h` (`freyMod`) with two simple legs off
the primes of `h` (`pair_iff_two_simple_legs`); its degree is twice that of the two-leg shtuka of `E₈^{k+1}` plus `log 16h²`, and `Λ(n)Λ(n + h)` is the product
of the prime measure's atoms at the two closed orbits. The twin parity `μ(n)μ(n + 2)` is `(−1)` to the number of legs off `2` (`nodeSigns_eq_legs`), even as
often as odd (`legs_parity_average`): the shtuka's sign sees the legs mod 2, and two legs have the sign of four.

Open: characteristic 2 in degree 2 (density `2^{−r}`; the statement is fixed in `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`), degree `≥ 3` being join 927 and degree 4 for `q ≡ 1 mod 4` join 876; twin primes among the whole numbers (`RH.TwinPrime.TwinPrimeStatement`) and the prime k-tuples conjecture, whose first case it is, of which only `6 ∣ p + 1` past `(3, 5)` is proved
here (`six_dvd_succ_of_twin`). The whole numbers lack a lower bound for `Σ Λ(n) Λ(n + 2)`: every folder was searched
for one by the mathematics on 2027-01-01 and none is there (`dag/plans/2027-01-01_twin_primes_next.md`).

## The counts of one short step give every zero (join 749, 2026-12-31)

Take a smooth step along the line of `ℤ` that lasts as short a time as you like. Its `n`-th count, what the line returns after exactly `n` steps, is `μⁿ + νⁿ − Σ_ρ m_ρ Â(ρ)ⁿ` (`RH.ShortCounts.count_law`): the shape of `#E(𝔽_{qⁿ}) = 1 + qⁿ − (αⁿ + βⁿ)`. For a well chosen step the counts from `n = 2` on give every value `Â(ρ)` with the multiplicity of the zero `ρ` (`short_counts`), while the first `log 2 / a` counts see no prime. The statement is OpenAI's, for their curve; here it is for `ζ`, with no hypothesis.

## Classical theorems first proved in Lean here

Mathlib at the version used here had none of these.

- Hardy's theorem: infinitely many zeros of `ζ` on the critical line (`RH.Hardy.hardy_zeta`); Jacobi's count of the
  sums of four squares, through the Hurwitz order (`RH.DLadder.Four.jacobi_four_squares`); the classification of the
  connected positive definite simply-laced diagrams for every number of nodes
  (`RH.WittRoots.Diagram.good_of_connected_posDef`); Soundararajan's bound on the mass of a Hecke wave in the cusp
  (`noEscape`); Gauss's sign of the quadratic Gauss sum at every odd prime (`gaussSign`); the completed
  symmetric-square `L`-function of a Maass wave of level one is entire, by Shimura's integral (`symSqEntire`, for the
  odd waves). Mathlib at this pin has none of them (for four squares, existence only; for the Gauss sum, its square
  only).

## OpenAI's comparator statements in their words (1 January, join 918)

Three of OpenAI's comparator statements are theorems here, word for word: the Riemann hypothesis for the `L`-function of every elliptic
curve over `ℚ` (`RH.ChallengeJoins.riemann_hypothesis`), no Landau–Siegel zero (`exists_absolute_real_zero_gap`), and no Dirichlet zero
right of `7/8` (`LFunction_ne_zero_of_seven_eighths_lt_re`). Each is a corollary of the tree's BSD cone or GRH.

## Strong BSD over number fields, named (1 January, join 921)

OpenAI's strong Birch and Swinnerton-Dyer statement for every abelian variety over every number field is named on the tree's own
abelian varieties (`RH.NumberFieldBSD.NumberFieldBSDStatement`); from it, `ord_{s=1} L(A, s) = rank A(K)`, Ш finite, and
`L(A, 1) ≠ 0` exactly when the rank is `0`. The bridge to the tree's elliptic curves over `ℚ` is open.

## Erdős 978 (ii) and (iii) (1 January, join 924)

For every irreducible `f ∈ ℤ[X]` of degree `k > 3`, not a power of 2, with no fixed `(k − 2)`-th power divisor, `f(n)` is `(k − 2)`-power-free
for infinitely many `n`; and `n⁴ + 2` is squarefree for infinitely many `n` (`RH.PowerFreeValues.Erdos978.erdos_978_parts_ii`, `_iii`, in
Formal Conjectures' words), on OpenAI's power-free values (`AllDegrees`).

## Half the odd numbers carry the twin Frey chain (1 January, join 937)

At least half of the odd `n` have `n(n + 2)` squarefree (`RH.TwinSquarefree.twin_squarefree_count`), and at each of them the twin parity
`μ(n)μ(n + 2)` is `±1` and is the product of the node signs of the twin Frey curve `y² = x(x − n)(x + 2)` (`twin_nodes_count`); with the
classical local root numbers it is the parity of that curve's rank for infinitely many `n` (`twin_rank_infinite`).

## Erdős 145, 208, 367, 935 (1 January, join 957)

In Formal Conjectures' words: the moments of the gaps between squarefree numbers converge for every exponent `α ≥ 0` (Erdős 145, open
there) and the gaps are `≪ s_n^ε` (208 (i)), on Alpöge's project-05 statement; the powerful part of a product of consecutive integers is
at most `n^{2+o(1)}` (367 (i), 935 (i), (iii)), on the tree's abc with Formal Conjectures' cited abc implications (`RH.AbcErdos`).

## Lerch's formula, whole (1 January, join 981)

`∂_s ζ(0, a) = log Γ(a) − ½ log 2π` for `0 < a < 1` (`RH.Lerch.lerch_formula`), from OpenAI's regularised determinant `√(2π)/Γ(z)` of the
sequence `z, z + 1, …`, ported and joined to Mathlib's Hurwitz zeta function. With it the derivative at `0` of the L-function of every
periodic function that vanishes at `0`, odd characters included (`hasDerivAt_LFunction_zero`).

## The periods of an imaginary quadratic field are Gamma at the fractions (2 January, join 988)

For `K` of discriminant `−d`, `d > 4`, with Kronecker character `χ` and a point `τ_c` of each ideal class,
`∏_c 4π √d · Im τ_c · |η(τ_c)|⁴ = ∏_{a mod d} Γ(a/d)^{χ(a)}` (`RH.GammaPeriods.prod_eta`, no hypothesis; at 167, `prod_eta_167`): Alpöge's
Chowla–Selberg theorem at `s = 1`, carried to `s = 0` by Hecke's equation for `K` over Riemann's for `ℚ`, where Lerch's formula reads it.
On the way `L(χ, 0) = h` (`LFunction_zero`). At `d = 4`, `L′(χ₄, 0) = log(Γ(¼)²/(2π√2))` (`RH.Lerch.odd_four`), so the period of
`y² = x³ − x` is `2√π · exp L′(χ₄, 0)` (`epochPeriod_eq`).
