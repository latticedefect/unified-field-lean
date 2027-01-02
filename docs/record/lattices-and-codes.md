# Lattices, codes and the shtuka’s ranks

Even unimodular lattices, their Hecke steps, the codes under them, and what is known at ranks 16, 24 and 32.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [The shtuka over ℚ](https://latticedefect.github.io/unified-field-lean/shtuka.html), [Codes: Hamming, Fano, Golay](https://latticedefect.github.io/unified-field-lean/codes.html), [Strings and M-theory](https://latticedefect.github.io/unified-field-lean/strings.html), [The doubling, the jitterbug, E₈](https://latticedefect.github.io/unified-field-lean/unfold.html).

**On this page**

- [A shtuka over ℚ](#a-shtuka-over-ℚ)
- [The lattices in 2, 4, 8, 16 and 32 dimensions are one lattice doubled four times](#the-lattices-in-2-4-8-16-and-32-dimensions-are-one-lattice-doubled-four-times)
- [The lattices](#the-lattices)
- [The lattices from one bit](#the-lattices-from-one-bit)
- [One inversion, from the universe to the codes to a + b = c](#one-inversion-from-the-universe-to-the-codes-to-a--b--c)
- [The states of the tower are classified: one, two and twenty-four](#the-states-of-the-tower-are-classified-one-two-and-twenty-four)
- [At rank 16 the gap is 691 times a count, and so is the mass](#at-rank-16-the-gap-is-691-times-a-count-and-so-is-the-mass)
- [The mass formula divides the gaps](#the-mass-formula-divides-the-gaps)
- [At rank 24 Leech is the one state with no roots, and it is the densest](#at-rank-24-leech-is-the-one-state-with-no-roots-and-it-is-the-densest)
- [Hecke's theorem at every rank](#heckes-theorem-at-every-rank)
- [The spectrum of a space is blind to the step; the spectrum of the step is not](#the-spectrum-of-a-space-is-blind-to-the-step-the-spectrum-of-the-step-is-not)
- [At rank 32 the doubling and Frobenius split](#at-rank-32-the-doubling-and-frobenius-split)
- [BW₃₂ is the tree's rootless lattice, with its 5-qubit Clifford symmetry](#bw-is-the-trees-rootless-lattice-with-its-5-qubit-clifford-symmetry)
- [A qubit circuit's price: one-qubit gates are free, a two-qubit gate costs one wire](#a-qubit-circuits-price-one-qubit-gates-are-free-a-two-qubit-gate-costs-one-wire)
- [The Frobenius equation at rank 32, on every eigen-system theta sees](#the-frobenius-equation-at-rank-32-on-every-eigen-system-theta-sees)
- [Eichler's commutation relation in degree one, proved from the lattices](#eichlers-commutation-relation-in-degree-one-proved-from-the-lattices)
- [Eichler's relation in degree g, and CountCL as the Schottky form](#eichlers-relation-in-degree-g-and-countcl-as-the-schottky-form)
- [The D₄-frames of E8 ⊕ E8 and D16⁺, and CountCL from the Ikeda input alone](#the-d-frames-of-e8--e8-and-d16-and-countcl-from-the-ikeda-input-alone)
- [Theta functions, and what the plane forgets](#theta-functions-and-what-the-plane-forgets)
- [The numbers of the cascade are counts](#the-numbers-of-the-cascade-are-counts)
- [The fold of E8, and McKay's correspondence](#the-fold-of-e8-and-mckays-correspondence)
- [E8 and Ramanujan's τ](#e8-and-ramanujans-τ)
- [One change at the prime 2, on the Gaussian integers, the Hurwitz quaternions and the octavians](#one-change-at-the-prime-2-on-the-gaussian-integers-the-hurwitz-quaternions-and-the-octavians)
- [The eight of E₈: three colours and time, each with a sign, and the projection into time](#the-eight-of-e-three-colours-and-time-each-with-a-sign-and-the-projection-into-time)
- [The projection is the relative difference of the dimensions](#the-projection-is-the-relative-difference-of-the-dimensions)
- [The seed: ten glued triangles, shell 55 and spin 11/2](#the-seed-ten-glued-triangles-shell-55-and-spin-112)
- [Theta series on Γ₀(N): Schoeneberg's theorem, and eleven weight-3 forms at 167](#theta-series-on-γn-schoenebergs-theorem-and-eleven-weight-3-forms-at-167)
- [Half a fibre: the surface of nine points and the star (2 January, join 1121)](#half-a-fibre-the-surface-of-nine-points-and-the-star-2-january-join-1121)
- [Objects the tree had written twice](#objects-the-tree-had-written-twice)
- [Classical theorems first proved in Lean here](#classical-theorems-first-proved-in-lean-here)

## A shtuka over ℚ

A candidate definition: a lattice changed at one prime, balanced in degree with infinity as a place, with a Frobenius
equation. It holds with no hypothesis at ranks 2, 4 and 8 (`RH.HurwitzShtuka.doubling_run`,
`RH.AbsoluteShtuka.e8Shtuka`). The Frey curve's discriminant is the unbalanced case, and Szpiro's inequality is the
bound on its imbalance (`frey_szpiro_legs`).

## The lattices in 2, 4, 8, 16 and 32 dimensions are one lattice doubled four times

`ℤ²`, `D₄`, `E₈`, and the Barnes–Wall lattices `BW₁₆` and `BW₃₂` stood in the tree as five constructions. Each is the
double of the one before (`RH.DoublingLadder.doubling_ladder`): two vectors whose difference lies in the flipped
lattice, where the flip `(a, b) ↦ (a + b, a − b)` done twice is multiplication by 2. One proof covers the four steps:
in binary, a rung is a polynomial of degree 1 in the first digit and 3 in the second, and the flip lowers both by one.
The shortest vectors of a double are the flipped shape twice and the pairs that differ by a flipped vector, and
nothing else (`dbl_shell`); each has a full frame of `2n` partners, so 4, 24, 240, 4320, 146880. Two digits stop being
enough at 64 (`step_stops`). It is drawn in the
[viewer](https://latticedefect.github.io/unified-field-lean/unfold.html). Nothing here joins this flip to the flip of
a hole's horizons.

## The lattices

`ℤ`, `ℤ²`, `D₄`, `E8`, the Leech lattice and a tower to rank `8·4ⁿ` are built from the swap of the hole's two
horizons, by tensoring and gluing (`RH.InversionPath.inversion_path`), and the gluing rule is the parity rule of gauge
flux at a face (`four_cubes_glue`). The first way `E8` fails to be round is Ramanujan's `τ(n)`
(`RH.LisiTriality.e8_defect_eq_tau_all`).

## The lattices from one bit

Tensoring the bit `0, 1, 2, 3` times gives `ℤ`, `ℤ²`, `D₄`, `E8`, with `2, 4, 24, 240` shortest vectors, and with the
form `½ x·y` the determinant is one exactly at three (`RH.CodeDescent.units_tower`, `latDet_eq_one_iff`). Three copies
of `E8` glued by a twist form an even unimodular lattice of rank 24 with no roots, and the fivefold turn of `E8` is
such a twist while its threefold and sixfold turns are not (`RH.Turyn.leech_from_three_E8`,
`RH.InversionPath.fiveTurn_isTurynTwist`). Four copies on the corners of a square give an even lattice of rank 32,
determinant ±1, no roots; the twist drops out; the same step builds `E8` from four planes; it repeats to rank `8·4ⁿ`
with the shortest vector doubling each time; and its corner rule is the parity rule of four SU(2) fluxes meeting at a
face of the four-dimensional lattice (`twist_drops_out`, `cA_plane`, `e8_tower_min`, `four_cubes_glue`). For every
prime `p ≡ 7 mod 8` the quadratic residues give an even unimodular lattice of rank `p + 1`
(`RH.PrimeLadder.qr_evenUnimodular`).

## One inversion, from the universe to the codes to `a + b = c`

`r ↦ a²/r` exchanges the two horizons of any hole. The same map is the swap of the two sheets of Boyle and Turok's
universe, the Frobenius swap `α ↦ q/α`, and the shift of a bit: the rows of OpenAI's one-bit tensor are exactly the
characters of that swap (`RH.InversionPath.hole_is_inversion_character`). In the field with eight elements it is the
twist that turns three Hamming codes into the Golay code, its transform is a Kloosterman sum, and each value counts
the points of a curve within Hasse's bound (`golay_twist_counts_points`, `golay_twist_hasse`). On the modulus `−B/A`
its quotient is the Frey curve of `A + B = C`, and in every odd characteristic the supersingular curves are exactly
Frey curves at the roots of Deuring's polynomial (`frey_is_sheet_quotient`, `ss_cells_are_frey`).
`RH.InversionPath.inversion_path` states the chain as one theorem of 44 parts.

## The states of the tower are classified: one, two and twenty-four

Every even unimodular lattice of rank 8 is `E8`; of rank 16 it is `E8 ⊕ E8` or `D16⁺`; of rank 24 it is exactly one of
24 lattices, over `ℚ` and over `ℝ` (`mordellRank8`, `wittRank16`, `RH.NiemeierClasses.niemeier`, `niemeierR`). The
proofs have a theta half and a root half. The theta series with a harmonic weight is a cusp form of a weight in which
there is none, so the roots are a spherical design and every root sees the same number of roots (`design_of_goodLat`,
`roots_eq_of_root`). Then the roots are classified by their diagrams, and for that the tree proves that the connected
positive definite simply-laced diagrams are `A_k`, `D_k`, `E₆`, `E₇`, `E₈`, for every number of nodes
(`RH.WittRoots.Diagram.good_of_connected_posDef`). These are the states the step acts on, a 1 × 1, a 2 × 2 and a 24 ×
24 matrix at each prime, and at ranks 8 and 16 the tables are the genera of the actual lattices with every clause a
theorem (`isGenusOfLattices_rank8`, `RH.PlaneJoins.isGenusOfLattices_rank16`).

## At rank 16 the gap is 691 times a count, and so is the mass

From Kneser's count and reciprocity alone, at every prime the walk between `E8 ⊕ E8` and `D16⁺` has the constants as
its only vacuum and the spectrum `{0, 691 t(p)}`, `t(p)` a count of neighbours (`massGap16_of_ward`). Reciprocity is
proved by double counting, with no group order computed (`recip_lattices`, `aut_ratio`). Siegel's mass formula holds
for the actual lattices with no analysis: `1/|Aut(E8 ⊕ E8)| + 1/|Aut(D16⁺)| = 691/277667181515243520000`
(`mass_formula_rank16_value`). The one input left at rank 16, `CountCL`, is exactly the statement that this gap is
`(1 + p + p² + p³)(1 + p¹¹ − τ(p))`, and under it Ramanujan's `τ(p)` is read off one count of lattices
(`countCL_iff_gap`, `tau_of_count`). At `p = 3` the count is made from the lattices themselves: `E8 ⊕ E8` has 4147200
neighbours in the class of `D16⁺`, which is what Chenevier and Lannes's formula
`405 (1 + 3 + 9 + 27)(1 + 3¹¹ − τ(3))/691` gives (`genusNbr_three`).

## The mass formula divides the gaps

For any reciprocal gluing of a genus of lattices, the numerator of Siegel's mass divides the product of the gaps
(`RH.ShtukaMassLaw.mass_dvd_cuspDet`). At rank 16 that numerator is 691: with Kneser's row sums and Chenevier and
Lannes's eigenvalue as hypotheses, reciprocity gives `691 ∣ 1 + p¹¹ − τ(p)` for `p ≢ −1 mod 691` (`rank16_ramanujan`).
At every prime, with no hypothesis, Ramanujan's congruence is `RH.RamanujanBlock.ramanujan_691_prime`, from modular
forms.

## At rank 24 Leech is the one state with no roots, and it is the densest

From Leech a step at 2 leaves to the Golay lattice in 8292375 ways, and the Golay lattice returns in `2²⁴/2¹² = 4096`
ways, one for each pattern of signs modulo the Golay code; Kneser's reciprocity `8292375 |Aut N(A₁²⁴)| = 4096 |Co₀|`
has both counts from the lattices (`leech_row_golay`, `nbrS_eq_iff`, `isoNbrs_ncard`, `reciprocity_lattices`). Of the
24 lattices, the lattice packing reaches the optimal density exactly for the rootless one; a lattice with roots is at
most `2⁻¹²` of it (`niemeier_optimal_iff`, `density_lt_of_rooted`). OpenAI's linear-programming bound is exact in
dimensions 8 and 24, attained by the magic functions of Math Inc's proofs (`linearProgram_eight`,
`linearProgram_twentyFour`). The kissing number in dimension 8 is at most 240 by Delsarte's polynomial run on the
tree's own counting step (`kissingNumber_eight_le`), and the 240 roots of `E8` are a spherical design of strength
exactly 7 (`e8_isDesign_iff`).

Optimality forces a lattice. Every lattice of `ℝ²⁴` of covolume 1 has a nonzero vector of length at most 2, and only the
Leech lattice has none shorter (`RH.HermiteJoin.hermite_twentyFour_unimodular`, `min_two_iff_leech`); in `ℝ⁸` the bound
is `√2` (`hermite_eight_unimodular`). With `E8` and Leech at the bounds, these are Hermite's constants `γ₈ = 2` and
`γ₂₄ = 4`, from Math Inc's two proofs. The centres of every optimal periodic packing of `ℝ²⁴`, in general several translates
of a lattice, are one translate of a rotated, scaled Leech lattice (`optimal_centers_lattice`). In the bootstrap paper's twin
problem, read with the spectrum a charge lattice, a theory with four or twelve `U(1)` currents has a primary at `Δ ≤ 1` or
`Δ ≤ 2`, and at `c = 12` only a charge lattice isometric to Leech is at the bound (`twin_gap_four`, `twin_extremal_four`, `twin_gap_twelve`, `twin_extremal_twelve`); on the throat, which is the same Gaussian sum, the Leech throat is the unique
minimum over the lattices of covolume 1 at large dilation (`latThroat_eq_twinZ`, `leech_throat_cold_iff`). In `ℝ⁸` too the bound is reached by `E8` alone, up to isometry (`e8_extremal_iff`): at the optimum the
magic function vanishes on every lattice vector, past `√2` it vanishes only at even squared lengths, so the lattice is even,
and Mordell's theorem makes it `E8`. The free-boson theory on `E8` is solved: its partition function is `E₄(iβ)` with `240 σ₃(n)` states at
`Δ = n`, and its Mellin transform in the temperature is the ladder's rung 8, `ζ(w) ζ(w − 3)` (`RH.HermiteJoin.twinZ_e8_eq_E4`,
`e8_spectrum`, `twinZ_e8_mellin_zeta`, through the tree's `RH.E8Absorption` bridge). The Lehmer question has the same shape at rank 24. The 196560 minimal vectors of Leech are a spherical 11-design and not a
12-design (`RH.LeechDesigns.minQ_isDesign_iff`); every Leech shell kills the isotropic weights of degree `≤ 11`, and in
degree 12 its sums are a constant times `d₂(m)`, the coefficients of `Δ²`, so a shell is an isotropic 12-design exactly when
`d₂(m) = 0` (`isIsoDesign_twelve_iff`; degrees 13, 14 and 15 vanish on every shell, `leech_isoForm_eq_zero`), as an `E8` shell is an 8-design exactly when `τ(n) = 0`. `Δ²` is the difference of
the two `T₂`-eigenforms of weight 24 over `ℚ(√144169)`, divided by `24√144169` (`heckeT_two_eq`, `sub_eq_smul_deltaSq`), so the Lehmer-type statement for `Δ²` is that
they share no coefficient past `q¹` (`lehmerDeltaSq_iff_eigen`, and at one shell `isIsoDesign_twelve_iff_eigen`); it holds for `2 ≤ m < 50` (`lehmerDeltaSq_lt_fifty`). And on an infinite set by parity: `τ(n)` is odd exactly at the odd squares, so `d₂(m)` is odd exactly at `m = 2k²` with `k` odd (`tauZ_zmod_two`, `odd_d2Z_iff`), and no Leech shell `S_{2k²}`, `k` odd, is a 12-design (`not_isIsoDesign_twelve_two_mul_sq`): the classical congruence `Δ² ≡ Δ(q²)` mod 2, now proved here, on a set of density zero. The packing theorems are sign conditions on the imaginary axis, where `Δ` is positive; the designs and Lehmer's question are statements about single `q`-coefficients, which congruences reach and positivity does not. Mod 23 the coefficients of `Δ²` are Wilton squared, `η(z)²η(23z)²`, the `λ`-part of the tree's golden newform of level 23 (`d2Z_mod23`, `d2Z_golden_lt_fifty`), and the weight-24 Hecke polynomial at 2 is the golden polynomial `z² + z − 1` (`hecke_two_poly_golden_mod23`). And on the positive side, at every temperature: among the even unimodular lattices of `ℝ²⁴` Leech has the least heat-kernel energy `Ẑ − 1`, and only Leech (`RH.HermiteJoin.leech_twinZ_le_genus`, `twinZ_eq_leech_iff_isometric`); beyond the genus it is universal optimality, now in the tree from one named input, CKMRV's Lemma 6.2 (`RH.EnergyLP`, join 496): Leech is below every lattice of covolume 1 and every periodic configuration of density 1, for every Gaussian, Gaussian mixture and inverse power `r^{−2s}`, and only Leech (`twinZ_leech_le`, `twinZ_eq_leech_iff`, `leech_energy_le`, `leech_energy_unique`); the Epstein zeta function is least at Leech for every `s > 0` (`leech_epstein_le`). The LP bound for energy and its equality case are proved outright (`energy_ge`, `pair_eq_of_energy_eq`); the named input's own proof (CKMRV's kernel, Fourier identity and computer-assisted positivity) is open. And the packing function's special values are fixed by Poisson summation over the genus (`RH.KissingSlope`, join 511): for the dilation operator the identity on Leech sees only the kissing shell, `196560 · 2 f′(2) = −24`, so the dimension-24 function's `f′(2) = −1/16380` is the kissing number and conversely (`slope_from_kissing`, `kissing_from_slope`); on every even unimodular lattice with roots it forces `f(√2) = 𝓕f(√2)` and ties the data at the missing root shell `√2` to the `q²`-coefficient of `Δ`, from which Ramanujan's `τ(2) = −24` is read off (`phantom_eq_of`, `tau_two_relation_of`, `tau_two_from_magic`). On a self-dual lattice a `+1` Fourier eigenfunction has zero dilation charge (join 524, `dilation_charge_zero`; self-duality forces covolume 1, `covolume_eq_one_of_dual`): for the Gaussian this is the `d/4` law `Σ π‖v‖² e^{−π‖v‖²} = (d/4) Σ e^{−π‖v‖²}`, the crossing law at its fixed point (`quarter_law`, with 6 on Leech and 2 on E₈, `quarter_law_leech`, `quarter_law_e8`, `e8_dual`); for the dimension-24 eigenfunction `a` it gives `a′(2) = −a(0)/32760` (`aRadial_slope`), and from it, `f(0) = 1` and `𝓕f ≥ 0`, all three of Math Inc's slopes at the kissing radius, `f′(2) = −1/16380`, `a′(2) = −3456i/π`, `b′(2) = −8πi` (`slope_via_even_part`, `aRadial_slope_value`, `bRadial_slope_value`), with a Lean check that none of their contour-integral values is used. In dimension 8 the same law holds on `E₈` (join 529, `E8Slope.lean`): `g` and `𝓕g` vanish on `E₈ ∖ 0` (`g_e8_zero`, `fourier_g_e8_zero`), only the 240 contacts carry dilation, and `240 · √2 · g′(√2) = −8`, each contact `−1/30` (`e8_euler`, `gRadial_slope`, `euler_g_contact`, `kissing_slope_eight`): `N · r f′(r) = −d` at the first shell in both dimensions where the bound is sharp. Both are one theorem (join 538, `KissingLaw.lean`): on every lattice where the Cohn–Elkies bound is tight for `f`, `f` vanishes on the lattice and `𝓕f` on the dual (`tight_vanish`), and `Σ_{‖v‖² = m} (Ef)(v) = −d · f(0)` (`kissing_law`, `kissing_law_profile`); `leech_euler` and `e8_euler` are its instances, and the Leech one now uses no zero of `f`, `𝓕f`, `a` or `b`. Since Leech has a vector of every norm `2k ≥ 4` (join 545, `leech_shell_exists`), the law's zeros fill every sphere `‖x‖² = 2k ≥ 4`: `f`, `𝓕f` and `a` vanish there, with double zeros beyond the kissing radius, and `a`'s identity and the `τ(2)` relation no longer use Math Inc's zeros of `a` and `b`. The slope is the theta series' arithmetic (join 553, `SlopeArithmetic.lean`): on `E₈` it is `−ζ(−3)` (`e8_slope_zeta`); on Leech the kissing number is `(2/ζ(−11))(σ₁₁(2) − τ(2))` (`leech_kissing_zeta`, with the tree's `RH.ZetaLadder.leech_two_ladder`), so the slope quotient is `−ζ(−11)/1382 = −1/65520` (`leech_slope_zeta_u`). Zero dilation charge is the golden qubit's "definite in `Z`, unbiased in `X`" for the Fourier flip (join 561, `FlipLemma.lean`, `FlipDilation.lean`): one lemma, `flip_unbiased`, the functional form of the tree's `inner_fixed_odd_vendored`, gives `golden_energy_unbiased_from_flip` for the qubit and `dilation_charge_zero_from_flip` for the packing. On the modular curve dilating space is `BerryKeating.Modular.diagMat (2t)`, a geodesic translation, and the Fourier transform is `S` with weight `(τ/i)^{d/2}`, which the `d/2` of the dilation cancels (`fourier_reverses_flow`, `packing_modular_dictionary`).

## Hecke's theorem at every rank

For every even unimodular lattice of every rank, the rank is `8k` and the theta series is a modular form of weight
`4k` whose coefficients count the vectors (`hecke_every_rank`). It is a polynomial in `E₄` and `Δ`, with no `E₆`
(`theta_polynomial`). The counts in the first `n/24` shells decide every count, so two lattices of one rank with those
shells empty have one theta series (`theta_extremal`). At rank 32 every lattice with no roots has the theta series of
the Barnes–Wall lattice and exactly 146880 vectors of norm 4 (`RH.ThetaEveryRank.rootless32`). The plane forgets all
of this: a rootless lattice of rank 32 and its code lattice have theta series that differ by `64 E₄Δ`, and are one
lattice once the plane is added (`plane_forgets_theta32`).

## The spectrum of a space is blind to the step; the spectrum of the step is not

`E8 ⊕ E8` and `D16⁺` have one theta function, so their two tori have one spectrum, yet the step at 2 has the
eigenvalue 1800 on a function that tells them apart (`milnor_step`, `step_eigen`). At rank 24 each of the 23 theta
functions of the lattices with roots is Leech's plus the contact number of the lattice's packing times `Δ`, the
kissing number 196560 is `r(2) + 24 r(1)` in every class, and the theta function is Leech's exactly when the packing
is the densest (`thetaForm_eq_contact`, `thetaForm_coeff_kissing`, `thetaForm_eq_leech_iff_optimal`).

## Binary codes below the MRRW bound, and the kissing exponent (OpenAI's proof, compiled here)

How many binary words of length `n` can differ pairwise in at least `δn` places? The rate is bounded above by McEliece, Rodemich, Rumsey and Welch's
linear-programming bound (1977). OpenAI's proof, compiled whole in the tree (`Vendor/Whole/Dec24/MetricCodes`, 12 modules, 5,283 theorems, no `sorry`),
puts the rate strictly below it at every `δ` in `(0, ½)` (`MetricCodes.Johnson.main_binary_theorem`), and the kissing number in dimension `n` at most
`2^(0.39661 n)` for all large `n`, below Kabatiansky and Levenshtein's exponent (`eventually_kissingNumber_lt_published`), through a strictly decreasing
hierarchy of variational bounds from harmonic analysis on the sphere and the Johnson scheme (`main_general`, `strict_hierarchy`). Source: OpenAI, *Ten
Advances in Mathematics and Theoretical Computer Science* (2026). Nothing else in the tree uses it yet. [The page](https://latticedefect.github.io/unified-field-lean/codebound.html).

## At rank 32 the doubling and Frobenius split

Construction A of the Reed–Muller code `RM(2, 5)` and of the quadratic-residue code on the 32 points of the projective
line over `𝔽₃₁` are even unimodular lattices of rank 32 with one theta function, and they are not isometric; the codes
differ under every permutation of coordinates (`rank32_lattices_not_isometric`, `rank32_codes_differ`).

## BW₃₂ is the tree's rootless lattice, with its 5-qubit Clifford symmetry

Construction D on the Reed–Muller codes, `RM(1, 5) + 2RM(3, 5) + 4ℤ³²`, turned by `X + Z` on any one qubit (`√2` times
the Hadamard gate), is exactly Koch and Venkov's `L32rm`, glued from `RM(2, 5)` (`RH.BW32Clifford.J_bwD`): the rank-32
lattice whose 146880 vectors the tree counted and whose 3617 lock it put on the line is the Barnes–Wall lattice. Every
permutation of the coordinates that keeps the code, and every sign change along a codeword, is a symmetry of every
Koch–Venkov lattice (`glueL_perm`, `glueL_sign`); at `RM(2, 5)` these are the parabolic part of Nebe–Rains–Sloane's
Clifford group: the 5-qubit Pauli group, faithful, with the commutation rule of `2₊^{1+10}`, the diagonal Clifford
gates `(−1)^{q(x)}` for every `q ∈ RM(2, 5)`, and `AGL(5, 2)`. The two-qubit Hadamard `h ⊗ h = J₀J₁/2` is a symmetry
because the identity holds at two qubits, `h ⊗ h (J₁d) = J₀d` (`hh_mem`); it exchanges `X` and `Z`. `J₀(L32rm)` is a
copy of `√2·BW₃₂` strictly between `2L32rm` and `L32rm`, the same for every qubit and fixed by the Pauli group and by
`h ⊗ h` (`flag_eq`, `flag_pX`, `flag_hh`, `ones_not_flag`). All of it from degree on the cube, with no computed
certificate. The tree's `L32qr` has the same theta series and is not BW₃₂ (the catalogue's `Λ(QR)`,
`|Aut| = 2²¹·3·5·31` against `2³¹·3⁵·5²·7·17·31`; the orders are the catalogue's, not proved here).

## A qubit circuit's price: one-qubit gates are free, a two-qubit gate costs one wire

Put `n` qubits at points, qubit `i` at the site `σ i`, and give their states OpenAI's prices of placed tensors, the functionals the proof of
the Riemann hypothesis is built on. A layer of one-qubit gates whose entries are integral at the place never raises a price
(`RH.CircuitPrice.price_layer_le`); the code transform of the code chain is the Hadamard gate on every qubit (`code_eq_layer`), so
`RH.OpenAIERH.Tensor.price_walsh_le` is a case. A two-qubit gate `Σ_{r<m} A r ⊗ B r` with integral terms raises a price by at most the price
of a wire with `m` letters between its two sites (`price_two_le`): the gate factors through that wire. With a direct-sum law of width `W` the
wire costs `W {σ j, σ k} · log m` (`price_two_le_width`), so a circuit raises a price by at most the sum of its wires (`price_run_le`). For
every cold price, over any field and with no condition on the gates, that sum is `log 2` times the length of each controlled gate, `log m`
times in general (`cold_run_le`). The bound is exact: the Hadamard gate and a controlled NOT make the Bell pair from the vacuum, and the Bell
pair costs exactly one wire (`run_bell`, `price_bell_width`, `bell_attains`). So every circuit that makes a Bell pair has length at least
`log 2` times the distance between its qubits (`bell_needs_length`), and one-qubit gates never make one between distinct points
(`no_bell_from_layers`, over `ℚ`, from `ColdPrice.exists_pf`). Gates are any matrices; nothing is said at the real place. Open: the RH proof's
own circuit (`Resonance.Fork`, products of signals split by direction) is not a circuit of `2 × 2` gates and is not priced here.

Many pairs. OpenAI's price is additive over tensor products (`FlexPrice.val_tpi`) and prices one shared bit on two sites (`Price.val_wire`);
on qubits a shared bit is a Bell pair. So `m` disjoint Bell pairs cost exactly the sum of their `m` wires (`RH.CircuitPrice.Pairs.price_bells`),
every circuit that makes them costs at least that (`bells_need_cost`), on the plane at least `log 2` times the sum of their distances
(`bells_need_length`), and when each spans at least `d`, at least `m · d · log 2` (`pairs_across`). The other pair results were proved already,
in OpenAI's files: two pairs that meet at a site give the long pair (`wire_triangle`, entanglement swapping), and crossing pairs on a square
cannot be traded for planar wires (`Tropical.Square.tx`). Open: the matching circuit for `m` pairs.

Swapping. OpenAI's `FlexPrice.wire_triangle` (a wire `a–c` costs at most `a–b` plus `b–c`) is proved by contracting the two ends that meet at
`b`. On qubits that contraction is a gate, `Σ_r |0⟩⟨r| ⊗ |0⟩⟨r|` on the two middle qubits, the projection onto the Bell pair; it takes the
pairs `(a, b)`, `(b', c)` to the pair `(a, c)` (`RH.CircuitPrice.run_swap`). Inside one site it costs nothing (`val_wire_self`,
`swap_cost_zero`), so the long pair costs at most the two short ones (`price_swap`), and this is OpenAI's lemma at one bit
(`wire_triangle_of_swap`, `wire_triangle_openai`). The swap kept here is the projected one: one outcome of a Bell measurement, not unitary.

The unitary swap. Replace the projection by the coherent Bell measurement: a controlled NOT from `b` to `b'` and the Hadamard gate on `b`,
inside the swap site, then the corrections `X^{b'}` and `Z^{b}` on `c`. This takes the two pairs to the long pair `(a, c)` with `b` and `b'`
left in `|+⟩|+⟩`, on all four outcomes (`RH.CircuitPrice.run_unitary_swap`), and costs one wire of four letters, two bits, from the swap site
to `c` (`unitary_swap_cost_site`). Its output costs exactly the long pair's wire (`price_long_pair`). The projected swap makes the same pair
for nothing, so the price charges the correction but does not force it; that a unitary circuit needs the two bits is not proved here.

Teleportation. The same four gates move any qubit `q`, with whatever it is entangled with, to `c` through the Bell pair `(b', c)`, every
coefficient carried over (`RH.CircuitPrice.run_teleport`). For every price at which the gates are integral, with `q` and `b'` at one site,
the teleported state costs at most the original's price plus one Bell pair and a two-bit wire to `c`, three bits of wire in all
(`price_teleport`, `price_teleport_three`). That a direct move along one identity wire costs one bit is not proved here.
## The Frobenius equation at rank 32, on every eigen-system theta sees

A Kneser eigen-system of a genus of rank 32 whose theta series is not zero has one of two eigenvalue systems, by
Eichler's commutation relation in degree one read at the coefficients 1 and 2 (`RH.Rank32Node.visible_eig`): the
photon's, the number of neighbours `[31]_p + p¹⁵`, or that of the Arthur parameter `Sym² Δ₁₅ ⊕ [29]`,
`a₁₆(p)² − p¹⁵ + p + ⋯ + p²⁹`, with `a₁₆` the coefficients of `E₄Δ` (proved rational, `a16_cast`). Both have Galois
representations of dimension 32, the second as `ρ ⊗ ρ` plus cyclotomic powers from Deligne's `ρ` for `E₄Δ`
(`sym_rep`), so every visible eigen-system satisfies the Frobenius equation (`rank32_visible_holonomy`) and
`GlobalHolonomy` at rank 32 is reduced to the eigen-systems theta does not see, the Siegel side
(`globalHolonomy_rank32`). The gap between the two is `(1 + p¹⁵ − a₁₆(p))(1 + p¹⁵ + a₁₆(p))`, and the first factor is
`3617/16320` times the number of vectors of norm `2p` of BW₃₂ (`bw32_counts_gap`). Inputs named: Deligne's
representation, reciprocity of the neighbour counts (`BalancedAt`) and theta in weight 16 (`ThetaSixteen`); the
eigenvalues are read at odd primes. Eichler's relation is proved for every genus realised by lattices (next item). At
rank 24 the same reading gives Nebe–Venkov's second eigenvalue at 2, 4192830.

## Eichler's commutation relation in degree one, proved from the lattices

Take `ℤⁿ` with an even unimodular positive Gram matrix, `n` even, an odd prime `p` and `p ∤ m`. Summed over the
nonzero isotropic vectors mod `p`, the Kneser neighbours have `(p − 1)(([n − 2]_p − 1) r(m) + r(mp²))` vectors of norm
`2m` in all (`RH.EichlerProof.neighbour_sum`). The neighbour along `u` is the tree's `KneserData` for a lift with
`(Gv)ᵢ = 1` and `vᵀGv ∈ 2p²ℤ` (`exists_lift`). Its vectors of norm `2m` are the old `x ⊥ u` and `1/p` times the new
`z ∉ pℤⁿ` of norm `2mp²` on the line of `u` (`ncard_nbrShell`, from `RH.EichlerRelation.mem_L'_even_iff`). The two are
counted the other way round. An old `x` is orthogonal to `p^{n−2} − 1` isotropic vectors: the odd quadric `x^⊥`,
`card_isotropic_perp`, new to the tree. A new `z` lies on one line, with `p − 1` of them. So `EichlerOne` is a theorem
for every genus whose classes and neighbour counts come from lattices (`eichlerOne_of_realization`), and the rank-32
node holds without it (`rank32_visible_holonomy_of_lattices`, `globalHolonomy_rank32_of_lattices`). The hypotheses are
met at `E₈` (`gram_e8`, `neighbour_sum_e8`). The rank-32 genus itself is not built.

## Eichler's relation in degree `g`, and `CountCL` as the Schottky form

- *The count.* Take a lattice of integer vectors reduced mod an odd prime (`RH.EichlerProof.LatModP`) and sum over the
  nonzero isotropic vectors mod `p`. The Kneser neighbours' `g`-frames with Gram `T` number `Σ_{x ∈ R(L,T)} λ(x̄) +
  (p − 1)·#{z ∈ R(L, p²T) of rank one mod p}` (`LatModP.frame_sum`, from the tree's `tuple_mem_L'_iff_lift`). Here
  `λ(x̄)` is the number of nonzero isotropic vectors orthogonal to the frame. For a nondegenerate frame it depends only on
  the square class of `det T` mod `p` (`card_isotropic_perp_span`).
- *On the rank-16 genus.* There is a Kneser step along every line, and Witt's classification is
  `RH.WittSixteen.wittRank16`. The difference between `E8 ⊕ E8` and `D16⁺` of these sums is `(p − 1)(N(p) − 691 t(p))`
  times the difference of their degree-`g` theta coefficients (`frames_eigen`).
- *`CountCL`.* So `CountCL` for the lattices' own counts is equivalent to that difference being `(p − 1) μ₁₆(p)` times the difference of the two theta coefficients at `T`, at every odd prime, for any `T` where they differ (`countCL_iff_frames`).
- *At `D₄`.* The two theta series first differ at `D₄`. There the identity is the Hecke relation of the Schottky form, the
  Ikeda lift of `Δ`. Explicitly, the rank-one frames of Gram `p²D₄` differ by `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵)`
  times the `D₄` difference (`schottkyEigen_iff_rankOne`).
- *At `p = 3` it is a theorem.* It follows from the tree's lattice count `4147200` (`schottky_three`), and the factor is
  `11984` (`rankOne_three`).
- *Inputs named:* (S) the `D₄` difference (`ThetaFourDiffers`, proved: next item) and (I) the Ikeda eigenvalue
  (`SchottkyEigen`).

## The `D₄`-frames of `E8 ⊕ E8` and `D16⁺`, and `CountCL` from the Ikeda input alone

- *The two counts.* `E8 ⊕ E8` has `7257600 = 480 · 56 · 270` `D₄`-frames (`RH.EichlerProof.rFrames_e8e8_D4`) and
  `D16⁺` has `2096640 = 480 · 56 · 78` (`rFrames_d16_D4`).
- *How they are counted.* If isometries carry one adjacent pair of roots to every other, the frames number
  |roots| · |neighbours| · |completions of one pair| (`cnt4_eq`). For `E8 ⊕ E8` the isometries are the tree's certified
  reflections (`RH.WittRoots.AutE8`: `level_zero`, `level_lo 1`). For `D16⁺` they are signed permutations of the
  standard coordinates `±eᵢ ± eⱼ`, entered through the tree's frame `f_{2a} = e_{2a} ± e_{2a+1}` (`AutD16`). The tree's
  480-root count identifies those coordinates with the lattice. The 56 and the 270 or 78 are kernel counts at one pair.
- *What separates the lattices.* Both have 480 roots and 56 neighbours per root. They differ only in how an adjacent
  pair completes to a `D₄`: 270 against 78. That gap, 192, is `|W(D₄)|`, and the difference of the counts is `480 · 56 · 192 = 5160960`.
- *(S) is a theorem* (`thetaFourDiffers`). So `CountCL` for the lattices' own counts is equivalent to the Ikeda input
  alone (`countCL_iff_schottkyEigen`). Explicitly, the rank-one frames of Gram `p²D₄` of `E8 ⊕ E8` exceed those of
  `D16⁺` by `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵) · 5160960` at every odd prime (`countCL_iff_rankOne`). At `p = 3`
  the excess is `61848944640`, a theorem (`rankOne_three_value`).

## Theta functions, and what the plane forgets

For every binary code the theta function of its lattice is the weight enumerator at two Jacobi theta functions
(`thetaA_eq_wEnum`, Broué and Enguehard's theorem), and for every doubly-even self-dual code it is a modular form
(`thetaMF`). `E8 ⊕ E8` and `D16⁺` are not isometric, have the same theta function `E₄²`, and are one lattice at rank
18 (`theta_d16_eq_e8e8`, `theta_pair`). The theta function of the Leech lattice is `E₄³ − 720Δ`, as a function, with
`(65520/691)(σ₁₁(m) − τ(m))` vectors in every shell (`theta_leechQ`, `leechQ_shell`), and every even unimodular
lattice of rank 24 has `r(2) + 24·r(1) = 196560` (`lattice_shell_two`). Leech and `N(A₁²⁴)` are one lattice at rank 26
and their theta functions differ by `48Δ` (`leech_theta_contrast`): adding the plane forgets the theta function. The same theta function is the throat's correction over the lattice: for a Type II code of length `8l` the throat's integrand `(U_a ξₙ)(U_b ξₙ)` summed over the code's lattice is the integral throat `cosh(a − b)^{−4l}` times `Θ_L(i/(e^{2a} + e^{2b}))`, by `thetaA_S` (`RH.ThroatNodes.lattice_throat_poisson`); its zero shell is the integral (`zero_shell_is_integral`), and with the throat's own levels it is a double series over the ladder and the shells (`lattice_throat_levels`). Over the Leech lattice of `ℝ²⁴` it is `cosh(a − b)^{−12} (E₄³ − 720Δ)(i/s)`, by the port's `S` law for even unimodular lattices of `ℝ²⁴`, with no correction at the first shell (no roots) and `196560` at the second; every Type II code of length 24 adds `cosh(a − b)^{−12} r(1) Δ(i/s)`, `48 Δ` for Golay (`RH.ThroatNodes.leech_throat_poisson`, `code_minus_leech`, `golay_minus_leech`). `Δ` is a positive real on the imaginary axis (`RH.ThroatNodes.discriminant_imag`: the product is its own conjugate, and `Δ = q P²⁴` with `P ≠ 0`), so every code of length 24, which always has the 48 roots `±2eᵢ`, has a lattice throat strictly above the Leech throat (`leech_throat_lt_code`). For every even unimodular lattice of `ℝ²⁴` the throat is the Leech throat plus `r_L(1)` times `cosh(a − b)^{−12} Δ(i/s)`, minimal exactly when the lattice is rootless (`RH.ThroatNodes.lat_minus_leech`, `lat_throat_eq_leech_iff`, `rootless_iff`). By Niemeier's theorem in the tree (`RH.NiemeierClasses.niemeier_class23`, `niemeierR_existsUnique`) the rootless lattice is the Leech lattice, so the throat's minimiser is Leech alone, and it is the class with the optimal packing (`RH.ThroatNodes.lat_throat_minimal_iff_leech`, `niemeier_throat_class23`, `RH.PackingJoins.niemeier_optimal_iff`). Siegel–Weil holds for the Niemeier genus as an identity of functions, `Σ_i Θ_{L_i}/|Aut L_i| = siegelMass 24 · E₁₂` (`RH.ThroatNodes.siegel_weil_theta`), so the mass-weighted mean throat is the Eisenstein throat `cosh(a − b)^{−12} E₁₂(i/s)` and Leech is `(65520/691) cosh(a − b)^{−12} Δ(i/s)` below it (`mass_throat_eisenstein`, `mass_minus_leech`). The cusp part is read prime by prime through `Δ`'s Galois representation: a lattice's shells exceed Leech's by `r_L(1) τ(m)` (`RH.ThroatNodes.shell_tau`), and on constantterm/gln's three statements, which the tree carries as hypotheses, `τ(p)` is the Frobenius trace of `ρ_Δ` and is at most `2p^{11/2}` (`shell_frobenius`, `shell_deligne`, from `RH.GLnGalois.deligneDelta_of_gln`, `deligneBound_of_gln`).

## The numbers of the cascade are counts

`196560, 4320, 240, 24, 12, 6, 2` are the shortest vectors of Leech, Barnes–Wall, `E8`, `D₄`, the face-centred cubic
lattice, the hexagonal lattice and `ℤ` (`laminated_ladder_counts`). The Barnes–Wall lattice of rank 16 lies inside
both `E8 ⊕ E8` and `D16⁺` (`rank16_rung`). `2160 = 16 · 135`, with 135 the number of 2-neighbours of `E8`
(`e8_second_shell`), and `196560 = 3 · 65520` with `3 = (1 + 2¹¹ − τ(2))/691` (`leech_65520`). The same number reads
off any code: a doubly-even self-dual code of length 24 with `A₄` words of weight 4 and `A₈` of weight 8 has
`2256 + 1024 A₄ + 256 A₈ = 196560`, so `A₈ + 4 A₄ = 759`, and Golay's 759 octads are the case with no word of weight 4
(`kissingNumber_eq_code`, `octads_add_four_tetrads`, `golay_octads`). `8 + 2`, `16 + 2`, `24 + 2` are the lattice of
the M-theory walls, the rank-18 lattice and the rank-26 lattice (`three_rungs_plus_plane`).

## The fold of `E8`, and McKay's correspondence

Moxness's folding matrix sends the 240 roots of `E8` one to one onto two copies of the 600-cell, scaled by 2 and by
`2/φ` (`fold_image`); the nine eigenvalues of the affine `E8` graph are the nine values of `2 Re q` on the 600-cell
(`mckay_eigen`); the second shell splits as `120 · (1, 5, 6, 5, 1)` (`second_shell`). The swap of the two sheets under
one code turns the Golay lattice into the Leech lattice, and the Riemann hypothesis is a statement about its shells,
and that statement holds (`riemannHypothesis_iff_golayLock`, `RH.GolayTheta.golayLock`).

## `E8` and Ramanujan's `τ`

On every shell of `E8` the sum of `x₁⁸`, less its value for a round sphere, is `−(3/2)τ(n)`
(`RH.LisiTriality.e8_defect_eq_tau_all`): the first way `E8` fails to be round is the cusp form `Δ`. `Δ` is `E8`'s
theta series with a harmonic weight, and the Hecke operator `T(p²)` on it is the jitterbug motion between shells
(`harmCoeff_eq`, `jitter_eq` in [TurokCmHartnollMp](../../Vendor/Whole/Dec18/TurokCmHartnollMp/)).

## One change at the prime 2, on the Gaussian integers, the Hurwitz quaternions and the octavians

Multiplying the lattice by `1 + i` gives a sublattice of index `2, 2², 2⁴` at ranks 2, 4 and 8, scaling the form by
`½` restores the covolume, and each is the restriction of the next (`cd_ladder_two`, `octInfMod_balancedInf`). The
Weil form of `ℚ(i)` is the explicit formula of the Gaussian shtuka (`weilFormK_eq`).

## The eight of `E₈`: three colours and time, each with a sign, and the projection into time

In each `D₄` of `D₄ ⊕ D₄ ⊂ E₈` the three legs of the `Gr(3, 6)` star are colours and the centre, moved by its legs, is
time. The result is eight mutually orthogonal roots, `colour ± c` and `time ±`; Lisi's triality turns the colour
planes `C₀ → C₁ → C₂ → C₀` and fixes the time plane (`RH.ColourTime.eight`). The centre itself is `(time − white)/2`,
its shadow on the colours along `(1, 1, 1)`, and it measures the `(111)` layer of `RH.ColourStack`'s crystal
(`lift_dot_node_height`). The triality average is the orthogonal projection of `ℚ⁸` onto the four directions `time ±`
and `(111) ±`; it sends each colour to a third of the `(111)` axis, and on its kernel, the colour charge, triality
turns by `120°` (`four_of_time`). `E₈` is positive definite, so this time is Euclidean; that the image is observed
spacetime is a reading. Wired: the colour cycle is the `Gr(3, 6)` column shift (`colour_cycle_is_column_shift`), the
glue roots carry both signs (`glue_signs`), and every shell of `E₈` is colour-blind (`colour_blind`, on
`sum_e8ShellDbl_tri`).

**The four colours are family, colour, left and right** ([FourColours](../../Vendor/Whole/Jan01/FourColours/), join 810). One reordering of the coordinates joins the glue of `E₈` to the generation of matter (`RH.FourColours.matter_glue`). The electric charge reads only left and right, and left minus right is colour: so a quark has thirds (`charge_colour`, `charge_forced`). Triality turns the families and the colours together, not the colours alone (`hand_tri`, `not_colour_alone`).
**The electron is the fourth colour of the down quark** ([Leptons](../../Vendor/Whole/Jan01/Leptons/), join 820). One root takes the one to the other and leaves the neutral Higgs fields alone, so with `E₈`'s coupling the charged leptons have the six masses of the down quarks for every Higgs value (`RH.Leptons.electron_is_down`, `same_levels`). Nature has not: what sets the masses is outside the 27.

**The mirror of the average is a root of that eight** ([EightReflection](../../Vendor/Whole/Jan01/EightReflection/), join 791). The mirror `x ↦ x − 2 mean(x)` keeps its lattice exactly at the widths that divide eight (`RH.EightReflection.keeps_iff`), eight the largest. On the three colours and time with signs it is the mirror of one root of `E₈` (`split_mirror`), and it swaps time with the centre of the star (`mirror_time`).

## The projection is the relative difference of the dimensions

Let a projection of `ℝⁿ` keep `A` dimensions and hide `B`, and call (length² kept − length² hidden)/length² the velocity of a vector under it. Over the
240 roots of `E₈`, over the 24 Hurwitz units, and over any vectors with the second and fourth moments of the sphere, the mean velocity is
`v = (A − B)/(A + B)` (`RH.DimensionVelocity.mean_velocity`) and the variance is `(1 − v²)·2/(n + 2)` (`spread`). These relative differences compose by
Einstein's rule, and the rapidity of a dimension is half its logarithm (`velocity_chain`, `velocity_eq_tanh`).

When half is kept the mean is zero and the typical velocity is `√(2/(n + 2))`. Its Doppler factor is a unit exactly in dimensions 2, 4 and 8
(`typical_unit`): `(1 + √2)²`, `2 + √3` and `φ²` (`doppler_two`, `doppler_four`, `doppler_eight`). So `E₈` seen from any four of its dimensions has
typical rapidity `log φ` (`e8_half`). In the golden fold every root moves at exactly `±1/√5` (`golden_velocity`); in the triality projection 24 roots move
at `±1` and 216 at `±⅓` (`triality_velocity`, `triality_counts`). The six signed colours against the two signed times move at `½`, as three dimensions
against one (`colour_time`).

**The sixth power: `τ` and `ΔE₄`.** The sixth power of the velocity has two free numbers per view. On the shell of norm `2n` its mean differs from round by
`τ(n)/(n⁴σ₃(n))·X + a(n)/(n⁶σ₃(n))·Y` (`RH.DimensionVelocity.mean_six`), where `a(n)` are the coefficients of `ΔE₄`, the one cusp form of weight 16
(`HarmTheta.shell_harm_twelve`; `1, 216, −3348`, `aQ_values`). Behind it every degree-12 sum over every shell is round plus `n²τ(n)` plus `a(n)`
(`classVal12_closedC`), and `a(n) = Σ τ(i)|S_{n−i}|`: `ΔE₄ = Δ·θ_{E₈}` (`aQ_conv`).

**The eighth power: `τ`, `ΔE₄`, `ΔE₆`, `ΔE₈`.** The eighth power has four free numbers per view. On the shell of norm `2n` its mean differs from round by
`τ(n)/(n⁴σ₃(n))·X + a(n)/(n⁶σ₃(n))·Y + b(n)/(n⁷σ₃(n))·Z + c(n)/(n⁸σ₃(n))·W` (`RH.DimensionVelocity.mean_eight`), `b` and `c` the coefficients of `ΔE₆` and
`ΔE₈`, the one cusp forms of weights 18 and 20 (`bQ_values`: `1, −528, −4284`; `cQ_values`: `1, 456, 50652`). Weight 20 has one cusp form, `ΔE₈ = ΔE₄²`; weight
24 is the first with two. The `ΔE₆` part is invisible along `(1, i, 0, …)` and shows along `(1, 1, 1, 1, 1, i, 2i, 0)` (`HarmTheta.shell_harm_iso14`).
**The rate: `σ₀(n)/n^{3/2}`.** `ΔE₄, ΔE₆, ΔE₈` are Hecke eigenforms, each the one cusp form of its weight (`RH.DimensionVelocity.isEigenform_deltaE4`,
`_deltaE6`, `_deltaE8`), so constantterm/gln's Ramanujan bound applies to them as to `Δ`. On its two named theorems every coefficient has
`|x(n)| ≤ σ₀(n) n^{(k−1)/2}` (`tauQ_le`, `aQ_le`, `bQ_le`, `cQ_le`), and the fourth, sixth and eighth moments of every view of shell `n` are within
`σ₀(n)/(n√n)` times a constant of round (`mean_departure_le`, `mean_six_le`, `mean_eight_le`): all parts decay at the one rate `n^{-3/2}`.
**Lehmer as designs.** The shell `S_n` of `E₈` is a spherical 8-design exactly when `τ(n) = 0`, and then it is an 11-design
(`RH.DimensionVelocity.e8Shell_isDesign_iff`, `e8Shell_isDesign_eleven_iff`): degree 10 carries only `n τ(n)`, the weight-14 cusp space being zero
(`classVal10_closed`). So Lehmer's conjecture at the primes is that no prime shell of `E₈` is a spherical 8-design (`lehmerTau_iff_no_design`).
Drawn, with the view turning, on [the page of E₈](https://latticedefect.github.io/unified-field-lean/unfold.html#dv-s).

**Shell by shell, the first number a view can change is Ramanujan's `τ`.** The mean and the spread are fixed by the dimensions. The fourth power of the
velocity is not: on the shell of norm `2n` its mean differs from the round value by `τ(n)/(n⁴σ₃(n))` times the difference on the roots, for every view at once
(`RH.DimensionVelocity.mean_departure`; `−1/6` and `1/9` on the second and third shells, `ratio_two_three`). Behind it, every degree-8 sum over every shell of
`E₈` is round plus `τ(n)` (`classVal_closed`). The ratio is multiplicative (`ratio_mul`) and tends to zero (`ratio_tendsto`); at a prime `p`,
`|τ(p)| ≤ 2p^{11/2}` holds exactly when every view of the shell `p` is within `sech(3·½ log p)` of round (`ramanujan_iff_view`), rotation over boost with `E₄` the
vacuum. Deligne's bound itself is not proved here.

The velocity is between dimensions and not of a motion in space-time. The dimensions 2, 4, 8 come out of "`8/n` is a whole number"; no reason through the
lattices is proved.

## The seed: ten glued triangles, shell 55 and spin `11/2`

Triangles glued in zigzag have the Fibonacci numbers for brackets, 55, 89, 144 (`RH.SeedShell.bracket_55_89_144`), and
ten of them move the strip by `55 + 88φ = 11φ⁶` (`ten_triangles`, `shell_length`). That is the one squared length
shell 55 of `E₈` has inside the golden window, and exactly `120 · 12 · 12` points of the shell lie in that window: an
ordered pair of vertices of the icosahedron and a unit icosian for each (`shell_fifty_five`, Moody and Weiss's
example, with every point accounted for). The twelve vertices are the twelve contacts of the close packing at the
jitterbug's golden stage (`vertex_contact`). Twelve states are a spin `6 − ½ = 11/2`, and pairs of them are the
harmonics up to the eleventh (`pair_character`). Every sign character of the 120 unit icosians is trivial
(`seed_no_sign`). At the cuboctahedron seven of the 144 patterns on pairs of vertices change sign under the cube's
moves, and `144 − 7 = 137` (`central_seed`). The fold `s ↦ 1 − s` is a Wick turn done twice, and at 11 Frobenius is
that fold on the Wick line while it keeps the two golden sides apart (`wick_twice`, `frobenius_folds_wick`, `eleven`).
That the light of the action can carry 137 of the 144 is proved since (`RH.OneLagrangian.light_137`; the seven it cannot carry
are not these seven, `walls_carried`), and `1/α = 137.0359991494…` is 137, the steps on the network at 167 and `δ` (`light_between`).

*The count `144 − 7 = 137` and the standing waves at the walls are in the derivation of `1/α = 137.0359991494…` (`RH.OneLagrangian.light_between`, 2027-01-01). The other readings from here to the end of this section, as a force or a share of the coupling, are exploratory (Tom 2026-12-29); the theorems are proved.*

**Drums and walls.** A pattern on the 144 pairs of contacts is pinned at a contact when it is zero on the pair that
goes back (`c, c`) and on the pair that goes straight through (`c, −c`). The cube's 48 moves split the patterns into ten
kinds of dimensions `5, 3, 2, 2, 16, 8, 27, 21, 30, 30`, and every pattern is the sum of its ten parts
(`RH.DrumWalls.finrank_kinds`, `parts_sum`). Five kinds are pinned in every pattern (`pinned_kinds`), together 36
dimensions (`thirty_six`); each of the other five reaches the wall (`reach_kinds`). Being pinned does not single out
seven. A whole kind that is pinned and one-fold does (pattern by pattern, pinned and standing is ten: three of the five
dimensions with no sign vanish at the walls too): a one-fold kind is exactly the standing waves of its sign (`standing_iff`), and the
three signed ones are `3 + 2 + 2 = 7` of the 36 (`seven_standing`), the seven of `ringing_seven`; none of the other 29 is a
standing wave of any sign (`not_standing`). The 144 are the pairs Frobenius counts at 11 (`frobenius_pairs`). Lean:
[DrumWalls](../../Vendor/Whole/Dec29/DrumWalls/).

**Why nodes block, and what they do not explain.** Read the coupling as the exchange with the neighbours
(`RH.ExchangeCoupling`), through the twelve windows. Every linear rule that reads off what each window hands on and
treats the windows alike up to the cube's moves reads zero on every pinned pattern (`RH.DrumWalls.nodes_block`): a
standing wave pinned at the walls carries no share (`standing_blocked`). So do the 29 pinned dimensions that are not
standing waves: by nodes 36 carry no share and 108 do (`nodes_count`), not 137. The patterns every turn of the cube leaves
in place are `5 + 2 = 7`, the five with no sign and the two handed ones (`turns_fix_seven`, `turns_fix_dim`); the five
belong to a kind that reaches the walls (`turns_fix_reach`), two of its dimensions do. That is the seven of the note of 2026-09-12, not the seven of `ringing_seven`: the
two readings of `144 − 7` use different sevens.

**What light can carry.** With the light of the action on the 24 ways in the place of the windows there is a third seven, and it has a reason (`RH.OneLagrangian`, `Jan01/OneLagrangian/Cell.lean`, join 897). What light
leaves round the triangles of a cell is itself a pattern on neighbouring pairs of contacts (`flux_all`). Every rule that makes such light out of a pattern and treats the contacts alike loses the five patterns with no sign and
the two that change their sign only in the mirrors `z → −z`, and no more (`dark_iff`): `144 − 7 = 137` are carried (`light_137`). Of the seven that the walls pin light carries five (`walls_carried`).

**The billiard's shears turn the cell.** Read modulo 4, a matrix of determinant one permutes the six points of the line
over `ℤ/4`, the cube's six faces, so every matrix of the billiard turns the cube, products to products
(`RH.DrumWalls.turnOf_mul`), and the 24 turns are products of the two shears (`onto_turns`); `(1 1; 0 1)` is the
quarter turn about `x`, `(1 0; 1 1)` about `y` (`shears_turn`). Each shear carries the jitterbug's cell at the stage `t`
onto the cell at `1/t`, `t` times larger, contact to contact (`shear_flips`, `stretch_flip`). A cycle comes back to its
stage when its linking number with the trefoil is even and goes to `1/t` when it is odd (`cycle_parity`, `cycle_stage`).
Only `t = 1` is kept: at the cuboctahedron the patterns both shears fix are the turning seven (`shears_fix_seven`), and
every cycle fixes them (`cycle_fixes`).

**Up the shells, and the 147 nodes.** The shears keep every cuboctahedron of the close packing (`RH.PlaneJoins.inCuboct`),
so every shell of 12, 42, 92 sites (`RH.DrumWalls.shell_move`, `shells_count`). On the shells they leave 1, 3, 5 patterns in
place and on their pairs 7, 76, 355 (`shells_fixed`); on the 13, 55, 147 sites within one, two, three steps, 2, 5, 10
(`balls_fixed`). For every turn the sites it keeps among the 147 are the pairs of contacts it keeps plus three
(`nodes_are_pairs`), so the five kinds of the turns have 10, 5, 24, 51, 57 dimensions on the sites and 7, 5, 24, 51, 57 on
the pairs (`same_kinds`): the shears move `147 − 10 = 137` and `144 − 7 = 137`, the same motion (`moved_137`). This is the
origin document's "147 nodes, 10 forbidden, 137 windows" with `147 = 144 + 3`, `10 = 7 + 3`; the 10 split `1 + 1 + 3 + 5`
by shell, and the mirrors break it (the move through the centre keeps one site and no pair).

**Light and mass in the 0.036.** The level-167 equation `1/α = 137 + 1/240 + Σ λ/(β − λ)` splits by value: exactly one
of the fifteen values of `B₂(167)` is the photon's, `3` (`RH.LightMass.photon_unique`), the other fourteen are mass modes
under Ramanujan's bound with `1, 41, 7, 197` closed walks (`mass_modes`, `mass_traces`). So `1/α = 137 + 3/(β − 3) + mass +
1/240` (`coupling_split`); at the coupling the photon hands on `0.0223820`, the mass modes `0.009483` to `0.009484`, the
vacuum `0.0041667` (`shares`). To meet the measured value with the photon and the `1/240` kept, the mass modes' share would
have to be `3.35·10⁻⁵` smaller, on `99.64 %` to `99.66 %` of the time (`measured_needs`); nothing derives that factor.

## The golden ladder: every Fibonacci shell of `E₈`, and the counts at 19 and 29

The golden window reads every shell of `E₈` by one rule. A vector of norm `2n` has squared length less than `1/φ` in the space across
exactly when its squared length here is `n + ⌊nφ⌋ φ` (`RH.GoldenLadder.window_shell`; at 55 alone this was `window_fifty_five`). At the
Fibonacci shells `n = F(2m)` that length is `φ^(2m+1) − φ` for every `m` (`ladder_length`, `window_rung`). Up to a unit it is the
Lucas number `L_m` on the odd rungs and `(2 + φ) F_m` on the even ones (`ladder_length_odd`, `ladder_length_even'`), so counting the
shell is counting the icosians of one norm (`scale_count`, `rung_count_odd`, `rung_count_even`).

The count at 11 is now one case of a theorem for every rational prime `p` that splits in `ℤ[φ]`, `p = q_A q_B`. Given the finite data at
`p` (two lists of steps that cover the null lines modulo their prime, with no two of one kind agreeing there), every icosian of
squared length `p` is a step of each kind times a unit, in one way only, and there are `120 · |S_A| · |S_B|` of them
(`RH.GoldenLadder.SplitPrime.norm_split`, `point_inj`, `norm_ncard`). Modulo either prime the icosians are quaternions over `ZMod p`,
and a step of the other kind has a unit norm there, so it cancels (`dies_cancel`). The null cover is checked on three charts, so
`p³ + p² + p` cases (`null_of_chart`). At 29 the steps are `2 + φu` and `2 + φ⁻¹u` for the thirty half-turns `u`. At 19 they are
`2 + φ⁻¹u` and `2 + φv`, for the twenty third-turns of each sense. The kernel checks every case (`split29`, `split19`).

So there are `120 · 30 · 30` icosians of squared length 29 and `120 · 20 · 20` of squared length 19 (`norm_twentynine_ncard`,
`norm_nineteen_ncard`). Shell 377 of `E₈` in the window, the seventh rung (`377 = F(14)`, `L_7 = 29`), has `120 · 30 · 30` points
(`shell_377`), as shell 55 has `120 · 12 · 12`. The two kinds of step are the turns of the icosahedron: about its 12 vertices at 11
(fifth-turns), its 20 faces at 19 (third-turns) and its 30 edges at 29 (half-turns). That the 120 units move each kind as one orbit,
with 5, 3 and 2 rotations fixing a step, was computed, not proved here. The count `(p + 1)²` needs no twin: it holds at 19, where 21
is not prime, as at the lower twins 11 and 29 (joins record 420). `golden_ladder` states the lengths at every rung, the counts at 11,
19 and 29, and the shells 55 and 377 together. Lean: [GoldenLadder](../../Vendor/Whole/Dec30/GoldenLadder/).

The finite data are no longer needed: at every prime `p ≡ ±1 (mod 5)` there are `120 (p + 1)²` icosians of squared length `p`
(`RH.GoldenLadder.split_count`, joins record 432). The icosians are Euclidean, because `E₈` leaves no point of `ℝ⁸` more than squared
distance `3/2` from the lattice (`e8_cover`) and the fold turns that into a remainder of norm below 1 (`amgm`, `exists_divide`), so any
two have a right gcd (`bezout`). Thue's pigeonhole gives a totally positive `q ∈ ℤ[φ]` of norm `p` (`exists_prime_elem`). Modulo `q`
the icosians are the 2×2 matrices over `ZMod p`, an icosian of norm `q` is a matrix of rank one, and each of the `p + 1` lines of
`F_p²` is the kernel of exactly 120 of them, one orbit of the units (`card_A`), so `120 (p + 1)` have norm `q` (`card_T`). Each icosian
of norm `p` is one of norm `q̄` times one of norm `q`, uniquely up to the 120 units, which squares the count (`count_split`). The
`p + 1` is the projective line over `F_p` and the square is the two primes above `p`. On the ladder, every odd rung whose Lucas number
`L_m` is prime has `120 (L_m + 1)²` points in the window (`prime_rung`): rungs 5, 7, 11, 13, 17 (`L = 11, 29, 199, 521, 3571`).

At the inert prime 2 the count is proved too (joins record 441). Modulo 2 the icosians fall into 256 classes, and the kernel checks
that each nonzero class of reduced norm `0` modulo 2 is killed by exactly one of five steps `1 + u`, `u` a half-turn, and no other
class by any (`RH.GoldenLadder.chk_all`, `kill`). The classes are read through the lattice coordinates of `E₈`, which are the
pairings with the dual basis, the inverse of the Cartan matrix being integral (`vecOf_eq_bil`). So there are `600 = 120 · 5` icosians
of squared length 2, one for each unit and each of the five points of the projective line over `𝔽₄` (`count_two`), and
`2520 = 120 · 21` of squared length 4 (`count_four`), from the paths of length two that do not turn back, `5 · 4 = 20`, and `2`
itself. Across a split prime the count multiplies (`count_mul`), so there are `600 (p + 1)²` and `2520 (p + 1)²` icosians of squared
length `2p` and `4p` at every prime `p ≡ ±1 (mod 5)` (`split_two`, `split_four`). On the ladder this gives rung 3 (`L₃ = 4`,
`120 · 21`, `rung_three`), every odd rung with `L_m = 4p` (`rung_four_prime`), and rung 9: shell 2584 in the window holds
`120 · 21 · 20² = 1,008,000` points (`rung_nine`, `L₉ = 76 = 4 · 19`).

The odd rungs with more than one prime follow (joins record 447). Every odd prime of an odd-index Lucas number is `±1` modulo 5,
because `L_m² = 5 F_m² − 4` makes 5 a square modulo it (`RH.GoldenLadder.split_of_dvd_lucas`, from the tree's
`Thermo47.lucas_sq_sub_vendored` and reciprocity), so the odd rungs meet only split primes and the inert 2. Across distinct split
primes the count multiplies (`count_squarefree`: `120 (1 + 4 + ⋯ + 4ᵃ) ∏ (p + 1)²` at `2ᵃ p₁ ⋯ p_k`), and every odd rung whose Lucas
number is `2ᵃ n` with `a ≤ 2` and `n` odd and squarefree has that many points in the window (`odd_rung`). Below 80 this is every odd
rung but 55, where `11² ∣ L₅₅`. Rung 15 (`L₁₅ = 4 · 11 · 31`) has `120 · 21 · 12² · 32²` points, and rungs 21, 23, 25, 27, 29 are
stated the same way. The 600 icosians of squared length 2 were already in the tree as a count by reduced norm on the second shell
of `E₈` (`RH.Connect.H4Fold.second_shell`, `120 · (1, 5, 6, 5, 1)`); `count_two` proves it again from the residues modulo 2.

Every norm, and so every rung, follows from one recursion (joins record 447 and 459). At a prime `π` of `ℤ[φ]` of norm `q`, count the
pairs `(z, w)` with `nrd w = π` by their product `x`: if `x` is not `π` times an icosian it has one right factor of norm `π` up to a
unit, and if `x = π x'` every step of norm `π` divides it. That gives Hecke's recursion `#T(π² λ) + q #T(λ) = (q + 1) #T(π λ)` and
`#T(π^k μ) = (1 + q + ⋯ + q^k) #T(μ)` for `π ∤ μ` (`RH.GoldenLadder.hecke`). Its two inputs, a right factor whenever `π` divides the
norm and its uniqueness, hold above every split prime, at every inert odd prime (`RH.IcosianPrimes`, `inert_count`, join 446), at 2 (the residues
modulo 2) and at the ramified `2 + φ`, by a gcd argument at the double root 3 of `x² = x + 1` modulo 5 (`gcd_cases_ram`, `pd_ram`). So
the icosians of squared length `n` number `120 ∏ f(p, e)` for every `n` (`count_nat`, `count_nat_ncard`), with `f = (1 + ⋯ + p^e)²` at a split prime,
`1 + p² + ⋯ + p^{2e}` at an inert one, 2 included, and `1 + 5 + ⋯ + 5^{2e}` at 5, and at `(2 + φ) n` the factor at 5 runs to
`5^{2e+1}` (`count_ram_nat`). Every odd rung (`odd_rung_all`, rung 55 included) and every even rung (`even_rung_all`) of the ladder is a
divisor sum over `ℤ[φ]`; the even rungs to 12 hold `120 · 6`, `120 · 60`, `120 · 510`, `120 · 3000`, `120 · 22464` and `120 · 186186`
points (`rung_two` … `rung_twelve`).

The counts are wired to the golden field's Dedekind zeta function (joins record 468). Its coefficients are the ideal counts
`c(n)` of `ℚ(√5)` (`RH.GoldenResidue.c`, with `ζ_K = ζ · L(χ₅)`, `dedekindZeta_eq`), and prime by prime the local factors of
`count_nat` are `Σ_{j ≤ i} p^j c(p^j) σ*₂(p^{i−j})`, where `σ*₂` sums the squares of the unitary divisors (`locFac_eq`). So
`#T(n) = 120 Σ_{d ∣ n} d c(d) σ*₂(n/d)` (`RH.GoldenLadder.count_nat_dedekind`), and for `Re s > 4` the Dirichlet series of the counts
is `Σ #T(n) n^{−s} = 120 ζ_K(s − 1) Σ σ*₂(n) n^{−s}`, with Mathlib's `NumberField.dedekindZeta` of the golden field
(`lseries_icosians`, `lseries_icosians_zeta`). The second factor is `ζ(s) ζ(s − 2)/ζ(2s − 2)` (`lseries_unitarySq`, joins record
473: `n` on the squares convolved with `σ*₂` is `σ₂ = ζ ⋆ id²`, prime by prime the identity of the inert primes, and the squares give
`ζ(2s − 2)`), so for `Re s > 3` the icosian series is `120 ζ(s) ζ(s − 1) ζ(s − 2) L(s − 1, χ₅)/ζ(2s − 2)`
(`lseries_icosians_euler`, `lseries_icosians_euler_zeta`).

The count holds at every totally positive `ν ∈ ℤ[φ]`, not only at `n` and `(2 + φ) n` (joins record 484): `#T(ν) = 120 σ_K(ν)`, where
`σ_K(ν)` is the sum of the norms of the ideal divisors of `(ν)` in the golden ring of integers, built from Mathlib's ideal
factorization (`RH.GoldenLadder.count_tp`, `sigmaK`). The proof peels off one prime of `ℤ[φ]` at a time: the icosians obey `hecke` and
the ideals obey the same local factor (`sigK_mul_pow`). So every shell of `E₈` is a sum of golden divisor sums,
`2 σ₃(n) = Σ_{b : n + bφ ≫ 0} σ_K(n + bφ)` (`e8_shell_golden`, with `RH.DLadder.rE8_eq_vendored`): `E₄` is the restriction of the golden
Hilbert Eisenstein series. At `n = 2` the terms are the tree's `second_shell`, `1 + 5 + 6 + 5 + 1`.

Over all ideals of the golden field the series is two copies of its zeta function (joins record 488). With `σ(𝔫) = Σ_{𝔡 ∣ 𝔫} N𝔡`, the
sum over the ideal divisors (`RH.GoldenLadder.sigD`), the coefficient of `m^{−s}` is `Σ_{N𝔫 = m} σ(𝔫) = Σ_{d ∣ m} d c(d) c(m/d)`
(`zcoef_eq`), so `Σ_𝔫 σ(𝔫) N𝔫^{−s} = ζ_K(s) ζ_K(s − 1)` for `Re s > 2` (`lseries_zcoef`). The literal sum is the Euler product `σ_K`
(`sigD_eq_sigK`), every nonzero ideal has a totally positive generator (`exists_tp_gen`, class number 1), and so the icosians, one
totally positive generator per ideal, have the Dirichlet series `120 ζ_K(s) ζ_K(s − 1)` (`lseries_icosian_ideals`): the L-function of
the parallel weight 2 Hilbert Eisenstein series of `ℚ(√5)`. Its pole at `s = 2` has the residue `ζ_K(2) · 2 log φ/√5`
(`tendsto_zcoef_residue`, from the class number formula `RH.GoldenResidue.tendsto_residue`).
In closed form (joins record 491): `χ₅(n) = (2/√5)(cos(2πn/5) − cos(4πn/5))` (`chi5_cos`, the Gauss sum `√5` with the pentagon's
cosines), so `L(2, χ₅) = 4π²/(25√5)` from the Bernoulli series `Σ cos(2πnx)/n² = π² B₂(x)` (`LFunction_chi5_two`) and
`ζ_K(2) = 2π⁴/(75√5)` (`dedekindZeta_two`). The residue of the golden series is `4π⁴ log φ/375` and that of the icosians over all
ideals `32π⁴ log φ/25` (`tendsto_zcoef_residue_closed`, `tendsto_icosian_ideals_residue`).
The partial sums follow (joins record 493), with no Tauberian theorem because the series is a convolution:
`Σ_{𝔫 ≠ 0, N𝔫 ≤ X} σ(𝔫) ~ (2π⁴ log φ/375) X²` (`tendsto_sigma_partial`), from Mathlib's ideal count `#{N𝔫 ≤ x} ~ (2 log φ/√5) x` by
Abel summation (`tendsto_fSum`) and Tannery's theorem over the cofactors (`tendsto_zcoef_partial`); the icosians over those ideals
total `(16π⁴ log φ/25) X²` (`tendsto_icosian_partial`).
With an error term (joins record 504): the golden ideal count is `(2 log φ/√5) N + O(√N)`, within `17 √N`
(`ideal_count_error`), from `c = 1 ⋆ χ₅` and summation by parts, since the partial sums of `χ₅` stay in `[−1, 1]` (on the way,
`L(1, χ₅) = 2 log φ/√5` as the limit of the partial sums, `tendsto_chiP_residue`); carried through
the convolution, `Σ_{N𝔫 ≤ X} σ(𝔫) = (2π⁴ log φ/375) X² + O(X^{3/2})` (`sigma_partial_isBigO`), and the icosians over those ideals
`(16π⁴ log φ/25) X² + O(X^{3/2})` (`icosian_partial_error`).

That the 144 copies of the 600-cell on shell 55 are also the Fibonacci number `F(12)` happens once (joins record 449). The only square
Fibonacci numbers are 0, 1 and 144 (`RH.FibSquares.fib_isSquare_iff`, Cohn's theorem of 1964, for every index). Its moduli are the
doubling orbit `3, 7, 47, 2207, …`, square and subtract 2: modulo each of them a Fibonacci number met again after a shift has its
sign changed (`fib_flip`), and since each is `3` modulo `4`, `−1` is not a square there (`orbit_mod_four`, `no_square`). The count on an
odd rung with `L_m` odd and squarefree is `120` times a square, so it is `120` times a Fibonacci number only at rung 1, the units, and
rung 5 (`fib_rung_iff`); among the rungs with `L_m` prime, only at rung 5 (`fib_prime_rung_iff`). Rung 3, with `L₃ = 4`, has `21 = F(8)`
copies. The only square Lucas numbers are 1 and 4, and the only ones that are twice a square are 2 and 18 (`lucas_isSquare_iff`, `lucas_two_mul_sq_iff`).
Lean: [FibSquares](../../Vendor/Whole/Dec30/FibSquares/).

**The ladder and the twin primes.** At `p ≡ ±1 mod 5` the count `120 (p + 1)²` is `120 (p (p + 2) + 1)`, so for a twin pair it is `120` times the square between the
two, and every twin pair after `(5, 7)` has a member that is `±1 mod 5` (`RH.TwinLink.twin_square_counts`, `twin_has_split`). That square is a Fibonacci number only at
`(11, 13)`, so `144 = F(12)` is at once the count on rung 5 and the shell of the next rung, and no other twin pair does this (`twin_square_fib_iff`,
`rung_twin_square_iff`). On the waves `b(11) b(13) = b(F(12) − 1)` for every odd Hecke wave, and no other twin pair is read one below a Fibonacci number
(`wave_sixth_shell`, `link_fib_iff`). Where `m` is odd and `L_m = p` is the lower of two twin primes, `m ≡ 5` or `7 mod 8` (`lucas_twin_rung`, `twin_rung_mod_eight`);
rungs 5, 7 and 13 are such, with `(11, 13)`, `(29, 31)` and `(521, 523)` (`lucas_twin_rungs`). There the middle `K = L_m + 1`, `m = 2k + 1`, is `L_k L_{k+1}` when
`m ≡ 5 mod 8` and `5 F_k F_{k+1}` when `m ≡ 7 mod 8` (`twin_rung_middle`), and Kuznetsov's first term stands at the phase `−2π/K` (`ladder_phase`). The sixth shell has
61,200 points in the window (`sixth_shell_points`). The steps of squared lengths `3 + 2φ` and `5 − 2φ`, whose product is 11, are a pentagon's turn and a pentagram's
(`turns_eleven`), and the areas of Penrose's two rhombs are an eigenvector of the tiling's count rule (`inflated_area`). An icosian of squared length 11 is one such step
of each kind and a unit: `120 · 12 · 12 = 17,280` (`RH.SeedShell.norm_eleven_ncard`). Lean: [TwinLink](../../Vendor/Whole/Dec30/TwinLink/).

## A regular pentagon in four connected congruent parts, and the five-fold gap

A regular pentagon can be cut into four congruent connected parts, each a finite union of convex polygons: one part, the same turned by 144°, reflected, and
turned and reflected (`RH.PentagonFour.pentagon_four_connected`; the part has 493 polygons in 171 regions that meet at points). The turn is not about the centre and
cannot be. If a region is cut into `n` closed congruent parts by motions from a finite group that fixes one of its inner points, `n` divides the order of the
group (`region_count`); the pentagon's group has order 10, so its own symmetries cut it only into 1, 2, 5 or 10 (`parts_dvd_ten`,
`four_needs_another_motion`). Turning, reflecting, turning and reflecting again closes exactly when the pivot is on the mirror (`closes_iff`); here the pivot is
`1/(4φ)` from the centre (`pivot_place`) and the four moves are a shift by `√5/4 = sin 36° sin 72°` (`shift_length`), which never closes (`never_closes`).

The gap that five regular tetrahedra leave round an edge is five Wick angles of the step at 2 less a quarter turn, or ten magic angles less three half turns
(`five_defect`; `defect_wick` for `n` tetrahedra). Its cosine is `241/243` and the square of the sine of half of it is `1/3⁵` (`cos_five_defect`,
`sin_half_defect`), because `(1 + √−2)⁵ = 1 − 11√−2` (`magic_five`).

The exact checker, its soundness and the first cut into four parts are dtq1997's (github.com/dtq1997/polygon-dissection, Apache-2.0); the connected cut here, its
certificate, the count and the drift are this project's. A connected part was found first by github.com/cat-state/pent. Open: a part whose interior is
connected. Lean: [PentagonFour](../../Vendor/Whole/Dec29/PentagonFour/).

## Theta series on Γ₀(N): Schoeneberg's theorem, and eleven weight-3 forms at 167

**Theorem** (`RH.LevelTheta.theta_multiplier`). Let `L ⊂ ℝⁿ` be a full lattice, even and integral, of rank `n = 2k`, and let the level divide `c`:
every `w ∈ L*` has `cw ∈ L` and `c|w|² ∈ 2ℤ`. For `γ = (a b; c d)` with `ad − bc = 1`, `c ≥ 1`, and any odd prime `p ≡ a (mod c)` with `p ∤ c`,

  `Θ_L((aτ + b)/(cτ + d)) = ((−1)^k |L*/L| / p) (cτ + d)^k Θ_L(τ)`.

Such `p` exist by Dirichlet's theorem (`theta_multiplier_dirichlet`). So `Θ_L` transforms with weight `k` on `Γ₀(N)` and the quadratic
character of `(−1)^k |L*/L|`; for `E₈` and the Leech lattice the character is `1`. The same law holds with a harmonic weight: for `P` a
harmonic polynomial of degree `ν` (the span of isotropic powers `ℓ_a(v)^ν`), `Θ_{L,P}(γτ) = (−1)^ν ((−1)^k |L*/L| / p)(cτ + d)^{k+ν} Θ_{L,P}(τ)`
(`theta_multiplierP`).

**The proof.** Split `L` into the cosets of `cL` and apply Poisson summation to each. This gives
`Θ_L(γτ) = covol(L)⁻¹ ((τ + d/c)/i)^{n/2} ∑_{m ∈ L*} e^{πi(τ + d/c)|m|²} G_c(a, m)` with the Gauss sums
`G_c(a, m) = ∑_{x ∈ L/cL} e^{πi(a/c)|x|²} e^{2πi⟨x, m⟩/c}` (`theta_gamma`). Next:
- `G_c(a, m) = 0` off `L` (`gauss_zero_off`).
- On `L` it is `e^{−πi(d/c)|m|²} G_c(a, 0)` (`gauss_square`), so the sum collapses to `G_c(a, 0) Θ_L(τ)` (`theta_level`).
- The modulus follows by orthogonality on `L/cL`: `|G_c(a, 0)|² = c^n |L*/L|` (`gauss_abs_sq`).
- The phase comes from three steps:
  - `γ ↦ Tᵐγ` makes `a` a prime `p`.
  - Comparing the two expansions of `Θ_L` at the cusp `a/c` (one at the cusp of `L`, one at the cusp `−1/p` of `√c L*`) moves the modulus to `p`:
    `G^L_c(p, 0) = covol(√c L*)⁻¹ (ic²/p)^k G^{√c L*}_p(−1, 0)` (`gauss_reciprocity_dual`).
  - `√c L*` is unimodular at `p`, so this is the Gauss sum of a nondegenerate quadratic form over `𝔽_p`. It equals `((−1)^k det / p) p^k`: an
    orthogonal basis and `g² = χ(−1) p` (`sum_quadForm`, `gauss_prime`). In even rank Gauss's sign does not enter.
- The constants close with `covol(√c L*) = c^k covol(L)⁻¹` (`covolume_scaled`, `covolume_dual`).

No Jordan decomposition at the primes of `2N`, no Chinese remainder step and no prime powers are needed.

**At 167** (`RH.LevelTheta.weight_three_167`, `independent_167`). The eleven reduced forms of discriminant `−167`, `(1,1,42)`, `(2,±1,21)`,
`(3,±1,14)`, `(4,±3,11)`, `(6,±1,7)`, `(6,±5,8)`, with the weight `(v₁ + iv₂)²`, give eleven theta series of weight 3 on `Γ₀(167)` with the
character `(−167/·)`, and these eleven are linearly independent over `ℂ`. The proof reads the `q`-expansion coefficients
`(R(m) + i√167 S(m))/(2A)` at `m = 1, 2, 3, 4, 6, 7, 8, 9, 11, 14, 21` (`shell_sum_binL`, checked by `decide`). The forms `(A, ±B, C)` have
conjugate coefficients, and the resulting integer system is triangular up to one `2 × 2` block. So the CM part of `S₃(Γ₀(167), χ₋₁₆₇)`, which
chapter 8 of the thesis counts as 11 of the space's 27, has dimension at least 11.

Open: the other 16 (a dimension or trace formula with character), and packaging these series as Mathlib `ModularForm`s. Used from the tree:
the Poisson summation and `S`-law of `WittSixteen/RankEight/SPn`, the isotropic Fourier transform of `EichlerTheta/IsoFourier`, the
`q`-expansion `ThetaEveryRank.hasSum_wSeries`, `|L*/L| = covol(L)²`, and Levent Alpöge's `covol_eq_gram`. Drawn on the site: [Theta series of every level](https://latticedefect.github.io/unified-field-lean/leveltheta.html). Lean:
[LevelTheta](../../Vendor/Whole/Jan01/LevelTheta/); joins 823, 833, 837, 841, 845.

## Two supersingular curves and their rings (1 January, join 875)

**At 167.** In characteristic 167 the endomorphism ring of `y² = x³ − 35x − 98`, `j = −3375`, is exactly the lattice of cell 12 of the network `B₂(167)`, in the algebra `(−7, −167)` (`RH.PlaneSeven.cell_twelve_is_cm7`), and under every such isomorphism the curve's Frobenius is `±π`, `π² = −167`
(`frobenius_is_pi`). Conjugation by `π` is the Frobenius `z ↦ z¹⁶⁷` of the residue field (`residue_frobenius`).

**At 2.** On the curve 49a1 the complex multiplication `ω`, `ω² − ω + 2 = 0`, is given by a formula with coefficients in `ℤ[α]`. Reduced at one prime over 2 it is the Frobenius, and at the other the Verschiebung (`reduction_is_frobenius`, `reduction_is_verschiebung`).

**At 197.** The endomorphism ring of `y² = x³ + 4x² + 2x`, `j = 8000`, in characteristic 197 is a maximal order of `(−2, −197)` (`cm8_is_cell197`), and its Frobenius is `±π`, the only elements there of norm 197 and trace 0 (`frobenius197_is_pi`, `unique_frob197`). Lean: [PlaneSeven](../../Vendor/Whole/Jan01/PlaneSeven/).

## No theta series of rank 24 is an eigenform of `T₂` (1 January, join 894)

An even unimodular lattice of rank 24 never has `r(2) = (1 + 2¹¹) r(1)`, `r(n)` the number of its vectors of norm `2n` (`RH.ThetaNotEigen.not_eigen_rank24`). Lean: [ThetaNotEigen](../../Vendor/Whole/Jan01/ThetaNotEigen/).

## Half a fibre: the surface of nine points and the star (2 January, join 1121)

The plane blown up at nine points has the odd lattice `I_{1,9}`; the `(2, 3, 7)` star, the Hodge model and the M-theory
walls have the even one, `U ⊕ E₈` up to sign. No map carries one to the other (`RH.HalfFibre.not_same_lattice`). They
differ by half a fibre: the even form is `D · E + (D · F)(E · F)`, the surface's form on `D + ½(D · F)F`
(`half_fibre`), and with it the classes of the surface are the star and the walls (`star_class`, `walls_class`). As
`F = −K` this is half the canonical class, which the surface does not have (`no_half_fibre`).

A section has square `−1` on the surface and is a null vector of the star (`section_iff_null`). The sections are the
points of `E₈` (`sections_equiv`), two meet `½|v − w|² − 1` times (`sections_meet`), and 240 do not meet the first
(`sections_off_O`). Here a section is a class with `P² = −1`, `P · F = 1`; that each is a curve is not in the tree.

## Objects the tree had written twice

A scan found pairs of definitions in bodies of work that never cited each other, and proved them equal: the 't Hooft
form of two twists and the cup square of a twist class (`kappa_eq_q`), with the theorem that a flat twisted field
exists on `L⁴` exactly when the form is even and that an odd twist costs a fixed action (`flat_iff`, `hard_floor`);
the light cone's eigenvalue and the Hecke eigenvalue of a zero (`lam_eq_heckePair`); the twelve plaquette letters of a
time slice and the twelve contacts of the close packing (`letters_eq_cuboct`); the six contacts of the hexagonal
packing and the three quark and three antiquark states (`A2shell_one_eq_states`). One inequality the Yang–Mills
programme asked for is false for SU(2) at weak coupling on every lattice (`exchange_fails`).

## Classical theorems first proved in Lean here

Mathlib at the version used here had none of these.

- The classification of the even unimodular lattices of rank 8, 16 and 24, by Mordell, Witt and Niemeier
  (`RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`, `RH.NiemeierClasses.niemeier`).
- Schoeneberg's theorem: the theta series of an even lattice of rank `2k` and level `N` transforms on `Γ₀(N)` with weight `k` and the
  quadratic character of `(−1)^k |L*/L|`, and with weight `k + ν` for a harmonic weight of degree `ν` (`RH.LevelTheta.theta_multiplier`,
  `theta_multiplierP`); the lattice Gauss-sum reciprocity behind it (`gauss_reciprocity_dual`).
- The Leech lattice has 196560 shortest vectors, classified into its three shapes (`leechMin_ncard` in
  [LeechLattice](../../Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean)), on Math Inc's port.
- Reed–Muller duality and minimum weight for every `r` and `m` (`RH.CodeDescent.rm_dual`, `rm_minWeight`); Turyn's
  construction of the Golay code (`RH.Turyn.golay_from_tensor`); the Riemann hypothesis for the zeta functions of the
  Hamming and Golay codes.
