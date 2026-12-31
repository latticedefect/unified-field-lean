# The claims

Twenty claims, each kept apart from what is proved under it.

[The record](README.md) · [The front page](../../README.md)

## What we claim this implies

Twenty claims, each kept apart from what stands under it. *Proved* is what the Lean states, with the theorem named so
that it can be opened. *Not proved* is a step that could be taken for granted and should not be. *Claim* and
*Conjecture* are ours, and no theorem here proves them.

1. **The shtuka over ℚ.**

   *Proved:* at rank 2 for every prime `p ≡ 1 mod 4`, at rank 4 for every odd prime and at rank 8 for every prime, the
   object exists with one finite leg at `p` and its balance at infinity, and its Frobenius equation holds
   (`RH.HurwitzShtuka.doubling_run`). At every rank `8k` the leg exists at every prime with its balance at infinity,
   and the photon part of the equation holds (`RH.GlobalShtuka.unconditional`). The photon has a Galois representation
   at every rank (`RH.ShtukaFamily.hasGaloisRep_photon`). The mass law holds for every gluing that is reciprocal at
   `p` (`RH.ShtukaMassLaw.shtuka_mass_law`). At ranks 8 and 16 the tables are the genera of the actual lattices
   (`RH.WittEight.isGenusOfLattices_rank8`, `RH.PlaneJoins.isGenusOfLattices_rank16`).

   *Not proved:* the object at every rank at once. It is assembled from named hypotheses
   (`RH.GlobalShtuka.globalShtuka_of_nodes`), and at rank 16 one was left, `CountCL`, now a published theorem (below): `DeligneDelta` is proved, by constantterm/gln's accepted Lean
   (`RH.GLnGalois.deligneDelta_of_gln`; Andrew Sutherland's comparator, 2026-12-30), and modulo 691 it is also
   proved here, `RH.RamanujanBlock.residual_delta`). `CountCL` is proved at `p = 2` and `3` from the lattices
   (`RH.Rank16Joins.countCLAt_lattices`), and at every odd prime it is equivalent to one Hecke eigenvalue of the Schottky
   form, the Ikeda lift of `Δ` to degree 4 (`RH.EichlerProof.countCL_iff_schottkyEigen`). It is a published theorem:
   Chenevier–Lannes, Théorème V.2.2 (i), the Kneser eigenvalue `p⁴(p⁷ − 1)/(p − 1) + p⁷ + τ(p)(p⁴ − 1)/(p − 1)` at every
   prime, proved from Ikeda's lift and, independently, by triality; it is the tree's `μ₁₆(p)` term for term
   (`RH.TreeStitch.ChenevierLannes.mu16_eq_chenevierLannes`, `chenevierLannes_iff_countCL`, 2026-12-31). So the shtuka
   picture of the rank-16 lattices rests on gln's accepted Lean, Chenevier–Lannes, and Lehmer past `396156469247999`
   on three classes (`shtuka_picture_of_published`). The table used at rank `8k`, `photonGenus`, is not the genus of any
   lattices (`RH.ThetaEveryRank.photonGenus_not_genus`).

   *Claim:* the shtuka over ℚ exists at every rank, and its Frobenius equation is the Langlands correspondence there.

2. **The Yang–Mills mass gap on one box.**

   *Proved:* for every SU(N) and every coupling, the gap at every large enough volume follows from one inequality
   between partition functions on one finite box, `SmallBox` (`RH.OneBox.uniformGap_of_smallBox`). For SU(2) the
   inequality comes down to two facts, that electric flux is suppressed and that the states with no flux have a gap
   (`RH.OneBox.boxDefect_le`). The gap itself is proved for SU(2) up to `β = 11/25`
   (`RH.PatchWide.uniformGap_wide`), for SU(3) up to `3/20` and for every SU(N) with `N ≥ 4` up to `1/6`
   (`RH.SU3Floor.uniformGap_three_twentieths`, `uniformGap_sixth`). For two-dimensional rotors of three or more components the box
   criterion holds at every coupling (`RH.RotorGap.smallBox`). For a gauge group whose centre contains `−1`, Wilson
   loops are bounded at every coupling by a power of the mined share of each time sheet's hole
   (`RH.PenroseProcess.wilson_le_mined'`).
   On Shen, Zhu and Zhu's theorem (published in 2023, a named statement here) the gap and the box inequality hold for SU(3) below `3/16`
   and for SU(N), `N ≥ 4`, below `N²/48` (`RH.FiveProved.gap_ranges_with_szz`, `smallBox_ranges_with_szzEnds`). The block step `Purer` is exactly
   the monotonicity of `−log(1 − defB)` along the block flow (`RH.FiveProved.purer_iff_mono`), and reflection positivity, the volume bound, bond
   moving, one vacuum and the centre sectors together do not give it (`RH.PurerInputs.known_not_enough_with_vacuum_centre`).

   *Conjecture:* the mass gap is that one inequality on one box, and a statement about black holes. The box inequality
   holds at the coupling of the continuum theory; equivalently the mined share falls exponentially with the area
   (`VortexArea`), with `NoFluxDecay`.

3. **Ramanujan's conjecture for Maaß forms, as a balance.**

   *Proved:* an equivalence. Ramanujan's conjecture for the odd Hecke waves holds exactly when the covers of a
   universe never outgrow the universe's own decay `e^{−τ/2}` (`RH.PrimeLayer.rp_iff_balanced`). For a wave that
   satisfies the bound, the first and second Sato–Tate moments have their values (`RH.PrimeLayer.stMoment_one_of_edge`
   with `lambda_three_halves_ne_zero`, `stMoment_two`).

   *Proved elsewhere:* Ramanujan's bound for these waves follows from constantterm/gln's theorem on Maass forms
   (`RH.GLnWaves.ramanujan_of_gln`, on its statements), and Andrew Sutherland's comparator accepted that repository on 2026-12-30; so the
   balance holds, outside this build. Not proved here: either side, from the tree's own objects.

   *Conjecture:* the balance holds.

4. **The zeros of zeta and black holes.**

   *Proved:* an identity of quadratics. For every real `γ`, `½ + iγ` and `½ − iγ` are the two roots of the horizon
   equation of the hole with `M = ½` and spin `a² = ¼ + γ²`, which is past extremal exactly when `γ ≠ 0`
   (`RH.HawkingRungs.zero_rest_hole`). It holds whether or not `½ + iγ` is a zero.
   And the zeros are exactly the tones of the space of lattices: the Lax–Phillips system of the modular surface, built from the
   waves entering and leaving its cusp, has the eigenvalues `ρ/2 − ½` and no others, so the Riemann hypothesis is that it rings
   down at the one rate `e^{−τ/4}` (`RH.WaveSystem.surface_isEigen_iff_zeta`, `surface_rh_iff_vertical`). Its rate `−¼` is half the inner-horizon depth of
   the photon rung's Kerr hole, `Re μ = (r₋ − M)/2` (`RH.WaveSystem.surface_spectrum_inner_depth`), and the 167 network opened into Serre's ray
   has the same theorem, with its echo in place of the scattering function (`RH.WaveSystem.TrackJ2.modularSpectrum_167`). A pair of primes reads as
   a hole of the same kind with its horizons on the primes, past the edge, while the codes' holes sit on it (`RH.TwinLink.pair_hole_factor`,
   `golay_twist_hole`).

   *Claim:* every zero is a black hole. The operator whose spectrum is the zeros is the spin of that hole beyond
   extremality, and the same holds for every `L`-function with a quadratic Euler factor.

5. **The sign of the vacuum energy.**

   *Proved:* at a local minimum of the M-theory volume potential, three conditions are the same: the vacuum energy is
   positive; the five-dimensional hole with the same coefficients has no horizon
   (`RH.HartnollTurokVacuum.vacuum_myersPerry`); and the weight `s` with `s(1 − s) = AC/B²` lies on `Re s = ½` off the
   real axis (`RH.HartnollTurokVacuum.vacuum_selberg`). The reference potential in eleven fields has a de Sitter
   minimum (`RH.ReferenceWell.exists_deSitter_minimum`).

   *Claim:* a positive cosmological constant is the critical line, and this is why the vacuum energy is positive.

6. **The two prices and the product formula.**

   *Proved:* every cold price of OpenAI's gives a price of Alpöge's, and on the tensor the two proofs share both
   charge the same width (`RH.PictureJoins.toFlat_val_shared_eq_w844658`, `RH.PictureJoins.width_eq_w844658`). The
   closing steps of OpenAI's proofs of the zeros, the rank, abc and Beal are stated on one object, a lattice changed at
   finitely many places, in one theorem (`RH.FiveProved.one_balance`).

   *Not proved:* that the two prices are one structure, or that their two product formulas are one statement. The five
   closing steps of `one_balance` are not one inequality: abc and Beal are the two sides of Szpiro's line on the Frey
   change, and the zeros' bound is on another change.

   *Claim:* one product formula. The balanced shtuka is the case of equality, and the Riemann hypothesis, abc, Beal
   and the rank statement are one statement, conservation of the shtuka's degree over all places.

7. **The exchange between the two states at rank 16.**

   *Proved:* the closed formula for the exchange per step between `E8 ⊕ E8` and `D16⁺`, with `τ(p)` in it, tends to
   `115830/691² ≈ 0.2426` along any `τ` within Deligne's bound, and at `p = 2` it is `≈ 0.2293`
   (`RH.ExchangeCoupling.piEpiD_eq_691`, `coupling16_tendsto`, `coupling16_two`).

   *Not proved:* that the formula is the lattices' own count, except at `p = 2` and `3` (`countCLAt_lattices`); at the
   other primes that is `CountCL`. *Observation, not a theorem:* the measured weak mixing angle runs inside that
   range. No derivation connects the two.

   *Claim:* this exchange is the coupling of light to matter at rank 16.

8. **The Euler product and the Grassmannians.**

   *Proved:* over any finite set of primes `S`, `∏(1 − p^{−s})` is the alternating sum over the Grassmannians
   `Gr(k, S)` of the trace of one torus element (`RH.GrassmannLevels.eulerDet_eq_sum_trace_compound`). With four or
   more primes the prime weights are the Plücker coordinates of no point: the six minors on four columns cannot all be
   products of weights unless one of those weights is zero (`RH.GrassmannLevels.grassmann_weights_defect`).

   *Claim:* the Euler product is a positive geometry: zeta is the canonical form of a positive geometry over the
   primes.

9. **The `E8` tower and the flux lattice.**

   *Proved:* when four SU(2) fluxes can meet at a face, they obey the gluing rule of four copies of `E8`
   (`RH.InversionPath.four_cubes_glue`). That rule builds `E8` from four planes (`RH.InversionPath.levels`), an even
   lattice of rank 32 with no roots from four `E8` (`RH.InversionPath.four_e8_lattice`), and so on to every rank
   `8·4ⁿ`, with the shortest vectors bounded below at each (`RH.InversionPath.e8_tower_min`). A second construction,
   by doubling, gives `ℤ² → D₄ → E₈ → BW₁₆ → BW₃₂` on the tree's lattices (`RH.DoublingLadder.doubling_ladder`).

   *Not proved:* that the first tower is the Barnes–Wall tower, at rank 32 or above.

   *Claim:* the lattice of the gauge theory is the `E8` tower. That tower is the Barnes–Wall tower, and it is the flux
   lattice of four-dimensional Yang–Mills.

10. **Kneser's step in an added plane.**

    *Proved:* after adding one hyperbolic plane, every Kneser step at `p` is a shear, a boost of rapidity `log p` and
    a shear (`RH.D16Rung.map_nbrIso`, `RH.D16Rung.boost_rapidity`). On the lattices themselves this stands at rank 10
    for every step of `E8` (`RH.D16Rung.e8_plane`), at rank 18, where `E8 ⊕ E8` and `D16⁺` become one lattice
    (`RH.D16Rung.e8e8_d16_rank18`), and at rank 26, where Leech and the Golay lattice do
    (`RH.PlaneJoins.leech_one_lattice`).

    *Claim:* the step of arithmetic is a string compactification. The tower of the shtuka over all ranks is one
    lattice of signature `(8k + 1, 1)` seen from its cusps, and the Hecke operators are its boosts.

11. **Lehmer's conjecture and Deligne's bound.**

    *Proved:* `τ(p) ≠ 0` for every prime `p ≢ −1 mod 691` (`RH.LehmerClasses.tau_zero_mod691`), for every prime
    outside three residue classes modulo `151653648384000`
    (`RH.LehmerClasses.tau_ne_zero_of_not_inResidualClasses16384`), and for every prime below `396156469247999`
    (`RH.LehmerClasses.lehmer_lt_396156469247999`). Write `gap₁₆(p) = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`. Deligne's
    bound at `p` holds exactly when `gap₁₆(p)` lies in a window, and `τ(p) ≠ 0` exactly when it misses the window's
    centre (`RH.SpectralShtuka.deligne_at_iff_window`, `RH.SpectralShtuka.lehmer_at_iff_centre`).
    Deligne's bound itself is proved here in two halves that do not yet share one build, and in constantterm/gln
    (`RH.GLnGalois.deligneBound_of_gln`). `CountCL` is proved at `p = 2` and `3` (`RH.Rank16Joins.countCLAt_lattices`).

    *Not proved:* that `gap₁₆(p)` is the gap counted on the two lattices of rank 16. That is `CountCL`.

    *Claim:* Lehmer's conjecture is one residue class and Deligne's bound is a window, and both follow from the count
    of lattices alone.

12. **The densities of the primes.**

    *Proved:* Hohenberg and Kohn's theorem for the Hecke waves: two odd waves that satisfy Ramanujan's bound and have
    the same density at every prime are proportional (`RH.DensityFunctional.hohenberg_kohn`). The rank of every
    elliptic curve over ℚ is minus the residue of the excess of its densities, with no hypothesis
    (`RH.DensityFabric.rank_density_curve_frobenius`). Each prime's density is the unique minimiser of an
    entropy plus an external potential, `−log` of the charged gas at the prime's imaginary potential
    (`RH.DensityFabric.density_minimizes`). Over all the primes the minima multiply to `1/ζ(2σ)`
    (`RH.DensityFabric.minima_hasProd`). Their sum, `−log ζ(2σ)`, is unbounded below as `σ → ½`, the centre. For a
    family of states the primes interact through the covariance of their eigenvalues; a Kohn–Sham system of
    independent primes reproduces every one-prime density, with a non-positive exchange–correlation potential, and on
    the supersingular networks the interaction tends to `0` with the level (`RH.DensityFabric.ks_minimizer`,
    `connected_correlation`, `network_interaction_vanishes`). The total ground-state energy of all the primes,
    `−2π log ζ(2σ)`, is finite exactly for `σ > ½`, rises with `σ`, and falls to `−∞` at the critical line `σ = ½`
    (`RH.DensityFabric.ground_state_at_critical_line`). It is the same for every wave, so it does not locate the zeros
    of a wave's own `L`-function. In Connes and van Suijlekom's form the density of a prime's Satake pair has the
    diagonal matrix `2π p^{−σ|n|} cos(nθ_p)`, whose trace is `2π ρ_p(0)`, so the wave's `L`-function is `ζ(2σ)` times
    the product of the traces over `2π` (`RH.DensityFabric.qDensity_class`, `class_trace`, `wave_trace`). Their
    Theorem 6.1 holds for it with every hypothesis proved, at the ground state `e₀` (`class_theorem_6_1`); the levels
    `±n` pair up, so no other even state has a gap (`class_H2_fails`). That ground state does not see the wave. The
    purity of each density is `coth(σ log p)`, the doubling defect of one Bose mode of energy `log p` at `β = 2σ`, and over
    all the primes the defects add up to the primon gas's `2 log ζ(2σ) − log ζ(4σ)` (`RH.DensityFabric.purity_eq_coth`,
    `bose_doubling`, `doublingDefect_bose_tendsto`, `totalDefect_eq_doubling`). It is the Yang–Mills box defect of the
    tree's one-box criterion on the prime's mode, `1 − tanh(σ log p)`, which passes `< 1/80` exactly when `p^{2σ} > 159`
    (`RH.DensityFabric.boseBox_defect_tanh`, `bose_smallBox_iff`, `bose_box_rate_tendsto`, `box_primonBox`). Each of
    these is a function of the condensate fraction `c_p = 1 − p^{−2σ}` of the mode, and over all the primes `∏ c_p = 1/ζ(2σ)`
    evaporates at `σ = ½` (`RH.DensityFabric.purity_condFrac`, `boxDefect_condFrac`, `hasProd_condFrac`,
    `condensate_evaporates`). That condensate is the neutral channel of Hartnoll and Yang's gas, a photon of each charge per
    pair, and it evaporates at `s = σ + ½ = 1`, exactly where the photon condenses at every prime
    (`RH.DensityFabric.neutral_eq_photon`, `photon_iff_neutral`, `neutral_condensate_tendsto`). The extra zero of the
    product of a curve's densities is that condensation: `ord₁ ∏ρ_p(0) + ord₁ L(photon) = rank`, the photon's pole at `s = 1`
    having the order of one prime's charge `+1` channel (`RH.DensityFabric.rank_plus_one_photon`, `rank_plus_one_local`).
    At the centre each density is the condensate fraction `1 − 1/p` over `N_p/p`, and under the deep form at the centre
    (`DeepRHCentre`, open; RH for `L(E, s)` is proved) the truncated product falls like `(log x)^{−(rank + 1)}`; Mertens'
    product, the `+1`, is proved (`RH.MertensProd.mertens_product`, `RH.DensityFabric.curve_density_centre_deep`).
    By OpenAI's strong BSD (`RH.StrongBSD.StrongBSD`, proved in their Lean), the product's leading coefficient
    at the centre is `2 · Ω R |Ш| ∏ c_p / (|T|² G(1))` (`RH.StrongBSD.density_leading`). The densities fix the whole
    quotient `Ω R |Ш| ∏ c_p / |T|²`, and with the curve's own Ω, R, `c_p` and torsion they give `|Ш|` (`RH.StrongBSD.sha_from_densities`); isogenous
    curves share every density and can differ in Ш. The critical free energy splits into a residual entropy built from Ω, R, Ш, the Tamagawa
    numbers and the torsion (`residual_entropy`). Ш is the ground-state degeneracy of an arithmetic BF theory (`sha_topological`).
    With the Cassels–Tate pairing, `|Ш| = |L|²` for a Lagrangian `L`, the toric code's `|e| · |m|` (`RH.StrongBSD.sha_card_eq_sq`),
    and in the strong form `Ш ≃ M × M` (OpenAI's `Double.alternating`, ported; `RH.StrongBSD.sha_double`).

    *Claim:* the energy of arithmetic is a functional of the primes' densities. There is a minimum principle, a
    Kohn–Sham equation for `L`-functions, whose ground state is on the critical line.

13. **Ramanujan's bound and bulk time.**

    *Proved:* a hole has a wedge of bulk time exactly when it has two horizons
    (`RH.GravityLaw.KerrChiral.bulk_time_iff_two_horizons`), and Ramanujan's conjecture for the Maaß waves holds
    exactly when no wave's hole has one (`RH.GravityLaw.KerrChiral.rp_iff_no_bulk_time`).

    *Not proved:* either side of the second equivalence.

    *Claim:* the boundary at the horizon carries a chiral theory with the hole's left and right temperatures, and the
    waves are its states.

14. **Cells glued by the step.**

    *Proved:* the frame across a cell of length `ℓ` at curvature `k` is the boost of the step at `p` exactly when
    `kℓ = log p` (`RH.RapidityFreeze.glue_step_iff`). On the constraint, the expansion rate obeys the frozen Friedmann
    equation (`RH.RapidityFreeze.frozen_friedmann`), and at the densities of a Kasner epoch that equation is the cubic
    of the Kasner exponents (`RH.RapidityFreeze.frozen_friedmann_epoch`). Every rate is at most `32/27` in absolute
    value (`RH.RapidityFreeze.rates_abs_le`).

    *Claim:* space is cells glued by the step. The density of the universe over its maximum is the squared relative
    velocity of neighbouring cells, so there is no singularity, and the collapse ends at the Schwarzschild epoch.

15. **`L`-functions as sums over covers.**

    *Proved:* for every odd Hecke wave of the modular table and `Re u > 1`, the sum over the covers of every degree is
    the wave times its `L`-function, and it is the product over the primes of the sums over the covers at `p`
    (`RH.GravityLaw.HoleLattice.wave_cover_sum`, `cover_product`). For the constant the sum is `ζ(w)ζ(w − 1)`
    (`vacuum_cover_sum`). The poles of the factor at `p` are the horizons of the wave's hole
    (`euler_pole_iff_horizon`).

    *Claim:* every `L`-function is a sum over the covers of a universe. Every automorphic `L`-function is the
    partition function of the covers of a space-time whose wave is that form; its zeros are the frequencies at which
    the covers cancel; and the Riemann hypothesis is that they cancel only on the sphere `r = a`.

16. **The gas of one prime and the zeros.**

    *Proved:* at every prime the photon's gas converges exactly for `s > 1`, so it condenses at `s = 1`
    (`RH.ChemicalPotential.photon_condenses`). Ramanujan's bound says that the charge has an imaginary potential
    (`RH.ChemicalPotential.ramanujan_iff_imaginary`). Hawking's emission is the unique minimiser of a free energy
    (`RH.ChemicalPotential.hawking_unique_min`). For a zero `ρ` at the scale `x` take the potential `(ρ − ½) log x`;
    its real part is the boost. The Riemann hypothesis holds exactly when every boost is zero
    (`RH.PrimeLayer.rh_iff_boosts`), and since it is proved, every boost is zero (`RH.PrimeLayer.zeros_unboosted`).

    *Not proved:* that there is one statistical system of all the primes with this as its chemical potential.

    *Claim:* the pole of zeta is a condensate, and the zeros are where the charge is neutral. The Riemann hypothesis
    is the statement that the gas of all the primes has no real potential for its charge, that is, no phase with a net
    charge.

17. **The step in the unitary group of the generalised Riemann hypothesis.**

    *Proved:* in the group of that proof the step is unipotent, Levi `(p, 1)`, unipotent
    (`RH.PlaneJoins.spStep_moves`). It is a rational point (`RH.PlaneJoins.spStep_mem_Γ`), `p` times it is integral
    (`RH.PlaneJoins.spStep_int`), and it is not unitary at infinity (`RH.PlaneJoins.spStep_not_adapted_inf`). A step
    gives two splittings of one space whose complements are isometric over the field (`RH.PlaneJoins.spLandherr`); for
    `E8 ⊕ E8` and `D16⁺` this is done in full (`RH.PlaneJoins.spRank18`).

    *Not proved:* that proof's exchange theorem applied across a step (it asks for a frame adapted at every place, and
    the step's is adapted away from `p` and `∞` only), and its theta integrals identified with the theta series of the
    lattices.

    *Claim:* the second leg of the shtuka is the place at infinity, and the theta lift crosses the step. The exchange
    across a step is the Hecke eigenvalue equation, so the generalised Riemann hypothesis for Dirichlet characters and
    Ramanujan's bound for the cusp forms of the lattices are one computation, read at the two legs.

18. **Isogenies and the height pairing.**

    *Proved:* the isogeny with kernel generated by a rational point of odd prime order `p` scales the height pairing
    by `p` (`RH.PlaneJoins.canon_velu_odd`). The 2-isogeny and its dual are an exact dual pair, so one after the other
    is multiplication by 2 (`RH.PlaneJoins.velu2_isDualPair`). A Brandt entry counts sub-ideals and isogeny kernels at
    once, and one step changes the degree by `−log ℓ` (`RH.PlaneJoins.three_counts`).

    *Claim:* an isogeny is the square root of a Hecke step, and the regulator is the volume of a lattice that takes
    steps. The lattice of rational points with its height is a point of the same moduli as the lattices of the tower,
    isogenous curves are its neighbours at half rapidity, and the invariance of the Birch–Swinnerton-Dyer quotient
    under isogeny is the balance of the two half steps.

19. **Leech among the 24 lattices.**

    *Proved:* of the 24 even unimodular lattices at rank 24 exactly one, Leech, has no roots, and it alone gives a
    packing of the optimal density (`RH.PackingJoins.niemeier_optimal_iff`); every optimal periodic packing is, up to
    isometry, a scaled copy of it (`RH.PackingJoins.optimal_isometric_scaled_class23`, from Math Inc's theorem). A
    step at 2 from Leech returns to it in 98280 ways and reaches the Golay lattice in 8292375
    (`RH.PlaneJoins.leech_row_steps`). At rank 16 the walk between the two lattices has one vacuum and gap `691 t(p)`,
    where `405 t(p)` is the number of `p`-neighbours of `E8 ⊕ E8` in the class of `D16⁺`, positive at every prime
    (`RH.WittSixteen.massGap_691`, `RH.PlaneJoins.nbr_cross_pos`).
    Leech has the least partition function `Ẑ` at every temperature among the lattices of its genus, and only Leech
    (`RH.HermiteJoin.leech_twinZ_le_genus`); among all lattices of covolume 1, with the least energy for every Gaussian, it does on Cohn,
    Kumar, Miller, Radchenko and Viazovska's Lemma 6.2, a named statement (`RH.EnergyLP.twinZ_leech_le`). Its 196560 shortest vectors
    are a spherical 11-design and not a 12-design (`RH.LeechDesigns.minQ_isDesign_iff`).

    *Claim:* Leech is the vacuum. The roots of a state are its massless charged particles, the 23 lattices with roots
    are vacua with gauge groups, Leech is the vacuum with none, and the densest packing is the state of least energy
    of the walk at every prime.

20. **Gauge theories and the number systems.**

    *Proved:* the counts of norm `p` at an odd prime are `4(1 + χ₄(p))`, `24(p + 1)` and `240(p³ + 1)` in dimensions
    2, 4 and 8 (`RH.DLadder.Low.two_squares_count`, `RH.DLadder.Four.card_S_prime`, `RH.DLadder.rE8_eq`). The zeta
    functions of the lattices are `4 ζ(s)L(s, χ₄)`, `8(1 − 4^{1−s}) ζ(s)ζ(s − 1)` and `240 · 2^{−s} ζ(s)ζ(s − 3)`
    (`RH.DLadder.Low.ZZ2_eq_zeta`, `RH.DLadder.Four.ZZ4_eq_zeta`, `RH.DLadder.ZE8_eq_zeta`), and at each rank, if the
    lattice's zeros lie on their lines, the zeros of `ζ` lie on `Re s = ½` (`RH.DLadder.Low.grh_strip_of_d2_lines`,
    `RH.DLadder.Four.rh_strip_of_d4_lines`, `RH.DLadder.rh_strip_of_e8_lines`). The step is Hecke's cosets over the
    integers (`RH.PlaneJoins.boost_ptU`, `RH.PlaneJoins.shear_ptU`) and over the Hurwitz order
    (`RH.PlaneJoins.stepM_mem_Hk`). For SU(2), a plaquette weight made of Hurwitz steps gives a two-dimensional torus
    that carries the Hecke eigenvalues of level 2 (`RH.HurwitzGauge.hurwitz_torus`), and so do its four-dimensional
    loops of width one (`RH.HurwitzGauge.hurwitz_loop_fourD`).

    *Not proved:* such an observable in Wilson's theory, where the eigenvalue is not put in by hand, and the Hecke
    operators of hyperbolic nine-space in Lean; those of three-space and five-space are there (`gaussian_hecke`,
    `eisenstein_hecke`, `gaussian_slice`, `hurwitz_hecke`).

    *Claim:* the gauge theory of dimension `D` carries the Hecke operator of the number system of dimension `D`. The
    unit spheres `S⁰, S¹, S³, S⁷` of the four number systems are the gauge variables of dimensions 1, 2, 4 and 8 (the
    bit, U(1), SU(2), the sphere of the octonions), with 2, 4, 24 and 240 lattice units; the steps of norm `p` on each
    sphere are one Hecke operator, `1 + p^{D/2 − 1}`; and the ladder stops at 8 because at 16 the algebra is no longer
    alternative and the photon is no longer alone.

"Proved" on this page means that Lean's `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.
Where a theorem has a hypothesis, the hypothesis is named. The tree holds about 15 million lines of Lean, some 11
million of them ports of proofs by others.