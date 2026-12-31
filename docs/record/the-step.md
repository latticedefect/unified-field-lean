# The step, its hole and its charge

The one object: a lattice changed at one prime. What its quadratic, its charge, its step and its zeta function are.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [The shtuka over ℚ](https://latticedefect.github.io/unified-field-lean/shtuka.html), [The hole of a prime](https://latticedefect.github.io/unified-field-lean/physics.html), [The Kerr factor](https://latticedefect.github.io/unified-field-lean/kerr.html).

## What a shtuka is

A shtuka is the object behind the Langlands correspondence over function fields: a bundle changed at a few points, the
change balanced, with Frobenius acting on it. At a single prime there are Scholze's p-adic shtukas. For all of ℚ at
once we know of no published definition. The candidate here is a lattice changed at one prime, balanced in degree with
infinity as a place, with a Frobenius equation (`RH.CdBalance.AbsShtukaInf`; with the finite leg balanced alone
`RH.AbsoluteShtuka.AbsShtuka`; glued over the primes `RH.GlobalShtuka.GlobalShtuka`). It is built with no hypothesis
at ranks 2, 4 and 8, at every prime where it can exist (`gaussShtukaInf`, `d4ShtukaInf`, `e8ShtukaInf`,
`RH.HurwitzShtuka.doubling_run`). The first of its systems of eigenvalues, the part every step leaves alone, has its
Galois representation at every rank `8k` (`RH.ShtukaFamily.hasGaloisRep_photon`). [Its
page](https://latticedefect.github.io/unified-field-lean/shtuka.html) gives the definition, a step you can watch, and
what it does not do yet.

## The shtuka of the rank-16 lattices, on accepted and published theorems

The two even unimodular lattices of rank 16, `E₈ ⊕ E₈` and `D₁₆⁺`, glued at every prime by their `p`-neighbours, carry the
shtuka picture `RH.PhaseIndependence.Shtuka.ShtukaPicture`: sixteen statements, from the rank-8 photon to rank 16 woven
with its spectrum and gap, `Δ`'s Satake roots on the spin circle of the rung `p¹¹ + 1` at `Re s = ½`, the independence of
`Δ`'s angles, ERH and the twists mod 5040. When it was written, on 13 December, it had four inputs: the lattices' neighbour
count at the odd primes (`CountCL`), `Δ`'s `ℓ`-adic representation (`DeligneDelta`), Deligne's bound (`DeligneBound`) and
Lehmer at the primes (`LehmerTau`). Now:

- **`DeligneDelta` and `DeligneBound`** follow from constantterm/gln's accepted Lean (`RH.GLnGalois.deligneDelta_of_gln`,
  `deligneBound_of_gln`), fed into the picture on 30 December (`RH.TreeStitch.LinksGlnShtuka.shtuka_picture_of_gln`).
- **`CountCL` is a published theorem.** G. Chenevier and J. Lannes, *Automorphic Forms and Even Unimodular Lattices*
  (Ergebnisse 69, 2019; arXiv:1409.7616), Théorème V.2.2 (i): for every prime `p` the Kneser operator on
  `[E₈ ⊕ E₈] − [E₁₆]` has the eigenvalue `p⁴(p⁷ − 1)/(p − 1) + p⁷ + τ(p)(p⁴ − 1)/(p − 1)`. That is the tree's `μ₁₆(p)` term
  for term (`RH.TreeStitch.ChenevierLannes.mu16_eq_chenevierLannes`); the tree's `CLSpectrum genusNbr` is that statement,
  and it is equivalent to `CountCL` (`chenevierLannes_iff_countCL`) and to the Schottky form's Hecke relation at `D₄`
  (`schottkyEigen_of_chenevierLannes`). They prove it twice: from Ikeda's lift of `Δ` to degree 4 (Ann. of Math. 154,
  2001), which spans `S₈(Sp₈(ℤ))`, with Eichler's commutation relations; and, independently of Ikeda, by triality for
  `PGSO₈` over `ℤ`. The tree has it from the lattices themselves at `p = 2` and `3` (`RH.Rank16Joins.countCLAt_lattices`).
- **Lehmer** holds at every prime below `396156469247999` and off three classes mod `151653648384000`
  (`RH.LehmerClasses`). Given `CountCL`, at the rest it says that the cusp count `691·cuspT(p)` is never exactly the
  window's centre `(1 + p + p² + p³)(1 + p¹¹)` (`RH.SpectralShtuka.lehmer_at_iff_genus_count`).

So **`RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published`**: the shtuka picture of the rank-16 lattices, every field,
on constantterm/gln's three statements, Chenevier–Lannes's theorem, and Lehmer at the primes past `396156469247999` in three
classes. In `shtuka_picture_of`, Lehmer enters one field only, the phases of `Δ` (`delta_phases_of_gln`). The other fifteen fields hold with no
Lehmer hypothesis, as one theorem (`RH.TreeStitch.PictureButPhases.picture_but_phases_of_published`), and the picture is exactly those fifteen and the
phases (`shtukaPicture_iff`).

What it teaches. At rank 16 the shtuka is a count of grids. Its Galois side, `Δ`'s representation and Deligne's bound, is the
automorphic theory of `GL₂` that gln carries. Its geometric side, the walk between the two grids, is Chenevier and Lannes's
eigenvalue: the Ikeda lift of `Δ`, read on lattices. The one input left, Lehmer, is the statement that the walk's cusp
count never lands on the centre of its window.

**Rank 24.** The 24 Niemeier lattices. Chenevier and Lannes determined the 24 eigen-systems of their neighbour operators (Théorème E,
their Theorem IX.4.10, on Arthur's classification): each is a sum of blocks built from eleven constituents. Seven are here:
`Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` from constantterm/gln by one lemma for every normalised level-one eigenform, and `Sym² Δ`, the
symmetric square of `Δ`'s representation, built as a map `GL₂ → GL₃` (`RH.TreeStitch.Rank24Gln.constituents_of_gln`). The other
four are Siegel forms of genus 2 with Weissauer's 4-dimensional representations, published. So the Frobenius equation of the
rank-24 genus holds on gln and those two published theorems (`globalHolonomy_rank24_of_published`).

**Rank 32.** The genus has too many classes to list, so the tree reads any genus of rank 32 through its theta series
(`RH.Rank32Node`): theta sees two systems, the photon and `Sym² Δ₁₅ ⊕ [29]`, and the second needs Deligne's representation of
`E₄Δ`, the cusp form of weight 16. constantterm/gln gives it as it gives `Δ`'s: `E₄Δ` is their eigenform of weight 16, from the
Hecke relation of the one-dimensional weights (`RH.TreeStitch.Rank32Gln.isEigenform_f16`, `repAt_a16_of_gln`). So every system
theta sees satisfies the Frobenius equation, for any genus with its own conditions (balanced counts, Eichler's relation in degree
one, theta in `M₁₆`), and what is left at rank 32 is the Siegel side (`globalHolonomy_rank32_of_gln`).

*Not here:* Chenevier–Lannes's and Ikeda's proofs in Lean (named and cited, as Lindenstrauss is for Root I); Lehmer on the
three classes; the object at every rank at once (the table used at rank `8k` is not a genus,
`RH.ThetaEveryRank.photonGenus_not_genus`).

## The quadratic of a step is the quadratic of a spinning black hole

At each prime `q` an eigenvalue `λ` of a step gives `X² − λX + q`. Its two roots are twice the two horizons of a
rotating black hole of mass `λ/4` and spin `√q/2`. So a formula about that hole is a formula about the step, and the
ones below are proved as exact identities. They show one algebra behind both. They do not say that a lattice is a
black hole. For the hole of a step:

- its Frobenius roots are its temperatures: `α, β = √q · 2π(T_L ± T_R)` (`RH.KerrCFT.frobenius_of_temps`);
- its two horizons are one point of the modular curve. Put on the imaginary axis at `i r₊/a` and `i r₋/a`, the flip
  `τ ↦ −1/τ` exchanges them, both carry the same `j`, and for the hole of the prime `q` (mass `(q + 1)/4`, spin
  `√q/2`) they are `i√q` and `i/√q`, the fixed point of Fricke's involution of level `q`, with the temperatures `n`
  and `n + 1` times `1/√q` for `q = 2n + 1`, once multiplied by `2π` (`RH.HoleComplexTime.flip_swaps_horizons`,
  `same_curve`, `rung_fricke`, `rung_forms`). Past full spin the two points leave the axis for the circle `|z| = 1`,
  the other wall of the billiard, and Ramanujan's bound is that every wave's points are on that circle
  (`horizon_wall`, `rp_iff_circle`; an equivalent form of the bound, not a proof);
- its heat and its spin add to one, `4Mκ₊ + (2MΩ₊)² = 1`, the two parts read on the areas of its horizons; read at the
  ratio `pˢ`, the heat of a prime's hole is Euler's factor `1 − p^{−s}`, so `ζ(s)` is the product of the inverse heats
  of the prime holes for `Re s > 1`, and at a ratio `e^{2iθ}` the squared heat is the Sato–Tate weight `4 sin²θ`
  (`RH.HoleComplexTime.heat_add_spin`, `zeta_is_heat`, `wave_heat`; Euler's product read as a surface gravity, nothing about `ζ` follows from it);
- it is Yang–Mills plaquettes glued on a link. Read each plane of a Myers–Perry hole at its horizon as one SU(2)
  plaquette `Uᵢ = (r + i aᵢ)/√(r² + aᵢ²)`: then the metric's own surface gravity is `κr + ½ = Σ(½tr Uᵢ)²`, the
  horizon's area over that of a round sphere of radius `r` is `∏(½tr Uᵢ)⁻²`, and gluing one more plaquette adds two
  dimensions (`RH.SharedLink.temperature_is_plaquettes`, `area_is_plaquettes`, `glue_plane`). The hole keeps only the
  traces of the plaquettes and not how they lie to each other (`hole_is_blind`), and the drop at a link depends on
  exactly that;
- with real horizons its Cardy entropy is a quarter of its horizon area, the entropies of the two horizons are the
  Frobenius roots `α` and `β` in units of `2πJ/√q`, and so their product is `(2πJ)²`
  (`RH.FabricEntropy.cardy_eq_area`, `entropy_product`);
- the first law of black-hole mechanics holds along it, with the area, the temperature and the angular velocity taken from
  the Kerr metric (`RH.HawkingRungs.first_law_high`, `RH.GravityLaw.Horizon.first_law_of_metric`);
- for the hole without spin in anti-de Sitter space, in every boundary dimension `d > 2`, the free energy is the limit
  of the Einstein action, and the slope of the off-shell free energy is `ρ^{d−3}` times the Hecke polynomial of degree
  `q = d/(d − 2)` (`tendsto_action_sub`, `RH.HorizonFreeEnergy.hasDerivAt_offShell`,
  `RH.HorizonHecke.horizon_is_hecke_factor`);
- the second law is an identity on its Hecke step, and its gap is a lower bound on entropy production
  (`YangMills.Walk.hasDerivAt_R`, `loss_log_le_dissipation`);
- the total curvature of its ergosurface is its ratio of temperatures, `4π T_R/T_L`, and the horizon detector of the
  Kerr geometry vanishes exactly on Hecke's polynomial (`ergoCurvature_temps`, `detectH_hole_eq_zero_iff`);
- its balance of degree at infinity is a covolume: the product formula (`degChangeInf_eq_log_covolume`), and the
  Čerednik–Drinfeld shift is balanced exactly at the half twist `q^{−1/2}` (`cdMod_balancedInf_iff`);
- the numerator of Siegel's mass divides the product of its gaps: 691 at rank 16 (`RH.ShtukaMassLaw.mass_dvd_cuspDet`,
  `rank16_genus_law`);
- written as a space-time with a torus of symmetries, the kind of metric the last open target quantises, its surface
  gravity, angular velocity, area, angular momentum and mass are readings of its fields at the horizon, and the energy
  of that metric is `2√(M² − a²) = 4TS`, the difference of its two horizons; the mass is `2TS + 2ΩJ` and the free
  energy is half the mass (`outer_reading_iff`, `hole_gowdy_first_law`, `hole_ledger`). That energy is not the mass
  (`energy_is_not_the_mass`), and in the extremal limit, the Ramanujan edge `λ = 2√q`, it is zero with the temperature
  (`extremal_limit`);
- its entropy, a quarter of its area, is the limit, for many points and a long circle, of the thermal entropy of `12J`
  fields of the linear lattice at its two temperatures (`hole_entropy`; the number of fields and the temperatures are
  put in), and the mean number of a mode at its temperature is Hawking's number (`thermal_eq_hawking`);
- **it is cold exactly on the critical line**, and a zero `½ + iγ` of the zeta function is the cold hole spun past
  extremal by `γ` (`RH.HawkingRungs.cold_rung_wired`, `zero_rest_hole`).

## The charge and the chemical potential

At a prime `q` the gas of Hartnoll and Yang has two kinds of quanta, of energy `log q` and charge `±1`. Write a Hecke
value as `λ = 2√q cosh m`. Then there are two potentials: `½ log q` for the number of quanta, and `m` for the charge
(in [ChemicalPotential](../../Vendor/Whole/Dec23/ChemicalPotential/)).

- **Ramanujan's bound says the charge's potential is imaginary** (`ramanujan_iff_imaginary`). Above the bound it is
  real, and `cosh m`, `sinh m` are `2π` times the hole's left and right temperatures (`potential_temps`). A pole of
  the gas lies at distance `|Re m|/log q` from `Re s = ½` (`pole_re`), and every zero of a Hecke Ising model is at an
  imaginary potential (`ising_zero_imaginary`).
- **The photon condenses at `s = 1`.** The photon's potential is the rapidity `½ log q`, and it reaches the energy
  exactly at `s = 1`, at every prime (`photon_condenses`): the pole of the zeta function is a Bose condensation. The gas
  of a charged pair converges exactly while the potential is below the energy (`pair_summable_iff`). The neutral pairs
  of every wave weigh one photon of each charge (`RH.DensityFabric.neutral_eq_photon`); over all the primes they give
  `ζ(2s − 1)`, whose empty state `1/ζ(2s − 1)` vanishes at the same `s = 1` (`neutral_condensate_tendsto`), and the photon's
  gas at one prime converges exactly when their energies are summable (`photon_iff_neutral`). As a function of the complex
  `s`, that one prime's charge `+1` channel has a simple pole at `s = 1`, the photon's `L`-function `ζ(s)ζ(s − 1)` has one of the
  same order, and the product of a curve's densities has order `rank + 1` because of it:
  `ord₁ ∏ρ_p(0) + ord₁ L(photon) = rank` (`RH.DensityFabric.plusChannel_order`, `photonL_order`, `rank_plus_one_photon`).
- **The charge has a law**, `(1 − r)/(1 + r) · r^{|Q|}`, and the twist by the angle is its characteristic function
  (`charge_law`); in Hartnoll and Yang's model at every level the state with a real potential, the photon, wins
  (`level_pressure`).
- **The horizon's rotation is the chemical potential, and Hawking's emission is an equilibrium.** Hawking's emission from
  a hole of rotation `Ω` and electric potential `Φ` is the only minimiser of `⟨ω⟩ − Ω⟨m⟩ − Φ⟨e⟩ + T·(relative entropy)`
  (`hawking_unique_min`); the gas converges exactly when no charge is superradiant (`superradiance_threshold`); and a
  mode has negative curvature exactly when it is superradiant (`superradiant_curvature`).
- **One step of Ricci flow is a chemical equilibrium.** The step is the only minimiser of cost plus relative entropy, and
  the only law at which every edge has the same chemical potential (`lawStep_unique_min`, `equilibrium_step_iff`);
  Hawking's law is such a step (`hawking_eq_ricci`). On every reversible walk the entropy is dissipated by differences of
  the potential and stops exactly when they vanish (`second_law`).
- **The charge can be read as colour.** Give each flux of the vacuum the colour `3` or `3̄` by its `ℤ/3` charge, which
  is a choice of name; then the swap that is Frobenius on the residue is colour conjugation, and three fluxes of the
  vacuum combine to nothing in one way, as a baryon does (`flux_triality`, `swap_conj`, `vacuum_three`).

## The charge on the four-dimensional lattice

On the lattice of OpenAI's Yang–Mills statement (in [CubeGlue](../../Vendor/Whole/Dec23/CubeGlue/) and
[CentreFlux](../../Vendor/Whole/Dec24/CentreFlux/)):

- **A cube carries one flux.** Integrating the links, the six faces of a cube carry the same flux, with weight
  `1/(a + 1)⁴` for SU(2) and `1/(dim r)⁴` for a colour flux of SU(N); any other choice integrates to zero (`cube_flux`,
  `cube_colour`). Four cubes meet at a face and their fluxes combine there by Clebsch and Gordan's rule (`four_cubes`).
- **Mesons and baryons, and no diquark.** In SU(3) a colour and its anticolour combine to nothing in one way, two equal
  colours in none, three equal colours in one (`meson`, `no_diquark`, `baryon`); three cubes with one unit of colour each
  end on a common face that carries nothing (`three_cubes_baryon`).
- **The partition function is a sum over fluxes, and the fluxes are a code.** The Wilson partition function is an
  absolutely convergent sum over a flux on every face (`flux_sum`, `colour_sum`); colour is conserved modulo `N` at
  every link and the odd fluxes of SU(2) form closed surfaces (`colour_conserved`, `flux_even`); and every pattern
  that contributes is, modulo `N`, a word of one code, the one generated by the cubes and the six wrapped planes of 't
  Hooft (`flux_codeword`, `faceCode_eq`, `codeword_decomp`).
- **The generators of the code are a sphere and a torus, and the spectrum is the same sum.** The six faces of a cube
  integrate to Migdal's sphere of six plaquettes, and a wrapped plane to the lattice torus, 't Hooft's twist included
  in both (`cube_sphere`, `plane_torus`). These are the surfaces of genus 0 and 1, whose continuum limits have area
  transforms `Γ(s) ζ(2s − 2)` and `Γ(s) ζ(2s)`. The partition function of the lattice is one number written three
  ways: the sum of the `L`-th powers of the eigenvalues of the transfer operator, the sum over fluxes, and the sum over
  lines of colour (`spectrum_flux_sum`, `spectrum_colour_sum`); one step of the transfer operator has its own flux
  expansion (`linkKernel_flux`). The lattice is OpenAI's: its measure, expectations and transfer kernel are those of
  their submission, so their reflection positivity holds for it (`wilsonExpectation_eq_public`, `heat_leafEquiv`,
  `wilsonExpectation_reflection_nonneg`).
- **`E8` is four colours.** A vector is in `E8` exactly when its four SU(3) charges form a word of the tetracode
  (`e8_glue`), and the 240 roots are the states of those colour fluxes, `240 = 4·6 + 8·27` (`roots_states`). The code
  that says which charges appear together is the code of the central elements that cannot be seen
  (`centre_invisible`).
- **Why hadrons have whole charge.** A step `2π/N` of the imaginary potential for quark number is an element of the
  centre (`colour_twist`); the colour average of `a` quarks and `b` antiquarks vanishes unless `N` divides `a − b`
  (`hadrons`); and with the quark charges `2/3` and `−1/3` put in, every combination with a non-zero colour average has
  an integral electric charge (`electric_integral`).
- **Electric flux is magnetic flux, and the vacuum has none.** The weight of the electric-flux sector of a box is the
  weight of the patterns with odd 't Hooft flux in the sum over fluxes (`fluxZ_eq_oddWrap`). A state that survives a step
  of the transfer operator is gauge invariant, Gauss's law (`transfer_gauge`), and the vacuum is even under the centre
  (`vacuum_centre_even`). For every SU(N) the charged weight of a box is at most the one number the mass gap needs
  (`chargedFrac_le_boxDefect`).

- **Zeta is the density of flat connections.** A connection on a closed surface of genus `g`, as its holonomies see it,
  is `2g` elements of SU(2), and it is flat when the product of commutators is 1, that is, a representation of the
  surface group. The curvature has a continuous density for `g ≥ 2` (`map_hol`), and its value at the flat connections is
  `ζ(2g − 2)`: `π²/6` in genus two (`flat_density`, `flat_density_two`); with one unit of 't Hooft flux it is
  `(1 − 2^{3−2g}) ζ(2g − 2)` (`twisted_density`). It is the same number as the zero-area limit of the gauge theory
  (`zeta_from_flat_connections`).
- **The kissing number in dimension 8 is a count of colour states.** The 240 points that touch a sphere of the densest
  packing are the 24 uncharged roots plus, for each of the eight nonzero words of the tetracode, the `3 · 3 · 3` states
  of its colour fluxes (`kissingNumber_eight_eq_colour_states`). The charged colour states are the six units of the
  Eisenstein integers, and the flux `ω = ½(1 + i + j + k)` of the de Sitter vacuum is the image of one of them
  (`charged_states_iff_unit`, `castQ_fluxOmega`).

## The step is a Lorentz boost

The change of the shtuka at a prime `p` is Kneser's neighbour step. For every even lattice and every prime it is a
Lorentz boost of rapidity `log p` in one added hyperbolic plane, between two shears (`RH.D16Rung.map_nbrIso`,
`boostU_lorentz`). So two lattices joined by a step are one lattice two dimensions up: `E8` with the plane at rank 10
(`e8_plane`); `E8 ⊕ E8` and `D16⁺`, different at rank 16, are one lattice at rank 18 (`e8e8_d16_one_lattice`); the
Leech lattice, which has no roots, and `N(A₁²⁴)`, which has, are one lattice at rank 26 (`leech_one_lattice`). Ranks
10 and 26 are the dimensions of the superstring and of the bosonic string, and the lattice of rank 18 is the one on
which the two heterotic strings become one. Adding the plane raises the rank by two, and there the step is a Lorentz
boost.

What that one boost is, each a theorem in [PlaneJoins](../../Vendor/Whole/Dec24/PlaneJoins/):

- **A walk is one isometry.** The reverse of a step is a step, a walk of steps from `L` to `L'` is one isometry of the
  lattice two dimensions up, and a closed walk is an automorphism of it (`kneserReverse`, `Walk.plane`). The Hecke
  operators of the shtuka are the boosts of one Lorentzian lattice.
- **The numbers count the steps.** At rank 16 the table of the genus is the count of Kneser steps between the actual
  lattices, at every prime (`nbr_eq_card_steps`), and, given the table's Frobenius equation (`GlobalHolonomy`, a hypothesis at
  rank 16), the shtuka of every such step exists with its map (`lattice_absShtuka`). At rank 24 the Leech row of the table is realised by steps built from the
  lattices, and each of Leech's 196560 shortest vectors is a step (`leech_row_steps`, `leech_norm4_steps`).
- **It is the photon's black hole.** A step at `p` is an extremal hole, the photon's hole at `q = p²`, an extremal
  hole (`step_holes`); the Wick angle of that rung is the Gudermannian of its rapidity `log p`, and `log p` is where
  the hole's ergosurfaces touch (`boostU_wick`, `step_rapidity_touch`); its trace `p² + 1` is the double copy,
  gravity, of the photon at `p` (`boost_double_copy`).
- **It is the Lorentz boost of Yang–Mills.** The boost of a step is the Lorentz shift of the Minkowski space in which
  OpenAI's Yang–Mills theory is stated (`boostU_shift`).
- **It is the M-theory vacuum's balance.** The lattice `E8 ⊕ U` of the step is the lattice of walls of the
  eleven-dimensional billiard, and the two shears of a step are the balance of curvature against flux in the de Sitter
  vacuum (`e8_walls`, `balance_shear`).
- **It is the rapidity between neighbouring slices of space.** On the plane of the step the slices of constant curvature
  `k` are hyperbolas, and the step slides each along itself by a length `ℓ` with `kℓ = log p`: the rapidity between the
  normals at the two ends is the curvature times the length, with no hypothesis (`glue_slides`, `glue_rule`). The
  Friedmann equation with that velocity in place of the rapidity, `H² = (8πG/3) ρ (1 − ρ/ρ*)²`, is the cubic of the
  Kasner exponents, and its largest rate `4/27 = 256/1728` sits at the corner `j = 1728`, the Schwarzschild epoch
  (`frozen_friedmann`, `friedmann_kasner`, `max_rate_schwarzschild`).
- **It is the Frobenius of a curve.** On the half space of the lattice with the plane added, the shear is a translation
  and the boost a dilation. The Frobenius class in Weil's proof of the Riemann hypothesis for curves is `√q` times the
  boost by `√q` of the ample class, rapidity `½ log q`, and the Hodge index inequality holds on every such space
  (`shE_hs`, `bo_hs`, `frob_boost`, `hodge_hs`).
- **It is the golden clock of `E8`.** The same step exists over any ring of integers (`map_nbrIso_of_ring`). At a
  prime, which is not a unit, it moves the lattice to a neighbour. At the unit `φ⁻¹` of `ℤ[φ]` it is an automorphism,
  a boost of rapidity `log φ`; done twice it is the clock of the fold of `E8` onto the icosians, of rapidity `2 log φ`
  (`clock_and_kneser`, `clock_rapidity`), and on one plane the Coxeter element of the cosmological billiard is that
  clock (`cox_clock`). The form of `E8` is the trace form of the icosians (`e8_trace_form`).
- **It is in the unitary group of the proof of GRH.** The shear is the Eichler map of the generalised Riemann hypothesis
  proof, and the step is an element of that proof's unitary group, a second hyperbolic splitting of the same space
  (`shear_eichler`, `spStep_U`).
- **It joins a glued lattice to its code lattice.** For every self-dual doubly-even lattice of rank divisible by 16,
  the glued lattice and the code lattice are one lattice once the plane is added (`glue_plane`); at rank 32, where the
  glued lattices of two codes have no roots, that is rank 34 (`rootless32_rm_plane`).
- **It counts the neighbours, and they are a hole's rotation planes.** At rank `2m + 2` the number of neighbours at `p`
  is `pᵐ` times the sum of the traces of the boosts by `1, p, …, pᵐ` (`photonCount_boosts`). The number of those boosts
  that move, `m`, is the number of rotation planes of a rotating vacuum black hole in that dimension, and `m + 1` is the
  number after the plane is added; both holes solve Einstein's vacuum equations (`spin_vertex_planes`,
  `spin_vertex_myersPerry`).
- **It is a Hecke matrix on the quaternion half space, and it lives on the `(2, 3, 7)` triangle.** A step of the
  Hurwitz order is one of the coset matrices of the Hecke operator of level `p²` (`stepM_mem_Hk`). The star of the
  `(2, 3, 7)` triangle is `E8` with the plane, the lattice of the M-theory walls; every class of negative square on it
  is ample, so the walls have a Hodge index; and Klein's 168 is `2(g − 1)` at genus 3 divided by the triangle's `1/42`
  (`star_walls`, `walls_hodge`, `klein_star`).
- **It is the height of a rational point.** Multiplying a point of an elliptic curve by `p` scales its canonical
  height by `p²`, the larger eigenvalue of `p` times the boost; a 2-isogeny scales it by 2, with no hypothesis; and
  for any isogeny, scaling by the degree is the same statement as the adjunction of the height pairing
  (`canon_step_rung`, `velu2_canon`, `isog_height_iff_adjoint`).
- **An isogeny is half a step.** For every odd prime `p`, every curve `y² = x³ + Ax + B` over `ℚ` and every rational
  point of order `p`, Vélu's isogeny with that kernel scales the height pairing by exactly `p`, with no hypothesis; the
  2-isogeny and its dual are an exact dual pair, each scaling it by 2 (`canon_velu_odd`, `velu2_isDualPair`,
  `velu2_canon_dual`). The step at `p` has rapidity `log p` and multiplication by `p` scales the height by `p²`; an
  isogeny of degree `p` has rapidity `½ log p`, and the isogeny followed by its dual is the step
  (`isogeny_boost_rung_odd`). So the lattice of rational points of an elliptic curve, with its height, moves under an
  isogeny as the lattices of the tower move under a neighbour step.
- **It has two legs, one at `p` and one at infinity.** Inside the unitary group of the proof of the generalised
  Riemann hypothesis the step is a product of three of that proof's own elements, each a rational point: a unipotent
  of the parabolic, the Levi element `(p, 1)`, a unipotent of the opposite parabolic (`spStep_moves`, `spBoost_levi`).
  Its frame is integral at every finite place where `p` is a unit (`spStep_frame_int_at`). At `p` it is not: the entry
  `1/p` is not integral (`spInv_not_mem_Ô`). At every infinite place it is not orthonormal: the boost stretches the
  plane by `p` (`spStep_not_adapted_inf`). A modification that is an isomorphism away from two places is half of what
  a shtuka is, and here the two places are `p` and `∞`. Every Kneser step at every rank is two splittings of one space
  in that proof's sense; at ranks 10, 18 and 26 the two complements are `E8` and its neighbour, `E8 ⊕ E8` and `D16⁺`,
  Leech and the Golay lattice, isometric over the field; at rank 10 they are isometric over `ℤ` too, since `E8` has
  one class, and at 18 and 26 they are not, with equal theta functions at 18 and theta functions that differ by `48Δ`
  at 26 (`spKneserPair`, `spRank10_aut`, `spRank18`, `spRank26`).
- **Every neighbour is a line on a quadric, for every lattice.** For every even unimodular lattice `L` of every rank, at
  every prime, `L/pL` is a quadric over `𝔽_p`; every isotropic line on it is a Kneser step, distinct lines give distinct
  neighbours, and every neighbour is again even and unimodular (`kneser_of_line`, `line_of_nbrG_eq`,
  `nbrG_unimodular`). Conversely any two even self-dual lattices that meet with index `p` in each are joined by a Kneser
  step (`kneser_of_index`). At every odd prime, in every rank `2(k + 1)` divisible by 4, the number of neighbours is
  `pᵏ Σ_{j ≤ k} 2 cosh(j log p)`, the traces of the boosts of rapidity `j log p` (`card_nbSet_odd`, `nbSet_boosts`),
  from the number of points of every nondegenerate quadric of even rank over every finite field of odd characteristic
  (`quadric_count`, `split_count`, `nonsplit_count`). With these the rank-16 table is the genus of the actual lattices
  of `ℝ¹⁶` at every prime, `2` included, every clause a theorem (`RH.PlaneJoins.isGenusOfLattices_rank16`).
- **From Leech, a step at 2 returns to Leech in 98280 ways and leaves in 8292375.** The classes of Leech modulo 2 are
  counted from its shells: `1 + 196560/2 + 16773120/2 + 398034000/48 = 2²⁴`, so every class has a vector of norm at
  most 8, and each class of norm 8 is a frame of exactly 48 vectors (`shell_counts`, `two_classes`). Every step at 2
  from Leech goes along a class of norm 4 or of norm 8 (`step_class`). Along a class of norm 4 the neighbour is Leech
  again; along a class of norm 8 it is a lattice with exactly 48 roots, the halves of the frame (`nu_iso_leech`,
  `nu_roots`). Those two counts are the two nonzero entries of Leech's row of the Hecke operator at 2 on the 24 lattices
  of rank 24, counted from the lattice and not read from a table (`leech_row_count`).
- **Every quaternion order is a lattice with steps, and a Brandt matrix counts three things at once.** The trace form of
  every order of a quaternion algebra over `ℚ` is even and integral, so every order and every Eichler order of every
  level has neighbour steps and the plane (`trdForm_even`, `order_plane`, `eichler_plane`). At every prime `q`, the
  classes of every maximal order of the algebra ramified at `q` are the supersingular curves in characteristic `q`, with
  the same Hecke matrices, and every column of the matrix at `ℓ` sums to `ℓ + 1` (`classSet_ssPlaces`,
  `classSetHecke_col_sum`). An entry of that matrix is the number of sub-ideals at `ℓ`, which is the number of subgroups
  of order `ℓ` that are kernels of isogenies between the two curves, and one step of the rank proof's quotient at `ℓ`
  changes the degree by `−log ℓ` (`three_counts`). The Hurwitz order has `24(p + 1)` elements of norm `p`, and no step at
  2, where it ramifies (`hurwitz_step_count`, `no_hurwitz_step_two`).
- **Three walls of the cosmological billiard are a reflection, a shear and a boost.** The three walls of Hartnoll and
  Yang's billiard are reflections of `A₁ ⊕ U`, and they sit inside the `(2, 3, 7)` star of `E8 ⊕ U` as the highest root
  and two of its vertices (`reflect3_2`, `ae3_in_star`). One wall has order 2. Two walls are a shear of the step
  (`two_walls_shear`). Three walls are a boost: their product satisfies `(C + 1)(C² − 3C + 1) = 0`, has the eigenvalue
  `φ²` and has infinite order (`coxAE3_golden`, `coxAE3_eigen`, `coxAE3_infinite_order`). On the billiard's half plane
  the boost of a step is `z ↦ cz` and its shear is `z ↦ z + w`, the cosets of the Hecke operator (`boost_ptU`,
  `shear_ptU`). The closed path of a hole and the step at `p` are two clocks with no common period (`period_ne`).

## One Hecke operator up the ladder of number systems

The dimension doubles, `1, 2, 4, 8`. At ranks 4 and 8, for odd `p`, the elements of norm `p` number the units times
one Hecke eigenvalue, `1 + p^{D/2 − 1}`, and up to a constant and a factor at 2 the zeta function of the rung is
`ζ(s) ζ(s − D/2 + 1)`; at rank 2 the character `χ₄` enters both:

| rank `D` | number system | units | elements of norm `p` | zeta function of the rung | Lean |
|---|---|---|---|---|---|
| 1 | the integers | 2 | | the zeros of `ζ` are the zeros of the spectrum of the periodised ground state | `riemannZeta_eq_zero_iff_mellin_periodizedReg` |
| 2 | the Gaussian integers | 4 | `4 (1 + χ₄(p))` | `4 ζ(s) L(χ₄, s)` | `two_squares_count`, `ZZ2_eq_zeta` |
| 4 | the Hurwitz quaternions | 24 | `24 (p + 1)`, `p` odd | `8 (1 − 4^{1−s}) ζ(s) ζ(s − 1)` for `ℤ⁴` | `card_S_prime`, `jacobi_four_squares`, `ZZ4_eq_zeta` |
| 8 | the octavians, `E8` | 240 | `240 (p³ + 1)` | `240 · 2^{−s} ζ(s) ζ(s − 3)` | `rE8_eq`, `thetaE8MF_eq_E4`, `ZE8_eq_zeta` |

Each rung has a throat: the dilation coefficient of the Gaussian of its rank, `(1/√cosh u)^D`, is the limit of the Jacobi tower
`b_m = √(m(m − 1 + D/2))`, the discrete series of `su(1, 1)` of index `D/4`: `b_m = √(m(m − ½))`, `m`, `√(m(m + 1))`, `√(m(m + 3))`
with limits `sech(u)^{1/2}`, `sech u`, `sech² u`, `sech⁴ u` (`RH.JacobiThroat.jacobi_throatR`, `throat_integers`, `throat_gaussian`,
`throat_hurwitz`, `throat_octavian`). The index is half the weight `D/2` of the rung's theta series.

In one statement, at every odd prime: the elements of norm `p` are the elements of norm 1 times `1 + χ₄(p)`, `1 + p`,
`1 + p³` at ranks 2, 4, 8 (`RH.PictureJoins.ladder_hecke`, `ladder_units`). The zeta function keeps its shape one rung
further, where the number system does not: for both even unimodular lattices of rank 16 it is
`480 · 2^{−s} ζ(s) ζ(s − 7)` (`epstein_sixteen`).

- **The shtuka's count at rank `2m` is the rung's eigenvalue times a bracket.** It is `[m]_p (1 + p^{m−1})`
  (`photon_double`). On the Galois side rank `2^{k+1}` is a product of `k` two-dimensional blocks,
  `(1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊗ … ⊗ (1 ⊕ χ^{2^{k−1}})`, tensored with `1 ⊕ χ^{2^k − 1}` (`repAt_photon_tower`): rank 4 is
  `(1 ⊕ χ) ⊗ (1 ⊕ χ)`, the left and right actions of the quaternions, and rank 8 is `(1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊗ (1 ⊕ χ³)`
  (`photon_four`, `photon_eight`).
- **The first object's line is every rung's line.** The zeros of the rung's spectrum lie on the two lines `Re s = 1`
  and `Re s = D − 1` exactly when the Riemann hypothesis holds, at rank 8 and, leaving out the zeros of
  `1 − 4^{1−s/2}` on `Re s = 2`, at rank 4; at rank 2 the two lines are one and the statement is the Riemann
  hypothesis together with the one for `χ₄` (`rh_iff_e8Lines`, `rh_iff_d4Lines`, `e8Lines_iff_d4Lines`,
  `d2Lines_iff`). Both hold in the tree, so each rung's statement is a theorem: rank 2
  (`RH.FieldLines.Gaussian.d2Lines`), ranks 4 and 8 (`RH.RootFill.DLadder.Four.d4_lines`,
  `RH.RootFill.DLadder.e8_lines`). Above the ladder it goes on: for the Leech lattice and for the rootless Barnes–Wall
  lattice of rank 32 the level sets `Z_Λ/L(Δ) = −65520/691` and `Z_BW/L(E₄Δ) = −16320/3617` of the strip lie on
  `Re s = ½` (`RH.SixteenEuler.leechLockOnLine`, `bwLockOnLine`).
- **Each doubling gives up one rule, and the ladder ends where the first cusp form enters.** The quaternions are
  associative and not commutative, the octavians alternative and not associative, and the next doubling, of dimension
  16, is not alternative (`quat_not_comm`, `oct_not_assoc`, `oct_alternative`, `sed_not_alternative`). At rank 16 the
  count is still the photon's, but a second eigenvalue appears, `τ(p)(1 + p)(1 + p²) + p⁴[7]_p + p⁷` (`mu16_tensor`):
  Chenevier and Lannes's, proved here for the lattices at `p = 2` and `3` and cited at the other primes.
- **The rungs are restrictions of one another.** At 2 the change of the lattice is multiplication by `1 + i` at ranks
  2, 4 and 8, balanced only once infinity is counted, and each is the restriction of the next (`cd_ladder_two`), and
  the shtuka exists with no hypothesis along the whole run (`RH.HurwitzShtuka.doubling_run`). The quaternions of norm
  `ℓ` up to units are the `ℓ + 1` cosets of the integers' Hecke operator (`hurwitz_covers`). On the half space over
  any lattice the step is a translation, a dilation and a translation (`shE_hs`, `bo_hs`): over the integers these are
  the cosets of Hecke's operator on the half plane (`boost_ptU`, `shear_ptU`), and over the Hurwitz order the coset
  matrices of the Hecke operator on hyperbolic five-space (`stepM_mem_Hk`).

## The L-function is a sum over covers

A solution of Einstein's equations with a torus of symmetries has one cover for every sublattice of that torus, and
each cover is again a solution, `log n` earlier in time for a cover of degree `n` (`cover_isGowdySolution`,
`cover_pow_isGowdySolution`). For a Hecke wave `ψ` on such a universe:

- the sum of `ψ` over the `p + 1` covers of degree `p` is `λ_p ψ`: that is the Hecke operator (`cover_hecke`);
- the sum over the covers of degree `p^k`, weighted by `x^k`, is `ψ / (1 − λ_p x + p x²)`: **the Euler factor at `p` is the
  tower of covers at `p`** (`cover_euler`), and its poles are exactly the horizons of the black hole of `λ_p`, at radius
  `r = 1/(2x)` (`euler_pole_iff_horizon`);
- the sum over the covers of every degree, a cover of degree `n` weighing `n^{−u}/√n`, is `ψ` times its `L`-function, and
  that sum is the product over the primes of the sums over the covers of `p`-power degree: **the Euler product is the
  statement that the covers at different primes are independent** (`wave_cover_sum`, `cover_product`);
- for the vacuum the same sum just counts the covers, and it is `ζ(w) ζ(w − 1)` (`vacuum_cover_sum`);
- covers of covers obey Hecke's multiplication law, and covers of any two degrees commute (`coverAll_mul`,
  `coverAll_comm`);
- the functional equation `s ↦ 1 − s` of the factor is the inversion `r ↦ a²/r` between the two horizons, and the critical
  line is the sphere `r = a` between them (`inversion_is_reflection`, `critical_radius`).

So an `L`-function is a partition function: the sum, over all the covers of one universe, of its wave. Its Euler
factors are black holes, one per prime.