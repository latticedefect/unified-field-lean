# Unified Field Lean

**A Lean 4 library that puts several large proofs from number theory and physics side by side, and proves where they are about the same objects.**
The biggest theorems in it were proved by others and are credited below. What is new here is the joins between them, and what follows from the joins.
Everything called proved prints only Lean's three standard axioms.

**Open the viewer in a browser: [the overview](https://latticedefect.github.io/unified-field-lean/overview.html)**, [the shtuka](https://latticedefect.github.io/unified-field-lean/shtuka.html), [the Yang–Mills gap](https://latticedefect.github.io/unified-field-lean/yangmills.html), [Hodge classes](https://latticedefect.github.io/unified-field-lean/hodge.html), [strings and M-theory](https://latticedefect.github.io/unified-field-lean/strings.html), [Birch and Swinnerton-Dyer](https://latticedefect.github.io/unified-field-lean/bsd.html), [the amplituhedron](https://latticedefect.github.io/unified-field-lean/amplituhedron.html), [Collatz](https://latticedefect.github.io/unified-field-lean/collatz.html), [density functionals](https://latticedefect.github.io/unified-field-lean/density.html), [Penrose](https://latticedefect.github.io/unified-field-lean/penrose.html), [hysteresis and condensation](https://latticedefect.github.io/unified-field-lean/hysteresis.html), [Hartnoll–Yang and Turok](https://latticedefect.github.io/unified-field-lean/hartnoll.html), [Boyle and Turok](https://latticedefect.github.io/unified-field-lean/turok.html), [what is new](https://latticedefect.github.io/unified-field-lean/dec28.html), [the film](https://latticedefect.github.io/unified-field-lean/film.html),
[the gallery](https://latticedefect.github.io/unified-field-lean/gallery.html), [the notebook](https://latticedefect.github.io/unified-field-lean/notebook.html), [the statement graph](https://latticedefect.github.io/unified-field-lean/).

**Proved by others, compiled here.** The Riemann hypothesis for the zeta function, for Dirichlet `L`-functions and for number fields (OpenAI, Levent Alpöge,
grh-compact). The abc conjecture and the rank statement of Birch and Swinnerton-Dyer (OpenAI). The library behind Fermat's Last Theorem (Anthropic). OpenAI's
construction of four-dimensional lattice Yang–Mills theory. [Built on](#built-on) links to each.

**Proved here, on top of them.** Five to start with:

- **The supersingular networks follow Serre's law.** At each prime level the supersingular elliptic curves form a network, joined by the isogenies of a fixed
  prime degree `ℓ`. Its frequencies obey Ramanujan's bound at every level (`RH.FltInputs.ramanujan_every_level`). For every `ℓ` there are levels along which
  they spread out exactly as Serre's law says, with no hypothesis (`RH.PastExtremal.EntryMult.serreMoments_supersingular`).
- **Five lattices are one lattice doubled four times.** `ℤ²`, `D₄`, `E₈` and the Barnes–Wall lattices in 16 and 32 dimensions, each the double of the one before
  by a flip whose square is multiplication by 2 (`RH.DoublingLadder.doubling_ladder`).
- **Every rational Hodge class on the powers of a torus comes from divisors**, at every shape of the torus, in the exterior algebra that models its cohomology
  (`RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors_all`).
- **A mass gap on the four-dimensional lattice at strong coupling, the same for every large enough volume**: for SU(2) up to `β = 2/5` and for every SU(N) up to `β = 1/14`
  (`RH.PatchGap.uniformGap_two_fifths`, `RH.SpectralWeight.uniformGap_fourteenth`).
- **A candidate definition of a shtuka over ℚ**, built with nothing assumed at ranks 2, 4 and 8. It is described next.

**Not proved.** The Yang–Mills gap at weak coupling and in the continuum, which is what the Millennium problem asks for. Ramanujan's bound for the waves on the modular surface. The
quantum theory of the whole gravitational field. The Collatz conjecture. Most of the project's own theorems have been checked by Lean and by nobody else.
[What is open](#what-is-open) has the list, each item as a named Lean statement.

**The shtuka.** A shtuka is the object behind the Langlands correspondence over function fields: a bundle changed at a few points, the change balanced, with
Frobenius acting on it. At a single prime there are Scholze's p-adic shtukas. For all of ℚ at once we know of no published definition. The candidate here is a
lattice changed at one prime, balanced in degree with infinity as a place, with a Frobenius equation
(`RH.AbsoluteShtuka.AbsShtuka`, `RH.GlobalShtuka.GlobalShtuka`). It is built with no hypothesis at ranks 2, 4 and 8, at
every prime where it can exist (`gaussShtukaInf`, `d4ShtukaInf`, `e8ShtukaInf`, `RH.HurwitzShtuka.doubling_run`). The first of its systems of eigenvalues, the
part every step leaves alone, has its Galois representation at every rank `8k` (`RH.ShtukaFamily.hasGaloisRep_photon`).
[Its page](https://latticedefect.github.io/unified-field-lean/shtuka.html) gives the definition, a step you can watch, and what it does not do yet.

**The quadratic of a step is also the quadratic of a spinning black hole.** At each prime `q` an eigenvalue `λ` of a step gives `X² − λX + q`. Its two roots
are twice the two horizons of a rotating black hole of mass `λ/4` and spin `√q/2`. So a formula about that hole is a formula about the step, and the ones below
are proved as exact identities. They show one algebra behind both. They do not say that a lattice is a black hole. For the hole of a step:

- its Frobenius roots are its temperatures: `α, β = √q · 2π(T_L ± T_R)` (`RH.KerrCFT.frobenius_of_temps`);
- its two horizons are one point of the modular curve. Put on the imaginary axis at `i r₊/a` and `i r₋/a`, the flip
  `τ ↦ −1/τ` exchanges them, both carry the same `j`, and for the hole of the prime `q` (mass `(q + 1)/4`, spin `√q/2`)
  they are `i√q` and `i/√q`, the fixed point of Fricke's involution of level `q`, with the temperatures `n` and `n + 1`
  times `i/√q` for `q = 2n + 1` (`RH.HoleComplexTime.flip_swaps_horizons`, `same_curve`, `rung_fricke`, `rung_forms`).
  Past full spin the two points leave the axis for the circle `|z| = 1`, the other wall of the billiard, and
  Ramanujan's bound is that every wave's points are on that circle (`horizon_wall`, `rp_iff_circle`; an equivalent form
  of the bound, not a proof);
- its heat and its spin add to one, `4Mκ₊ + (2MΩ₊)² = 1`, the two parts read on the areas of its horizons; read at the
  ratio `pˢ`, the heat of a prime's hole is Euler's factor `1 − p^{−s}`, so `ζ(s)` is the product of the inverse heats
  of the prime holes for `Re s > 1`, and at a ratio `e^{2iθ}` the squared heat is the Sato–Tate weight `4 sin²θ`
  (`RH.HoleComplexTime.heat_add_spin`, `zeta_is_heat`, `wave_heat`; Euler's product read as a surface gravity, nothing about `ζ` follows from it);
- it is Yang–Mills plaquettes glued on a link. Read each plane of a Myers–Perry hole at its horizon as one SU(2)
  plaquette `Uᵢ = (r + i aᵢ)/√(r² + aᵢ²)`: then the metric's own surface gravity is `κr + ½ = Σ(½tr Uᵢ)²`, the
  horizon's area over the unit sphere's is `∏(½tr Uᵢ)⁻²`, gluing one more plaquette adds two dimensions, and the limit
  `2/(d − 1)` of the drop at a link of the `d`-dimensional lattice is `2/(κr + ½)` of the hole without spin with
  `d − 1` planes (`RH.SharedLink.temperature_is_plaquettes`, `area_is_plaquettes`, `glue_plane`, `drop_limit_is_hole`).
  The hole forgets how the plaquettes lie to each other (`hole_is_blind`), which is what the drop is made of: the hole
  is the glued plaquettes at rest, and the flipping is what is added to it;
- its entropy is its horizon area, and the product of the two horizons' entropies is the Frobenius product `αβ = q`
  (`RH.FabricEntropy.cardy_eq_area`, `entropy_product`);
- the first law of black-hole mechanics holds along it, with the area, the temperature and the angular velocity taken from
  the Kerr metric (`RH.HawkingRungs.first_law_high`, `RH.GravityLaw.Horizon.first_law_of_metric`);
- its free energy is the Einstein action, and the slope of the free energy is the Hecke polynomial itself, in every
  dimension (`RH.HorizonFreeEnergy.hasDerivAt_offShell`, `RH.HorizonHecke.horizon_is_hecke_factor`);
- the second law is an identity on its Hecke step, and its gap is a lower bound on entropy production
  (`YangMills.Walk.hasDerivAt_R`, `loss_log_le_dissipation`);
- the total curvature of its ergosurface is its ratio of temperatures, `4π T_R/T_L`, and the horizon detector of the
  Kerr geometry vanishes exactly on Hecke's polynomial (`ergoCurvature_temps`, `detectH_hole_eq_zero_iff`);
- its balance of degree at infinity is a covolume: the product formula (`degChangeInf_eq_log_covolume`), and the
  Čerednik–Drinfeld shift is balanced exactly at the half twist `q^{−1/2}` (`cdMod_balancedInf_iff`);
- Siegel's mass formula divides its gaps: 691 at rank 16 (`RH.ShtukaMassLaw.mass_dvd_cuspDet`);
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

**And it has a charge and a chemical potential.** At a prime `q` the gas of Hartnoll and Yang has two kinds of quanta, of
energy `log q` and charge `±1`. Write a Hecke value as `λ = 2√q cosh m`. Then there are two potentials: `½ log q` for the
number of quanta, and `m` for the charge (in [ChemicalPotential](Vendor/Whole/Dec23/ChemicalPotential/)).

- **Ramanujan's bound says the charge's potential is imaginary** (`ramanujan_iff_imaginary`). Above the bound it is real,
  and `cosh m`, `sinh m` are the hole's left and right temperatures (`potential_temps`). A pole of the gas lies at
  distance `|Re m|/log q` from `Re s = ½` (`pole_re`), and every zero of a Hecke Ising model is at an imaginary potential
  (`ising_zero_imaginary`).
- **The photon condenses at `s = 1`.** The photon's potential is the rapidity `½ log q`, and it reaches the energy
  exactly at `s = 1`, at every prime (`photon_condenses`): the pole of the zeta function is a Bose condensation. The gas
  of a charged pair converges exactly while the potential is below the energy (`pair_summable_iff`).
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
- **The charge is colour.** The `ℤ/3` charge of the vacuum's fluxes is the triality of a colour, the swap that is
  Frobenius on the residue is colour conjugation, and three fluxes of the vacuum are a baryon (`flux_triality`,
  `swap_conj`, `vacuum_three`).

**And the charge is tied in four dimensions as colour.** On the four-dimensional lattice of OpenAI's Yang–Mills statement
(in [CubeGlue](Vendor/Whole/Dec23/CubeGlue/) and [CentreFlux](Vendor/Whole/Dec24/CentreFlux/)):

- **A cube carries one flux.** Integrating the links, the six faces of a cube carry the same flux, with weight
  `1/(a + 1)⁴` for SU(2) and `1/(dim r)⁴` for a colour flux of SU(N); any other choice integrates to zero (`cube_flux`,
  `cube_colour`). Four cubes meet at a face and their fluxes combine there by Clebsch and Gordan's rule (`four_cubes`).
- **Mesons and baryons, and no diquark.** In SU(3) a colour and its anticolour combine to nothing in one way, two equal
  colours in none, three equal colours in one (`meson`, `no_diquark`, `baryon`); three cubes with one unit of colour each
  end on a common face that carries nothing (`three_cubes_baryon`).
- **The partition function is a sum over fluxes, and the fluxes are a code.** The Wilson partition function is an
  absolutely convergent sum over a flux on every face (`flux_sum`, `colour_sum`); colour is conserved modulo `N` at every
  link and the odd fluxes of SU(2) form closed surfaces (`colour_conserved`, `flux_even`); and the patterns that
  contribute are exactly the words of one code, generated by the cubes and the six wrapped planes of 't Hooft
  (`faceCode_eq`, `codeword_decomp`).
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

**And we can derive its step.** The change of the shtuka at a prime `p` is Kneser's neighbour step. For every even
lattice and every prime it is a Lorentz boost of rapidity `log p` in one added hyperbolic plane, between two shears
(`RH.D16Rung.map_nbrIso`, `boostU_lorentz`). So two lattices joined by a step are one lattice two dimensions up: `E8` with
the plane at rank 10 (`e8_plane`); `E8 ⊕ E8` and `D16⁺`, different at rank 16, are one lattice at rank 18
(`e8e8_d16_one_lattice`); the Leech lattice, which has no roots, and `N(A₁²⁴)`, which has, are one lattice at rank 26
(`leech_one_lattice`). Ranks 10 and 26 are the dimensions of the superstring and of the bosonic string, and the lattice of
rank 18 is the one on which the two heterotic strings become one. The folding of dimensions in this project is
compactification on that plane, and the step of arithmetic is special relativity in it.

What that one boost is, each a theorem in [PlaneJoins](Vendor/Whole/Dec24/PlaneJoins/):

- **A walk is one isometry.** The reverse of a step is a step, a walk of steps from `L` to `L'` is one isometry of the
  lattice two dimensions up, and a closed walk is an automorphism of it (`kneserReverse`, `Walk.plane`). The Hecke
  operators of the shtuka are the boosts of one Lorentzian lattice.
- **The numbers count the steps.** At rank 16 the table of the genus is the count of Kneser steps between the actual
  lattices, at every prime (`nbr_eq_card_steps`), and, given the table's Frobenius equation (`GlobalHolonomy`, a hypothesis at
  rank 16), the shtuka of every such step exists with its map (`lattice_absShtuka`). At rank 24 the Leech row of the table is realised by steps built from the
  lattices, and each of Leech's 196560 shortest vectors is a step (`leech_row_steps`, `leech_norm4_steps`).
- **It is the photon's black hole.** A step at `p` is an extremal hole, the photon's hole at `q = p²`, an extremal hole
  (`step_holes`); its rapidity `log p` is the Wick angle of that rung and the angle at which the hole's ergosurfaces touch
  (`boostU_wick`, `step_rapidity_touch`); its trace `p² + 1` is the double copy, gravity, of the photon at `p`
  (`boost_double_copy`).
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
- **It is the golden clock of `E8`.** The same step exists over any ring of integers (`map_nbrIso_of_ring`). At a prime,
  which is not a unit, it moves the lattice to a neighbour. At the unit `φ⁻¹` of `ℤ[φ]` it is an automorphism: the clock
  of the fold of `E8` onto the icosians, a boost of rapidity `2 log φ` (`clock_and_kneser`, `clock_rapidity`), and the
  Coxeter element of the cosmological billiard is that clock (`cox_clock`). The form of `E8` is the trace form of the
  icosians (`e8_trace_form`).
- **It is in the unitary group of the proof of GRH.** The shear is the Eichler map of the generalised Riemann hypothesis
  proof, and the step is an element of that proof's unitary group, a second hyperbolic splitting of the same space
  (`shear_eichler`, `spStep_U`).
- **It joins every rootless lattice to its code lattice.** For every self-dual doubly-even lattice of rank divisible by
  16, the glued rootless lattice and the code lattice are one lattice once the plane is added; at rank 32 that is rank 34
  (`glue_plane`, `rootless32_rm_plane`).
- **It counts the neighbours, and they are a hole's rotation planes.** At rank `2m + 2` the number of neighbours at `p`
  is `pᵐ` times the sum of the traces of the boosts by `1, p, …, pᵐ` (`photonCount_boosts`). The number of those boosts
  that move, `m`, is the number of rotation planes of a rotating vacuum black hole in that dimension, and `m + 1` is the
  number after the plane is added; both holes solve Einstein's vacuum equations (`spin_vertex_planes`,
  `spin_vertex_myersPerry`).
- **It is a Hecke matrix on the quaternion half space, and it lives on the `(2, 3, 7)` triangle.** A step of the Hurwitz
  order is one of the coset matrices of the Hecke operator of level `p²` (`stepM_mem_Hk`). The star of the `(2, 3, 7)`
  triangle is `E8` with the plane, the lattice of the M-theory walls; every class of negative square on it is ample, so
  the walls have a Hodge index; and Klein's 168 comes out of its weight at the centre (`star_walls`, `walls_hodge`,
  `klein_star`).
- **It is the height of a rational point.** Multiplying a point of an elliptic curve by `p` scales its canonical height
  by `p²`, the eigenvalue of the boost; a 2-isogeny scales it by 2, with no hypothesis; and for any isogeny, scaling by
  the degree is the same statement as the adjunction of the height pairing (`canon_step_rung`, `velu2_canon`,
  `isog_height_iff_adjoint`).
- **An isogeny is half a step.** For every odd prime `p`, every curve `y² = x³ + Ax + B` over `ℚ` and every rational
  point of order `p`, Vélu's isogeny with that kernel scales the height pairing by exactly `p`, with no hypothesis; the
  2-isogeny and its dual are an exact dual pair, each scaling it by 2 (`canon_velu_odd`, `velu2_isDualPair`,
  `velu2_canon_dual`). The step at `p` has rapidity `log p` and multiplication by `p` scales the height by `p²`; an
  isogeny of degree `p` has rapidity `½ log p`, and the isogeny followed by its dual is the step
  (`isogeny_boost_rung_odd`). So the lattice of rational points of an elliptic curve, with its height, moves under an
  isogeny as the lattices of the tower move under a neighbour step.
- **It has two legs, one at `p` and one at infinity.** Inside the unitary group of the proof of the generalised Riemann
  hypothesis the step is a product of three of that proof's own elements, each a rational point: a unipotent of the
  parabolic, the Levi element `(p, 1)`, a unipotent of the opposite parabolic (`spStep_moves`, `spBoost_levi`). Its
  frame is integral at every finite place where `p` is a unit (`spStep_frame_int_at`). At `p` it is not: the entry
  `1/p` is not integral (`spInv_not_mem_Ô`). At every infinite place it is not orthonormal: the boost stretches the plane
  by `p` (`spStep_not_adapted_inf`). A modification that is an isomorphism away from two places is what a shtuka is, and
  here the two places are `p` and `∞`. Every Kneser step at every rank is two splittings of one space in that proof's
  sense; at ranks 10, 18 and 26 the two complements are `E8` and its neighbour, `E8 ⊕ E8` and `D16⁺`, Leech and the
  Golay lattice, isometric over the field and not over `ℤ`, with equal theta functions at 18 and theta functions that
  differ by `48Δ` at 26 (`spKneserPair`, `spRank10_aut`, `spRank18`, `spRank26`).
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

**And it is one Hecke operator up the ladder of number systems: integers, Gaussian integers, quaternions, octavians.**
The dimension doubles, `1, 2, 4, 8`, and at each rung the elements of norm `p` number the units times one Hecke
eigenvalue, `1 + p^{D/2 − 1}`, and the zeta function of the rung is `ζ(s) ζ(s − D/2 + 1)`:

| rank `D` | number system | units | elements of norm `p` | zeta function of the rung | Lean |
|---|---|---|---|---|---|
| 1 | the integers | 2 | | the zeros of `ζ` are the zeros of the spectrum of the periodised ground state | `riemannZeta_eq_zero_iff_mellin_periodizedReg` |
| 2 | the Gaussian integers | 4 | `4 (1 + χ₄(p))` | `4 ζ(s) L(χ₄, s)` | `two_squares_count`, `ZZ2_eq_zeta` |
| 4 | the Hurwitz quaternions | 24 | `24 (p + 1)`, `p` odd | `8 (1 − 4^{1−s}) ζ(s) ζ(s − 1)` for `ℤ⁴` | `card_S_prime`, `jacobi_four_squares`, `ZZ4_eq_zeta` |
| 8 | the octavians, `E8` | 240 | `240 (p³ + 1)` | `240 · 2^{−s} ζ(s) ζ(s − 3)` | `rE8_eq`, `thetaE8MF_eq_E4`, `ZE8_eq_zeta` |

In one statement, at every odd prime: the elements of norm `p` are the elements of norm 1 times `1 + χ₄(p)`, `1 + p`,
`1 + p³` at ranks 2, 4, 8 (`RH.PictureJoins.ladder_hecke`, `ladder_units`).
The zeta function keeps its shape one rung further, where the number system does not: for both even unimodular
lattices of rank 16 it is `480 · 2^{−s} ζ(s) ζ(s − 7)` (`epstein_sixteen`).

- **The shtuka's count at rank `2m` is the rung's eigenvalue times a bracket.** It is `[m]_p (1 + p^{m−1})`
  (`photon_double`). On the Galois side each doubling tensors with one more two-dimensional block: rank 4 is
  `(1 ⊕ χ) ⊗ (1 ⊕ χ)`, the left and right actions of the quaternions, and rank 8 is
  `(1 ⊕ χ) ⊗ (1 ⊕ χ²) ⊗ (1 ⊕ χ³)` (`repAt_tower`, `photon_four`, `photon_eight`).
- **The first object's line is every rung's line.** The zeros of the rung's spectrum lie on the two lines `Re s = 1`
  and `Re s = D − 1` exactly when the Riemann hypothesis holds, at rank 8 and at rank 4; at rank 2 the two lines are one
  and the statement is the Riemann hypothesis together with the one for `χ₄` (`rh_iff_e8Lines`, `rh_iff_d4Lines`,
  `e8Lines_iff_d4Lines`, `d2Lines_iff`). Both hold in the tree, so each rung's statement is a theorem: rank 2
  (`RH.FieldLines.Gaussian.d2Lines`), ranks 4 and 8 (`RH.RootFill.DLadder.Four.d4_lines`, `RH.RootFill.DLadder.e8_lines`).
  Above the ladder it goes on: for the Leech lattice and for the rootless Barnes–Wall lattice of rank 32 the level sets
  `Z_Λ/L(Δ) = −65520/691` and `Z_BW/L(E₄Δ) = −16320/3617` of the strip lie on `Re s = ½`
  (`RH.SixteenEuler.leechLockOnLine`, `bwLockOnLine`).
- **Each doubling gives up one rule, and the ladder ends where the first cusp form enters.** The quaternions are
  associative and not commutative, the octavians alternative and not associative, and the next doubling, of dimension
  16, is not alternative (`quat_not_comm`, `oct_not_assoc`, `oct_alternative`, `sed_not_alternative`). At rank 16 the
  count is no longer the photon alone: it is `τ(p)(1 + p)(1 + p²) + p⁴[7]_p + p⁷` (`mu16_tensor`).
- **The rungs are restrictions of one another.** The step at 2 is multiplication by `1 + i` at ranks 2, 4 and 8, each
  the restriction of the next (`cd_ladder_two`), and the shtuka exists with no hypothesis along the whole run
  (`RH.HurwitzShtuka.doubling_run`). The quaternions of norm `ℓ` up to units are the `ℓ + 1` cosets of the integers'
  Hecke operator (`hurwitz_covers`). On the half space over any lattice the step is a translation, a dilation and a
  translation (`shE_hs`, `bo_hs`): over the integers these are the cosets of Hecke's operator on the half plane
  (`boost_ptU`, `shear_ptU`), and over the Hurwitz order the coset matrices of the Hecke operator on hyperbolic
  five-space (`stepM_mem_Hk`).

**And its `L`-function is a sum over its covers.** A solution of Einstein's equations with a torus of symmetries has one
cover for every sublattice of that torus, and each cover is again a solution, `log n` earlier in time for a cover of degree
`n` (`cover_isGowdySolution`, `cover_pow_isGowdySolution`). For a Hecke wave `ψ` on such a universe:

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

So an `L`-function is a partition function: the sum, over all the covers of one universe, of its wave. Its Euler factors
are black holes, one per prime.

**Everything else lands on this one object.** In the same Lean tree, on one version of Mathlib, these all compile as
theorems: the Riemann hypothesis, the generalised and extended Riemann hypotheses, Artin's conjecture, the abc conjecture
and abc over every number field, Beal's conjecture and with it Fermat's last theorem, the rank statement of Birch and
Swinnerton-Dyer, and the existence of four-dimensional Yang–Mills theory. Those proofs are by OpenAI and by Levent Alpöge,
ported here and credited below. What this project proves is that they, gravity and gauge theory are statements about the
same object:

- **Gravity.** Hecke operators are derived from Einstein's equations: the degree-`p` covers of the symmetry torus of a
  solution are again solutions, and summing over them is `T_p` (`coverOp_eq_heckeOp`). From the vacuum equations to the
  Hecke waves on the modular table is one theorem (`RH.GravityLaw.Root.RootI`), and every step of it is here:
  - near a singularity the vacuum solutions converge to a billiard on the modular table (`approach`,
    `table_of_bianchiNine`), and the walls come out of the quantised constraint (`quantum_walls`);
  - the Wheeler–DeWitt solutions evolve unitarily in the time `log s`, with Born's probability and an energy bounded below
    (`born_probability`, `energy_spectrum`); the square of the evolution's generator is the table's Laplacian less a quarter, as
    operators with their domains, the walls of the quantised constraint give its resolvent, and every state of finite energy,
    not only a finite sum of waves, solves the Wheeler–DeWitt equation `(∂_τ² + Δ − ¼)Φ = 0` (`generator_sq_all`,
    `walls_resolvent`, `wheelerDeWitt_all`, `RootI_quantised`; left, row B3: that the whole equation with the walls' potential
    follows this evolution at late times); for `N` points of space the Hamiltonian is self-adjoint with a simple lowest
    state, and the points decouple at the singularity (`many_points`, `many_points_vacuum`);
  - a cover of degree `N` multiplies Planck's constant and the circle by `N`, and the Hecke operators act on the
    observables with Hecke's own multiplication law (`flow_degree`, `heckeObs_mul`);
  - the `L`-function of a wave is its transform in area time over the covers, and the critical line is the sphere `r = a`
    inside the hole, strictly between the horizons (`wave_laplace`, `critical_radius`); light is boosted between the
    horizons and mass is rotated (`horizonBoost_multiplier`, `matter_rotation`);
  - Hawking's radiation comes out of the Kerr metric with the Planck law at `T = κ₊/2π` (`hawking_metric`); the
    Myers–Perry holes solve the vacuum equations in every even dimension (`myersPerry_solution`); the weak field has spin 2
    and Newton's law;
  - on the classical side, Mayer's transfer operator has determinants whose product is Selberg's zeta function, every
    wave is a zero of one of them, and the odd trace formula holds (`waves_and_cycles`, `odd_trace_formula`).
- **Gauge theory.** The partition function of SU(2) Yang–Mills on a surface of genus `g`, built on the lattice and taken
  to the continuum, has area transform `Γ(s) ζ(2s + 2g − 2)`; **the Riemann hypothesis is a statement about that
  partition function, at every genus, and it is proved in that form** (`RH.YangMillsTheta.lattice_yangMills_zeta`,
  `riemannHypothesis_iff_genus`, `genus_zeros_on_line`). SU(3) gives the zeta function of `ℚ(√−3)`, and the flux of the
  centre `ℤ/N` acts at the prime `N` (`mellin_su3Torus_eq`).
- **The mass gap.** Proved: two-dimensional rotors with three or more components have a mass gap at every coupling, with
  constants that do not depend on the volume (`RH.RotorGap.rotorGap2D`); four components is SU(2), the principal chiral
  model. This is the two-dimensional model with the asymptotic freedom of Yang–Mills. With it, the Lee–Yang theorem for
  rotors with any number of components (`RH.RotorLeeYang.leeYangRotors`), and all sixteen statements of D'Ambrosio's
  paper on it, arXiv:2612.05780 (`Solution.answer`, `Vendor/Whole/Dec23/RotorLeeYang/LeeYang/Solution.lean`). On the
  network of curves it holds at every prime: Ising spins coupled by a Hecke operator have every zero on the circle at every
  temperature, given only `m ≥ 0`, `B ≥ 0` and the reciprocity `m_i B_ij = m_j B_ji` (`RH.HeckeLeeYang.leeYang_circle`), and
  those are the fields `mass_pos` and `balance` of the family `RH.FltInputs.ramanujan_every_level` builds on the
  supersingular curves of every prime level `p`, the step at every prime `ℓ ≠ p`, the masses one over the widths
  (`ModularCurve.placeWidthChar`); rotors of every number of components on any reciprocal Hecke gluing have their zeros on the imaginary axis
  (`RH.RotorLeeYang.hecke_rotor_zeros'`). At level 167 the weights at the two corners are proved to be `|Aut E|/2` from
  the automorphism groups of the tori (`RH.CMTorus.HodgeLocus.corner_weights_aut`). In four dimensions the Wilson lattice has a
  transfer operator whose trace powers are the partition function, a gap at every volume, and a gap uniform in the volume
  for SU(2) up to `β = 2/5` and for every SU(N) up to `β = 1/14` (`RH.TransferOperator.transfer_spectrum`,
  `transfer_hasRatio`, `RH.PatchGap.uniformGap_two_fifths`, `RH.SpectralWeight.uniformGap_fourteenth`); and the gap at
  any coupling follows from one inequality between partition functions on one finite box (`RH.OneBox.uniformGap_of_box`),
  the same criterion that closes the rotors. The shtuka's own step has a gap in that same definition at every prime level
  (`RH.PictureJoins.brandt_hasRatio_every_level_supplied`).
- **Confinement is a bound on Penrose mining.** At every coupling, the Wilson loops of the four-dimensional lattice are
  bounded by a power of the share of a black hole's mass that the Penrose process can extract
  (`RH.PenroseProcess.wilson_le_mined'`).
- **The lattices.** `ℤ`, `ℤ²`, `D₄`, `E8`, the Leech lattice and a tower to rank `8·4ⁿ` are built from the swap of the
  hole's two horizons, by tensoring and gluing (`RH.InversionPath.inversion_path`), and the gluing rule is the parity rule
  of gauge flux at a face (`four_cubes_glue`). The first way `E8` fails to be round is Ramanujan's `τ(n)`
  (`RH.LisiTriality.e8_defect_eq_tau_all`).
- **The two families of proofs meet on the same factors.** OpenAI's Artin `L`-functions over `ℚ(ζ_N)` are Dirichlet's,
  and every Artin Euler factor of OpenAI's is one of Alpöge's, so a nontrivial irreducible Artin `L`-function is entire
  with its zeros on the line in both languages at once (`artinEulerFactor_galRep`, `artinL_entire_zeros_on_line`). Weil's
  positivity holds at every level for `ℚ(i)`, `ℚ(√−3)` and `ℚ(√5)` (`pfLevelK`, `pfLevelE`, `pfLevelG`). The Hecke
  layers of the two are one: OpenAI's Hecke characters trivial at infinity are grh-compact's algebraic Hecke characters
  of infinity type 0, with the same Euler factors; OpenAI's Hecke statement over ℚ is the generalised Riemann hypothesis
  for Dirichlet characters; OpenAI's `ξ` of a Galois field is the completed Dedekind zeta function; and the strip zeros
  of `L(s, χ₋₄)` are on the line from each proof separately (`algHeckeCharEquiv`, `hasHeckeEulerFactors_iff`,
  `heckeCriticalStripRat_iff_dirichletCriticalLine`, `RH.RankCircuitsRH.xi_eq_dedekindZeta`, `grhChi4`,
  `grhChi4_openai`).
- **The values of zeta at the negative integers.** For every even `k ≥ 2`, `ζ(1 − k)` is the reciprocal of an integer
  exactly when there is no cusp form of weight `k`, which is `k = 2, 4, 6, 8, 10, 14`
  (`riemannZeta_inv_int_iff_no_cuspForm`); from weight 12 on the numerators, 691, 3617, 43867, …, are the primes that
  divide the gaps of the lattices.
- **The Riemann hypothesis as a count, over every global field.** For every curve over every finite field the Frobenius
  eigenvalues are on the light cone `|α| = √q` (`RH.FFAllCurves.lightCone`), and over a function field von Koch's bound
  on the least common multiple of the divisors of degree at most `n` holds exactly when they are
  (`lcmBound_iff_lightCone`). Over a number field the same bound on the least common multiple of the ideals of norm at
  most `x` keeps the Dedekind zeta function free of zeros right of `½` (`ne_zero_of_lcmBoundK`), and over ℚ it is the
  Riemann hypothesis (`lcmBound_iff_psiBound`, `riemannHypothesis_of_psi_sub_le`). Von Koch's converse is proved from
  OpenAI's explicit formula, so the bounds hold: over ℚ (`RH.RankCircuitsRH.psiBound`, `lcmBound`, `pnt_effective`) and
  over every number field, Galois or not: `|ψ_K(x) − x| ≤ C √x log² x` and the same for `log N(lcm of the ideals of
  norm ≤ x)` (`RH.NFExplicit.psiBoundK_all`, `lcmBoundK_all`; the Galois case first, from OpenAI's Chebotarev
  machinery, as `psiBoundK_galois`). For every `K` the proof is the explicit formula of the *Riesz mean*
  `ψ₁(y) = Σ_{n ≤ y} Λ_K(n)(y − n)`, whose Perron integral converges absolutely (`riesz_perron`), so no truncated Perron
  formula is needed: on the rectangle `[¼, 2] × [−T, T]` at a good height `T ≈ y³`, `ψ₁(x + h) − ψ₁(x)` is
  `((x + h)² − x²)/2` minus one term `m_ρ ∫_x^{x+h} u^ρ du / ρ` per zero, and ERH (`IsContinuation.zero_re`) with the
  zero density (`zero_density`: `#{ρ : |γ − t| ≤ 1} ≤ C log(|t| + 2)`, Jensen's count at `2 + it` from Alpöge's
  polynomial growth) bounds them by `h √y log² y` (`riesz_error`). Since `ψ_K` increases,
  `h ψ_K(x) ≤ ψ₁(x + h) − ψ₁(x) ≤ h ψ_K(x + h)`, and `h = √x` squeezes `ψ_K(x)` to `x + O(√x log² x)`
  (`Vendor/Whole/Dec26/NFExplicit`). Tested on three fields (`VonKochTests`): at `ℚ` it is von Koch's bound and gives
  Mathlib's `RiemannHypothesis` back through von Koch's converse (`riemannHypothesis_of_numberFields`); `ℚ(i)` minus `ℚ`
  is the prime race mod 4, `|Σ_{n ≤ x} Λ(n) χ₄(n)| ≤ C √x log² x` (`prime_race_four`); and `ℚ(∛2)`, proved not Galois
  (`not_isGalois_cbrt2`), is covered (`psiBoundK_cbrt2`).
- **Primes in arithmetic progressions with square-root error, from the tree's GRH, with one constant for every
  modulus.** There is one `C` such that for every modulus `Q`, every unit `a` mod `Q` and every `x ≥ 16`,
  `|ψ(x; Q, a) − x/φ(Q)| ≤ C (1 + log(Q + 1))² √x log² x`, `ψ(x; Q, a) = Σ_{n ≤ x, n ≡ a} Λ(n)`
  (`RH.PrimesInAP.psiAP_bound_uniform`, `Vendor/Whole/Dec26/PrimesInAP`). The modulus enters in three places only: in the
  size of `L(s, χ)` on Jensen's growth disc (`‖L‖ ≤ ‖s‖Q/Re s`), so the zeros near height `t` number at most
  `C log((Q + 1)(|t| + 2))`; in the primes dividing `Q`, at most `2 log(Q + 1)` of them since `2^{ω(Q)} ≤ Q`; and in the
  `φ(Q)` characters, which cancel the `1/φ(Q)` of orthogonality. The lower bound `|L(3/2 + it, χ)| ≥ m` holds with one `m`
  for every `χ` of every modulus. The same Riesz route, one character at a time: for `χ ≠ 1` the Riesz difference of
  `Σ χ(n)Λ(n)(y − n)` is bounded on the rectangle (`riesz_error_chi`); the zeros are on the line by the tree's GRH in the
  strip (`dirichletCriticalLine`), and Jensen's disc sits at `3/2 + it` so that it never leaves `Re s > 0`, where partial
  summation bounds `L(s, χ)`. The trivial character is von Koch over ℚ less the prime powers dividing a power of `Q`;
  orthogonality (`residueClass_apply`) assembles the progression, and since `ψ(x; Q, a)` increases the squeeze closes it.
  A single `ψ(x, χ)` does not increase, so the squeeze works only on the whole progression. Dedekind zeta functions alone
  could not have done this: they see a prime's Frobenius only up to `a ↦ a^k`, so they isolate `a mod Q` only when
  `a² ≡ 1`.
- **The least prime in an arithmetic progression, at the classical GRH size.** There is one `K` such that every
  progression `a mod Q`, `a` a unit, holds a prime `p ≤ K (φ(Q)(1 + log(Q + 1)))²` (`RH.PrimesInAP.least_prime_AP_sharp`,
  `Vendor/Whole/Dec26/PrimesInAP/LeastPrimeSharp.lean`): the classical bound `(φ(Q) log Q)²` under GRH. The Riesz mean
  `ψ₁(y; Q, a) = Σ_{n ≤ y, n ≡ a} Λ(n)(y − n)` is used as it stands. Its zeros carry `1/(ρ(ρ + 1))`, and `Σ 1/|ρ|²`
  converges, at most `C (1 + log(Q + 1))` at every height (`recip_sq_bound`), so `|ψ₁(y, χ)| ≤ C (1 + log(Q + 1)) y^{3/2}`
  for `χ ≠ 1` (`riesz_mean_chi`). The trivial character gives `ψ₁(y) ≥ (3/8) y² − C₀ y^{3/2} log² y`, with no `φ(Q)` in
  front of its error; with no prime `p ≤ y` in the class, the progression's Riesz mean is only its prime squares, cubes,
  …, at most `2 y^{3/2} log y` (Mathlib's `Chebyshev.psi_sub_theta_le`). Orthogonality sets these against each other, and at
  `y = (k φ(Q)(1 + log(Q + 1)))²` they cannot all hold. The first version, `least_prime_AP` (`p ≤ K Q² (1 + log(Q + 1))⁸`,
  `LeastPrime.lean`), went through the squeeze, which differences the Riesz mean and so sums `1/|ρ|`, about `log² T`; that
  cost six logarithms. Mathlib's Dirichlet theorem gives a prime in each progression with no bound; unconditionally the
  best known is Linnik's `p ≪ Q⁵`.
- **The `L`-series of an elliptic curve, from its primes.** Mathlib's `L`-series of an elliptic curve over ℚ is the
  product of its local factors (`hasProd_localFactor_lSeries`); every curve is presented by the densities of its primes
  (`exists_presentation`); and the logarithmic derivative of the Euler product is minus the sum over the primes of
  `log p` times the excess of each prime's density (`hasDerivAt_logL`, `logDeriv_density`).
- **Theta functions, and what the plane forgets.** For every binary code the theta function of its lattice is the weight
  enumerator at two Jacobi theta functions (`thetaA_eq_wEnum`, Broué and Enguehard's theorem), and for every doubly-even
  self-dual code it is a modular form (`thetaMF`). `E8 ⊕ E8` and `D16⁺` are not isometric, have the same theta function
  `E₄²`, and are one lattice at rank 18 (`theta_d16_eq_e8e8`, `theta_pair`). The theta function of the Leech lattice is
  `E₄³ − 720Δ`, as a function, with `(65520/691)(σ₁₁(m) − τ(m))` vectors in every shell (`theta_leechQ`, `leechQ_shell`),
  and every even unimodular lattice of rank 24 has `r(2) + 24·r(1) = 196560` (`lattice_shell_two`). Leech and `N(A₁²⁴)`
  are one lattice at rank 26 and their theta functions differ by `48Δ` (`leech_theta_contrast`): adding the plane forgets
  the theta function.
- **The numbers of the cascade are counts.** `196560, 4320, 240, 24, 12, 6, 2` are the shortest vectors of Leech,
  Barnes–Wall, `E8`, `D₄`, the face-centred cubic lattice, the hexagonal lattice and `ℤ` (`laminated_ladder_counts`).
  The Barnes–Wall lattice of rank 16 lies inside both `E8 ⊕ E8` and `D16⁺` (`rank16_rung`). `2160 = 16 · 135`, with 135
  the number of 2-neighbours of `E8` (`e8_second_shell`), and `196560 = 3 · 65520` with `3 = (1 + 2¹¹ − τ(2))/691`
  (`leech_65520`). The same number reads off any code: a doubly-even self-dual code of length 24 with `A₄` words of
  weight 4 and `A₈` of weight 8 has `2256 + 1024 A₄ + 256 A₈ = 196560`, so `A₈ + 4 A₄ = 759`, and Golay's 759 octads
  are the case with no word of weight 4 (`kissingNumber_eq_code`, `octads_add_four_tetrads`, `golay_octads`). `8 + 2`,
  `16 + 2`, `24 + 2` are the lattice of the M-theory walls, the rank-18 lattice and the rank-26 lattice
  (`three_rungs_plus_plane`).
- **The Riemann hypothesis, zero by zero, is Ramanujan's bound at every prime.** The Hecke step at `q` multiplies a
  window's transform at a zero `ρ` by `q^ρ + q^{1−ρ}`; the Riemann hypothesis holds exactly when every zero is within
  Ramanujan's bound at every prime (`rh_iff_pairsWithin`), the bound at one prime on windows already gives it
  (`riemannHypothesis_of_ramanujanAt`), and no single prime's bound on the zeros does (`exists_offLine_pairWithin`).
  So every zero is within the bound, and on Weil's form the Hecke step at `p` multiplies by at most `4p` and the
  dilation by any `t` by at most 4 (`RH.RootFill.KerrOfRH.pairs_within`, `RH.RootFill.HeatRamanujan.ramanujanBound`,
  `RH.RootFill.OneSided.dilationRamanujan`).
- **The fold of `E8`, and McKay's correspondence.** Moxness's folding matrix sends the 240 roots of `E8` one to one onto
  two copies of the 600-cell, scaled by 2 and by `2φ` (`fold_image`); the nine eigenvalues of the affine `E8` graph are
  the nine values of `2 Re q` on the 600-cell (`mckay_eigen`); the second shell splits as `120 · (1, 5, 6, 5, 1)`
  (`second_shell`). The swap of the two sheets under one code turns the Golay lattice into the Leech lattice, and the
  Riemann hypothesis is a statement about its shells, and that statement holds (`riemannHypothesis_iff_golayLock`,
  `RH.GolayTheta.golayLock`).
- **Supersingular curves from one polynomial.** The diagonal of the modular polynomial of level 2 is
  `Φ₂(X, X) = −(X − 8000)(X − 1728)(X + 3375)²` (`phi2_diag`): its roots are three fixed curves with complex multiplication. At every
  prime `q ≥ 5`, `q ≠ 7`, twice the number of roots, with multiplicity, that are supersingular mod `q` is the coin formula
  `(1 − χ₋₈) + 2(1 − χ₋₇) + (1 − χ₋₄)` (`ssRootsTwo_eq_coins`, by Hasse invariants), and at each of the 58 certified levels that number
  is the trace of the Brandt matrix `B₂` (`trace_eq_ssRoots_167` and its fellows).
- **The curve of discriminant −7 carries `(1 + √−7)/2`.** `y² = x³ − 35x − 98` has a 2-isogeny to itself: its kernel is `(t, 0)` with
  `t² + 7t + 14 = 0`, and scaling by `u² = 2 + t` brings the quotient back. The map `ω` has degree 2, and one point of order 2 makes its
  trace odd, so `ω² − ω + 2 = 0` and `2ω − 1` squares to `−7` (`RH.OggShtuka.exists_cm7_omega`, `exists_cm7_sqrt_neg_seven`), over every
  algebraically closed field where 2 is not zero and the curve is elliptic. So Deuring's criterion holds in both directions for
  `j = −3375` and `16581375`: such a curve has no point of order `p` exactly when `−7` is not a square mod `p`
  (`deuring_criterion_neg3375`, `deuring_criterion_16581375`), as it did for `j = 8000, 287496, 54000`.
- **Every prime needs its own dimension.** In OpenAI's geometry of bands, the radii between the two horizons of a
  prime's hole are a fundamental band for that prime, and holes stack (`holeBand_fundamental`, `stackBand_fundamental`).
  Two distinct primes can share neither one line nor one torus (`short_band_two_primes`, `no_common_torus`). Glued with
  its rotation, a hole is a torus whose shape is `τ = θ/2π + i·log q/4π`, the Satake angle as the twist, and two holes
  are at a hyperbolic distance given by their angles and their primes (`one_hole_torus`, `matter_shape`,
  `cosh_dist_holes`).
- **One change at the prime 2, on the Gaussian integers, the Hurwitz quaternions and the octavians.** Multiplication by
  `1 + i` is the same change of the lattice at ranks 2, 4 and 8, of index `2, 2², 2⁴`, balanced with infinity at the
  scale `½`, and each is the restriction of the next (`cd_ladder_two`, `octInfMod_balancedInf`). The Weil form of `ℚ(i)`
  is the explicit formula of the Gaussian shtuka (`weilFormK_eq`).
- **Hecke operators on hyperbolic five-space.** For an order of Hamilton's quaternions with division with remainder, the
  quaternionic modular group has finitely many cosets at every level, so its Hecke operators exist and send invariant
  functions to invariant functions (`exists_isReps`, `heckeOp_automorphic`): the operators of the quaternionic billiard.
- **The Dedekind zeta function on the line `Re s = 1`.** Every entire continuation of `(s − 1)ζ_K` is nonzero on
  `Re s ≥ 1` (`ne_zero_of_one_le_re`), which with OpenAI's theorem in the strip gives Alpöge's statement of the extended
  Riemann hypothesis (`alpoge_erh`).
- **The Monster.** The primes that divide the order of the Monster group are exactly the primes at which the shtuka's
  Frobenius flip is trivial: Ogg's theorem, proved here (`RH.OggTheorem.ogg`, `dvd_monsterOrder_iff_flipTrivial`).
- **The rank is a density functional.** In chemistry, Hohenberg and Kohn's theorem says the density of the electrons
  fixes the whole system. Here each prime has a density, and the densities of the primes fix a Hecke wave
  (`RH.DensityFunctional.hohenberg_kohn`); the wave's `L`-function is `ζ(2σ)` times one functional of them
  (`wave_functional`); and the rank of an elliptic curve over ℚ is minus the residue, at the centre, of the excess of
  its densities, with no hypothesis (`rank_density_curve_unconditional`). **The density, the chemical potential and the
  fabric's hole are one formula** (`RH.DensityFabric`): the density of a prime is the tree's charged gas at the imaginary
  potential `i(θ − θ_p)` (`density_pairZ`, `density_charge`), and it is `S_R/(S_L − 2πJ cos(θ − θ_p))` for the fabric's hole
  of `p^{σ+½} + p^{½−σ}` (`density_fabric`). The gas's mean charge at a real potential is the same ratio of temperatures
  (`meanCharge_temps`). Under Ramanujan's bound the gap never closes (`gap_pos_of_ramanujan`). At a real potential, Mermin's
  minimum principle holds, and its minimum is the log of the force of the hole's off-shell free energy (`mermin_fabric`).
  A tempered gas condenses only on the critical line: its Euler factor vanishes on the real axis only at `s = ½`
  (`tempered_real_zero_iff`), against `|s − ½| log q = |m|` for a real potential (`real_potential_zero_iff`). There the
  density is a delta at `θ_p` (`density_tendsto_delta`), and the energy's hole is extremal (`extremal_at_line`).
  **The product of the densities over all the primes vanishes at the centre to order `rank + 1`**: for every elliptic curve
  over ℚ, with no hypothesis, every meromorphic continuation of `∏_p ρ_p(0)` from `σ > 1` has a zero of order exactly
  `rank E(ℚ) + 1` at `σ = ½` (`curve_density_product`; the `+1` is the pole of `ζ(2σ)`). For an odd Hecke wave the order is
  `waveRank + 1 ≥ 2` (`wave_density_product`). At `σ → 0` the joint law of the angles of all the primes, a probability
  measure on the torus `∏_p S¹`, **converges weakly to the point mass at the wave's Satake point** (`jointLaw_tendsto_dirac`,
  against every bounded continuous function on `ℂ^ℙ`).
- **Birch and Swinnerton-Dyer on the shtuka.** The savings of OpenAI's rank proof at all the primes are one change of
  the lattice `ℤ²`, balanced with infinity as a place exactly at the scale `1/N` (`quotInf_balancedInf_iff`). Its moduli
  is the points of the curve modulo `p`, glued by the graph of Frobenius, so the proof's local model is a shtuka with one
  leg at `p` whose Frobenius is the curve's own (`frobShtuka`, `frobModuli_pointFrobeniusAt`). The intersection numbers
  of the graphs of Frobenius are the traces of its Hecke powers (`trace_heckeOp_pow`), and Hasse's bound `a² ≤ 4p` is the
  positivity of those graphs (`ramanujan_iff_graphPositive`).
- **Beal on the shtuka.** A flag of OpenAI's proof of Beal is a one-leg change of the lattice `ℤ²`, and fitting a flag
  is lying in its lattice (`flagMod_degChange`, `fits_mem`). Beal's conjugation branch inverts a Satake ratio exactly
  when the Riemann hypothesis holds for that Euler factor (`conj_inv_ratio_iff_local_rh`). Deligne's bound for `Δ` is
  that local Riemann hypothesis at every prime (`deligneBound_iff_local_rh`), and Lehmer's conjecture `τ(p) ≠ 0` is the
  one residue class `p ≡ −1 mod 691` (`lehmerTau_iff_class`). With Ramanujan's congruences for `τ` modulo powers of 2,
  3, 5 and 7, each proved here at every `n` from his three differential equations in `ℤ[[q]]` (`theta_e2Z`,
  `tauZ_mod27`, `tauZ_mod125`, `tau_zero_mod2048`, `tau_zero_mod2187`), a zero of `τ` at a prime is confined to three
  residue classes modulo `18956706048000 = 2¹¹·3⁷·5³·7²·691` (`lehmerTau_iff_residual2187`), and those classes hold no
  prime below `113740236287999` (`lehmer_lt_113740236287999`). Kolberg's congruence is proved the same way, from
  Ramanujan's equations: `2¹⁹ ∣ M(n)(τ(n) − F(n))` for every `n`, with `M(x) = x⁵(x − 4)(x − 1)²(x − 3)(x − 5)` and `F`
  a combination of divisor sums (`tauZ_kolberg_mod`), so `τ(n) ≡ 705 σ₁₁(n) mod 2¹⁴` on `n ≡ 7 mod 8` (`kolberg705`)
  and a zero at a prime forces `p ≡ −1 mod 2¹⁴` (`tau_zero_mod16384`). The classes, now modulo
  `151653648384000 = 2¹⁴·3⁷·5³·7²·691`, hold no prime below `396156469247999`: Lehmer's statement holds for every prime
  below `3.96 × 10¹⁴`, from the congruences alone, with no value of `τ` computed (`lehmer_lt_396156469247999`). The
  same powers of 2 come from the Leech lattice: its shells split into the octad count and two sheets
  (`golayShell_sheets`), `τ(n) ≡ σ₁₁(n) − 600 C(n) mod 2¹¹` at odd `n` with `C(n)` the octad count
  (`tau_octad_mod2048`), `τ(m)` is a count of tetrad vectors of `ℤ²⁴` (`tau_tetrad`), and Kolberg's congruence is a
  statement about the shells (`kolberg705_iff_shells`). And Lehmer's statement sits at the centre of the band: a real
  matrix of determinant 1 squares to `−1` exactly when its trace is `0`, the step of `Δ` at `p` has the trace
  `τ(p)/p^{11/2}`, so Lehmer's statement is that no prime step of `Δ` is a quarter turn, and the boost
  `τ(p)²/(4p¹¹) − 1` never takes its least value `−1` (`sq_eq_neg_one_iff_trace`, `lehmerTau_iff_no_quarter_turn`,
  `lehmerTau_iff_boost`); with Deligne's bound it is `|τ(p)| = 2p^{11/2}/cosh u` for a finite real rapidity `u`
  (`deligne_lehmer_iff_rapidity`). The file calls these Lehmer's statement in other words; the placement is new.
- **The Hurwitz walk on SU(2), and the forms of level 2 as theorems.** Each Hurwitz quaternion of norm `N` acts on the
  spin-`n/2` space as `√Nⁿ` times a unitary, so the Hecke operators of the link are sums of rotations
  (`ρU_conjTranspose_mul_self`, `inner_step_self`). Ramanujan's bound for the forms of level 2 is exactly the bound `2√p/(p + 1)` for this walk, a real
  angle, roots of one modulus, the local zeros on the line, and a hole with no two real horizons
  (`eichler_link_ramanujan`, `ramanujanAtTwo_iff_angle`, `ramanujanAtTwo_iff_roots`, `ramanujanAtTwo_iff_local_rh`).
  From Deligne's bound at level 2 alone the Hurwitz points equidistribute and their angles follow the Sato–Tate law
  (`deligne_at_two_gives_all`, `hurwitz_satoTate`, `law_of_moments`). The numbers of the database of modular forms
  become theorems about actual cusp forms: the forms of weights 10 and 16 with `a(2), a(3) = 16, −156` and
  `−128, 6252`, and the two forms of weight 14 separated one from the other (`eigenform_eight`, `eigenform_fourteen`,
  `eigenform_twelve`). The dimension of the cusp forms of every even weight `k` on `Γ₀(2)` is `⌊k/4⌋ − 1`, and it is
  the vectors fixed by the 24 units plus two copies of level 1 (`dimGammaZeroTwo`, `finrank_eq_new_add_old`); every
  form of the link has `a(2)² = 2ⁿ`, the mark of a new form at 2 (`eichler_link_atkinLehner`, `eichler_link_ops`).
- **The quaternions of norm `ℓ` and the covers of degree `ℓ`.** At an odd prime `ℓ` the Hurwitz quaternions of norm
  `ℓ`, up to units, are in bijection with the `ℓ + 1` points of the projective line over `𝔽_ℓ`, which index the
  `ℓ + 1` covers of degree `ℓ` of the symmetry torus of a universe (`hurwitz_covers`). The sums written over that
  bijection (`quaternion_wave`, `three_hecke_sums`) are relabellings: the independent check found that any 24-to-one
  labelling gives the same identities. The first statements that are not: the period lattice of the cover of a
  quaternion of norm `ℓ` is the kernel of that quaternion modulo `ℓ`, and its left ideal is the annihilator of its
  line (`kernel_lattice`, `leftIdeal_eq_ann`). That the covers are matched to the Brandt neighbours by a map that
  carries the Hecke action is not yet proved. The Yang–Mills programme's step on the classes
  is, letter for letter, the Hecke operator of the theta lifts, and the bound it assumed at every prime level is
  supplied (`hecke_eq_step`, `icosian_every_level`).
- **The torus of a universe carries the Eisenstein lattice, and a prime's hole is a closed orbit of the table.** In a
  Gowdy space-time the length of the period `(m, n)` of the symmetry torus is `e^{−τ}` times the form `|mz + n|²/Im z`
  at the shape `z` of the universe, so the Epstein zeta function of the torus is `2e^{sτ} E*(z, s)`, and the same
  holds inside the rotating hole (`quad_torus`, `torusEpstein_gowdy`, `hole_torus`); at the corner `ρ` the torus is the
  hexagonal lattice (`corner_rho`). The closed path of the hole of a prime is a closed orbit of the modular table, with
  its own term in the trace formula of the odd waves, and distinct primes have distinct periods; the cycle of the hole
  of 3 is not primitive (`hole_orbit`, `hole_trace_term`, `period_injective`, `not_primitive_three`). At every prime
  the orbit turns once, twice or four times, decided by a Pell equation over `ℚ(√p)` (`hole_turns`).
- **Objects the tree had written twice.** A scan found pairs of definitions in bodies of work that never cited each
  other, and proved them equal: the 't Hooft form of two twists and the cup square of a twist class (`kappa_eq_q`),
  with the theorem that a flat twisted field exists on `L⁴` exactly when the form is even and that an odd twist costs
  a fixed action (`flat_iff`, `hard_floor`); the light cone's eigenvalue and the Hecke eigenvalue of a zero
  (`lam_eq_heckePair`); the twelve plaquette letters of a time slice and the twelve contacts of the close packing
  (`letters_eq_cuboct`); the six contacts of the hexagonal packing and the three quark and three antiquark states
  (`A2shell_one_eq_states`). One inequality the Yang–Mills programme asked for is false for SU(2) at weak coupling on
  every lattice (`exchange_fails`).
- **The walk of a genus in the transfer operator's shape.** The gluing walk of any genus with Kneser's row sums has a
  spectral ratio in the same definition as the Yang–Mills transfer operator, and the walk between the two lattices of
  rank 16 has it at every prime with no hypothesis (`glued_hasRatio`, `rank16_hasRatio`).
- **Confinement at strong coupling is a statement about an error-correcting code.** For every SU(N) on the
  four-dimensional lattice, at strong coupling, the Wilson loop of an `R × T` rectangle is at most
  `(N² + 1)(1152 ε)^{RT}`, `ε = 1 − e^{−2β}`: an area law (`wilson_area_strong_su`). The proof is the lattice's own
  code. A set of marked faces can either be undone by signs on the links, or it contains an odd sheet, a closed surface
  that crosses the seam of the twist an odd number of times. Such a sheet has at least `L²` faces, and there are at
  most 576 choices for each face, so the weight of the states with flux is at most `½ (2304 β)^{L²}`, uniformly in the
  volume (`sq_le_weight`, `word_deficit_area`, `vortexArea_box`). The gauge group supplies only its centre. At the
  coupling matched to a prime the base is 9500 times the step's ratio `2√q/(q + 1)` (`wilson_area_matched`), and the
  two sectors, with flux and without, are a hole whose inner horizon is the flux (`sheet_hole`). Where the one-box
  inequality holds the loops fall exponentially in the side (`wilson_of_smallBox`), the electric flux of a central sign
  falls with the area of the twist plane on slabs twice as thick as that box (`flux_slab_of_smallBox`), and slice
  observables cluster exponentially in time on the periodic lattice, uniformly in the side (`torus_cluster`). Weak
  coupling is not reached: there the weight of a marked face tends to one.
- **The rapidity of the step is the lattice spacing.** At the coupling matched to Hecke degree `q` the fundamental
  Wilson weight is the step's ratio `2√q/(q + 1) = 1/cosh η`, `η = ½ log q`. As `q → ∞` the matched coupling tends to
  zero, and from some degree on it lies where the four-dimensional gap is proved (`tendsto_couplingStar`,
  `matched_uniformGap`); there every face weight of the flux sum is below the Ramanujan edge of the Hecke step
  (`flux_weight_matched`). As `q → 1⁺` the two-dimensional lattice torus at the matched coupling, and the torus of the
  Ramanujan edge above it, converge to the continuum torus when the number of plaquettes times `η²/6` tends to the
  area, so one plaquette has area `η²/6` (`hecke_edge_squeeze`, `tendsto_edge_torus_hecke`), and the rate of the edge
  weight is the Casimir, `(1 − H_k(η))/η² → k(k + 2)/6` (`tendsto_one_sub_heckeEdge`). The continuum is the limit of
  zero rapidity. In four dimensions the gap is proved at the couplings matched to all large primes, and is open at the
  small primes and in that limit.
- **A closed universe that pauses forever.** In the 3+1 theory in which rapidities take the place of velocities, for a
  closed vacuum universe: on every solution whose three lengths settle, the curvature of space tends to `2/Δ`, one axis
  is strictly the longest and its velocity tends to `−1`, and the other two tend to `+1` (`pause_forever`). An axis that
  is not the longest is always pushed outward, and such an end exists for every `Δ` (`push_pos`, `frozen_end_exists`).
  On the clock of a neighbouring cell the boost is a rotation, `tanh(κt) = sin(κτ)`, so a pause that lasts forever on
  one clock is a quarter turn on the other (`boost_is_rotation`, `ownTime_tendsto`, `even_end_time`). On the shortest
  axis the loss `1 − β²` contracts by one factor for every such universe, the shape of the contraction the Yang–Mills
  programme asks of its words; on the middle axis there is no such floor (`Motion.word_contraction`,
  `no_middle_floor`).
- **What comes home turned has a mass.** A field that returns after `L` steps turned by an isometry `R` has
  `Σ ‖RX − X‖² ≤ L² Σ ‖X(n + 1) − X(n)‖²` (`turned_poincare`). For a pair `AB = −BA` in SU(2), a vortex, this removes
  the zero mode, light included (`vortex_floor_all`, `twisted_box_gap`). For Frobenius: with period `log p` and turn
  `χ(p)⁻¹` a wave fits exactly when the Euler factor `1 − χ(p)p^{iω}` vanishes, and the characters with no mass at `p`
  are as many as the primes over `p` in the cyclotomic field; for a quadratic character a split prime is massless and
  an inert prime has the vortex's value (`fits_iff_euler_pole`, `massless_characters_eq_primes`, `quadratic_mass`).
- **The gap as an index that changes only at a resonance.** Along a path of symmetric operators with no kernel the
  number of negative squares is constant, so a step that starts with rank one and never has a level exactly at the
  threshold ends with a gap (`hasNeg_iff_of_path`, `contracts_of_path`). It is enough that a level at the threshold
  gains less from the coupling than the threshold does, the place vortex stretching has in the growth of enstrophy
  (`not_hasNeg_of_crossing`, `gap_of_stretch_bound`). These are finite-dimensional, and the inequality at a resonance
  is open for the transfer step.
- **The spectrum of a space is blind to the step; the spectrum of the step is not.** `E8 ⊕ E8` and `D16⁺` have one theta
  function, so their two tori have one spectrum, yet the step at 2 has the eigenvalue 1800 on a function that tells
  them apart (`milnor_step`, `step_eigen`). At rank 24 every one of the 24 theta functions is Leech's plus the contact
  number of the lattice's packing times `Δ`, the kissing number 196560 is `r(2) + 24 r(1)` in every class, and the
  theta function is Leech's exactly when the packing is the densest (`thetaForm_eq_contact`,
  `thetaForm_coeff_kissing`, `thetaForm_eq_leech_iff_optimal`).
- **A gauge theory in four dimensions whose plaquette weight is a Hecke step, with a mass gap.** Take SU(2) on the
  four-dimensional lattice and, in place of Wilson's weight, let each plaquette take `k` steps of the Hurwitz
  quaternions of norm `p`, each averaged over its conjugacy class. In two dimensions the Wilson loop of spin `n/2`
  around `A` plaquettes is the `A`-th power of a Hecke eigenvalue sum, the loops of half-integer spin vanish, and every
  loop obeys an area law at every odd prime (`hurwitz_loop_odd`, `hurwitz_loop_gap`). The partition function of a torus is
  `1 + Σ_n (Σ_i a_i(p)/((p + 1)√pⁿ(n + 1)))^k`, the Hecke eigenvalues of level 2 with no hypothesis
  (`hurwitz_torus`). For every odd prime there is a number of steps from which the four-dimensional theory has a mass
  gap uniform in the volume, with no hypothesis, and under Ramanujan's bound ten steps serve every prime from 20000 on
  (`hurwitz_fourD_gap`, `hurwitz_fourD_gap_ramanujan`). The gap comes from the influence of one plaquette on its
  fourteen neighbours: a weight whose influence is below `1/14` has a uniform gap (`uniformGapW_of_infl`,
  `uniformGapW_of_coef`). This is the strong-coupling end, as the files say; Wilson's weight at weak coupling is the
  open case. What the four-dimensional gap does not use is the arithmetic: three independent checks found that the same
  theorem holds for the steps of any non-central element of SU(2), because it needs only a weight that is nearly
  constant. The Hecke eigenvalues are the character coefficients of the weight. They are in the two-dimensional loops
  and torus, and in four dimensions in one family of loops: round a `T × 1` rectangle the Wilson loop of spin `n/2` is
  `κ_n(p)^{kT}` up to an error that does not depend on the side (`hurwitz_loop_fourD`, `hurwitz_tension`). For an even
  number of steps, at least 8, the transfer operator is positive, so the gap is the gap of a Hamiltonian
  (`transferW_dens_nonneg`). The eigenvalue is read off because it was put into the weight; the same loop theorem
  holds for any non-central element (`one_point_tension`).
- **What the one-box inequality is.** For every SU(N) and every coupling the free energy for each site exists
  (`tendsto_freeEnergy`), and the one-box inequality holds exactly when the finite-size correction to it is below
  `1/1280` on one torus, exactly when that correction tends to zero; it is then exponentially small, and the couplings
  where it holds are an open set (`smallBox_iff_torusExcess`, `torusExcess_dichotomy`, `isOpen_smallBox`). It is the
  statement that one box has a hole of small spin, `(a/M)² < 1/40` (`smallBox_iff_slow_hole`). On a box of fixed size it
  fails for SU(2) at weak coupling, because a Polyakov loop keeps a fixed share of the weight in the sectors with
  electric flux, so the box must grow with the coupling (`loop_moment_ge`, `fixed_box_fails`,
  `smallBox_side_unbounded`). The gap itself is the absence of a negative plane for one quadratic form, the same form
  as on the Brandt walk, and the positivity of a hole's horizon function on the step
  (`uniformGap_iff_no_negPlane`, `hasRatio_iff_foldHorizon`). Nine separate inputs of the Yang–Mills gap programme are
  one statement about the Wilson theory with no lattice classes in it (`class_inputs_tfae`), and the open part of the
  chain is one statement that gives OpenAI's existence with a gap (`jointExistenceWithGap_of_chainOpen`).
- **The four-dimensional gap on an explicit range, and the weak-coupling gap as one doubling of scale.** For SU(2) at
  `0 ≤ β ≤ 2/5`, and for every SU(N) at `0 ≤ β ≤ 1/14`, Wilson's lattice theory in four dimensions has a mass gap
  uniform in the volume, and the correlation of two plaquettes decays at one rate at every side
  (`uniformGap_two_fifths`, `uniformGap_fourteenth`, `plaquette_decay_two_fifths`, `plaquette_decay`). The one-box
  inequality holds up to `1/14`, and up to `1/8` for SU(2) (`smallBox_fourteenth`, `smallBox_two_eighth`). What took
  SU(2) from `1/8` to `2/5` is charging a plaquette as one unit. Its four links pull on each other with no fixed sign.
  Charged link by link, at the worst case of each, the method stopped at `1/8`. Averaged over the other links first, a
  plaquette of space loses `0.18` and one of time `0.1395`, and the gap needs only `2 · 0.1395 + 4 · 0.18 < 1`
  (`loss_space`, `loss_time`, `uniformGapW_of_slabLoss`). The idea, that a term with no sign is averaged before the
  diffusion absorbs it, is taken from Alpöge and Buckmaster's Navier–Stokes paper, and none of their code is used. The
  criterion holds for every SU(N) and every plaquette weight. On a fixed box the defect tends to 1 as the coupling
  weakens, and a box that meets the criterion has `log β ≤ 1000 L₀⁵` (`tendsto_boxDefect`, `log_le_of_small`). The
  block step of Migdal and Kadanoff is exact in one direction: moving bonds does not lower the partition function, the
  decimation is an identity, so the fine lattice's partition function is at most the coarse lattice's with the blocked
  weight (`bondMove_le`, `decimation`, `partW_le_mkStep`). From Wilson's weight at every coupling the flow reaches the
  range where the gap is proved, so the blocked theory has a uniform gap with no hypothesis (`mk_reaches`,
  `mk_uniformGapW`). What is left for Wilson's theory at weak coupling is one statement about one doubling of scale,
  `OneStepAbove`, from which the gap follows (`uniformGap_weak_of_oneStep`). It is not proved.
- **The one doubling is no easier than the gap, and in two dimensions it is exact.** At one coupling, one doubling with
  some factor at every step down to strong coupling holds exactly when Wilson's theory and every blocked theory on the
  way have a gap uniform in the volume (`clauses_iff_gaps`, `one_coupling_iff_gaps`). So what `OneStepAbove` and its
  forms `MoveRateAbove` and `MoveBoundAbove` add to the gap is only that one constant serves every coupling. Up to
  `β = 2/5` they hold, with one step (`oneStep_upto_two_fifths`, `moveRate_upto_two_fifths`). Where the masses of the
  blocked theories exist, `MoveRateAbove` is a law on them, `f μ_{i+1} ≤ 2 μ_i`, with factors shared by all couplings
  (`moveRateAbove_iff_masses`); if the factors may depend on the coupling it is exactly a lower bound `c 2^{−K}` on
  Wilson's mass, `K` the number of doublings (`ownLaw_iff`). In two dimensions every doubling is exact, with factor one
  (`doubling2D_iff`, `chain2D_iff`): there the middle link of a coarse bond lies on two plaquettes, so integrating it
  out convolves two weights. In four dimensions it lies on six, and that is the step bond moving has to restore. Two
  tools that would close it are proved not to be enough by themselves: at the uniform end of the path the vacuum pays
  nothing at first order (`sum_moveE_one`), and first order with convexity does not bound the ratio, already for
  two-point kernels (`first_order_and_convexity_do_not_suffice`). `MoveBoundAbove` is the linear lower bound of the
  rate at every point of every path (`moveBoundAbove_iff_pathRate`), and it gives `MoveRateAbove`
  (`moveRateAbove_of_moveBound`).
- **From every coupling the coarse theory confines, so the gap and the area law wait for one comparison.** Take
  Wilson's SU(2) weight at any `β` and double the spacing often enough. After some number of doublings the blocked
  theory has a gap uniform in the volume (`mk_uniformGapW`). From some number on, a wrapped plane of electric flux
  costs `y^{L²}` on every side `L`, for any `y < 1` chosen beforehand (`blocked_flux_area`), and two static charges a
  distance `R` apart average to at most `y^{RL}`, for `R` up to half the side, the area between their lines
  (`blocked_charges`). The reason is geometry: blocking flattens the weight, and near a flat weight a pair of charges
  averages to zero unless the marked faces contain a surface that spans the two lines. Such a surface exists by the
  duality of the lattice's code, has at least that area, and there are few of them (`exists_span`, `area_le_card`,
  `sum_spanSheets_le`). So this is the strong-coupling end, reached from every coupling, and **it is not Wilson's
  theory at weak coupling**. Of the way back this much is known. The signs of the centre go through the block step
  exactly (`decimation_sign`), and Wilson's partition function is at most the blocked one, with the flux and without it
  (`wordZ_le_mkIter`, `wilson_le_mkIter`); but the weight of the flux is the ratio of the two, and two bounds from
  above do not bound a ratio. The gap asks for the same thing in the spectrum: `doubled_gap` gives one gap on all the
  sides `2^K m` at every `β` from one inequality at each doubling, that moving the bonds back costs a state at the
  threshold at least what it costs the vacuum, less a set margin (`MoveBound`, open).
- **A twist on the wall of a block loses a fixed amount at each doubling that light does not lose.** On the full
  four-dimensional SU(2) lattice take the flux through a big plaquette and carry its colour round the block, along the
  wall or through the middle. For light the two ways agree. For SU(2) they differ, and when the middle is averaged away
  the twist loses at least `M²/(9/2 + 6/β)`, `M` the mean of the big plaquette, at every doubling and with one twist for
  all of them (`one_twist`): at least `1/5` at the fourth doubling for every `β ≥ 650000` (`slip_fourth`). The twist of
  Wilson's own action along the wall loses at least `5` for each block there (`wall_fourth`), but light shares that. The
  range is about `½ log₂ β` doublings, from a mean plaquette of at least `1 − (12 + log β)/β` (`mean_sharp`); a gap at
  weak coupling asks for of the size `β` of them, and that is open.
- **The gluons' defect has a place on the amplituhedron's cell.** Two charges and the pair they exchange are a point of
  `Gr(2, 4)`, at `x` between 0 and 1. In the amplituhedron's theory the sum over what goes round is `(x + (1 − x))⁴ = 1`;
  gluons alone fall short by `4 − 2x(1 − x)`, the defect less the screening, at least eight to one at every point
  (`defect_wins`) and zero on the boundary (`defect_zero_iff`). Its integral is `11/3`, and the lattice's slope is that
  times `C/8π²` (`slope_from_cell`). That this sum is the one-loop running is physics, not Lean. The defect is
  the chance that four copies of the exchange do not agree, glued cells add theirs in the exponent, also when
  the lattice's rule binds them at every link (`shared_in_four_dims`), and
  the defect in the gap criterion is the same chance for two copies of a box (`box_copies`).
- **The curvature of SU(2) takes a fixed bite out of the coupling each time the lattice is unfolded, and light has
  none.** Under Migdal and Kadanoff's step the coupling `K` goes to at most `K − K/(4(K + 2))`, a quarter of a unit at
  weak coupling (`peak_step_sharp`), so from `β ≥ 1` at most `4β + 8 log β + 36` steps reach the region where the gap is
  proved (`steps_sharp`); the bound had been exponential in `β`, and the laboratory's count is `4β − 1`. On a flat line the same step gives the coupling back exactly (`light_stays`). The step is exact in
  two dimensions and an approximation in four, and its comparison with the true lattice at weak coupling is open.
- **Light may be turned by any angle, the gluons of SU(2) only by a half turn.** Turn a sheet of links across OpenAI's
  lattice by one element of the gauge group. For U(1) the energy of every field stays the same at any angle
  (`light_free`); for SU(2) only for `1` and `−1` (`su2_free_iff`), and at an angle `θ` between there is a field of energy
  zero on which it costs `2 sin² θ` for each link of the sheet (`su2_angle_cost`). For any closed group a turn is free
  exactly when it commutes with the group (`free_iff`). This is a difference between light and gluons, not a gap.
- **Colour carried on the fine links is lost after a length of about `β`, along one line or averaged over many.** In
  Wilson's SU(2) state on the four-dimensional lattice, at every coupling and every size, a loop with a straight stretch
  of `n` links has `⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ`, and so has every average of such loops (`straight_loop`,
  `mixed_loops`). So the floors proved for the twist above add up, over all doublings, to at most about
  `(2/9) log₂ β` (`thin_floors`). Past that the links have to be averaged and made rotations again at each scale. The gap at weak
  coupling stays open.
- **At every electric coupling there is a gap, if the magnetic one is small.** Give the plaquettes between time slices
  and those inside a slice two couplings, `β` and `s`. For every SU(N) and every `β ≥ 0` the four-dimensional step has
  the ratio `1 − e^{−4β}/2` at every side whenever `512 s ≤ e^{−4β}` (`wilsonSplit_hasRatio`). Wilson's theory is
  `s = β`. Along the path from one to the other the gap survives if no state at the threshold has magnetic energy below
  the vacuum's by more than a set margin (`uniformGap_of_magnetic`). That inequality is open (`MagneticBound`).
- **In two dimensions the flux sector of the torus is the torus at four times the area.** For SU(2) on a torus of area
  `t`, half the difference with and without one unit of 't Hooft flux is `e^{−3t}` times the partition function at area
  `4t` (`torus_flux_eq`); in the sum `Σ e^{−n²t}` the even `n` are the half-integer spins. So the vortex deficit is
  `heatTrace(4t)/heatTrace(t)`, between `e^{−3t}/Z(t)` and `e^{−3t}/(1 + e^{−3t})` at every area, the rate 3 being the
  first Casimir (`torus_deficit_eq`, `le_torus_deficit`, `torus_deficit_le_half`), and the flux sector's area transform
  is `4^{−s} Γ(s) ζ(2s)` (`mellin_flux`). The lattice's own area law has this rate in the continuum limit and a
  prefactor that grows without bound (`tendsto_stiffness`, `lattice_bound_large`), so in the limit the continuum bound
  replaces it. On the 4D box the defect is at least twice the flux weight times the no-flux weight
  (`two_fluxFrac_le_boxDefect`, `boxDefect_bracket`). At a supersingular prime the CM unit and Frobenius, `ι² = −1`,
  `π² = −p`, `πι = −ιπ`, give a centre-vortex pair in SU(2) (`su2_pair_of_anticomm`, `frobenius_vortex`; the statement
  asserts the relations, not that `π` is Frobenius). The cost of a twist splits exactly over the scales of a block
  flow, each scale's drop bounded below by any trial function (`cost_split`, `trial_le_drop`). At the first scale, one
  link, the drop is computed. Two plaquettes glued along a link lose, when the link is integrated, between `2m²` and
  `6m − 4m²` of the twist's variance, `m` the mean plaquette, so for SU(2) the drop tends to `2` as `β → ∞`; for U(1)
  it is at most `64/β` (`two_mul_sq_le_gluedDrop`, `gluedDrop_le`, `tendsto_gluedDrop`). Each doubling of a row of
  plaquettes loses at least `2 · 4ⁿ · m^(2ⁿ⁺¹)` (`rowDrop_ge`), and the `2(d − 1)` plaquettes on one link of a
  `d`-dimensional lattice lose `2/(d − 1)` in the limit, `2/3` in four dimensions and at least `1/2` there from
  `β = 3`, against `0` for U(1) in every dimension (`tendsto_starDrop_dim`, `tendsto_linkDrop4`, `half_le_linkDrop4`).
  Integrating the shared link conjugates one plaquette by the other, so the trial function vanishes when the plaquettes
  commute: the drop is what a non-abelian group keeps at weak coupling, and U(1), whose four-dimensional theory has
  massless photons, cannot. With every plaquette of the four-dimensional lattice in the weight the drop at one link is
  still at least `m³/(36 + 27m + 6m/β)`, where now `m ≥ 1 − 8/√β` on every lattice, so it is at least `1/400` for
  `β ≥ 256` on every side `L ≥ 2`: a floor that depends neither on the size of the lattice nor on how weak the coupling
  is (`linkDrop_ge`, `meanPlaquette_ge`, `linkDrop_pos_uniform`). The block is where the twist has to be chosen.
  Written in one fixed colour, as ym_gap's `unitTwist` is, a twist averages to zero on every plaquette whose corner is
  off the coarse lattice, because the frame there can be turned unseen, so the doubling from `2ᵏ` to `2ᵏ⁺¹` drops it by
  at most `(βA)²/16ᵏ` for a fixed total twist `A`, on every lattice (`condExp_plaquette_zero`, `flat_drop_unit_flux`):
  for that twist `ShellDropAt` is the wrong question. A coarse plaquette is seen with nothing lost (`carried_seen`), so
  the open input is a drop at every scale for a twist carried to the coarse lattice or put on the walls of the block.
  For any current and coupling, what one step removes is at least the square of the turned current still seen, over
  `6β` (`drop_ge_square`, Bogoliubov's inequality conditional on what is seen), and at one link that gives
  `m²/(18 + 6/β)`, at least `1/73` from `β = 256` (`linkDrop_ge_sq`, `linkDrop_uniform`); at larger spacings a move of
  many links needs the colour frames of its sites to agree, which in a gauge field they do not. Along one line they
  agree exactly: a column of `n` links turned in one colour costs `4n + 2` plaquettes, not `6n`, and its drop is at
  least `m²n²/((4n + 2)(2n + 1 + 1/β))`, rising toward `m²/8` (`col_cost`, `columnDrop_ge`), and since links that share
  no plaquette add their drops exactly, every second link counts and the column's floor grows without bound,
  `⌈n/2⌉ m²/(18 + 6/β)` (`drops_add`, `columnDrop_grows`); in a sheet or a cube the frames disagree by the flux around
  loops (`many_links`, `quad_form`), so the obstruction to a drop at every scale is the field strength itself, small at
  weak coupling (computed, about `1.6/β` per plane; not proved). The mass gap is not proved.
- **Both open targets stop at one wall: the coupling has to run with the scale.** For Yang–Mills a box that meets the
  one-box criterion has a side above `(β/(80(2 log β + 58)))^{1/4}` for SU(2), so no fixed box serves weak coupling
  (`side_ge_two`, `fixed_box_fails`). For the quantised metric a limit field forces the gap of the lattice to close
  like `1/n` (`gap_closes`), and with the fluctuations suppressed the limit stands still (`still_weak`). For insertions
  of bounded slope this is a window: the renormalisation has to tend to zero, so the unrenormalised lattice is
  excluded, and it cannot fall faster than `1/n²` (`core_Z_zero`, `no_core_one`, `core_window`). A field with light
  cones needs heat that is not bounded in the number of points, because a bound would make every state made by
  insertions the same state: a universe with nothing in it (`heat_unbounded_of_field`,
  `collapse_of_uniformEnergy`). A gap uniform
  in lattice units and a continuum limit with something in it exclude each other at a fixed coupling, for the circle
  of tables and for the Yang–Mills lattice alike (`ym_uniformTime_trivial`). In the picture's words: the rapidity of
  the step has to depend on the scale.
- **What the running has to be, on both sides.** For the quantised metric it runs to zero, at every time. If the
  lattices have limit fields, and the insertions are as steep as the window allows, then the gap of the evolution is
  bounded in the number of points, and the coupling factor `Z → 0` follows from the rest of the statement instead of
  being asked for (`gap_le_scale`, `rate_gap_bounded`, `Z_zero_normalised`, `renWindow_iff_of_limits`). That
  normalisation has a price: put on an observable that stays above a positive constant, with nothing subtracted, it
  leaves no limit field (`not_hasFields_scaled`), so the part of the field that is constant round the circle has to be
  treated apart from the waves. These are necessary conditions, and no limit field is known. For Yang–Mills the
  blocking and the running nearly cancel, and the difference matters. Along a family that runs as OpenAI's does,
  `a · 2^{32β/C}` tends to infinity, `C` the Casimir of the adjoint (`blocked_length_unbounded`). By a hand expansion
  of the block step, not in Lean, `32β/C` is the number of doublings down to strong coupling, `1.03` times what
  asymptotic freedom allows. So a comparison that loses a bounded amount over all its doublings gives a gap at each
  coupling and still not the gap of the continuum.
- **Root II with the circle's average treated apart.** `RootIISplit` is that statement, written out: fields of bounded
  slope against any test function carry the average and the classical limit, and steeper fields, up to `C/√(ħZ)`, are
  tested only against functions of mean zero round the circle, so a constant test function never meets them
  (`not_adm_constTest`). It is not known to be satisfiable. It still forces `Z → 0` and a gap of the evolution bounded
  in the number of points (`split_Z_zero`, `split_root_gap_bound`), and it moves the difficulty to one quantity: the
  fields of bounded slope can follow a solution that moves only if the heat of the made states grows at least like
  `1/(ħZ)`; with less heat there are no data, whatever the steeper fields do (`split_no_small_heat`). So what binds
  Root II is the size of the heat on the lattice. Two choices of the statement are settled. Tying the steep fields to
  the plain ones by exactly `1/√Z` leaves no data at all, with no hypothesis: once the waves are normalised to have a
  limit, the plain field has no waves left to follow a classical wave round the circle (`not_rootIISplitTied`); so the
  steep fields have to be a family of their own. The heat floor holds in the forms the argument allows, at one of
  finitely many small `ħ` for all large `n` (`split_heat_floor`), and from above the heat is at most of the size
  `(n + 1)²` (`split_heat_square`). From the thermal side, below a fixed temperature the thermal states fall onto the
  lowest state exponentially in the number of points, and at a fixed inverse temperature the points' entropy wins and
  the lowest state is lost (`thermal_collapse`, `thermal_weight_tendsto_one`). Where the heat sits is now partly known.
  On the free linear lattice it is of the size `log n` and lies in waves shorter than any fixed wave; at `ħZ` of the
  size `1/log n` the heat floor holds, and still a field smeared with bounded weights neither moves nor fluctuates
  (`heat_short`, `log_point`, `long_dead`). Over the time `t` the expansion pumps no wave by more than the Wick
  distance `t/2` of the Hecke step at `Q = e^t`: `1 + 2·occ ≤ cosh t`, the least bound with no frequency in it, and the
  survival amplitude is at least `2√Q/(Q + 1)` (`pump_le_cosh`, `occ_isLUB`, `survival_ge_wick`; identities of
  hyperbolic functions on top of two facts about the mode, no Hecke operator acts on a mode). On the interacting
  lattice an insertion adds no classical energy to states whose classical energy is bounded (`split_insertion_free`),
  both signs of a kick cost the lowest state the same (`enN_kick_sign`), the evolution alone gives at most the drop of
  the lowest energy (`heat_ceiling`), and an insertion stands still when the gradient of the made states along it
  vanishes, with no energy in the hypothesis (`comm_exact`, `still_of_dirQuiet`, `core_dir_moves`). Together they leave
  the evolution between the insertions as the place a moving field's energy would have to come from: a reading, not a
  theorem, and no input of Root II is discharged. At a prime `p` one touch, the time `log p`, flips no wave more than
  `(p − 1)²/(4p)`, the boost of the vacuum's Hecke value `p + 1`, which bounds the boost of every wave; Ramanujan's
  bound is that every wave's boost is at most zero (`touch_heat`; that clause is the definition rewritten). The mode
  over the time `t` is one of Penrose's benches in `SL(2, ℝ)`: its flips are its distance from a rotation and lie
  between the boost of its trace and the vacuum's boost (`occ_eq_zero_iff_rotation`, `bench_chain`). On the lowest
  state the energy of a kick and the speed it gives an insertion are exact, and an insertion on the table moves at
  every number of points (`enN_kick_eq`, `kick_speed_heat`, `kick_moves`); nothing there is uniform in `n`, and the
  open input it exposes is a lower bound, uniform in `n` and as `Z → 0`, of the mean square gradient of an observable
  in the lowest state. The amplitude work's wavefunction bounds the made states: for a state with weights `P_k` on the
  levels, `Σ P_k/(h_k + X)` lies between the one-site wavefunctions `1/(X + heat)` and `1/X`, and the edge of a
  two-site wavefunction is a mode in imaginary time whose energy is its frequency (`psi_le_madeAmp`, `madeAmp_le`,
  `integral_two_site`): the heat stands where the recursion adds an edge's energy to a site.
- **The flip is the energy.** On the lattice of the quantised metric the energy above the lowest state, the heat, is
  the sum over the levels of their height times the probability of having flipped into them, and it changes at the
  rate `−2(⟨V⟩ − ⟨V⟩_lowest)` times the coupling: a first law, with the lowest state's share as work
  (`gowdy_first_law`). A state in the lowest level has flipped within every later interval (`flips_at_once`). The
  circle of tables has a transfer operator in the space direction at every coupling, so its partition function on `N`
  tables is the trace of an `N`-th power (`spaceSpectral`). The energy is the metric: the lattice's mean `λ` obeys the
  law of the classical `λ` in expectation, and in the direction in which the torus of symmetry grows the circle grows
  at the rate `(energy density − 1)/2` (`lattice_lambda_law`, `circle_expands`). Energy on the quantised lattice
  moves no faster than light in the metric, by one identity of the table, `|∇ d²| = 2d`: the weighted energy of the
  uncut lattice grows by at most the factor of the classical wave map (`eikonal`, `gowdy_energy_le`).
- **Heat, entropy, the gap and the area law are one inequality.** On the lattice, for every number of points and
  every state, the entropy of the flips is at most the heat over the temperature plus the logarithm of the partition
  function, and that partition function is the one the gap is read from (`flipEntropy_le`, `thermZ_eq`). Equality holds
  exactly in the thermal states (`flipEntropy_eq_iff`), where `dQ = T dS` plus the work of the running coupling
  (`gowdy_thermal_first_law'`); the hole's `βM − I = A/4G` has the form of that equality for the anti-de Sitter hole
  (`hole_pair`). What the two share is the Legendre relation, and the bodies are proved not to be the same one
  (`hole_not_thermal`). The temperature is the Euclidean time of the box. Refining the lattice does not make more flips, it makes each one cost more: on the free
  lattice the number of flips, their entropy and the probability that nothing has flipped are bounded for every number
  of points, and the heat grows like `log n` (`flips_not_heat`). There the flip of a mode is Bogoliubov's number, its
  heat is its frequency times that number, and `dQ = Σ T dS + Σ B dW` holds at every time (`modes_first_law`). At a
  temperature the lattice's heat and entropy are bounded for every number of points, with the densities `(π/6)T²` and
  `(π/3)T` over the speed on a long circle (`thermal_uniform`, `thermal_density`). So three energies of one lattice behave
  differently as it is refined: the zero-point energy grows like `n`, the heat of the evolved lowest state like
  `log n`, the thermal heat not at all. The rate of the flips is the surface gravity by a theorem: the height of the
  hole's shape, a point of the table, goes like `e^{κ₊ r*}` in the tortoise coordinate, and `κ₊` is the only rate for
  which that holds (`flip_rate_outer`, `tortoise_rate_is_gravity`).
- **Mass is the turning of the charged part round the Higgs value.** For SU(2) with a Higgs value at the angle `a` of
  the torus, the part of the field along the Higgs direction, the light, is unchanged, and the part across it, the
  `W`, turns by `2a` and has squared mass `4 sin² a` (`ad_cartan`, `massSq_eq`). The `W` is massless exactly at the
  centre `±1`, and the Higgs value has a vortex partner exactly where the mass is greatest (`massless_iff_central`,
  `vortex_iff_heaviest`).
- **No mass escapes to the cusp.** Soundararajan's theorem is proved for the odd Hecke waves of the table: the mass of a
  wave above height `Y` is at most `2³² Y^{−1/4}` of its mass, from a bound on the partial sums of `|b(n)|²` for any
  sequence with Hecke's recursion (`mass_ratio`, `cusp_le`, `noEscape`); three independent checks confirmed it. No bound
  on the size of the coefficients is used, so it does not wait for Ramanujan's conjecture. The rate is weaker than the
  published `(1 + log Y)/√Y` and says nothing below `Y = 2¹²⁸`; the limit is what is needed. With it the classical limit of the waves
  follows from Lindenstrauss's theorem as published, and from nothing else (`limitsAreArea_of_vague`,
  `que_of_limitsAreArea`); that statement is equivalent, with nothing assumed, to quantum unique ergodicity and to the
  bare existence of the limits (`limitsAreArea_equivalents`). The arithmetic half of no escape also holds, with one
  constant, for every eigenform of Eichler's link at every spin (`link_mass_ratio`).
- **The limit of the lattices of the whole metric exists.** For the quantised Gowdy metric, the evolution of the
  lattice with a time-dependent coupling is unique and commutes with the translations of the circle (`flow_unique`,
  `flow_translation`). Under one uniform bound, along every sequence of lattices a subsequence of all the correlations
  converges to a field on one Hilbert space with a continuous group of all rotations of the circle (`exists_isLimit`).
  At every number of points the lowest state is not followed by the evolution (`lowest_not_followed`), and the time
  after which the points decouple cannot be uniform in their number for states (`no_uniform_time`).
- **The states of the tower are classified: one, two and twenty-four.** Every even unimodular lattice of rank 8 is
  `E8`; of rank 16 it is `E8 ⊕ E8` or `D16⁺`; of rank 24 it is exactly one of 24 lattices, over `ℚ` and over `ℝ`
  (`mordellRank8`, `wittRank16`, `RH.NiemeierClasses.niemeier`, `niemeierR`). The proofs have a theta half and a root
  half. The theta series with a harmonic weight is a cusp form of a weight in which there is none, so the roots are a
  spherical design and every root sees the same number of roots (`design_of_goodLat`, `roots_eq_of_root`). Then the
  roots are classified by their diagrams, and for that the tree proves that the connected positive definite
  simply-laced diagrams are `A_k`, `D_k`, `E₆`, `E₇`, `E₈`, for every number of nodes
  (`RH.WittRoots.classifyConnected`). These are the states the step acts on, a 1 × 1, a 2 × 2 and a 24 × 24 matrix at
  each prime, and at ranks 8 and 16 the tables are the genera of the actual lattices with every clause a theorem
  (`isGenusOfLattices_rank8`, `RH.PlaneJoins.isGenusOfLattices_rank16`).
- **At rank 16 the gap is 691 times a count, and so is the mass.** From Kneser's count and reciprocity alone, at every
  prime the walk between `E8 ⊕ E8` and `D16⁺` has the constants as its only vacuum and the spectrum `{0, 691 t(p)}`,
  `t(p)` a count of neighbours (`massGap16_of_ward`). Reciprocity is proved by double counting, with no group order
  computed (`recip_lattices`, `aut_ratio`). Siegel's mass formula holds for the actual lattices with no analysis:
  `1/|Aut(E8 ⊕ E8)| + 1/|Aut(D16⁺)| = 691/277667181515243520000` (`mass_formula_rank16_value`). The one input left at
  rank 16, `CountCL`, is exactly the statement that this gap is `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`, and under it
  Ramanujan's `τ(p)` is read off one count of lattices (`countCL_iff_gap`, `tau_of_count`). At `p = 3` the count is
  made from the lattices themselves: `E8 ⊕ E8` has 4147200 neighbours in the class of `D16⁺`, which is what Chenevier
  and Lannes's formula `405 (1 + 3 + 9 + 27)(1 + 3¹¹ − τ(3))/691` gives (`genusNbr_three`).
- **At rank 24 Leech is the one state with no roots, and it is the densest.** From Leech a step at 2 leaves to the Golay
  lattice in 8292375 ways, and the Golay lattice returns in `2²⁴/2¹² = 4096` ways, one for each pattern of signs modulo
  the Golay code; Kneser's reciprocity `8292375 |Aut N(A₁²⁴)| = 4096 |Co₀|` has both counts from the lattices
  (`leech_row_golay`, `nbrS_eq_iff`, `isoNbrs_ncard`, `reciprocity_lattices`). Of the 24 lattices, the lattice packing
  reaches the optimal density exactly for the rootless one; a lattice with roots is at most `2⁻¹²` of it
  (`niemeier_optimal_iff`, `density_lt_of_rooted`). OpenAI's linear-programming bound is exact in dimensions 8 and 24,
  attained by the magic functions of Math Inc's proofs (`linearProgram_eight`, `linearProgram_twentyFour`). The kissing
  number in dimension 8 is at most 240 by Delsarte's polynomial run on the tree's own counting step
  (`kissingNumber_eight_le`), and the 240 roots of `E8` are a spherical design of strength exactly 7
  (`e8_isDesign_iff`).
- **Hecke's theorem at every rank.** For every even unimodular lattice of every rank, the rank is `8k` and the theta
  series is a modular form of weight `4k` whose coefficients count the vectors (`hecke_every_rank`). It is a polynomial
  in `E₄` and `Δ`, with no `E₆` (`theta_polynomial`). The counts in the first `n/24` shells decide every count, so two
  lattices of one rank with those shells empty have one theta series (`theta_extremal`). At rank 32 every lattice with
  no roots has the theta series of the Barnes–Wall lattice and exactly 146880 vectors of norm 4
  (`RH.ThetaEveryRank.rootless32`). The plane forgets all of this: a rootless lattice of rank 32 and its code lattice
  have theta series that differ by `64 E₄Δ`, and are one lattice once the plane is added (`plane_forgets_theta32`).
- **The SU(3) torus is an Eisenstein series at a point with complex multiplication.** The area transform of SU(3)
  Yang–Mills on a torus is the Eisenstein series at `ρ = e^{iπ/3}` less its edge,
  `(2π√3)^s/3 · E*(ρ, s) − Γ(s) 3^s ζ(2s)` (`su3Torus_eq_eisStar`), and every zero of `E*(ρ, ·)` other than `0` and `1`
  is on the line `Re s = ½` (`eisStar_rho_zero_re`). The corner `j = 0` of the cosmological billiard is supersingular
  at a prime `ℓ` exactly when `ℓ` is inert in `ℚ(ζ₃)`, the field of that torus (`flux_supersingular_iff_inertiaDegIn`).
- **Eichler's link at every weight: the sums of the gauge group over the lattice are a Hecke algebra.** Take the `n`-th
  symmetric power of a quaternion as a 2 × 2 matrix (the spin-`n/2` representation of SU(2), at every norm) and sum it
  over the Hurwitz quaternions of norm `m`. These matrices multiply as Hecke operators of weight `n + 2`:
  `T(m)T(m′) = T(mm′)` for coprime `m, m′`, and `T(p)T(p^{k+1}) = T(p^{k+2}) + p^{n+1}T(p^k)` at every odd prime; they
  all commute and are self-adjoint (`T_mul_coprime`, `T_prime_pow`, `T_comm`, `commute_TU`). Every matrix entry, as a
  series in `m`, is a cusp form of weight `n + 2` on `Γ₀(2)` (`eichler_matrixCoeff`, `eichler_theta`), by one Poisson
  summation with a weight `ℓ_a(x)ⁿ`, `a` isotropic, in any dimension (`fourier_isoKer`, `iso_transform_S`). Their traces
  are 24 times the sums of the coefficients of Hecke eigenforms, for every `n` and `m` (`eichler_link`). The spins the
  lattice cannot see are exactly the odd `n` and `n = 2, 4, 10`: there the 24 units fix no vector, and every sum is zero
  at every norm (`finrank_range_P`, `B_eq_zero`). The characters of the gauge group on the half-steps of the lattice are
  modular forms.
- **A right triangle of area `n`.** Every squarefree `n ≡ 5, 6` or `7 mod 8` is the area of a right triangle with
  rational sides, with no hypothesis (`RH.CongruentNumber.isCongruent_of_mod_eight`). The proof is the dictionary run
  forwards. The curve `y² = x³ − n²x` is the twist of `y² = x³ − x`, or of `y² = x³ − 4x`, by a quadratic character,
  and the twist multiplies the sign of the functional equation by `χ(−N)` (`twistF_fricke`, `isCompletion_of_cusp`,
  `twistAtlas_poly`). The sign is `(−1)` to the rank (`sign_eq_neg_one_pow_rank`). In those three classes the sign is
  `−1`, so the rank is odd and there is a point of infinite order (`exists_infinite_order_of_sign`), and that point is
  the triangle. The signs of the base curves are fixed by descent: Fermat's proof that 1 is not such an area, and the
  same for 2, 3 and 10 (`not_isCongruent_one`, `not_isCongruent_two`, `not_isCongruent_three`,
  `not_isCongruent_ten`). In the classes `1, 2, 3 mod 8` the sign is `+1` and descent decides: no prime `p ≡ 3 mod 8`
  is such an area (`not_isCongruent_prime`). In the dictionary's words the sign is the parity of the wave under the
  exchange of the two horizons: the triangle exists because the wave of its curve is odd under that exchange.
- **The congruent number problem is a genus with two classes.** A positive integer `n` is the area of such a triangle
  exactly when `L(y² = x³ − n²x, 1) = 0`, with no hypothesis (`isCongruent_iff_curveL_eq_zero`). Tunnell's criterion
  replaces the `L`-value by a count: for odd squarefree `n`, that `x² + 2y² + 8z² = n` has exactly twice as many
  solutions as `x² + 2y² + 32z² = n`, and a like count for even `n`. It is a theorem here for every squarefree
  `n ≡ 5, 6, 7 mod 8`, where both sides are true, and at every prime `p ≡ 3 mod 8`, where both are false
  (`isCongruent_iff_tunnellCondition_of_mod_eight`, `isCongruent_iff_tunnellCondition_of_prime`), and for all
  squarefree `n` it is equivalent to one open statement, the vanishing half of Tunnell's formula, which is needed only
  in the classes `1, 2, 3` (`tunnellVanishing_iff`, `tunnellVanishing_iff_classes`). Tunnell's coefficient is half the
  difference between the counts of two lattices of rank 3 (`two_mul_coeff_tunnellSeries_genus`), and by a computation
  in Sage those two are the whole genus. The step on such a lattice is Kneser's: summed over the neighbours at an odd
  prime `p` that does not divide the form, the counts are `r(p²n) + χ(−abc·n) r(n) + p·r(n/p²)`, Eichler's relation,
  which is Hecke's operator at half-integral weight (`sum_nbrCount`, each neighbour counted `p − 1` times). So the
  arithmetic is in the difference between two classes of one genus, as `691 t(p)` is at rank 16 between `E8 ⊕ E8` and
  `D16⁺`. One theorem serves both genera with two classes: whenever the two rows of neighbour counts have one sum, the
  difference of the classes is an eigenvector of the step, with eigenvalue the row sum less the two cross counts
  (`two_class_eigen`). At rank 16 that eigenvalue is `N − 691 t(p)` at every prime (`rank16_difference`). At rank 3 the
  difference is twice Tunnell's form, and it is an eigenvector of `T(9)` with eigenvalue `0 = a₃` of `y² = x³ − x`,
  with nothing assumed (`tunnell_eigen_three`: the four 3-neighbours of each class found and certified); at every other
  odd prime it is one finite check of the neighbours (`tunnell_difference`, `TunnellNeighbours`). Certificates for
  every odd prime up to 17 give `GenusHeckeEigen` there with nothing assumed (`genusHeckeEigen_le_seventeen`). Not
  proved: the primes above 17, and the formula for the `L`-value (`GenusRatioFormula`), from which the full criterion
  follows (`isCongruent_iff_tunnellCondition_of_genusRatio`). The curves' Frobenius sits on the first rung of the code
  tower: over every finite field of odd order `q ≡ 1 mod 4` the trace of `y² = x³ − d²x` is `2 Re π` for a Gaussian
  integer `π` of norm `q`, a vector of `ℤ²`, so `1 − aX + qX² = (1 − πX)(1 − π̄X)` (`exists_gaussian_frobenius`,
  `frobenius_in_rung_one`); for `q ≡ 3 mod 4` it is `0`. Eight divides the number of points, and that fixes which leg
  of `q = A² + B²` the trace is and with which sign (`eight_dvd_card`, `frobenius_pinned`): at `p = 13` it is 6
  (`trace_thirteen`). Put on the `SU(2)` torus as a turn, the Frobenius has the Higgs mass `4 − a²/q = 4B²/q`, which is
  `0` or at least `16/q`; at a prime it is never `0`, at 13 it is the floor `16/13`, and for `q ≡ 3 mod 4` the turn is
  the vortex, of mass 4 (`frob_mass_eq_sq`, `frob_mass_dichotomy`, `frob_mass_thirteen`, `frob_vortex`).
- **abc over every number field, and two routes to it.** For every `ε > 0` and every degree `d` there is one `A` with
  `ht x ≤ (1 + ε) · logarithmicRadical x + A (1 + log |disc F|)` for every `x ≠ 0, 1` in every number field `F` of
  degree `d` (`RH.AlpogeP05Bridge.uniformImpl`). That is Alpöge's proof, his project 05, all 2,254 of its modules
  compiled here; its statement is the tree's own `UniformImpl` by unfolding. It gives his Hall–Lang bound
  (`logMaxCondition_2`), and so the integral points lose their last hypothesis: one `C` bounds the integral points of
  every scaling-minimal `y² = x³ + Ax + B` by `C^{1 + rank}`, and with OpenAI's rank statement by `C^{1 + r}`, `r` the
  order of `L(E, s)` at `s = 1` (`RH.FourRows.integralPoints_le_of_abc`,
  `RH.InputJoins.MordellWeilInput.integralPoints_le_order_bsd`). OpenAI's proof gives a second route, from its finite
  obstruction through its one-target criterion: abc over every number field follows from one named construction,
  `NFProbes` (`uniformImpl_of_probes`), which is OpenAI's own at `ℚ`, where the chain closes (`rat_probes`,
  `relativeAbc_rat`). At an imaginary quadratic field the construction is rebuilt over the field's integers with the
  discriminant to the power 201 (`NFProbesOnePlace 201`); its seven steps compile (`exists_triple_small`,
  `exists_frame`, `exists_replacement`, `frame_fits`) and assemble (`probesOnePlace_201`), so OpenAI's method alone
  gives abc over every imaginary quadratic field, with `(1 + log |disc F|)^201`
  (`RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`), and over every field with one infinite place
  (`relativeAbc_onePlace_201`): a second proof there, independent of Alpöge's. The power is set by one size fact: an
  integer `β` of the field outside `ℤ` has `|disc F| + Tr(β)² ≤ 4 N(β)`, so it is never smaller than `√|disc F|/2`
  (`abs_discr_add_trace_sq_le`). Alpöge's proof is linear in `log |disc F|` at every degree; OpenAI's forms, by an
  argument on paper, need a power above 200.
- **Over the rationals every prime is its own clock, and the angles are independent of the circle.** Over a finite
  field every norm is a power of one `q`; over `ℚ` no finite set of lengths carries the logarithms of the primes
  (`no_finite_frobenius`), and `iπ` with the logarithms of the primes is linearly independent over `ℚ`
  (`pi_I_log_primes_linearIndependent`). The rapidity of the rung of a prime is `½ log p` (`touch_prime`), and at the
  golden rung it is the regulator of `ℚ(√5)` (`golden_touch_eq_regulator`). The Hecke angles at distinct primes are
  linearly independent over `ℚ` together with `π`, whenever Ramanujan's bound holds and `p^m ∤ t²` at each
  (`heckeAngles_linearIndependent`, and for `Δ`, `deltaAngles_linearIndependent_of`): the boosts of different primes
  and the rotations inside them share no period.
- **The two sets of proofs count one thing.** On `ℚ(ζ_N)`, OpenAI's weight of the primes whose Frobenius is a given
  element is Alpöge's sum over the Dirichlet characters (`primeWeight_eq_charSums`, `gm_cyc_eq`). A divisibility
  `p^m ∣ Z` of Alpöge's proof is a drop of `m log p` in OpenAI's price of `Z`, at one site and at many
  (`price_drop`, `manySite_drop`), and the code chain from one bit to the Hamming code is a pure tensor in that price
  geometry (`code_eq_tpow`). A bound on power sums with any constant puts every eigenvalue in the disc, the pole
  argument, one statement in the function-field and number-field coordinates (`pole_argument`,
  `pole_argument_exponent`).
- **At rank 32 the doubling and Frobenius split.** Construction A of the Reed–Muller code `RM(2, 5)` and of the
  quadratic-residue code on the 32 points of the projective line over `𝔽₃₁` are even unimodular lattices of rank 32
  with one theta function, and they are not isometric; the codes differ under every permutation of coordinates
  (`rank32_lattices_not_isometric`, `rank32_codes_differ`).
- **The operator side: Berry and Keating's `H = ½(xp + px)`.** `H` generates the dilation flow, the Mellin transform
  diagonalises it with the multiplier `e^{x(½ − s)}`, and that multiplier is unitary for every `x` exactly on the line
  `Re s = ½` (`hasDerivAt_dilate`, `mellin_dilate`, `eigen_unitary_iff`). If a self-adjoint operator, bounded or not,
  has every zero as an eigenvalue in that normalisation, the Riemann hypothesis follows
  (`riemannHypothesis_of_berryKeating`). The quadratic form of Heisenberg's `ln|x| + ln|p|` on the Gaussian ground
  state is the archimedean kernel of Weil's form averaged over the state's spectrum, and the overlap of the state with
  its dilate by `x`, which is `1/√cosh x`, is the cosine transform of `|𝓜ξ(½ + it)|²` (`heis_xi`, `throat_spectral`).
  Under the flip `u ↦ 1/u` the periodised state returns to itself up to the photon, `1/(2u) − ½` (`packet_flip`).
  Hardy's theorem, that infinitely many zeros lie on the line, is proved through Pólya's kernel
  (`RH.Hardy.hardy_zeta`).
- **The zeros of `ζ` as eigenvalues, and Hilbert–Pólya as the question of simple zeros.** Laugesen's scalar operator
  (arXiv:2612.37040) is momentum dressed by Pólya's kernel, `T = Φ ∘ (−i d/dt) ∘ Φ⁻¹`; on the hyperplane `∫ w = 0` it
  has an eigenfunction at `z` exactly when `Ξ(z) = 0`, by Riemann's Fourier formula, and with the tree's Riemann
  hypothesis every eigenvalue is real (`RH.ZetaDirac.exists_eigenfunction_iff`, `spectrum_real`). A Jordan chain exists
  at a zero exactly when `Ξ′` vanishes there, and `Ξ′ = ρ(ρ − 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`, so a Jordan block is
  `ζ′(ρ) = 0` (`exists_chain_iff`, `deriv_xiLine_zOf`, `simple_iff_no_chain`). Any Hermitian form, positive or
  indefinite, that makes `T` symmetric with no neutral eigenvector forces every zero real and simple
  (`real_and_simple`, `hilbertPolya`), so for this operator the Hilbert–Pólya question is the arithmetic one of
  `ζ′(ρ) ≠ 0`; with the count of distinct zeros on the line, at least a third of the zeros in each window are
  eigenvalues with no Jordan chain (`third_chainFree`). Laugesen's Dirac operator is self-adjoint for the indefinite
  form `[Y, Z]_J = ⟪J Y, Z⟫`, `J Y(x) = (v(−x), u(−x))`, and his eigenfunction `u = √F e^{iλx}`,
  `v = (i/u) ∫_{−∞}^x u²` has `[Y_λ, Y_λ]_J = −Ξ′(λ)` at every real zero (`krein_eq`; one integration by parts,
  `integral_WD`). On the tree's Riemann hypothesis that is `−ρ(ρ − 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`, zero exactly at a
  multiple zero (`krein_at_zero`, `krein_eq_zero_iff`): the Krein norm of the eigenfunction, the integral that decides
  a Jordan chain, and the order of the zero are one number, so his own form is of the kind `real_and_simple` needs
  exactly when the zeros are simple. His selection of eigenvalues by square integrability is a theorem: the log-concavity
  of Pólya's kernel (`phi_logConcave`) gives `∫_x^∞ F ≤ F(x)/(2κ)`, so `|W| ≲ F` and `v ∈ L²` at every real zero
  (`tailF_le`, `memLp_vD`, `eigenfunction_memL2`), and for real `λ`, `v_λ ∈ L²` exactly when `Ξ(λ) = 0`
  (`memLp_vD_iff`). On the
  eigenfunctions the form is diagonal: at distinct real zeros the pairing is `(Ξ(c) − conj Ξ(c))/(λ − μ)` with
  `c = (λ + μ)/2`, zero because `Ξ` is real on the line (`kreinPair_eq_zero`, `kreinForm_span`). The diagonal `−Ξ′(γ)`
  is positive at the first zero and changes sign at each next simple zero (`krein_first_pos`, `krein_signs_alternate`),
  so the sign that makes it positive is the parity of the zero count, Bender's `C` for this operator, and `[C Y, Z]_J`
  is a positive metric `∑ |a_γ|² |Ξ′(γ)|` on every finite span of simple zeros (`hpForm_span_pos`): the Hilbert–Pólya
  metric for Laugesen's operator is his own form times the parity of `N`. His eigenfunction solves his equation,
  `−i(u′ + qu) = λu` and `u + i(v′ − qv) = λv` with `q = −F′/(2F)`, `F′` from Hardy's continuation of Pólya's kernel
  (`dirac_first`, `dirac_second`), and `D` is symmetric for that metric on every finite span (`dirac_span`,
  `hpForm_dirac_symm`): on any finite piece of the spectrum where the zeros are simple, Laugesen's operator is a
  Hilbert–Pólya operator. The passage to all zeros at once cannot stay in `L²`: every eigenfunction has
  `∫ |u_γ|² = Ξ(0)` while its weight `|Ξ′(γ)| → 0` along Hardy's zeros (Riemann–Lebesgue for `sΦ(s)`), so no
  `c > 0` has `c ‖Y_γ‖² ≤ B(Y_γ, Y_γ)` (`integral_norm_hD_sq`, `tendsto_deriv_xiLine_atTop`,
  `hpMetric_not_bounded_below`): the Hilbert–Pólya space is a weighted `ℓ²` over the zeros with decaying weights,
  Laugesen's non-normality in his own metric. The weights vanish exponentially, at every rate below `π/4`: Hardy's
  contour shift of Pólya's kernel to the line `Im w = ±y` gives `|Ξ(z)| ≤ C e^{−y|Re z|}` on the strip `|Im z| ≤ ½`,
  and Cauchy's estimate gives `|Ξ′(t)| ≤ C e^{−y|t|}` (`integral_shift`, `norm_xiLine_le`, `norm_deriv_xiLine_le`,
  `krein_weight_le`): the half-width `π/4` of the strip where the kernel is analytic is the rate. Exactly, the weight is
  `|Ξ′(γ)| = (γ² + ¼)/2 · |Γℝ(½ + iγ)| · |ζ′(½ + iγ)|` (`krein_weight_eq`), with `|Γℝ(½ + iγ)| |Γℝ(3/2 + iγ)| = √2/√cosh(πγ)`
  exactly (`norm_Gammaℝ_mul`) and, from Zeta23's Stirling for the digamma function on vertical lines,
  `|Γℝ(½ + iγ)|² = √(2π)/√(cosh(πγ)|γ|/2) · e^{θ}`, `|θ| ≤ 12/γ²` (`logratio`, `log_norm_Gammaℝ_sq`): so the archimedean
  factor is `≈ |γ|^{7/4} e^{−π|γ|/4}`, the rate `π/4` is attained, and normalised by it the metric is `∑ |b_γ|² |ζ′(ρ_γ)|`
  (`hpForm_span_arith`, `hpForm_span_zeta`): only the arithmetic factor is left. The tree has no bound or moment of
  `|ζ′(ρ)|` as such (Zeta23's Theorems B and C are stated, not ported; `mertensSqrt` and `InvZeta` come through a zero-free
  region with no `1/ζ′(ρ)`), so two joins are built from its pieces: on RH at least `(1/3 − 2ε) N(T, 2T)` zeros of each
  window have `ζ′ ≠ 0` and the normalised metric is positive definite on their span (`third_positive_onRH`, from
  `Zeta23.thmA0`), and `|ζ′(½ + iγ)| ≤ K_δ e^{δ|γ|}` for every `δ > 0` (`norm_zeta_deriv_subexp`): the archimedean factor
  carries the whole exponential rate, and nothing exponential is left in the arithmetic weights. Those weights are the
  residues of Mertens' integrand `x^s/(sζ(s))`: `x^ρ/(ρ ζ′(ρ))` at a simple zero and `1/ζ(0) = −2` at `0` (`residue_rho`,
  `residue_zero`), and on every rectangle `−2 < a < 0 < b` OpenAI's residue theorem gives
  `(1/2πi) ∮ x^s/(sζ(s)) ds = ∑_ρ x^ρ/(ρ ζ′(ρ)) − 2` (`rect_explicit`; the full formula for `M(x)` needs Perron's formula for
  `1/ζ` and small horizontal edges, hypotheses named in `explicit_formula_of_limits`). Read backwards through the tree's
  `1/ζ(s) = s ∫₁^∞ M(t) t^{−s−1} dt`, the size of `M` bounds them: `|M(x)| ≤ A√x` makes every zero on the line simple with
  `1/|ρ ζ′(ρ)| ≤ A` (`inv_norm_rho_deriv_le`) and bounds the normalised metric below by `∑ |b_γ|²/(A|ρ_γ|)`
  (`hpForm_lower_of_weakMertens`). So no zero's wave `√x · x^{iγ}/(ρ ζ′(ρ))` is cancelled by the others: `|M(x)| > A√x`
  for arbitrarily large `x` for every `A < 1/|ρ ζ′(ρ)|` (`mertens_omega_of_zero`), and with Hardy's zeros that holds with
  no hypothesis, `M(x)` is not `o(√x)` (`mertens_not_littleO`, `MertensResidue.lean`). The Möbius function is the
  operator's spectral signal: its size at `√x` is the size of the Krein weights. With the Riesz mean the formula itself
  follows. The tree's Perron formula for `M(N)` already converges absolutely (`RH.PrimeErrors.mertens_perron`, the first
  Riesz mean at `N + 1` minus at `N`), so no truncated Perron is needed. On RH every window `[j, j + 1]` holds a height `T`
  with `|1/ζ(σ + iT)| ≤ C_ε T^ε` for `½ ≤ σ ≤ 2` (`inv_zeta_good_heights`, Titchmarsh 14.16): InvZeta's `T^ε` at `½ + δ`,
  carried down the height `T` by Zeta23's partial fraction for `ζ′/ζ` (`zeta_horizontal_exp`), where each zero costs
  `½ log(1 + δ²/(T − γ)²)`, whose integral over `T` is at most `2(2 + π)δ`, so a height of average cost exists. The
  functional equation carries the bound left of the line (`inv_zeta_reflect`, from `|Γ(u + iτ)| ≥ Γ(u)|Γ(½ + iτ)|/√π` by
  Euler's product). On the rectangles `[−½, 2] × [−T, T]` OpenAI's residue theorem gives the residues, and at those
  heights the edges converge. If every zero is simple, for every `N ≥ 1`
  `M(N) = lim_j ∑_{|γ| < T_j} (∫_N^{N+1} x^ρ dx)/(ρ ζ′(ρ)) − 2 + L(N)`, with `L(N)` the integral on `Re s = −½`
  (`mertens_explicit`, in `GoodHeights.lean` and `MertensExplicit.lean`; simplicity, `AllZerosSimple`, is the one
  hypothesis). The sharp cutoff follows too. The truncated Perron formula holds with no hypothesis:
  `|(1/2π) ∫_{−T}^{T} x^s/(s ζ(s)) dt − M(x)| ≤ K/T` on `Re s = b > 1` for non-integer `x > 1`
  (`norm_perronInvZeta_sub_le`). Each term is `|(1/2πi) ∫ y^s/s ds − [y > 1]| ≤ y^b/(πT|log y|)` by two rectangles
  (`perron_one_term`), and `|log(x/n)|` stays away from `0` because `x` is not an integer. The left edge of `x^s/(s ζ(s))`
  at `Re s = −½` converges because `Γ(3/2 + iτ) = (½ + iτ)Γ(½ + iτ)` gains a factor `|t|` (`inv_zeta_left_line_decay`),
  and the good heights kill the horizontal edges. So `explicit_formula_of_limits` closes: if every zero is simple,
  `M(x) = lim_j ∑_{|γ| < T_j} x^ρ/(ρ ζ′(ρ)) − 2 + L(x)` for every non-integer `x > 1` (`mertens_explicit_sharp`,
  `PerronSharp.lean`).
- **The Riemann hypothesis is a Hodge index, and `E8` with the plane is its solved model.** The Riemann hypothesis is
  equivalent to the statement that Weil's form on the windows is a Hodge form: one positive direction, the photon,
  and nothing of positive square orthogonal to it (`rh_iff_weilHodgeIndex`, `pfSpan_iff_hodgeHyp`,
  `rh_iff_nonempty_hodgeRealisation`). So it is one: the index statement and a realisation are theorems
  (`RH.TieOutFill.Connections.Wire.widen_core_iff_weilHodgeIndex`,
  `RH.TieOutFill.HodgeRealisation.rh_iff_nonempty_hodgeRealisation`; each carries the name of the equivalence it was
  read from). From that property alone, for any form and with no geometry, Castelnuovo and
  Severi's inequality and Weil's bound `(N − q − 1)² ≤ 4g²q` for a curve follow (`castelnuovo_severi`, `weil_bound`).
  The solved case is the lattice `U ⊕ E8(−1)` of a rational elliptic surface: it has the Hodge property, its signature
  is `(1, 9)`, and its lattice of sections is `E8` with the height as its form (`lattice_hodgeHyp`,
  `lattice_signature_1_9`, `shioda_e8`). That is the lattice of the step at rank 8, and every neighbour step keeps the
  form (`latB_nbrIso`). The Hecke operator on the windows multiplies the photon by `p + 1`, and the photon of a level
  carries `ζ(s) ζ(s − 1)(1 − q^{1−s})` (`poleMoment_heckeW`, `photon_carries_zeta`).
- **The Hodge index holds on the tree's own torus, with complex multiplication in Frobenius's place.** At the corners
  `ρ` and `i` the Gowdy symmetry torus is a CM elliptic curve: its periods are closed under multiplication
  (`RH.CMTorus.period_mul_rho`). On `E × E` the fibres and the graphs of the periods span `End(E) ⊕ U`, and two graphs
  meet in the torus distance of their periods (`graph_graph_eq_latQ`). The lattice positivity `eisForm_pos` gives the
  real positivity of the degree (`real_nonneg_of_int_nonneg`), so the hypothesis the tree carries for Spec ℤ is a
  theorem there (`hodgeHyp_rho`, `hodgeHyp_i`), and the Weil bound with the graph of a CM element as `Γ` is
  `t² ≤ 4N(φ)` (`trace_sq_le_rho`, `trace_sq_le_i`): multiplication by a period is a Hecke hole that is never
  sub-extremal, and over-extremal exactly when the period is not real (`overExtremal_iff_rho`). An indefinite form
  fails both (`not_hodgeHyp_indefinite`). This is the index, not the Hodge conjecture: that asks for cycles, and in
  codimension two or more on a simple CM abelian variety it is OpenAI's result 032, whose Lean is not on disk.
- **The Hodge locus of the torus.** `NS(E_τ × E_τ)` has rank 3 for every `τ ∈ ℍ`, and 4 exactly when `τ` is
  imaginary quadratic (`RH.CMTorus.HodgeLocus.hodge_locus`): the extra class is the graph of a multiplication that is
  not an integer, which exists exactly when `aτ² + bτ + c = 0` (`exists_nonint_end_iff`, `endRank_of_isCM`,
  `endRank_of_not_isCM`). Through the FLT body's uniformization these multiplications are the algebraic endomorphisms of
  the Weierstrass curve of `τ` (`mem_endSet_iff_algebraic`, `nsRank_eq_four_iff_algEnd`). On the Gowdy family the locus
  is where the torus's shape is imaginary quadratic (`gowdy_hodge_locus`); it holds the corners `ρ`, `i` and every
  integral attractor of an over-extremal hole (`isImagQuad_attractor`), and misses `i·2^{1/4}` (`nsRank_sqrt`).
- **The corners are the Hodge locus.** The Frobenius root of an integral over-extremal hole is a symmetry of the torus
  whose shape it is, with the hole's horizon function as the characteristic polynomial of its matrix, and every non-real
  symmetry of a torus is such a root (`RH.CMTorus.HodgeLocus.attractor_mem_endSet`, `charpoly_holeMat`, `endo_hole`); the
  hole is over-extremal exactly when that symmetry gives `E × E` its fourth algebraic class
  (`overExtremal_iff_hodge_locus`). So Eichler's terms are on the locus (`eichler_terms_on_locus`); Turok's two universes
  have `j = 1728` and `j = 0`, the `j` of `E_i` and `E_ρ`, now theorems from the lattice symmetry through the FLT body's
  lattice `j` (`jLattice_I`, `jLattice_rho`, `turok_corners`); and the SU(3) Yang–Mills torus is the Dedekind zeta of the
  endomorphisms of `E_ρ`, `6 ζ_{ℚ(ζ₃)}`, less its edge (`su3_end_zeta`, `su3_torus_end_zeta`). Write-up:
  `docs/notes/06_the_corners.md`.
- **The corners' symmetries, and `j`.** At every shape `τ` the stabilizer of `τ` in `SL₂(ℤ)` is the automorphism group of
  `E_τ` (`RH.CMTorus.HodgeLocus.stabEquivAut`), so the corners' stabilizers of orders 4 and 6 are `Aut(E_i)`, `Aut(E_ρ)`,
  the Brandt weights are `|Aut(E)|/2` and Eichler's elliptic terms are `2/|Aut(E)|` (`corner_weights_aut`,
  `eichler_weights_aut`). The Legendre curves of Turok's `x = 3` and `x = 0` universes are the curves of `ℤρ + ℤ` and
  `ℤi + ℤ` (`turok_three_iso`, `turok_zero_iso`); `j` is a complete invariant of lattices up to scaling
  (`jLattice_eq_iff`); and the Hodge locus is countable and dense in `ℍ` (`hodge_locus_countable`, `hodge_locus_dense`).
- **Tom's surface is the CM torus's square.** The Frobenius graphs of Tom's `C × C` (`RH.BsdRank`, with intersections
  `2, t, t² − 2, …` and Weil's positivity `GraphPositive t ↔ t² ≤ 4`) are, on `E × E` at a CM corner, the graphs of the
  powers of the complex multiplication, with the same numbers (`RH.CMTorus.HodgeLocus.graph_powers_numbers`); Tom's
  positivity is the Hodge index there (`graphPositive_of_end`, `ramanujan_of_end`).
- **On `Eⁿ` at a corner every Hodge class is a product of divisors.** In the de Rham model of `Eⁿ_τ` (`⋀ℂ^{2n}` with
  its rational structure and Hodge decomposition), at every CM shape `τ` each rational `(p, p)` class is a ℚ-combination
  of products of `p` rational `(1,1)` classes (`RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors`). The point
  class `∏ dxᵢdyᵢ` is a product of `n` divisor classes, and it is ± the top `formBasis` element of grh-compact's Hodge
  coefficient at the test `(ℂ, ℂ²ⁿ)` (`pointClass_eq_formBasis`). That coefficient is the same ring (`exteriorAlg_test`).
- **The divisor classes of `Eⁿ` are grh-compact's Riemann forms.** The class of a form `B` on `Eⁿ_τ` is its Riemann
  form `Im(B − Bᵀ)/2π` read in `dx, dy`. With `Re B` symmetric it has type `(1,1)`, and a semicharacter makes it
  integral, so every Appell–Humbert datum of grh-compact's complex abelian varieties has a Hodge class
  (`RH.CMTorus.HodgeRing.riemannClass_mem_Hdg_of_isAppellHumbert`). At a CM shape the converse holds: every Hodge class
  of degree 2 is the class of one form (`Hdg_one_eq_formClasses`). So every Hodge class of `Eⁿ` there is generated by
  line-bundle classes (`hodge_classes_generated_by_line_bundles`).
- **Every Hodge class of `Eⁿ` is a product of divisors, at every shape.** Off the CM corners a Hodge class is killed by
  the whole `sl₂` acting on `H¹(E)` (`RH.CMTorus.HodgeRing.sl2_kills`), and the first fundamental theorem for `SL₂` on
  `⋀(ℂ² ⊗ ℂⁿ)` makes it a polynomial in the divisor classes `Dᵢⱼ` (`fft`). So for every `τ ∉ ℝ` the Hodge classes of
  `Eⁿ_τ` are rational combinations of products of divisor classes (`hodge_classes_generated_by_divisors_all`), and of
  grh-compact's line-bundle classes (`hodge_classes_generated_by_line_bundles_all`).
- **Every state above the vacuum is an elliptic curve.** A state of the root (`RH.PastExtremal`) is in the band exactly
  when the shape of its hole is a root of its Hecke quadratic, and strictly when that root is in the upper half-plane
  (`RH.CMTorus.HodgeRing.band_iff_holeShape_root`, `holeShape_im_pos`); the vacuum's shape is real. So the one root of
  both targets says every state above the vacuum is a curve, every Hodge class of each of its powers is a product of
  divisors (`strictRoot_hodge`), and the extra classes appear exactly at the states of rational value
  (`holeShape_nsRank`).
- **The Néron–Severi lattice of `E × E` is the cup product of its cohomology ring.** `CMTorus`'s lattice, the one whose
  Hodge index gives the Weil bound, maps into `H*(E × E)` so that the cup product is its intersection form
  (`RH.CMTorus.HodgeRing.Phi_mul`), and at a corner its rational points are all the divisor classes (`Hdg_one_eq_Phi`).
  Every state of the supersingular network at every prime level, and of the 4D lattice at strong coupling, is an elliptic
  curve whose powers have their Hodge classes generated by divisors (`network_hodge`, `strong_coupling_curves`). Written
  up in [note 7](docs/notes/07_every_state_a_curve.md).
- **Frobenius is a corner: Tate's theorem for the powers of every ordinary elliptic curve over a finite field, and the
  Frey curve.** The Frobenius root of a curve over `𝔽_q` is the hole's shape, and `dz`, `dz̄` of the CM shape `π − a`
  are its eigenvectors (`RH.CMTorus.HodgeRing.frob_e`). So its Tate classes are Hodge classes (`tateCl_eq_Hdg`) and are
  generated by divisors (`tate_classes_generated_by_divisors`). With Hasse (`RH.FreyStitch.hasse_bound`) and the Lucas
  sequences this holds for every ordinary elliptic curve over a finite field (`tate_ordinary`). The count of every layer
  of the tower is read off the model (`card_tower_shape`). For the Frey curve of `A + B = C` the corners are exactly the
  odd primes off `ABC` (`frey_isElliptic_iff`, `frey_corner`). Off Deuring's polynomial Tate's theorem holds for its
  powers (`frey_tate_deuring`), and abc bounds its discriminant by the primes where it leaves the corners
  (`abc_frey_corners`). Written up in [note 7 §8](docs/notes/07_every_state_a_curve.md).
- **One Frobenius.** The model's Frobenius is complex multiplication on its corner torus
  (`RH.CMTorus.HodgeRing.root_mem_endSet`), its degree form is FLT's isogeny degree (`deg_eq_normSq`), in a cyclic basis
  it is the Galois Frobenius on `E[ℓ]` (`galois_companion`), and it satisfies the same relation on the Tate module
  (`frobenius_quadratic_tate`). The Tate classes of `E × E` are the Néron–Severi lattice (`tate_two_eq_NS`). Tate's
  theorem holds exactly when the Satake angle is an irrational multiple of `π` (`hgen_iff_angle`), and every state of
  the supersingular network is a Frobenius root (`network_frobenius`). Written up in
  [note 7 §9](docs/notes/07_every_state_a_curve.md).
- **The trace of Frobenius is the point count, with no hypothesis.** The degree trace of the Galois Frobenius equals
  `a_p = p + 1 − #W(𝔽_p)` (`RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius`), so `#Fix(π) = d(1 − π)`
  (`card_fixed_eq_deg`) and the Galois trace on every `E[n]` is `a_p`. No separability is used: kernels are bounded by
  degrees, and the counts over `𝔽_p` and `𝔽_{p²}` squeeze the trace. The unit root of Frobenius at an ordinary prime
  is a Banach fixed point (`unit_root`), with Newton slopes `0, 1` equal to the Hodge numbers exactly at the ordinary
  curves (`ordinary_iff_unit_root`). At the primes of `ABC` the Frey curve is a Tate curve, its parameter the FLT tree's
  Banach fixed point (`frey_tateParameter`). Written up in [note 7 §9](docs/notes/07_every_state_a_curve.md).
- **Frobenius is divisible by `p` on `F¹`.** Over `ℤ[ω]`, `ω² = aω − p`, the eigenline of `ω` is the universal `F¹`
  line (`RH.FrobeniusCount.universal_F1`). The complex embedding with `Im > 0` sends it to `dz`, the Hodge `(1,0)` line
  (`complex_F1`). The slope-1 embedding into `ℚ_p`, from the Banach unit root, sends it to a line where Frobenius is `p`
  times a unit (`frobenius_F1_divisible`). On `H^{s,t}` Frobenius is divisible by exactly `p^s`
  (`frobenius_Hpq_slope`). So at an ordinary prime the Hodge filtration is the slope filtration. Written up in
  [note 7 §9](docs/notes/07_every_state_a_curve.md).
- **The `ℓ`-adic characteristic polynomial of Frobenius is `X² − a_p X + p`.** On the FLT tree's Tate module of an
  elliptic curve over `𝔽_p` the Galois Frobenius satisfies `σ² − a_p σ + p = 0`, with trace `a_p` and determinant `p` for
  every prime `ℓ ≠ p` (`RH.FrobeniusCount.trace_frobenius_tateModule`): integral, independent of `ℓ`, and the model's.
  The trace half was already the Fermat tree's (`trace_frobenius_tateModule_eq_card_add_one_sub`). It is the local half of
  the Frey curve's Galois representation (`FreyHasGaloisRep`). Written up in
  [note 7 §9](docs/notes/07_every_state_a_curve.md).
- **The hole is cohomology.** The vacuum's two horizons are half of `1` and `q`, the Frobenius eigenvalues on `H⁰` and
  `H²` (`RH.OneFrobenius.vacuum_kerrDelta`, `vacuum_frobenius`); a state's are half of `π` and `π̄`, its eigenvalues on
  `H¹` (`hole_kerrDelta_complex`). A curve's count over `𝔽_{pⁿ}` is four times the mass its state's hole lacks
  (`count_eq_mass_deficit`), and on the Tate module `#W(𝔽_{pⁿ}) = 1 − tr σⁿ + det σⁿ` (`lefschetz_tate_pow`). Hasse is
  strict over `𝔽_p` (`trace_sq_lt`), and the supersingular curves are the extremal holes at `q = p²`
  (`supersingular_edge`). TauSheaf's summand `h₁₀(a_p, p)` is the Tate module's `Sym¹⁰` stalk (`symStalk_tate`), a
  combination of point counts over `𝔽_{p²}, …, 𝔽_{p¹⁰}` (`sym10_counts`), and Frobenius on the eleven nonzero Kuga–Sato
  classes of `E¹⁰`, each pure of weight `10` (`sym10_model`). At every good prime a curve over `ℤ` has a leg's local
  data (`local_legs`, `one_degree`); that the legs glue is named, not proved (`LegsGlue`, whose Frey case is
  `FreyHasGaloisRep`). Written up in [note 7 §10](docs/notes/07_every_state_a_curve.md).
- **For the first object, every statement of the picture is a theorem.** The tree holds 86 theorems of the form "the
  Riemann hypothesis holds exactly when `X`", written in October and November with `X` a statement about holes, light
  cones, lattices, heat or the gauge kernel. With the root proved each `X` is a theorem; a check of all 86 against the
  tree found six not yet stated, and they are now (`RH.RootFill`, `RH.TieOutFill`,
  `Vendor.Whole.Dec25.PictureJoins.TieOutRest`). Read by the four hubs, at every nontrivial zero `ρ` of `ζ`: its Hecke
  eigenvalue `p^ρ + p^{1−ρ}` is real and within Ramanujan's bound at every scale `p > 1`
  (`RH.RootFill.KerrOfRH.zeros_confined`); its boost `(Re ρ − ½) log x` is zero and its flow `t ↦ e^{(ρ−½)t}` is
  periodic, a clock (`RH.TieOutFill.PrimeLayer.boosts`, `RH.TieOutFill.ModeClock.zeros_clocks`); on the table its
  Casimir `ρ(1 − ρ)` is real and at least `¼`, the eigenvalue `¼ + γ²` of the Laplacian, and the resonances of the
  table lie on `Re s = ¼`, the inner horizon of the hole of rung 4 (`RH.TieOutFill.Paths.Casimir.rh_iff_casimir_floor`,
  `RH.TieOutFill.SelbergHalf.zeros_time_reversal`, `RH.TieOutFill.Paths.Scattering.rh_iff_resonances_quarter`,
  `RH.TieOutFill.KerrComplexTime.rh_iff_resonances_inner_horizon`); and the inversion `ρ ↦ 1 − ρ` is complex
  conjugation on it, so every zero is counted on the line (`RH.TieOutFill.Counting.D.rh_iff_count`). On the gauge side
  Weil's kernel is a positive kernel in the sense of OpenAI's Yang–Mills proof, with a Hilbert space above level `7/2`
  (`RH.TieOutFill.YMPositivity.weilKernel_nnKernel`, `gram_gt_seven_halves`), and the area transform of the Yang–Mills
  torus vanishes in its strip only on `Re s = ¼` (`RH.TieOutFill.YangMillsTheta.ymTorus`). The classical forms hold
  with it: Mertens's sums are `O(x^{½+ε})`, `Ξ` is a locally uniform limit of entire functions with only real zeros, and
  every Jensen polynomial of `Ξ` is hyperbolic, which with its converse is Pólya's criterion in both directions
  (`RH.PrimeErrors.mertensSqrt`, `RH.TieOutFill.ConnectLeeYang.rh_iff_realRooted_approximants`,
  `RH.JensenHyperbolic.jensen_hyperbolic`, `riemannHypothesis_iff_jensen_hyperbolic`). These are the statements that
  are open one object up. Ramanujan's bound and the zeros on the line for a wave are the same sentences with the wave's
  Satake exponents in place of the zeros; for the icosian operator at 3 they hold at the levels 31, 41 and 61, at
  every layer of its tower (`RH.IcosianStitch.icosian_layer_pairWithin`, `ramanujan_level31`).
- **The inputs of the two sets of proofs, joined.** OpenAI's modularity theorem gives the Fermat route's first input
  as a theorem, so that route rests on Mazur and Ribet's statement alone, and `X₀(11)` is an actual instance
  (`semistableModularity`, `no_freyPackage_of_mazurRibet`, `x011_modular`). The completed Dedekind zeta function of
  every number field has Hecke's functional equation in the tree's own object, its Weil form is the sum over its
  zeros, and it is nonnegative on every window at every level (`completedDedekind_one_sub`, `explicit_formula_field`,
  `weil_nonneg_field`); at `ℚ` and `ℚ(i)` it is the Weil form the tree already had (`weilFormField_rat`,
  `weilFormField_gaussian`). The two statements of abc, OpenAI's and Alpöge's qualitative one, are one statement
  (`conjecture_iff_qualitative`). The analytic bundle of Alpöge's Zilber–Pink proof, six statements, holds with
  nothing assumed (`RH.InputJoins.ZilberPinkInput.bundle`).
- **The zeta function of a curve: three proofs on three lines.** Build the zeta function of an elliptic curve `E` over ℚ
  the way Weil and Serre do, from the number of points of `E` mod `p` over every finite field `𝔽_{pⁿ}`. Those counts are
  `pⁿ + 1 − αⁿ − βⁿ` with `α + β = a_p`, `αβ = p`, for every `n` (`RH.CurveZeta.count_eq`): on the Fermat tree's Tate
  module the Frobenius of `𝔽_{pⁿ}` is the `n`-th power of the Frobenius of `𝔽_p` (`rep_frobN`), and the counts follow
  from its trace and determinant. So the Euler product of the counts is `ζ(s) ζ(s − 1) / L(E, s)`
  (`hasProd_zetaFactor`; at the finitely many bad primes the factor is the motive's). Its three factors are the curve's
  three cohomology groups `H⁰`, `H²`, `H¹`, and each line is placed by a different proof: Alpöge's Riemann hypothesis puts
  the zeros of `ζ(s)` on `Re s = ½` and, the same theorem shifted by one, the zeros of `ζ(s − 1)` on `Re s = 3/2`;
  OpenAI's Riemann hypothesis for `L(E, s)` puts the poles on `Re s = 1` (`zeros_on_lines`, `poles_on_line`). This is the
  consequence John Baez draws from his first post-millennium problem, reciprocity with the Grand Riemann hypothesis
  (25 December 2026), now a theorem for every elliptic curve over ℚ: for the curve's `H¹` both halves of his problem are
  theorems here, reciprocity as OpenAI's modularity and the Grand Riemann hypothesis as their Riemann hypothesis for
  `L(E, s)`. The rank statement of Birch and Swinnerton-Dyer then reads the rank off the zeta function of the curve: the
  pole at `s = 1` has order `rank E(ℚ) + 1` (`pole_one`). One correction to the statement as Baez gives it: there is also
  a simple pole at `s = 2`, at the edge of the strip of `H²`, as `s = 1` is the edge of the strip of `H⁰` (`pole_two`).
- **Artin representations, the corners, and curves without complex multiplication.** The Euler factor of an Artin
  representation is a rung on the unit circle with no photon: Ramanujan's bound at weight zero, with nothing assumed
  (`artin_rung_two`). The two shapes of OpenAI's Beal proof, the square and the hexagon, are the quarter turn and the
  third turn at the two corners of the modular table, with the orders 4 and 6 of the corners' stabilisers
  (`corner_order`). A curve over `ℚ` whose `j` is not an integer has no complex multiplication, with no hypothesis, so
  no Frey curve has it (`withoutCM_of_j_not_int`, `freyAB_withoutCM`).
- **The Ricci flow of a closed universe is Einstein's equations in imaginary time, and its universes are modular.** For
  a closed universe with three sides the force that accelerates the sides in Einstein's vacuum equations is their
  velocity in the Ricci flow; along the flow the universe never becomes less round, and positive curvature lasts less
  than `3/2R(0)` (`isRicciFlow_still_iff`, `aniso_antitone`, `universe_life`). On its faces the flow is the
  Darboux–Halphen system, and the faces give `e₂, e₄, e₆, δ` with Ramanujan's identities, `e₄ = 0` exactly when the
  universe is round and `δ = 0` exactly when two sides are equal (`halphen_of_force`, `ramanujan_of_halphen`). Every
  uneven universe is, for its whole life, the universe of the theta functions read through one Möbius map of the time,
  and the order of its sides never changes (`every_universe_modular`, `ricci_flow_whole_life`, `order_kept`). Its faces
  are a triple `A + B = C` whose Frey curve has discriminant `δ`, which for the theta universe is Ramanujan's `Δ`
  (`delta_eq_frey`, `theta_delta`); with the flow time as a fourth direction the space is Ricci-flat
  (`flow_ricci_flat`, `modular_ricci_flat`); and the squared sides solve Einstein's equations with the force reversed
  (`flow_mixmasterAt`). As three layers of a stack the faces have the structure factor `F = p + ωq + ω²r`, with
  `E₄ = 64|F|²`, `F³ = −E₆/512 − i(3√3/2)h` and the handedness `h = (p − q)(q − r)(r − p)`; the flow keeps the sign of
  `h` for the whole life, and each generator of the modular group exchanges two layers (`e4_eq_factor`, `factor_cube`,
  `handedness_kept`, `hand_flips_S`). A Myers–Perry hole stands still under the flow, the clock on its horizon stops,
  and its horizon is a time crystal with one rate and a time quasicrystal with two incommensurate ones, the same at
  every scale at the golden ratio and never closing at the logarithms of the primes (`stands_still`, `clock_stops`,
  `time_crystal`, `time_quasicrystal`, `golden_every_scale`, `prime_hole`). Its temperature comes from the metric for
  any spins, the same at every latitude (`temperature_from_metric`). A push away from such a hole is another matter: at its own temperature and rates it is never at the bottom of its free energy, one direction, its size, always leads down (`RH.HoleDirections.size_direction`), and equal spins in `n` planes stay together only as long as the spin is less than the radius; at `b = r`, in every even dimension, the number of directions that lead down goes from `1` to `n`, and to `n²` if the planes may turn (`count`, `countH_fast`). Read each plane as its plaquette `U`: equal spins hold exactly while `½tr(U²) > 0`, which is while `κr > (n − 1)/2`, so a hot hole keeps its symmetry and a cold one gives it up (`equal_spins_hold`, `hold_while_hot`). Over one SU(2) plaquette with Wilson's weight the mean of `½tr(U²)` climbs strictly from `−½` and is zero at exactly one coupling, between `3.79` and `4.25` (`marker`, `marker_unique`); this is a marker between the two sides and says nothing on the mass gap. In complex time heat and spin are one period:
  outgoing light returns after `4πr₊(a/M + i√(M² − a²)/M)`, imaginary with no spin and real at full spin; the periods
  of spin and heat span a lattice `(2π/Ω)(ℤ + ℤτ)`, `τ = iΩ/κ`, which `τ ↦ −1/τ` exchanges, and for a prime's hole
  `Ω/κ = 1/sinh(½ log q)` (`kerr_complex_period`, `spin_heat_dual`, `prime_ratio`). A closed universe that comes low
  enough passes a hole's outer horizon, the corner `i` and its inner horizon, in this order, its shape at the inner one
  the outer one mirrored (`universe_meets_hole`); every point of the axis is some hole's `τ` (`every_point`), and the
  file calls the match an analogy until a map that respects the dynamics exists. A second match keeps the motion:
  Jacobi's `θ₂⁴ + θ₄⁴ = θ₃⁴` has the form `a² + D² = M²`, so every hole has one complex time `iy` with `M = θ₃²`,
  `a = θ₂²`, `D = θ₄²`; doubling the time turns mass and spin into the two horizons, the flip turns the spin into `D`,
  and the step repeated takes the mass to the arithmetic–geometric mean, the hole's size (`hole_time`, `doubling`,
  `time_doubles`, `time_flip`, `steps_end`, `gauss_agm`; Jacobi, Landen and Gauss are classical). The faces of a closed
  universe make a hole whose `a/M` rises along the Ricci flow, and for the modular universes its time is the universe's
  height (`universe_hole_flow`, `universe_hole_time`). The Ricci flow's four-dimensional vacuum is one of Penrose's
  nonlinear gravitons: one half of its connection is the constant `−1` along the flow, so it has curvature of one hand
  only, and that curvature vanishes exactly when the universe is round (`RH.HalphenFlow.self_dual`, `flat_iff_round`,
  `modular_graviton`; known, Atiyah–Hitchin). In a close-packed crystal the layers along `(1, 1, 1)`, taken as time,
  are the three trialities of SU(3): six of the twelve nearest steps are colourless, three up are one colour triplet,
  three down the other, three different steps up make a pure step in time, and a fault line costs a bounded amount
  exactly when its colours add to zero (`RH.ColourStack.colour_eq_height`, `twelve_neighbours`, `baryon_steps`,
  `confinement`). Glued by a code over `ℤ/3`, the code's distance is the gap of the coloured states: 3 for the
  tetracode, 6 for the ternary Golay code, and the tetracode repairs every single fault (`gap_is_distance`,
  `golay_gap`, `tetracode_perfect`; Conway and Sloane's construction, read with colours). At a hole's complex time `y`
  the flip `y ↦ 1/y` acts on the three colour shares of a layer by the Fourier transform of `ℤ/3`: cold freezes colour
  out, heat makes the colours alike, and the corner `i` is the balance, a colour carrying `(√3 − 1)/2` of the share of
  no colour (`flip_zero`, `cold_confines`, `hot_frees`, `balanced_share`); four crystals glued by the tetracode are
  `E₈` state for state, and for every hole `M⁴ − M²a² + a⁴` is `E₈`'s theta function at its time times the fourth power
  of its size (`crystals_are_E8`, `hole_is_four_crystals`), the height of the stacking peak of the universe of that
  time (`universe_is_four_crystals`). Gauss's integral is `π` over the arithmetic–geometric mean
  (`RH.GaussMean.gauss_mean`, `gauss_circle`), and it is the reason in physics that the complex time lacked: the
  integral over the latitudes of the ergosurface is `π/agm(√(M² − a²), M)`, the time is a ratio of two such integrals,
  `y = agm(D, M)/agm(a, M)`, Penrose's process runs it up, and the Weyl curvature over each horizon and the irreducible
  mass are such means (`ergo_mean`, `time_formula`, `penrose_process_time`, `weyl_mean`, `irreducible_is_mean`). An
  aeon of conformal cyclic cosmology with curvature `K` lasts the conformal time `π/agm(2, √(2 − K))`, the ergosurface
  integral of the hole of mass 2 and spin `√(2 + K)`, the flat aeon being the hole at the time 1 (`aeon_life`,
  `aeon_is_hole`, `flat_aeon`): equal numbers, not a map between the space-times. Halphen's system and its theta
  solution are in the literature; the joins to the tree's metric, its Frey curve and its `Δ` are new.
- **One crystal's colours, read at one time and over all times.** At a time `y` a layer has the share `a` of no colour and `b`
  of each colour. At one time they carry a universe's hand: `(b(a³ − b³))³ = 27Δ` and `0 < b < a` always, so a universe is
  handed because its crystal is never frozen out nor balanced (`colours_make_disc`, `never_balanced`, `hand_from_colours`);
  every even self-dual lattice of dimension 24 weighs that hand by its roots, `Re(F³)² + (7/12 + N/1728) Im(F³)²`, Leech least,
  twelve crystals glued by the ternary Golay code `5/8`, the lattices with 720 roots not at all (`lattice_sees_hand`,
  `twelve_see_hand`, `twelve_roots`). They carry its time: `b/a` falls from 1 to 0 at the rate of the hand, and a Kerr hole's spin
  sets it (`clock_rate`, `rate_is_hand`, `spin_is_colour`). Over all times the share of no colour is `6Γ(s)u^{−s}ζ_{ℚ(ω)}(s)`, the
  gas of the primes of `ℤ[ω]`, silent between the walls only on `Re s = ½` (`gas`, `silent`); it is the wave from the cusp of the
  billiard table at the corner `ρ`, and the same wave at `i` is the mass of the holes, `4π^{−s}Γ(s)ζ(s)L(χ₄, s)`, the gas of `ℤ[i]`,
  while Hartnoll and Yang's odd waves vanish at both corners (`crystal_wave`, `hole_mass`, `mass_primon`, `waves_silent`). A hole's
  spin is the charge of 2 in its mass, `θ₂² = θ₃(iy/2)² − θ₃(iy)²`, a crystal's colour the charge of 3, each with its gas times
  `(p^s − 1)/(p − 1)`, and 2 and 3 are the only primes with one kind of charge (`spin_is_charge`, `colour_is_charge`, `charge_gas`,
  `one_kind_iff`). Round a node of five sectors a colour comes back as its anticolour and the time crystal as its twin, `ABC` as
  `ACB`; colourings close only round an even number of triangles or of tetrahedra; five tetrahedra leave `7.356°`; a sky of fives
  has twelve, the soccer ball's pentagons (`five_swaps`, `five_is_twin`, `node_colours_iff`, `edge_colours_iff`, `gap`, `two_skies`,
  `twelve_pentagons`). Each identity is classical; new is that a universe's hand and a hole's mass, spin and time are these
  functions of the two lattices with complex multiplication. The layer is a shadow: in every dimension two points of `ℤⁿ⁺¹`
  cast the same shadow along the diagonal exactly when one is the other moved along it, the times over a shadow are one class
  modulo `n + 1`, the crystal's colour at three coordinates and de Bruijn's index of Penrose's pentagrid at five, and the mirror
  takes a class to its negative, the twin (`same_shadow_iff`, `times_over_shadow`, `mirror_shadow`). The sign flips are two
  signs, not one: the turn of the layer is `ST`, which fixes `ρ`, and since `(ST)³ = S²` no sign of the modular group sees it,
  while the handedness is such a sign, `−1` at `S` and `T`, and the colour flips exactly at `ST` (`rot_is_ST`, `no_sign_on_ST`,
  `two_signs`); both are signs of permutations of three, of two actions of one turn, a three-cycle of the universe's faces and a
  transposition of the crystal's colours (`hand_perm`, `face_moves`, `same_turn_two_perms`). At the square corner the quarter
  turn is `S` and keeps the charge of 2 at every number of turns, so no node of the square lattice twists the spin, while every
  odd node of the layer twists the colour, because `−1 = 1` modulo 2 and not modulo 3 (`sturn_is_S`, `spin_sturn`, `two_corners`).
- **A horizon is one sign.** In ingoing Kerr coordinates the surface of one radius has the determinant `−ΔΣ sin²θ`: it holds a
  time exactly where `Δ > 0`, at a horizon it has a direction at right angles to all of it and the metric sees only the shadow
  `(dθ, dφ − Ω dv)` on a two-dimensional sky, and the outgoing light opens, stands still and closes with the same sign
  (`shell_det`, `time_in_shell_iff`, `collapse_iff`, `horizon_projects`, `one_number`). What loses its dimensions is the surface
  that stays at the horizon; the metric is regular there.
- **Coley's open problems, stated against the tree.** A. A. Coley's survey (arXiv:1710.02105) where the tree has the
  objects. P13, the Bianchi IX attractor: the past attractor lies in the Mixmaster attractor for every generic vacuum
  Bianchi IX universe, with no hypothesis of expansion, because the tree also has Lin and Wald's recollapse
  (`RH.ColeyProblems.ringstrom`); Coley's P13 is exactly the other inclusion (`p13_iff`). The Penrose inequality on the
  Kerr family, `8πM² ≤ A ≤ 16πM²` (`penrose_kerr`); no overspinning at first order, real-axis mode stability, the
  Newtonian limit to first order (`no_overspin`, `kerr_mode_stability`, `newtonian_limit`). Coley's M2 is the tree's
  `JointExistenceWithGap`, and OpenAI's existence theorem gives Simon's BS14(B) (`bs14B_of_jointExistence`, OpenAI's
  proof entering as a hypothesis because it is not compiled in this build). Navier–Stokes (A), the N-body problems, P
  versus NP and Y117 are stated without proof; cosmic censorship needs Cauchy developments the tree does not have.
  Searched again problem by problem with the DAG as map: Kerr's one metric now gives its Kretschmann invariant, its Weyl
  scalar (`K = 48 Re Ψ₂²`), its Komar mass and its integrated horizon area, and the Penrose inequality holds between the last
  two (`kretschmann_invariant`, `kerr_kretschmann_weyl`, `penrose_kerr_komar`); censorship on the Kerr family holds exactly
  up to `J = M²` (`kerr_censorship`); the Penrose inequality on equal-spin Myers–Perry (`mp_penrose`); locality on Gowdy
  universes (`bkl_locality_gowdy`); the Mixmaster billiard ergodic and mixing (`bs3_mixmaster`); Hilbert's sixth (i) with
  the central limit theorem and Birkhoff (`h6i_full`); the lattice gap and the area law on one range for every SU(N)
  (`gap_and_area_law`); Simon's BS5, 2D rotors decaying at every coupling (`bs5_rotors`). Two of Coley's 42 are solved as
  stated and about a dozen on a named class (joins record §31). P15 is proved: spikes exist. From Kasner, two exchanges of
  the torus cycles and two Gowdy-to-Ernst steps give a vacuum solution whose velocity is `v` everywhere but one point, where it
  is `2 − v`, the value before Taub's bounce; the jump survives every isometry (`spike_velocity`, `spike_true`), and a periodic
  T³ version satisfies the tree's locality theorem with a discontinuous velocity (`periodic_spike`). Ramanujan for the waves
  against the unitarity of the Bianchi IX universe: unitarity with the walls gives the strict first rung of Langlands' tower,
  `‖λ_p‖ < p + 1`, the walls excluding the vacuum (`lam_lt`); unitarity cannot climb, since `λ = q + ½` passes every rung's cover
  bound (`vacuum_every_rung_not_ramanujan`); Born positivity at every rung is Ramanujan itself, restated
  (`rp_of_symPowBorn`, `rp_iff_symPowBorn`), and asks for no symmetric-power lift. The waves are a ferromagnet: the Hecke step
  couples each lattice to its `p + 1` sublattices with weight `+1`, which gives the vacuum on top and the first rung
  (`waves_ferromagnet`); a ferromagnet with Lee–Yang zeros on the circle need not be Ramanujan (`ferromagnet_without_ramanujan`);
  Ramanujan is the absence of bound magnons along the tree of `p`-adic lattices (`tempered_iff`, `rp_iff_no_bound_magnon`).
- **Penrose, three times.** *Conformal cyclic cosmology.* With radiation and a cosmological constant in units where the
  two agree, Friedmann's equation `a′² = a⁴ − K a² + 1` is the Frey curve of `(2 − K) + (2 + K) = 4`, and Penrose's
  crossover to the next aeon, `a ↦ −1/a`, is the translation by the big bang, a point of order two; Boyle and Turok's
  `a ↦ −a` is the translation by the other infinity (`epochPoint_crossover`, `bang_add_bang`, `epochPoint_sheet`). The
  next aeon solves the same equations, and a dust term breaks the symmetry unless it vanishes, which is Penrose's
  requirement that rest mass fades out (`crossover_universe`, `dust_iff`). A universe of rational curvature has
  infinitely many rational epochs exactly when the `L`-function of its curve vanishes at 1, through the rank statement;
  the flat universe's only one is the big bang, by Fermat (`curveL_one_eq_zero_iff_infinite`, `flat_epochs`).
  *Twistors.* The easy half of the Kerr theorem: a holomorphic function of the twistor gives a field of light
  directions that is geodesic and free of shear; Kerr's quadric has discriminant `(r − i a cos θ)²`, so the hole is a
  point mass seen from a complex distance, and the tree's Kerr metric has `g_tt = Re(2M/(r − i a cos θ)) − 1`
  (`kerr_theorem`, `complex_distance`, `kerr_dt_eq_re`). On a prime's hole the light directions at the equator are the
  Frobenius roots, and Ramanujan's bound says that point is outside the ring (`ramanujan_iff_outside_ring`). Dirac's
  equation on twistor space: every twistor function integrated over the light directions is a massless field of every spin,
  and Dirac's equation for four components is one hand and its mirror (`weyl_field`, `every_spin`, `dirac_iff`); for Kerr's
  quadric the residue of `1/Φ` is the spinor `(1, Y₁)/(r − i a cos θ)` along the hole's light, whose first component is the
  hole's potential (`kerr_spinor`, `kerr_potential_is_spinor`); twistors are the spinors with no twistor part in their
  derivative (`twistorEq_iff`). A rotor is the direction of a spinor, a hole's two light directions are two rotors, opposite
  exactly when it does not spin (`kerr_two_rotors`, `kerr_opposite_iff`), and spinors glued by `|⟨ψ, ψ′⟩|²` have the
  rotors' gap at every coupling (`spinor_sheet_gap`). The powers of `1/Φ` are the hole's field at every whole spin: Coulomb's
  law from the complex place `ia`, and the Weyl curvature of the curved hole (`hole_photon`, `hole_graviton_is_weyl`). In the
  curved metric, for every mass and spin, the two-index twistor made of the same `Φ` solves Walker and Penrose's equation, and
  Carter's constant is its size on the velocity of any body, conserved by that equation alone; the mass is not in the twistor
  (`twistor2_eq`, `carter_eq_size`, `carter_const_of_twistor`, `walker_penrose`, `twistor2_flat`). Dirac's equation in the
  curved metric, with rest mass, separates by the same twistor: its eigenvectors are the frame and its eigenvalue
  `r − i a cos θ` the scale, and the equation holds exactly when one constant splits it into two equations in `r` and two in
  `θ` (`twistor_eigen`, `spinOmega_kerr`, `dirac_separation`). That constant is the eigenvalue of an operator made of the
  twistor's imaginary part, which commutes with Dirac's on every spinor field; the square of its symbol is Carter's constant,
  and on short waves the electron's constant tends to Carter's (`holeOp_eigen`, `holeOp_commutes`, `holeSymb_sq`,
  `constant_tends_to_carter`). It is real and lies within `max(|aω|, |aμ|)` of a whole number `±(n + |k| + ½)`; without spin it
  is one of them, and every one is taken (`constant_near`, `constant_exact`, `constant_taken`). With spin each whole number
  still has a value near it, for every spin (`value_near_each`), and exactly one with one solution while `|aω|` and `|aμ|` are
  below `½` (`exactly_one`, `only_one`). In that range the value is a differentiable function of the spin: at zero spin its
  slopes are `−4kν/(4ν² − 1)` in `aω` and `−2k/(4ν² − 1)` in `aμ`; it is a square root on the lines `aω = ±aμ`; and along the
  curves of the equation it satisfies it is `−z w′/(2w)` with `w` a solution of Painlevé's third equation (`spinValue_deriv`,
  `spinValue_slopes`, `spinValue_line`, `spinValue_law`, `spinValue_painleve`). At every spin, however large, the whole numbers
  go on naming the values one to one and in order: neighbours never touch, though on the line `aω = aμ` the lowest two come as
  close as one likes, and there the electron's constant passes through zero (`allValue_iff`, `allValue_strictMono`,
  `gap_closes`, `allValue_vanishes`); the law and Painlevé's equation hold at every spin (`allValue_law`, `allValue_painleve`).
  A bound electron, with less energy than its rest mass, obeys the same equation with one sign changed (`bound_painleve`). Its constant can be zero too, but only
  if it turns with the hole and `|aμ| ≥ |k| + ½` (`bound_vanishes`, `vanishing_window`). No electron stays around a hole with a horizon, at any energy (`horizon_none`). Around a charge
  with no horizon it does, and there the fine-structure constant is `α = ℓ √(1 − ω²/μ²)`, `ℓ` the electron's constant (`electron_bound`, `alpha_of_bound`): the equations say how `α` enters, and allow every value of it.
  The electron's partition function in a magnetic field is the torus of light's own group, U(1), over every area, term by term: each unit of magnetic flux through it is one level of the electron (`RH.RunningElectron.flux_is_level`), and the electron's magnet `g` is the torus's angle, `θ = π(1 − g/2)`,
  so Dirac's `g = 2` is no angle at all (`electron_is_light`).
  That U(1) is on the first rung of the Grassmannian ladder: it is the phase the jitterbug turns by on `Gr(3, 6)`. Two cells overlap by a cosine, which is Wilson's weight for light (`glue_is_wilson`), a ring of cells is light's torus (`ring_is_light`),
  and the cell's turn by a third is triality (`turn_is_triality`).
  With no averaging `Gr(3, 6)` has a crease at the cell at rest, which is selected (`rest_selected`), where three copies of light count six (`hard_six`).
  Two things in this tree fix a strength. The exchange between neighbouring classes does, with nothing free: its limit is `115830/691²` (`RH.ExchangeCoupling`). A prime does too: for each `q` exactly one glue passes light on by Ramanujan's factor `2√q/(q + 1)`, the same prime that fixes SU(2)'s coupling (`prime_fixes_glue`, `prime_fixes_alpha`). The holes allow only `q = 2` and `q = 3` (`RH.HorizonHecke.degree_int`), and there `1/α` is between `113` and `114`, and between `51` and `52` (`prime_alphas`), not `137`.
  **The neighbour exchange is the charge**: the exchange of classes of lattices and the exchange of light's phase from cell to cell are one formula (`exch_classes`, `exch_light`), and for light it goes to `πα = e²/4` as the charge gets small (`exch_is_charge`).
  **Space is gauge on `Gr(3, 6)`**: however the cell is turned in space, its point of `Gr(3, 6)` is the same (`frame_proj`). So the four flips of the prime three do nothing to light's phase, and at three light keeps all of itself, at every strength (`flips_miss_light`, `light_keeps_all`). Matter is what the turn of the cell carries, and light's glue does not see it (`glue_misses_matter`).
  That is why light is not matter, and not the size of `α`. The comparisons of light's loop with Ramanujan's bound (`light_is_not_matter`, `dimension_brackets`, `ladder_brackets`) are right as numbers and put no limit on `α`: they set two different steps side by side.
  **Up the ladder of dimensions** Ramanujan's bound rises as `√(1 − 1/(d − 1)²)` and closes on the vacuum (`edge_dim`, `edge_closes`). There is a hole at rest at every place between (`law_allows_every`).
  **Up the Grassmannian ladder** the most a wave on the seed's vertices can keep is `cos(π/h)` of the vacuum: `cos 30°`, `cos 15°`, `cos 6°` on `Gr(3, 6)`, `Gr(3, 7)`, `Gr(3, 8)`, that is `D₄`, `E₆`, `E₈` (`rung_edges`). One vertex more closes each to the vacuum (`closed_is_vacuum`), and `Gr(3, 9)` is there by itself (`nine_is_vacuum`).
  The edge of `Gr(3, 6)` is Ramanujan's bound at the prime three (`six_is_three`).
  **Why three**: in Hurwitz's quaternions the star of `Gr(3, 6)` is `ω = (1 + i + j + k)/2` with the legs `−i, −j, −k`, and McKay's vertex is `−1` (`open_star`, `closed_star`). The 96 quaternions of norm three divide in four ways, one for each leg and one for McKay's vertex (`four_ways`), the four diagonals of the cube.
  Triality is the turn by `ω`: it takes the three legs round and the three ways with them, and keeps the fourth, the axis `(1, 1, 1)` that the cell turns about (`turn_star`, `turn_ways`, `turn_is_cell`). Only the prime three has four ways (`four_only_three`).
  **Matter on light's rung**: each way is a flip of the cell, the half turn about one diagonal of the cube (`way_is_flip`), and on the waves with the cell's symmetry the Hecke operator at three is the four flips together (`hecke_is_four_ways`). No word of flips without a repeat brings the cell back (`flips_free`): the flips are the tree of the prime three.
  The shape `xyz` keeps `1/9` of itself at a step, the cubic one of spin 4 `−13/27`, the ones of spin 6 `−17/27` and `103/243`, the one of spin 7 `521/729`. Ramanujan's bound at three says exactly that no such wave keeps more than the edge of `Gr(3, 6)`, `cos 30°` (`ramanujan_is_edge`), proved at the spins 3, 4 and 7 (`matter_under_edge`).
  **The prime two on the same rung** has a door for each leg, `1 − i`, `1 − j`, `1 − k` (`door_sees_leg`), and the three open on one place (`doors_meet`): it makes no tree and sets no bound. A door is a quarter turn of the cell (`door_is_quarter`), the jitterbug's mirror `t ↔ 1/t` (`two_is_mirror`), and on `Gr(3, 6)` it turns light's phase back (`two_turns_phase_back`).
  Every wave with the cell's symmetry keeps all of itself at two (`two_keeps_all`), up to a sign, which is the sign of its functional equation (`two_signs`, with `RH.EichlerW2`). The value of `α` is not derived. On the amplituhedron's `Gr(3, 6)` Fuller's jitterbug is a phase, one uniform turn (`turn_phase`), and
  the cuboctahedron is the pole of the six-gluon amplitude, whose denominator there is `(1 − t⁶)³` (`poles_eq`, `resonance`). Every body around the hole has
  electron waves that solve Dirac's equation exactly near it at every wavelength: the body's radial and polar equations are
  what makes them exist (`short_waves`); with the body's action as their phase they stay slow in a whole region, by one bound for
  every wavelength (`slow_waves`). With mass equal to twist, in imaginary time, the spinning hole is a self-dual vacuum
  and is the hole at rest with its centre moved by the spin along the axis; that space is a Ricci flow of a closed universe
  (`spin_is_a_move`, `self_dual_hole_vacuum`, `self_dual_hole_curvature`, `nutFlow_flow`). For any mass `M`, twist `N` and spin
  the hole is a vacuum whose curvature is two hands, of mass `M + N` and `M − N`, each with its own centre on the axis, and the
  invariant is the sum of their squares (`kerrNUT_vacuum`, `hand_values`, `kretschmann_kerrNUT`). *Tilings.*
  The tiles inflate by `φ² = 4 cos²(π/5)`, the fifth rung of the ladder (`inflation_is_ladder`); his spin networks at
  the loop value `φ` keep four spins (`loop_golden`); and a number of `ℚ(√5)` with square `p φ²` forces `p = 5`
  (`golden_prime`). *Focusing.* With Raychaudhuri's equation as a hypothesis, light that starts to converge cannot be
  followed for `2/|θ(0)|` (`penrose_focusing`); a rotation stops the focus exactly when it leaves no direction
  unrotated, which never happens in an odd number of space dimensions (`focus_iff_axis`, `odd_always_focuses`); the
  tree's Kerr metric traps light exactly where `Δ < 0`, and Ramanujan's bound is that a prime's hole traps none
  (`trapped_iff`, `band_iff_no_trapped`). *Gravity as a lens.* A bundle of light is a point of the half-plane and a
  lens a projective map of it; unit lenses with unit gaps generate `SL(2, ℤ)`, so a function on the half-plane is
  modular exactly when one unit gap and one unit lens leave it alone (`unit_bench`, `invariant_iff_bench`); a wave of
  finite width has no focus (`beam_bounded`); and two crossed pulses of gravitational waves focus as matter does,
  Penrose's argument that gravity's waves carry positive energy (`waves_focus_as_matter`). An aeon lasts a finite
  conformal time, twice the time from the bang to the size 1 (`aeon_length`). *Ricci flow is focusing.* Along the Ricci
  flow of an Einstein metric twice the curvature solves `ρ′ = ρ²`, the equation of a bundle of light, with flow time as
  length along the ray (`einstein_flow_is_ray`); one proof bounds the life of a homogeneous flow by `n/2R` and of a
  bundle of light by `n/tr B`, and the three-sphere attains it (`ricci_life`, `bundle_life`, `sphere_life`); the flow
  keeps every light cone, so in Penrose's geometry of light cones it cannot be seen (`ricci_on_null`); and with a
  steady source `y′ = y² − λy + q` lasts for ever exactly when `4q ≤ λ²`, Ramanujan's discriminant (`forever_iff`).
  Each file says how thin its join is: the crossover and its rational point, and the focusing bound, are content; the
  twistor dictionary, the lens group and `φ²` are identities. And a fourth: a moving ball still looks round, because a
  change of observer moves the sky by a Möbius map (`RH.PenroseSky.ball_stays_round`), and one complex speed zooms the
  sky by its rapidity and turns it by its angle; the vacuum's value `q + 1` is a boost of rapidity `log q`, and
  Ramanujan–Petersson is that the waves only turn the sky, never zoom it (`rp_iff_sky_turns`, the band in other words).
- **Thresholds, and one lemma for three bodies.** On a minimal model every rational point of an elliptic curve has
  height `0` or at least `c log H(E)`, one `c` for every curve (`canon_threshold`, Lang's bound through abc). The area
  of a hyperbolic triangle group is at least `π/21`, sharp at Klein's `(2, 3, 7)` (`groupArea_ge_klein`), and the same
  integrality gap `1/42` gives Hurwitz's bound `84(g − 1)`, a floor on the identity term of Selberg's formula, and
  `4p − t² ≥ 3` for an endomorphism of prime degree (`degree_le_84`, `identityKernel_ge`, `endo_disc_ge_three`). The
  supersingular Hecke step has the energy gap `(√ℓ − 1)²/(ℓ + 1)` at every prime level, the graphs grow like `p/12`,
  and a gap fixed per step leaves no continuum limit with anything in it but the vacuum
  (`brandt_energy_gap_every_level`, `card_ssPlaces_ge`, `brandt_excludes_continuum`), the same exclusion as for
  Yang–Mills at a coupling with a uniform gap (`gap_excludes_continuum`). One lemma serves the Brandt walk, the gravity
  lattice and Yang–Mills: the gap times the weight of a state off the vacuum is at most what it loses in one step
  (`price_of_ratio`), and for a positive step this is the ratio itself (`ratio_iff_price`, `uniformGap_iff_price`);
  with it, the Arrhenius bound on the thermal weight off the lowest state at every prime level
  (`brandt_arrhenius_every_level`). The lemma transports a gap and creates none. The price at every rung of the Riemann
  hypothesis is positive and at least `2 log 2 √n` (`price_at_every_rung`, `sqrt_price_at_every_rung`; its content is
  the Riemann hypothesis, which is proved).
- **Arithmetic.** The Frey curve of `a + b = c` is the quotient of a two-sheeted universe by the same swap
  (`frey_is_sheet_quotient`); at a prime dividing `abc` it collapses to a node on which `P ↦ −P` is `u ↦ u⁻¹`
  (`frey_switch`, `uOf_neg`); Szpiro's inequality is the bound on how far its shtuka is from balanced (`frey_szpiro_legs`);
  and OpenAI's proofs and Alpöge's run on one engine, whose smallest case is the hole.

## The dictionary

Every row is an identity proved in Lean. Nothing here is an analogy.

| Number theory | Gravity | Gauge theory | Lean |
|---|---|---|---|
| Hecke polynomial `X² − λX + q`, Frobenius roots `α, β` | horizon equation of the Kerr hole `M = λ/4`, `a = √q/2`, and of the anti-de Sitter hole in every dimension | Ihara factor `1 − λu + qu²` of the hopping operator | `kerrDelta_hole`, `horizon_is_hecke_factor`, `ihara_factor_hopping` |
| trivial eigenvalue `q + 1` | Hawking–Page point; the two ergosurfaces close | the vacuum; critical hopping `1/(q + 1)` | `hawkingPage_is_vacuum_boost`, `ergo_photon`, `hopping_at_pole` |
| the pole of `ζ`; the photon, with Hecke eigenvalue `p + 1` | the ample class: the one positive direction of a Hodge form; `U ⊕ E8(−1)` has signature `(1, 9)` | | `rh_iff_weilHodgeIndex`, `lattice_signature_1_9`, `poleMoment_heckeW` |
| Ramanujan's bound `λ² ≤ 4q` | no real horizon; below the coldest hole; inside the light cone; positive vacuum energy | every cusp mode below the area law | `ergo_outside_iff_ramanujan`, `ramanujan_le_hecke`, `re_half_iff_confined`, `vacuum_regime`, `cusp_below_wilson` |
| `λ = 2√q cosh m`; the Satake angle | `cosh m`, `sinh m` are the left and right temperatures; the rotation `Ω` is the potential of the charge | an imaginary chemical potential for the charge, exactly under Ramanujan's bound; colour triality | `ramanujan_iff_imaginary`, `potential_temps`, `hawking_unique_min`, `flux_triality` |
| `Re s = ½` | the cold hole; the fixed point of the horizon swap | left temperature least | `cold_rung_wired`, `cold_kerr_fixed_point`, `twoPi_tL_rpow` |
| `s ↦ 1 − s`, `α ↦ q/α` | exchange of the two horizons; small and large hole; the two sheets of the universe | | `kerr_inversion`, `hecke_exchange`, `turok_swap_is_inversion` |
| `½ log q` | the rapidity: temperatures `cosh η`, `sinh η`; the angle where the ergosurfaces meet | the coupling with Wilson weight `sech η`; string tension `log((q + 1)/(2√q))` | `photon_temps`, `couplingStar_spec`, `tension_one_couplingStar` |
| Hecke operator `T_p`; `T_{p^k}` | sum over the degree-`p` covers of a solution of Einstein's equations | Clebsch–Gordan; the spin-`k/2` character of a Wilson loop | `coverOp_eq_heckeOp`, `clebschGordan`, `heckeSeq_satake` |
| the Euler factor `(1 − λ_p x + p x²)⁻¹`; the Euler product | the sum of a wave over the covers of `p`-power degree of a universe, with poles at the hole's horizons; the product over the primes of those sums | | `cover_euler`, `euler_pole_iff_horizon`, `cover_product` |
| `ζ(s)` | the lag between a prime's two clocks, multiplied over the primes | area transform of Yang–Mills on a torus, `Γ(s)ζ(2s)`; genus `g`: `ζ(2s + 2g − 2)` | `lag_product`, `mellin_ymTorus`, `mellin_ymGenus` |
| a zero `½ + iγ` | the cold hole with spin `a² = ¼ + γ²` | a zero of the gauge theory's area transform | `zero_rest_hole`, `ymTorus_zeros_on_line` |
| the band `2√q < λ < q + 1` between Ramanujan's bound and the trivial eigenvalue; `½ < s < 1` | hysteresis: two wells, the hole's above thermal AdS; the jump `1/(d − 1)` in the slope of the free energy at Hawking–Page | the confined phase and the deconfined hole both wells; the Polyakov loop massless at the top | `band_eq`, `window_is_strip`, `latent`, `ladder_loop` |
| the gap below the trivial eigenvalue | boost against rotation, `2√q(cosh η − cos θ)`; the share Penrose can mine | the mass gap of the transfer operator; the area law | `gap_eq`, `mined_eq_stiffness`, `transfer_hasRatio`, `wilson_le_mined'` |
| Maaß forms on `PGL₂(ℤ)\ℍ` | the states of a universe near its singularity | | `RH.GravityLaw.Root.RootI`, `exists_hecke_wave` |
| `E8`, Leech, `τ(n)`, 691 | the fluxes of a de Sitter vacuum; the rotation planes of the hole in dimension 8 | `E8` as four colours; the parity rule of flux at a face | `fluxes_in_E8`, `e8_glue`, `four_cubes_glue`, `mass_dvd_cuspDet` |
| the even unimodular lattices of rank 8, 16, 24: one, two, twenty-four classes | the states of the vacuum at that rank; the one with no roots at rank 24 is the densest packing | the walk between the two states of rank 16 has gap `691 t(p)`; roots are the charged states | `niemeier`, `niemeier_optimal_iff`, `massGap16_of_ward` |
| the elements of norm `p` in the Gaussian integers, the Hurwitz quaternions and `E8`: `4(1 + χ₄(p))`, `24(p + 1)`, `240(p³ + 1)` | the step at 2 at ranks 2, 4, 8, each the restriction of the next, balanced at infinity | SU(2) with Hurwitz plaquettes: the torus's partition function in the Hecke eigenvalues of level 2 | `two_squares_count`, `card_S_prime`, `rE8_eq`, `cd_ladder_two`, `hurwitz_torus` |
| Kneser's neighbour step at `p`: the change of the shtuka | a Lorentz boost of rapidity `log p` between two shears; the photon's hole at `q = p²` between two extremal holes; curvature against flux | the Lorentz shift of the Yang–Mills Minkowski space | `map_nbrIso`, `step_holes`, `balance_shear`, `boostU_shift` |
| the two legs of the shtuka, `p` and `∞` | the step is rational, integral away from `p`, and not unitary at infinity, where the boost stretches the plane by `p` | unipotent, Levi element `(p, 1)`, unipotent in the unitary group of the proof of GRH | `spStep_moves`, `spStep_frame_int_at`, `spStep_not_adapted_inf` |
| the number of `p`-neighbours of an even unimodular lattice | `pᵏ Σ 2 cosh(j log p)`: the traces of the boosts of rapidity `j log p` | the lines on the quadric `L/pL` | `nbSet_boosts`, `kneser_of_line`, `quadric_count` |
| an isogeny of degree `p` and its dual | half a step each: the height pairing scaled by `p`, rapidity `½ log p` | a Brandt entry: sub-ideals of norm `ℓ`, kernels of order `ℓ` | `canon_velu_odd`, `velu2_isDualPair`, `three_counts` |
| the rank of `E(ℚ)`; the central order of a wave | the residue of the excess of the primes' densities (Hohenberg–Kohn) | | `rank_density_curve_unconditional`, `wave_rank_residue`, `hohenberg_kohn` |
| the Frey curve of `a + b = c`; Szpiro | the sheet quotient of the universe's time torus | | `frey_is_sheet_quotient`, `frey_szpiro_legs` |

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
   (`RH.GlobalShtuka.globalShtuka_of_nodes`), and at rank 16 two are left, `CountCL` and `DeligneDelta`. The table
   used at rank `8k`, `photonGenus`, is not the genus of any lattices (`RH.ThetaEveryRank.photonGenus_not_genus`).

   *Claim:* the shtuka over ℚ exists at every rank, and its Frobenius equation is the Langlands correspondence there.

2. **The Yang–Mills mass gap on one box.**

   *Proved:* for every SU(N) and every coupling, the gap at every volume follows from one inequality between partition
   functions on one finite box, `SmallBox` (`RH.OneBox.uniformGap_of_smallBox`). For SU(2) the inequality comes down
   to two facts, that electric flux is suppressed and that the states with no flux have a gap
   (`RH.OneBox.boxDefect_le`). The gap itself is proved for SU(2) up to `β = 2/5`
   (`RH.PatchGap.uniformGap_two_fifths`) and for every SU(N) up to `β = 1/14`
   (`RH.SpectralWeight.uniformGap_fourteenth`). For two-dimensional rotors of three or more components the box
   criterion holds at every coupling (`RH.RotorGap.smallBox`). Wilson loops are bounded at every coupling by the mined
   share of each time sheet's hole (`RH.PenroseProcess.wilson_le_mined'`).

   *Conjecture:* the mass gap is that one inequality on one box, and a statement about black holes. The box inequality
   holds at the coupling of the continuum theory; equivalently the mined share falls exponentially with the area
   (`VortexArea`), with `NoFluxDecay`.

3. **Ramanujan's conjecture for Maaß forms, as a balance.**

   *Proved:* an equivalence. Ramanujan's conjecture for the odd Hecke waves holds exactly when the covers of a
   universe never outgrow the universe's own decay `e^{−τ/2}` (`RH.PrimeLayer.rp_iff_balanced`). For a wave that
   satisfies the bound, the second Sato–Tate moment has its value (`RH.PrimeLayer.stMoment_two`).

   *Not proved:* either side of the equivalence.

   *Conjecture:* the balance holds.

4. **The zeros of zeta and black holes.**

   *Proved:* an identity of quadratics. For every real `γ`, `½ + iγ` and `½ − iγ` are the two roots of the horizon
   equation of the hole with `M = ½` and spin `a² = ¼ + γ²`, which is past extremal exactly when `γ ≠ 0`
   (`RH.HawkingRungs.zero_rest_hole`). It holds whether or not `½ + iγ` is a zero.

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
   charge the same width (`RH.PictureJoins.toFlat_val_shared_eq_w844658`, `RH.PictureJoins.width_eq_w844658`).

   *Not proved:* that the two prices are one structure, or that their two product formulas are one statement.

   *Claim:* one product formula. The balanced shtuka is the case of equality, and the Riemann hypothesis, abc, Beal
   and the rank statement are one statement, conservation of the shtuka's degree over all places.

7. **The exchange between the two states at rank 16.**

   *Proved:* between `E8 ⊕ E8` and `D16⁺` the exchange per step tends to `115830/691² ≈ 0.2426` along any `τ` within
   Deligne's bound, and at `p = 2` it is `≈ 0.2293` (`RH.ExchangeCoupling.piEpiD_eq_691`, `coupling16_tendsto`,
   `coupling16_two`).

   *Observation, not a theorem:* the measured weak mixing angle runs inside that range. No derivation connects the
   two.

   *Claim:* this exchange is the coupling of light to matter at rank 16.

8. **The Euler product and the Grassmannians.**

   *Proved:* over any finite set of primes `S`, `∏(1 − p^{−s})` is the alternating sum over the Grassmannians
   `Gr(k, S)` of the trace of one torus element (`RH.GrassmannLevels.eulerDet_eq_sum_trace_compound`). With four or
   more primes the prime weights are the Plücker coordinates of no point
   (`RH.GrassmannLevels.primes_weights_not_plucker`).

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

    *Not proved:* that `gap₁₆(p)` is the gap counted on the two lattices of rank 16. That is `CountCL`.

    *Claim:* Lehmer's conjecture is one residue class and Deligne's bound is a window, and both follow from the count
    of lattices alone.

12. **The densities of the primes.**

    *Proved:* Hohenberg and Kohn's theorem for the Hecke waves: two odd waves that satisfy Ramanujan's bound and have
    the same density at every prime are proportional (`RH.DensityFunctional.hohenberg_kohn`). The rank of every
    elliptic curve over ℚ is minus the residue of the excess of its densities, with no hypothesis
    (`RH.DensityFunctional.rank_density_curve_unconditional`).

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
    is multiplication by 2 (`RH.PlaneJoins.velu2_isDualPair`). A Brandt entry counts ideals, isogeny kernels and steps
    at once (`RH.PlaneJoins.three_counts`).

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
    with `t(p)` a count of neighbours that is positive at every prime (`RH.D16Rung.massGap16_of_ward`,
    `RH.PlaneJoins.nbr_cross_pos`).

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
    operators of hyperbolic three-space and nine-space in Lean.

    *Claim:* the gauge theory of dimension `D` carries the Hecke operator of the number system of dimension `D`. The
    unit spheres `S⁰, S¹, S³, S⁷` of the four number systems are the gauge variables of dimensions 1, 2, 4 and 8 (the
    bit, U(1), SU(2), the sphere of the octonions), with 2, 4, 24 and 240 lattice units; the steps of norm `p` on each
    sphere are one Hecke operator, `1 + p^{D/2 − 1}`; and the ladder stops at 8 because at 16 the algebra is no longer
    alternative and the photon is no longer alone.

"Proved" on this page means that Lean's `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. Where a
theorem has a hypothesis, the hypothesis is named. The tree holds more than a million lines of Lean.

## What is new here

**Conjectures that are theorems here.**

- Every squarefree `n ≡ 5`, `6` or `7 mod 8` is a congruent number: the area of a right triangle with rational sides
  (`RH.CongruentNumber.isCongruent_of_mod_eight`). It follows from the rank statement, modularity and the parity of the rank.
- A positive integer `n` is a congruent number exactly when `L(y² = x³ − n²x, 1) = 0`
  (`RH.CongruentNumber.isCongruent_iff_curveL_eq_zero`).
- Szpiro's conjecture, Hall's conjecture and Lang's lower bound for the height, for elliptic curves over ℚ
  (`RH.FourRows.szpiro_of_abc`, `hall_of_abc`, `lang_of_abc`), from abc and Alpöge's implications.
- abc over every number field, uniform in the discriminant (`RH.AlpogeP05Bridge.uniformImpl`), Alpöge's proof; and with it
  one bound `C^{1 + rank}` on the integral points of every scaling-minimal `y² = x³ + Ax + B` over ℚ
  (`RH.FourRows.integralPoints_le_of_abc`).
- `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite; the sign of the functional equation is `(−1)^rank`; and the rank is a residue
  of the curve's densities at the primes (`RH.DensityFunctional.curveL_one_ne_zero_iff_finite`,
  `sign_eq_neg_one_pow_rank`, `rank_density_curve_unconditional`).
- For every elliptic curve `E` over ℚ, the zeta function built from its point counts is `ζ(s) ζ(s − 1) / L(E, s)`, and
  right of `0` its zeros are on `Re s = ½` and `Re s = 3/2` and its poles on `Re s = 1`, with a pole of order
  `rank E(ℚ) + 1` at `s = 1` and a simple pole at `s = 2` (`RH.CurveZeta.zeros_on_lines`, `poles_on_line`, `pole_one`,
  `pole_two`): the consequence of reciprocity and the Grand Riemann hypothesis that John Baez states for varieties, for
  elliptic curves over ℚ.

**This project's own.**

- **Hecke operators from Einstein's equations.** A space-time with two commuting symmetries carries a torus. Its covers of
  degree `p` are again solutions of Einstein's equations, `log p` earlier in time, and the sum of a wave over them is the Hecke
  operator at `p`. The sum over all covers is the wave times its `L`-function (`coverOp_eq_heckeOp`, `wave_cover_sum` in
  [GravityLaw](Vendor/Whole/Dec24/GravityLaw/)). The whole chain from the vacuum equations to the Hecke waves is one theorem
  of 45 clauses (`RH.GravityLaw.Root.RootI`).
- **The black hole of a prime, with its thermodynamics.** A Hecke value `λ` at `q` is the Kerr hole of mass `λ/4` and spin
  `√q/2`. Its Cardy entropy is its horizon area (`RH.FabricEntropy.cardy_eq_area`, with the area taken from the metric in
  `RH.GravityLaw.Horizon`), and the product of the two horizons' entropies is the Frobenius product `αβ = q`
  (`entropy_product`). Its left and right temperatures are the `cosh` and `sinh` of the rapidity `½ log q`
  (`RH.KerrCFT.photon_temps`). Hawking's first law holds along the family of holes indexed by dimension
  (`RH.HawkingRungs.first_law_high`); that family is the family of black holes in five-dimensional anti-de Sitter space,
  with the Hawking–Page point at dimension 4 (`kap_eq_ads`, `hawkingPage_photon_rung`); the hole is cold exactly where
  `Re s = ½` (`cold_rung_wired`); and a zero `½ + iγ` is the cold hole spun past extremal by `γ` (`zero_rest_hole`). Between
  its horizons the hole's torus traces a path on the modular table whose inner end is the degree-`p` cover of the outer
  (`RH.GravityLaw.KerrTorus.kerr_interior_torus`, `inner_horizon_cover_rung`).
- **The horizon equation is a Hecke factor in every dimension.** For the Schwarzschild hole of anti-de Sitter space in any
  dimension the horizon equation is `1 − λρ + qρ² = 0` (`RH.HorizonHecke.horizon_is_hecke_factor`). The small and the large
  hole at one temperature are exchanged by `s ↦ 1 − s`, the minimum temperature is Ramanujan's bound, and the Hawking–Page
  point is the trivial eigenvalue `q + 1`. The slope of the hole's free energy is that factor
  (`RH.HorizonFreeEnergy.hasDerivAt_offShell`), and the free energy is the Einstein action of the solution
  (`tendsto_action_sub`, `entropy_of_action` in [AdsHole](Vendor/Whole/Dec24/GravityLaw/AdsHole/)).
- **Hysteresis: the spectral gap is the width of the loop.** The free energy of the anti-de Sitter hole held at the temperature
  `λ` has one well (thermal AdS) for `λ ≤ 2√q` and two for `λ > 2√q` (`RH.Hysteresis.single_well`, `double_well`,
  `bistable_iff`); the hole's well lies above thermal AdS exactly below `q + 1` and is level with it there (`metastable_iff`,
  `coexistence`). So the band in which the system remembers its phase is exactly `2√q < λ < q + 1` (`band_eq`), the gap between
  Ramanujan's bound and the trivial eigenvalue, `(√q − 1)²` wide; in the spectral parameter it is `½ < s < 1`
  (`window_is_strip`), and the free energy of the lower well has a corner at `q + 1`, slope `0` below and `−1/(d − 1)` above
  (`latent`, `not_differentiableAt`). On the fold ladder the band is the corner `2 < D < 4` where `rh_iff_corner` puts RH
  (`rh_iff_band_rungs`), and the gauge theory on `S³` closes the loop: the Polyakov loop's mass ends the confined well at
  `D = 4`, the pole (`rung_confined_iff`, `ladder_loop`). Ramanujan's bound leaves one well (`ramanujan_one_well`; at level 167,
  `cusp_one_well_167`): no cusp form holds a metastable hole.
- **Bose condensation sits on the edges of the band.** The charged primon gas of `λ` converges exactly while its fugacity is
  below the small hole, the barrier between the two wells, and on that side it is the reciprocal of the hole's force
  (`RH.Hysteresis.gas_condenses_at_barrier`, `force_mul_gas`); the gas of the wave at `σ` condenses at `s = σ`, inside the strip
  exactly when its hole is metastable (`gas_strip`, `onset_in_band_iff`). A spectrum with the vacuum `q + 1` and the rest within
  Ramanujan's bound condenses onto the vacuum as it cools, in the sense of the Yang–Mills box's `RH.Condensation.Condensed`, with
  uncondensed fraction `(h − 1)(2√q/(q + 1))^(2n)`, the ratio of the band's ends (`vacuum_condenses`, `vacuum_purity`); and the
  winding mode of the gauge theory on `S³` condenses at the photon rung (`hagedorn_bose`).
- **Averaged over every flux, a network has no condensate and no metastable hole.** A `ℤ₂` flux on every edge of a network (the
  centre flips of the Yang–Mills box, on a graph) averages `det(x − A)` to the matching polynomial (`RH.FluxAverage.flux_average`,
  Godsil–Gutman, over any commutative ring). Heilmann and Lieb's half-plane theorem, the Lee–Yang theorem of the monomer–dimer gas,
  makes its roots real (`halfPlane`, `real_roots`), and their bound puts them in `[−2√k, 2√k]` for degree at most `k + 1`
  (`bound`, `root_bound`), with no arithmetic input. Joined to the band: for a network of degree at most `q + 1` every root of the
  flux average is real, inside Ramanujan's interval, with one well (`no_hole`), and the average is positive in the hysteresis band
  and at the vacuum (`band_free`, `no_condensate`); at level 167 for the graph under `B₂(167)` (`brandt167_no_hole`). Tom's
  receipts 316–317 found the first half on the Brandt networks in September.
- **One inversion, from the universe to the codes to `a + b = c`.** `r ↦ a²/r` exchanges the two horizons of any hole. The
  same map is the swap of the two sheets of Boyle and Turok's universe, the Frobenius swap `α ↦ q/α`, and the shift of a
  bit: the rows of OpenAI's one-bit tensor are exactly the characters of that swap
  (`RH.InversionPath.hole_is_inversion_character`). In the field with eight elements it is the twist that turns three
  Hamming codes into the Golay code, its transform is a Kloosterman sum, and each value counts the points of a curve within
  Hasse's bound (`golay_twist_counts_points`, `golay_twist_hasse`). On the modulus `−B/A` its quotient is the Frey curve of
  `A + B = C`, and in every odd characteristic the supersingular curves are exactly Frey curves at the roots of Deuring's
  polynomial (`frey_is_sheet_quotient`, `ss_cells_are_frey`). `RH.InversionPath.inversion_path` states the chain as one
  theorem of 44 parts.
- **The lattices from one bit.** Tensoring the bit `0, 1, 2, 3` times gives `ℤ`, `ℤ²`, `D₄`, `E8`, with `2, 4, 24, 240`
  shortest vectors, and the determinant is one exactly at three (`RH.CodeDescent.units_tower`, `latDet_eq_one_iff`). Three
  copies of `E8` glued by a twist form an even unimodular lattice of rank 24 with no roots, and the fivefold turn of `E8`
  is such a twist while its threefold and sixfold turns are not (`RH.Turyn.leech_from_three_E8`,
  `RH.InversionPath.fiveTurn_isTurynTwist`). Four copies on the corners of a square give an even lattice of rank 32,
  determinant ±1, no roots; the twist drops out; the same step builds `E8` from four planes; it repeats to rank `8·4ⁿ` with
  the shortest vector doubling each time; and its corner rule is the parity rule of four SU(2) fluxes meeting at a face of
  the four-dimensional lattice (`twist_drops_out`, `cA_plane`, `e8_tower_min`, `four_cubes_glue`). For every prime
  `p ≡ 7 mod 8` the quadratic residues give an even unimodular lattice of rank `p + 1`
  (`RH.PrimeLadder.qr_evenUnimodular`).
- **`E8` and Ramanujan's `τ`.** On every shell of `E8` the sum of `x₁⁸`, less its value for a round sphere, is `−(3/2)τ(n)`
  (`RH.LisiTriality.e8_defect_eq_tau_all`): the first way `E8` fails to be round is the cusp form `Δ`. `Δ` is `E8`'s theta
  series with a harmonic weight, and the Hecke operator `T(p²)` on it is the jitterbug motion between shells
  (`harmCoeff_eq`, `jitter_eq` in [TurokCmHartnollMp](Vendor/Whole/Dec18/TurokCmHartnollMp/)).
- **Waves on the modular table, and an answer to a question of Hartnoll and Yang.** Odd Maaß waves that are Hecke
  eigenfunctions at every prime exist, proved from Mathlib's definitions with no trace formula
  (`RH.BilliardBound.exists_hecke_wave`). The project has their Fourier coefficients, Hecke's recursion, the functional
  equation, the Euler product and the Rankin–Selberg pole, and proves that no such wave's `L`-function is a product of
  two shifted zeta functions (`RH.BilliardBound.HeckeWave.no_global_character`), the question of their equation (117).
  Under Ramanujan's bound for the wave, the mean of `cos 2θ_p` over the primes is `−½`, the Sato–Tate value
  (`RH.PrimeLayer.mean_cos_two_theta`).
- **A de Sitter vacuum, certified.** An eleven-field potential of M-theory has a minimum with positive energy, located by
  interval certificates (`exists_deSitter_minimum`). Its volume potential is the Hecke quadratic, and positive vacuum energy
  is "no real horizon" is `Re s = ½` (`vacuum_regime`, `RH.HartnollTurokVacuum.vacuum_selberg`). Its eight fluxes
  are the Hurwitz units `½(1 ± i ± j ± k)`, vectors of `E8`, and its fractional Chern–Simons period `−1/3` is the norm of a
  glue vector of `E8`
  (`RH.WallLattice.fluxes_in_E8`, `wall_period_eq_glue`).
- **A mass gap at every prime level, and what a gap is.** The walk on the supersingular elliptic curves modulo `p` has a
  vacuum and a gap, `2√ℓ/(ℓ+1) < 1`, in the definition the Yang–Mills transfer operator uses, for every prime `p` and
  every prime `ℓ ≠ p` (`RH.PictureJoins.brandt_hasRatio_every_level_supplied`). Between the two even unimodular lattices
  of rank 16 the gap is `691·t(p)`, proved for the lattices themselves (`RH.D16Rung.massGap_lattices_every_prime`). A step
  contracts everything off its vacuum by `r` exactly when it contracts the area spanned by every pair of states by `r²`
  (`eigen_ratio_iff_area` in [GrassmannLevels](Vendor/Whole/Dec25/GrassmannLevels/)). The gap is a boost against a
  rotation: `(q + 1) − λ = 2√q (cosh η − cos θ)` (`RH.BoostRotation.gap_eq`).
- **A mass gap in four dimensions on an explicit range, and a coarse theory that confines from every coupling.**
  Wilson's SU(2) lattice theory has a gap uniform in the volume for `β ≤ 2/5`, by charging each plaquette as one unit
  (`RH.PatchGap.uniformGap_two_fifths`). From any `β`, after enough doublings of the spacing, the blocked theory has
  the gap, the area law for the flux and the area law between two static charges (`RH.WeakCoupling.mk_uniformGapW`,
  `blocked_flux_area`, `blocked_charges`). Comparing it with Wilson's theory at weak coupling is open.
- **The mass formula divides the gaps.** For any reciprocal gluing of a genus of lattices, the numerator of Siegel's mass
  divides the product of the gaps (`RH.ShtukaMassLaw.mass_dvd_cuspDet`). At rank 16 that numerator is 691, which gives
  Ramanujan's congruence `691 ∣ 1 + p¹¹ − τ(p)` from reciprocity alone (`rank16_ramanujan`).
- **Entropy.** On every reversible walk the rate of the relative entropy is an explicit sum of squares, so the second law
  is an identity, and a gap is a lower bound on entropy production (`YangMills.Walk.hasDerivAt_R`,
  `loss_log_le_dissipation`).
- **The area law, and the Penrose process.** The Wilson loops of a class law on SU(2) obey an area law
  (`RH.WilsonLoops.wilson_area_law`), and at the coupling matched to a prime the string tension is
  `log((q + 1)/(2√q))`, the trivial eigenvalue over Ramanujan's bound. In two dimensions the cost of a centre twist falls
  with the area at that tension (`RH.PenroseProcess.torus_stiffness_le_tension`). In four dimensions, at every coupling,
  every rectangular Wilson loop is bounded by a power of one number, the stiffness of a time sheet, and that number is the
  share of a black hole's mass that the Penrose process can mine (`RH.PenroseProcess.wilson_le_mined'`, on the
  Tomboulis–Yaffe inequality, proved here on the lattice of OpenAI's statement).
- **The light cone of a prime.** `Re s = ½` holds exactly when `p^s + p^(1−s)` is real with square at most `4p`: the mode
  is inside the light cone, with no boost (`RH.LightCone.re_half_iff_confined`). Inside the cone the sum of a wave over the
  covers of a universe grows no faster than the wave decays (`RH.PrimeLayer.cone_iff_balanced`). The zeta function is its
  first layer times deeper layers that are analytic down to the critical line, so a zero right of the line is a zero of
  the first layer alone (`firstZeta_zero_iff`).
- **A shtuka over ℚ.** A candidate definition: a lattice changed at one prime, balanced in degree with infinity as a
  place, with a Frobenius equation. It holds with no hypothesis at ranks 2, 4 and 8 (`RH.HurwitzShtuka.doubling_run`,
  `RH.AbsoluteShtuka.e8Shtuka`). The Frey curve's discriminant is the unbalanced case, and Szpiro's inequality is the
  bound on its imbalance (`frey_szpiro_legs`).
- **The faces of the associahedron count the Hecke gap.** The associahedron is the polytope of tree scattering for
  `Tr φ³` in Arkani-Hamed's programme, and its faces are the dissections of a polygon. For every `q ≥ 0` and every `n`,
  `Σ_F (q − 1)^{dim F}` over the faces of the associahedron of the `(n + 3)`-gon is the `n`-th moment of
  `q + 1 − 2√q cos θ`, the vacuum eigenvalue of a Hecke step less that of matter, under Sato and Tate's measure
  (`RH.PositiveGeometry.faces_weight_eq_moment`); over a finite field the left side counts the points of the tori of
  its faces (`tori_eq_moment`). On the Hurwitz quaternions the count is exact, with no hypothesis: for every odd prime `p`
  and `n ≤ 5`, `Σ N(x − 1)ⁿ` over the `24(p + 1)` quaternions `x` of norm `p` is `24(p + 1) Σ_F (p − 1)^{dim F}`
  (`sum_nrm_sub_one_pow`). At `n = 6` the two differ by exactly `24 a(p)`, `a` the coefficients of an eigenform of weight 8
  on `Γ₀(2)`, the first cusp form there is (`sum_nrm_sub_one_pow_six_form`).
- **The amplituhedron.** Arkani-Hamed and Trnka's tree amplituhedron as a definition (`RH.PositiveGeometry.amplituhedron`),
  and three theorems about it. It is a set of `k`-planes, for every `k`, `m` and `n ≥ k + m`, from the positivity of the maximal
  minors of the external data alone (`finrank_of_mem`). Locality from positivity: the brackets `⟨Y i i+1 j j+1⟩`, where the
  planar amplitude has its poles, are nonnegative on it (`bracket_four_nonneg`). For a polygon the canonical form is the same
  for every triangulation (`Tri.form_eq`).
- **The amplitude is the residue of the wavefunction of the universe.** For every tree diagram, the flat-space cosmological
  wavefunction of Arkani-Hamed, Benincasa and Postnikov, the sum over nested pieces that the cosmohedron organises, has residue
  `∏ 1/(y² − E²)` over the edges at total energy zero (`RH.PositiveGeometry.Diagram.residue_tendsto`).
- **The cosmohedron is a polytope, and its faces are the Matryoshkas.** The polytope of the cosmological wavefunction, from the
  inequalities of Ardila-Mantilla, Arkani-Hamed, Figueiredo and Vazão (2026) with one choice of their constants, for every
  `n ≥ 1` and `0 < ε < 1/(n + 2)⁵`: it is the convex hull of finitely many points (`RH.PositiveGeometry.Cosmo.cosmohedron_eq_convexHull`),
  and its faces, ordered by inclusion, are the nested polygons of the `(n + 2)`-gon, reversed (`cosmohedron_faces`). The proof is
  not the paper's: with this choice the correction term counts the pairs of vertices a subdivision separates (`sum_bfun`), and
  tight inequalities uncross by the algebra of sets.
- **Arkani-Hamed's poles are Penrose's light cone.** On the twistors of two points of space-time the bracket `⟨i i+1 j j+1⟩`,
  the amplituhedron's boundary bracket at `k = 0`, is the interval between the two points, times a factor from the light rays
  chosen (`RH.PositiveGeometry.bracket_eq_interval`), so it vanishes exactly when one light ray joins them
  (`bracket_eq_zero_iff`). The propagator left by the wavefunction of the universe is one over twice the same interval
  (`amp_eq_interval`). For positive real data, signature `(2, 2)`, the interval is never zero (`positive_never_light`).
- **Every tree diagram is a bench of Penrose's lenses.** Take a triangulation of a polygon, that is a tree diagram of
  `Tr φ³`, and put at each vertex a thin lens of power 2 less the number of triangles there, at unit distances. Every
  ray comes back upside down (`tri_bench`), and a ray that leaves the axis meets it again only after the whole turn
  (`tri_focus`). These diagrams are exactly the whole-number points of the positive Grassmannian `Gr(2, n)` with
  boundary minors 1 (`exists_unique_tri`; Conway and Coxeter's friezes of 1973, read as optics). The powers add up to
  `6 − n`, the sign of the angle excess of the triangle `(2, 3, n)` (`total_power_eq_excess`). With `n` equal lenses
  the power is `2 − 2cos(π/n)` (`regular_bench`); at `n = 5` it is `1/φ²`, and Penrose's tiles inflate by that focal
  length (`inflate_focal`). Frobenius turns or scales every lens of these benches: the corner with `t` triangles, the
  matrix `[[t − 1, 1], [t − 2, 1]]`, has order dividing `p + 1` or `p − 1` mod `p` by the Legendre symbol of `t² − 4`,
  as over the reals it turns or scales by the sign of `t² − 4`, and the trace of a partial bench is a difference of two
  Plücker coordinates of the amplituhedron point (`frob_root`, `corner_frob`, `tri_bench_trace`, `amplituhedron_frob`).
  Through the companion matrix it is Lucas's congruences of 1878, `p ∣ F(p ∓ 1)` (`lucas_frob`, `fib_frob`); the
  corners with 0, 1 and 3 triangles all turn at `p` exactly when `p ≡ 23, 47 (mod 60)`, by quadratic reciprocity
  (`three_inert_iff`, `three_corners_turn`), and at 167, one of those, the corners with 4, 5 and 6 triangles scale
  (`corners_turn_167`, `corners_scale_167`). In a row the lenses' quadratic form has exactly one negative square, the
  bench's one focus: the frieze's ground ray makes the ring closed with the bench's sign `−1` positive semidefinite,
  with the ray as its null vector (`RH.LensIndex.tri_index_one`, `picone`, `row_form_ge`). Every Plücker coordinate of
  the triangulation's point of `Gr(2, n)` is at most `F(n − 1)`, attained by the zigzags (`tri_plucker_le_fib`,
  `fib_attained`). Its determinant is `−1`, the sign of the bench, and `(−1)^m` taken `m` times around, with `m`
  negative squares (`RH.LensDet.row_det`, `lap_det`). For every chain of lenses the negative squares are the times the
  ray crosses the axis, the discrete Morse index (`RH.LensSturm.chain_index`; Jacobi and Sturm), and raising the powers
  lowers it, from `m` to `0` on the row taken `m` times around (`shift_antitone`, `lap_index_moves`); the tree's
  Frobenius lemmas are one rule, with `√−2` split at `p ≡ 1, 3 (mod 8)` new (`RH.LensCM.sqrt_neg_two_split`).
- **The Grassmannian.** The Grassmann–Plücker relations for the maximal minors of a matrix over any commutative ring
  (`RH.GrassmannJoin.grassmannPlucker`), and the Euler product over a set of primes as the alternating sum, over the
  Grassmannians `Gr(k, S)`, of the trace of one torus element (`eulerDet_eq_sum_trace_compound`). A proof of the `m = 4`
  positive-geometry conjecture for the amplituhedron, with a Lean library, was posted on 24 December 2026; the project
  proves that the library's main theorem holds of any true statement (`RH.AmplituhedronCheck.exists_foundations_iff`),
  that one relation displayed in the paper is not the Plücker relation (`henry_relation_fails`), and the lemma that
  relation was for (`interior_zero_loop`). The amplituhedron's Grassmannians are lattices: six Fomin–Zelevinsky mutations
  take the seed of `Gr(3, 8)` to `E₈`, whose companion is the `E₈` lattice, determinant 1 and 240 roots; `Gr(4, 7)` is `E₆`;
  `Gr(4, 8)` and `Gr(3, 9)` are the elliptic `E₇^(1,1)` and `E₈^(1,1)` (`gr38_typeE8`, `gr38_lattice`, `gr47_typeE6`,
  `gr48_elliptic_E7`, `gr39_elliptic_E8`). Triality is the shift by two of the six columns of `Gr(3, 6)`, and Lisi's `E₈`
  triality is that shift on each `D₄` (`lisi_tri_eq_rot2`); `Gr(3, 8)` is two `Gr(3, 6)` and a seam, `E₈` two `D₄` glued, and
  triality turns the three glue classes, `240 = 48 + 3 · 64` (`halves_D4`, `glueClass_tri`, `glue_root_counts`); up the
  ladder `Gr(3, b + 4)` the determinant of the all-plus form repeats with period 6, `1, 3, 4, 3, 1, 0`, through `A₂, D₄, E₆,
  E₈` and the elliptic form (`ladder_periodic`, `ladder_det_mod6`). Each six more particles add `E₈ ⊕ U ⊕ U` orthogonally, so the rungs
  `Gr(3, 6χ + 2)` are the frame lattices `E₈^χ ⊕ U^(2χ−2)` of elliptic surfaces (`ladder_step`, `frame_step`), and for `χ = 1` the map is proved:
  eight points of the plane give the rational elliptic surface, whose frame is the `Gr(3, 8)` lattice and whose lines through three of the points
  are its 56 Plücker coordinates (`gr38_is_frame`, `plucker_roots`). The ladder is also a ladder of singularities: for every `b` the Milnor lattice
  of `z² + x³ + y^(b+1)`, Sebastiani and Thom's tensor product of the Seifert forms of `A₂` and `A_b`, is the seed's form up to the signs
  `(−1)^(i+j)` (`milnor_ladder`), so `x³ + y², …, x³ + y⁵` are `A₂, D₄, E₆, E₈`, `x³ + y⁶` the simple elliptic one and `x³ + y⁷` Arnold's `E₁₂`
  (`milnor_base`, `milnor_det`); the `E₈` singularity's lattice is the lattice of the 120 unit icosians, and Klein's invariants of the icosahedral
  group satisfy its equation, `T² + H³ = 1728 f⁵` (`milnor_icosian`, `klein_relation`). Gompf's nucleus decomposition `E(n) = N(n) ∪ M(2, 3, 6n − 1)`
  is proved on second homology for every `n`: the nucleus `[[0, 1], [1, −n]]` and the Milnor lattice of `Σ(2, 3, 6n − 1)`, which is
  `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(n−1)`, glue to a unimodular form of rank `12n − 2` and signature `(2n − 1, 10n − 1)`, even exactly for even `n`, and for `n = 1`
  it is the lattice of `Bl₉ℙ²` (`milnor_frame_all`, `gompf_split`, `gompf_det`, `gompf_one`); the smooth decomposition needs 4-manifolds Mathlib does not have.
- **One engine under two families of proofs.** OpenAI's proofs and Alpöge's run on the same object, a price on tensors
  placed at points of the plane, and the two prices charge the same width (`RH.PictureJoins.width_eq_w844658`). More on this
  below.
- **The Weil form is the length of a cohomology group on the project's surface.** The project models OpenAI's rank proof on
  `C × C`: the graphs of Frobenius with their numbers `2 cos(jθ)`, their intersection over ℤ as the common quotient mod `pᵏ`,
  and every prime glued into one modification with ∞ as a leg (`RH.BsdRank.graphNum_two_cos`, `commonQuotient`,
  `quotShtuka`); on windows its Riemann–Roch is `χ = h⁰ − h¹ + h²` with `h¹` the Weil form (`RH.RiemannRochAttack.chiW_eq`).
  OpenAI's *Synthetic arithmetic cohomology I* gives that surface complexes whose `H¹` has a length. Joined: the project's
  `W_x(g)` is twice that length and its `χ` twice OpenAI's (`RH.SyntheticRR.weilForm_eq_zeroSum`, `riemannRoch_window`,
  `h1W_eq_two_len`, `chiW_eq_two_chi`), and a window glued to its translate by `j log q` weights each zero of `ζ` by the
  `j`-th Frobenius graph number at the angle `γ log q` (`h1_echo_graph`). So Weil positivity is the nonnegativity of a length,
  the step that on `C × C` is free. OpenAI's proof of its `Spectral.Zeta` now compiles in this tree (`BSDSpec.SAC.result`,
  3,381 modules, standard axioms), so the joins hold with no hypothesis (`RH.SyntheticRR.exists_cohomology`,
  `riemannRoch_window_unconditional`, `h1_echo_graph_unconditional`); their construction takes the zeros on the line as an
  input, so this is not a new proof of RH.
- **Ramanujan, Hilbert–Pólya and the Grassmannian gluing on that `H¹`.** Frobenius at `q` is one flow on OpenAI's seams, and
  the project's Hecke operator is `√q` times its two shifts by `± log q`, multiplying the transform by `q^z + q^{1−z}`
  (`RH.SyntheticRR.laplace_seamOf_heckeW`). The flow is unitary on `H¹`, its eigenvalue at the zero `½ + iγ` being `e^{iuγ}`,
  and conversely a flow that preserves the zero sum puts every zero on the line, proved with no RH
  (`h1_flow_isometry`, `riemannHypothesis_of_flowInvariant`): Hilbert–Pólya's mechanism. The Hecke eigenvalue at each zero is
  `2√q cos(γ log q)`, so `ℓ H¹(T_q v) ≤ 4q ℓ H¹(v)` and the Frobenius graphs are positive (`ramanujan_zero`, `ramanujan_h1`,
  `ramanujanAt_of_zeta`): the project's Ramanujan bound read off `H¹`. The generator of the flow is built as an operator: multiplication by the
  ordinates on `ℓ²` over the zeros, self-adjoint for Mathlib's unbounded adjoint, generating `e^{iuA}`, with the zeros exactly
  `½ + i` times its eigenvalues (`RH.SyntheticRR.generator_isSelfAdjoint`, `hasDerivAt_flowOp`, `zeros_iff_eigenvalue`), and
  that `ℓ²` is the completion of `H¹`: complex pulses are dense in it, real pulses in its conjugate-paired half
  (`h1Span_dense_sac`, `realSpan_closure_sac`). It is Laugesen's Dirac operator on every finite set of simple zeros, the
  unit vector at `ρ` going to his eigenfunction over `√|Ξ′(γ)|` (`lap_hp`, `dirac_lap`), and the two splits meet: the
  real half given by pairing each zero with its conjugate is neutral for his Krein form, because conjugate zeros carry
  opposite Krein signs (`kreinSign_zconj`, `paired_krein_neutral`). For every Artin `L`-function OpenAI's formula gives the
  same self-adjoint operator over (character, zero) (`artin_isEigenvalue_iff`); for an even Dirichlet character Laugesen's F
  series is `F_χ(t) = e^{t/2} θ_χ(e^{2t})` with `Λ(s, χ) = N^{−s} ∫ F_χ(t) e^{(s−½)t} dt` (`completedLFunction_eq_integral`), and
  the eigenvalues of the operator of `χ`, the real zeros of `F̂_χ` and the zeros of the Artin `L`-function of `χ` on
  `Gal(ℚ(ζ_N)/ℚ)` are one set (`RH.SyntheticRR.DirichletF.meet`). OpenAI's own Artin order of `χ`, built from their Euler
  factors at the absolute values of `ℚ̄`, is the order of `L(χ, s)` in the strip, so the χ-block of their Artin operator of
  `ℚ(ζ_N)` is the operator of `χ` (`RH.SyntheticRR.ArtinBridge.order_galRep`, `chiBlock_eq_chi_operator_sac`). For an odd
  character the odd theta series `Σ χ(n) n e^{−πn²x/N²}` gives the same transform, so one F series serves every `χ ≠ 1`
  (`RH.SyntheticRR.DirichletF.completedLFunction_eq_integral_Fser`, `chiBlock_F_series_all_sac`). For every representation `ρ`
  of every Galois `Gal(K/ℚ)`, OpenAI's Artin order is the order of Alpöge's Artin `L`-function, so the `ψ`-block of the
  operator is `ψ(1)²` copies of the operator of Alpöge's `L(ρ_ψ, s)` (`RH.SyntheticRR.ArtinAlpoge.order_eq_alpoge`,
  `psiBlock_eq_alpoge_sac`). On the shtuka with the primes as legs, each leg's Euler factor is the alternating sum over the
  Grassmann levels of Frobenius on the Plücker coordinates, `Σ_k (−1)^k z^k tr ∧^k ρ(Frob)`
  (`RH.SyntheticRR.ArtinLegs.eulerFactor_levels`), and for a real primitive `χ` the explicit formula is a trace formula on the
  χ-block: χ's Weil form, the Frobenius traces `χ(p^j) log p` at the legs and the arch term at `∞`, is the sum over the χ-block
  of OpenAI's Artin operator weighted by their multiplicity (`weilFormL_eq_chiBlock`; `ℚ(i)`, `ℚ(√−3)`, `ℚ(√5)`). For a
  complex primitive `χ` the functional equation pairs `χ` with `χ̄`, and twice χ's Weil form (comb `Λ(n) Re χ(n)`, two
  archimedean factors) is the sum over the χ-block plus the χ̄-block (`RH.SyntheticRR.ArtinPair.weilFormL_eq_chiBlocks`). The
  amplituhedron's two positivities are the critical line on a block: real ordinates on the moment curve are positive external
  data, and a window's trace-formula weights `mult · ĝ(γ)²` give a totally nonnegative `C`, so every finite piece of every
  block is a point of the amplituhedron of its own zeros, `C · Z` the Hankel matrix of the window's spectral measure, with
  nonnegative locality brackets (`RH.SyntheticRR.BlockAmplituhedron.block_amplituhedron`, `block_bracket_four_nonneg`). Its
  canonical form, the tree's `Tri.form` on the conic through the zeros, is the fan over the dual polygon, every pole an edge
  (`RH.SyntheticRR.BlockCanonical.canonical_eq_dual`); at a window's moment point every edge is a moment of a quadratic that is
  `≥ 0` at the zeros, so the canonical form of every block is positive (`block_canonical_pos`). At
  `m = 4` the piece spans the cyclic polytope on the degree-4 moment curve; each facet is the moment of the quartic vanishing at two
  pairs of consecutive zeros, which keeps one sign at the other zeros (Gale's evenness), so the window's moment point lies strictly
  inside it (`RH.SyntheticRR.BlockCanonicalFour.block_facet_pos`); the `m = 4` canonical form of five zeros is `1/(∏ w · V₅) > 0`, and of any number of zeros it is a closed-form sum over the boundary facets, each flag term of which carries its facet's sign: Lagrange interpolation writes every BCFW simplex as a signed sum over its faces, the interior faces cancel, and Gale's evenness on the boundary triangles gives the signs (`RH.SyntheticRR.PositiveFour.block_canonical4_pos`, `facetSum_pos`); the point is the `k = 1` row of the block's Hankel point in `A_{N+1,1,4}`, and the `M(1)` dividing every flag term is at most χ's Weil form (`RH.SyntheticRR.CanonicalPoint.block_point_canonical`, `chi_Mo_one_le_weilFormL`). Axes
  glued along a Dynkin tree by unit seams have `χ`
  equal to the lattice's determinant: `1` on the `E₈` tree, the `Gr(3, 8)` seed form, and `4` on the `D₄` star, each
  `Gr(3, 6)` half (`chi_E8_tree`, `det_A38`, `chi_D4_star`).
- **One half: the leg balanced at `∞`, the critical line, and the sphere between the horizons.** Give the form at `∞` of a leg
  of index `N` the scale `|N^{−s}|²` of the Dirichlet weight. BSD's common quotient, the Čerednik–Drinfeld shift and Beal's
  flags are each balanced with `∞` as a leg exactly when `Re s = ½` (`RH.HalfBalance.quot_balanced_iff`, `cd_balanced_iff`,
  `flags_balanced_iff`); with the covers' weight `N^{−u}/√N`, exactly when `Re u = 0` (`cover_balanced_iff`). At the radius
  `r = 1/(2|N^{−s}|)` of the Euler variable the mirror `s ↦ 1 − s` is the inversion `r ↦ a²/r` of the vacuum hole
  `M = (N + 1)/4`, `a = √N/2`, which swaps its horizons `½` and `N/2`; `r = a` exactly on the line (`one_half`). The balanced
  length `N^{−1/2}` is the inverse of the edge of the star with `N` legs, the `Gr(3, 6)` seed at `N = 3` (`gr36_edge_balance`).
  Each statement substitutes the scale into a balance proved where the leg is built; the scale is put in, not derived.
- **The eight of `E₈`: three colours and time, each with a sign, and the projection into time.** In each `D₄` of
  `D₄ ⊕ D₄ ⊂ E₈` the three legs of the `Gr(3, 6)` star are colours and the centre, moved by its legs, is time. The result is eight
  mutually orthogonal roots, `colour ± c` and `time ±`; Lisi's triality turns the colour planes `C₀ → C₁ → C₂ → C₀` and fixes the
  time plane (`RH.ColourTime.eight`). The centre itself is `(time − white)/2`, its shadow on the colours along `(1, 1, 1)`, and
  it measures the `(111)` layer of `RH.ColourStack`'s crystal (`lift_dot_node_height`). The triality average is the orthogonal
  projection of `ℚ⁸` onto the four directions `time ±` and `(111) ±`; it sends each colour to a third of the `(111)` axis, and
  on its kernel, the colour charge, triality turns by `120°` (`four_of_time`). `E₈` is positive definite, so this time is
  Euclidean; that the image is observed spacetime is a reading. Wired: the colour cycle is the `Gr(3, 6)` column shift
  (`colour_cycle_is_column_shift`), the glue roots carry both signs (`glue_signs`), and every shell of `E₈` is colour-blind
  (`colour_blind`, on `sum_e8ShellDbl_tri`).
- **The gap of the 4D lattice is one box condensing at its own temperature.** The one input of the uniform gap,
  `RH.OneBox.SmallBox N β`, is up to constants the statement that one box puts almost all of its thermal weight at the
  period `L₀` on one state, a condensate, and no longer sees the centre flips through its three planes: the electric flux weight
  is the average of `1 − Z_g/Z` over the seven flips (`RH.Condensation.fluxFrac3_eq_seen`), a condensate of fraction `1 − ε`
  makes the defect at most `2ε` and a defect `u` forces a condensate of fraction `1 − u` (`defect_le_of_condensed`,
  `condensed_of_defect`), so `uniformGap_of_condensed` and its converse `condensed_of_smallBox`. A restatement of the open
  input, not a weaker one; a box of fixed side keeps seeing the flips at weak coupling (`fixed_box_fails`), so the box must grow.
- **Blocking keeps the box condensed, in purity; exactly so in two dimensions.** The one-step hypothesis restated in the box's own
  terms: `RH.BoxPurity.PurityStep ω ω' C n₀` asks that the fine theory's box `2m + 2` be at most `C` times as impure as the blocked
  theory's box `m + 1`. A chain of such steps from Wilson's weight at `β` to a flat weight gives `SmallBox N β` and the gap, with
  constants that may be anything finite and may depend on `β` (`smallBox_of_purityChain`, `uniformGap_of_purityChain`); along the
  Migdal–Kadanoff flow the hypothesis is `MKPurity hβ` (`uniformGap_of_mkPurity`). In two dimensions two steps of `ω` are one step of
  the blocked weight, so the 2D box defect of `ω` at `2p` equals that of `dec2 ω` at `p` (`purityStep2D`): the step with `C = 1`. What
  is asked in four dimensions is no loss of exponent per step: blocking may not raise the mass in physical units. Open.
- **The big table and the small table are one box, up to the heat of the step.** In four dimensions, after bond moving, the box
  of side `2L₀` with a weight `ω` has exactly the partition function and the defect of the box of side `L₀` with the blocked weight
  `mkStep ω` (`RH.SameTable.moved_eq`, `movedDef_eq`, from the tree's `decimation`; the box `2t × 2a × 2b × 2c` is the small box with
  every link cut in two, `fine_eq`). The true big box differs by the free energy bond moving gives up, `loss ≥ 0`, and
  `1 − defB ω (2L₀) = e^{−(loss(2L₀) − 2 loss(L₀))}(1 − defB (mkStep ω) L₀)` (`fine_defect`): heat additive in the period cancels from
  the defect (`sameTable_iff`, `purer_iff`). The flow from Wilson's weight reaches a weight within `e₀` of the constant, whose box is
  pure to `1536 e₀ < 1/80` (`exists_entry`, `defB_le_of_near`), so the gap of the 4D `SU(2)` lattice at `β` follows from `K`
  inequalities between explicit finite-dimensional integrals, one per blocking step (`uniformGap_of_purer`, `uniformGap_of_heat`), and
  the box that condenses is the one at the temperature `1/2^{K+1}` of the crossover (`condenses_at_entry`). Open: those inequalities,
  which are ym_gap's `CompressionAt` for this weight; its `D_sandwich_sharp` shows two-sided bond-moving bounds cannot give them.
- **One root for both targets: every state above the vacuum is past extremal.** A step with a vacuum, read at `q`, makes a state
  of value `l` the hole of value `(q + 1) l / vac` and spin `√q/2`; the vacuum itself is the photon `q + 1`, the one state with two
  horizons (`RH.PastExtremal.Step.vacuum_two_horizons`). The root asks that every other state be in the band, no two horizons
  (`Step.Root`), or strictly, none (`Step.StrictRoot`). Three instances. Proved on the network of curves: every half-step family
  with the Ramanujan bound, so the supersingular curves of every prime level `p` with the step at every prime `ℓ ≠ p`, no hypothesis
  left (`brandt_root`, `every_level_root`). Root I's `RamanujanPetersson` is the root on the odd Hecke waves, vacuum the constant of
  value `p + 1` (`rp_iff_root`). The volume-uniform gap of the 4D `SU(N)` lattice is the strict root at one `q` in every large
  volume (`uniformGap_iff_root`), proved for `SU(2)` up to `β = 2/5` and every `SU(N)` up to `β = 1/14` (`root_two_fifths`,
  `root_fourteenth`). The two open instances restate the tree's `rp_iff_band` and `uniformGap_iff_past`; what is new is that they are
  one statement with a proved case, uniform over the primes on one side and over the volumes on the other. Not covered:
  `WaveZerosOnLine`, `LimitsAreArea`, `ContinuumCore` and Root II.
- **The network's root carried over: to the lattice through one box, to the waves through closure.** At the coupling matched to
  `q`, one `SU(2)` link has exactly the network's ratio `2√q/(q + 1)` (`RH.PastExtremal.link_is_network`): the matched coupling is
  built from `SU(2)`'s one-link law, so the bridge is structural for the unit quaternions the network is made of. Every state above
  the vacuum of the `SU(2)` lattice, in every volume, then has at most the network's ratio to the fourth power (`excited_at_network`),
  and if one box of side `L₀` pays the vacuum's share for a ratio below the network's, the lattice is a strict root at `q` at every
  side from `2L₀` (`su2_root_of_box`, `su2_root_of_orbits`). For `SU(N)`, `N ≥ 3`, the same holds with the quark's link as the ratio
  (`colour_root_of_orbits`, `exists_matched`); there the match is a number only, and the network behind it would be the definite
  `U(N)`, whose root is the open Hecke-root condition of `RH.GLnPolarized.Compact.zeros_on_line_of_unitary`. To the waves the root
  passes through closure: the band is closed, so a wave whose `λ_p` is a limit of network values at `p` is a root there, and if every
  wave is, `RamanujanPetersson` holds (`wave_root_of_network_limit`, `rp_of_network_limits`); if the network's values fill the band
  (`NetworkDense`) it is an equivalence (`rp_iff_network_limits`). Open: the one-box inequality at weak coupling, `NetworkDense`,
  and the `U(N)` network.
- **The one box at the network's ratio, and the network filling the band from Serre's moments.** For every `SU(N)` and `β ≥ 0`,
  one box of side `L₀` with defect `u`, `80u < netRatio(q)^{L₀}`, makes every side `L ≥ 2L₀` a strict root at `q`
  (`RH.PastExtremal.root_of_box_defect`); from a condensate of fraction `1 − ε` with `160ε < netRatio(q)^{L₀}`, the same and the
  volume-uniform gap (`root_of_condensed_box`, `uniformGap_of_condensed_at`; at the matched coupling of `SU(2)` with the
  excitations bounded by the network, `matched_root_of_condensed_box`). As the coupling weakens the demand tends to `160ε < 1`,
  the tree's own `uniformGap_of_condensed_box`. On the waves' side, `NetworkDense` follows from Serre's moments
  (`networkDense_of_serre`): the step `√mᵢ countᵢⱼ/√mⱼ` is symmetric by Eichler's balance (`symStep_isHermitian`), its eigenvalues
  other than the vacuum's are network values (`netEig_mem`), and if their normalized moments tend to those of Serre's law
  (`RH.HeckeAngleLaw.plancherel`), Weierstrass and the law's positivity put a network value within any distance of every point of
  the band (`dense_of_moments`). So with `SerreMoments p` at every prime, `RamanujanPetersson` holds exactly when every wave's
  `λ_p` is a limit of network values (`rp_iff_of_serre`). Open: `SerreMoments`, the trace asymptotic of Eichler's formula at every
  level, which the tree has at 167 and at `m = 2, 4` on the certified levels; and the condensed box at weak coupling.
- **The trace of the supersingular step is bounded independently of the level.** At every prime level `p ≥ 5` and every prime
  `ℓ ≠ p`, the Ramanujan network that `RH.FltInputs.ramanujan_every_level` builds has `Σᵢ countᵢᵢ ≤ (ℓ + 1) · deg Φ_ℓ(X, X)`
  (`RH.PastExtremal.TraceBound.every_level_trace_le`, `trace_le`). A diagonal entry counts places `W` of the degeneracy roof
  `k(j(q), j(q^ℓ))` over `(x, x)`; each puts `j(x)` on the diagonal of the modular curve, `Φ_ℓ(j(x), j(x)) = 0` in characteristic
  `p` (`diag_root`, from the FLT body's `ModularPolynomialData.eval_jqNModC_mul_eq_zero` evaluated at `W`); the diagonal keeps its
  degree mod every `p` (`diagPoly_map_ne_zero`, its leading coefficient a unit); and at level one a supersingular place is
  determined by its `j`-value (`ss_evalAt_injOn`, from the moduli-point counts at level one). The network has about `p/12` classes,
  so the normalized trace tends to 0: the first of Serre's moments, the law's mean. Open: the higher moments, `Tr T_{ℓ^m}`.
- **The Hecke relation for the modular polynomials, and Serre's law for the supersingular networks.**
  For every prime `ℓ` and `m ≥ 1`, `Res_Z(Φ_ℓ(X, Z), Φ_{ℓ^m}(Z, Y)) = Φ_{ℓ^{m+1}}(X, Y) · Φ_{ℓ^{m−1}}(X, Y)^c` in `ℤ[X][Y]`,
  `c = ℓ + 1` at `m = 1` and `ℓ` after (`RH.PastExtremal.HeckeRelation.resultant_eq`): `T_ℓ T_{ℓ^m} = T_{ℓ^{m+1}} + ℓ T_{ℓ^{m−1}}`
  as an identity of modular polynomials. From the FLT body: `Φ_{ℓ^{m+1}}` divides the resultant
  (`ModularPolynomialData.dvd_resultant_of_mul`); at `j(q)`, sent by `q ↦ q^{ℓ^{m+1}}` into the cyclotomic Laurent series, every
  fibre splits over the cosets (`minpoly_jqN_map_eq_prod_slots`), and a level-`ℓ` coset followed by a level-`ℓ^m` coset is a
  level-`ℓ^{m+1}` coset or backtracks to a level-`ℓ^{m−1}` one (`HeckeCoset.compose`, three cases, Mathlib only); every `Φ_N` is
  irreducible (`phiIrreducible_all`), so the quotient is a power of `Φ_{ℓ^{m−1}}` and the degrees fix the exponent. The square
  levels: `Φ_N(X, X)` is a nonzero integer polynomial at every `N ≥ 2` (`SquareDiag.diagPoly_ne_zero`, `j(q^N) = j(ζ^{ab}q^{a²})`
  only at `N = 1`), so it keeps its degree mod every prime above its leading coefficient. On the spectral side, `SerreMoments q`
  follows from the traces of the Hecke polynomials alone (`serreMoments_of_trace`: `Tr p_k(count)/h → [k even]`, by the spectral
  theorem, the Hecke polynomials as a basis, and the vacuum's multiplicity `o(h)`), and those from bounded loops of the cyclic
  matrices `c_m` (`trace_limit_of_loops`, `p_{k+2} = c_{k+2} + p_k`); on the supersingular networks of every level, with
  `h ≥ (p − 1)/12` classes (`card_ssPlaces_ge`), `SerreMoments ℓ` holds once a loop of `c_m` sits at a root of `Φ_{ℓ^m}(X, X)`
  (`SupersingularSerre.serreMoments_of_cycDiag`). That diagonal follows from the relation read mod `p` on the supersingular
  roots: the root-multiplicity matrices `N_k(y, x) = mult_{j(y)} Φ_k(j(x), Y)` satisfy `N_{ℓ^m} N_ℓ = N_{ℓ^{m+1}} + c N_{ℓ^{m−1}}`
  (`HeckeMatrix.nmat_rel`), so `N_{ℓ^m}` is the cyclic matrix `c_m` of `N_ℓ` (`nmat_eq_cycMat`), and `SerreMoments ℓ` holds once
  the network's entry is the root multiplicity of `j(y)` in `Φ_ℓ(j(x), Y)` at every large level (`serreMoments_of_entryMult`,
  `cycDiag_of_entryMult`). That entry is proved (`EntryMult.entry_eq_rootMult`): along `κ(j) ⊂ κ(j, j_ℓ)`, `ord_W(j_ℓ − j(x))` is
  `e_β(W)` over `x` and `0` elsewhere, the norm formula sums it to `ord_y N(j_ℓ − j(x))`, the roof is `κ(j)(j_ℓ)` of degree
  `ℓ + 1` with minimal polynomial `Φ_ℓ(j, T)`, and `ord_y` of a polynomial in `j` is its root multiplicity at `j(y)`. So
  **Serre's law holds for the supersingular networks** (`EntryMult.serreMoments_supersingular`): for every prime `ℓ`,
  `SerreMoments ℓ`, with no hypothesis.
  Wired (`Dec28/SerreLaw/Joins.lean`): Eichler's trace limit `Tr p_k(T_ℓ)/h → [k even]` on the networks
  (`traceLimit_supersingular`); the closed walks `Tr T_ℓ^{2k}/h → ℓ + 1, (ℓ + 1)(2ℓ + 1)`, and at `ℓ = 2` the thesis's
  measured `87, 543` (`walks_six_two`, `walks_eight_two`, against `Theorem_YM2.tree_walks_q2_len*`); the Ihara zeta's
  closed cycles `N_m/h → 0` (`iharaCycles_small`: the networks' normalized Ihara zeta tends to the tree's); `NetworkDense`
  and `closure (networkVals ℓ) = band` at every prime; and the thesis's continuum limit, stated there as `True` by `rfl`,
  as a theorem: `SerreMoments q` with the closure equal to `RamanujanBand q` (`continuumLimit_genuine`, at `q = 3`
  `continuumLimit_three`).
  Two primes at once (`Dec28/SerreLaw/Coprime.lean`): at coprime levels the Hecke relation has no backtracking term,
  `Res_Z(Φ_M(X, Z), Φ_N(Z, Y)) = Φ_{MN}(X, Y)` over `ℤ` (`resultant_coprime`, from the FLT body's `dvd_resultant_of_mul` and
  `ψ(MN) = ψ(M)ψ(N)`). Mod `p` the roots of `Φ_{q^a}(j, Y)` at a supersingular `j` stay supersingular (`ss_roots_pow`), so
  `N_{r^b} N_{q^a} = N_{q^a r^b}` on the classes (`nmat_mul`) and `c_a(T_q) c_b(T_r) = N_{q^a r^b}ᵀ` on the networks
  (`cycMat_mul_eq`), whose trace is at most `ψ(q^a r^b) · deg Φ_{q^a r^b}(X, X)` at every level (`trace_nmat_le`). So for primes
  `q ≠ r`, `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]` (`pairTrace`): walks alternating steps at two primes close up as on the
  product of the two trees. That is the content of the thesis's `ss_fixedPair_limit` at `q ≠ r` (its `V_{q^a}` is `c_a(T_q)`), a
  `sorry` there. **The joint law** (`Dec28/SerreLaw/JointLaw.lean`, `jointLaw`): the two steps are symmetrized by one diagonal
  (the FLT body's masses `1/w(x)` are the same at every prime) and commute, so they have an orthonormal basis of joint
  eigenvectors (`exists_joint_basis`, from Mathlib's joint eigenspaces). On it the traces are the joint moments, the cyclic
  polynomials span, and Stone–Weierstrass in two variables (`exists_ev_near`, `tendsto_of_jointLim`) gives, for every continuous
  `f`, `(1/h) Σᵢ f(λᵢ/2√q, μᵢ/2√r) → ∫∫ f(cos θ, cos φ) μ_q(θ) μ_r(φ)`. The eigenvalues at `q` and at `r` become independent,
  each with its own Plancherel law: Serre's 1997 joint equidistribution, for the supersingular networks.
  **The thesis's fixed-pair input, on the actual networks** (`Dec28/SerreLaw/FixedPair.lean`, `fixedPair_error`): at the
  thesis's own levels (the least prime `≥ j + 5`), for every two prime-power teeth `(q, a)`, `(r, b)`,
  `12/(p − 1) · Tr c_a(T_q) c_b(T_r) → q^{a−1} + q^a` if `(q, a) = (r, b)` and `→ 0` otherwise. That is its
  `ss_fixedPair_limit` (a `sorry` there), with its own `massInnerVAll` as the limit. One prime twice comes from the recursion
  `T c_b = c_{b+1} + w_b c_{b−1}` (`same_trace`: the diagonal value is the number of non-backtracking walks of length `a` on
  the tree), the normalization from the class-number formula (`ratio_tendsto`, `12h/(p − 1) → 1`). The thesis's consumer
  `finiteResidual_tendsto_cutoff_of_ssFixedPairs` has no arithmetic hypothesis left; its tower is a `sorry` definition, so the
  chain is compared, not wired, and the positivity of its residual is still open there.
  **The consumer, wired on the networks** (`Dec28/SerreLaw/TwistedGram.lean`). The one step of that chain which uses the tower,
  `TwistedVFixedPairLimit.twistedClassError_tendsto_zero_of_fixedPairs`, is ported tower-free (its Tannery lemma verbatim) and
  run on the supersingular networks. The networks satisfy a Ward bound, `|vClassError(m, n)| ≤ 20mn` for prime powers below
  `p` (`abs_netError_le`: `V_{q^a} = N_{q^a}ᵀ` is nonnegative with column sums `ψ(q^a)`). So for every family of edge vectors
  with `Σ n‖e(n)‖ < ∞` and every sequence of phases, the networks' twisted `V`-trace Gram tends to the diagonal prime packing
  `Σ_{n prime power} ‖e(n)‖²` (`twistedTraceGram_tendsto`). For the thesis's Pólya edges (`primeEdgeLp`, summable by its
  `summable_pow5_primeEdge_norm`) that limit is its `fullWeightedPrimeEnergy f`, the prime side of Weil's explicit formula in
  Pólya's form. Left between this and its Weil form: the Pólya edges in the tree (the tree's `RH.Thesis.Polya.Phi` is the same
  kernel) and the archimedean and horizon limits, which do not involve the tower.
  **The Pólya edges, ported** (`Dec28/SerreLaw/PolyaEdge.lean`): on the tree's own kernel `RH.Thesis.Polya.Phi`, with its facts
  (`Phi_pos`, the evenness `polya_even_vendored`, `Phi_bound`, continuity through `PhiC_eq_Phi`), `Φ` beats every exponential on
  both sides (`phi_tail`), the weighted jump `∫ Φ(w)Φ(w + u)(f(w) − f(w + u))² dw` decays like `e^{−20u}` (`weightedJump_le`), and
  the edges `e(n) = √(Λ(n)/√n) · √(Φ(w)Φ(w + log n))(f(w) − f(w + log n))` satisfy `Σ n‖e(n)‖ < ∞` (`summable_primeEdge`). So
  **the networks' twisted V-trace Gram on the Pólya edges tends to the Pólya prime energy**
  `Σ_n (Λ(n)/√n) ∫ Φ(w)Φ(w + log n)(f(w) − f(w + log n))² dw`, the prime side of Weil's explicit formula
  (`twistedTraceGram_tendsto_polya`), for every continuous compactly supported `f`, in particular every window of the tree's Weil
  form (`twistedTraceGram_tendsto_window`). Left to the thesis's Weil form: its archimedean and horizon limits.
  **The networks joined to the Weil form** (`Dec28/SerreLaw/WeilJoin.lean`): one line of algebra per prime, `(a − b)² = a² + b² − 2ab`,
  turns the Pólya prime energy into the tree's own prime comb: `E(f) = diagEnergy f − 2 primeComb x (Φf)` on a window
  (`primeEnergy_eq`; the window forces the comb's cutoff `n ≤ x`), so **the Weil form of every window is the networks' limit plus
  the pole and archimedean terms, less a diagonal**, `W_x(g) = archPart g + E(g/Φ) − diagEnergy(g/Φ)` (`weilForm_eq_primeEnergy`),
  and the networks' Gram on the edges of `g/Φ` with `archPart g − diagEnergy(g/Φ)` added tends to `RH.Thesis.weilForm x g`
  (`weilForm_network`). The diagonal is a potential: each prime contributes `(Λ(n)/√n) ∫ g(w)² (Φ(w + log n) + Φ(w − log n))/Φ(w) dw`
  (`weilForm_eq_potential`), so the Weil form reads as archimedean form plus the networks' jump energy less a one-body potential.
  The Riemann hypothesis is the statement that the jump energy pays for the potential beyond the archimedean part,
  `diagEnergy(g/Φ) − archPart g ≤ E(g/Φ)` on every window (`rh_iff_network`, through `RH.Hub.hub`), and that holds
  (`network_bound`, from `RH.riemann_hypothesis`).
  **One potential** (same file): the primes' potentials add to a single function,
  `V(w) = Σ_n (Λ(n)/√n)(Φ(w + log n) + Φ(w − log n))/Φ(w)`, finite at every point, nonnegative and even (`primePotential`), its
  terms `O(n^{−2})` uniformly on compact sets because `Φ` sits under one exponential `D e^{−3|t|}` on the whole line
  (`phi_exp_bound`, `primePot_le`), so the sum passes under the integral (`tsum_integral_primePot`) and
  **`W_x(g) = archPart g + E(g/Φ) − ∫ g(w)² V(w) dw`** for every window (`weilForm_eq_primePotential`). RH is
  `∫ g² V − archPart g ≤ E(g/Φ)` on every window (`rh_iff_potential`, `potential_bound`).
- **The seed: ten glued triangles, shell 55 and spin `11/2`.** Triangles glued in zigzag have the Fibonacci numbers for brackets, 55, 89, 144 (`RH.SeedShell.bracket_55_89_144`), and ten of them move the strip by
  `55 + 88φ = 11φ⁶` (`ten_triangles`, `shell_length`). That is the one squared length shell 55 of `E₈` has inside the golden window, and the shell has exactly `120 · 12 · 12` points: an ordered pair of vertices of the
  icosahedron and a unit icosian for each (`shell_fifty_five`, Moody and Weiss's example, with every point accounted for). The twelve vertices are the twelve contacts of the close packing at the jitterbug's golden stage
  (`vertex_contact`). Twelve states are a spin `6 − ½ = 11/2`, and pairs of them are the harmonics up to the eleventh (`pair_character`). The seed's own symmetry allows no mode a sign (`seed_no_sign`); opened to the
  cuboctahedron seven carry one, which leaves 137 of the 144 (`central_seed`). The fold `s ↦ 1 − s` is a Wick turn done twice, and at 11 Frobenius is that fold on the Wick line while it keeps the two golden sides apart
  (`wick_twice`, `frobenius_folds_wick`, `eleven`). Why a mode with a sign should hold no share of light's coupling is put in, not derived, and 137 is not the measured number.
- **The gap as an angle, and a quark's pair.** A hole that is not extremal is off by an angle: its horizons are `a e^{±off}`, their distance is `2a sinh off`, and that is the Wick angle of the step (`RH.DefectClimb.horizons_exp`, `defect_eq`,
  `defect_wickAngle`). Matter is the same equation at a real angle, and the gap between the two is `4(M − a)` (`horizons_wick`, `gap_defect`). Gluing doubles the angle; the extremal hole alone stays, and any other passes every size (`climb`, `stays_iff`).
  The glue field does the same if its one step holds, a named hypothesis that is open at weak coupling (`glue_climb`, from `OneStepAbove`). The angle a small hole starts with is a temperature, and it is the ratio of the two
  ends of the scale: with the mass at the strong end bounded, the floor under Wilson's mass is exactly a first angle `c/2^K`, `K` the number of doublings (`first_temperature`, `floor_iff_temperature`). The electric flux of a box is such
  a hole. In a box of fixed side its angle is below 1 at weak coupling (`weak_box_angle`); in a box that is nearly pure it is at least `3/2`, and from there `n` doublings of the period give at least `2^n`
  (`pure_box_angle`, `pure_box_climbs`); as a bound on the two sectors this has no hypothesis for `β ≤ 1/14` (`climbs_of_smallBox`). In the language of codes one more bit adds an angle and a word twice as long doubles it (`bit_adds`, `word_doubles`); and a word contracts by one factor for every
  coupling over the glued block, while the product of the factors of its single steps tends to 1, which is no contraction (`block_contracts`, `steps_tendsto`). A big box and the small box it is blocked to differ, for the flux, by one thing: how much more heat
  bond moving gives up with a plane of signs than without. The small end is confined at every coupling (`small_box_twist`), so the flux's angle passes 1 on the big box if that excess is at most `¼` in all (`flux_passes_of_heat`); at weak
  coupling this bound is open. What is proved at every coupling, with no hypothesis, is that one step of time contracts the flux by `tanh` of `β` times the area across it, whatever its length: `fluxZ ≤ tanh(β b c)^t · noFluxZ`
  (`flux_le_tanh`). So on a slab of fixed thickness `ℓ` the flux is confined from a side `2e^{2βℓ²}` on (`slab_passes`), a length exponential in `β`. That pays for the flip at the worst configuration. A low-lying state sees only nearly flat slices, and there the
  flip can be done as a slow turn: for `SU(2)` on a fixed cross-section the exponent falls from a multiple of `β` to one of `(1 + log β) β^{3/4}` (`flux_typical`, `exponent_down`), again with no hypothesis. On a cube of side `L` the energy of the flux
  is at most the smaller of `2βL²` and `L⁴(72 + 6 log β)` (`cube_energy_min`). Both grow with the side and are not enough, and the argument would serve `U(1)` too, which has no gap at weak coupling, so it is not a route to one. The one-box criterion itself can be read on two cubes (`smallBox_iff_cubeDefect`), the only lattices of OpenAI's exact blocking. That blocking tunes the coupling of each volume by itself, and a second volume turns out not to be needed: a torus of side `L` has a gap as soon as two opposite time slices of that same torus,
  at its own coupling, are within `ε < 1/4` of independent (`RH.OwnTorus.own_torus_gap`), the condition is necessary up to a square root (`dep_le_purity`), and it passes down a chain of exact blockings with an error for each step (`gap_from_bottom`). OpenAI's estimates do not bound those errors: they control what the blocking reads and say nothing of what it misses (`tilts_nearly_independent`, `hidden_same_eff`). Where time does not end the errors need not be added at all:
  the gap is the rate of the blocked field or the least energy of the states it does not see, whichever is less, however many the levels (`visible_or_fast`, `ladder`). That energy, and the rate at the bottom, are open at weak coupling.
  Counted without waves, a state of a time slice is a set of links that carry spin, and Gauss's law closes them into orbits. For the part of a time step that turns the links the masses are then exact, at every coupling and volume: the lightest state is the plaquette, four links of spin `½` (`RH.PrimeOrbits.first_orbit`), every simple closed orbit weighs its length
  (`steps_loop`), and a twist weighs the side of the torus (`first_twist`). In the full step every excited state still pays that much (`excited_le`), but the vacuum pays an amount that grows with the volume, and the gap is the difference (`mass_ge`). That share has to be paid on one box only (`RH.ClosedLine.FullStep.ratio_of_one_box`): at strong coupling, with every plaquette in and in every large volume at once, the lightest glueball weighs four links (`mass_four_links`). The same holds for SU(3), and with the same constants for every number of colours from three on, a link carrying a quark (`RH.ColourOrbits.mass_su3`): four is the shortest closed path of the lattice, and the group gives only the weight of one link and what a twist is. The twist climbs for every number of colours: doubling both sides of its plane takes the share of the states that the centre turns to the fourth power (`RH.ColourClimb.charged_climbs`), and at strong coupling, on a slice of fixed thickness, such a state weighs at least one quark link for each unit of the side (`twist_grows`). The glueball closes and weighs four links; the twist cannot close and grows. It grows by no more than that link: on every slice there is a string that weighs at most `E + 10β` for each unit of length, `E` the cost of a quark on one link (`string_above`, `N ≥ 3`, `β ≤ 1/2`), so at strong coupling and fixed thickness the tension is one quark link from both sides (`string_tension`). Nor does it fall when the slice gets thicker: the area law of the full lattice, for the whole centre of `SU(N)` (`charged_sheets`), gives a string at least `log(1/(1152β))` for each unit of length on every cube of side six or more, for `β ≤ 1/2500` (`string_cube`), and one quark link from both sides on every thickness at strong coupling (`tension_every_thickness`). And this holds for every number of colours at once: for `β ≤ 1/250`, on every slice `a × b × c` and for every `N ≥ 3`, the lightest string weighs between `E − log 120` and `E + 10β` for each unit of length (`string_two_sides`, `tension_all_N`). The thickness is paid once, where the seam begins and ends in time, and the length in every step.
  Give such an orbit a tension `σ` and let it breathe: a circle's mass squared goes up by `8πσ` with every breath, in every spin and dimension (`RH.ClosedLine.breathing`). In lattice tables of the glueballs the step is near that, short by about 6 per cent, in most channels; the lattice's orbits have a tension at every coupling as long as only the links turn, the string tension of the planar Wilson loop, which at a prime's bridge coupling is the turning of the inner horizon of its hole (`orbit_sweeps`, `orbit_inner_horizon`); that it lasts at weak coupling with the plaquettes of space in is not proved. The running of the strong force is then a running of holes, one `q` for each scale (`eff_hole`, `eff_runs`). In the thesis's Ricci flow on the fifteen classes at 167, whose surgery is computed and not in Lean, the golden pair passes the cut unchanged and is carried by the one edge that pinches inside (`RH.ClosedLine.Surgery.golden_survives`, `golden_is_the_edge`).
  Let one closed orbit carry every spin and it is the torus it sweeps, and over all areas a product over the primes, a prime `p` being a link with `p` spin states (`orbit_is_torus`, `primon`): the primes pile up at `s = ½`, and the flip of the centre stops it (`pile_up`, `twist_stops`). Read one step of time as a Hecke operator and each state is a hole: the vacuum's has two horizons, a single link is exactly extremal,
  and every state of the glue above the vacuum is past extremal, at every coupling and volume as long as only the links turn (`RH.ClosedLine.Overspin.glue_overspins`), by its mass less the tension of one link (`overspin`); with the plaquettes of space in, at strong coupling too (`FullStep.glue_past`), and at any coupling the lattice's gap is one `q > 1` at which every large volume is past extremal (`uniformGap_iff_past`). And at a fixed side
  it is false that the angle has passed 1 when `β` is large (`fixed_side_fails`). For quantum gravity at one point of space the same angle passes every number, with no hypothesis (`table_passes`): its table does not grow. There a closed path of the billiard is itself a hole, of angle half
  its length, and running it twice is a gluing (`path_weight`, `three_is_glued`). On the tree's lattice a quark now has its operator and, for every configuration of links, its propagator
  (`RH.QuarkPair.dirac_invertible`); the way back is the mirror of the way there, so a quark and antiquark of the pion's kind have a signal that is a sum of squares, at least as large as any other pair's after every average over the links
  (`pion_dominates_average`), and its sum over the lattice is the condensate over the quark's mass (`pion_sum_rule`). No mass of a pion follows from this: that needs the condensate and the decay with distance, which are not proved.
- **The lattices in 2, 4, 8, 16 and 32 dimensions are one lattice doubled four times.** `ℤ²`, `D₄`, `E₈`, and the Barnes–Wall lattices
  `BW₁₆` and `BW₃₂` stood in the tree as five constructions. Each is the double of the one before (`RH.DoublingLadder.doubling_ladder`): two vectors whose
  difference lies in the flipped lattice, where the flip `(a, b) ↦ (a + b, a − b)` done twice is multiplication by 2. One proof covers the four steps: in
  binary, a rung is a polynomial of degree 1 in the first digit and 3 in the second, and the flip lowers both by one. The shortest vectors of a double are the
  flipped shape twice and the pairs that differ by a flipped vector, and nothing else (`dbl_shell`); each has a full frame of `2n` partners, so
  4, 24, 240, 4320, 146880. Two digits stop being enough at 64 (`step_stops`). It is drawn in the
  [viewer](https://latticedefect.github.io/unified-field-lean/unfold.html). Nothing here joins this flip to the flip of a hole's horizons.
- **BW₃₂ is the tree's rootless lattice, with its 5-qubit Clifford symmetry.** Construction D on the Reed–Muller codes,
  `RM(1, 5) + 2RM(3, 5) + 4ℤ³²`, turned by `X + Z` on any one qubit (`√2` times the Hadamard gate), is exactly Koch and Venkov's
  `L32rm`, glued from `RM(2, 5)` (`RH.BW32Clifford.J_bwD`): the rank-32 lattice whose 146880 vectors the tree counted and whose 3617
  lock it put on the line is the Barnes–Wall lattice. Every permutation of the coordinates that keeps the code, and every sign change
  along a codeword, is a symmetry of every Koch–Venkov lattice (`glueL_perm`, `glueL_sign`); at `RM(2, 5)` these are the parabolic part
  of Nebe–Rains–Sloane's Clifford group: the 5-qubit Pauli group, faithful, with the commutation rule of `2₊^{1+10}`, the diagonal
  Clifford gates `(−1)^{q(x)}` for every `q ∈ RM(2, 5)`, and `AGL(5, 2)`. The two-qubit Hadamard `h ⊗ h = J₀J₁/2` is a symmetry because
  the identity holds at two qubits, `h ⊗ h (J₁d) = J₀d` (`hh_mem`); it exchanges `X` and `Z`. `J₀(L32rm)` is a copy of `√2·BW₃₂` strictly
  between `2L32rm` and `L32rm`, the same for every qubit and fixed by the Pauli group and by `h ⊗ h` (`flag_eq`, `flag_pX`, `flag_hh`,
  `ones_not_flag`). All of it from degree on the cube, with no computed certificate. The tree's `L32qr` has the same theta series and
  is not BW₃₂ (the catalogue's `Λ(QR)`, `|Aut| = 2²¹·3·5·31` against `2³¹·3⁵·5²·7·17·31`; the orders are the catalogue's, not proved here).
- **The Frobenius equation at rank 32, on every eigen-system theta sees.** A Kneser eigen-system of a genus of rank 32 whose theta
  series is not zero has one of two eigenvalue systems, by Eichler's commutation relation in degree one read at the coefficients
  1 and 2 (`RH.Rank32Node.visible_eig`): the photon's, the number of neighbours `[31]_p + p¹⁵`, or that of the Arthur parameter
  `Sym² Δ₁₅ ⊕ [29]`, `a₁₆(p)² − p¹⁵ + p + ⋯ + p²⁹`, with `a₁₆` the coefficients of `E₄Δ` (proved rational, `a16_cast`). Both have
  Galois representations of dimension 32, the second as `ρ ⊗ ρ` plus cyclotomic powers from Deligne's `ρ` for `E₄Δ`
  (`sym_rep`), so every visible eigen-system satisfies the Frobenius equation (`rank32_visible_holonomy`) and `GlobalHolonomy` at
  rank 32 is reduced to the eigen-systems theta does not see, the Siegel side (`globalHolonomy_rank32`). The gap between the two is
  `(1 + p¹⁵ − a₁₆(p))(1 + p¹⁵ + a₁₆(p))`, and the first factor is `3617/16320` times the number of vectors of norm `2p` of BW₃₂
  (`bw32_counts_gap`). Input named: Deligne's representation. Eichler's relation is proved for every genus realised by lattices
  (next item). At rank 24 the same reading gives Nebe–Venkov's second eigenvalue at 2, 4192830.
- **Eichler's commutation relation in degree one, proved from the lattices.** Take `ℤⁿ` with an even unimodular positive Gram
  matrix, `n` even, an odd prime `p` and `p ∤ m`. Summed over the nonzero isotropic vectors mod `p`, the Kneser neighbours have
  `(p − 1)(([n − 2]_p − 1) r(m) + r(mp²))` vectors of norm `2m` in all (`RH.EichlerProof.neighbour_sum`). The neighbour along `u`
  is the tree's `KneserData` for a lift with `(Gv)ᵢ = 1` and `vᵀGv ∈ 2p²ℤ` (`exists_lift`). Its vectors of norm `2m` are the old
  `x ⊥ u` and `1/p` times the new `z ∉ pℤⁿ` of norm `2mp²` on the line of `u` (`ncard_nbrShell`, from
  `RH.EichlerRelation.mem_L'_even_iff`). The two are counted the other way round. An old `x` is orthogonal to `p^{n−2} − 1`
  isotropic vectors: the odd quadric `x^⊥`, `card_isotropic_perp`, new to the tree. A new `z` lies on one line, with `p − 1` of
  them. So `EichlerOne` is a theorem for every genus whose classes and neighbour counts come from lattices
  (`eichlerOne_of_realization`), and the rank-32 node holds without it (`rank32_visible_holonomy_of_lattices`,
  `globalHolonomy_rank32_of_lattices`). The hypotheses are met at `E₈` (`gram_e8`, `neighbour_sum_e8`). The rank-32 genus itself
  is not built.
- **Eichler's relation in degree `g`, and `CountCL` as the Schottky form.**
  - *The count.* Take a lattice of integer vectors reduced mod an odd prime (`RH.EichlerProof.LatModP`) and sum over the
    nonzero isotropic vectors mod `p`. The Kneser neighbours' `g`-frames with Gram `T` number `Σ_{x ∈ R(L,T)} λ(x̄) +
    (p − 1)·#{z ∈ R(L, p²T) of rank one mod p}` (`LatModP.frame_sum`, from the tree's `tuple_mem_L'_iff_lift`). Here
    `λ(x̄)` is the number of nonzero isotropic vectors orthogonal to the frame. For a nondegenerate frame it depends only on
    the square class of `det T` mod `p` (`card_isotropic_perp_span`).
  - *On the rank-16 genus.* There is a Kneser step along every line, and Witt's classification is
    `RH.WittSixteen.wittRank16`. The difference between `E8 ⊕ E8` and `D16⁺` of these sums is `(p − 1)(N(p) − 691 t(p))`
    times the difference of their degree-`g` theta coefficients (`frames_eigen`).
  - *`CountCL`.* So `CountCL` for the lattices' own counts is equivalent to that difference being `(p − 1) μ₁₆(p)`, at any
    `T` where the two theta series differ (`countCL_iff_frames`).
  - *At `D₄`.* The two theta series first differ at `D₄`. There the identity is the Hecke relation of the Schottky form, the
    Ikeda lift of `Δ`. Explicitly, the rank-one frames of Gram `p²D₄` differ by `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵)`
    times the `D₄` difference (`schottkyEigen_iff_rankOne`).
  - *At `p = 3` it is a theorem.* It follows from the tree's lattice count `4147200` (`schottky_three`), and the factor is
    `11984` (`rankOne_three`).
  - *Inputs named:* (S) the `D₄` difference (`ThetaFourDiffers`, proved: next item) and (I) the Ikeda eigenvalue
    (`SchottkyEigen`).
- **The `D₄`-frames of `E8 ⊕ E8` and `D16⁺`, and `CountCL` from the Ikeda input alone.**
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

**Classical theorems that had no Lean proof.**

- Ogg's theorem on the primes of the Monster (`RH.OggTheorem.ogg`).
- Hardy's theorem: infinitely many zeros of `ζ` on the critical line (`RH.Hardy.hardy_zeta`); Jacobi's count of the
  sums of four squares, through the Hurwitz order (`RH.DLadder.Four.jacobi_four_squares`); the classification of the
  connected positive definite simply-laced diagrams for every number of nodes (`RH.WittRoots.classifyConnected`);
  Soundararajan's bound on the mass of a Hecke wave in the cusp (`noEscape`); Gauss's sign of the quadratic Gauss sum
  at every odd prime (`gaussSign`); the completed symmetric-square `L`-function of a Maass wave of level one is entire,
  by Shimura's integral (`symSqEntire`, for the odd waves). Mathlib at this pin has none of them (for four squares,
  existence only; for the Gauss sum, its square only).
- The classification of the even unimodular lattices of rank 8, 16 and 24, by Mordell, Witt and Niemeier
  (`RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`, `RH.NiemeierClasses.niemeier`).
- The Leech lattice has 196560 shortest vectors, classified into its three shapes (`leechMin_ncard` in
  [LeechLattice](Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean)), on Math Inc's port.
- Reed–Muller duality and minimum weight for every `r` and `m` (`RH.CodeDescent.rm_dual`, `rm_minWeight`); Turyn's
  construction of the Golay code (`RH.Turyn.golay_from_tensor`); the Riemann hypothesis for the zeta functions of the
  Hamming and Golay codes.
- Ramanujan's bound for the supersingular Hecke family at every prime level (`RH.FltInputs.ramanujan_every_level`).
- A prime is a sum of two squares in one way, up to order and signs (`RH.GaussianFrobenius.two_sq_unique`); Mathlib at this
  pin has the existence only.
- Weil's theorem for an elliptic curve over `𝔽_p` in its point-count form, `#E(𝔽_{pⁿ}) = pⁿ + 1 − αⁿ − βⁿ` for every `n`
  (`RH.CurveZeta.count_eq`), and the local zeta function it gives, with no bound of Hasse's assumed
  (`RH.CurveZeta.localZeta_eq`). Mathlib at this pin has neither.
- The first law and Smarr's formula from the Kerr metric (`RH.GravityLaw.Horizon.first_law_of_metric`); Christodoulou's
  irreducible mass and the numbers of the Penrose process (`RH.PenroseProcess.christodoulou`); mode stability of the Kerr
  black hole for scalar waves at real frequency (`RH.GravityLaw.Greybody.hole_noMode_all`); Weyl's law on the modular table
  (`RH.GravityLaw.WeylLaw.table_weyl_law`).
- The Tomboulis–Yaffe inequality for every gauge group with a scalar centre element (`tomboulis_yaffe` in
  [KanazawaEndgame](Vendor/Whole/Nov17/YmGapNewer/KanazawaEndgame.lean)); the published closing step fails for the
  quaternion group, and the proof here stops one doubling earlier.
- The bound state of a defect on a regular tree exists exactly above the threshold `(q − 1)/√q`
  (`RH.TreeTrapping.bound_state_iff`).
- **The Riemann hypothesis for `GL_n`, in Lean on OpenAI's pole theorem.** OpenAI's December 25 BSD paper proves it for the
  standard and Rankin–Selberg `L`-functions of regular algebraic polarizable cuspidal representations over totally real or CM
  fields, with irreducibility of their Galois representations at every prime. Its new ingredient, the pole theorem
  (`BSDSpec.Trace.Pole.goal`: integral pure Frobenius polynomials give a continuation without zeros to the right of the line,
  with pole order the number of invariants), now compiles here (2,585 modules, 191 new, standard axioms). On it, the rest of the
  argument is proved over every number field: every zero of a completed function with a pure realization and a functional
  equation is on the line (`RH.GLnPolarized.zeros_on_line_of_pure`, `rankinSelberg_zeros_on_line`), and a simple pole of the
  completed self-product makes the representation irreducible (`irred_of_order`), which by Burnside (`span_range_eq_top`) is the
  hypothesis `RH.GeneralGLn.glue_unique` took (`glue_unique_of_order`). The right half of the strip is cleared by integrality,
  the left by the mirror, which works because polarization makes the dual integral too. The realization is now Alpöge's: his
  `Row0b` (an `ℓ`-adic representation for every regular algebraic polarized cuspidal `π` over a CM field) is restated on his own
  files (3,437 modules, unchanged, built on our pin), his places are OpenAI's (`RH.GLnPolarized.Dict`: the valuation ring
  `{|x| ≤ 1}` of OpenAI's prolongation carries his Frobenius and inertia), and so his representations are OpenAI's pure
  realizations once their Frobenius roots are pure, integral and in one number field (`RH.GLnPolarized.Alpoge.row0b_isPure`).
  Purity is Ramanujan, which his congruence method cannot see. His Frobenius step at almost every place is proved from the
  published local Langlands correspondence (`LocalLanglandsGL`, Harris–Taylor and Henniart), whose one law `sat` sends Satake
  parameters to a diagonal Frobenius (`RH.GLnPolarized.AlpogeLLC.frobEig_of_published`, `isPure_of_published`), in place of
  his 28,000-module construction of a correspondence. Local components exist by his proof of Harish-Chandra's finiteness,
  compiled here (`GlobalTheory.automorphicFormsFiniteGL`). Purity, that correspondence and the functional equation (JPSS,
  Cogdell) stay hypotheses. For `π` from definite unitary groups no correspondence is needed: grh-compact's spherical
  compatibility (the Hecke polynomial kills Frobenius) gives the purity directly (`RH.GLnPolarized.Compact.isPure_of_unitary`),
  on Ramanujan for the Hecke roots, and with it the zeros of their completed functions are on the line given the functional
  equation (`RH.GLnPolarized.Compact.zeros_on_line_of_unitary`). The tree's Maass waves have no realization and are not reached.
  **Purity is the Weil conjectures plus one occurrence.** The Weil conjectures' multisets `A i` (stable under every
  automorphism of `ℂ`, algebraic integers of size `√(q^i)`) meet all three root conditions: every conjugate of every root has
  size `q^{i/2}`, the roots are integral, the power sums rational (`RH.GLnPolarized.WeilRoots.weil_roots`, through OpenAI's
  `aut_on_algebraic` and `moments_iff`), and any sub-multiset is pure and integral. So with `WeilConjecturesStatement`, Frobenius
  roots that occur in the weight-`w` cohomology of a smooth proper variety over the residue field at almost every place give
  `IsPure` (`isPure_of_inCohomology`; `isPure_of_eqCohomology` over `ℚ` when they are the whole of it). The input left is the
  occurrence (`InCohomology`: for `GL_n`, `π` in the cohomology of a unitary Shimura variety, Harris–Taylor, Shin, Caraiani);
  the Weil conjectures in every dimension are AxiomMath's theorem, whose port (`Ports/AxiomWeil`) is compiling.
  **Where the roots are phases, purity needs no Weil conjectures.** A multiset of `n`-th roots of unity is pure of weight 0 over
  `ℚ(ζ_n)`, every conjugate again a root of unity (`RH.PhaseJoin.pureAt_of_pow_eq_one`): so the Euler factor of a finite-order
  Hecke character at every unramified place is `1 − z N(v)^{−s}` with `z` pure (`hecke_factor_pure`), and every Artin
  representation is pure of weight 0 (OpenAI's `Rho.Artin.isPure_adjoin`), which with the pole theorem puts the zeros of an Artin
  twist of any pure realization on its line (`artin_twist_zeros_on_line`) and makes an Artin representation irreducible when
  its completed `V^∨ ⊗ V` has a simple pole (`artin_irred_of_order`). In a CM field complex conjugation commutes with every
  embedding, so `y · ȳ = q^w` fixes the size of every conjugate, `q^{w/2}` (`norm_cm`, `pureAt_cm`): purity of weight `w`
  from one absolute value. For `ℚ(i)`: `a² + b² = p` makes `{(a + bi)^j, (a − bi)^j}`, the Frobenius roots of the weight
  `j + 1` CM form (the harmonic `(a + bi)^j` of its theta series), pure of weight `j` (`gaussian_pureAt`).
  **On the Hurwitz quaternions** (`RH.SpinCharacters`): every quaternion of norm `m` is a pure phase, `(tr x)² ≤ 4m`, with
  angle `θ_x ∈ [0, π]`; the Hecke trace is the spin-`n/2` harmonic of those angles, `24 Σ_i a_{g_i}(m)` over the weight `n + 2`
  eigenforms on `Γ₀(2)`; the angles tend to the Sato–Tate law given Deligne's bound for those forms. That bound now follows
  from the Weil conjectures and the forms' Satake roots occurring in the cohomology of a variety over `𝔽_p` (the Kuga–Sato
  variety of dimension `n + 1`) (`RH.HurwitzWeil.formsRamanujan_of_weil`), and with it the Sato–Tate law for the quaternion
  angles (`hurwitz_satoTate_of_weil`). The phases bound each quaternion's term; Ramanujan is the square-root cancellation among
  the `p + 1` of them, which the Weil conjectures in dimension `n + 1 ≥ 2` supply.
  **Ramanujan for `τ` from Weil II.** The tree had reduced `|τ(p)| ≤ 2p^{11/2}` to square-root cancellation of the Lefschetz
  sums `Σ_{y²=x³+Ax+B} h₁₀(a_E, pⁿ)` along the tower, given the tower identity (`RH.TowerCancellation.ramanujan_iff_cancellation`).
  Those sums are the Frobenius traces of the lisse sheaf `Sym¹⁰ R¹π_*ℚ_ℓ` of the family `y² = x³ + Ax + B` over the
  `(A, B)` surface, and Weil II with coefficients (AxiomMath/Stacks' `LAdicSheaf.weightBound`, compiling in `Ports/AxiomWeil`)
  puts its `H¹_c` at weight at most 11. With that sheaf input (`RH.TauSheaf.Sym10Sheaf`, stated without `τ`) the cancellation
  follows (`cancellation_of_sheaf`), and with the tower identity Ramanujan at `p` (`ramanujan_of_sheaf`) and `DeligneBound`
  (`deligneBound_of_sheaf`). Neither the sheaf nor the tower identity in general is in the tree.
  **As chemical potentials** (`RH.PotentialJoin`, on the tree's charged gas `RH.ChemicalPotential`, where Ramanujan is an
  imaginary potential `m` in `λ = 2√q cosh m` and a pole sits `|Re m|/log q` off the line): every root of every Weil multiset is
  `q^{i/2} e^{iθ}` (`weil_potentials`), a root of unity is `e^{2πik/n}`, a rational turn (`phase_potential`), the level-2 forms'
  Satake roots are `p^{(n+1)/2} e^{iθ}` (`forms_roots_potential`), `τ(p)/p⁵ = 2√p cosh(iθ_p)` (`tau_potential_imaginary`), and the
  zeros of `τ`'s local factor are on `Re s = ½` (`tau_local_on_line`), each from today's inputs.
  **Triality to Root I's zeros.** The order-three symmetry of `D₄` is the symmetry of the triple product `L(s, π × π × π)`, and
  `π ⊗ π ⊗ π = Sym³ π ⊕ 2(π ⊗ ω)` (at a prime, `RH.TrialityJoin.triple_decomp`); through it Kim–Shahidi made `Sym³ π` automorphic on
  `GL₄`, and with Jacquet–Shalika that is the tree's rung three `SymPowBorn 3` (`SymCubeLift`, the named input). It gives every
  wave's Satake parameters at most `p^{1/6}` (`ramanujanExponent_sixth`), the exponent the prime-sum door needs, so with the
  first-layer bound `WaveFirstLayerSum` (open) Root I's `WaveZerosOnLine` follows (`waveZerosOnLine_of_triality`) and every zero of
  every wave's `Λ` is on its centre line (`zeros_on_line_of_triality`), with no Ramanujan hypothesis.

- **The Weil conjectures for curves in AxiomMath's form, and Ramanujan from them with no hypothesis.** The tree's
  `WeilConjecturesStatement` (AxiomMath's LeanEval `weil_conjectures`) was a hypothesis of five Ramanujan theorems, each using it
  only for a curve. For a smooth projective geometrically irreducible curve over a finite field its `d = 1` case follows from
  the tree's own `RH.P2M.WeilConjectures.weil_conjectures_curves` (`RH.WeilCurves.weilConjectures_curve`: `A = ({1}, α₁, {q})`,
  the point count over every finite extension, `α₁` Galois-stable and integral), so `ramanujan_of_weil_curve`,
  `ramanujan_of_pointCount_curve`, `ramanujan_of_weil_kummer_curve` and the Eichler doors
  `eichlerCorrespondence_of_pointCount_curve`, `eichlerCorrespondence_of_tate_lefschetz_curve` hold with no Weil hypothesis.

## The mathematics

**One quadratic at each prime.** At a prime `q` take `X² − λX + q`. Its two roots are read in several ways, and each reading
is a theorem here: the two Frobenius roots at `q`; the two sides, `q^s` and `q^(1−s)`, of an Euler factor; twice the two
horizons of a rotating black hole of mass `λ/4` and spin `√q/2`; the radii of the small and the large black hole of
anti-de Sitter space at one temperature. The inequality `λ² ≤ 4q` is Ramanujan's bound, Hasse's bound, "the hole has no real
horizon", "the mode is inside the light cone", "the vacuum energy is positive" and "the zero lies on `Re s = ½`", all at
once.

**One rapidity.** `η = ½ log q`. The trivial eigenvalue is a boost, `q + 1 = 2√q cosh η`; every other eigenvalue is a
rotation, `2√q cos θ`; the gap is the lag between them. The same `η` is the hole's temperature, the gauge coupling matched
to the prime, the string tension, and the angle at which the two ergosurfaces of the hole meet. On the gauge side it is
the lattice spacing: one plaquette has area `η²/6`, and the continuum is `η → 0`.

The boost and the rotation are one function. For every complex `z`, `e^{kz} Σ_j cosh((k − 2j)z)` is the product of the
cyclotomic polynomials `Φ_d(e^{2z})` over the divisors `d ≠ 1` of `k + 1` (`RH.BoostCyclotomic.cChar_cyclotomic`). At `z = η`
it is the photon's count `1 + q + … + q^k = ∏ Φ_d(q)`, which is never zero (`boostChar_rapidity_cyclotomic`). At `z = iθ` it
is the spin-`k/2` character of a Hecke angle, which vanishes exactly when `e^{2iθ}` is a primitive `d`-th root of unity for
one of those `d` (`su2Char_eq_zero_iff`). Light is that product at `q`, and matter within Ramanujan's bound is the same
product on the unit circle, the only place where it can vanish.

**One inversion.** `u ↦ 1/u` exchanges the two roots. It is the exchange of the two horizons, `s ↦ 1 − s`, the swap of
the two sheets of the universe, the flip of a bit, and, on the modulus of an elliptic curve, the exchange of `A` and `B`
in `A + B = C`. The lattices and codes above are what tensoring and gluing that one bit produce.

**One table.** The modular table `PGL₂(ℤ)\ℍ` is the billiard a universe plays near a singularity. The Hecke waves live on
it, on `Re s = ½`; every hole, glued with a rotation, is a torus whose shape is a point of it.

**The glue.** The holes at the different primes are tied together in a finite set of classes: lattices of one kind, or
supersingular elliptic curves modulo a prime. At each prime there is a step that sends a class to its neighbours. One state
is left alone by every step, the uniform one; it plays the part of the vacuum, and of light. Everything else is matter, and
the one number that matters is how much a step shrinks it. That number is Ramanujan's bound on the supersingular curves, the
gap `691·t(p)` between the two even unimodular lattices of rank 16, the mass gap of a lattice gauge theory, and, for the zeta
function itself, the zeros lying on the line.

**The balance.** Each of the global theorems is closed in the same way. An object is changed at finitely many primes, the
change is measured at every prime and at infinity, and the measurements add up to zero or keep one sign. This is the
product formula. Here its form is a lattice changed at finitely many places, infinity among them, whose total change of degree
is zero.

**Physics comes in by derivation.** Starting from Einstein's vacuum equations, written in Lean: near a singularity the
universe moves as a billiard on the modular table. With a named choice of quantisation its states are the Hecke waves, all
on `Re s = ½`. Between its horizons a Kerr black hole is such a universe. The torus of its two symmetries has covers of degree
`p` that are again solutions, `log p` earlier in time, and summing a wave over them is the Hecke operator at `p`. The area,
the temperature and the first law of the hole are taken from the metric, and the free energy from the Einstein action.

**One engine under two sets of proofs.** OpenAI's proofs (the extended Riemann hypothesis, abc, Beal, the rank statement)
and Levent Alpöge's were written independently. Alpöge's are the extended Riemann hypothesis and Artin's conjecture, ported
here, and the rest of his forty-one statements, among them abc over number fields, effective Mordell and Zilber–Pink, read in
the edition published with Andrew Sutherland's report. Read side by side, the two sets run on the same new object: a price on
tensors placed at points of the plane. It adds under tensor product, never rises under a local operation, scales with the
positions, and obeys a product formula over all primes and infinity. In Lean so far: the two prices charge the same width and
the same cost for a shared tensor (`RH.PictureJoins.width_eq_w844658`, `w830936_shared_eq_label_cost`). The map between the
two structures, and between their two product formulas, is being written.

The full account is [dag/plans/2026-12-25_big_picture.md](dag/plans/2026-12-25_big_picture.md): its first section is the
picture on one page, and its part 10 goes body by body through what was read in the Lean source, with the theorem names,
what each proves and what each leaves open.

## What we are proving

- **That the theorems are one.** Each join is a Lean theorem saying that an object of one proof is an object of another.
  Among those written: the walk on supersingular curves has a gap in the Yang–Mills transfer operator's own definition, at
  every prime level (`RH.PictureJoins.brandt_hasRatio_every_level_supplied`); the inner horizon of a prime's hole turns at the
  Wilson factor of that prime's coupling (`inner_omega_eq_wilson`); the curve of the Schwarzschild epoch, the congruent-number
  curve and the auxiliary curve of OpenAI's rank proof are one curve (`schwarzschild_epoch_eq_cn_one`, `aux_weier_eq_cn_one`);
  the rank of an elliptic curve, and the central order of a Hecke wave that satisfies Ramanujan's bound, are the same residue
  of the densities at the primes (`RH.DensityFunctional.rank_residue`, `wave_rank_residue`).
- **Quantum gravity at one point of space.** The chain from Einstein's equations to the Hecke waves is a theorem of 45
  clauses (`RH.GravityLaw.Root.RootI`). Since 26 December the square of the energy is the table's Laplacian less a quarter on every state
  (`generator_sq`), and the walls are a clause (`RootI_quantised`). Left, four inputs (`RootIInputs`): Ramanujan's bound and the zeros for the waves
  (the zeros exactly as strong as square-root cancellation in the wave's sum over primes, `waveZerosOnLine_iff_primeSum`), Lindenstrauss's theorem for
  the classical limit, and the continuum of points on a circle (`ContinuumCore`). The escape of mass is a theorem (`noEscape`), and so is the
  symmetric square (`symSqEntire`).
- **The Yang–Mills mass gap.** OpenAI proved existence. Proved here: a gap uniform in the volume for SU(2) up to
  `β = 2/5` and for every SU(N) up to `β = 1/14` (`RH.PatchGap.uniformGap_two_fifths`,
  `RH.SpectralWeight.uniformGap_fourteenth`), a gap and an area law for the blocked theory from every coupling
  (`mk_uniformGapW`, `blocked_flux_area`), and a gap at every coupling in two dimensions. Open: the gap at weak coupling,
  where OpenAI's theory lives.
- **Quantum gravity for the whole metric.** A Lean statement (`RH.GravityLaw.Root.RootII`), not yet proved. Proved:
  what it forces. The renormalisation runs in a window, the gap closes like `1/n`, the heat is unbounded
  (`core_window`); with insertions as steep as the window allows it still runs to zero at every time
  (`Z_zero_normalised`); the lattice has a first law, and its temperature, entropy and heat satisfy Gibbs's inequality
  with the partition function of the gap (`gowdy_first_law`, `flipEntropy_le`).

[LIVE_PROOF.md](LIVE_PROOF.md) lists every link of the gravity and Yang–Mills chains, with its Lean name if it is proved and
what it needs if it is open.

## What is proved

| Statement | Lean name | Where the proof comes from |
|---|---|---|
| Riemann hypothesis (Mathlib's `RiemannHypothesis`) | `RH.riemann_hypothesis` | OpenAI's proof of the extended Riemann hypothesis, ported |
| Generalised Riemann hypothesis: no zeros of Dirichlet `L`-functions with real part above ½ | `RH.generalized_riemann_hypothesis` | grh-compact, a rewriting of Levent Alpöge's proof, ported |
| Extended Riemann hypothesis for number fields | `RH.AlpogePortErh.erh` | Alpöge's proof, ported and matched to this project's statements |
| Primes as even as the square root allows, in every number field: `|ψ_K(x) − x| ≤ C √x log² x` | `RH.NFExplicit.psiBoundK_all` | this project, on Alpöge's ERH |
| The same in every arithmetic progression, one constant for every modulus, and the least prime in one at `K (φ(Q) log Q)²` | `RH.PrimesInAP.psiAP_bound_uniform`, `least_prime_AP_sharp` | this project, on the GRH above |
| Square-root cancellation in the point counts of every elliptic curve over ℚ | `RH.CurveExplicit.curve_trace_sum_bound` | this project, on the Riemann hypothesis for `L(E, s)` |
| Ramanujan bound for the supersingular Hecke family at every prime level | `RH.FltInputs.ramanujan_every_level` | this project, on Anthropic's Fermat's Last Theorem library |
| The Kerr metric solves Einstein's vacuum equations | `RH.GravityLaw.KerrVacuum.kerr_isVacuum` | this project |
| Hawking's radiation from the Kerr metric: the Planck law at `T = κ₊/2π`, neither of its two relations assumed | `RH.GravityLaw.Bogoliubov.hawking_metric` | this project |
| The Laplacian on the modular billiard table has a complete basis of Hecke waves with `Re s = ½` | `RH.GravityLaw.WaveBasis.exists_waveBasis` | this project |
| The 4D lattice gauge theory used here is OpenAI's Wilson lattice theory | `RH.OpenaiLawBridge` | this project, on OpenAI's Yang–Mills submission |
| The completed symmetric-square `L`-function of every odd Hecke wave of the modular table is entire | `RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire` | this project, on OpenAI's ERH port and Alpöge's Dedekind functional equation |
| Gibbs's inequality for the quantised lattice at every number of points, with the partition function the gap is read from | `flipEntropy_le`, `thermZ_eq` | this project |
| The other side of each of the tree's 86 equivalents of the Riemann hypothesis: Ramanujan's bound for the zeros, Weil's form a Hodge form, the zeros of the lattices' spectra on their lines at ranks 2, 4, 8, 24 and 32 | `RH.RootFill`, `RH.TieOutFill` | this project, on the two proofs |
| Birch and Swinnerton-Dyer, the rank statement: for every elliptic curve `E` over ℚ, the order of `L(E, s)` at `s = 1` is the rank of `E(ℚ)` | `RH.DensityFunctional.weakBSD_rat` | OpenAI's proof (`WeierstrassCurve.Affine.Rat.weakBSD`), ported: its whole import cone, 14,697 modules, compiled here |
| `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite, for every elliptic curve over ℚ | `RH.DensityFunctional.curveL_one_ne_zero_iff_finite` | this project, on OpenAI's proof and Michael Stoll's Mordell–Weil theorem |
| Riemann hypothesis for elliptic curves over ℚ: every zero of `L(E, s)` with `Re s > 0` is on `Re s = 1` | `RH.DensityFunctional.curveL_zero_re_eq_one` | OpenAI's `EllipticRank.arithmetic`, ported |
| The zeta function of every elliptic curve over ℚ, from its point counts over every `𝔽_{pⁿ}`, is `ζ(s) ζ(s − 1) / L(E, s)`; right of `0` its zeros are on `Re s = ½` and `3/2`, its poles on `Re s = 1` (of order `rank E(ℚ) + 1` at `s = 1`) and at `s = 2` | `RH.CurveZeta.hasProd_zetaFactor`, `zeros_on_lines`, `poles_on_line`, `pole_one`, `pole_two` | this project, on the Fermat tree's Tate module, Alpöge's Riemann hypothesis, and OpenAI's Riemann hypothesis for `L(E, s)` and rank statement |
| Parity of the rank: the sign of the functional equation of `L(E, s)` is `(−1)^rank E(ℚ)` | `RH.DensityFunctional.sign_eq_neg_one_pow_rank` | this project, on OpenAI's proof and modularity |
| Every squarefree `n ≡ 5`, `6` or `7 mod 8` is a congruent number: the area of a right triangle with rational sides | `RH.CongruentNumber.isCongruent_of_mod_eight` (from `isCongruent_of_mod_eight_eq_five`, `_six`, `_seven`) | this project, on the rows above, OpenAI's modularity, and Fermat's and Genocchi's descents (`1`, `2`, `3` and `10` are not congruent) |
| In each class `1, 2, 3 mod 8`, an infinite family is not congruent: every prime `p ≡ 3 mod 8`, every `2p` with `p ≡ 5 mod 8` prime, every `pq` with `p ≠ q` primes `≡ 3 mod 8` | `RH.CongruentNumber.not_isCongruent_prime`, `not_isCongruent_two_mul_prime`, `not_isCongruent_mul_primes` | this project, Genocchi's descents at every prime of the class |
| A positive integer `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`; Tunnell's criterion for squarefree `n ≡ 5, 6, 7 mod 8` and for primes `p ≡ 3 mod 8` | `RH.CongruentNumber.isCongruent_iff_curveL_eq_zero`, `isCongruent_iff_tunnellCondition_of_mod_eight`, `isCongruent_iff_tunnellCondition_of_prime` | this project, on the rank statement and the two rows above |

The theorems that took the rank statement as a hypothesis are restated without it in
[WeakBSDApplied.lean](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean).

Further results, by subject:

| Statement | Lean name | Where the proof comes from |
|---|---|---|
| Artin's conjecture: every nontrivial irreducible Artin `L`-function is entire; and its zeros in the strip are on the line | `RH.AlpogePortTargets.artinHolomorphy`, `artinGRH` | Alpöge's proof, ported |
| The abc conjecture | `RH.AbcRow.conjecture` | OpenAI's proof, ported |
| abc over every number field, uniform in the discriminant: `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log |disc F|)` at every degree | `RH.AlpogeP05Bridge.uniformImpl` | Alpöge's proof (project 05), ported: all 2,254 modules |
| abc over every imaginary quadratic field by OpenAI's method, with `(1 + log |disc F|)^201` | `RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`, `probesOnePlace_201` | this project, on OpenAI's abc proof carried over the field's integers |
| One `C` with at most `C^{1 + rank}` integral points on every scaling-minimal `y² = x³ + Ax + B` over ℚ, and `C^{1 + r}` with `r` the order of `L(E, s)` at 1 | `RH.FourRows.integralPoints_le_of_abc`, `RH.InputJoins.MordellWeilInput.integralPoints_le_order_bsd` | this project, on Alpöge's projects 10 and 05, OpenAI's abc and OpenAI's rank statement |
| Beal's conjecture, and with it Fermat's last theorem without modularity | `OAI.NumberTheory.Beal.conjecture`, `fermatLastTheorem` | OpenAI's proof, ported |
| Szpiro's, Hall's and Lang's conjectures for elliptic curves over ℚ, from abc | `RH.FourRows.szpiro_of_abc`, `hall_of_abc`, `lang_of_abc` | this project, on OpenAI's abc and Alpöge's implications, ported |
| Ogg's theorem: the supersingular `j`-invariants are all in `𝔽_p` exactly at the primes dividing the order of the Monster | `RH.OggTheorem.ogg` | this project |
| The even unimodular lattices of rank 8, 16 and 24: one, two and twenty-four classes (Mordell, Witt, Niemeier) | `RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`, `RH.NiemeierClasses.niemeier` | this project |
| The walk between `E8 ⊕ E8` and `D16⁺` has one vacuum and a positive gap at every prime | `RH.D16Rung.massGap_lattices_every_prime` | this project |
| `E8` and the Leech lattice are the densest packings in dimensions 8 and 24 | `RH.PackingJoins.spherePackingConstant_eight`, `spherePackingConstant_twentyFour` | Math Inc's proofs, joined to this project's lattices |
| From Einstein's equations to the Hecke waves, 45 clauses | `RH.GravityLaw.Root.RootI` | this project |
| No zero of a Hecke wave's `L`-function on the edge of its strip | `RH.GravityLaw.Root.waveEdge` | this project |
| Mode stability of the Kerr black hole for scalar waves at real frequency | `RH.GravityLaw.Greybody.hole_noMode_all` | this project |
| A mass gap in two-dimensional lattice Yang–Mills at every coupling | `RH.TwoDTransfer.uniformGap2D` | this project |
| A mass gap in four-dimensional lattice Yang–Mills with Wilson's weight, uniform in the volume: SU(2) for `β ≤ 2/5`, every SU(N) for `β ≤ 1/14` | `RH.PatchGap.uniformGap_two_fifths`, `RH.SpectralWeight.uniformGap_fourteenth` | this project |
| The blocked four-dimensional SU(2) theory, from Wilson's weight at every coupling: a gap, an area law for the flux, and an area law between two static charges | `RH.WeakCoupling.mk_uniformGapW`, `blocked_flux_area`, `blocked_charges` | this project |
| The supersingular Hecke step at every prime level has a gap, in the transfer operator's definition | `RH.PictureJoins.brandt_hasRatio_every_level_supplied` | this project, on the row for Ramanujan's bound above |
| OpenAI's price and Alpöge's price charge the same width | `RH.PictureJoins.width_eq_w844658` | this project, on both ports |
| On every shell of `E8`, the eighth-power sum less its round value is `−(3/2)τ(n)` | `RH.LisiTriality.e8_defect_eq_tau_all` | this project |
| The path of one inversion: sheet swap, horizons, the bit, the codes, the Frey curve (44 parts) | `RH.InversionPath.inversion_path` | this project |
| Three copies of `E8` glued by the fivefold turn: even, unimodular, rank 24, no roots; four copies: rank 32, and so on to rank `8·4ⁿ` | `RH.InversionPath.leech_from_fivefold_turn`, `four_e8_lattice`, `e8_tower_min` | this project |
| An even unimodular lattice of rank `p + 1` for every prime `p ≡ 7 mod 8` | `RH.PrimeLadder.qr_evenUnimodular` | this project |
| The Leech lattice has 196560 shortest vectors | `leechMin_ncard` | this project, on Math Inc's Leech lattice |
| Odd Hecke–Maaß waves exist on the modular table | `RH.BilliardBound.exists_hecke_wave` | this project |
| No Hecke wave's `L`-function is a product of two shifted zeta functions | `RH.BilliardBound.HeckeWave.no_global_character` | this project |
| A de Sitter minimum of an eleven-field potential, by interval certificates | `exists_deSitter_minimum` | this project |
| The horizon equation of the anti-de Sitter black hole is a Hecke factor, in every dimension | `RH.HorizonHecke.horizon_is_hecke_factor` | this project |
| Cardy's entropy of a prime's hole is its horizon area | `RH.FabricEntropy.cardy_eq_area` | this project |
| The first law of the Kerr horizon, every quantity taken from the metric | `RH.GravityLaw.Horizon.first_law_of_metric` | this project |
| The second law on every reversible walk, as an identity | `YangMills.Walk.hasDerivAt_R` | this project |
| The area law for Wilson loops of a class law on SU(2) | `RH.WilsonLoops.wilson_area_law` | this project |
| Wilson loops of the 4D lattice bounded by the share the Penrose process can mine, at every coupling | `RH.PenroseProcess.wilson_le_mined'` | this project, on the Tomboulis–Yaffe inequality |
| The numerator of Siegel's mass divides the product of the gaps of any reciprocal gluing | `RH.ShtukaMassLaw.mass_dvd_cuspDet` | this project |
| `Re s = ½` exactly when the mode at `p` is inside the light cone | `RH.LightCone.re_half_iff_confined` | this project |
| The Grassmann–Plücker relations for maximal minors, over any commutative ring | `RH.GrassmannJoin.grassmannPlucker` | this project |
| Every cycle of the Collatz map, `K` steps with `m` odd, has its least element `n₀` with `(3n₀ + 1)^{1+δ} ≤ cutoff δ · (6m)^{1+δ} · 2^{Kδ}`: modularity's abc on `3^m + (2^K − 3^m) = 2^K` | `RH.Collatz.cycle_least_le_abc` | this project, on OpenAI's effective abc |
| A power of 2 and a power of 3 stay apart: `1 ≤ cutoff δ · (6 |K log 2 − m log 3|)^{1+δ} · max(2^K, 3^m)^δ` for all `K, m ≥ 1`, from modularity's abc | `RH.Collatz.logForm_abc` | this project, on OpenAI's effective abc |
| A Collatz cycle is Penrose's impossible staircase: the bare steps `×1/2`, `×3/2` never close (class `3^m/2^K`), the `+1`s carry `e^Λ`, and `Λ = K log 2 − m log 3` is the heat of a Kerr hole with that class | `RH.Collatz.collatz_staircase` | this project, on `RH.PenroseFigures` |
| A Collatz cycle is a cover of degree `2^K 3^m` of Hartnoll–Yang's table, and its heat `K log 2 − m log 3` is the boost of the flat wave's Hecke hole at its class `2^K/3^m` | `RH.Collatz.composite_cover`, `RH.Collatz.cycle_hecke_hole` | this project, on `RH.GravityLaw.HoleLattice` |
| The class of a Collatz cycle at a Hecke wave with roots `p^ρ`, `p^{1−ρ}` is `e^{(2ρ−1)(K log 2 − m log 3)}`: the heat for the flat wave (`ρ = 1`), a turn on the line; under Ramanujan at 2 and 3 a turn for every odd Hecke wave | `RH.Collatz.rootClass_common`, `RH.Collatz.wave_cycle_turn` | this project, on `RH.HeatRamanujan` and `HeckeWave` |
| At every prime level other than 2 and 3, the class of every Collatz cycle on the supersingular graph is a turn at every pattern off the constants and `e^{K log 2 − m log 3}` at the constants, with no hypothesis | `RH.Collatz.brandt_cycle_class_unconditional` | this project, on `RH.FltInputs.ramanujan_every_level` |
| The integer floor of a Collatz cycle's gap, on every floor of the icosian tower: `|K log 2 − m log 3| ≥ 1/max(2^K, 3^m)` (Liouville's) | `RH.Collatz.logForm_floor`, `RH.Collatz.tower_gap_floor` | this project, on `RH.IcosianTower` |
| A linear form in two logarithms: `|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)`, `L = max(41, ⌈log max(b₁, b₂)⌉)`, by Laurent's interpolation determinants on the clock matrix `(r b₂ + s b₁)^k 2^{lr} 3^{ls}`; on a Collatz cycle `3n₀ + 1 ≤ 2m · exp(3·10⁶ L⁴)` | `RH.TwoLogs.twoLog_lower`, `RH.Collatz.cycle_least_twoLogs` | this project |
| A Collatz cycle moves round the Ramanujan circle: at roots `√q e^{±iθ}` its class is the walk `e^{2i(Kθ₂ − mθ₃)}`, a turn for every odd Hecke wave under Ramanujan; the flat wave is the circle at the imaginary angle `−(i/2) log q` (`2√q cos θ = q + 1`), where the walk is the staircase `e^{K log 2 − m log 3}`; Frobenius reverses it to the bare steps `3^m/2^K` | `RH.Collatz.cycle_circle`, `RH.Collatz.wave_cycle_circle`, `RH.Collatz.circleClass_flat` | this project, on `RH.ModeClock`, `RH.PenroseSky`, `RH.HalfTurns` |
| A Collatz cycle is a divisibility: every pattern of odd and even steps has a loop of fractions at `S/(2^K − 3^m)` (`1/5 → 4/5 → 2/5`), a whole loop point is a Collatz cycle with that pattern, so a pattern carries a whole-number cycle exactly when `2^K − 3^m` divides `S`, exactly when its composite `(3^m S; 0 2^K)` is conjugate to the zoom `(3^m 0; 0 2^K)` in `GL(2, ℤ)`, the group of the explainer's gaps and lens; `2^K − 3^m` is prime to 6 | `RH.Collatz.pattern_cycle_iff`, `RH.Collatz.pattern_cycle_iff_lens`, `RH.Collatz.whole_loop_is_cycle`, `RH.Collatz.cycle_window` | this project, on `RH.PenroseFocusing` |
| A Collatz cycle with one run of odd steps (Steiner's circuit) satisfies `2^k (2^l n + 1) = 3^k (n + 1)`, `2^{k+l} − 3^k` divides `2^l − 1`, and `K log 2 − k log 3 < 1/n ≤ 1/(2^k − 1)`; with the two-log bound, `k ≤ 1.7·10¹³`: finitely many circuits | `RH.Collatz.circuit_steiner`, `RH.Collatz.circuit_run_le` | this project, on `RH.TwoLogs.twoLog_lower` |
| A Collatz cycle with two runs of odd steps satisfies `2^{k₁}(2^{l₁} b + 1) = 3^{k₁}(n + 1)` and `2^{k₂}(2^{l₂} n + 1) = 3^{k₂}(b + 1)` at the starts `n`, `b` of its runs; their product bounds `K log 2 − m log 3` by `3/min(n, b)`, the residues `−1 mod 2^k` bound `2^m` by `2(min + 1)³`, and with the two-log bound every such cycle has `K ≤ 1.1·10¹⁴` steps: finitely many, with no numerical certificate | `RH.Collatz.tworun_class`, `RH.Collatz.tworun_small_start`, `RH.Collatz.tworun_bound` | this project, on `RH.TwoLogs.twoLog_lower` |
| Every Collatz cycle, read from its least element, is a list of runs (`k ≥ 1` odd steps then `l ≥ 1` even), and a cycle with `r` runs has `K < (8·10¹³ · 3^r (r + 1))²` steps: the run identity on each run makes `K log 2 − m log 3 < r/n₀`, the residues `−1 mod 2^k` chain `2^m ≤ (n₀ + 1)^{3^r}`, and the two-log bound bounds `n₀`; for each `r`, finitely many cycles, with no numerical certificate | `RH.Collatz.cycle_decompose`, `RH.Collatz.runs_cycle_heat`, `RH.Collatz.cycle_runs` | this project, on `RH.TwoLogs.twoLog_lower` |
| On a Collatz cycle the start ratios of the runs multiply to one, `2^K ∏ bⱼ = ∏ (3^{kⱼ}(bⱼ + 1) − 2^{kⱼ})`, and every start rides the naive staircase: `n₀ 3^{mⱼ}/2^{Kⱼ} ≤ bⱼ ≤ n₀ (1 + 1/n₀)^j 3^{mⱼ}/2^{Kⱼ}`; `1 → 2 → 1` gone round `t` times is `t` runs of `2t` steps, so a bound on `K` free of the number of runs can hold only for the least period | `RH.Collatz.runs_ratios_one`, `RH.Collatz.cycle_staircase`, `RH.Collatz.trivial_repeat_runs` | this project |
| Every run of `k` odd steps of a Collatz cycle ends at `−1 mod 3^k`: its start and end share one odd part `a`, `b + 1 = 2^k a`, `y + 1 = 3^k a`, so the cycle is the chain `3^{kⱼ} aⱼ = 2^{lⱼ}(2^{kⱼ₊₁} aⱼ₊₁ − 1) + 1`; the size `3^k ≤ y + 1` is the 2-adic one again, and every loop of fractions ends its runs at `−1 mod 3^k` at the prime 3 as well, since `2^K − 3^m` is prime to 3 | `RH.Collatz.cycle_residues`, `RH.Collatz.run_end_size_of_start`, `RH.Collatz.pattern_end_residue` | this project |
| At every prime `p` of the gap `2^K − 3^m` of a Collatz cycle, `2^K ≡ 3^m`, `S ≡ 0`, and the reciprocal heights of the naive staircase add up to zero, `Σ_{odd j} 2^j/3^{c(j)} ≡ 0 mod p`; over `ℚ` the same sum is `3n(2^K/3^m − 1)`. By Levi ben Gershon, `2^K = 3^m + 1` only at `(2, 1)`, so `1 → 2 → 1` is the one cycle whose gap has no primes, and every other cycle needs a prime `p ≥ 5` of its gap at which the sum vanishes | `RH.Collatz.cycle_heights`, `RH.Collatz.cycle_heights_mod`, `RH.Collatz.gersonides`, `RH.Collatz.nontrivial_cycle_prime` | this project |
| The prime 5 of a Collatz cycle's gap: `5 ∣ 2^K − 3^m` exactly when `K ≡ 3m mod 4`, `25 ∣ 2^K − 3^m` exactly when `K ≡ 7m mod 20`; there the cycle needs `Σ_{odd j} (−1)^{c(j)} 2^{j − c(j)} ≡ 0 mod 5` (odd steps in order, alternating signs, two to the halvings before each), equivalently `N₀ + 2N₁ + 4N₂ + 3N₃ ≡ 0 mod 5` over the classes of `j + c(j) mod 4`, and `Σ 9^{c(j)} 2^{j − c(j)} ≡ 0 mod 25` | `RH.Collatz.five_dvd_gap_iff`, `RH.Collatz.five_dvd_patGap_iff`, `RH.Collatz.five_count`, `RH.Collatz.cycle_five`, `RH.Collatz.cycle_twentyfive` | this project |
| The tower of 5: by lifting the exponent, `5^e ∣ 2^K − 1` exactly when `4 · 5^{e−1} ∣ K` for every `e`, so 3 is a power `2^{aₑ}` mod every `5^e` and `5^e ∣ 2^K − 3^m` exactly when `K ≡ aₑ m mod 4 · 5^{e−1}`; `aₑ = 3, 7, 7, 107, 607` up to 3125, and the stall at 125 is `2⁷ − 3 = 5³`, the gap of the cycle equation at `K = 7`, `m = 1` | `RH.Collatz.five_pow_dvd_two_pow_sub_one_iff`, `RH.Collatz.three_is_two_pow`, `RH.Collatz.five_pow_dvd_gap_iff`, `RH.Collatz.tower_stall` | this project |
| The test at 125: `3⁻¹ ≡ 42` and `2 · 42 ≡ 84 mod 125`, so `125 ∣ S` exactly when `Σ_{odd j} 84^{c(j)} 2^{j − c(j)} ≡ 0`; with `84 ≡ 2^{94}` from the tower it is a sum of powers of 2, `Σ_{odd j} 2^{(j + 93 c(j)) mod 100} ≡ 0 mod 125`; on a cycle with `K ≡ 7m mod 100` it must hold | `RH.Collatz.onetwentyfive_dvd_patGap_iff`, `RH.Collatz.onetwentyfive_dvd_patGap_iff_two_pow`, `RH.Collatz.cycle_onetwentyfive` | this project |
| The test at every power of 5: with `φ = 4 · 5^{e−1}` and `3 ≡ 2^a mod 5^e`, `5^e ∣ S` exactly when `Σ_{odd j} 2^{(j + a(φ−1) c(j)) mod φ} ≡ 0 mod 5^e`; for every `e` there is such an `a`, and every cycle whose gap `5^e` divides has `K ≡ am mod φ` and that sum vanishing | `RH.Collatz.five_pow_dvd_patGap_iff`, `RH.Collatz.cycle_every_five_power` | this project |
| A Collatz cycle in the icosian tower, the cyclotomic `ℤ₅`-tower of `RH.IcosianTower`: 3 is a primitive root mod every `5^{n+1}` and inert in every layer, as 2 is; with `σ_p` the automorphism `ζ ↦ ζ^p` of `ℚ(ζ_{5^{n+1}})`, `σ₂^K = σ₃^m` exactly when `5^{n+1} ∣ 2^K − 3^m`, so the 5-part of a cycle's gap is how far up the tower its two Frobenius powers agree, and at every such layer the sum of powers of 2 vanishes; `1 → 2 → 1` is in no layer | `RH.Collatz.three_order`, `RH.Collatz.frob_pow_eq_iff`, `RH.Collatz.gap_depth`, `RH.Collatz.cycle_icosian` | this project, on `RH.IcosianTower` and Mathlib's `autEquivPow` |
| The Collatz conjecture is exactly no nontrivial cycle and no divergent orbit: an orbit that reaches 1 stays in `{1, 2}`, so it is bounded and every cycle through it starts at 1 or 2; a bounded orbit takes `B + 2` steps through at most `B + 1` values, so it enters a cycle, and that cycle is `1 → 2 → 1`. The cycle half carries the run bound and the tests at every prime of the gap; the divergence half has nothing in the tree yet | `RH.Collatz.collatz_iff`, `RH.Collatz.collatz_of_halves`, `RH.Collatz.cycle_half_known` | this project |
| Terras's bijection for the Collatz map: the parities of the first `k` steps depend only on `n mod 2^k`, and residues mod `2^k` and words of length `k` are in bijection. The multiplier `3^m/2^k` of a word does not see the order of its letters, so `Σ_{r < 2^k} x^{m_k(r)} = (1 + x)^k`; at `x = 3` the multipliers average to one, at `x = √3` at most `2^k ρ^k` residues do not contract, `ρ = (1 + √3)/(2√2) < 1`. The conjecture is that every `n ≥ 2` drops below itself; the least element of a second cycle and of an escaping orbit never drops; and the numbers that never drop have density zero (Terras, Everett). The Frobenius word `σ₃^m σ₂^{−k}` of the steps fixes `ℚ(ζ_N)` exactly when `N ∣ 2^k − 3^m`, for every `N` prime to 6 | `RH.Collatz.terras`, `RH.Collatz.sum_pow_odd`, `RH.Collatz.collatz_iff_drops`, `RH.Collatz.least_not_drops`, `RH.Collatz.density_not_drops`, `RH.Collatz.frobWord_eq_one_iff` | this project, on the Gauss map's words (`RH.GravityLaw.ClassicalLimit.wordEquiv`) |
| The Collatz words of the residues mod `2^k` are the whole binary code `F₂^k`, a word's weight its number of odd steps, and the count of residues by odd steps is the weight enumerator of that code, `Σ_r x^{k − m} y^m = W_{F₂^k}(x, y) = (x + y)^k` | `RH.Collatz.codeword_bijective`, `RH.Collatz.wt_codeword`, `RH.Collatz.sum_words_wEnum` | this project, on `RH.CodeLadder.wEnum` |
| The Frobenius word of a contracting Collatz word and the Frey curve of its triple `3^m + (2^k − 3^m) = 2^k` see the same primes: the word fixes `ℚ(ζ_N)` exactly when `N²` divides the Frey discriminant, the legs `p ≥ 5` are the primes where it is trivial, and effective abc gives `2^k ≤ cutoff δ · (∏ legs)^{1+δ}`; on a cycle each such leg divides `S` | `RH.Collatz.frobWord_eq_one_iff_disc`, `RH.Collatz.mem_legs_iff_frobWord`, `RH.Collatz.abc_frey_legs`, `RH.Collatz.cycle_frey` | this project, on `RH.AbsoluteShtuka.freyMod` and `RH.AbcEffective.explicit_abc` |
| The holonomy of a Collatz word, the ordered product of the step matrices `(3 1; 0 2)` and `(1 0; 0 2)`, is `(3^m S; 0 2^k)`: every trace of every power and `det(1 − X H) = (1 − 3^m X)(1 − 2^k X)` see only the counts, so two words with the same counts are indistinguishable to every trace, Wilson loop and one-loop zeta factor; the order of the steps is the corner `S`, and a pattern carries a cycle exactly when its holonomy is scalar mod its gap, exactly when it is conjugate to its diagonal over `ℤ` | `RH.Collatz.holo_eq`, `RH.Collatz.holo_trace_eq_of_count`, `RH.Collatz.charpolyRev_holo`, `RH.Collatz.cycle_iff_holo_scalar`, `RH.Collatz.cycle_iff_holo_lens` | this project, against `RH.IharaKM.cycle_expansion` and `RH.Collatz.pattern_cycle_iff_lens` |
| The holonomy of a Collatz word is a similitude, with multiplier `3^m 2^k`, of the Gram `(0 G; G −2S)` of the binary form `G xy − S y²` whose roots are its two fixed points `∞` and `S/G`; the Gram has determinant `−G²`, the gap part of the Frey discriminant, and a pattern carries a cycle exactly when a unipotent shift makes it `G` times the hyperbolic plane, the shift being the cycle's own start | `RH.Collatz.holo_similitude`, `RH.Collatz.loopGram_det`, `RH.Collatz.cycle_iff_gram` | this project |
| A Collatz loop is a modification of `ℤ²` in the tree's shtuka language: the eigenvectors of its holonomy span the sublattice `{v : d ∣ v₁}`, `d = G/gcd(G, S)`, of index `G/gcd(G, S)`; against `ℤ²` this is a `LegModification` whose legs are the primes `p` of the gap with `p^{v_p(G)} ∤ S`, the primes where the cycle test fails, and a pattern carries a whole-number cycle exactly when the modification is balanced, its change of degree zero | `RH.Collatz.index_eigenLattice`, `RH.Collatz.mem_loop_legs_iff`, `RH.Collatz.cycle_iff_balanced`, `RH.Collatz.cycle_iff_degChange` | this project, on `RH.AbsoluteShtuka.LegModification` |
| Kneser's step at `p` and a Collatz loop's modification side by side: the Kneser step is balanced at index `p` and changes the lattice; the loop's modification never steps down, so it is balanced only when it changes nothing, and that is exactly a cycle | `RH.Collatz.kneser_balanced_nontrivial`, `RH.Collatz.loopMod_balanced_iff_trivial`, `RH.Collatz.cycle_iff_trivial`, `RH.Collatz.kneser_vs_loop` | this project, on `RH.AbsoluteShtuka.KneserData.kneser_shtuka` |
| The staircase of 2 and 3 never closes at the real place: the line `K log 2 = m log 3` meets `ℤ²` only at `0`, so the grid points near it never repeat. At the prime 5 the same grid is a stack of nested lattices, the `(K, m)` with `2^K = 3^m` mod `5^e`, of index `4·5^{e−1}`, meeting only at `0`: periodic at every level and at no limit | `RH.Collatz.slope_line`, `RH.Collatz.index_fiveLevel`, `RH.Collatz.fiveLevel_succ_le`, `RH.Collatz.fiveLevels_inter` | this project, on `RH.IcosianTower.two_order` |
| A Collatz orbit drops below its start at step `k` exactly when the prefix contracts, `3^m < 2^k`, and the start lies above that prefix's loop point `S/(2^k − 3^m)`: the `k` steps move `n` towards the loop point by the factor `3^m/2^k`; a cycle is a number equal to its loop point, and the conjecture is that every `n ≥ 2` lies above the loop point of some contracting prefix of its own orbit | `RH.Collatz.loop_identity`, `RH.Collatz.drops_iff_loop`, `RH.Collatz.cycle_iff_loopPt`, `RH.Collatz.collatz_iff_loop`, `RH.Collatz.least_below_loops` | this project |
| The loop point `S/(2^k − 3^m)` of a Collatz word has denominator `|G|/gcd(G, S)`, the index of the eigenlattice of its holonomy: the legs of the loop's modification, the primes where the cycle test fails, are the primes of the loop point's denominator, and a pattern carries a cycle exactly when its loop point is a whole number | `RH.Collatz.patLoopPt_den`, `RH.Collatz.loop_legs_eq_den`, `RH.Collatz.cycle_iff_den_one` | this project, on Mathlib's `Rat.den_divInt` |
| On the proof path's own terms a Collatz loop is one of Penrose's benches at the time `Λ = K log 2 − m log 3`: its holonomy's boost is `sinh²(Λ/2)`, the vacuum's boost at `e^Λ` (the upper end of `bench_chain`), outside the band at every length, its trace the real Hecke pair `q^ρ + q^{1−ρ}` with `ρ` never on the critical line. The Collatz form of the record's test that an attack must see what does not commute: two four-step patterns with equal counts and equal traces, one a cycle and one not, so no predicate of the counts and no function of the traces decides cycles | `RH.Collatz.loop_boost`, `RH.Collatz.loop_boost_vacuum`, `RH.Collatz.loop_outside_band`, `RH.Collatz.loop_rho_ne_half`, `RH.Collatz.same_count_test`, `RH.Collatz.no_trace_criterion` | this project, on `RH.GravityLaw.RootIILimit.Heat.boost` and `RH.WaveDoors.Band` |
| A failing gap prime for every one-run Collatz pattern (`k` odd steps, then `l` even) whose `3^k` does not begin with `k` ones in binary: the one-run pattern carries a cycle exactly when `2^{k+l} − 3^k ∣ 2^l − 1`, which forces `2^{k+l} − 2^l < 3^k`; otherwise its loop modification has a leg. The condition is one Diophantine statement on `log₂ 3`; the two-log bound excludes it past `k ≈ 1.7·10¹³`, and below `k = 5000` it holds only at `k = 1` | `RH.Collatz.one_run_cycle_iff`, `RH.Collatz.one_run_cycle_bits`, `RH.Collatz.one_run_failing_prime` | this project |
| Steiner's theorem in the kernel: a Collatz cycle with one run of odd steps is `1 → 2 → 1`, so every other one-run pattern has a failing gap prime. `log 2` and `log (3/2)` to 36 digits from the series of `log (1 + 1/a)`; a best-approximation lemma for adjacent fractions of determinant `±1`; the 29 convergents of `log₂ 3` up to `q₂₈ = 52449289519716`, past the two-log bound `1.7·10¹³`; so for `2 ≤ k ≤ 1.7·10¹³`, `3^k` never begins with `k` ones in binary | `RH.Collatz.steiner`, `RH.Collatz.no_leading_ones`, `RH.Collatz.best_approx`, `RH.Collatz.one_run_failing_prime_all` | this project; R. Steiner (1977) |
| Simons's theorem in the kernel: a Collatz cycle with two runs of odd steps is `1 → 2 → 1` twice round, so every other two-run pattern has a failing gap prime. The two run equations give the cube bound `(2^K − 3^m)³ 2^m < 8·2^{3K}`: the gap is exponentially small in the number of odd steps however they are split; with `log x ≤ x − 1`, `(K − m log₂ 3)³ 2^m < 27`, which `best_approx` at the convergents up to `q₂₉ = 431166034846567` excludes past the tree's bound `K ≤ 1.1·10¹⁴`; `m ≤ 21` by the kernel | `RH.Collatz.tworun_simons`, `RH.Collatz.tworun_cube`, `RH.Collatz.two_run_failing_prime_all`, `RH.Collatz.le_two_runs_trivial` | this project; J. Simons (2005) |
| No Collatz cycle has gap `2^K − 3^m = 5`: Herschfeld's equation `2^K = 3^m + 5` holds only at `(3, 1)` and `(5, 3)`, and none of the 13 patterns with those counts closes; with Levi ben Gershon every cycle other than `1 → 2 → 1` has gap at least `7`, which `1 → 2 → 1` twice round attains | `RH.CollatzTable.herschfeld_five`, `RH.CollatzTable.gap_five_no_cycle`, `RH.CollatzTable.nontrivial_cycle_gap_ge_seven` | this project; A. Herschfeld (1936) |
| A Collatz cycle sits on the history of Hartnoll–Yang's billiard started at `log₂ 3`: with one run of `k ≥ 5` odd steps, or with least element at least `2m²`, `K/m` is a convergent of `log₂ 3`, and the convergents are the eras of the BKL map; the table's area is `π(1 − ½ − ⅓)`, from the turns of order 2 and 3 at its corners, and its circle wall reverses the cycle | `RH.CollatzTable.one_run_convergent`, `RH.CollatzTable.cycle_convergent`, `RH.CollatzTable.convergent_era`, `RH.CollatzTable.table_area_corners`, `RH.CollatzTable.cycle_reversed_by_wall` | this project, on `RH.GravityLaw.GaussErgodic` and `RH.CMTorus` |
| A Collatz composite is a Frobenius pair at an imaginary angle: its entries `3^m`, `2^K` are the roots on the circle of radius `√(2^K 3^m)` at `θ = ±iΛ/2`, so `cos θ = cosh(Λ/2)` and no real angle exists, where every elliptic curve's Frobenius angle is real; modulo its gap `D` it is `3^m` times a translation about the cusp of order `D/gcd(D, S)`, the loop point's denominator, and a pattern is a cycle exactly when the composite is scalar mod `D`; `|SL₂(𝔽_p)| = p(p² − 1)` | `RH.CollatzTable.holo_roots`, `RH.CollatzTable.loop_angle_cosh`, `RH.CollatzTable.loop_no_real_angle`, `RH.CollatzTable.cycle_iff_scalar_mod_gap`, `RH.CollatzTable.addOrderOf_gap_translation`, `RH.CollatzTable.card_SL_two` | this project |
| Turok's bang and Hartnoll–Yang's billiard exclude each other: read off `diag(−1, t^{2pᵢ})`, Turok's free boundary quantity is `K^i_i μ_t = pᵢ t^{∑p−1}`, so the free boundary condition holds for a power law exactly when `p = 0` or `∑ pᵢ > 1`; every epoch of every BKL history solves Einstein's vacuum equations with `∑ pᵢ = 1` and violates it | `RH.FreeBoundary.kasner_free_iff`, `RH.FreeBoundary.epoch_not_free`, `RH.FreeBoundary.history_not_free` | this project, on `RH.TurokRecent.kasner_not_free` and Tzanavaris–Boyle–Turok (2026) |
| The BKL map predicts a numerical table of Hartnoll and Zhiboedov's veiled singularity: for every epoch whose ratio `q_in/q_out = ((u+1)/(u−1))²` is their row M2 (`26.81432`) to its printed digits, the epochs four, six, …, twelve bounces later have the ratios of their rows M3–M7 to five or six digits | `RH.VeiledTable.table_one`, `RH.VeiledTable.bkl_even` | this project, on Hartnoll–Zhiboedov (2026), Table 1 |
| Boyle and Turok's 2021 and 2022 moduli of one universe are one Landen step apart: the cross-ratio of the four roots `±α, ±β` of `λa⁴ − 3κa² + r` is `4t/(1 + t)²` at `t² = (α/β)²`, the ratio of the turning points; Legendre's curve at the first has the `j` of the `sn` time torus, at the second that of its quotient by `a ↦ −a`, and the two are 2-isogenous | `RH.LandenJoin.universe_landen`, `RH.LandenJoin.landen_isogenous` | this project, on Boyle–Turok (2021, 2022) |
| Deuring's criterion for discriminant `−7`, both directions: over an algebraically closed field of characteristic `p ≠ 2, 7` a curve with `j = −3375` or `16581375` has no point of order `p` exactly when `−7` is not a square mod `p`; the square root of `−7` is `2ω − 1`, `ω` the 2-isogeny of `y² = x³ − 35x − 98` to itself, with `ω² − ω + 2 = 0` | `RH.OggShtuka.exists_cm7_omega`, `RH.OggShtuka.exists_cm7_sqrt_neg_seven`, `RH.OggShtuka.deuring_criterion_neg3375`, `RH.OggShtuka.deuring_criterion_16581375`, `RH.ClosedPolynomial.hasse_3375` | the criterion is Deuring's; the proof is this project's, on the Fermat tree's 2-isogenies, degree form and ordinarity criterion |

## What is open

This is the frontier of the picture, in its own terms. Each item is a named Lean statement that is not yet a theorem, or what
is left around one that has just been proved.
The fuller account, with what each independent check found, is in [LIVE_PROOF.md](LIVE_PROOF.md) and in the record of
the joins, [dag/plans/2026-12-23_missing_joins.md](dag/plans/2026-12-23_missing_joins.md).

**1. The coupling has to run with the scale.** The two targets are open at the same place. In the picture's own
variable the scale is the rapidity `η = ½ log q` of the step: the continuum is `η → 0`, and the gap is proved for
large `η`.

- **Yang–Mills at weak coupling.** The gap is proved for SU(2) up to `β = 2/5` and for every SU(N) up to `β = 1/14`.
  Beyond that it is one of three equivalent-looking statements, none proved: one box whose side grows with `β`
  (`RH.OneBox.SmallBox`; the side is at least `(β/(80(2 log β + 58)))^{1/4}`), one doubling of scale along the block
  flow (`OneStepAbove`), or the finite-size correction to the free energy on a torus of side at most `exp(cβ)`
  (`SmallExcess`). That correction is bounded by a constant, uniformly in `β`, on such a torus, from Alpöge and
  Sussman's cube bound on their partition function, which is ours at `SU(N)` (`RH.CubeExcess.Theirs.cubeZ_su_eq_boxZ`),
  taken as a named hypothesis (`boundedExcess_of_theirs`); what is
  open is the constant below `1/1280` (`window_of_passage`); below it, the gap comes with one mass per block of
  their passage scale (`RH.CubeExcess.gap_of_passage`). After it, the transport of the gap along the family of OpenAI's construction. Of the target's fields
  the gap asks for one, the decay of the semigroup: the Hamiltonian's gap and the positivity of the mass follow from it
  (`hamiltonian_mass_gap_of`, `Δ_pos_of`), and the lattice fields hold for the action density
  (`actionObs_lattice_fields`). One route is closed: the Polyakov-gap statement of the compactified three-dimensional
  model is false as stated (`not_latticePolyakovGap1`). Towards it, proved: a wall twist passes through a block as flux, and
  what leaks is a commutator whose loss along its colour is half the square of its turn (`wall_after_blocking`,
  `shrink_eq_half_turn_sq`); a box that passes the gap's test has `β < 256 L₀⁸`, a power where an exponential is expected
  (`box_side_ge`); two turns of different colour leave the third, a floor for one pair of links (`two_turns_third`,
  `two_turn_floor`); the noise of the frames, which stopped ym_gap's rotor route in November, is free to undo
  (`decode_free`) and costs the whole cell when it is not (`undecoded_cost`). Computed, not proved: after decoding the bite is
  0.04 to 0.05 at every side from 3 to 8 once light's own share is taken out and the links are averaged and cleaned again (`CleanAgain.lean`; 0.3 to 0.7 here was mostly that share, corrected 2026-12-26). In Turok's order (`OnePrinciple.lean`) the open step is
  the sixth, strong at long distance.
- **The area law at weak coupling**: that the cost of a centre vortex falls with the area of its cross-section
  (`VortexArea`), with the no-flux half (`NoFluxDecay`). At strong coupling it is a theorem for every SU(N), and for the
  blocked SU(2) theory it is a theorem from every coupling (`blocked_flux_area`). What is missing is the comparison back
  to the fine lattice: a bound on the ratio of the two partition functions, where there are bounds from above on each.
- **The quantised whole metric** (`RH.GravityLaw.Root.RootII`). The limit of the lattices exists along subsequences
  under one uniform bound (`UniformTimes`). A limit field forces the lattice's gap to close like `1/n`, so the
  renormalisation has to run with the number of points: to zero, and no faster than `1/n²` (`core_window`). The average
  over the circle has to be treated apart, because the normalisation of the window leaves no limit field for an
  observable bounded below by a positive constant (`not_hasFields_scaled`); treated apart (`RootIISplit`), it leaves
  one quantity open, a heat of the made states growing at least like `1/(ħZ)` (`split_no_small_heat`). The form with
  the steep fields tied to the plain ones by `1/√Z` is refuted (`not_rootIISplitTied`); which fields carry the
  classical limit is open. No field is proved or refuted inside that window, and the statement that allows it
  (`RootIIRen`) is not known to be satisfiable. Open inside it: `UniformSpeed`, the causal clauses (`LatticeCausal`;
  the energy half is proved, `gowdy_energy_le`, and the commutators do not follow from it), the decoupling for the
  fields (`UniformDecoupling`). At one time: `ManyPoints.ContinuumCore`.

**2. The waves.**

- **Ramanujan's bound and the zeros on the line** (`RamanujanPetersson`, `WaveZerosOnLine`). The checks of the joins
  found that every form of these two in the tree is the statement itself reworded. A proof needs an object not yet
  tied to a wave: a functorial lift, a Dedekind factor, or a group that contains the wave's angles.
- **The symmetric square** (`SymSqEntire`), the first step of the first of those routes. It is exactly the vanishing
  of the Rankin–Selberg integral at the zeros of `ξ` (`symSqEntire_iff_rankinDivisible`). It is **proved**
  (2026-12-25, `RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`, `Vendor/Whole/Dec25/SymSqEntire/Shimura/`): the
  completed symmetric-square `L`-function of every odd Hecke wave of the table is entire, by Shimura's integral in the
  Maass case, with Gauss's sign of the quadratic Gauss sum at every odd prime proved on the way (`gaussSign`). Three
  independent checks of the whole chain confirmed it. It gives no bound, and no theorem yet uses it.
- **The classical limit**: Lindenstrauss's theorem, as the one statement `VagueLimitsAreArea`. Soundararajan's half is
  proved (`noEscape`). On Lindenstrauss's route the estimate behind Hecke recurrence is proved for the waves themselves: two consecutive
  Hecke spheres around any point hold a fixed share of `|ψ(z)|²`, for every `|λ_p| < p + 1` (`RH.QUE.wave_pair_spread`, `wave_ball_spread`, from
  the conserved energy of the sphere sums, `sphere_energy`); and the engine of the entropy bound: the pretrace formula twisted by Hecke operators and the amplified
  inequality `|h(s_j)|² (Σ_{p∈P} p/4)² |ψ_j(z)|² ≤ ‖A‖²` with the Bourgain–Lindenstrauss amplifier (`twisted_pretrace`, `amplified_BL`), its right
  side a sum over Hecke returns. The kernel tuned to a wave has the local Weyl size: the tree's kernel at the origin is
  `(1/4π) ∫ h(r) r tanh(πr) dr`, and every wave has `|ψ_j(a)|² ≤ C |Im s_j|` at the points at distance `ε` from the walls
  (`RH.QUE.kinv_zero_spec`, `local_weyl_table`), the bound the amplifier has to beat; the count of Hecke returns is left. The microlocal lift,
  the entropy and the classification are not in Lean.
- **The Sato–Tate law** for one wave over all primes: the moments `k ≥ 3` (`SatoTateMoments`).
- **At level 2**, for the walk on SU(2): Deligne's bound in weight 3 and above (`FormsRamanujan`), and two statements
  for the full correspondence (`MultOne`, `EichlerBasisAt2`).

**3. Where the two targets meet.**

- **A Hecke object in Wilson's theory.** The walks of the shtuka have a gap from Ramanujan's bound; the step from the
  walks to the four-dimensional lattice is open, and the nine class inputs once offered for it carry no number theory
  (they are `DescentDecay`). In the theory with Hurwitz plaquettes a loop of width one carries a Hecke eigenvalue;
  nothing wider does.
- **Yang–Mills on a dynamical metric**: the statement in which the two targets are one. Untouched.
- **The heat of the lattice and the thermodynamics of the holes.** Joined since 2026-12-25 by Gibbs's inequality on the
  lattice itself (`flipEntropy_le`), with the hole's area law as its equality case for another body. Open: that the
  evolved state is thermal, and any statement uniform in the number of points. The free lattice says which one to ask
  for: the flips and their entropy are uniform and the heat is not (`flips_not_heat`), and on the table a bound on the
  entropy does not bound the heat (`entropy_not_heat`).

**4. The object above rank 8.**

- The glue above rank 8 as one object over all primes and infinity (`RH.GlobalShtuka.GlobalShtuka`, a candidate
  definition; two hypotheses, `CountCL` and `DeligneDelta`, remain in its rank-16 picture). Its rank-`8k` table
  `photonGenus` is proved not to be the genus of any lattices (`photonGenus_not_genus`), so above rank 24 the table of
  the actual lattices is still to be built.
- That the rank-`8·4ⁿ` tower is the Barnes–Wall tower.
- The amplituhedron's canonical form beyond polygons (`k ≥ 2`, or `m = 4`); the wavefunction read off the cosmohedron as its
  canonical form.

**5. Between the two sets of proofs.**

- OpenAI's price and Alpöge's price as one structure, and their two product formulas as one statement.
- OpenAI's route to abc over number fields, now that Alpöge's proof is in the tree: its one step `NFProbes` at fields
  with several infinite places, where one improved block no longer gives a gain at every place. At one infinite place
  it is proved with the power 201 (`probesOnePlace_201`); the power 1 by that route would need probes other than
  OpenAI's forms.
- Three of Alpöge's proofs whose Lean is not built at this pin, so that what rests on them carries a named hypothesis:
  Zilber–Pink (`ChebotarevOfBundle`, `ZilberPinkOfInput`; the bundle itself is proved), Serre's uniformity
  (`freyAB_full` takes `SerreUniformityRatAbove`), and Szpiro over the rationals (`szpiro_freyAB` takes
  `OverRationals`).
- `TunnellNeighbours p S` at every odd prime `p > 17`, which with `tunnell_difference` gives `GenusHeckeEigen` there;
  one certificate per prime is found by search, so the open part is a uniform argument.
- The special-value formula behind Tunnell's criterion (`GenusRatioFormula`): the central values of the twists of
  `y² = x³ − x` as squares of the difference between two ternary lattices. With it, congruent numbers are decided by a
  finite count.
- A curve over ℚ of rank 33. A computation, not Lean (`scripts/rank33/`): the family behind the rank-32 record has a
  generic Mordell–Weil lattice of rank 17 and determinant 1152, recovered with 17 integral sections, and the record's
  32 points are those 17 and 15 more of its own fibre. Elkies' sieve over the fibres was calibrated, putting the two
  known rank-32 fibres at z = 8.2 and 9.1 over the primes to 10⁶ against at most 3.8 for 2000 random fibres, and then
  stopped (Tom: derive it, not search). The derivation: base change along a double cover branched at the roots of a
  quadratic `f` gives rank `17 + r_f` over `ℚ(s)`, `r_f` the rank of the quadratic twist over `ℚ(T)` (at most 20), so
  `r_f ≥ 16` gives rank 33 over `ℚ(s)`, and Silverman's specialization theorem then gives infinitely many curves of
  rank 33 over `ℚ`. Computed: the hole code of `L/2L` and the sections of the twists, grouped by `f` (`twist_*` in the same
  folder); every one of the 41,583 hole quadratics adds exactly one, and Rosen–Silverman over 223,028 small twists adds none
  (mean 0.00, sd 0.06), so this base change gives 18, not 34. Active holes do not predict rank, the full 2-descents on the
  record were stopped with no output, and all runs stopped on 26 December (`intake/raw/plans_2026-12-25/rank33_search/NOTES.md`).
- Mazur and Ribet's statement (`MazurRibet`); the end of the Fermat route does not need it, since OpenAI's Beal proof
  gives it in the tree.
- The zeta function of a curve beyond `H¹`. At the bad primes the factor is still the motive's, not the point counts
  (the nonsingular points of a singular cubic, `pⁿ − a_pⁿ` over `𝔽_{pⁿ}`, would add `∏_{p | N} (1 − p^{−s})`, zeros on
  `Re s = 0` only). The symmetric powers of `L(E, s)`, whose Riemann hypothesis OpenAI claimed on 19 December without
  Lean, are not stated; the tree has Langlands' argument that Ramanujan's bound is the trivial bound on every symmetric
  power (`RH.BilliardBound.ramanujan_iff_symTrivial`).
- Four statements of transcendence (Schanuel's conjecture and three consequences) are here as statements only.
- The coupling of light. The thesis's equation `β = 137 + Tr[B (β − B)⁻¹] + 1/240` at level 167 says the inverse
  coupling is a bare value plus the mean number of steps of walkers who pay the coupling at every step; it has one
  solution, `137.036032 < β < 137.036033`, which is not the measured `137.035999177(21)`, and every `β > 3` is the dressed
  value of exactly one bare value, so the walks select none (`steps_is_mean`, `light_at_167`, `not_measured`,
  `every_coupling`).

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Lean's version manager. The repository is large, so take a shallow clone:

```bash
git clone --depth 1 https://github.com/latticedefect/unified-field-lean.git
cd unified-field-lean
lake exe cache get
lake build +FinalCheck
```

[FinalCheck.lean](FinalCheck.lean) compiles only if both Riemann hypothesis theorems rest on the three standard axioms and
nothing else. The first build compiles about 2,100 modules besides Mathlib. To check another result, build its module and run
`#print axioms` on its name. For Birch and Swinnerton-Dyer, `lake build Vendor.Whole.Dec24.DensityFunctional.Axioms.WeakBSDApplied`
prints the axioms of the rows above; it compiles OpenAI's whole rank proof, about 15,000 modules, and one Lean process needs about
15 GB of memory.

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.lean](lakefile.lean).

## Where things are

| Path | What it holds |
|---|---|
| [dag/plans/2026-12-25_big_picture.md](dag/plans/2026-12-25_big_picture.md) | the big picture: every body of work and how they are one |
| [docs/notes/](docs/notes/README.md) | five notes, each a place in the one picture, with the axioms of their theorems printed |
| [LIVE_PROOF.md](LIVE_PROOF.md) | the two targets, link by link |
| [dag/viewer/](dag/viewer/) | the pages, live at [latticedefect.github.io/unified-field-lean](https://latticedefect.github.io/unified-field-lean/overview.html): `yangmills.html`, where the lattice gap is proved and where it is not; `hodge.html`, the Hodge classes of the powers of an elliptic curve; `strings.html`, the lattices of the heterotic strings, the walls of eleven dimensions and a certified de Sitter minimum; `bsd.html`, the rank statement, heights and the congruent numbers; `amplituhedron.html`, positive geometry and the cosmohedron; `collatz.html`, what is proved about the Collatz map; `density.html`, the Hohenberg–Kohn argument with primes in place of points in space; `penrose.html`, eight ideas of Roger Penrose and what is proved about each; `hysteresis.html`, the two wells of the hole's free energy on the band (2√q, q + 1), the ladder and the gauge side, the condensations at its edges and the network averaged over every Z₂ flux; `hartnoll.html`, Hartnoll and Yang's billiard at the end of time (Root I) and Boyle and Turok's universe as a point of its table; `dec28.html`, the theorems of 27 and 28 December as pictures; `gallery.html`, the pictures the proofs make (the half-plane of holes, E₈ as four crystals glued by the tetracode, the Mixmaster billiard and its quantum waves on the same table (the odd Hecke–Maass forms, found in the page, on the parabola Laplacian = generator² + ¼ of Root I's item 4), a Conway–Coxeter frieze, Penrose's sky, the colour clock set by a hole's spin, the primon gas silent at the zeros of ζ and L(χ₋₃), the horizon's light cones tipping over, a Gowdy spike, the wave from the cusp at the table's two corners (a hole's mass at i, a crystal's colour at ρ, silent together at the zeros of ζ), a five-fold node twisting the colours, a hole's spin as the prime two, and Hilbert–Pólya for Laugesen's operator in three: Pólya's kernel on its strip with Hardy's shift, an eigenfunction's W curve closing exactly at a zero, and the metric's weights at the zeros below 100 as the archimedean factor times |ζ′(ρ)|, and the Grassmannian ladder in four: six mutations turning the Gr(3, 8) seed into the E₈ diagram and its 240 roots on eight circles of thirty, the 2 × b seeds of Gr(3, b + 4) on a helix adding E₈ ⊕ U ⊕ U every turn with the rungs Gr(3, 6χ + 2) the frame lattices of elliptic surfaces, the ladder's spectrum against its symbol (1 + z + z²)(1 + z⁻²) with Szegő's sixth made the exact count 2⌊b/6⌋, and eight draggable points of the plane with their pencil of cubics, its ninth point, the twelve nodal fibres and the 56 Plücker roots), each tied to its theorems; `notebook.html`, the running record with live figures; `dec25.html`, the day's theorems with their axioms |
| [the film](https://latticedefect.github.io/unified-field-lean/film.html), on one page with its chapters: [I](https://latticedefect.github.io/unified-field-lean/explainer_part1.mp4), [II](https://latticedefect.github.io/unified-field-lean/explainer_part2.mp4), [III](https://latticedefect.github.io/unified-field-lean/explainer_part3.mp4), [IV](https://latticedefect.github.io/unified-field-lean/explainer_part4.mp4), [V](https://latticedefect.github.io/unified-field-lean/explainer_part5.mp4) | an animated account in five parts, just under two hours, with subtitles and a chapter for each section: I, the questions; II, how they are proved; III, how they connect; IV, Turok, Hartnoll, the M-theory vacuum and Connes: real time and imaginary time as one turn, followed by one Hecke wave; V, Penrose: the aeon, the energy of a spinning hole, flux, the codes, the cyclotomic circle, the fold, the icosians, the amplituhedron, twistors, E₈ and the Myers–Perry hole glued from planes, and the light cone's one minus sign. What each sentence and picture rests on, and what is claimed, open or schematic, is in the [storyboard](scripts/explainer/STORYBOARD_3B1B.md) |
| [scripts/explainer/SCRIPT_V2.md](scripts/explainer/SCRIPT_V2.md) | the script, version 2, not yet animated: 57 chapters in five parts, the words with what each chapter puts on screen and the theorems it is taken from |
| [dag/STATE.md](dag/STATE.md) | the state of the whole project |
| [dag/YM_MAP.md](dag/YM_MAP.md), [dag/ROUTES.md](dag/ROUTES.md) | the Yang–Mills map; the routes to the Riemann hypothesis, read off Lean |
| `Theorems/`, `Solutions/`, `Definitions/` | frozen statements, their proofs, and the definitions they use |
| `Vendor/Whole/` | the working Lean, by date and subject |
| `Ports/` | proofs by others, repaired for this project's Lean and Mathlib versions |
| `compute/`, `Certificates/` | computations, and the data the kernel checks |
| `intake/` | working notes and copies of outside sources |
| `paper/`, `docs/`, `blueprint/` | write-ups, working rules and the blueprint |

## Built on

- [openai/math](https://github.com/openai/math): the extended Riemann hypothesis, abc, Beal, and Birch and Swinnerton-Dyer
- [yang-mills-group/YM](https://github.com/yang-mills-group/YM): the package of OpenAI's Yang–Mills submission
- [grh-compact](https://github.com/lsernau/grh-lean): the generalised Riemann hypothesis
- Levent Alpöge's proofs, in the [edition published with Andrew Sutherland's report](https://math.mit.edu/~drew/alpoge-anon-claude/)
- [Fermat's Last Theorem](https://github.com/anthropics/fermats-last-theorem) by Anthropic
- [Prove2me](https://github.com/prove2me/prove2me_workspace): the workspace layout, `SKILL.md` and `references/`
- [Mathlib](https://github.com/leanprover-community/mathlib4) and the Lean community

[ATTRIBUTION.md](ATTRIBUTION.md) gives the commit, licence and location of each, and names the other libraries used.
