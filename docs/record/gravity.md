# Gravity and the waves

From Einstein’s equations to quantum waves near a singularity, black holes, and the two statements of quantum gravity.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Quantum gravity: Root I and Root II, in 3D](https://latticedefect.github.io/unified-field-lean/roots.html), [Hartnoll and Yang](https://latticedefect.github.io/unified-field-lean/hartnoll.html), [Boyle and Turok](https://latticedefect.github.io/unified-field-lean/turok.html), [Penrose](https://latticedefect.github.io/unified-field-lean/penrose.html), [Hysteresis and condensation](https://latticedefect.github.io/unified-field-lean/hysteresis.html).

**On this page**

- [Gravity](#gravity)
- [Hecke operators from Einstein's equations](#hecke-operators-from-einsteins-equations)
- [Waves on the modular table, and an answer to a question of Hartnoll and Yang](#waves-on-the-modular-table-and-an-answer-to-a-question-of-hartnoll-and-yang)
- [No mass escapes to the cusp](#no-mass-escapes-to-the-cusp)
- [Both open targets stop at one wall: the coupling has to run with the scale](#both-open-targets-stop-at-one-wall-the-coupling-has-to-run-with-the-scale)
- [What the running has to be, on both sides](#what-the-running-has-to-be-on-both-sides)
- [Root II with the circle's average treated apart](#root-ii-with-the-circles-average-treated-apart)
- [Root II is a theorem](#root-ii-is-a-theorem)
- [The limit of the lattices of the whole metric exists](#the-limit-of-the-lattices-of-the-whole-metric-exists)
- [The flip is the energy](#the-flip-is-the-energy)
- [Heat, entropy, the gap and the area law are one inequality](#heat-entropy-the-gap-and-the-area-law-are-one-inequality)
- [The torus of a universe carries the Eisenstein lattice, and a prime's hole is a closed orbit of the table](#the-torus-of-a-universe-carries-the-eisenstein-lattice-and-a-primes-hole-is-a-closed-orbit-of-the-table)
- [The black hole of a prime, with its thermodynamics](#the-black-hole-of-a-prime-with-its-thermodynamics)
- [The horizon equation is a Hecke factor in every dimension](#the-horizon-equation-is-a-hecke-factor-in-every-dimension)
- [Hysteresis: the spectral gap is the width of the loop](#hysteresis-the-spectral-gap-is-the-width-of-the-loop)
- [Bose condensation sits on the edges of the band](#bose-condensation-sits-on-the-edges-of-the-band)
- [The light cone of a prime](#the-light-cone-of-a-prime)
- [Trapped light, and the ergosphere of a prime](#trapped-light-and-the-ergosphere-of-a-prime)
- [The two speeds of light round a spinning hole](#the-two-speeds-of-light-round-a-spinning-hole)
- [Mass is the turning of the charged part round the Higgs value](#mass-is-the-turning-of-the-charged-part-round-the-higgs-value)
- [Entropy](#entropy)
- [The Ricci flow of a closed universe is Einstein's equations in imaginary time, and its universes are modular](#the-ricci-flow-of-a-closed-universe-is-einsteins-equations-in-imaginary-time-and-its-universes-are-modular)
- [What a closed universe that pauses forever would be](#what-a-closed-universe-that-pauses-forever-would-be)
- [A horizon is one sign](#a-horizon-is-one-sign)
- [Penrose, three times](#penrose-three-times)
- [The bang's half-turn, and when it twists time](#the-bangs-half-turn-and-when-it-twists-time)
- [A universe that torsion turns round](#a-universe-that-torsion-turns-round)
- [Turok's four-derivative field: its Ward identity, Krein index and Born rule](#turoks-four-derivative-field-its-ward-identity-krein-index-and-born-rule)
- [Coley's open problems, stated against the tree](#coleys-open-problems-stated-against-the-tree)
- [A de Sitter vacuum, certified](#a-de-sitter-vacuum-certified)
- [One crystal's colours, read at one time and over all times](#one-crystals-colours-read-at-one-time-and-over-all-times)
- [Where the boost of a rung passes one half](#where-the-boost-of-a-rung-passes-one-half)
- [Dirac's operator as a hop, with light and colour on the links](#diracs-operator-as-a-hop-with-light-and-colour-on-the-links)
- [Classical theorems first proved in Lean here](#classical-theorems-first-proved-in-lean-here)

## Gravity

Hecke operators are derived from Einstein's equations: the degree-`p` covers of the symmetry torus of a
solution are again solutions, and summing over them is `T_p` (`coverOp_eq_heckeOp`). From the vacuum equations to the
Hecke waves on the modular table is one theorem (`RH.GravityLaw.Root.RootI`), and every step of it is here:
- near its singularity every homogeneous vacuum universe of Bianchi type IX, rescaled, has along a subsequence a
  billiard on the modular table as its limit (`approach`, `table_of_bianchiNine`), and the walls come out of the
  quantised constraint (`quantum_walls`);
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

## Hecke operators from Einstein's equations

A space-time with two commuting symmetries carries a torus. Its covers of degree `p` are again solutions of Einstein's
equations, `log p` earlier in time, and the sum of a wave over them is the Hecke operator at `p`. The sum over all
covers is the wave times its `L`-function (`coverOp_eq_heckeOp`, `wave_cover_sum` in
[GravityLaw](../../Vendor/Whole/Dec24/GravityLaw/)). The whole chain from the vacuum equations to the Hecke waves is
one theorem of 45 clauses (`RH.GravityLaw.Root.RootI`).

With many points of space at once the operators act on the interacting theory too. Put the billiard at each place of a circle, let neighbouring places
pull on each other by their distance, and fold the whole circle into the table by one common map. Then for every prime `p` the operator that moves every place
by the same map of `T_p` is a bounded symmetric operator on the quantum states (`heckeU`, `heckeU_symm`); it commutes with the Hamiltonian at every
strength of the coupling, for every number of places (`heckeU_commutes`), and with a unitary evolution of the quantised wave map, so its mean is conserved
along it (`exists_hecke_gowdyFlow`, `hecke_conserved`). At the shapes of a space-time at the lattice points, `log p` later, it is the sum over the `p + 1`
covers of degree `p` (`heckeDiag_sampled`), and for one place it is the tree's `T_p` (`heckeU_one`). When each of two or more places is folded by itself, the
same operator commutes at no coupling, and the operator at one place only without coupling (`heckeAll_never_commutes`, `heckeOne_not_commutes`). The names are
in [HeckeUnfolded](../../Vendor/Whole/Dec29/HeckeUnfolded/). The number of places is finite; the only bound there is `p + 1`.

## Waves on the modular table, and an answer to a question of Hartnoll and Yang

Odd Maaß waves that are Hecke eigenfunctions at every prime exist, proved from Mathlib's definitions with no trace
formula (`RH.BilliardBound.exists_hecke_wave`). The project has their Fourier coefficients, Hecke's recursion, the
functional equation, the Euler product and the Rankin–Selberg pole, and proves that no such wave's `L`-function is a
product of two shifted zeta functions, and that its local characters never glue to one global character
(`RH.BilliardBound.HeckeWave.no_eisenstein`, `no_global_character`), the question of their equation (117). Under
Ramanujan's bound for the wave, the mean of `cos 2θ_p` over the primes is `−½`, the Sato–Tate value
(`RH.PrimeLayer.mean_cos_two_theta`).

## A cycle of the billiard is a knot that the discriminant counts

A path of the billiard that repeats is a periodic point of the Gauss map of the eras; its matrix is `∏ (a 1; 1 0)`, `a` the number of Kasner epochs in each era, and the cycles are the hyperbolic classes of the modular group (`orbitClasses`). Such
a cycle is a closed path of lattices (`Axis.cycle_closed`), and the discriminant `Δ` of a lattice is never zero. **Once round a cycle of `2m` eras `Δ` turns round zero exactly `a₀ − a₁ + a₂ − … − a_{2m−1}` times**
(`RH.EraKnot.era_knot`); the cycle with eras of `a` epochs and of one gives `a − 1` (`two_eras`), and a cycle of an odd number of eras, run twice, gives `0` (`odd_cycle`). The reason is Dedekind's `log η`: of the two shears of the lattice
that make up the eras, `z ↦ z + 1` adds one turn to `log Δ` (`logD_T`) and `z ↦ z/(z + 1)` takes one away (`logD_R`, from `logD_S`), and on matrices without negative entries the turns add up (`Turns.mul`, `turns_Pm`). The number is
Rademacher's function. Since `1728 Δ = g₄³ − g₆²` (`Axis.trefoil`), the path `(g₄, g₆)` never meets the curve where the cube is the square (`Axis.off_trefoil`), whose link is the trefoil. Lean: [EraKnot](../../Vendor/Whole/Dec29/EraKnot/).

**The turns of `Δ` are Gauss's linking number with the trefoil** (`RH.GhysLink.ghys`, `turns_eq_linking`): Ghys's theorem (2007), for the cycles of the billiard. Laid out in space from any point of the three-sphere that is on neither curve, the cycle, that is
`(g₄, g₆)` of its lattices with the size taken out, and the trefoil `(e^{2iu}, e^{3iu})` have the linking number `a₀ − a₁ + a₂ − …`. The proof is by Gauss's integral itself. On the sphere it is bounded where a curve runs through the point at infinity, depends continuously
on the curves (`I_contAt`), is a whole number (`I_int`), and is the same from every viewpoint (`I_view`). Along paths of lattices it adds up (`F_add`), depends only on the first and the last basis (`F_path`, because round a square of lattices it is zero, `square`), and does not see a change of basis
(`F_deck`). So each of the two shears has a number, the second is minus the first (`links_R₁`, the crossover), and they add up along the eras (`links_Pm`), just as the turns of `log Δ` do. One loop is left: high in the cusp a shear is a small ring round the knot in the disc of `q = e^{2πiτ}`, where
`E₄ = 1 + 240 q + …` and `E₆ = 1 − 504 q − …`, and by the jump of the linking number at a crossing (`Crossing.jump`) it is linked with the knot once (`ring_link`, `F_shear`). Lean: [GhysLink](../../Vendor/Whole/Dec29/GhysLink/).

**The number from the matrix alone.** If `(a b; c d)` is the matrix of the cycle, its linking number with the trefoil is `(a + d)/c − 3 − 12 s(d, c)` (`RH.DedekindSum.ghys_dedekind`), with Dedekind's sum `s(h, k) = Σ_{r < k} ((r/k)) ((h r/k))` (`ded`); the eras need not be known.
It is Dedekind's transformation of `log Δ = 24 log η` (`dedekind_log`), for every matrix without negative entries. Every such matrix is a word in the two shears (`pos_word`); one more shear of the first kind leaves `s(d, c)` as it is (`ded_period`), one of the second kind takes it to `s(d, c + d)`
(`ded_shift`), and for that one needs **Dedekind's reciprocity law** `s(h, k) + s(k, h) = −¼ + (h/k + k/h + 1/(hk))/12` (`reciprocity`), proved by counting the points under a line by columns and by rows (`count_twice`). In the formula `a + d = λ + 1/λ`, `2 log λ` the length of the cycle
(`ghys_length`). Lean: [DedekindSum](../../Vendor/Whole/Dec29/DedekindSum/).

## No mass escapes to the cusp

Soundararajan's theorem is proved for the odd Hecke waves of the table: the mass of a wave above height `Y` is at most
`2³² Y^{−1/4}` of its mass, from a bound on the partial sums of `|b(n)|²` for any sequence with Hecke's recursion
(`mass_ratio`, `cusp_le`, `noEscape`); three independent checks confirmed it. No bound on the size of the coefficients
is used, so it does not wait for Ramanujan's conjecture. The rate is weaker than the published `(1 + log Y)/√Y` and
says nothing below `Y = 2¹²⁸`; the limit is what is needed. With it the classical limit of the waves follows from
Lindenstrauss's theorem as published, and from nothing else (`limitsAreArea_of_vague`, `que_of_limitsAreArea`); that
statement is equivalent, with nothing assumed, to quantum unique ergodicity and to the bare existence of the limits
(`limitsAreArea_equivalents`). The arithmetic half of no escape also holds, with one constant, for every eigenform of
Eichler's link at every spin (`link_mass_ratio`).

## Both open targets stop at one wall: the coupling has to run with the scale

For Yang–Mills a box that meets the one-box criterion has a side above `(β/(80(2 log β + 58)))^{1/4}` for SU(2), so no
fixed box serves weak coupling (`side_ge_two`, `fixed_box_fails`). For the quantised metric a limit field forces the
gap of the lattice to close like `1/n` (`gap_closes`), and with the fluctuations suppressed the limit stands still
(`still_weak`). For insertions of bounded slope this is a window: the renormalisation has to tend to zero, so the
unrenormalised lattice is excluded, and it cannot fall faster than `1/n²` (`core_Z_zero`, `no_core_one`,
`core_window`). A field with light cones needs heat that is not bounded in the number of points (`core_window`). Where
`Z` stays above a positive number the reason is that a bound would make every state made by insertions the same state,
a universe with nothing in it (`heat_unbounded_of_field`, `collapse_of_uniformEnergy`). A gap uniform in lattice units
and a continuum limit with something in it exclude each other at a fixed coupling, for the circle of tables and for
the Yang–Mills lattice alike (`ym_uniformTime_trivial`). In the picture's words: the rapidity of the step has to
depend on the scale.

## What the running has to be, on both sides

For the quantised metric it runs to zero, at every time. If the lattices have limit fields, and the insertions are as
steep as the window allows, then the gap of the evolution is bounded in the number of points, and the coupling factor
`Z → 0` follows from the rest of the statement instead of being asked for (`gap_le_scale`, `rate_gap_bounded`,
`Z_zero_normalised`, `renWindow_iff_of_limits`). That normalisation has a price: put on an observable that stays above
a positive constant, with nothing subtracted, it leaves no limit field (`not_hasFields_scaled`), so the part of the
field that is constant round the circle has to be treated apart from the waves. These are necessary conditions, and no
limit field with the light cones is known. For Yang–Mills the blocking and the running nearly cancel, and the
difference matters. Along a family that runs as OpenAI's does, `a · 2^{32β/C}` tends to infinity, `C` the Casimir of
the adjoint (`blocked_length_unbounded`). By a hand expansion of the block step `32β/C` is the number of doublings
down to strong coupling, `1.03` times what asymptotic freedom allows; for SU(2) Lean has it as an upper bound
(`steps_sharp`). So a comparison that loses a bounded amount over all its doublings gives a gap at each coupling and
still not the gap of the continuum.

## Root II is a theorem

`RH.GravityLaw.EinsteinLimit.rootIIJoint`, 31 December 2026, no hypothesis, standard axioms; confirmed by an independent checker. The Lean is `Vendor/Whole/Dec30/EinsteinLimit/`, the proof on paper `NOTES.md` and `ONLY.md` there.

Across the walls: on the lattice with one set of labels for the whole of space, which is the symmetry gravity has (`RH.LatticeWork.axes_fixed`), the first half holds without the condition that the points stay in one copy of the table (`RH.GravityLaw.UnfoldedLimit.everySolutionU`, `wavy_followed`, the same day, [UnfoldedLimit](../../Vendor/Whole/Dec31/UnfoldedLimit/)). Left out are universes that lie wholly on one wall at some time.
The second half holds there too (`RH.GravityLaw.UnfoldedOnly.rootIIUnfolded`, no hypothesis, the same day, [UnfoldedOnly](../../Vendor/Whole/Dec31/UnfoldedOnly/)): the states have bounded energy, and every periodic metric of class `C²` that such states follow solves Einstein's equations for `P` and `P'`, whatever walls it crosses, if no open piece of space and time lies on them (`onlySolutionsU`). One vacuum metric that crosses a wall is in both halves (`wavy_both`). Not proved there: the polarised metrics.

**All of Einstein's vacuum equations hold across the walls** (`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`, no hypothesis, 2027-01-01, [UnfoldedMomentum](../../Vendor/Whole/Jan01/UnfoldedMomentum/), join 782). Ask that the energy of the states tends to that of the metric's two waves and that their momentum round the circle, over every stretch of time, tends to zero. Such states follow every Gowdy vacuum metric that no relabelling fixes as a whole, and only vacuum metrics, with `λ`. The metrics may cross any walls and meet them in a null set of space and time; one that crosses `|z| = 1` is in both halves (`wavy_vacuum_both`).
The momentum is made of the steps from point to point and the gradients, and these turn together when all of space is relabelled, so no copy of the table has to be chosen. Not proved: this for universes on a wall on more than a null set.

**On a wall** ([OnTheWall](../../Vendor/Whole/Jan01/OnTheWall/), join 784). For the two waves no condition on the walls is needed: whatever states of bounded energy follow solves Einstein's equations for `P` and `P'` (`RH.GravityLaw.OnTheWall.onlySolutionsAll`, `rootIIAllWalls`, no hypothesis). A wall is a straight line of the half plane, so a universe on it moves along it, and there the fields see it. Every polarised vacuum universe is followed, on a wall or not, if at no time `P` is the same all round the circle (`polarised_followed`; one on `Re z = 0` at all times, `wavy_on_wall`). Not proved: that it is followed when it is, as Kasner's is.

Four smaller theorems of the same day ([LeadJoins](../../Vendor/Whole/Jan01/LeadJoins/), join 783). Gravity's lattice on three or more points has infinitely many pairs of levels with one energy (`RH.LeadJoins.twins_infinite`), so it can be constant in time, have exactly the thermal counts and not be warm (`gravity_not_counted`); the primes cannot (`primes_counted`). A gas of primes that has settled has a temperature for each prime (`primes_settled`). The first law of a spinning hole leaves it one entropy, `A/4` and a constant (`entropy_forced`). Einstein's equation at a point says that every plane bends as much as the plane across from it (`across_iff`).

**Gravity's compression and information's are one on the hole** ([CompressionJoin](../../Vendor/Whole/Jan01/CompressionJoin/), join 788, no hypothesis). At a fixed spin a boost by `s` down the ladder takes the factor `e^(−s)` off the area, and the same factor off the Shannon entropy of the hole's counted states (`RH.CompressionJoin.squeeze_bounds`); neither goes below the closed hole's (`closed_floor`). Whatever map takes the larger hole's states to the smaller's loses at least the quarter of the area removed, to leading order, and some map loses no more (`squeeze_loses`).
The points of space compress in another way. Each point folded by itself forgets its own label, `(n + 1) log|G|` in all; with one set of labels for all of space only `log|G|` is forgotten, and the links between neighbours carry the rest (`uniform_labels`, `gravity_labels`).

**A closed world never settles** ([CascadeScout](../../Vendor/Whole/Jan01/CascadeScout/), join 795, no hypothesis). Where the energies come one by one everything measured comes back, again and again (`RH.CascadeScout.mean_returns`), so gravity's lattice at a fixed coupling goes to a thermal state only if it is in heat balance already (`gravity_never_warms`). `ζ` right of 1 is the heat sum of such a world and returns on every vertical line (`zeta_returns`). The modular surface is open, and every tone of it dies at `e^(−t/4)` (`surface_forgets`): forgetting is leaking.

**What a closed space cannot hold** ([ClosedSums](../../Vendor/Whole/Jan01/ClosedSums/), join 796). On a space with no edge a source has a field only if it sums to zero (`RH.ClosedSums.field_iff`). So an electron alone in a closed lattice has none (`no_electron_alone`), a closed slice holds quarks only by multiples of `N` (`su_colour`), and a Gowdy universe has no momentum round its circle (`momentum_closes`): one law. The product formula, the shtuka's balance at infinity and the zeros' price balance over every number field are the same law on the star of the legs and infinity (`RH.ZerosBalance.Gauss.one_law`, join 930).
**Where the mass and the spin sit.** Ricci is zero round a hole, and the rest of its curvature, at one place outside and off the equator, gives both: `Ψ₂ = −M/(r − i a cos θ)³` (`reads_weyl`, `same_hole`). The mass is the strength and the spin is the place.

**Einstein's equation from symmetry** ([FromSymmetry](../../Vendor/Whole/Jan01/FromSymmetry/), join 803). In four dimensions let a law give a number for each direction of the frame and each three directions of space-time. If it is a form and turns with the Lorentz frame, it is `α (Ric − ½ R g) + λ g` (`RH.FromSymmetry.natural_einstein`), and if it reads the curvature it is zero exactly if `Ric = c g` (`natural_empty`). Linearity, the `−½` and conservation are results.
In `n` dimensions a law that is a form is a sum of responses of orders up to `(n − 1)/2`, with mirrors exactly Lovelock's list (`RH.TorsionForms.form_resp`, `lovelock`, join 836), and only four dimensions let empty space carry a wave while every such law has one empty space (`only_four_lorentz`).

**Light reads `Λ`** ([OneConstant](../../Vendor/Whole/Jan01/OneConstant/), join 808). In Einstein's equation `Λ` is constant exactly if matter is conserved (`RH.OneConstant.constant_iff`), and the same metric leaves one number free between the two (`one_constant`). Light has no trace, which fixes it: `Λ = R/4` (`light_reads`), in our universes of radiation and of an SU(2) field too (`universe_curvature`, `gauge_curvature`).

**The horizon of a universe.** With its temperature, the first law gives it the entropy `A/4` (`entropy_forced`). With a hole at rest inside, `S₁ + S₂ + π r₁ r₂ = π/H²` (`two_entropies`): empty space has the most entropy, and every hole costs.

**And with spin** ([TurningLambda](../../Vendor/Whole/Jan01/TurningLambda/), join 827). The turning hole with `Λ` solves Einstein's equation for every mass, spin and sign of `Λ` (`RH.TurningLambda.isEinstein_turning`). It has three horizons exactly if `H a < 2 − √3` and the mass is in a window (`three_horizons_iff`). With the fourth root, at negative radius, the entropies add up to `2π/H²` whatever the mass and the spin (`sum_entropies`), and their product knows only the angular momentum (`product_entropies`). Its tide is Kerr's own: it does not see `Λ` (`reads_both`).

**Friction, and where time gets a direction** ([FrictionJoin](../../Vendor/Whole/Jan01/FrictionJoin/), join 809). Quanta that run along a line and hop between rooms become a viscous fluid, and the viscosity is the memory of the hops (`RH.Friction.kinetic_limit`). On the networks of supersingular curves Ramanujan's bound is a bound on that viscosity, at every prime level (`viscosity_every_level_free`). In gravity's quantum lattice at a fixed coupling no folding of what one sees has an entropy that only grows (`gravity_no_arrow`); hops that forget settle (`hops_settle`).

**Waves on the three-sphere** ([SphereWaves](../../Vendor/Whole/Jan01/SphereWaves/), join 811). The massless waves of spin `s` at the frequency `ν` in a closed universe number `ν² − s²` for each hand, for every spin (`RH.SphereWaves.spin_count_freq`): `ν²` for a scalar, `ν² − ¼` for Weyl's, `ν² − 1` for light, `ν² − 4` for the curvature of a gravitational wave (`graviton_mem`, `graviton_count`). The gauge field that can hold such a universe up is made by the lowest waves of Dirac's operator, particles and antiparticles in equal parts (`waves_make_field`, `share_static`).

**The statement.** A Gowdy universe has two functions `P`, `P'` of the time and of an angle, its two gravitational waves, and a third, `λ`. Its points `P' + i e^{−P}` lie in the half plane. The lattice has `N + 1` such points on a circle of length `L`, its Hamiltonian
is `(ħ/2a)(∑ −y_j²Δ_j + (e^{−2t}/ħ²) ∑ d(z_j, z_{j+1})²)`, `a = L/(N + 1)`, with nothing renormalised. With `N = ⌈ħ^(−1/49)⌉` points and `ħ → 0`:

1. every periodic solution of Einstein's vacuum equations (`P`, `P'` of class `C³`, `λ` of class `C²`) is followed by unit states of bounded energy, on every interval of times in which its points stay in one open copy of the table (`everySolution_rate`). To be followed means that every smeared field, a
   function of the positions averaged round the circle, has in the state the value it has on the metric;
2. whatever periodic metric of class `C²` in the table such states follow solves Einstein's equations for `P` and `P'` (`onlySolutions_rate`).

`follow_field` has the two directions for one pair `(P, P')`, with nothing asked of `λ`.

**Why it is true.** For 1, a round packet on a classical solution of the lattice stays on it: the small disturbances of the lattice grow at most like the square of the number of points (`exists_lattice_stable`), so a power of `1/ħ` is a number of points that `ħ` can afford. For 2, the lattice is unchanged when
all its points are moved by one motion of the half plane. The currents of `z ↦ z + s` and `z ↦ e^s z` are linear in the velocities, so they survive the limit, and their conservation is Einstein's two equations (`fieldEquations_of_weakLaw`). The walls of the table break the symmetry; the part of a state that is fast
enough to matter there is split off at the start (`exists_slow`).

**All of Einstein's vacuum equations** (`rootIIVacuum`, the same day, no hypothesis; the paper proof is `VACUUM.md`; no independent check was finished). The third function `λ` exists exactly when the total momentum of the two waves round the circle is zero, and the lattice also follows metrics where it is not (`followed_not_vacuum`). So the constraint is a condition on
the states: their total momentum tends to zero, and their energy above the lowest tends to the energy of the metric's waves, which means that nothing ripples below what the fields can see. Such states follow every Gowdy vacuum metric in the table (`everyVacuum_rate`), and every metric they follow is, with some
periodic `λ`, a solution of all of Einstein's vacuum equations (`onlyVacuum_rate`). The step is one square: the energy of states that follow a wave is in the limit the energy of the wave plus the mean square of the lattice's steps minus the slope of the wave (`Fw.excess`). When the energy is that of the wave the square is gone, and
the momentum of the states is that of the metric (`Fw.form_limit`).

**Root II with light** (`RH.RipplesLight.rootII_light`, no hypothesis, join 699). With no condition on the states but bounded energy, what the quantum circle follows is exactly the Gowdy metrics that solve Einstein's equations with streams of light round the circle. Light changes only the equations for `λ` (`gowdy_light_iff`), and it takes up the momentum that the metric's waves lack (`light_momentum`); one uniform stream is enough (`light_of_field`) and is the least (`light_least`). With none the metric is a vacuum metric. That this light is the energy of the states' ripples is not proved.

**Ripples that become light, exactly** (`RH.ExactRipple`, no hypothesis, join 728; the example is OpenAI's). There are plane waves, each an exact vacuum metric, that ripple `N` times as fast and `1/N` as high. As `N → ∞` they converge to a metric that is not a vacuum: it has a stream of light in it, and its energy is the mean square of the ripples (`ripples_become_light`). On the Gowdy circle the geometry forces the rate: the energy of small free ripples falls as that of light, whatever their length (`forced_le`). Both are classical. For the states of the quantum lattice that follow a solution (`Fw.ripple_between`, join 735, no hypothesis on the theory): the energy they have beyond that of the solution never grows, and never falls faster than `e^(−2t)`. So states without ripples at one time have none at any time, earlier or later (`Fw.no_ripple_iff`). And if no energy escapes from the states at the first time, it falls exactly as light does, as `e^(−t)` (`Fw.ripple_light`, join 755): the points stay near the solution, so motion and bonds of the ripples are equal in the mean. That a part of the state could carry energy away, and break the rate, is an argument on paper.

**Pulses in a row become the same light** (`RH.PulseRow`, no hypothesis, join 1107). Penrose showed in 1966 that two crossed pulses of gravitational waves focus light as matter does (`RH.PenroseFocusing.waves_focus_as_matter`). Put such pulses in a row, closer and closer and of fixed strength `2q`, each turned by a right angle from the last. Between the pulses space is empty and flat, and the whole converges to a space with a stream of light in it of energy `2q²` (`pulses_become_light`). That energy is twice the square of the shear, at every place. At `q = 1/√2` it is the limit of the smooth ripple above (`same_light`). And it is there before the limit: at every small spacing, between the pulses, the ground the waves ride on carries light of exactly that energy (`row_weighs`, join 1111), by the theorem that gives the weight of any plane wave (`RH.PairWaves.wave_weighs`). These are lines of [`Physics.lean`](../../Physics.lean).

**Perfect transmission: nothing is lost on the way** (`RH.GravityLaw.EinsteinLimit.tight_later`, `Fw.transmission`, join 759). Tom: "no energy escapes because its perfect transmission with light." Send ripples into the quantum lattice and ask what comes out later.

- *Proved.* If no energy has escaped from the states at one time, none has at any later time. This holds for every state of bounded energy, whatever metric it follows: the evolution itself lets nothing go, neither through the links between the points nor at the walls of the table. So for states that follow a solution of Einstein's equations, the energy of the ripples between any two later times `s < t` changes by the factor `e^(−(t − s))` and by nothing else. That factor is the redshift of light in a growing universe. What goes in comes out, stretched.
- *Why.* The points of the lattice stay near the solution, so the ripples hold as much motion as tension in the mean, which is what light does. The first law takes away twice the tension, so the energy falls at its own size, and there is no second channel for it to leave by.
- *The reading.* The project's first document has light pass through the lattice without resistance, "perfect transmission → m_γ = 0", and a mass as what "creates impedance and traps energy" (`docs/DERIVATION_CHAIN_CLEAN.md`). The theorem is the first half of that picture, for the ripples of this lattice. It has no mass in it. Energy that does escape keeps its size, as that of a mass at rest does (`escape_exists`); that it is one is a guess.
- *They exist* (`exists_ripples`, `ripples_exist`, join 766, no hypothesis). For every energy `A` there are states of the lattice that follow a universe standing still, hold the energy `A` beyond it, and start with nothing escaped. At every later time `t` that energy is `e^(−(t − a)) A`, in the limit. They follow exact classical ripples that get faster and lower as `ħ → 0`, so the fields see nothing move. Nothing escapes because the ripples' speed is bounded: a part of the state with little weight then has little energy (`stiff`).
- *On a universe that moves, and at the shortest length* (`ripples_exist_moving`, `ripples_exist_short`, joins 772, 773). The same holds on every universe in which `P' = 1/4` and `P` moves as it likes, waves included. And it holds for the shortest ripple the lattice can carry, each point moving against its neighbours: that wave is slower than light round the circle, and its energy still falls as light's.
- *What escapes does not fade* (`escape_exists`, join 771, no hypothesis). For every `A > 0` there are states that follow the still universe and hold the energy `A` beyond it at every time. They are the still universe with a small part that expands very fast; the smaller the part, the faster. That energy is all motion and no tension, so the first law takes nothing from it. So the condition "nothing escaped" cannot be left out, and not every state meets it.
- *Not proved.* That escaped energy is a mass: nothing says it rests at a place. Ripples on a universe in which both fields move. The energy at each place, and a fixed `ħ`.

**The last light of a hole** (`RH.LateHorizon`, no hypothesis, join 741; the question is OpenAI's). Light from a body that falls into a Kerr hole arrives later and later, by `(1/κ) log(1/ε)` when it left at the distance `ε` outside, and it goes round with the horizon. Brightness and bearing together fall as `e^(−(κ + iΩ)u)`, the tree's complex surface gravity (`last_light`), and those two numbers give back the mass and the spin (`hole_from_light`). Exact Kerr only.

**An echo** (`RH.EchoRay`, no hypothesis, join 768; the question is OpenAI's). If one period of a change of scale shrinks the time along a ray by a fixed factor, the ray ends after a finite time, and a curvature that grows by a fixed factor each period is `d^(−b)` times something periodic, `d` the time left; for Kretschmann's scalar `b = 4/(2 − κ)`. If it takes both signs once it is unbounded in both.

**Light is a fluid that never blows up** ([LightVortex](../../Vendor/Whole/Jan01/LightVortex/), no hypothesis, join 813). On the three-sphere a mode of light of one hand, read as a velocity, is a steady flow, and with friction it only fades (`RH.LightVortex.light_flow`); two hands of one frequency push each other, and no pressure holds them (`hands_push`). What collapses by repeating itself smaller and turned looks, on all scales together, like a circle or a torus (`limits_circle`, `limits_torus`), and what it holds of `‖u‖^q` is one Euler factor, with its pole at `q = 3` (`ball_is_factor`, `ball_finite_iff`). Every prime is such a return, of scale `log p` and turned by Frobenius: a torus where a curve is ordinary and a circle where it is supersingular (`curve_return`, no hypothesis); for `Δ` Lehmer's conjecture is that no turn closes (`lehmer_iff_never_closes`, on Deligne's bound).

**One spacetime carries the primes** ([OneClock](../../Vendor/Whole/Jan01/LightVortex/OneClock.lean), join 813). For any finite set of primes there is an exact solution of Einstein's vacuum equations, a spinning hole in `2n + 2` dimensions, whose horizon turns at the rates `log p` of Euler's product and comes near every point of the torus of their phases (`RH.LightVortex.height_spacetime`, no hypothesis). In `4n + 2` dimensions the horizon's one clock brings each prime home after `log p`, turned by its angle of Frobenius, and fills the torus of all of them (`prime_spacetime`, on OpenAI's theorem on logarithms; `delta_spacetime` for `Δ` below 20).

**Why four dimensions** ([FourSpace](../../Vendor/Whole/Jan01/LightVortex/FourSpace.lean), [Leaf](../../Vendor/Whole/Jan01/LightVortex/Leaf.lean), join 826). A return is a scale and a turn, and each needs a plane: a boost by `log p` and a turn by `2θ_p`, the Lorentz map whose spin matrix is `diag(α, α⁻¹)`, `α` the eigenvalue of Frobenius (`RH.LightVortex.curve_moves`, no hypothesis). These maps compose as numbers multiply, so one space-time of four dimensions carries every prime (`carry_mul`, `carry_injective`), and Euler's product is the sum over them of one star (`star_euler`). Among the vacuum holes with `n` planes of spin gravity has waves and one empty space for `n = 1` only (`one_turn`). Four dimensions also lie in the ten of `E₈ ⊕ U`, with their own metric, as a leaf on which the lattice's step is such a return, of scale the logarithm of Lehmer's number (`leaf`); it never closes, and one ray of light in it comes near every point of the torus of ten (`ray_fills`, no hypothesis). The construction of the leaf is Boyle and Mygdalas's; that it is our space-time is a proposal. And each prime is a hole in four dimensions ([FourJoins](../../Vendor/Whole/Jan01/LightVortex/FourJoins.lean)): for an elliptic curve over `𝔽_p` there is a Kerr hole, empty space, whose horizon in the time `log p/κ` moves space-time by the spin matrix of Frobenius (`curve_kerr`, no hypothesis), of the shape `(a/M)² = x²/(log² p + x²)`, `x = 2θ_p` (`kerr_shape`). The golden fold of `E₈` is a four-dimensional leaf of the same kind, and one ray in it fills the torus of `E₈` (`golden_dim`, `golden_ray`).

**The shadow keeps everything, and light casts a mass** ([Shadow](../../Vendor/Whole/Jan01/LightVortex/Shadow.lean), join 826, no hypothesis). Projecting the ten dimensions of `E₈ ⊕ U` onto the four of space-time forgets nothing: what one ray of light in the four meets, however late, fixes every continuous function on the torus of the ten (`RH.LightVortex.ray_knows_all`), and different lattice points have different shadows (`shade_injective`). The price is mass: a lattice charge that is light in the ten has its shadow inside the light cone of the four (`light_casts_mass`). That nature is this shadow is not proved, and no particle's mass is derived.

**The shadow is forced, and it has time** ([Forced](../../Vendor/Whole/Jan01/LightVortex/Forced.lean), [TimeCount](../../Vendor/Whole/Jan01/LightVortex/TimeCount.lean), join 826, no hypothesis). Ask of a lattice of charges that it be whole and even, self-dual, with one time and with some light. Then its dimension is `2 (mod 8)`, at least ten past two (`RH.LightVortex.ten_or_more`), and in ten dimensions it is `E₈ ⊕ U` (`perfect_ten`), with the shadow on `3 + 1` dimensions, its masses and its primes (`forced_shadow`). The walls of the eleven-dimensional universe near its singularity are this lattice, and the one time is the volume (`walls_are_charges`, `volume_is_time`). In space-time the shadows of the light of energy `n` all go one way in time, and `n` is prime exactly if they are `240(n³ + 1)` (`shadows_count_primes`). That nature's charges are such a lattice, and that space-time is the leaf, are for experiment.

**Mass costs energy, and one mass of a shadow that was measured** ([ChargeNorm](../../Vendor/Whole/Jan01/LightVortex/ChargeNorm.lean), [Masses](../../Vendor/Whole/Jan01/LightVortex/Masses.lean), join 826, no hypothesis). The step of `E₈ ⊕ U` splits the ten dimensions into five planes, and the five parts of a charge multiply to a whole number times one constant (`RH.LightVortex.Planes.five_shadows`). So what is light in the ten cannot be nearly light in the four for nothing: `κ ≤ t⁴ (M²/3)³`, and below any energy there is a least mass (`least_mass`). On the plane that the step of `E₈` turns, the 240 roots have shadows of eight lengths, the second `φ` times the first (`e8_masses`, `golden_mass`): the masses of Zamolodchikov's magnet, where the ratio was seen (Coldea and others, 2010). The masses of the elementary particles are not among these: the 240 lowest masses on space-time, computed, lie within a factor of six of each other.

**Superpositions of universes are mixtures** (`RH.UniverseMix`, no hypothesis, join 696). Take states that follow different Gowdy metrics. As `ħ → 0` they become orthogonal (`orthogonal`), because some field has a sharp and different value in each. So a superposition `Σ a_i x_i` shows in every field the mean over the metrics with the weights `|a_i|²`, whatever the phases (`superposition`), and it follows no one of them
(`not_one_universe`). Every finite probability on solutions of Einstein's equations in the table is followed by one pure state for each `ħ` (`rootII_mix`). Nothing outside the lattice is put in to make the universes exclusive. Which one is found is not said.

**Each universe of a mixture is a solution by itself** (`RH.GravityLaw.MixConverse`, no hypothesis, join 710). Let states of bounded energy follow a finite mixture of metrics in the table, with the fields of each time known together. Then every metric of positive weight solves Einstein's field equations (`only_mix`), also where the metrics meet. So the finite mixtures that the quantum circle follows are those of solutions, with streams of light as the source (`rootII_mixtures`). The state is cut round one metric at one time, and the cut costs nothing because there is no state between the metrics (`cut_move`). That every limit is a mixture of metrics is not proved.

**What it leaves open.** A fixed `ħ` with the points taken to infinity, the earlier forms `RootII` and `RootIIRen`. Metrics whose points touch the walls of the table, and
metrics with no symmetry. Newton's constant. The Hamiltonian is the same for every wave system (`ham_indep`), so nothing of the arithmetic of the Hecke waves is in the theorem.

## Root II with the circle's average treated apart

`RootIISplit` is that statement, written out: fields of bounded slope against any test function carry the average and
the classical limit, and steeper fields, up to `C/√(ħZ)`, are tested only against functions of mean zero round the
circle, so a constant test function never meets them (`not_adm_constTest`). It is not known to be satisfiable. It
still forces `Z → 0` and a gap of the evolution bounded in the number of points (`split_Z_zero`,
`split_root_gap_bound`), and it moves the difficulty to one quantity: the fields of bounded slope can follow a
solution that moves only if the heat of the made states grows at least like `1/(ħZ)`; with less heat there are no
data, whatever the steeper fields do (`split_no_small_heat`). So what binds Root II is the size of the heat on the
lattice. Two choices of the statement are settled.

Tying the steep fields to the plain ones by exactly `1/√Z` leaves no data at all, with no hypothesis: once the waves
are normalised to have a limit, the plain field has no waves left to follow a classical wave round the circle
(`not_rootIISplitTied`); so the steep fields have to be a family of their own. The heat floor holds in the forms the
argument allows, at one of finitely many small `ħ` for all large `n` (`split_heat_floor`), and from above the heat is
at most of the size `(n + 1)²` (`split_heat_square`). From the thermal side, with `Z` bounded below, so not in Root
II's window: at late times and below a fixed temperature the thermal states fall onto the lowest state exponentially
in the number of points, and at a fixed inverse temperature and weak coupling the points' entropy wins and the lowest
state is lost (`thermal_collapse`, `thermal_weight_tendsto_one`). Where the heat sits is now partly known.

On the free linear lattice it is of the size `log n` and lies in waves shorter than any fixed wave; at `ħZ` of the
size `1/log n` the heat floor holds, and still a field smeared with bounded weights neither moves nor fluctuates
(`heat_short`, `log_point`, `long_dead`). Over the time `t` the expansion pumps no wave by more than the Wick distance
`t/2` of the Hecke step at `Q = e^t`: `1 + 2·occ ≤ cosh t`, the least bound with no frequency in it, and the survival
amplitude is at least `2√Q/(Q + 1)` (`pump_le_cosh`, `occ_isLUB`, `survival_ge_wick`; identities of hyperbolic
functions on top of two facts about the mode, no Hecke operator acts on a mode).

On the interacting lattice an insertion adds no classical energy to states whose classical energy is bounded
(`split_insertion_free`), both signs of a kick cost the lowest state the same (`enN_kick_sign`), the evolution alone
gives at most the drop of the lowest energy (`heat_ceiling`), and an insertion stands still when the gradient of the
made states along it vanishes, with no energy in the hypothesis (`comm_exact`, `still_of_dirQuiet`, `core_dir_moves`).
Together they leave the evolution between the insertions as the place a moving field's energy would have to come from:
a reading, not a theorem, and no input of Root II is discharged. At a prime `p` one touch, the time `log p`, flips no
wave more than `(p − 1)²/(4p)`, the boost of the vacuum's Hecke value `p + 1`, which bounds the boost of every wave;
Ramanujan's bound is that every wave's boost is at most zero (`touch_heat`; that clause is the definition rewritten).

The mode over the time `t` is one of Penrose's benches in `SL(2, ℝ)`: its flips are its distance from a rotation and
lie between the boost of its trace and the vacuum's boost (`occ_eq_zero_iff_rotation`, `bench_chain`). On the lowest
state the energy of a kick and the speed it gives an insertion are exact, and an insertion on the table moves at every
number of points (`enN_kick_eq`, `kick_speed_heat`, `kick_moves`); nothing there is uniform in `n`, and the open input
it exposes is a lower bound, uniform in `n` and as `Z → 0`, of the mean square gradient of an observable in the lowest
state. The amplitude work's wavefunction bounds the made states: for a state with weights `P_k` on the levels,
`Σ P_k/(h_k + X)` lies between the one-site wavefunctions `1/(X + heat)` and `1/X`, and the edge of a two-site
wavefunction is a mode in imaginary time whose energy is its frequency (`psi_le_madeAmp`, `madeAmp_le`,
`integral_two_site`).

## The limit of the lattices of the whole metric exists

For the quantised Gowdy metric, the evolution of the lattice with a time-dependent coupling is unique and commutes
with the translations of the circle (`flow_unique`, `flow_translation`). Under one uniform bound, along every sequence
of lattices a subsequence of all the correlations converges to a field on one Hilbert space with a continuous group of
all rotations of the circle (`exists_isLimit`). With the coupling `Z = 1/(1 + ħ(n + 1)²)` that bound holds and the
limit field exists with nothing assumed (`gowdy_limit_weak`); its light cones are what is missing. For two or more
points the lowest state is not followed by the evolution (`lowest_not_followed`), and the time after which the points
decouple cannot be uniform in their number for states (`no_uniform_time`).

## The flip is the energy

On the lattice of the quantised metric the energy above the lowest state, the heat, is the sum over the levels of
their height times the probability of having flipped into them, and it changes at the rate `−2(⟨V⟩ − ⟨V⟩_lowest)`
times the coupling: a first law, with the lowest state's share as work (`gowdy_first_law`). A state in the lowest
level has flipped within every later interval (`flips_at_once`). The circle of tables has a transfer operator in the
space direction at every coupling, so its partition function on `N` tables is the trace of an `N`-th power
(`spaceSpectral`). The energy is the metric: the lattice's mean `λ` obeys the law of the classical `λ` in expectation,
and in the direction in which the torus of symmetry grows the circle grows at the rate `(energy density − 1)/2`
(`lattice_lambda_law`, `circle_expands`). Energy on the quantised lattice moves no faster than light in the metric, by
one identity of the table, `|∇ d²| = 2d`: the weighted energy of the uncut lattice grows by at most the factor of the
classical wave map (`eikonal`, `gowdy_energy_le`).

## Heat, entropy, the gap and the area law are one inequality

On the lattice, for every number of points and every state, the entropy of the flips is at most the heat over the
temperature plus the logarithm of the partition function, and that partition function is the one the gap is read from
(`flipEntropy_le`, `thermZ_eq`). Equality holds exactly in the thermal states (`flipEntropy_eq_iff`), where
`dQ = T dS` plus the work of the running coupling (`gowdy_thermal_first_law'`); the hole's `βM − I = A/4G` has the
form of that equality for the anti-de Sitter hole (`hole_pair`). What the two share is the Legendre relation, and the
bodies are proved not to be the same one (`hole_not_thermal`). The temperature is the Euclidean time of the box.
Refining the lattice does not make more flips, it makes each one cost more: on the free lattice the number of flips,
their entropy and the probability that nothing has flipped are bounded for every number of points, and the heat grows
like `log n` (`flips_not_heat`).

There the flip of a mode is Bogoliubov's number, its heat is its frequency times that number, and
`dQ = Σ T dS + Σ B dW` holds at every time (`modes_first_law`). At a temperature the lattice's heat and entropy are
bounded for every number of points, with the densities `(π/6)T²` and `(π/3)T` over the speed on a long circle
(`thermal_uniform`, `thermal_density`). So three energies of one lattice behave differently as it is refined: the
zero-point energy grows at least like `n` (`zero_point_ge`), the heat of the evolved lowest state like `log n`, the
thermal heat not at all. The rate of the flips is the surface gravity by a theorem: the height of the hole's shape, a
point of the table, goes like `e^{κ₊ r*}` in the tortoise coordinate, and `κ₊` is the only rate for which that holds
(`flip_rate_outer`, `tortoise_rate_is_gravity`).

## The torus of a universe carries the Eisenstein lattice, and a prime's hole is a closed orbit of the table

In a Gowdy space-time the length of the period `(m, n)` of the symmetry torus is `e^{−τ}` times the form
`|mz + n|²/Im z` at the shape `z` of the universe, so the Epstein zeta function of the torus is `2e^{sτ} E*(z, s)`,
and the same holds inside the rotating hole (`quad_torus`, `torusEpstein_gowdy`, `hole_torus`); at the corner `ρ` the
torus is the hexagonal lattice (`corner_rho`). The closed path of the hole of a prime is a closed orbit of the modular
table, with its own term in the trace formula of the odd waves, and distinct primes have distinct periods; the cycle
of the hole of 3 is not primitive (`hole_orbit`, `hole_trace_term`, `period_injective`, `not_primitive_three`). At
every prime the orbit turns once, twice or four times, decided by a Pell equation over `ℚ(√p)` (`hole_turns`).

## The black hole of a prime, with its thermodynamics

A Hecke value `λ` at `q` is the Kerr hole of mass `λ/4` and spin `√q/2`. With real horizons its Cardy entropy is a
quarter of its horizon area (`RH.FabricEntropy.cardy_eq_area`, with the area taken from the metric in
`RH.GravityLaw.Horizon`), and the product of the two horizons' entropies is `(2πJ)²`, because `αβ = q`
(`entropy_product`). At the trivial eigenvalue `λ = q + 1` its left and right temperatures, times `2π`, are the `cosh`
and `sinh` of the rapidity `½ log q` (`RH.KerrCFT.photon_temps`). Hawking's first law holds along the family of holes
indexed by dimension (`RH.HawkingRungs.first_law_high`); that family is the family of black holes in five-dimensional
anti-de Sitter space, with the Hawking–Page point at dimension 4 (`kap_eq_ads`, `hawkingPage_photon_rung`); the hole
is cold exactly where `Re s = ½` (`cold_rung_wired`); and a zero `½ + iγ` is the cold hole spun past extremal by `γ`
(`zero_rest_hole`). Between its horizons the hole's torus traces a path on the modular table whose inner end is the
degree-`p` cover of the outer (`RH.GravityLaw.KerrTorus.kerr_interior_torus`, `inner_horizon_cover_rung`).

At each horizon the boost and the twist are one unit number: `(κ + iΩ)·2r = tanh y + i sech y` with `y = ½ log(r₊/r₋)`, the angle at which the ergosurfaces touch (`RH.KerrPhase.complex_surface_gravity_rap`). The flip `r ↦ 2M − r` slides along that ray by `e^{−2y}` (`flip_dilation`); the conjugation `y ↦ −log tanh(y/2)` reflects its angle, swapping `tanh` and `sech`, and carries a rung's touching rapidity to half its inverse temperature (`betaRung_half_eq_conjRap`), so `θ_D = gd(β_D/2)` (`innerPhase_eq_gd_beta`). The rung's partner in `D + 2` dimensions keeps the twist `sech y` and has no boost (`partner_phase`). Read on the throat tower of the Gaussian integers, the same number is a state: run the rank-2 tower for the time `y` and it keeps amplitude `Ω₋` on its bottom level and has moved weight `κ₋²` off it (`RH.KerrPhase.rung_phase_gaussian_state`, `omega_gaussian_throat`).

## The horizon equation is a Hecke factor in every dimension

For the Schwarzschild hole of anti-de Sitter space in any dimension the horizon equation is `1 − λρ + qρ² = 0`
(`RH.HorizonHecke.horizon_is_hecke_factor`). The small and the large hole at one temperature are exchanged by
`s ↦ 1 − s`, the minimum temperature is Ramanujan's bound, and the Hawking–Page point is the trivial eigenvalue
`q + 1`. The slope of the hole's free energy is that factor (`RH.HorizonFreeEnergy.hasDerivAt_offShell`), and the free
energy is the Einstein action of the solution (`tendsto_action_sub`, `entropy_of_action` in
[AdsHole](../../Vendor/Whole/Dec24/GravityLaw/AdsHole/)).

## The flow fixes the thermal state, 2026-12-31

`RH.ThermalFlow.kms_iff`, no hypothesis ([ThermalFlow](../../Vendor/Whole/Dec31/ThermalFlow/), join 750). A system with energies `E` that is in heat balance with its own motion at the temperature `1/β` is in the state `e^{−βE}/Z`, and in no other; there is such a state exactly when `Z` is finite.
The quantum lattice of gravity has one at every temperature (`gravity_kms`). The gas with the energies `log n`, whose clock is that of gravity's light cone (`RH.LatticeWork.one_clock`), has one exactly for `β > 1`, and there `Z = ζ(β)` (`primes_kms`).

Beside it, in [CascadeBoxes](../../Vendor/Whole/Dec31/CascadeBoxes/), in the order of Emad Mostaque's CASCADE: no finite number of contacts reaches zero temperature (`third_law`); the curvature at a point is twenty numbers, ten of them in empty space (`twenty`, `vacuum_ten`); the vacuum of an expanding universe is warm at `H/2π`, whatever the mass, and at no other temperature (`balanced_iff`);
the free field on the sphere is reflection positive in every dimension (`sphere_positive`); and from three dimensions on, gravity has both waves in empty space and a single empty space only in four, for the equations made of Lovelock's first two tensors (`only_four`), and for those made of any responses, of any order, that never use a direction twice (`only_four_all`).

What one observer cannot know (`one_observer`, join 757): flat space and a gravitational wave are two empty universes with the same metric on every event before the wave arrives and on the whole past of each; afterwards the tides differ. How curvature evolves (`evolution`): in empty space its change in time is fixed by its changes in space, in any dimension, because it has no source (`no_source`).
The sphere allows a free field only one pole: a second one makes a ghost, in every dimension from one (`sphere_one_pole`).

**The warm state knows the clock** ([TwoWorlds](../../Vendor/Whole/Jan01/TwoWorlds/), join 824), which is the way back from `kms_iff`: one warm state at one temperature, one clock, up to the zero of the energy (`RH.TwoWorlds.heat_fixes_clock`). So the warm state of several tables is a product exactly if each has its own clock (`apart_iff`), and gravity's points are independent exactly at zero coupling, at every temperature (`gravity_apart_iff`). The gas with the energies `log n` is the gas of free quanta with the energies `log p`: unique factorisation as one world in two descriptions (`primes_are_a_gas`).

**One observer's field is warm at `H/2π`, from the mirror alone** ([SphereField](../../Vendor/Whole/Jan01/SphereField/), join 825). What a freely falling observer sees of the free field on the sphere is in heat balance at `β = 2π/H` and at no other temperature, for every mass and dimension (`RH.SphereField.observer_warm`), and that is one condition with the slope of the universe's horizon (`observer_is_horizon`). Nothing is assumed of the vacuum. The whole closed universe is a world with a list of energies and can be warm at any temperature (`closed_universe`); the observer's conformal field has no list (`not_a_world`).

## Hysteresis: the spectral gap is the width of the loop

The free energy of the anti-de Sitter hole held at the temperature `λ` has one well (thermal AdS) for `λ ≤ 2√q` and
two for `λ > 2√q` (`RH.Hysteresis.single_well`, `double_well`, `bistable_iff`); the hole's well lies above thermal AdS
exactly below `q + 1` and is level with it there (`metastable_iff`, `coexistence`). So the band in which the system
remembers its phase is exactly `2√q < λ < q + 1` (`band_eq`), the gap between Ramanujan's bound and the trivial
eigenvalue, `(√q − 1)²` wide; in the spectral parameter it is `½ < s < 1` (`window_is_strip`), and the free energy of
the lower well has a corner at `q + 1`, slope `0` below and `−1/(d − 1)` above (`latent`, `not_differentiableAt`). On
the fold ladder the band with its upper edge is the corner `2 < D ≤ 4` where `rh_iff_corner` puts RH
(`rh_iff_band_rungs`), and the gauge theory on `S³` closes the loop: the Polyakov loop's mass ends the confined well
at `D = 4`, the pole (`rung_confined_iff`, `ladder_loop`). Ramanujan's bound leaves one well (`ramanujan_one_well`; at
level 167, `cusp_one_well_167`): no cusp form that satisfies Ramanujan's bound holds a metastable hole.

## Bose condensation sits on the edges of the band

The charged primon gas of `λ` converges exactly while its fugacity is below the small hole, the barrier between the
two wells, and on that side it is the reciprocal of the hole's force (`RH.Hysteresis.gas_condenses_at_barrier`,
`force_mul_gas`); the gas of the wave at `σ` condenses at `s = σ`, inside the strip exactly when its hole is
metastable (`gas_strip`, `onset_in_band_iff`). A spectrum with the vacuum `q + 1` and the rest within Ramanujan's
bound condenses onto the vacuum as it cools, in the sense of the Yang–Mills box's `RH.Condensation.Condensed`, with
uncondensed fraction `(h − 1)(2√q/(q + 1))^(2n)`, the ratio of the band's ends (`vacuum_condenses`, `vacuum_purity`);
and the winding mode of the gauge theory on `S³` condenses at the photon rung (`hagedorn_bose`).

## The light cone of a prime

`Re s = ½` holds exactly when `p^s + p^(1−s)` is real with square at most `4p`: the mode is inside the light cone,
with no boost (`RH.LightCone.re_half_iff_confined`). Inside the cone the sum of a wave over the covers of a universe
grows no faster than the wave decays (`RH.PrimeLayer.cone_iff_balanced`). The zeta function is its first layer times
deeper layers that are analytic down to the critical line (`zeta_layers`, `deepSum_differentiable`).

## Trapped light, and the ergosphere of a prime

On the ergosurface of a spinning hole the direction of standing still is light (`RH.QueensKerr.kerr_dt_ergo`). On the hole of the step at `q` each latitude `θ` of it
has the Hecke value `2√q cos θ`, and the values within Ramanujan's bound are exactly these: a Hecke frequency is a bit of light that stands still on the prime's
ergosphere (`RH.TrappedLight.frequency_is_light`, `ray_for_each`).

A bundle of light whose width goes as `y^σ` is focused by `2σ(1 − σ)/y²`, and its width is an eigenfunction of the Laplacian of the modular table and of the Hecke
operator at every prime (`beam_is_wave`, `power_hecke`). Light that nothing focuses has the vacuum's value `p + 1` (`free_is_vacuum`); light that is focused and gets
away is in the band `2√p < λ < p + 1` (`between`); light that is focused past an edge is trapped, has `Re σ = ½`, and stands on the ergosphere of `p` at the latitude
`γ log p` (`trapped_iff`, `beam_latitude`). Every odd Hecke wave is trapped light, each of its Fourier coefficients a bundle that is focused below one height and spreads
above it (`wave_trapped`, `coefficient_is_beam`, `coefficient_edge`). Its frequencies are never those of one beam (`no_single_ray`); that each is a ray on its prime's
ergosphere is Ramanujan and Petersson's conjecture (`rp_iff_rays`), which is open for these waves. Lean: [TrappedLight](../../Vendor/Whole/Dec29/TrappedLight/).

What ties the latitudes from prime to prime: not Hecke's relations, which any choice obeys (`latitudes_free`). A beam is tied by a clock, its latitude at `p` a fixed
multiple of the rapidity `½ log p` whose Gudermannian is the prime's Wick angle, the angle between Ramanujan's edge `2√q` and the vacuum `q + 1` (`beam_clock`,
`wick_triangle`). A wave with complex multiplication is tied by its field: for `ℚ(√−2)` the latitudes are arguments of `a + b√−2`, they add, and the one at `3` is the
magic angle (`cm_latitude`, `magic_is_latitude`). A wave of the table has neither; it is tied by the swap of its `L`-function and by Haar's statistics (`sky_turns_haar`). On pairs of primes chosen by a rule, its turns of the sky are as unlinked as two Haar links: for Ramanujan's `τ` at 348,513 primes,
neighbours, twins and `p, 2p + 1` all give the unlinked values (computed; the yardsticks are `RH.TrappedLight.yardsticks`), while a clock locks them
(`beam_neighbours`, `beam_offset`). Over all pairs the unlinking comes for nothing (`pairs_unlinked`); over all clocks it comes from the independence of
the logarithms of the primes (`beams_unlinked`). At small primes the table's own waves are not quite unlinked: their turns at two nearby primes lean against each other as `−cos` of the angle the wave's
clock at the infinite place turns between them, `t log(q/p)` with `t = Im s` (`RH.GLnWaves.isEigenform`, `Kind.shifts (.maass t)`), by about `3.5/√p`
(computed on 60 rigorous LMFDB waves, `p ≤ 1000`; join 410). The infinite place is one more place of trapped light, and the finite latitudes feel it in
pairs; as `p` grows the lean fades and the Haar independence is what is left. The same holds on all 2,202 level-one waves of the LMFDB, odd and even alike
(join 412). One prime at a time a different global datum shows: the odd waves, whose swap carries a minus sign and forces a zero at the centre
(`HeckeWave.fe`, `lambda_one`), have their latitudes tilted below Haar's, the even waves above, by the same amount. The tilt comes from that forced zero: with the zeros
around it the explicit formula gives its sign, its mirror and its start at the conductor `(t/2π)²`; it comes in peaks, at the primes where
`2π√p/c = t` for `c = 1, 2, 3` and none at `c = 4`, where a prime read at height `1/c` stands on the edge between focused and spreading light
(`coefficient_edge`; join 414). Kuznetsov's formula, its weights turned into a plain
count by `L(1, sym² u)`, predicts the tilt at every prime with no free parameter (join 418): the peaks, the sub-peaks where the prime is read at
height `n/c`, and the mean, `+0.0283` against `+0.0279` measured. Between two primes the wave weaves by `λ(p)λ(q) = λ(pq)`, and
Kuznetsov predicts that link too, twins first (join 420): a twin product is one below the square of the middle, the vacuum `p + 1` at the
lower twin (`RH.TwinLink.twin_square`, `wave_twin_link`, `middle_is_vacuum`), so every twin pair meets Kuznetsov's first term at the same
phase `−2π/K` (`twin_phase`); at `(11, 13)` that square is the 144 of shell 55 (`shell_is_twin_square`). The even waves fit Kuznetsov too once the Kloosterman tail and the Eisenstein term are regularised by one
window, the kernels tilted by the diagonal's density (join 428: `χ²` 13.4 on 13 bins); in the twin link the window touches the beam's
turn at order `1/K²` and Kuznetsov's first term at order `1/K` (join 429, `RH.TwinLink.twin_first_term_tilt`). The 144 is the pentagon's: shell 55's twelve steps `2 + ζ` and twelve `2 + ζ²` are the steps by 72° and 144°, of squared lengths `3 + 2φ` and `5 − 2φ`, and their product 11 is `Φ₅(−2)`, the norm of `2 + ζ₅` (join 431, `RH.TwinLink.steps_are_turns`, `turns_are_norm`). Penrose's thin rhomb is spanned by `1` and `ζ²`: its 144° is that pentagram turn, each step of shell 55 is a unit edge plus a rhomb diagonal (lengths `φ`, `1/φ`), and the tile areas are an eigenvector of the tiles' count rule, eigenvalue `φ²` (join 433, `RH.TwinLink.thin_rhomb_144`, `area_inflates`).

**The twin link, start to finish** (join 436, `RH.TwinLink.twin_chain`). A table wave is trapped light; between two primes it weaves by Hecke's relation, and between twin primes it is read one below a square, `b(p) b(p + 2) = b((p + 1)² − 1)`, where `p + 1` is the vacuum at the lower twin. Kuznetsov's formula, the trace formula that trades the waves for Kloosterman sums and Bessel kernels, meets every twin pair with middle `K` at one phase, `−2π/K`, so the link survives the average; on the LMFDB's 2,202 waves it predicts the tilt and the link with no free parameter. The window that makes its sums converge is the clock Wick-rotated: it damps a beam at `log p` by `exp(−H² log² p/2)`, the twin turn at order `1/K²`, and, tilted by the waves' own density, Kuznetsov's first term at order `1/K`. At `(11, 13)` the vacuum `K = 12` is also the number of steps of shell 55 over each prime above 11 in `ℤ[φ]`: twelve pentagon turns `2 + ζ` and twelve pentagram turns `2 + ζ²`, one for each vertex of the icosahedron (`steps_are_vacuum`), and the twin square `12² = 11 · 13 + 1` counts their pairs, `120 · 144` icosians with the units. Those two turns are Penrose's thick and thin rhombs; each step is a unit edge plus a rhomb diagonal (`φ`, `1/φ`), their squared lengths multiply to `11 = Φ₅(−2)`, and the tiles' count rule is the golden crystal's stretch by `φ`. One number, `p + 1`, is the vacuum's Hecke value on the waves' side and the count of steps on the icosians' side. The one open input is Ramanujan–Petersson for these waves, used only to read each frequency as a beam (`twin_chain_beam`). The twelve is a count, not a list: every icosian over a prime above 11 is one step times one unit, `120 · (11 + 1)` of them, the Hecke degree `N π + 1`; ym_gap's 1440 half-steps at `3 + φ` are all of them (join 438, `RH.TwinLink.norm_pentagon_ncard`, `norm_three_add_phi_ncard`). At every prime `π` of `ℤ[φ]` the count is `120 (N π + 1)`, inert primes included, `120 (ℓ² + 1)` (join 446, `RH.IcosianPrimes.every_prime`). With it the twin chain holds at every split lower twin, not only at 11: the icosians of squared length `p` number `120 (p (p + 2) + 1)`, 120 times the square of the twin middle, so the wave's twin link reads `b` one below that count over 120 (join 452, `RH.TwinLink.twin_chain_every_prime`). The same twin square is the index of the sixth shell of the golden ladder, `F(12) = 144`, and by Cohn's theorem the only twin square that is a Fibonacci number (join 455, `RH.TwinLink.twin_square_fib_iff`). So the twin link at `(11, 13)` reads every table wave one below the sixth shell, `b(11) b(13) = b(F(12) − 1)`, and no other twin pair one below a Fibonacci number (join 456, `RH.TwinLink.twin_chain_sixth`). The twin chain stands on every rung of the golden ladder whose Lucas number is a lower twin, at `m ≡ 5, 7 (mod 8)`: rung 5 with `(11, 13)`, rung 7 with `(29, 31)`, rung 13 with `(521, 523)` (join 461, `RH.TwinLink.ladder_twin_chain`). On each twin rung Kuznetsov's first term meets the pair at `−2π/K`, `K = L_m + 1` a Lucas product (`12`, `30`, `522` at rungs 5, 7, 13); at rung 7 that is minus one Coxeter turn of `E₈` (join 465, `RH.TwinLink.ladder_phase`, `rung_seven_coxeter`). `E₈`'s Coxeter turn holds the twin chain's two turns: six Coxeter turns are a pentagon turn, and its golden element has the pentagon and pentagram traces as eigenvalues; and the Cayley–Dickson ladder counts by the twin middle, `24 K` Hurwitz quaternions and `K²` points of the rank-4 quadric (join 466, `RH.TwinLink.coxeter_twin_chain`). The Coxeter turn is one map on the icosians: `x ↦ ζ x ω`, a fifth unit on the left and the Hurwitz sixth turn `(1 + i + j + k)/2` on the right; six turns are `x ↦ ζ x`, twenty-five are `x ↦ x ω`, and the golden element is multiplication by `1/φ` (join 470, `RH.TwinLink.coxeter_is_turn`). Shell 55's two steps at `(11, 13)` are lattice maps of `E₈` built from its Coxeter element, `2 + C⁶` and `2 + C¹²`, and the lower twin is the matrix identity `(2 + C⁶)(2 + C¹²)(2 + C¹⁸)(2 + C²⁴) = 11`, `Φ₅(−2)` at the fifth turn; the step product carries every unit into the set of `120 · (11 · 13 + 1)` (join 472, `RH.TwinLink.icosian_twin_chain`). All twelve fifth units are the Coxeter element's left factor, each in a simple system of its own (conjugation by a unit moves the reading), so all 24 steps of shell 55 are `2 + C⁶` or `2 + C¹²` and the twelve at `p = 11` counts Coxeter frames of `E₈` (join 476, `RH.TwinLink.twelve_twin_chain`). The twelve is an index: ten unit icosians fix the pentagon axis (the powers of the 36° turn `−ζ`), so the 120 split as `12 · 10`, and the vacuum `11 + 1` at the lower twin is the number of Coxeter frames, `120/10` (join 479, `RH.TwinLink.orbit_twin_chain`). The 600-cell's 120 vertices fall into twelve great decagons, one for each frame (the units carrying `ζ` to a given fifth unit, a coset of the 36° turn), and the same twelve are the icosahedron's vertices, the contacts of the close packing and a spin `11/2`, whose ordered pairs, the twin square 144, sort by angle as `12 + 60 + 60 + 12` (join 487, `RH.TwinLink.frames_twin_chain`). The twelve frames and the twelve states of a spin `11/2` are one representation kind by kind under the 24 Hurwitz units, the symmetry the jitterbug keeps at every stage (the frames a free orbit, the spin character zero off `±1`), and part under the 120 icosian units, four invariant pairings against three (join 490, `RH.TwinLink.spin_frames_chain`). 13 is prime in this picture because it is an exponent of E8's Coxeter element (the residues coprime to `30 = 2 · 3 · 5`, all below `7²`, are 1 and primes), the one just past `C¹²`, which on the icosians is the pentagram turn; every twin pair past `(5, 7)` straddles the identity or a pentagram turn of the Coxeter element, and `13 = 1 + 12` is also the close packing's ball of radius 1 (join 497, `RH.TwinLink.thirteen_twin_chain`). The three numbers around the twin square are one representation of the jitterbug's tetrahedral symmetry: 144 the pairs of the twelve, 143 the same without the singlet (harmonics of degree 1 to 11, the twin product where the link reads the wave), 147 the same with three still patterns (the sites within three steps); they agree in every moving kind and hold 11, 12, 15 still patterns (join 503, `RH.TwinLink.between_twin_chain`). On the golden ladder the twin rungs come in two families, and each sits at a Coxeter middle: at `m ≡ 5 (mod 8)` the middle is `12 mod 30`, the pentagram turn `C¹²` (rungs 5, 13), at `m ≡ 7 (mod 8)` a multiple of 30, the identity (rung 7, `K = 30`); the reverse turn `C¹⁸`, where other twin pairs sit, never occurs on the ladder (join 508, `RH.TwinLink.rung_coxeter_chain`). A twin pair's Kuznetsov phase `−2π/K` reaches, by its powers, the sixth turn `ω` of E8's Coxeter element at every twin pair (`6 ∣ K`), and the fifth turn `ζ` and the Coxeter turn only at an identity middle (`30 ∣ K`, rung 7); at a pentagram middle (rungs 5, 13) it reaches the hexagon and never the pentagon (join 512, `RH.TwinLink.phase_coxeter_chain`). Kuznetsov's second term adds nothing that tells the middles apart (weight `+1`, phase `−π/K`, the first term's roots); the middle enters the weights at the other primes of the Coxeter number: `S(p, p + 2; 3) = 2`, and `S(p, p + 2; 5) = φ²` at an identity middle (rung 7) against `2/φ` at a pentagram middle (rungs 5, 13) (join 514, `RH.TwinLink.kuznetsov_terms_chain`). The mirror swaps the two hands of the pentagram middle, `C¹²` and `C¹⁸`, and with them which twin splits in `ℤ[φ]`: the lower at `C¹²` (11), the upper at `C¹⁸` (19), both at the identity; Kuznetsov's weights and phases are the same on both hands, and the golden ladder lives on one (join 525, `RH.TwinLink.chiral_twin_chain`). The Coxeter element's other factor is the `ABC` stack: its three-fold screw `C¹⁰ = x ↦ x ω⁴` on the Hurwitz side, with positions `1, C¹⁰, C²⁰`; every twin pair stacks lower twin, middle, upper twin in `C, A, B`, one stacking hand for all, so the twin chain's chirality is the pentagram's (join 528, `RH.TwinLink.chiral_stack_chain`). The screw is Eisenstein and points along the frames' stacking axis: `(1 − C¹⁰)(1 − C²⁰) = 3`, `|det(1 − C¹⁰)| = 81`, `C²⁰` is right multiplication by the colour lattice's `ζ₃`, its unit `ω = ½(1 + i + j + k)` turns the pure quaternions about `(1, 1, 1)`, and along that axis the twelve frames stack `B C B C` at heights `±φ², ±φ⁻¹` with one twist, `E₆ = ±256 √5 h` at the two golden stages (join 547, `RH.TwinLink.icosian_stack_chain`).

**A pair of primes is a black hole** (joins 492 and 495, `RH.TwinLink`). The Hecke hole of `λ = p + q` at the level `pq` has the horizon function
`(r − p/2)(r − q/2)`: its horizons are the primes, halved, and its Frobenius roots are `p` and `q` (`pair_hole_factor`). It is past Ramanujan's edge,
`λ² − 4pq = (q − p)² > 0`, and extremal only when `p = q` (`pair_past_edge`, `pair_extremal_iff`). The inversion `r ↦ a²/r`, `a = √(pq)/2`, swaps the two
primes; it is the inversion whose character is the codes' bit (`pair_inversion`). Kuznetsov's first term `4π√(pq)` falls short of whole turns by
`8π(M − a) = 2π(√q − √p)²`, eight π times the hole's mass less its spin (`phase_is_extremality`). The codes' holes lie on the other side of extremal: every
Walsh coefficient of the Golay twist gives a hole at `q = 8` with no real horizon (`golay_twist_hole`), so a prime pair is under-extremal, the codes are
over-extremal, and the twins are the real holes nearest the edge. The tree had the same pair five more times (`PairJoins.lean`): it is the pair sum
`pairSum (pq) σ = p + q` at `σ = log p/log(pq)`, outside Ramanujan's bound (`pair_is_pairSum`, `pair_off_line`); its heat at the step `log(pq)` is
`(q − p)²/(4pq)` (`pair_heat_at_level`); its two exponents are de Bruijn's launched pair, which the heat flow lands on the line at `t = (½ − σ)²/2`
(`pair_launch`); and at the level `pq` the extremal hole, the pair's hole and the vacuum's hole share one spin `√(pq)/2`, the pair's mass strictly between
the other two (`three_holes_one_spin`).

**The holes of a level** (join 509, `RH.TwinLink`, `LevelHoles.lean`). The pair and the vacuum are two cases of one family: for every divisor `d` of a level
`N` the hole of mass `(d + N/d)/4` and spin `√N/2` has its horizons at `d/2` and `(N/d)/2` (`level_hole`), between the extremal hole and the vacuum, which is
the outermost, the split `1 · N` (`level_hole_between`). Their traces add up to the level's vacuum eigenvalue, `Σ_{d ∣ N} (d + N/d) = 2σ(N)`
(`level_holes_trace`); at `N = pq` the only holes are the vacuum and the prime pair, which split `σ(pq) = (1 + pq) + (p + q)` (`semiprime_holes`), and a
prime level has the vacuum alone (`prime_level_one_hole`). Every whole number is the vacuum's mass at the level `4M − 1` (`vacuum_mass_level`; 167 at
`667 = 23 · 29`, `at_167`), and the four holes of the rank-8 genus are the level holes of `p⁶` (`e8_holes_are_level_holes`). The vacuum is the tree's rung
hole of `D = N + 1`, with touch `½ log N` (`vacuum_is_rung_hole`); every hole's trace is `2√(de) cosh(½ log(e/d))` (`hole_touch`), so `2σ(N)` is `√N` times
the sum of its holes' `cosh` of touch (`level_sigma_touch`); and the swap of a hole's two horizons is Frobenius on the pair and Fricke's involution of the
level (`level_swap`). At the level `(m − r)(m + r)` the vacuum's mass is the pair's mass squared less
`(r² − 1)/4` (`vacuum_vs_pair`), so the vacuum weighs the square of the pair exactly at twin primes (`RH.TwinLink.twin_iff_vacuum_is_pair_sq`). At a twin
pair the pair's mass is `(p + 1)/2`, twice it free light's value at `p`, and four times the vacuum's mass is the twin square `p(p + 2) + 1`
(`twin_level_holes`); at `(11, 13)` the masses `6` and `36` count the twelve pentagon and twelve pentagram steps of shell 55 and the
`17,280 = 120 · 4 · 36` icosians of squared length 11 (`eleven_thirteen_holes`). `whole_chain` states every chain of the folder together (join 517).

**Every pair of primes, and not only twins** (join 453, `RH.TwinLink.rung_chain`). Primes `m ∓ h` stand `h²` below the square of their middle (`rung_square`), and
for every table wave `b(m − h) b(m + h) = b(m² − h²)` (`wave_rung_link`). The first term of Kuznetsov's formula meets the pair within `πh⁴/m³` below the phase
`4πm − 2πh²/m`, for `2h ≤ m` (`rung_phase`), and the clock turns by `2 arsinh(h/√(pq))` between the two (`clock_turn`). As an exponent of the level `pq` the pair lies
over Ramanujan's bound by `4h²` and under the vacuum by `(p − 1)(q − 1)` (`pair_in_band`, `rung_height`, `strip_is_height`). The middle is a value of light at the lower
prime exactly for twins (`middle_is_light_iff`). Computed on 1,092 odd waves, not proved: the tie is `−0.062`, `−0.044`, `−0.021` at `h = 1, 2, 3`, and Kuznetsov's
formula gives `−0.060`, `−0.042`, `−0.022`. At a twin pair whose lower member is `±1 mod 5` the icosians over it number `120 (p (p + 2) + 1)`
(`twin_square_counts`), and every twin pair after `(5, 7)` has such a member (`twin_has_split`).

## Carter's constant: from the twistor, through the electron, to the Hecke quadratic

The fourth constant of a body round Kerr's hole, which no symmetry of space explains, is in Lean on the full metric with mass and spin. It is
constant along every geodesic (`RH.GravityLaw.KerrGeodesic.carter_const`), and it comes from the hole's twistor `Z = (r − i a cos θ)(A + i B)`, which
solves the twistor equation for every mass: Carter's constant is the size of `Z`'s imaginary part on the velocity (Walker and Penrose,
`RH.DiracTwistor.carter_eq_size`, `carter_const_of_twistor`). For light it is a product over the hole's two light directions (`carter_is_rotors`,
`carter_light`). Dirac's equation round the hole separates with the same twistor, and the separation constant is the square root of Carter's
(`dirac_separation`, `holeSymb_sq`); its values without spin are the whole numbers `±N`, and at every spin they keep their order and never touch
(`constant_exact`, `allValue_strictMono`). Joined on 31 December (`RH.CarterHecke`): for the hole of a step Carter's constant enters the radial motion
multiplied by Hecke's quadratic, through the distances to the horizons at half the Frobenius roots (`carter_frobenius`); and the electron's values are
the exponents at infinity of the forms of odd weight (`electron_values_eq_exponents`). The classical theorems are known; what is new is that they are
checked by Lean on the actual metric, and the values and the joins. [The page](https://latticedefect.github.io/unified-field-lean/carter.html).

## The two speeds of light round a spinning hole

The write-up is [`paper/two_speeds_2026-12-31.md`](../../paper/two_speeds_2026-12-31.md); the pictures are on [the flip and the two hands of light](https://latticedefect.github.io/unified-field-lean/flip.html). Joins 608, 609, 612, 613.

- Every circle round a Kerr hole, at any radius and latitude, is a flat strip seen by someone who runs along it: the spin is the boost, and the mass is only in the strip's clock. *Lean:* `RH.BoostedCircle.boosted_circle`, `frame_rate`.
- So light's two speeds round the hole are the spin's speed with light's own added forward and backward, `tanh(η ± ζ)`. The horizon is where light adds nothing, the edge of the ergosphere where the two parts are equal. *Lean:* `RH.BoostedCircle.light_on_circle`, `edge_iff`, `RH.TwoBoosts.horizon_iff`.
- Carter's constant is, for light, `Σ` times the square of its speed along the sphere in the frame of the strip. *Lean:* `RH.BoostedCircle.carter_is_strip_speed`, `RH.GravityLaw.KerrGeodesic.carter_const`.
- Between the horizons light's part is a turn, and the two speeds are the shape `z` of the hole's torus and its mirror image. *Lean:* `RH.BoostedCircle.inside_is_a_turn`, `RH.MirrorRing.light_is_the_shape`.
- The mean of the two rapidities is the plaquette that the tree reads for the plane of spin; the flip exchanges it between the two horizons. *Lean:* `RH.TwoBoosts.mean_is_plaquette`, `RH.BoostedCircle.flip_swaps_the_boosts`.

Known before: the two rates, the light-ring criterion (Cunha, Berti, Herdeiro) and the delay (Tartaglia). Readings: that a plane of spin is a plaquette. Open: a hole acting on a lattice, and what `ħ` does to the two speeds.

## Mass is the turning of the charged part round the Higgs value

For SU(2) with a Higgs value at the angle `a` of the torus, the part of the field along the Higgs direction, the
light, is unchanged, and the part across it, the `W`, turns by `2a` and has squared mass `4 sin² a` (`ad_cartan`,
`massSq_eq`). The `W` is massless exactly at the centre `±1`, and the Higgs value has a vortex partner exactly where
the mass is greatest (`massless_iff_central`, `vortex_iff_heaviest`).

## Entropy

On every reversible walk the rate of the relative entropy is an explicit sum of squares, so the second law is an
identity, and a gap is a lower bound on entropy production (`YangMills.Walk.hasDerivAt_R`, `loss_log_le_dissipation`).

## The Ricci flow of a closed universe is Einstein's equations in imaginary time, and its universes are modular

For a closed universe with three sides the force that accelerates the sides in Einstein's vacuum equations is their
velocity in the Ricci flow; along the flow the universe never becomes less round, and positive curvature lasts less
than `3/2R(0)` (`isRicciFlow_still_iff`, `aniso_antitone`, `universe_life`). On its faces the flow is the
Darboux–Halphen system, and the faces give `e₂, e₄, e₆, δ` with Ramanujan's identities, `e₄ = 0` exactly when the
universe is round and `δ = 0` exactly when two sides are equal (`halphen_of_force`, `ramanujan_of_halphen`). Every
universe with three different sides is, for its whole life, the universe of the theta functions read through one
Möbius map of the time, and the order of its sides never changes (`every_universe_modular`, `ricci_flow_whole_life`,
`order_kept`).

Its faces are a triple `A + B = C` whose Frey curve has discriminant `δ/64`, and for the theta universe `δ` is
Ramanujan's `Δ` (`delta_eq_frey`, `theta_delta`); with the flow time as a fourth direction the space is Ricci-flat
(`flow_ricci_flat`, `modular_ricci_flat`); and the squared sides solve Einstein's equations with the force reversed
(`flow_mixmasterAt`). As three layers of a stack the faces have the structure factor `F = p + ωq + ω²r`, with
`E₄ = 64|F|²`, `F³ = −E₆/512 − i(3√3/2)h` and the handedness `h = (p − q)(q − r)(r − p)`; the flow keeps the sign of
`h` for the whole life, and each generator of the modular group exchanges two layers (`e4_eq_factor`, `factor_cube`,
`handedness_kept`, `hand_flips_S`).

A Myers–Perry hole stands still under the flow, the clock on its horizon stops, and its horizon is a time crystal with
one rate and a time quasicrystal with two incommensurate ones, the same at every scale at the golden ratio and never
closing at the logarithms of the primes (`stands_still`, `clock_stops`, `time_crystal`, `time_quasicrystal`,
`golden_every_scale`, `prime_hole`). Its temperature comes from the metric for any spins, the same at every latitude
(`temperature_from_metric`). A push away from such a hole is another matter: at its own temperature and rates it is
never at the bottom of its free energy, one direction, its size, always leads down
(`RH.HoleDirections.size_direction`), and equal spins in `n` planes stay together only as long as the spin is less
than the radius; at `b = r`, in every even dimension, the number of directions that lead down goes from `1` to `n`,
and to `n²` if the planes may turn (`count`, `countH_fast`). That threshold is the vortex's: on the changes of the spins at fixed mass the second derivative is, after a change of variables, the pencil `r²‖y‖² − ‖b P y‖²` of the stretching theorem, `P` the projection on the spin differences, so the directions that lead down are the size and the spin differences that the spin stretches past the horizon radius (`RH.HoleStretch.bend_eq_pencil`, `succ_le_unstable_iff`). `b² = r²` is the resonance `T²v = w²v`; there the stretching `s b²‖v‖²` beats the growth of the threshold, the condition of the vortex and of the gap with the opposite sign, and the crossing theorem itself gives the count, `1` up to the opening and `n` past it (join 515, `count_by_crossing`).

Read each plane as its plaquette `U`: equal spins hold exactly while `½tr(U²) > 0`, which is while `κr > (n − 1)/2`,
so a hot hole keeps its symmetry and a cold one gives it up (`equal_spins_hold`, `hold_while_hot`). Over one SU(2)
plaquette with Wilson's weight the mean of `½tr(U²)` climbs strictly from `−½` and is zero at exactly one coupling,
between `3.79` and `4.25` (`marker`, `marker_unique`); this is a marker between the two sides and says nothing on the
mass gap. In complex time heat and spin are one period: outgoing light returns after `4πr₊(a/M + i√(M² − a²)/M)`,
imaginary with no spin and real at full spin; the periods of spin and heat span a lattice `(2π/Ω)(ℤ + ℤτ)`,
`τ = iΩ/κ`, which `τ ↦ −1/τ` exchanges, and for a prime's hole `Ω/κ = 1/sinh(½ log q)` (`kerr_complex_period`,
`spin_heat_dual`, `prime_ratio`).

A closed universe that comes low enough passes a hole's outer horizon, the corner `i` and its inner horizon, in this
order, its shape at the inner one the outer one mirrored (`universe_meets_hole`); every point of the axis is some
hole's `τ` (`every_point`), and the file calls the match an analogy until a map that respects the dynamics exists. A
second match keeps the motion: Jacobi's `θ₂⁴ + θ₄⁴ = θ₃⁴` has the form `a² + D² = M²`, so every spinning hole below
extremality has one complex time `iy` with `M : a : D = θ₃² : θ₂² : θ₄²`; doubling the time turns mass and spin into
the two horizons, the flip turns the spin into `D`, and the step repeated takes the mass to the arithmetic–geometric
mean, the hole's size (`hole_time`, `doubling`, `time_doubles`, `time_flip`, `steps_end`, `gauss_agm`; Jacobi, Landen
and Gauss are classical). The faces of a closed universe make a hole whose `a/M` rises along the Ricci flow, and for
the modular universes its time is the universe's height (`universe_hole_flow`, `universe_hole_time`).

**With matter in it** ([MatterFlow](../../Vendor/Whole/Jan01/MatterFlow/), join 943). Fill the closed universe with a fluid at rest and a `Λ`: Einstein's equations and the flow of space with the same source still share one force, the empty universe's plus one push for all three sides (`RH.MatterFlow.einstein_fluid_iff`, `one_force_with_matter`), and the stiffest matter does not push at all (`stiff_same_force`). Matter lets the universe stand still (`static_iff`, `rest_needs_matter`), and there every rate of the flow is the square of a rate of gravity (`square_of_the_rate`): a change of shape rings under gravity and dies away under the flow (`shape_rings`, `shape_fades`), and a change of size runs away under both, for dust at the rate `√Λ` and for radiation, the matter of `RH.GaugeUniverse`'s universe at rest, at `2√(Λ/3)` (`size_runs`, `dust_runs`, `radiation_runs`; Einstein's universe and Eddington's instability, to first order). A field along one side (join 950) pulls that side in and pushes the other two out (`einstein_light_iff`). Under gravity it turns for ever between magnetic and electric at the rate `X`, the square of its side, and its strength never changes (`field_turns`, `strength_kept`); under the flow it fades at the rate `X²` (`field_flow_iff`), so there the square holds exactly. It breaks the roundness that a fluid keeps (`field_breaks_round`), and it holds up a universe that stands still out of round, by exactly the strength of the field (`rest_with_field_iff`, `standing_light`). Whether the flow brings a universe with a field back to round is decided at the start by one number (join 959): it does when the strength of the field is below the square of the side along it (`round_again_iff`, `back_to_round`); on the line the sides end at `Y/X = 2` (`on_the_line`); above it the side along the field goes to nothing, the field does not fade, and the flow never ends in its own time (`crushed`, `own_time_endless`). From every start, with any three sides and any field along one of them, there is one such flow and it runs for all of its time (`flow_from`, `flow_unique`). When the two sides across the field differ at the start, the same three endings are the only ones (join 978, `three_endings`): the two sides across always draw together (`across_meet`), and the line opens into a window, from `X` to `X(Y + W)²/(4YW)`: once the strength is below it the universe ends round, once above it is crushed along the field, and if it stays inside for ever the sides end at twice the square of the side along it (`ends_round`, `ends_crushed`, `ends_on_line`). From every three sides each of the three happens for some field (`every_shape`), and one number `f` decides which: every flow from these sides ends round when the field is weaker than `f`, on the line when it is `f`, and crushed when it is stronger (`critical_field`).

The Ricci flow's four-dimensional vacuum is one of Penrose's nonlinear gravitons: one half of its connection is the
constant `−1` along the flow, so it has curvature of one hand only, and that curvature vanishes exactly when the
universe is round (`RH.HalphenFlow.self_dual`, `flat_iff_round`, `modular_graviton`; known, Atiyah–Hitchin). In a
close-packed crystal the layers along `(1, 1, 1)`, taken as time, are the three trialities of SU(3): six of the twelve
nearest steps are colourless, three up are one colour triplet, three down the other, three different steps up make a
pure step in time, and a fault line costs a bounded amount exactly when its colours add to zero
(`RH.ColourStack.colour_eq_height`, `twelve_neighbours`, `baryon_steps`, `confinement`). Glued by a code over `ℤ/3`,
the code's distance is the gap of the coloured states: 3 for the tetracode, 6 for the ternary Golay code, and the
tetracode repairs every single fault (`gap_is_distance`, `golay_gap`, `tetracode_perfect`; Conway and Sloane's
construction, read with colours).

A path of any number of coloured steps up has mass squared 4 for each pair of steps with different colours (`RH.MassRule.mass_rule`, joins
record 454; three steps were `interval_counts`). So a path that keeps one colour is light (`light_iff`), and one with as many red as green as
blue steps is a body at rest whose mass is all of its energy (`rest_iff`, `mass_eq_iff`): `3 · interval = 4 (height² − N)`, with `N` the
hexagonal norm of the place in the layer (`energy_momentum`). It is the invariant mass of light in three directions. The speed of light is
chosen so that a coloured step is light-like, and the length of the path is free, so no particle's mass follows. Lean:
[MassRule](../../Vendor/Whole/Dec30/MassRule/).

Summed over all such paths, with the weight `iεμ` for each turn to the next colour and `iεμ̄` for each turn back, small steps tend to
`exp(itH)` with a three by three `H` (`RH.TurnCost.sum_over_paths`, joins record 458; it is Feynman's sum over light's zigzags with three
directions). Two of its three waves are Dirac's equation in the layer with the mass `√3 · m · sin(Φ/3)`, `m` the size of a turn and `Φ` the
phase of one round red, green, blue (`pair_is_dirac`, `mass_of_phase`). Two of the three energies at rest agree exactly when that phase closes
up to a sign (`closes_iff`), and if both ways to turn weigh the same the pair has no mass (`fair_turns_no_mass`). Its limiting speed is half
that of the steps (`half_speed`). The size of a turn is put in, so no particle's mass follows.

What gives the turns a hand is not the stacking. The crystal has mirrors that contain the time axis, keep every layer and its letter, and
exchange the two ways to turn, so a weight it respects is fair and the pair has no mass (`RH.TurnHand.relabel_keeps`, `crystal_is_fair`,
`crystal_no_mass`, joins record 462). It is a rotation of the colours about the time axis: every turn weight is a fair part and such a rotation,
and the mass of the pair is the rate of the rotation, whatever the fair part (`every_turn`, `mass_is_rate`, `rate_dirac`). An extremal hole with
one quantum of spin turns at half the Planck rate, so if it carried the colours with it the mass would be half a Planck mass (`node_mass`),
and light of azimuthal number 1 is amplified by it exactly below that mass (`band_edge`). That it carries them is put in, and nothing here
slows the rate to that of a known particle.

At a hole's complex time `y` the flip `y ↦ 1/y` acts on the three colour shares of a layer by the Fourier transform of
`ℤ/3`: cold freezes colour out, heat makes the colours alike, and the corner `i` is the balance, a colour carrying
`(√3 − 1)/2` of the share of no colour (`flip_zero`, `cold_confines`, `hot_frees`, `balanced_share`); four crystals
glued by the tetracode are `E₈` state for state, and for every hole `M⁴ − M²a² + a⁴` is `E₈`'s theta function at its
time times the fourth power of its size (`crystals_are_E8`, `hole_is_four_crystals`), the height of the stacking peak
of the universe of that time (`universe_is_four_crystals`). The square shadow carries the same flip on two colours. The throat's even and odd halves go to their Hadamard transform, so the odds go to `(1 − r)/(1 + r)` with fixed point `√2 − 1` (`RH.ThroatLattice.kramers_wannier`). In one statement (`RH.ThroatLattice.two_shadows`), on both of the seed's shadows the flip is the Fourier transform of `ℤ/q`, the odds go to `(1 − r)/(1 + (q − 1) r)`, and the self-dual odds are `1/(1 + √q)` for every `q > 1` (`potts_fixed`). `1 + √q` is the Potts model's self-dual point at `q = 2, 3`.

Gauss's integral is `π` over the arithmetic–geometric mean (`RH.GaussMean.gauss_mean`, `gauss_circle`), and it is the
reason in physics that the complex time lacked: the integral over the latitudes of the ergosurface is
`π/agm(√(M² − a²), M)`, the time is a ratio of two such integrals, `y = agm(D, M)/agm(a, M)`, Penrose's process runs
it up, and the Weyl curvature over each horizon and the irreducible mass are such means (`ergo_mean`, `time_formula`,
`penrose_process_time`, `weyl_mean`, `irreducible_is_mean`). An aeon of conformal cyclic cosmology with curvature `K`
lasts the conformal time `π/agm(2, √(2 − K))`, the ergosurface integral of the hole of mass 2 and spin `√(2 + K)`, the
flat aeon being the hole at the time 1 (`aeon_life`, `aeon_is_hole`, `flat_aeon`): equal numbers, not a map between
the space-times. Halphen's system and its theta solution are in the literature; the joins to the tree's metric, its
Frey curve and its `Δ` are new.

## What a closed universe that pauses forever would be

In the 3+1 theory in which rapidities take the place of velocities, for a closed vacuum universe: on every solution
whose three lengths settle, the curvature of space tends to `2/Δ`, one axis is strictly the longest and its velocity
tends to `−1`, and the other two tend to `+1` (`pause_forever`). An axis that is not the longest is always pushed
outward, and three lengths that meet these end conditions exist for every `Δ` (`push_pos`, `frozen_end_exists`); that
a solution settles there is not proved. On the clock of a neighbouring cell the boost is a rotation,
`tanh(κt) = sin(κτ)`, so a pause that lasts forever on one clock is a quarter turn on the other (`boost_is_rotation`,
`ownTime_tendsto`, `even_end_time`). On the shortest axis the loss `1 − β²` contracts by one factor, 9/10, at
arbitrarily late steps, for every such solution, the shape of the contraction the Yang–Mills programme asks of its
words; on the middle axis there is no such floor (`Motion.word_contraction`, `no_middle_floor`).

## A horizon is one sign

In ingoing Kerr coordinates the surface of one radius has the determinant `−ΔΣ sin²θ`: it holds a time exactly where
`Δ > 0`, at a horizon it has a direction at right angles to all of it and the metric sees only the shadow
`(dθ, dφ − Ω dv)` on a two-dimensional sky, and the outgoing light opens, stands still and closes with the same sign
(`shell_det`, `time_in_shell_iff`, `collapse_iff`, `horizon_projects`, `one_number`). What loses its dimensions is the
surface that stays at the horizon; the metric is regular there.

## Penrose, three times

*Conformal cyclic cosmology.* With radiation and a cosmological constant in units where the two agree, Friedmann's
equation `a′² = a⁴ − K a² + 1` is the Frey curve of `(2 − K) + (2 + K) = 4`, and Penrose's crossover to the next aeon,
`a ↦ −1/a`, is the translation by the big bang, a point of order two; Boyle and Turok's `a ↦ −a` is the translation by
the other infinity (`epochPoint_crossover`, `bang_add_bang`, `epochPoint_sheet`). The next aeon solves the same
equations, and a dust term breaks the symmetry unless it vanishes, which is Penrose's requirement that rest mass fades
out (`crossover_universe`, `dust_iff`). A universe of rational curvature has infinitely many rational epochs exactly
when the `L`-function of its curve vanishes at 1, through the rank statement; the flat universe's only one is the big
bang, by Fermat (`curveL_one_eq_zero_iff_infinite`, `flat_epochs`).

*Twistors.* The easy half of the Kerr theorem: a holomorphic function of the twistor gives a field of light directions
that is geodesic and free of shear; Kerr's quadric has discriminant `(r − i a cos θ)²`, so the hole is a point mass
seen from a complex distance, and the tree's Kerr metric has `g_tt = Re(2M/(r − i a cos θ)) − 1` (`kerr_theorem`,
`complex_distance`, `kerr_dt_eq_re`). On a prime's hole the light directions at the equator are the Frobenius roots,
and Ramanujan's bound says that point is outside the ring (`ramanujan_iff_outside_ring`). Dirac's equation on twistor
space: every twistor function integrated over the light directions is a massless field of every spin, and Dirac's
equation for four components is one hand and its mirror (`weyl_field`, `every_spin`, `dirac_iff`); for Kerr's quadric
the residue of `1/Φ` is the spinor `(1, Y₁)/(r − i a cos θ)` along the hole's light, whose first component is the
hole's potential (`kerr_spinor`, `kerr_potential_is_spinor`); twistors are the spinors with no twistor part in their
derivative (`twistorEq_iff`).

A rotor is the direction of a spinor, a hole's two light directions are two rotors, opposite exactly when it does not
spin (`kerr_two_rotors`, `kerr_opposite_iff`), and spinors glued by `|⟨ψ, ψ′⟩|²` have the rotors' gap at every
coupling (`spinor_sheet_gap`). The powers of `1/Φ` are the hole's field at every whole spin: Coulomb's law from the
complex place `ia`, and the Weyl curvature of the curved hole (`hole_photon`, `hole_graviton_is_weyl`). In the curved
metric, for every mass and spin, the two-index twistor made of the same `Φ` solves Walker and Penrose's equation, and
Carter's constant is its size on the velocity of any body, conserved by that equation alone; the mass is not in the
twistor (`twistor2_eq`, `carter_eq_size`, `carter_const_of_twistor`, `walker_penrose`, `twistor2_flat`).

Dirac's equation in the curved metric, with rest mass, separates by the same twistor: its eigenvectors are the frame
and its eigenvalue `r − i a cos θ` the scale, and the equation holds exactly when one constant splits it into two
equations in `r` and two in `θ` (`twistor_eigen`, `spinOmega_kerr`, `dirac_separation`). That constant is the
eigenvalue of an operator made of the twistor's imaginary part, which commutes with Dirac's on every spinor field; the
square of its symbol is Carter's constant, and on short waves the electron's constant tends to Carter's
(`holeOp_eigen`, `holeOp_commutes`, `holeSymb_sq`, `constant_tends_to_carter`). It is real and lies within
`max(|aω|, |aμ|)` of a whole number `±(n + |k| + ½)`; without spin it is one of them, and every one is taken
(`constant_near`, `constant_exact`, `constant_taken`). With spin each whole number still has a value near it, for
every spin (`value_near_each`), and exactly one with one solution while `|aω|` and `|aμ|` are below `½`
(`exactly_one`, `only_one`).

In that range the value is a differentiable function of the spin: at zero spin its slopes are `−4kν/(4ν² − 1)` in `aω`
and `−2k/(4ν² − 1)` in `aμ`; it is a square root on the lines `aω = ±aμ`; and along the curves of the equation it
satisfies it is `−z w′/(2w)` with `w` a solution of Painlevé's third equation (`spinValue_deriv`, `spinValue_slopes`,
`spinValue_line`, `spinValue_law`, `spinValue_painleve`). At every spin, however large, the whole numbers go on naming
the values one to one and in order: neighbours never touch, though on the line `aω = aμ` the lowest two come as close
as one likes, and there the electron's constant passes through zero (`allValue_iff`, `allValue_strictMono`,
`gap_closes`, `allValue_vanishes`); the law and Painlevé's equation hold at every spin (`allValue_law`,
`allValue_painleve`). A bound electron, with less energy than its rest mass, obeys the same equation with one sign
changed (`bound_painleve`). Its constant can be zero too, but only if it turns with the hole and `|aμ| ≥ |k| + ½`
(`bound_vanishes`, `vanishing_window`).

No electron stays around a hole with a horizon, at any energy (`horizon_none`). Around a charge with no horizon it
does, and there the fine-structure constant is `α = ℓ √(1 − ω²/μ²)`, `ℓ` the electron's constant (`electron_bound`,
`alpha_of_bound`): the equations say how `α` enters, and allow every value of it. The electron's partition function in
a magnetic field is the torus of light's own group, U(1), over every area, term by term: each unit of magnetic flux
through it is one level of the electron (`RH.RunningElectron.flux_is_level`), and the electron's magnet `g` is the
torus's angle, `θ = π(1 − g/2)`, so Dirac's `g = 2` is no angle at all (`electron_is_light`, for `|g| ≤ 2`; the
measured `g = 2.0023` is just outside). That U(1) is on the first rung of the Grassmannian ladder: it is the phase the
jitterbug turns by on `Gr(3, 6)`. Two cells overlap by a cosine, which is Wilson's weight for light
(`glue_is_wilson`), a ring of cells is light's torus (`ring_is_light`), and the cell's turn by a third is triality
(`turn_is_triality`).

Past `g = 2`, where the real electron is, the torus alone is not enough, and what is missing is one term: for `2 ≤ g ≤ 6` the electron's partition function is light's torus with the
same angle plus `2x sinh(s x/2π)`, `s = 2π(g/2 − 1)` the angle by which the spin gets ahead of the orbit in one round (`RH.SpinSlip.past_the_edge`, `after_round`, with the
known frequencies of the momentum and the spin put in). The slip is minus twice light's angle (`slip_angle`), and the torus is the electron exactly when there is none
(`torus_misses_iff`). *Speculative, exploratory:* with Schwinger's one-loop anomaly put in the slip is `α` radians (`slip_at_rest`, `electron_alpha`); its size is an input. A free electron gives off no light. One kicked to the
rapidity `η` gives off, by its classical current, `(2α/π)(η coth η − 1)` photons for each e-fold of frequency (`kick_integral`, `given_eq`), and its one-loop anomaly is `(α/2π) η/sinh η`. With `α` divided out, `η coth η`,
`η/sinh η` and `η` are the sides of a right triangle whose angle is the Wick turn of `η` (`law_measured`, `triangle`); for `η = ½ log q` its cosine is the contraction `2√q/(q + 1)` of the step at `q` (`share_step`). The law holds for
every `α` and so gives no value of it. The photons are counted by Poisson's law: a mode of light driven by the charge's current from no
photons has exactly one state (`driven_unique`), and in a window of `L` e-folds the chance of `N` photons is `e^{−gL}(gL)^N/N!` with `g` the number above, however the light is cut into modes (`photon_law`, `kick_law`). So the
chance of giving off light is `1 − e^{−gL}`, which is `α` times a number fixed by the kick to first order (`chance_first`) and goes to 1 as the window opens to all low frequencies (`never_dark`). That `α` is the one at which a cell of light holds one unit (`RH.AlphaEmission.alpha_emission`, join 1120, no hypothesis): with it each standing wave of a box obeys Maxwell's equation with `4πα` and the charge's current, takes the energy `ω` times its mean number of photons (`mode_maxwell`, `energy_taken`), and the waves together give the count above as the box grows (`emission`). The one-loop running of `α` is
fixed by the same light and by the speed `v = tanh(η/2)` of the electron in the frame where the kick only turns it round (`running_from_light`): the light is ten times the running at low speed and six times at the speed of
light (`ratio_soft`, `ratio_hard`). That running is a theorem and not an input: Dirac's full sea, in a weak static
field, mixes with the empty states by a trace of Dirac's matrices (`mixing`), and the sum over all pairs up to a cut, taken to each pair's rest frame (`seaSum_boost`, `seaSum_radial`), gives it as the cut is taken away, with the value at
rest held (`running_proved`). The infinite part is the same for every kick (`rest_infinite`, `any_bare`). That the energy of the whole sea, the sum of all its negative energies, is that sum over the pairs is proved as well: for any finite matrix with a gap (`second_order`), for Dirac's sea in
a periodic box (`box_sea`), and as the box grows (`whole_sea`, `running_whole`). What is put in is that the filled sea is the vacuum, how the strength is read from the field's energy, the order of the limits, and the value at rest. That value does not follow from these premises: all of this holds from every value at rest (`RH.SpinSlip.every_value`,
`no_value_follows`). It is the strength without the sea plus the sea's share at any cut (`rest_is_bare_and_sea`, `restShift_closed`), so if the field without the sea has no negative energy `1/α` at rest is at least that share (`sea_bound`), and for
every value there is a cut past which it has (`cut_needed`). What is missing is the strength at the cut, and three ways to it were tried. **Phases meeting:** on a bare
lattice of light a corner leaves the unit of charge open (`same_corner`, `near_any`), but on the cells at rest the least waves are the three phases and their sum (`least_waves`), which hold the common phase six times as hard as one (`hold_six`),
and there a corner selects one strength (`cell_corner`). Computed, not proved: that corner has `1/α = 139` bare and `79` from afar, where Planck's scale needs `55.5` for hypercharge or `105` for light, so it does not fit. **Gravity's pull:** a pull on
`1/α` in proportion, bounded below from some scale on, leaves one start, and only one, from which light neither breaks nor dies (`gravity_selects`); it is the seas' share and `c/f` (`sharp_need`). The strength `f` of the pull is what light lacks of four dimensions: one field of light shrunk in `D` dimensions costs `s^(4−D)` as much
(`cost_shrink`, `dimension_pull`), and on the ladder `4 − D` is the Polyakov loop's mass and the bend of the hole's horizon at its pole (`pull_on_rung`). In the gravity of Boyle, Turok and Vaibhav, whose fixed fields the tree has
(`btv_fixed_ray`), gravity's strength at short distances is `4π/n₁` and, with one published number put in, the pull is `2/n₁`, `n₁` the number of kinds of light (`newton_of_lights`, `pull_of_lights`): `1/6` for twelve, where `0.0196` is needed, so it bounds `α` and does not give it. That pull is a difference: a field with `k` legs is pulled by its legs less its dual's, `k − (D − k)` (`cost_legs`), light by `2 − (D − 2)`. For each dimension it is
`(x − y)/(x + y) = 2κ₊r₊`, the gravity of the hole with those two roots (`pull_is_gravity`). The swap of the two horizons and of the two sheets exchanges the counts (`ladder_swap`, `sheets_modulus`), reverses the pull and inverts `1/α` (`dual_inverts`); by itself it selects only two equal sides (`swap_selects`). Mass makes the two sheets of the universe unequal: the swaps `a ↦ −a`, `1/a` and `−1/a` hold exactly without rest mass
(`mass_breaks_swaps`, with `RH.AeonCurve.dust_iff`). It does not make light's two sides unequal at short distances: light's sea sees only the mass squared (`sea_blind`), and with gravity's pull `f` the strength there goes to `(2/3π) Σ w / f`, with no mass in it (`top_blind`). On Penrose's sky the two sides are the two patches into which an observer who moves sees
the two halves of all rays (`rays_two_sides`). A ray in `D` dimensions swings `D − 2` ways, and the pull is what it lacks of two (`swings`, `pull_swings`); in the gravity above all kinds of light together lose two swings, as many as a graviton has (`gravity_takes_two`). Shared by everything massless on the fixed ray,
`96` kinds for twelve of light, that gives `50.9` for hypercharge where `55.5` is needed (`rays_on_ray`, `shared_two`): near, and not a result. A reason for the two is that a graviton has no more: of the swings of any number of kinds of light only two can turn
into it (`two_heard`), and matter of spin one half cannot (`half_spin_silent`), which takes the ground from that count. By Raychaudhuri's equation a bundle of light that opens as `s^σ` is focused by `2σ(1 − σ)/s²` (`beam_opens`): with no focusing light sees four dimensions or two (`empty_two_or_four`), and past an edge `σ` lies on
`Re σ = ½` and the light is trapped (`trapped_on_line`, `beam_trapped`). Two rays that go the same way in time are a mass (`pair_sign`), and one from each side of light is a body that moves with the relative difference of the sides (`side_velocity`). Both ways the pull comes out about ten times too strong.
**All the seas:** with every charged particle the bound is sharper (`seas_bound`), and `1/α` at rest has every mass in it, `(2/3π) log(M/m)` for a change of one (`mass_counts`).

With no averaging `Gr(3, 6)` has a crease at the cell at rest, which is selected (`rest_selected`), where three copies
of light count six (`hard_six`). Two things in this tree fix a strength. The closed formula for the exchange between
neighbouring classes does: its limit is `115830/691²` (`RH.ExchangeCoupling`). A prime does too: for each `q` there is
exactly one coupling at which the charge-one loop between two cells is `2√q/(q + 1)`, Ramanujan's bound over the
trivial eigenvalue, the same prime that fixes SU(2)'s coupling (`prime_fixes_glue`, `prime_fixes_alpha`). The holes
allow only `q = 2` and `q = 3` (`RH.HorizonHecke.degree_int`), and there `1/α` is between `113` and `114`, and between
`51` and `52` (`prime_alphas`), not `137`. **The neighbour exchange is the charge**: the exchange of classes of
lattices and the exchange of light's phase from cell to cell are one formula (`exch_classes`, `exch_light`), and for
light it goes to `πα = e²/4` as the charge gets small (`exch_is_charge`).

**Space is gauge on `Gr(3, 6)`**: however the cell is turned in space, its point of `Gr(3, 6)` is the same
(`frame_proj`). So the four flips of the prime three do nothing to light's phase, and at three light keeps all of
itself, at every strength (`flips_miss_light`, `light_keeps_all`). Matter is what the turn of the cell carries, and
light's glue does not see it (`glue_misses_matter`). That is why light is not matter, and not the size of `α`. The
comparisons of light's loop with Ramanujan's bound (`light_is_not_matter`, `dimension_brackets`, `ladder_brackets`)
are right as numbers and put no limit on `α`: they set two different steps side by side.

**Up the ladder of dimensions** Ramanujan's bound rises as `√(1 − 1/(d − 1)²)` and closes on the vacuum (`edge_dim`,
`edge_closes`). There is a hole at rest at every place between (`law_allows_every`).

**Up the Grassmannian ladder** the most a wave on the seed's vertices can keep is `cos(π/h)` of the vacuum: `cos 30°`,
`cos 15°`, `cos 6°` on `Gr(3, 6)`, `Gr(3, 7)`, `Gr(3, 8)`, that is `D₄`, `E₆`, `E₈` (`rung_edges`). One vertex more
closes each to the vacuum (`closed_is_vacuum`), and `Gr(3, 9)` is there by itself (`nine_is_vacuum`). The edge of
`Gr(3, 6)` is Ramanujan's bound at the prime three (`six_is_three`). **Why three**: in Hurwitz's quaternions the star
of `Gr(3, 6)` is `ω = (1 + i + j + k)/2` with the legs `−i, −j, −k`, and McKay's vertex is `−1` (`open_star`,
`closed_star`). The 96 quaternions of norm three divide in four ways, one for each leg and one for McKay's vertex
(`four_ways`), the four diagonals of the cube. Triality is the turn by `ω`: it takes the three legs round and the
three ways with them, and keeps the fourth, the axis `(1, 1, 1)` that the cell turns about (`turn_star`, `turn_ways`,
`turn_is_cell`). Only the prime three has four ways (`four_only_three`).

**Matter on light's rung**: each way is a flip of the cell, the half turn about one diagonal of the cube
(`way_is_flip`), and on the waves with the cell's symmetry the Hecke operator at three is the four flips together
(`hecke_is_four_ways`). No word of flips without a repeat brings the cell back (`flips_free`): the flips are the tree
of the prime three. The shape `xyz` keeps `1/9` of itself at a step, the cubic one of spin 4 `−13/27`, the ones of
spin 6 `−17/27` and `103/243`, the one of spin 7 `521/729`. Ramanujan's bound at three says exactly that no such wave
keeps more than the edge of `Gr(3, 6)`, `cos 30°` (`ramanujan_is_edge`), proved at the spins 3, 4 and 7
(`matter_under_edge`).

**The prime two on the same rung** has a door for each leg, `1 − i`, `1 − j`, `1 − k` (`door_sees_leg`), and the three
open on one place (`doors_meet`): it makes no tree and sets no bound. A door is a quarter turn of the cell
(`door_is_quarter`), the jitterbug's mirror `t ↔ 1/t` (`two_is_mirror`), and on `Gr(3, 6)` it turns light's phase back
(`two_turns_phase_back`). Every wave with the cell's symmetry keeps all of itself at two (`two_keeps_all`), up to a
sign, which is the sign of its functional equation (`two_signs`, with `RH.EichlerW2`). The value of `α` is not
derived. On the amplituhedron's `Gr(3, 6)` Fuller's jitterbug is a phase, one uniform turn (`turn_phase`), and the
cuboctahedron is the pole of the six-gluon amplitude, whose denominator there is `(1 − t⁶)³` (`poles_eq`,
`resonance`).

Every body around the hole has electron waves that solve Dirac's equation exactly near it at every wavelength: the
body's radial and polar equations are what makes them exist (`short_waves`); where the body moves in both `r` and `θ`,
with its action as their phase, they stay slow in a whole region, by one bound for every wavelength (`slow_waves`).
With mass equal to twist, in imaginary time, the spinning hole is a self-dual vacuum and is the hole at rest with its
centre moved by the spin along the axis; that space is a Ricci flow of a closed universe (`spin_is_a_move`,
`self_dual_hole_vacuum`, `self_dual_hole_curvature`, `nutFlow_flow`). For any mass `M`, twist `N` and spin the hole is
a vacuum whose curvature is two hands, of mass `M + N` and `M − N`, each with its own centre on the axis, and the
invariant is the sum of their squares (`kerrNUT_vacuum`, `hand_values`, `kretschmann_kerrNUT`).

*Tilings.* The tiles inflate by `φ² = 4 cos²(π/5)`, the fifth rung of the ladder (`inflation_is_ladder`); his spin
networks at the loop value `φ` keep four spins (`loop_golden`); and a number of `ℚ(√5)` with square `p φ²` forces
`p = 5` (`golden_prime`). *Focusing.* With Raychaudhuri's equation as a hypothesis, light that starts to converge
cannot be followed for `2/|θ(0)|` (`penrose_focusing`); a rotation stops the focus exactly when it leaves no direction
unrotated, which never happens in an odd number of space dimensions (`focus_iff_axis`, `odd_always_focuses`); the
tree's Kerr metric traps light exactly where `Δ < 0`, and Ramanujan's bound is that a prime's hole traps none
(`trapped_iff`, `band_iff_no_trapped`).

*Gravity as a lens.* A bundle of light is a point of the half-plane and a lens a projective map of it; unit lenses
with unit gaps generate `SL(2, ℤ)`, so a function on the half-plane is modular exactly when one unit gap and one unit
lens leave it alone (`unit_bench`, `invariant_iff_bench`); a wave of finite width has no focus (`beam_bounded`); and
two crossed pulses of gravitational waves focus as matter does, Penrose's argument that gravity's waves carry positive
energy (`waves_focus_as_matter`). An aeon lasts a finite conformal time, twice the time from the bang to the size 1
(`aeon_length`).

*Ricci flow is focusing.* Along the Ricci flow of an Einstein metric twice the curvature solves `ρ′ = ρ²`, the
equation of a bundle of light, with flow time as length along the ray (`einstein_flow_is_ray`); one proof bounds the
life of a homogeneous flow by `n/2R` and of a bundle of light by `n/tr B`, and the three-sphere attains it
(`ricci_life`, `bundle_life`, `sphere_life`); the flow keeps every light cone, so in Penrose's geometry of light cones
it cannot be seen (`ricci_on_null`); and with a steady source `y′ = y² − λy + q` lasts for ever exactly when
`4q ≤ λ²`, Ramanujan's discriminant (`forever_iff`). Each file says how thin its join is: the crossover and its
rational point, and the focusing bound, are content; the twistor dictionary, the lens group and `φ²` are identities.

And a fourth: a moving ball still looks round, because a change of observer moves the sky by a Möbius map
(`RH.PenroseSky.ball_stays_round`), and one complex speed zooms the sky by its rapidity and turns it by its angle; the
vacuum's value `q + 1` is a boost of rapidity `log q`, and Ramanujan–Petersson is that the waves only turn the sky,
never zoom it (`rp_iff_sky_turns`, the band in other words).

## The bang's half-turn, and when it twists time

Boyle and Turok's universe goes through the bang with `a ↦ −a`. Over complex conformal time the scale factor is one
meromorphic function with the bang at `0`, a solution of `a′² = (λa⁴ − 3κa² + r)/3`; it exists for `λ, r > 0` and
`(3κ)² ≠ 4λr`, there is only one, and near the bang along ordinary time it is a solution of Einstein's equations on
each side (`exists_complexUniverse`, `IsComplexUniverse.same`, `isUniverse_near_bang`). Its periods are a lattice of
rank two, so time is a torus, and some complex time carries `a` to `−a` (`exists_periodPair`, `exists_swap`). Making
the two sheets one glues the torus along that shift.

**The gluing is twisted exactly when `(3κ)² < 4λr`** (`twisted_iff`), where twisted means that some shift has a real
part that is not a shift, so the glued torus is not a rectangle with opposite sides glued straight. The swap is then
half a loop along time and half a loop along imaginary time, both at once (`half_loops`). For positive `Λ`, `K` and
radiation this is the same as: no solution of Einstein's equations with these constants ever turns
(`twisted_iff_never_turns`). Otherwise one time does it alone: ordinary time exactly for `3κ > 2√(λr)`, the universe
that recollapses, and imaginary time exactly for `3κ < −2√(λr)` (`swap_real_iff`, `swap_imag_iff`).

The proof uses the equation and no formula for its solution. In the units `λ = r = 1`, `K = 3κ`: a pole at a real time
`ρ` makes `a(η + ρ) a(η) = ±1`, so half way there `a² = 1` and `a′² = 2 − K` is the square of a real number; if a real
time `2ρ` performs the swap, `a′ = 0` at `ρ`, and the turning point there is real only for `K ≥ 2`. The names are in
`RH.TwistedTime` (`Vendor/Whole/Dec28/TwistedTime/`). The doubly periodic solution is Boyle and Turok's (2021, eq. 5,
as `α sn(βη, m)`); the statement about the twist is this project's.

**The loop of ordinary time is twice the universe's conformal length**, the conformal time from the bang to infinite size
or, for a universe that recollapses, to the crunch; the loop of imaginary time is twice that of the universe with the
opposite curvature; and the periods are exactly the rectangle lattice with those two sides (`IsComplexUniverse.period_iff`,
`real_period_iff`). The length is a Gauss mean: `√3 π / M(2(λr)^{1/4}, √(2√(λr) − 3κ))` for a universe that never turns, which
is `∫₀^∞ da/√((λa⁴ − 3κa² + r)/3)`, and `√3 π / M(√(3κ + 2√(λr)), √(3κ − 2√(λr)))` for one that recollapses
(`conformalLength_eq_mean`, `conformalLength_eq_integral`, `conformalLength_eq_mean_of_gt`). The first comes from the tree's
`aeon_life`; the second is new here. Along the way: the universe reaches infinite size at that time and not before
(`end_of_time`), and one that recollapses is symmetric about its largest size and on the other sheet after the crunch
(`turn`).

**The gravitational entropy.** Turok and Boyle (2022) take the action `iS/ħ` once around the loop of imaginary time and read it
as the entropy of the universe. For `3κ > −2√(λr)` it is the same real number along every such loop that avoids the poles
(`exponent_eq`), and off the static universe there is always such a loop (`exists_loop`). It is zero for Einstein's static
universe (`entropy_static`) and changes sign there (`entropy_pos`, `entropy_neg`); for flat space it is `(8/√3) K(½) V r^{3/4} λ^{−1/4}/L²`,
their constant, with no approximation (`entropy_flat`). For a closed universe, in units of de Sitter's `24π²/(λL²)`, it depends on
`3κ/√(λr)` alone and falls strictly as that grows (`entropy_eq_rel`, `rel_strictAnti`); its size tends to de Sitter's as the
radiation goes to zero and it grows without bound as space becomes flat (`tendsto_deSitter`, `tendsto_flat`).

Two statements are in neither of their two papers. **The first law:** the derivative of the entropy in the radiation's conformal
energy `U = V r/L²` is the length of the loop, `2 · conformalLength λ (−κ) r` (`first_law`), through the static universe too. The
constraint makes the total energy zero, so gravity's own energy is `−U`, and in it the temperature is negative for a universe that
never turns and positive for one that recollapses (`temperature_neg`, `temperature_pos`). Boyle and Turok (2022, eq. 20) found the
same signs, with the loop measured in ordinary time, and called the negative one a possible clue to how the universe was born.
**The threshold:** a closed universe with more gravitational entropy than de Sitter space never turns back
(`never_turns_of_deSitter_lt`).

Not here: that the number counts states, which is their reading; dust; open universes with `3κ < −2√(λr)`; the perturbations.

**The entropy of the radiation.** A closed universe is a three-sphere, with `n²` harmonics of the frequency `n` in conformal time
(`modes_count`, `modes_frequency`). The radiation's entropy is the sum of `−p log p` over the Boltzmann weights of all its modes
(`gasEntropy_boltzmann`); `Tr e^{−H/T} = e^{S − U/T}`, the formula Turok and Boyle start from (`gas_trace`); `dU = T dS` exactly
(`gas_first_law`); and it is the same at every size of the universe (`adiabatic`). When the waves are short against the radius of
space, `S = (2π²/45) g V T³` and `U = (π²/30) g V T⁴`, with `g = 1` for each polarisation of a boson and `7/8` for each state of a
fermion (`stefan_boltzmann`). At every temperature the energy of a scalar's radiation is the Eisenstein series `E₄` at
`i√κ/(2πT)`: `U + √κ/240 = (π²/30) V T⁴ (1 + 240 ∑ n³/(e^{4π²nT/√κ} − 1))`, so the law `T⁴` and the lowest energy `½ζ(−3)√κ` are one
term, seen from the two sides of `y ↦ 1/y` (`cub_eq_E4`, `scalar_exact`); light has `E₂` beside it (`light_exact`).

With the law for short waves, the radiation's entropy `S_r` alone fixes the shape of a closed universe:
`S_r⁴ K⁶ = (4π⁴g/45) S_Λ³`, `K = 3κ/√(λr)` (`radEntropy_curv`). **A closed universe never turns back exactly when
`S_r⁴ > (π⁴g/720) S_Λ³`** (`never_turns_iff_radiation`). The gravitational entropy is a strictly rising function of `S_r`, and the
larger their sum the smaller `K` (`entropy_lt_iff`, `total_lt_iff`): Turok and Boyle's Fig. 4. For flat space
`S_g = (180/(π⁴g))^{1/4} K(½) S_r S_Λ^{1/4}` exactly (`entropy_flat_radiation`); with the entropy density rounded to `ρ^{3/4}`, as they
do, the constant is their `D = 2^{1/4} Γ(¼)²/(3^{3/4} π)` (`turok_D`, with `K(½) = Γ(¼)²/(4√π)` proved in `ellK_eq`). Each unit of
radiation entropy brings gravitational entropy at the rate `T · (loop of imaginary time)` (`entropy_per_radiation`).

The names are in `RH.RadiationEntropy` (`Vendor/Whole/Dec28/RadiationEntropy/`). That sums over the modes of a sphere are modular is
known in physics (Cardy 1991; Kutasov and Larsen 2001). Not here: forces between the particles; the changes of `g` as the
universe cools.

**The modes, counted from the field equations.** In four dimensions the scale of space drops out of Maxwell's equations
(`conformal_four`), and flat four-space over the square of the distance is time and a sphere (`cylinder_metric`). So the vibrations of
light on the three-sphere are the homogeneous polynomial solutions of Maxwell's equations in flat four-space with no component along the
time, and degree `l` has the frequency `n = l + 1` (`light_scaling`). **There are `2(n² − 1)` of them** (`light_count`): the harmonic
fields have rank `4n²`, their divergence is onto the harmonics one degree lower and their radial part onto those one degree higher. The
curl of the sphere squares to `n²` (`curl_curl`, `light_wave_iff`), and a mirror exchanges its two signs, so each hand has `n² − 1`
(`light_count_hand`). On the sphere every polynomial vector field is a sum of these modes, a gradient, which has no field, and a part along
the time (`light_complete`). The lowest six, `n = 2`, are `x ↦ Mx` with `M` antisymmetric, three for each hand, and their lines are the
circles of Hopf's fibration (`hopf_light`, `hopf_hand`, `hopf_circle`).

**Any two of these circles are linked exactly once.** For every antisymmetric `M` with `M² = −1`, and any two different circles
`cos t · x + sin t · Mx` that miss the point at infinity, Gauss's linking integral `(1/4π)∮∮ (γ − δ)·(γ' × δ')/|γ − δ|³` of the two curves in
space is `pf M = M₀₁M₂₃ − M₀₂M₁₃ + M₀₃M₁₂`, which is `1` or `−1` (`hopf_gauss`, `hopf_linked_once`). The integral does not change while
closed curves move without touching, because `r/|r|³` has no sources (`flux_div`, `deform`); one circle is moved until it runs through infinity
and is a straight line (`family`), where the integral is elementary (`line_integral`). In the sphere itself: no circle can be shrunk to a point
without crossing another (`hopf_linked`), and each passes exactly once through the half sphere whose edge is another (`hopf_disc_once`). **The
hand of the light is the linking number `L` of its lines**: `curl V = −2 L V` (`light_hand_is_linking`). That Hopf's circles are linked once is
Hopf's (1931); the names are in `RH.HopfLink` (`Vendor/Whole/Dec28/HopfLink/`).

**Gauss's integral is always a whole number**: for any two closed curves of class `C¹` in space that do not touch (`gauss_whole`), and the same
whichever comes first (`gaussLink_symm`). The proof is Dirac's argument for magnetic charge. The element of the integral is the field of a pole,
`r/|r|³`; off a half line, the string, it has the potential `a·(r × v)/(|r|(|r| + a·r))` (`curl_Apot`). For every closed curve there is a string that
misses it (`exists_free`), and round the curve the potentials of two strings have circulations that differ by a whole multiple of `4π`
(`dirac_string`), because half their difference is the angle of a complex number that is never zero (`string_moves`, `normSq_Gs`) and a closed
curve turns a whole number of times (`winding`). So the phase `e^{i circ/2}` of a charge carried round the first curve does not depend on the string.
When the pole goes once round the second curve the phase changes at the rate of Gauss's inner integral (`circ_deriv`) and comes back. The theorem is
classical.

**When two curves pass through each other the number changes by exactly one.** Two closed curves of class `C²` move and touch once, in one point, with
the directions `a` and `b` there and the speed `c` of the first against the second. If `c · (a × b) ≠ 0`, the linking number after the crossing minus the
one before is its sign (`Crossing.jump`, `Crossing.jump_one`). `4π` times the linking number is the integral for two straight wires and a rest
(`Crossing.value`). The integral for straight wires over a square is an alternating sum of four arctangents (`wires_exact`) and goes from `−2π` to `2π`
(`two_wires`): the directions from one wire to the other fill half the sky, and then the other half. The element of the rest is at most a constant over the
distance from the crossing (`near`), which can be integrated, so the rest is continuous (`Crossing.rest_limit`). Between crossings the number is constant
(`link_const`). Two rings, one standing upright on the other, have the number `0` before they cross and `−1` after (`rings_apart`, `rings_linked`). Not
here: a contact that only grazes; several contacts at one moment.

**Both hold for curves with sharp corners.** A curve here is Lipschitz: closed, run through at a bounded speed, with any number of corners. It has a velocity at almost
every time (Rademacher), so Gauss's integral makes sense as it stands. Averaged over a short time `h` the curve is of class `C¹`, no faster than before and within
`L h` of where it was (`avg_smooth`, `avg_lip`, `avg_close`), and the integral of the averaged curves tends to that of the curves (`LPair.link_avg`); a limit of whole
numbers is a whole number (**`LPair.gauss_whole_corners`**). Two pairs of curves that are nearer to each other than the curves of a pair are have the same number
(`link_close`), so it stays the same in every continuous motion that keeps the curves apart, with or without a speed (**`link_homotopy`**). If the curves cross in a point
that is not a corner, everything away from that point can be rounded off without touching anything (`rounded_smooth`), and the number jumps by the sign of
`c · (a × b)` as before (**`CornerCrossing.corner_jump`**, `corner_jump_one`). **If a corner itself goes through, each of its two arms counts for a half**, with the sign of its own
`c · (a × b)` (**`CornerPass.corner_half`**): one when the arms agree (`jump_agree`), nothing when they do not (`jump_differ`), because then the other curve comes to the tip and leaves on
the same side. Two frames of any shape have the numbers of the rings, `0` and `−1` (`shapes_apart`, `shapes_linked`); on two squares and on the tip of a diamond the jump theorems give the
same (`squares_jump`, `tip_jump`, `brush_jump`). Not here: a corner that meets a corner.

**The linking number is half the signed crossings.** Two closed curves, with corners or not, are drawn from above. The drawing has finitely many crossings, none in a corner, and at each the
curves point different ways. The sign of a crossing is that of the height of the first curve over the second times the oriented area of the two directions (`crossSign`). Then Gauss's integral is half the sum of the signs
(**`Drawing.crossing_count`**). The proof presses the curves flat. The height times `l > 0` does not change the integral, because the curves stay apart on the way (`link_press`, by `link_homotopy`). As `l → 0` Gauss's element tends to zero
except at the crossings, where the curves are two straight wires at the distance `l` times their height; each leaves `±2π`, half of the whole sky (**`crossing_half`**, by `two_wires` and `near`). Lifted high enough the second curve is not linked with the first
(`lifted`), and all its crossings are then of one kind; so without the heights the signs cancel (`Drawing.signs_cancel`), two closed curves in the plane cross an even number of times (**`Drawing.even_crossings`**), and it is
enough to add up the crossings where the first curve is on top, with whole signs (**`Drawing.over_count`**). For the two rings and for two square frames the count gives `−1`, as the jump did (`rings_count`, `squares_count`). The theorem is classical. Not
here: a crossing in a corner; curves that run along each other in the drawing.

For a massless spinor Weyl's equation in flat space is Dirac's on the sphere, with the logarithm of the distance as the time
(`weyl_iff_dirac`). Weyl's operator takes the spinors of one degree onto those of the degree below, because the Laplacian is onto, so there
are `(l + 1)(l + 2) = ν² − ¼` solutions at `ν = l + 3/2` and as many antiparticles at `−ν` (`weyl_count`, `weyl_wave_iff`), **`2(ν² − ¼)`
together** (`fermion_count`), none at `ν = ½`, and no others (`weyl_complete`). So the gas above is the gas of the solutions of the field
equations (`gasEntropy_modes`, `gasEnergy_modes`, `stefan_boltzmann_modes`). The counts are textbook physics; the proofs, with the
completeness, are this project's.

## A universe that torsion turns round

A flat universe of dust with the term that spin adds in Einstein and Cartan's theory, `−S/a⁶`, need not reach zero size. It has the solution of volume
`V = S/M + 6πG M t²`, and its whole history is one half turn of a cell of size `√Δ`, `Δ = 3S/(8πG M²)`: the density is `ρ* sin² x` and the rate
`sin x cos x/√Δ`, with the angle falling from `π` to `0` (`density_eq_sin_sq`, `rate_eq_hubble`, `angle_atBot`, `angle_atTop`). The boost of the same plane is the
universe that freezes (`RH.RapidityFreeze.frozen_friedmann`).

**It solves Einstein's equations**, with shear or without: the metric `diag(−1, V^{2/3} e^{2βᵢ})` has `G = 8πG T` at every point, `T` a perfect fluid of
density `M/V − S₀/V²` and pressure `−S₀/V²` (`sheared_einstein`). The shear is paid out of the torsion term, `S₀ = S + ∑ sᵢ²/(16πG)`, and the turn survives while
something is left (`shear_takes`). Without shear the curvature is `9/Δ` at the turn and never more (`metric_scalar`, `abs_scalar_le`), and the turn meets Turok's
free boundary condition; with shear it does not (`sheared_free_iff`).

The torsion term is put in, not derived. With Popławski's coefficient and cold dust of mass `m` the cell is `Δ = 3/(32 m²)` (`cell_spinFluid`), but cold dust is
not a good description of the turn unless the particles are well above Planck's mass. The names are in [TorsionBounce](../../Vendor/Whole/Dec29/TorsionBounce/).

**The torsion comes from the spin of the dust** ([TorsionForms](../../Vendor/Whole/Jan01/TorsionForms/), join 836). The term `−S/a⁶` is not put in by hand any more. Give plain dust a spin, let the torsion be `8πG` times the spin, and ask that Einstein's tensor of that connection be the dust's: this is the universe above, with `S = 2πG|w|²` (`RH.TorsionForms.torsion_is_fluid`), and the connection is the only one (`spin_bounce`). Its curvature is never more than `12 M²/|w|²`, without Newton's constant (`spin_turns`).
Where there is no spin there is no torsion, and the geometry is Einstein's: of two laws that are forms, turn with the frame and read the curvature and the torsion, both vanish exactly for Christoffel's connection with `Ric = c g` (`cartan_empty`).

**The spin is the electron's** (join 840). An electron at rest in Dirac's equation has the spin `½` in every state (`RH.TorsionForms.rest_spin`), and so does the slow packet of Schrödinger's equation at every place and time (`slow_spin`). Electrons as separate bodies turn the universe round, with a curvature of at most `48 m²` (`electron_turns`).
One wave does the opposite. Dirac's field, the same at every place, has a positive energy in the torsion that it makes, and the rate is never zero: `3H² = 8πG (m|ψ|² + 6πG|w|²/a⁶)` (`field_no_turn`; Kerlick 1975). The bounce belongs to matter as many separate spins.

**Pauli's exclusion principle** ([Pauli](../../Vendor/Whole/Jan01/Pauli/), join 844). Identical particles are of two kinds: exchange changes nothing, or it changes the sign (`RH.Pauli.two_kinds`). With the sign no two share a state (`no_two_in_state`). Dirac's electron has levels below zero, so of the first kind its energy would fall without end; of the second the floor is the filled sea (`electron_is_anti`).
Electrons that exclude each other cannot all be at rest, so the `48 m²` above is for electrons that do not feel each other. Packed, they still turn the universe: their momentum never passes `K`, with `K² ≈ 9π/(4Gs²)`, `s` the mean spin of each, which is Planck's scale and not the electron's mass (`packed_turns`).

**Massless spin ½ from a black hole** (join 849). In a warm world of quanta that exclude each other a place of the energy `ε` is filled to `1/(e^{βε} + 1)` (`RH.Pauli.shy_filled`). Kerr's horizon fills massless waves of spin one half by the same law at `κ/2π`, with `Ω` and `κ` read off the metric, for every frequency (`hole_spin_half`). The scalar case is `RH.GravityLaw.Bogoliubov.hawking_metric`. For `ω < mΩ` light is amplified; these are not, they fill between one half and one (`more_than_half`).
The electron itself (join 854): every wave of Dirac's equation round the hole, with its rest mass and a charge, becomes at the horizon a free wave of the frequency `ω − kΩ + α r₊/(r₊² + a²)` (`electron_at_horizon`). The energy, the turning and the charge are in it, the mass is not; so the law is the same for it there (`electron_number`). What gets away is not here.

**The thesis's electron mass** (join 854). `m = m_Pl φ^{−107} √(25/27)`. The 107 is a count of closed walks on the network at 197, `2 tr B² + tr B` (`depth_is_197`); `G m²` is `25/27` of the lattice's shear over its squeeze at that rung (`rung_coupling`); such electrons turn the universe at `(400/9) φ^{−214}/G` (`rung_turns`). That it is the electron's mass is a reading: `0.031 %` off, and `0.0098 %` with the derivation chain's factor, where `G` is known to `0.0011 %` in the mass.
The `5` under the root is the electron's own mass on that network and the `27` is the determinant of the vacuum's network at 167 (`electron_bare`, `vacMass_zero`). A shift `s` of that network changes the mass by the share `6 s`, because the trace of its inverse is exactly `−12` (`vacuum_trace`, `vacMass_slope`). With `s = α²` this gives `G = 6.67449 · 10⁻¹¹`, `1.2` errors from the measured `6.67430(15)`; without it, `27`. The value of the shift is a reading and not derived, and a better `G` would decide it. Chapter 10's action was tried (join 862): a step from gravity's sheet to light's and back gives exactly this shift (`RH.Pauli.two_sheets`), but with that determinant in the action `α` itself moves, and is excluded. A twin field with the opposite sign cures this exactly (join 865): light cannot feel the pair (`RH.Pauli.trio_det`), `α` stays where the network puts it (`alpha_kept`), and the mass read from the one field keeps the shift (`host_mass_limit`; `G = 6.67444 · 10⁻¹¹`). The twin, the steps and their cost `α` are put in by hand there.
They are not needed (join 869). Take gravity's field to be a change of the vacuum's network, as the thesis's elasticity of the lattice has it, and let light walk on the changed network. Then light does not feel the field on the average, exactly (`RH.Pauli.light_average`), so `α` stays; but it narrows the field, and the mass read from the spread is `1 + 6α² + …` times the old one (`forward_mass`), with no number to choose: `G = 6.67440 · 10⁻¹¹`, `0.7` errors from the measured one. The twin is the same wave backward in time, and the two together are hidden from every light (`any_light`). That gravity's field is such a change, and that the mass is read from its spread, are postulates.

## Turok's four-derivative field: its Ward identity, Krein index and Born rule

Turok's four-derivative scalar has the action `−½(□φ + λ(∂φ)²)²`. Behind it stands a field with two components and a φ⁴
interaction, `∂Ω·∂Υ + ½λ²Ω²Υ²`. At a point of space-time and in finite dimension the paper's steps are in Lean
(`RH.GhostField`, `Vendor/Whole/Dec28/GhostField/`; the same pair hides a field from light, `RH.Pauli.trio_det`, join 865):

- integrating out `Υ` gives the perfect square (`phi4_is_square`), and in `T, X` with `Ω, Υ = T ± X` the interaction is the
  O(1, 1) model `(T² − X²)²` at coupling `g = −3λ²` (`phi4_coupling`);
- the shift `φ ↦ φ + c` is the boost of the pair, with a conserved current (`shift_is_boost`, `current_conserved`); of the five
  quartic terms it allows only `Ω²Υ²` (`ward_quartic`), so a factor on either allowed term gives a perfect square again, with
  only `λ` moved (`ward_protects_square`);
- `n` modes have Krein index `n`, one ghost for each (`krein_index`);
- `Prob(A) = tr(A†A)` adds up to the trace of the initial projection (`born_total`), can be negative (`born_negative`), and is not
  negative under ghost parity and under weak ghost symmetry (`born_ghost_even`, `born_weak`).

Not here: the path integral, the renormalisation constants, and that the theory's own processes satisfy weak ghost symmetry.
The ghost-parity paper was read from notes; its text is not on disk.

## Coley's open problems, stated against the tree

A. A. Coley's survey (arXiv:1710.02105) where the tree has the objects. P13, the Bianchi IX attractor: the past
attractor lies in the Mixmaster attractor for every generic vacuum Bianchi IX universe, with no hypothesis of
expansion, because the tree also has Lin and Wald's recollapse (`RH.ColeyProblems.ringstrom`); Coley's P13 is exactly
the other inclusion (`p13_iff`). The Penrose inequality on the Kerr family, `8πM² ≤ A ≤ 16πM²` (`penrose_kerr`); no
overspinning at first order, real-axis mode stability, the Newtonian limit to first order (`no_overspin`,
`kerr_mode_stability`, `newtonian_limit`). Coley's M2 is the tree's `JointExistenceWithGap`, and OpenAI's existence
theorem gives Simon's BS14(B) (`bs14B_of_jointExistence`, OpenAI's proof entering as a hypothesis because it is not
compiled in this build). P versus NP and Y117 are stated without proof. Navier–Stokes (A) is false, on Alpöge and Buckmaster's theorem or on
OpenAI's, which gives it at every viscosity (`RH.FiveProved.not_navierStokesA`, `RH.FluidBreakdown.breakdown_every_viscosity`). Simon's N-body problem is settled, with no hypothesis, by OpenAI's proof compiled here: almost every state
lasts for ever exactly up to five bodies, whatever the masses (`RH.ShrinkingPair.lasts_iff`, `simon_is_false`), six fly off to infinity in less than a second from a set of positive volume (`six_fly_off`),
and the singularities are not all collisions (`painleve`). As `ħ → 0` the quantum bodies follow: what a detector finds is the classical chance to last, and it agrees with the quantum count of everything
exactly up to five bodies (`Quantum.semiclassical_escape`, `orders_agree_iff_five`). Proved here, for any number of bodies: every motion lasts for ever, or ends in a collision, or flies off to infinity
(`every_start`); the force is the one that Einstein's equations give to first order in the field of the other bodies (`einstein_gives_the_pull`); two bodies circle each other exactly when `Ω² r³ = m₀ + m₁` (`kepler_third`), and round the exact hole in a universe with `Λ = 3H²` exactly when `(Ω² + H²) r³ = M` (`kepler_exact`), with light at `3M` as without `Λ` (`light_circles`); a flight is paid for by a pair that closes to zero (`pair_closes`), so a horizon stops it (`horizon_stops_it`), and before the end some pair is inside its own horizon and some body is faster than light (`leaves_newton`). With a speed limit there is no flight, whatever the force: in special relativity the velocity `p/√(m² + |p|²/c²)` is below `c` for every momentum (`LightLimit.speed_lt_light`, `no_force_gets_to_infinity`), and with Newton's force six bodies can fly off exactly when there is no limit (`flight_iff_no_limit`), and every motion lasts for ever or ends in a collision (`LimitEnds.limit_every_start`); what the limit brings in is a fall: two bodies meet from a set of starts of positive volume exactly when there is a limit, and under Newton's law almost never (`PairFalls.fall_iff_limit`, `flight_or_fall`); this is special relativity's rule for how bodies move with a given force, not a theory of gravity that respects it. Of the waves that the bodies send, those of the first order cancel for any number of bodies on any path (`FlightWaves.first_silent`); at the second order the trace of the source is `4K − 2U` and passes every bound before the end of a flight (`source_diverges`). For a pair on Kepler's circle the strain is four times the depth of the well over the distance, `4U/R = 4M v₀v₁/R`, so it stays below `4M/R` when both bodies are slower than light (`strain_is_the_well`, `strain_capped`). The chance that six or more equal bodies with Gaussian starts last one unit of time is the halting probability of a universal machine (OpenAI's Paper IV, compiled here, `Halting.gaussian_halting_probability`), so no computer can work it out and it is not a fraction (`survival_not_computable`, `survival_irrational`); for two or more bodies it is computable exactly up to five (`computable_iff_five`), and with positive chance the time of the flight cannot be worked out even from the exact start (`end_not_computable_from_start`). Cosmic
censorship for general data is decided: it fails. OpenAI proved in Lean (December 30, 2026) that weak and strong censorship fail together on an open set of smooth vacuum data;
it is a named statement here (`RH.VacuumCollapse.CosmicCensorship.CosmicCensorshipFails`, not built). Their curvature is proved to be the tree's (`RH.VacuumCensorship.ricci_eq`, `k_eq_kretschmann`),
Kerr is one of their metrics (`kerr_in_their_language`), and the failure is not Kerr's (`two_failures`, join 676): an overspun hole lets out a ray that lasts for ever with bounded curvature, their ray ends and its curvature is unbounded.

**The waves of two circling bodies** ([PairWaves](../../Vendor/Whole/Jan01/PairWaves/), join 870). The outgoing wave of a source of any shape solves Einstein's vacuum equations to first order (`RH.PairWaves.source_vacuum`). For two bodies on Kepler's circle the two waves cancel at the orbit's own rate, whatever the masses (`first_cancels`); for light they do so exactly at equal charge per mass (`light_dark_iff`). At twice the rate they add, with the strain `4 m₀m₁/(r R)` (`face_on`).

The quadrupole formula in this is derived (join 895). The field that a source sends out along the light cone solves the wave equation with that source (`ret_wave`), and for a stress that is kept it has to first order the Einstein tensor `8πT` (`einstein_with_source`). Bodies that move by Newton's force, with each pull carried along the line between the two, have such a stress (`bodies_stress`). Far away the field of Kepler's pair is the wave above, with one constant in the error for every size of the orbit (`pair_quadrupole`, `above_the_orbit`). The same wave comes from one number on each of the 24 Hurwitz units at every event (`star_is_wave`, `quaternions_give_the_pair`). A wide pair's tone is also a gravitational wave of the lattice, in two shapes, and on the rung of a prime they part by a trace of Frobenius (`tone_on_the_rung`; `tone_is_frobenius` on constantterm/gln's theorems). Straight above the orbit the lattice's own equation is solved with such pairs filling a layer as the source (`pair_on_lattice`, join 900): both shapes get the same strength (`both_alike`), and since they run at two speeds the circular wave is circular the other way round after `3π/(4Ω³)` layers, in the limit of a wide pair (`hand_length`).

The lattice's own equation is then solved for every load that is balanced at each site (`solved`, `every_kept_load`, join 913). What it divides by is Cayley's cubic, and that is the sum over the 24 Hurwitz units against the sum over the 96 quaternions of norm 3 (`cubic_is_shells`). With it one pair alone is on the lattice, in every direction (`one_pair_alone`): a load on one site, its neighbours and the sites round a hole, which does the work of the pair's whole stress on every free wave (`pair_work`, `same_source`), has a field on the whole lattice, bounded over space at each time. The tone must have `cosh ω` not real, a source switched on slowly; the limit at a real tone, and how the field falls off, are not here.

What the wave costs the two bodies is derived too (join 926). In every metric a kept stress loses energy at the rate `−½ T^ab ∂_t g_ab` (`stress_in_field`). With the field that the stress itself sends out, the loss over one period is the square of what arrives far away, across the direction and without trace, added up over the whole sky, exactly and for every kept stress that repeats (`given_sky`); it is never a gain (`given_nonneg`). For Kepler's pair it is `(32/5)(m₀m₁)²(m₀ + m₁)/r⁵` in the mean, with one constant in the error for every orbit (`pair_loss`). In the exact equations a wave of any strength bends its ground just as a stream of light with this energy does (`wave_weighs`), and the lattice has the same number from Regge's equation (`lattice_weight`). If the orbit stays a circle and pays for the wave, its fourth power falls evenly, and it ends after `5r₀⁴/(256 m₀m₁(m₀ + m₁))` (`inspiral`, `inspiral_ends`); its tone rises by `Ω^(11/3)` and tells one number of the two masses (`chirp`). Twelve listeners at the corners of an icosahedron, whole numbers of `ℤ[φ]`, measure the whole loss of a wide pair (`twelve_listen`), and the six axes of the lattice do not (`six_axes`). That the orbit stays a circle is put in there.

It is derived from the motion of the two bodies in their own field (join 940). That field has a half that is odd in time. It solves Einstein's vacuum equations to first order everywhere, inside the bodies as well (`ownOdd_vacuum`), and for every kept stress its tide where the source is is `(2/5)` of the fifth change of the second moment without its trace (`own_tide_near`); for Kepler's pair the error is the part `(Ω r)²` of it at every size (`own_tide`). On the circle the work of this tide on the bodies is minus the loss through the sky (`pull_pays`). Two bodies that move by Newton's force and this tide, from a circle that is wide enough, keep to the distance `r₀ (1 − t/S)^(1/4)` up to `C Ω`, for the whole time of the fall but its last part, and such motions exist (`bodies_spiral`). The even half of their own field beyond Newton's pull, which takes no energy at its order, is not in the law there.

It is in join 958. Round one hole nothing is left out: every geodesic that turns at two distances is at `p/(1 + e cos χ)` and is back at its closest exactly after the angle `2π/agm(√(1 − (6 + 2e)M/p), √(1 − (6 − 2e)M/p))`, a whole turn over Gauss's mean (`every_lap`). So the closest point moves forward in every lap, by `6πM/p` at least and by `64π(M/p)²` more at most (`lap_lower`, `lap_upper`); for Mercury, with the measured numbers put in, `42.98″` in a hundred years (`mercury`). At the innermost stable circle both numbers are nought and the lap has no end. For two bodies the first correction to the action has five numbers; that a light body moves as round the hole, and that the centre of the energy goes straight, hold together for exactly one choice of them (`forced`). With it in the law the closest point of two bodies moves on by `6πM/p` up to the second order, whatever the share of the masses (`bodies_drift`), and two bodies in the tide of their own field keep within a fixed length of `r₀ (1 − t/S)^(1/4)` for the whole fall but its last part (`two_bodies_spiral`). The same holds for any smooth correction that keeps an energy (`slow_nearU`).

The form of that first correction, put in there, comes out of Einstein's equations (join 979). For a metric of slow bodies with Newton's potential `U`, a drag `V` and a next term `ψ` in the rate of clocks, the Ricci tensor vanishes one order beyond Newton exactly when `ΔU = 0`, `ΔV_j = ∂_j(∂_tU + ∂·V)` and `Δψ = −3∂_t²U − 4∂_t ∂·V` (`beyond_newton`), from the Ricci tensor to the second order (`ricci_second`). They are linear. `U = Σ m/r`, `V = Σ m v/r`, `ψ = Σ (μ/r + ½m ∂_t²r)` solve them for any number of bodies on any smooth paths (`bodies_vacuum`), with one number `μ` for each body that the vacuum leaves free. It is `m (3/2 v² − c)` if and only if the field near the body is that of a hole that goes by where the others have the potential `c` (`hole_moved`, `mass_fixed`). Then each of two bodies moves as a light body in the field of the other exactly when it moves by the one action of `firstL`, with the numbers `3/2, −7/2, −1/2, 0, 1/2`, on every path (`from_einstein`). For matter without pressure it is join 951 that each part of it moves as a light body does.

A body with a field of its own does so too (join 993). Let `g` be the metric of all the others in the coordinates of one who falls freely where the body is, and `h` the body's field, to the first order in its mass: nothing is said of the body itself, only that Einstein's vacuum equations go on to hold outside it and that near it `h` is `2m/r` with the drag `−4m v/r`. Then the body has no acceleration there (`body_falls`), and in all coordinates its path is a geodesic of the metric of the others (`body_geodesic`). Near the event the others leave the equations of the body's field at less than its own terms by the square of the distance (`lin_small`). On flat space the field equation is a law of balance, a density `mom0` and a flow `momS` that is odd in two directions (`balance`), so the momentum `16π m v` is a flux through a shell round the body, and it is kept. The shell is of the size `σ τ` for a time `τ`; first `τ` and then `σ` goes to nought (`body_balance`). By the clock of slow bodies its acceleration is Newton's and `ε²` times `nextAcc`, the same as from the action (`fall_next`, `act_next`), so in the field of the other of two bodies it moves by their one action up to `o(ε²)` (`own_field_law`). The body's own field is taken to the first order in its mass, and it has no spin and no shape. `body_at_rest` is a body that meets the conditions, alone in flat space.

A body that spins keeps its spin (join 1009). The field equation on flat space keeps the turning in a shell as it keeps the momentum: with the place for a weight, what goes round adds to nothing (`turn_change`). For the drag `−2 S × x/r³` of a spin that turning is `16π S`, for a shell of any form round the body (`spin_flux`), and `S` is the spin `M a` of the tree's Kerr hole to the first order in `a` (`kerr_spin`). So for one who falls freely where the body is its spin does not change (`spin_kept`), and in all coordinates it changes only along the path (`spin_carried`), which is Fermi's and Walker's rule. Nothing is said of the body but that its field is at most of the size of one over the square of the distance; it can have any mass. A spin in the tide of the others is also pushed aside; that push is not computed.

If the body turns as one piece, with a moment about each of three axes, its rates obey Euler's equations, and every motion of Euler's top comes from such a body (`falls_iff`). So with three different moments there is a falling body that turns over (`falling_racket`), and every one off the level of its middle axis does so again and again (`falling_turns_over`), in whatever field. For moments that are whole numbers Frobenius's sign tells the axis that turns over from the two that are kept (`falling_read`). And at every prime, for every elliptic curve with the trace 0, Frobenius takes the spin of the body to its spin one turn-over later, stretched as light is by `log p` (`frobenius_turns_over`).

The field of the other body turns that spin against the far stars (join 1014). One with the body, whose axes are lined up with those far away, reads the spin as an arrow with its true length (`arrow_length`), and for a body with the velocity `v` and the acceleration `a` in the field `U`, `V` of slow bodies the arrow turns at the rate `3/2 v × ∇U + 2 ∇ × V − ½ v × (a − ∇U)`, one order beyond Newton (`spin_turns`). For each of two bodies that is `(m/r³) d × (3/2 v − 2 v') + (3 (J·n) n − J)/r³`, with the mass `m`, the velocity `v'` and the spin `J` of the other (`two_spins_turn`). On a circle it is `3π M/r` in one lap, forward, half of what the closest point of an ellipse with `p = r` moves on (`one_lap`). For a gyroscope 642 km above the Earth the first part is between `6.60″` and `6.61″` in a year (`gravity_probe`); Gravity Probe B measured `6.602″ ± 0.018″`. The parts are de Sitter's, Lense and Thirring's and Thomas's; here they are a limit drawn from Einstein's vacuum equations outside the gyroscope, with no law for a gyroscope put in.

**Several bodies in the exact equations** ([ShrinkingPair](../../Vendor/Whole/Jan01/ShrinkingPair/), join 874). Any number of bodies side by side at the speed of light is an exact solution of Einstein's equations (`RH.ShrinkingPair.SideBySide.bodies_empty`). For fields of this kind the space is empty exactly where the force across the motion is a holomorphic function (`empty_iff_holomorphic`), with one pole for each body (`bodies_force`); none of the bodies pulls another (`side_by_side`), and whoever does not go with them is pushed by the force (`push`). The integral of the force round a loop is the energy inside (`Holonomy.loop_reads_energy`). With `ζⁿ` in it the same integral gives, for slow bodies seen from above, the sum that cancels at `n = 1` and the gravitational wave at `n = 2`, for any number of bodies (`pair_turns`, `strain_is_holonomy`). Three or more equal bodies in a ring circle for ever under Newton's pull and send no quadrupole wave in any direction (`Ring.silent_ring`). 
**Two black holes at rest** ([TwoHoles](../../Vendor/Whole/Jan01/ShrinkingPair/TwoHoles.lean), join 920). For bodies at rest on a line Einstein's equations are Laplace's equation for Newton's potential, and a second function that follows from it (`RH.ShrinkingPair.Weyl.weyl_vacuum_iff`). So any number of black holes at rest on a line is an exact solution off the axis (`TwoHoles.holes_empty`), Schwarzschild's for one (`one_hole`). Between any two the angle round the axis is more than `2π`: nothing keeps them at rest by themselves (`axis_angle`, `nobody_rests`). Read as a force, as Israel does, this angle is exactly `m₀m₁/(d² − (m₀ + m₁)²)` (`two_push`): Newton's inverse square far apart (`newton_far`), more than it always, and without bound as the horizons meet (`blows_up`). No exact field of two bodies that move is in the tree, and none is known.

**Charge** ([ChargedHoles](../../Vendor/Whole/Jan01/ShrinkingPair/ChargedHoles.lean), [Balanced](../../Vendor/Whole/Jan01/ShrinkingPair/Balanced.lean), join 936). Light is one colour of the tree's gauge field on a metric (`RH.ShrinkingPair.StaticLight.strength_electric`). A field at rest without charge, boosted, is an exact solution of Einstein's and Maxwell's equations with charge (`ChargedHoles.charged_empty`), for one hole that of Reissner and Nordström (`one_charged`). The force between two holes with the same charge for each unit of mass is exactly the pull less the push, `(m₀m₁ − q₀q₁)/(d² − (σ₀ + σ₁)²)` with `σ² = m² − q²` (`charged_force`), and goes to zero as the charges go to the masses (`force_vanishes`). With as much charge as mass any number of bodies rest at any places in space by themselves, and the metric is smooth between them (`Balanced.balanced_bodies`, `between_regular`, Majumdar and Papapetrou).

**They move** ([SmallMoves](../../Vendor/Whole/Jan01/ShrinkingPair/SmallMoves.lean), [MergeOrPass](../../Vendor/Whole/Jan01/ShrinkingPair/MergeOrPass.lean), join 941). A small body with as much charge as mass hangs at rest anywhere among such bodies, but is pulled while it moves, in proportion to the energy of its motion (`RH.ShrinkingPair.SmallMoves.push_law`); its exact path, at every speed, is a geodesic of the space `V³ (2 + w V) dx²` (`path_is_shortest`). For two bodies of like size that drift slowly Ferrell and Eardley's law is put in; it agrees with the derived one for a small body (`MergeOrPass.drift_small`). Then for every two masses one distance decides: nearer they merge, farther they part for ever (`two_holes`). For two equal holes it is `(3 + √3)/2` times their whole mass (`equal_holes`).

**Pairs** ([PairMaking](../../Vendor/Whole/Jan01/ShrinkingPair/PairMaking.lean), join 944). In every metric and every field the path of a charge `e` run backward in time is a path of the charge `−e` (`RH.ShrinkingPair.PairMaking.backward_is_anti`). No path turns round by itself (`never_turns`): between those with time and those against it is a gap of energy of `2/V` (`two_bands`), two rest masses far away, and that is what a pair costs (`pair_cost`); one ray of light never makes one (`light_needs_a_partner`). Near a charged hole the field can pay. The potential at its edge is `q/r₊ = tanh (α/2)`, and pairs of charge `e` are free somewhere outside it exactly if `e tanh (α/2) > 1` (`free_somewhere_iff`), which is where the gas of charged pairs of `ChargedGas.lean` stops to exist (`gas_rests_iff`). How often it happens is in the next paragraph.

**How often, and what light must bring** (the write-up is [`paper/how_often_pairs_form_2027-01-02.md`](../../paper/how_often_pairs_form_2027-01-02.md); [HowOften](../../Vendor/Whole/Jan01/ShrinkingPair/HowOften.lean), [ElectronWave](../../Vendor/Whole/Jan01/ShrinkingPair/ElectronWave.lean), [OneWave](../../Vendor/Whole/Jan01/ShrinkingPair/OneWave.lean), [LightPays](../../Vendor/Whole/Jan01/ShrinkingPair/LightPays.lean), join 982). A path cannot cross the gap, a wave can. In a uniform field that pulls with the force `ε` every wave of Dirac's equation that starts below comes up with the chance `e^(−π(m² + p₁² + p₂²)/ε)`, exactly (`RH.ShrinkingPair.ElectronWave.electron_chance`), and in a large box `ε²/(4π³) · e^(−πm²/ε)` pairs form for each volume and time (`HowOften.how_often`; `ħ = c = 1`). The waves in the box are counted by `h⁰` of an Arakelov divisor and its Riemann–Roch theorem (`across_sum`). A mass that grows with time, and no field, gives the same law: the neutrinos of the big bang (`bang_chance`). Light makes a pair at a nucleus of mass `M` at rest if and only if it brings `2m + 2m²/M` (`LightPays.light_pays_iff`): a little more than 1.022 MeV. For the field of a hole, which is not uniform, see the next paragraph.

**In a charged hole's own field** ([Throat](../../Vendor/Whole/Jan01/ShrinkingPair/Throat.lean), [ThroatWave](../../Vendor/Whole/Jan01/ShrinkingPair/ThroatWave.lean), [HalfTurn](../../Vendor/Whole/Jan01/ShrinkingPair/HalfTurn.lean), join 989). Near the edge of a hole with as much charge as mass the space is `V = M/r`, an exact solution by itself (`RH.ShrinkingPair.Throat.throat_exact`). There the wave equation of a particle of charge `q` and mass `m`, without spin, can be solved exactly (`throat_wave`): of a wave below zero energy `1 + N` times as much comes back as was sent, `N = (e^(−2π(qM − u)) − e^(−2π(qM + u)))/(1 + e^(−2π(qM + u)))` with `u² = (qM)² − (mM)² − (n + 1/2)²` (`hole_makes`). `N` is the number of pairs for each wave. It needs more charge than mass (`border`), and for a large hole it goes to the law of the uniform field (`flat_limit`). The proof follows one wave half-way round in a complex distance (`HalfTurn.arc`).

**Why these count pairs** ([FullSea](../../Vendor/Whole/Jan01/ShrinkingPair/FullSea.lean), [CountsPairs](../../Vendor/Whole/Jan01/ShrinkingPair/CountsPairs.lean), join 1004). Electrons cannot share a state, since else their energy would have no floor (`RH.Pauli.electron_is_anti`), and then there is one state of least energy, the full sea (`RH.ShrinkingPair.FullSea.one_sea`). Taken as one wave of all its electrons, the field lifts out of it twice the chance of one wave for each momentum (`lifted`), leaves as many places empty (`places_left`), and lifts none with the product of what each misses (`none_lifted`). At a charged hole, in the quantised field of the two waves of one frequency, what returns is a quantum like the one sent, and that alone fixes how many return when none is sent: as many as come back for one, less one (`CountsPairs.forced`, `extra_is_pairs`).

**One law behind the numbers** ([OneLaw](../../Vendor/Whole/Jan01/ShrinkingPair/OneLaw.lean), [SpinlessField](../../Vendor/Whole/Jan01/ShrinkingPair/SpinlessField.lean), join 1013). Each of these waves only turns at one end, as `x^(il)`, and is a sum of powers at the other. Seen from the first end, one full turn about the second multiplies the wave by `e^(−2πl)` (`RH.ShrinkingPair.OneLaw.one_law`): what flows after half a turn is what the wave shares with itself after a full one (`half_is_full`), and what flows after half a turn is known from the edge. Hawking's number has `l = ω/κ` and is the quotient `e^(−2πl)/(1 − e^(−2πl))` (`hawking_number`). At the charged hole the law and the flow are two equations, and their solution is `N` (`hole_number`). In a uniform field the full turn leads from one edge to the other, and the number is the square: `e^(−πκ²)` for the electron (`electron_number`, with no value of `Γ`), and the same for a particle without spin (`spinless_number`), of which `1 + N` goes on where of the electron `1 − N` does (`SpinlessField.without_spin`).

**Electrons from a charged hole** ([DiracRest](../../Vendor/Whole/Jan01/ShrinkingPair/DiracRest.lean), [SpinWave](../../Vendor/Whole/Jan01/ShrinkingPair/SpinWave.lean), [ElectronHole](../../Vendor/Whole/Jan01/ShrinkingPair/ElectronHole.lean), [HoleCount](../../Vendor/Whole/Jan01/ShrinkingPair/HoleCount.lean), join 1017). Among bodies at rest, each with as much charge as mass, all that the curvature adds to Dirac's operator is half the slope of `log V` (`RH.ShrinkingPair.DiracRest.dirac_still`), and for one frequency Dirac's equation is one on flat space with clock and rods scaled by `V` (`dirac_rest_iff`). At the edge of a charged hole it is a wave of two parts, one that falls in and one that comes out (`ElectronHole.hole_dirac`). Of every electron's wave below zero energy that only falls in, `1 − N` comes back, with `N = (e^(2πu) − e^(−2πu))/(e^(2πqM) − e^(−2πu))` and `u² = (qM)² − (mM)² − k²`, `k = 1, 2, 3, …` (`hole_makes_electrons`): by the one law, `l = −qM` (`SpinWave.spin_number`). What returns is an electron, and that fixes `N` as the number of pairs made when nothing is sent (`forced`, `electrons_from_nothing`). Added up over all the ways an electron's wave can turn, a large hole makes as many pairs for each volume and time as the uniform field: `ε²/(4π³) · e^(−πm²/ε)` (`HoleCount.same_rate`).

Searched again problem by problem with the DAG as map: Kerr's one metric now gives its Kretschmann invariant, its Weyl
scalar (`K = 48 Re Ψ₂²`), its Komar mass and its integrated horizon area, and the Penrose inequality holds between the
last two (`kretschmann_invariant`, `kerr_kretschmann_weyl`, `penrose_kerr_komar`); censorship on the Kerr family holds
exactly up to `J = M²` (`kerr_censorship`); the Penrose inequality on equal-spin Myers–Perry (`mp_penrose`); locality
on Gowdy universes (`bkl_locality_gowdy`); the Mixmaster billiard ergodic, and the Gauss map of its eras exponentially
mixing (`bs3_mixmaster`); Hilbert's sixth (i) with the central limit theorem and Birkhoff (`h6i_full`); the lattice
gap and the area law on one range for every SU(N) (`gap_and_area_law`); Simon's BS5, 2D rotors of three or more
components decaying at every coupling (`bs5_rotors`). One part of each of two of Coley's 42 is settled, H6(i), and
BS14(B) given OpenAI's theorem, and about a dozen more on a named class (joins record §31). The existence half of P15
is proved: spikes exist.

From Kasner, two exchanges of the torus cycles and two Gowdy-to-Ernst steps give a vacuum solution whose velocity is
`v` everywhere but one point, where it is `2 − v`, the value before Taub's bounce; the jump survives every isometry
(`spike_velocity`, `spike_true`), and a periodic T³ version satisfies the tree's locality theorem with a discontinuous
velocity (`periodic_spike`). Ramanujan for the waves against the unitarity of the Bianchi IX universe: unitarity with
the walls gives the strict first rung of Langlands' tower, `‖λ_p‖ < p + 1`, the walls excluding the vacuum (`lam_lt`);
unitarity cannot climb, since for `q ≥ 3` `λ = q + ½` passes every rung's cover bound
(`vacuum_every_rung_not_ramanujan`); Born positivity at every rung is Ramanujan itself, restated (`rp_of_symPowBorn`,
`rp_iff_symPowBorn`), and asks for no symmetric-power lift.

The waves are a ferromagnet: the Hecke step couples each lattice to its `p + 1` sublattices with weight `+1`, which
gives the vacuum on top and the first rung (`waves_ferromagnet`); a ferromagnet with Lee–Yang zeros on the circle need
not be Ramanujan (`ferromagnet_without_ramanujan`); Ramanujan is the absence of bound magnons along the tree of
`p`-adic lattices (`tempered_iff`, `rp_iff_no_bound_magnon`).

## How far light goes toward the singularity

In a closed vacuum universe (Bianchi IX) light moves along an axis at a rate read off the metric (`RH.LightTravel.light_rate`). With two equal sides,
Taub's universes, it goes round without bound toward the singularity (`taub_no_horizon`). With three different sides there is no common bound: for
every `C` some universe lets it cover at least `C` (`exists_generic_far`). The light of one era near a Taub universe is a limit of the light of
vacuum universes (`era_light`), and averaged evenly over the directions of approach it is `π / sinh |b₀ − b₁|`, the logarithms of the two nearly equal
sides, in the limit of a deep era (`era_average`). By the tree's theorem on Hawking's thermal factor that is Euler's Gamma function at an imaginary
number, `y |Γ(iy)|²` (`era_average_gamma`), and it is `π Ω₊/κ₊`, the twist over the boost, of the Kerr hole whose `r₊/r₋` is the square of the ratio of the
two sides (`era_average_hole`); these are equalities of functions, and no hole is found in the universe. Whether a universe with three different sides can have no horizon at all
(B. Brehm, arXiv:1606.08058, Question 7.1) is not answered here. His Question 7.2 asks whether the mean angle is finite over data that keep away from Taub's
universes: the step he is missing is proved (`mean_light_finite`), and with his estimates and a bound on the spread, both on paper, the answer is yes; without the
restriction one pass already has an infinite mean (`uncut_mean_infinite`). As a function of the distance of the two sides the averaged light is the kernel that counts
the waves of the billiard table: its sine transform is `π² tanh(πr)` (`mean_light_sine`).

## A de Sitter vacuum, certified

An eleven-field potential of M-theory has a minimum with positive energy, located by interval certificates
(`exists_deSitter_minimum`). Its volume potential is the Hecke quadratic, and the vacuum energy is positive exactly
when the hole with the same coefficients has no real horizon, exactly when the weight is `½ + iε` with `ε ≠ 0`
(`vacuum_regime`, `RH.HartnollTurokVacuum.vacuum_selberg`). Its eight fluxes are the Hurwitz units `½(1 ± i ± j ± k)`,
vectors of `E8` (`RH.FluxQuaternion.flux_units`, `flux_octavians`), and its fractional Chern–Simons period `−1/3` is,
modulo 1, the norm `2/3` of the `A₂` part of a root of `E8` (`wall_period_eq_glue`).

## One crystal's colours, read at one time and over all times

At a time `y` a layer has the share `a` of no colour and `b` of each colour. At one time they carry a universe's hand:
`(b(a³ − b³))³ = 27Δ` and `0 < b < a` always, so a universe is handed because its crystal is never frozen out nor
balanced (`colours_make_disc`, `never_balanced`, `hand_from_colours`); every even self-dual lattice of dimension 24
weighs that hand by its roots, `Re(F³)² + (7/12 + N/1728) Im(F³)²`, Leech least, twelve crystals glued by the ternary
Golay code `5/8`, the lattices with 720 roots not at all (`lattice_sees_hand`, `twelve_see_hand`, `twelve_roots`).
They carry its time: `b/a` falls from 1 to 0 as `y` grows, at a rate set by the universe's handedness, and a Kerr
hole's spin sets it (`clock_rate`, `rate_is_hand`, `spin_is_colour`).

Over all times the share of no colour is `6Γ(s)(2π/√3)^{−s}ζ_{ℚ(ω)}(s)` for `Re s > 1`, the gas of the primes of
`ℤ[ω]`, silent between the walls only on `Re s = ½` (`gas`, `silent`); it is the wave from the cusp of the billiard
table at the corner `ρ`, and the same wave at `i` is the mass of the holes, `4π^{−s}Γ(s)ζ(s)L(χ₄, s)`, the gas of
`ℤ[i]`, while Hartnoll and Yang's odd waves vanish at both corners (`crystal_wave`, `hole_mass`, `mass_primon`,
`waves_silent`). A hole's spin is the charge of 2 in its mass, `θ₂² = θ₃(iy/2)² − θ₃(iy)²`, a crystal's colour the
charge of 3, each with its gas times `(p^s − 1)/(p − 1)`, and 2 and 3 are the only primes with one kind of charge
(`spin_is_charge`, `colour_is_charge`, `charge_gas`, `one_kind_iff`).

Round a node of five sectors a colour comes back as its anticolour and the time crystal as its twin, `ABC` as `ACB`;
`n` triangles round a vertex can be coloured with three colours, and `n` tetrahedra round an edge with four, exactly
when `n` is even; five regular tetrahedra round an edge leave a gap; and a triangulated sphere with all degrees 5 or 6
has exactly twelve vertices of degree 5, the soccer ball's pentagons (`five_swaps`, `five_is_twin`,
`node_colours_iff`, `edge_colours_iff`, `gap`, `two_skies`, `twelve_pentagons`). Each identity is classical; new is
that a universe's hand and a hole's mass, spin and time are these functions of the two lattices with complex
multiplication.

The layer is a shadow: in every dimension two points of `ℤⁿ⁺¹` cast the same shadow along the diagonal exactly when
one is the other moved along it, the times over a shadow are one class modulo `n + 1`, the crystal's colour at three
coordinates and de Bruijn's index of Penrose's pentagrid at five, and the mirror takes a class to its negative, the
twin (`same_shadow_iff`, `times_over_shadow`, `mirror_shadow`). The sign flips are two signs, not one: the turn of the
layer is `ST`, which fixes `ρ`, and since `(ST)³ = S²` no sign of the modular group sees it, while the handedness is
such a sign, `−1` at `S` and `T`, and the colour flips exactly at `ST` (`rot_is_ST`, `no_sign_on_ST`, `two_signs`);
both are signs of permutations of three, of two actions of one turn, a three-cycle of the universe's faces and a
transposition of the crystal's colours (`hand_perm`, `face_moves`, `same_turn_two_perms`).

At the square corner the quarter turn is `S` and keeps the charge of 2 at every number of turns, so no node of the
square lattice twists the spin, while every odd node of the layer twists the colour, because `−1 = 1` modulo 2 and not
modulo 3 (`sturn_is_S`, `spin_sturn`, `two_corners`).

## Where the boost of a rung passes one half

On the rung `D = 4s > 2` of the fold ladder stand a Kerr hole, an anti-de Sitter hole and a gauge theory on the three-sphere. The boost share of the Kerr hole is
`1 − 1/(2s)` and its twist share is the other side of a right triangle of hypotenuse 1 (`RH.HalfBoost.boost_s`, `boost_sq_add_twist_sq`). It passes `½` exactly at
`s = 1`, where the anti-de Sitter hole becomes the stable phase and the Polyakov loop's mass squared turns negative; from there on the confined phase has no well
(`threshold_s`, `half_boost_closed`). In the gauge theory's single-letter Boltzmann factor `y` the share is `2y/(1 + y²)`, and `½` is Hagedorn's `y = 2 − √3`
(`boost_boltzmann`, `half_boost_hagedorn`). Not here: any motion through the threshold.

On the same rungs the Polyakov loop's mass squared is `2√(4s − 1)(1 − s)` (`RH.ConfinedPeak.closed_form`). For `s ≥ ¼` it is largest exactly at `s = ½` (`peak`), and the
confined phase is a well exactly while `s < 1` (`confined_until`).

The anti-de Sitter hole's equation of state, for `d > 2`: with the mass and the pressure in the units of the tree's free energy, `p/ε = tanh(log ρ)/(d − 1)` at the
horizon radius `ρ` (`RH.HotHole.eos_tanh`), so it is zero at Hawking and Page's point (`eos_hawkingPage`) and tends to `1/(d − 1)` as the large hole gets hot (`eos_hot`),
with `p` growing like the `d`-th power of the temperature (`stefan_boltzmann`). The limit is `tanh(½ log q)`, `q = d/(d − 2)`, the speed of the two rays at `s = 1`
(`tanh_eta`, `photon_speed`); in `AdS₅` it is `1/3` (`hot_hole_ads5`).

Sound on that hole, with `c² = dp/dε` along it: `c² = tanh η · tanh(η + log ρ)`, `η = ½ log q` (`soundSq_tanh`). On the rung of spectral parameter `s` it is the speed of
the two rays at `s = 1` times their speed at `s` (`soundSq_s`). So `c = 1/(d − 1)` at `ρ = 1` (`sound_speed_photon`), `c → 1/√(d − 1)` hot (`sound_speed_hot`), `c² = 0` at
`s = ½`, where the two horizons meet (`soundSq_edge`, `soundSq_line`), and `c² > 0` exactly where the hole is a minimum of its free energy (`soundSq_pos_iff_well`). That sound
propagates on the boundary at this speed needs hydrodynamics, which is not here.

## Dirac's operator as a hop, with light and colour on the links

On the face-centred cubic lattice, on a plane wave, a sum over the 12 nearest neighbours with one 4 × 4 matrix to a hop is Dirac's energy at the lattice's
momentum, with Wilson's term (`RH.ThesisDirac.hop_is_dirac`, `fcc_sq`). As the lattice gets fine its energy goes to `√(m² + k²)` (`light_cone`). Without mass, and for
Wilson's `r > 0`, every wave of energy zero is the constant one (`one_massless_wave`), and wherever else the lattice's momentum vanishes Wilson's term is `3r/2a` or
`2r/a` (`zeros_of_hop`). With a unitary matrix on every link the hop is gauge symmetric (`linkHop_gauge`), and symmetric as an operator when the link back is the adjoint
(`linkHop_symm`). With links that start as `1 + i a v·A` it becomes `γ⁰(m − i Σ γᵏ(∂ₖ + iAₖ))ψ` as the lattice gets fine (`minimal_coupling`).

The golden plane of the network at 167, times a spin, carries the same Dirac matrices (`gold_eq`). Every real matrix that commutes with the step at 2 is `a + bγ⁵`
there (`hecke_on_hands`), so none of them is Dirac's mass term (`no_hecke_mass_term`); the step split by a colouring of the classes is a quarter turn that joins the
two chiralities (`colour_turns`).

Weight the step by a field on the 15 classes, and its part along the mass term is the field's mean on one Frobenius pair less its mean on the other, over `2√5`
(`mass_of_field`). The three colours of the thesis have the shares `−1/(2√5)`, `1/(4√5)`, `1/(4√5)`, and they cancel (`three_cancel`); a proper three-colouring gives none
to any colour exactly when 4 and 7 share a colour and 6 and 8 do (`colouring_no_mass`). The cause is the angle `arctan 2` between the classes' frame and the
chiralities' (`cells_tilted`).

The step at 2 commutes with Frobenius, so it has nothing between that plane and the 13 even waves (`step_no_crossing`). With the weights `x, y, z` on the three colours the
plane has `((x + z)/2 − y)/(2√5)` of the mass term (`share_weigh`) and `x − z` goes out to the even waves (`crossing_weigh`). With these removed exactly the two chiralities
have an equation of their own (`electron_equation`), and the way out and back adds to the mass term a multiple of `(x − z)²` that depends on the energy (`mass_both`). At `−½`,
where the two chiralities meet when all weights are 1, the multiple is `−152525/(4809476 √5)` (`mass_where_hands_meet`). The two parts can cancel (`no_mass_curve`).

The weights can come from the network itself. For any weights on its bonds the part along the mass term is the weight of the bond 7 – 8 less the mean of 4 – 8 and 6 – 7,
over `√5` (`mass_of_bonds`). Ollivier's curvature of the first is `+1/3` and of the others `−1/3` (`curvature_middle`, `curvature_outer`), so one step `h` of the Ricci flow
makes `2h/(3√5)`, half the gap on the 15 classes with the motion (`ricci_mass`, `ricci_gap`); for the walk the slope is `√5/9` (`walk_slope`). It is a mass for a motion that
keeps the old chiralities; the weighted step has a pair of its own, and for those there is none (`mass_is_angle`, `own_hands`). The flow commutes with Frobenius, so it puts
nothing into the steps to the even waves (`flow_mass`, `kept_no_crossing`).

Can the flow turn the chiralities of the motion as well? Not by weights: whatever weights it puts on the bonds between the cells of the face-centred lattice, the massless hop
without Wilson's term keeps the old pair and no other (`weights_keep_hands`), and the mass is a gap on the whole lattice, `H² = H₀² + m²` (`lattice_gap`). What stays put in
is that `γ⁵` is matched to the golden `Z` before the flow and not again after it; a second match would take the mass away.

In one statement (`curvature_gap`): put the network at 167 in every site of a finite lattice, let each make one step `h` of its own Ricci flow, and let the golden plane hop by
Dirac's hop with any weights that are the same both ways. No energy on that plane is nearer to `−½ + h/6` than `2h/(3√5)`, and on four sites round two waves lie exactly that
far (`curvature_gap_reached`). The gap lies at the momentum `(5 + h)/(2√5)` and not at rest.

The gap stays when Wilson's term is there, at every spacing and with links of any `U(n)` on the bonds, if the term has the sign of the mass (`curvature_gap_in_every_field`); with the
other sign one spacing and one strength use it up exactly (`curvature_gap_lost`). In four dimensions the network's own Wilson term, `3 − B`, can be the bare mass of the 24-hop kernel on
the D4 lattice (`oneWilson`). Only the wave that is the same at every place is then massless, and the Ricci flow of the network cannot give it a mass (`light_through_flow`); every other
wave lies strictly between 0 and `6 = 2r`, where the lattice's extra waves begin (`window_through_flow`, `other_zeros`). At rest the time steps are the zeros of `det(1 − tB + 2t²)`
(`rest_is_zeta`). These are two uses of the network and not one model.

At 197, the electron's level in the thesis, one step `h` of the flow is exact as well. The curvatures of the roads there are `−2/3`, `−1/3`, `0` and `1/3` (`curvature_family`), the electron's line moves
(`line_moves`), and its bare mass goes from 5 to a value between `5 + 2h/45 − h²/50` and `5 + 2h/45`, for every `0 < h < 1` (`eVal_spec`, `bare_mass_grows`). At rest its turn in a step of time speeds up at the
rate `1/45` and its shrinking stays `1/√2` (`clock_angle`, `electron_clock_slope`). With a different step at every site the electron has to be carried by the links, or it leaves its line (`electron_leaks`); carried,
it obeys Wilson's operator for one particle with a mass that depends on the site, and the wave that is the same at every place passes with no mass at all (`electron_carried`, `light_straight`).

What sets the step at a site is one action: the cost of the curvature, the relative entropy over `h`, and the energy of the matter there, which in the one operator is linear in the weights of the roads (`own_is_linear`, `shell_is_linear`).
Its only least multiplies every road by `(1 − hκ) e^{−hm}`, with `m` the load of the matter on it (`site_equation`), and the flow stands still at its start exactly when `κ + m` is the same on all roads in use (`site_still`). Light loads no road (`light_no_load`), and any other wave, with its mass taken off, has less energy in the network that it loads (`matter_attracts`). At 197 the electron's wave alternates round one ring of ten places
(`electron_ring`), so in its own field it stays on its line, with the one bare mass that solves `m = 3 + 6/(2 + e^{(9−m)t})` (`own_field`, `joint_mass`, `joint_field`). The strength of the load is not fixed, and nothing couples the networks of neighbouring sites, so this
curvature does not reach beyond the matter.

Neighbouring sites are tied by the same entropy: of the entropy to its old network a site gives the share `K` to the old network of each of its 24 neighbours. The logarithms of the weights then make a step of the heat equation, exactly
(`near_equation`), at rest they solve Poisson's equation (`near_rest`), and for small differences the cost is the gradient term of Tom's chapter 12 (`entropy_is_gradient`). For the electron of 197 the field is two numbers at a site, and the two
can be solved together (`electron_and_space`, `uniform_electron`); around all matter of its kind that thins out there is such a field (`matter_field_exists`). If nothing pulls it back it is `1/r` in empty space (`newton`). If the network's
curvature answers it with a pull back, it has a range (`field_range`), and by computation that is so at 197 and 167. It is no gravity: a wave gets lighter in the field of its own kind (`own_kind_lighter`), the two golden waves make each
other heavier (`golden_heavier`), and light neither makes the field nor feels it. The ways between the cells, which light does feel, have the weight 1 here. With two fields a site can drive a turn round a closed way and with one it cannot (`RH.ThesisDirac`,
`TwoFields.lean`): round a closed way `a db` adds up to the area that the way cuts out in the plane of the two numbers, and the links turn a wave by that area
(`loop_is_area`, `flux_is_area`); if the points `(a, b)` lie on one straight line there is nothing round any way and the phases are not felt (`no_spin_iff`,
`one_number_unseen`); shares at rest drive nothing (`shares_no_push`); and if the curvature answers both numbers with the same pull back, with one load taken off
wherever there is matter, the two numbers are one (`one_load_no_spin`). The ways between the cells are another matter (`RH.ThesisDirac`, `OpenWays.lean`, `WaysField.lean`, `WayPhases.lean`). For a long wave their load is its stress tensor, `v·T·v/6` for a way and its reverse (`load_is_stress`), exactly `v₀² m/6` for
the electron at rest (`rest_load`), and a wave without mass loads them too (`light_loads`). Their weights are a coframe in which every long wave moves (`cone_is_coframe`), with half its divergence where they change (`ways_curved`), and carry all ten
numbers of a metric (`quad_inj`), each with its Poisson equation and room for one constant (`tensor_rest`). Any weights that are the same at all sites have the curvature zero (`flat_no_answer`). It is not Einstein's equation: near a body light is
slowed by `2/3` or `4/3` of the pull on matter, by the way the law is taken (`matter_and_light`), and should be by 2; no positive cost that sets no direction apart gives more than `4/3` (`cost_positive`, `light_share`). Of the phases it is shown that
what hops is kept at every site (`current_kept`) and that the triangles of hops have Maxwell's energy (`triangles_are_maxwell`). Maxwell's equation is what the same action says of the phases, exactly on the lattice and as the spacing goes to zero, with the electron's current as its source (`RH.OneLagrangian.maxwell_of_action`, `maxwell`, join 879). The lengths of the
ways have a curvature that no move of the cells changes to first order (`wayCurv_blind`), with Bianchi's identity at every site (`wayCurv_kept`), and it is Ricci's: `Ric(v, v) − ⅓ R g(v, v)` for every quadratic field (`wayCurv_is_linRicci`). The load
of a way by its length is `T(v, v) − ⅓ tr T` (`load_by_length`, `load_one_mass`); curvature and load are then proportional on all 24 ways exactly if Einstein's weak equation holds (`ways_weak_einstein`), and light is slowed by twice the
pull on matter (`light_twice`). An even change of the metric is only a move of the sites, so no rule that is blind to moves and reads finitely many ways gives gravity a range (`no_pull_back`, `long_waves_free`), as no such rule that is blind to turns of the phase gives light a mass
(`light_long_waves`). In smooth space the 24 ways of every point, with one number for each point and a load that is kept, give Einstein's full equation (`einstein_iff`). The step of the folder does not lead there: its curvature is another one. The rule is that of Regge's calculus on this lattice (`RH.WaysJoins.regge_is_wayCurv`). Of the twelve lengths of a site ten are a metric and are free, and two more are pulled back by 12
(`free_iff_metric`, `left_over_twelve`). The 24 links are the Frobenius maps at 2 (`ways_are_frobenius`), and those two numbers are the character of the field of four elements on which Frobenius is complex conjugation (`heavy_frobenius`). On the
Hurwitz quaternions of every norm Einstein's weak equation is one number along each vector (`einstein_on_star`), and the first departure of such a star from roundness, in the sixth power, is a Frobenius trace of weight 8 (`departure_is_frobenius`). The two shapes of a long gravitational wave run on the lattice at `1 ± c q²` times the speed of light, with `c = |a⁸ + 14 a⁴b⁴ + b⁸| / 12` in the spinor of the direction; that form is the one the 24 symmetries keep in the eighth degree, with the numbers of a modular form of weight 10 (`waves_part`, `speeds_near`, `split_spinor`; `eighth_kept`, `eighth_eigenform`). The proof goes by a law for the strain `E` of the cells, exact for the sum over 29 lengths: where there is no curvature `8 E(Y) + Σ E(Y + z) = 0` over Hurwitz's 24 units (`strain_law`). Hurwitz's units force this form for every condition for waves that they keep and that begins as light does, and for every balanced law of one strain on the cells; the law gives one number (`forced`, `law_forced`). For the law of the quaternions of the odd norm `m` the number is `N(m)`, with `Σ N(m) e^(πi m τ) = H₂H₃H₄/4`, whose square is `16 Δ` (`rung_split`, `rung_theta`, `rung_square`). `N(m)/4` is a Hecke eigenform (`rung_eigenform`), and at all but finitely many primes a trace of Frobenius (`rung_galois`, `split_is_frobenius`, on constantterm/gln's theorems). At every real wave number a wave of the lattice that strains a cell is `e^(−at)` times a turn in space, `a` real and not 0, and has a partner with `−a` (`spins_and_grows`, `grows_and_decays`). On every odd rung whose number `N(m)` is not 0 the law has waves at both speeds (`rung_waves`), and the third rung has a wave wherever the lattice has a gravitational wave (`gravity_on_three`). Light and a load
that is kept give the full equation in smooth space (`einstein_from_light`). The same weak equation holds along the vectors of every shell of `E₈` and of the 196560 of Leech (`einstein_on_e8`, `einstein_on_leech`). Page: `latticegravity.html`.

Readings: that the golden pair is the electron's two chiralities, and that a link turns that plane. Open: which operator is the electron's mass, and what fixes its size.

**The hop is Schrödinger's equation from far away** ([SchrodingerJoin](../../Vendor/Whole/Jan01/SchrodingerJoin/), join 819). A particle that hops between the twelve neighbours of this lattice, in any real potential, follows every smooth solution of Schrödinger's equation in a box within `C t/n²` (`RH.SchrodingerJoin.lattice_follows`), and every packet in all of space with the error `|t| a²/(16 m) ∫ |k|⁴|φ|` (`hop_to_schrodinger`). The electron of Dirac's equation at low speed obeys the same equation with the same mass, up to `C (1 + |t|)/c` (`dirac_to_schrodinger`). `|ψ|²` changes only by what flows in and out (`current`). The mass is the slowness of the hop, and a fast clock that no one sees.

**Every path at once, and what takes the fringes away** ([Interference](../../Vendor/Whole/Jan01/SchrodingerJoin/Interference.lean), [Washes](../../Vendor/Whole/Jan01/SchrodingerJoin/Washes.lean), join 835). The hopping particle's amplitude is the sum over all its paths (`RH.SchrodingerJoin.all_paths`), and its fringes are Schrödinger's (`pattern_follows`). If something else knows the way, the fringes are multiplied by the overlap of its records (`seen`, `no_fringes`). If one looks for a long time they are gone too, in every world, and that mean over time is the tree's snap to whole numbers (`time_reads`, `time_is_snap`). Superposed universes have none as `ħ → 0` (`universes_do_not`).

**Interference on the four rungs** ([FourRungs](../../Vendor/Whole/Jan02/FourRungs/), join 1113). Ways that add and steps that multiply, chances and all, exist only in dimension 1, 2, 4 and 8 (`RH.FourRungs.only_four`, Hurwitz's theorem). The energy of a hop, Wilson's action for every `SU(N)`, the energy of a wave on the network, the points of a curve over `𝔽_p` and the mass of a round of cells are each `‖1 − u‖²`, staying set against a step `u` (`hop_is_left`, `wilson_is_left`, `wave_is_left`, `points_are_left`, `mass_is_left`); where the step has another size than staying they cannot cancel, which is the network's gap (`gap_is_unequal`). The squared mass of two rays of light is the squared wave number of their fringes less the square of their rate (`mass_is_fringes`). The spin-0 and the spin-½ quanta of a Kerr hole are the bright and the dark place of one pattern (`hole_bright_and_dark`).

**A code is a pattern of signs** ([Codes](../../Vendor/Whole/Jan02/FourRungs/Codes.lean), join 1117). At each place the words of a binary code, each with its sign, all agree or cancel, and they agree exactly on the dual code (`RH.FourRungs.bright_or_dark`). A code squeezed to the width `1/s` is its own pattern at the width `s` (`squeezed_code`). The lattice `E₈` is the whole points at which all sixteen signs of Hamming's code agree (`lattice_is_bright`), and `n` is prime exactly if there are `240 (n³ + 1)` of them of squared length `4n` (`hamming_counts_primes`).

**Compression by a prime, and the mass at 24** ([Mass](../../Vendor/Whole/Jan02/FourRungs/Mass.lean), join 1123). Hecke's step at any prime gives the bright pattern of every code of length 8 back, times `1 + p³` (`RH.FourRungs.bright_compress`): it is all light. At length 24 the cusp form `Δ` enters: Leech's shell at `p` is `(65520/691)(1 + p¹¹ − τ(p))` (`leech_at_prime`), which with Deligne's bound is `(65520/691)‖1 − α‖²` for `Δ`'s Frobenius `α` (`leech_is_mass`); a code of length 24 with `r` roots is `r (1 + p¹¹)` of light and `(65520/691 − r)‖1 − α‖²` of mass (`code24_split`).

**The boosts of a prime act on the pattern** ([Boost](../../Vendor/Whole/Jan02/FourRungs/Boost.lean), join 1128). Hecke's `p + 1` matrices, a boost, a shear and a scale of the crystal of light (`hecke_is_boost`), act on the upper half plane as `τ ↦ pτ` and `τ ↦ (τ + j)/p`. Their `p` shears interfere: on the shells `p` divides they add, on the others they cancel (`RH.FourRungs.shears_interfere`). So summed over the theta function of a code of length 8 they give it back times `1 + p³` (`theta_boost`, `boost_link`).

**One action** ([OneAction](../../Vendor/Whole/Jan02/FourRungs/OneAction.lean), join 1135). A future massive displacement of the crystal, a form with `4ac − b² > 0` and `a > 0`, has exactly one root in the upper half plane (`RH.FourRungs.mass_shell`): the upper half plane is the crystal's mass shell. A matrix of positive determinant moves the body and its root together (`one_action`), so the boosts of a prime on the crystal and its matrices on the upper half plane are one action, and Hecke's sum reads the pattern of eight at the roots of the bodies one step back (`hecke_one_action`, `one_action_pattern`).

The electron's spin, read off Dirac's matrices, is the source of the torsion that turns a universe round: [A universe that torsion turns round](#a-universe-that-torsion-turns-round) (`RH.TorsionForms.electron_turns`, join 840).

## The row of bounces near the bang, 2026-12-31

`RH.SpinningTop.einstein_row`. The bounce moves the Kerr holes of the primes (`RH.SpinningTop.bounce_moves_holes`): on the epoch's curve it closes the handles at the primes of `P + Q`, makes every prime of the kept number `P` a handle, and opens nodes at the primes of `P − Q`. At the end of an era (`RH.SpinningTop.era_end_moves_holes`) the denominator changes from `Q` to `P − Q`: the old cusps at the primes of `Q` become nodes, and the primes of `P − Q` become the new cusps. At an odd power of the denominator the Euler factor is `1`, additive reduction (`RH.SpinningTop.epoch_ap_odd`). A cycle of the billiard, a periodic row with a quadratic `u`, carries one binary quadratic form, and the holes it opens at its epochs lie over the primes that form represents (`RH.SpinningTop.cycle_holes`). At `2`, for `P`, `Q` odd, the sum `P + Q` decides: `a₂ = 1` when `32 ∣ P + Q`, `−1` when `16 ∥ P + Q`, `0` otherwise (`RH.SpinningTop.two_odd`); for `Q` even it is `Q`'s power of `2` and `PQ'` mod `8` (`RH.SpinningTop.two_Q_semistable`), and every other case is additive: the prime `2` is now done for every epoch. PARI's root number at `2` is `−a₂` at every multiplicative epoch and `1` at every good one (`RH.SpinningTop.w₂E_mult`, `w₂E_good`), so it is needed only at the additive ones, and there it is a short rule in the `2`-adic valuations and the odd parts mod `8` (`RH.SpinningTop.w₂A`, `w₂R`), proved equal to the table. Between two bounces the closed universe is in an epoch, and an epoch is a sum of three numbers that is zero: its velocities are their products two by two (`null_root`). A bounce reverses the sign of one of them (`flip_is_sign`).
So the whole row of a vacuum Bianchi IX universe, in the limit at the singularity, is one triple of numbers and what whole-number matrices make of it.
Put in order, the row takes the smaller number from the larger, which is Euclid's algorithm (`euc_is_flip`). Each bounce is the flip of a tennis racket, the same racket for the whole row, with the growth rate `2PQ` (`row_is_flips`). Each cuts the largest square off the
rectangle `P × Q`, and the squares fill it: `∑ Qₙ² = P₀ Q₀` (`squares_fill`). The row ends only when `P₀/Q₀` is a fraction, and then through the Schwarzschild epoch (`row_ends_iff`, `ends_at_schwarzschild`).
The one row whose bounces are all alike is the golden one, each slower than the last by `φ²` (`golden_row`).

## What a bounce does to the epoch's curve, 2026-12-31

A bounce is Penrose's half-turn of the epoch and a quadratic twist of its curve: `y² = x(x − 1)(x + u − 1)` is the twist by `−u` of the curve at Penrose's crossover `−1/u` (`RH.SpinningTop.bounce_crossover`, `penrose_j`). On the curve's nodes the bounce closes
those at the primes of `P + Q`, opens those at `P − Q`, and multiplies the signs at the primes of the kept number by `(−1/p)` (`bounce_nodes`). With the classical local root numbers named, the rank parity changes by those signs and a factor at `2` (`bounce_parity`).

## The rank parity of the epoch's own curve, 2026-12-31

In units of `Q` the epoch's curve `y² = x(x − 1)(x + P/Q)` is the Frey curve of `Q² + PQ`, additive at the primes of `Q` (`RH.SpinningTop.epoch_model`, `epoch_cusp`). Inside an era the primes of `Q` drop out, and with the classical local root numbers
named the rank parity changes by `∏_{p∣P}(−1/p) · (−1)^{#p∣P+Q} · ∏_{p∣P−Q}(−(−1/p))` and a factor at `2` (`inside_era_parity`): the bounce flips the parity by counting primes and their classes mod `4`.

## The rank parity along a whole row, 2026-12-31

Every rational row of the closed universe ends at the Schwarzschild epoch, so the rank parity of its first epoch is a product of local factors, one per bounce (`RH.SpinningTop.row_parity`). Along an era of step `Q` the parities form a two-point
correlation of multiplicative functions at the shift `Q` (`era_sequence`); the integer epochs are the Frey curves of `1 + n` (`integer_parity`). The twin Frey curve twisted by `−2` is the epoch at `u = n/2` (`twin_is_epoch`), so the eras of
step `2` read the twin parity `μ(n)μ(n + 2)` (`twin_parity_epoch`).

## Twin primes and the epochs at `u = n/2`, 2026-12-31

The parity input of the twin prime problem, `(1/x) Σ μ(m² − 1) → 0`, holds exactly when the rank signs of the closed universe's epochs at `u = n/2` average to `0` (`RH.SpinningTop.twinParityZ_iff_epochs`, with the classical local root numbers named).
Those epochs are the twin Frey curves twisted by `−2`, and the two rank parities differ by a sign read off `n mod 32` (`twin_twist_parity`).

## A horizon is a viscous fluid (1 January, join 894)

Along the generators of a horizon with surface gravity `κ`, Raychaudhuri's equation is the energy balance of a two-dimensional viscous fluid with the surface density `−θ/8π`, the pressure `κ/8π`, the shear viscosity `η = 1/16π` and the bulk viscosity `ζ = −1/16π`
(`RH.HorizonFluid.horizon_fluid`, Damour's fluid), and no other viscosities make that hold (`viscosities_unique`). With the entropy a quarter of the area `η/s = 1/4π` (`eta_over_s`). Raychaudhuri's equation is the hypothesis. Lean: [HorizonFluid](../../Vendor/Whole/Jan01/HorizonFluid/).

## The holes of a prime are never flat sheets (1 January, join 898)

At fixed mass the second derivative of the free energy of a Myers–Perry hole is one square for each plane of rotation, with the sign of `r² − aᵢ²` (`RH.HoleSheet.form_squares`): a plane becomes unstable when its spin passes the horizon radius. With spins at most the radius the
size is the only unstable direction (`round_one`). So the hole that Frobenius glues at a prime is round in every even dimension from four on (`frobenius_round`). A hole with one spin in six or more dimensions is warm at every spin and flattens without limit as the spin grows
(`one_warm`, `one_flattens`); all of it together is `shtuka_holes_never_flat`. Lean: [HoleSheet](../../Vendor/Whole/Jan01/HoleSheet/).

## One action for the electron, light and curvature, and one number in its law (1 January, joins 882, 916)

**The action.** On the lattice whose sites have 24 ways out, put the electron on the sites, an angle on each way and a change of its length. One sum of three terms is at rest against the sites exactly when Dirac's equation holds in these lengths, against the angles when Maxwell's does with the
electron's current, and against the lengths when on every way the curvature is balanced by what light and the electron press on it (`RH.OneAction.sites_of_whole`, `angles_of_whole`, `lengths_of_whole`). Charge and load are then kept at every site (`charge_kept_in`, `load_kept_in`). For
light alone and long waves the last equation is `Ric − ½R = (3κ/2a) T` (`light_curves`). Put in: the two strengths `a` and `κ`, and how the costs depend on the lengths to first order. The field is weak.

**The number.** A law of gravity in four dimensions that is a form, turns with the frame and reads the curvature has one strength and one number `Λ`. Its closed empty universe has `Λ = 3H²`; an observer there is warm at `T` exactly if `Λ = 12π²T²`; and, with the stress of the field as its source, an `SU(2)`
field at rest holds up a universe at rest exactly if `e² = 64π³ G T²` (`RH.OneThread.one_thread`, `rest_is_heat`). The one action is that law for weak fields, in the lattice's time (`one_action_one_law`), and at `Λ = 0` the quantum lattice follows it as `ħ → 0` (`quantum_follows_law`).
The field is classical. Lean: [OneAction](../../Vendor/Whole/Jan01/OneAction/), [OneThread](../../Vendor/Whole/Jan01/OneThread/).

## The last term of the equation for `α` is a Hecke tower (1 January, joins 947, 949)

In `1/α = 137 + (the steps on the network at 167) + δ` the last term is `δ = (1/240) ∏ₖ Sₖ⁻²` over the 14 cusp modes `k` at 167, where `Sₖ = Σₘ 240^{−m} √2ᵐ χₘ(θₖ)` is the Hecke tower `T_{2^m}` on the mode, each step weighed by `1/240` (`RH.TowerStitch.delta_is_tower`). It is Hecke's identity: the
generating function of the tower inverts Ihara's matrix, to every order and over every commutative ring (`tower_partial`, `tower_series`), and Ihara's determinant is the product of the modes' factors (`det_tower_factor`). The weight is the chance of one of the 240 roots of `E₈`
(`weight_is_root_chance`), and the one coupling with this last term between the values of 2018 and 2022 is the minimum of the free energy (`saddle_is_tower`). Lean: [TowerStitch](../../Vendor/Whole/Jan01/TowerStitch/).

## Which `SU(3)` of `E₈` is the colour (1 January, join 885)

The symmetries of the octonions have the twelve roots of the `G₂` that `E₈` shows, and the six long ones are in the `SU(3)` that holds one unit still (`RH.WhichColour.octonion_roots`). A symmetry of `E₈` exchanges the `SU(3)` of the families with that of colour (`exchange_frame`), so `E₈` alone
does not say which is which. The electric charge does: a symmetry that keeps it, up to sign, takes what has colour to what has colour (`charge_tells`), and none exchanges the two (`no_exchange`). Lean: [WhichColour](../../Vendor/Whole/Jan01/WhichColour/).

## The sunrise diagram and `X₁(6)` (1 January, join 917)

The two-loop sunrise with three equal masses `m` and momentum `p`, `t = p²/m²`, has the graph cubic `(a + b + c)(ab + bc + ca) = t abc`. It maps to `E_t : y² = x³ + (t² − 6t − 3)x² + 16tx`, which is singular exactly at `t = 0, 1, 9`, the Landau points (`RH.Sunrise.singular_iff`). On the shell `t = 1` the
cubic is three lines (`shell_three_lines`). The point `(4t, 4t(t − 1))` has order 6, so `E_t` with it is a point of the moduli of level 6, and Laporta's four-loop curve is birational to the quotient of `E_t` by a 2-isogeny (`sunrise_is_X1_6`, `c4_to_quotient`). Lean: [Sunrise](../../Vendor/Whole/Jan01/Sunrise/).

## Matter falls freely because Einstein's equation holds, and what a star weighs (1 January, join 951)

**Free fall.** Let a smooth stream of matter solve Einstein's equation with a constant `Λ`, in any dimension and any metric. The left side is kept by itself, so the stream is. For dust that says that no grain is lost and each goes along a geodesic (`RH.MatterFalls.dust_falls`, `grain_geodesic`), and for light that it goes along light rays
(`light_goes_straight`). With pressure, `(ρ + P) ∇_u u = −∂P − (u·∂P) u` (`pressure_pushes`). Two kinds of matter that trade energy or momentum have one strength in the equation (`weigh_alike`). The same holds for every law of gravity that is a form, turns with the frame and reads the curvature (`law_falls`).
The matter is a stream with a velocity at each place; that a small body of any make follows a geodesic is not here.

**A star.** For a round fluid at rest Einstein's equations are three equations in the distance `r` (`star_iff`). The mass inside `r` grows by what each shell holds (`mass_grows`), the pressure is held by `P′ = −(ρ + P) ν′` (`balance`; Tolman, Oppenheimer and Volkoff), the mass that the outside feels is `∫ 4πr²ρ` (`star_mass`), and that is
less than the shells weigh in their true thickness (`lighter`). Without pressure nothing round stands still (`no_dust_star`). No law between pressure and density is put in, so no star is built and no largest mass is proved.

**A scalar field.** A field `f(η)` with a cost `V` and a homogeneous universe solve Einstein's equations exactly if the field's speed and its cost are two functions of the universe's size (`carries_iff`). So near each moment where light is drawn together every universe has such a field and cost, for a while and with any `Λ` (`every_universe`),
and the field's own equation follows (`scalar_wave`). That a scalar field fits a universe therefore says nothing about the universe.

The leads are from [emad-ii/physics](https://github.com/emad-ii/physics). Lean: [MatterFalls](../../Vendor/Whole/Jan01/MatterFalls/).

## Light is massless exactly when empty space is neutral (1 January, join 951)

Take the three fields of `SU(2)` with the strength `g`, the one of hypercharge with `g'`, and any number of Higgs pairs filling empty space. The mixture `(0, 0, g'A, gA)` costs `(g g' A)²` times the sum of the squares of the pairs' charges, so it costs nothing exactly if every pair is neutral (`RH.WeakMasses.light_cost`, `light_free_iff`). Then the
cost of the rest is `m_W² (W₁² + W₂²) + m_Z² Z²` with `m_W² = g²v²/4`, `m_Z² = (g² + g'²)v²/4` (`masses`), and no other mixture is free (`only_light`). Where the couplings are one, `sin²θ = 3/8` and `m_W² = ⅝ m_Z²` (`ratio_one_coupling`). Of the ten states of `E₈` that are not matter exactly two are neutral, one in each Higgs pair
(`e8_neutral`). Put in: that empty space is filled and how much, and `g` and `g'`. The costs are those of the classical action.

**The gauge group from a warm state.** Five places for quanta that exclude each other, three of one energy and two of another: at every temperature the turns of determinant one that keep the table of how full they are make up `S(U(3) × U(2))` (`warm_group`), and hypercharge is `6Y = (tr C²/tr C³) C`, `C` the table less its mean (`charge_from_warmth`).

The leads are from [emad-ii/physics](https://github.com/emad-ii/physics). Lean: [WeakMasses](../../Vendor/Whole/Jan01/WeakMasses/).

## Classical theorems first proved in Lean here

Mathlib at the version used here had none of these.

- The first law and Smarr's formula from the Kerr metric (`RH.GravityLaw.Horizon.first_law_of_metric`);
  Christodoulou's irreducible mass and the numbers of the Penrose process (`RH.PenroseProcess.christodoulou`); mode
  stability of the Kerr black hole below extremality for scalar waves at every real frequency other than `0` and `mΩ₊`
  (`RH.GravityLaw.Greybody.hole_noMode_all`); Weyl's law on the modular table
  (`RH.GravityLaw.WeylLaw.table_weyl_law`).
