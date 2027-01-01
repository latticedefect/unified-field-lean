# The picture

One quadratic, one rapidity, one inversion, one table, and the balance that closes each global theorem.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Overview](https://latticedefect.github.io/unified-field-lean/overview.html).

**One quadratic at each prime.** At a prime `q` take `X² − λX + q`. Its two roots are read in several ways, and each
reading is a theorem here: the two Frobenius roots at `q`; the two sides, `q^s` and `q^(1−s)`, of an Euler factor;
twice the two horizons of a rotating black hole of mass `λ/4` and spin `√q/2`; the radii of the small and the large
black hole of anti-de Sitter space at one temperature. The inequality `λ² ≤ 4q` is Ramanujan's bound, Hasse's bound,
"the hole does not have two horizons", "the mode is inside the light cone", "the vacuum energy is not negative" and
"the zero lies on `Re s = ½`", all at once.

**One rapidity.** `η = ½ log q`. The trivial eigenvalue is a boost, `q + 1 = 2√q cosh η`; every other eigenvalue is a
rotation, `2√q cos θ`; the gap is the lag between them. The same `η` is the hole's temperature, the gauge coupling
matched to the prime, the string tension, and the angle at which the two ergosurfaces of the hole meet. On the gauge
side it is the lattice spacing: one plaquette has area `η²/6`, and the continuum is `η → 0`.

The boost and the rotation are one function. For every complex `z`, `e^{kz} Σ_j cosh((k − 2j)z)` is the product of the
cyclotomic polynomials `Φ_d(e^{2z})` over the divisors `d ≠ 1` of `k + 1` (`RH.BoostCyclotomic.cChar_cyclotomic`). At
`z = η` it is the photon's count `1 + q + … + q^k = ∏ Φ_d(q)`, which is never zero (`boostChar_rapidity_cyclotomic`).
At `z = iθ` it is the spin-`k/2` character of a Hecke angle, which vanishes exactly when `e^{2iθ}` is a primitive
`d`-th root of unity for one of those `d` (`su2Char_eq_zero_iff`). Light is that product at `q`, and matter within
Ramanujan's bound is the same product on the unit circle, the only place where it can vanish.

**One inversion.** `u ↦ 1/u` exchanges the two roots. It is the exchange of the two horizons, `s ↦ 1 − s`, the swap of
the two sheets of the universe, the flip of a bit, and, on the modulus of an elliptic curve, the exchange of `A` and
`B` in `A + B = C`. The lattices and codes above are what tensoring and gluing that one bit produce.

**One table.** The modular table `PGL₂(ℤ)\ℍ` is the billiard a universe plays near a singularity. The Hecke waves live
on it, on `Re s = ½`; every hole, glued with a rotation, is a torus whose shape is a point of it.

**The glue.** The holes at the different primes are tied together in a finite set of classes: lattices of one kind, or
supersingular elliptic curves modulo a prime. At each prime there is a step that sends a class to its neighbours. One
state is left alone by every step, the uniform one; it plays the part of the vacuum, and of light. Everything else is
matter, and what counts is how much a step shrinks it. On the supersingular curves that is Ramanujan's bound; between
the two even unimodular lattices of rank 16 it is the gap `691·t(p)`; for a lattice gauge theory it is the mass gap;
and for the zeta function it is that the zeros lie on the line.

**The balance.** Each of the global theorems is closed in the same way. An object is changed at finitely many primes,
the change is measured at every prime and at infinity, and the measurements add up to zero or keep one sign. This is
the product formula. Here its form is a lattice changed at finitely many places, infinity among them, whose total
change of degree is zero.

**Physics comes in by derivation.** Starting from Einstein's vacuum equations, written in Lean: near a singularity the
universe moves as a billiard on the modular table. With a named choice of quantisation its states are the Hecke waves,
all on `Re s = ½`. Between its horizons a Kerr black hole is such a universe. The torus of its two symmetries has
covers of degree `p` that are again solutions, `log p` earlier in time, and summing a wave over them is the Hecke
operator at `p`. The area, the temperature and the first law of the hole are taken from the metric, and the free
energy from the Einstein action.

**The shadow.** Space-time of four dimensions lies in the ten of the lattice `E₈ ⊕ U` at an irrational slope, and for that reason the projection onto it forgets nothing: one ray of light in the four reads all
of the ten, and what is light in the ten has a mass in the four (`RH.LightVortex.the_shadow`). In the shadow of `E₈` the points count the primes: its zeta function is `ζ(s) ζ(s − 3)` (`shadow_zeta`). A prime acts
on the four dimensions as the horizon of a hole does (`curve_kerr`). The same count holds in real time, for the light of `E₈ ⊕ U` by its energy (`shadows_count_primes`). And the lattice is forced: whole, even, self-dual, with one time and
some light, it has ten dimensions or more past two, and in ten it is this one (`forced_shadow`). On it mass costs energy: below any energy there is a least mass
(`least_mass`), because the five shadows of a charge multiply to a whole number. That nature's charges are such a lattice, and our space-time its shadow, is for experiment.

**One engine under two sets of proofs.** OpenAI's proofs (the extended Riemann hypothesis, abc, Beal, the rank
statement) and Levent Alpöge's were written independently. Alpöge's are the extended Riemann hypothesis, Artin's
conjecture and abc over number fields, ported here, and the rest of his forty-one statements, among them effective
Mordell and Zilber–Pink, read in the edition published with Andrew Sutherland's report. Read side by side, the two
sets run on the same new object: a price on tensors placed at points of the plane. It adds under tensor product, never
rises under a local operation, scales with the positions, and obeys a product formula over all primes and infinity. In
Lean so far: the two prices charge the same width and the same cost for a shared tensor
(`RH.PictureJoins.width_eq_w844658`, `w830936_shared_eq_label_cost`). Every cold price of OpenAI's gives a flat price
of Alpöge's (`RH.PictureJoins.toFlat`). The way back, and one statement for the two product formulas, are open.

The full account is [dag/plans/2026-12-25_big_picture.md](../../dag/plans/2026-12-25_big_picture.md): its first
section is the picture on one page, and its part 10 goes body by body through what was read in the Lean source, with
the theorem names, what each proves and what each leaves open.