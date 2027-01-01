# OpenAI's release of 31 December 2026 beside our tree: the list

Tom, 2026-12-31: "I asked you to mine the recent release and paper", "for anything potentially useful", "we have bits of all of them already in the lean".

Source: `openai/math` at `a2bbc6fd79ca`, families 388 to 391, 55 papers. **Read:** abstract and opening of every paper; more of the semiclassical paper, collapse I, III and VI, tensor-curve I, II and IV, and most of the tensor-curve guide. **Not read:** the proofs. Nothing below is quoted as proved here unless it has a Lean name.

Marks: **[done]** in Lean here · **[have]** ours says it, or more · **[join]** both halves exist, the join does not · **[new]** not found here by a search by object, `.lake/ym_gap` included · **[guess]** a reading, not a statement of theirs · **[leave]** true, no use seen here.
"Not found" is the result of a search on 2026-12-31, not a proof of absence.

## A. The ones to do first

1. **[done 2026-12-31: `Vendor/Whole/Dec31/PrimePlaquette/`, `RH.PrimePlaquette`, join 692] A prime is a plaquette of SU(2), with its own weight.** Theirs (curve III, Theorem 1.2 and the guide): at a finite prime the symmetry of a point is the local Weil group times `SU(2)`, and the `j`-th return averages `u ∈ SU(2)` against `1/det(1 − r u)`, `r = q^(−j/2)`, which gives `r^k/(k + 1)` on spin `k/2`.
   - Proved: that average (`returnLaw_ratio`); the weight `(1 − r²)/det(1 − r u)²` glues exactly, so returns are area with tension `½log q` (`returns_are_area`, `exact_tension`); the network's angle law is the even half of the prime's (`network_is_even_half`).
   - Corrected: this item first said that the prime's own weight glues exactly. It pays `log(k + 1)` more for each plaquette (`return_tension`).
   - Two dimensions only. It does not touch the gap in four.
2. **[done in part 2026-12-31: `Vendor/Whole/Dec31/RipplesLight/`, `RH.RipplesLight`, join 699] Ripples are light.** Theirs (collapse III, Theorem A and §1.2): fast vacuum waves act on the average as a gas of massless particles; the missing curvature reappears as the mean square of the shear.
   - Ours: `rootIIJoint` has states with more energy than the metric's waves, and then only the equations for `P`, `P'` hold; `rootIIVacuum` forbids the excess ("no ripples", `FollowsVacuum`, `RH.GravityLaw.EinsteinLimit.VacOne`).
   - To prove: with the excess allowed, the metric that the states follow solves Einstein's equations with two streams of null dust round the circle, whose energy and momentum are the excess. That would close the space between the two theorems: every state of bounded energy follows a solution, of the vacuum or of light. Classical half first: Gowdy with null dust, next to `gowdy_isVacuum_iff`.
   - Proved, no hypothesis: what states of bounded energy follow is exactly Einstein's equations with streams of light (`rootII_light`), and the light has the momentum the waves lack.
   - Left: that its energy is the energy of the ripples. As written above this looks false for ripples as short as the lattice spacing, which do not move at the speed of light; to state for ripples long against the spacing.
3. **[done 2026-12-31: `Vendor/Whole/Dec31/UniverseMix/`, `RH.UniverseMix`, join 696] Superpositions of universes.** Theirs (Newtonian V, Theorem 1.1): the limit starts from any probability of classical states, and pure states reach every one of them, by superposing with the square roots of the weights.
   - Proved, no hypothesis: different universes become orthogonal as `ħ → 0` (`orthogonal`); a superposition is a mixture with weights `|a_i|²` (`superposition`) and follows no single metric (`not_one_universe`); on Root II's lattices every finite probability is followed (`rootII_mix`).
   - The converse for finite mixtures (join 710, `RH.GravityLaw.MixConverse`): every metric of positive weight is a solution by itself.
   - Left: whether every limit of states of bounded energy is a mixture of metrics at all.
4. **[join] In the band, or exactly the vacuum.** Theirs (curve XXI, Theorem 1.1): for a representation weakly contained in automorphic `L²`, either it is tempered at every spherical prime or `q_v` is exactly an eigenvalue of the adjoint parameter at every one. One prime decides all.
   - Ours: `RH.PastExtremal.Step.Root` and `vacuum_two_horizons`: every state above the vacuum has no two horizons, and the vacuum's hole is `q + 1`. In rank 2 the adjoint eigenvalue is the ratio of the two roots, so "`q` is an eigenvalue" says that the two horizons are in the ratio `q`: the vacuum's hole.
   - To write: the rank-2 algebra as a lemma (adjoint eigenvalue `q` iff hole `± (q + 1)` at unit determinant), and their theorem named. Nothing of the kind is known for the lattice; that there is no state in between is what a gap would say there.
5. **[new, small] Breakdown at one viscosity is breakdown at all.** Theirs (Navier–Stokes V, (1.2)): a change of amplitude is a change of viscosity.
   - Ours: `RH.FiveProved.AlpogeBuckmaster` has one `ν`. If `u` solves at `ν`, then `a u(at, x)` solves at `aν`. So `AlpogeBuckmaster` alone gives every `ν > 0`, and `RH.FluidBreakdown.breakdown_every_viscosity` needs no second source.

## B. Short joins

6. **[join] How sharp an energy can be.** Theirs (Newtonian V, Theorem 9.4): if the lifetimes lie in an interval of length `L`, the spread of the energy is at least `πħ/L` in the limit, and the constant is attained. So spread times time is at least `πħ = h/2`. Ours: Tom's flip is `h/π = 2ħ` (`StiffLattice`, light's two hands); `RH.MeasurementFrobenius.anticomm_uncertainty`. The two constants differ by the factor `π/2`: two different questions, so a comparison and not an identity. The inequality itself (first Dirichlet eigenvalue of an interval) is short in Lean.
7. **[join] The exact wave that gravitates.** Theirs (collapse III, (1.4)): `−2du dv + R₊²dx² + R₋²dy²`, `R± = a e^{±sin(Nu)/N}`, is vacuum exactly when `a'' + cos²(Nu) a = 0`; as `N → ∞`, `a → cos(u/√2)` and the limit has Ricci curvature 1. An exact example of item 2, and the first step of it. Ours: `gowdy_isVacuum_iff`, `wavy_isVacuum`.
8. **[join] When a horizon is late.** Theirs (collapse VI): near the second threshold the last signal is delayed by `(1/κ) log(1/(C − b))`, `κ` the surface gravity of the final Kerr hole. Ours: `RH.GravityLaw.KerrGeodesic.tortoise_is_time`, the surface gravity `kp M a`, the boost at the horizon. To prove on exact Kerr: a light ray that starts at distance `ε` outside the horizon leaves at time `(1/2κ)·log(1/ε)` or its double, whichever the coordinate gives; the constant is to be computed, not copied.
9. **[new, small] Why multiplicities are whole numbers.** Theirs (curve I and II): a multiplicity `3/2` would give the rank `(3/2)(1/2)(−1/2) < 0` on three copies. As a lemma: `m ≥ 0` real with `m(m − 1)⋯(m − k + 1) ≥ 0` for every `k` is a natural number. Usable wherever a dimension is known only as a trace.
10. **[join] The square and its counts.** Theirs (curve IV, (1.5)): on `n` copies the cyclic count is `μⁿ + νⁿ − Tr Aⁿ`. Ours: `#E(𝔽_{qⁿ}) = 1 + qⁿ − (αⁿ + βⁿ)` (`RH.FrobeniusCount`), and the trace formula of the line (`RH.MeetIntegers.flow_trace`). Same shape, with `A` an average over a short time. Theirs says a time interval as short as you like already fixes all the zeros.
11. **[join] A leg with a date.** Theirs (curve VII.A, §1.1): in rank two, a step made at time `s` and undone at time `t` has degree `e^t − e^s`; round a full turn, `p − 1`. Ours: a leg is one turn of length `log p` (`RH.MeetIntegers.leg_is_one_turn`), and the network's mass is `(p − 1)/12` (`RH.RootTriangle.mass_is_zeta`). **[guess]** that the two `p − 1` are one. Aim: shtukas.
12. **[join] The profile that turns as it shrinks.** Theirs (Navier–Stokes V): `W(s + D) = R·W(s)`. Ours: `TurnedPeriod` in `RH.HiggsTorus`, read from Alpöge and Buckmaster. The collapse papers have the same with no turn (an "echo", `E*g = e^(−2L) g`). Three uses of one definition: the fluid, collapse, and the scaling flow's loops (`RH.MeetIntegers.closed_iff`), where the period is `log p`.

## C. For BSD

13. **[new] A point shared among the zeros.** Theirs (curve XVIII, Theorem 1.1): move the Euler factors a little and a zero of order `r` splits; each rational point splits into `r` orthogonal parts, one on each branch, whose squared lengths add to twice its height. Ours: `weakBSD_rat`, `order_curveL_eq_finrank`, the height pairing in `RH.StrongBSD`. Provable here now: the linear algebra (a real skew operator with simple eigenvalues splits the height).
14. **[new] The leading coefficient is a determinant.** Theirs (curve XV, (1.1)): up to powers of `2π`, `L^(r)(A, 1)/r!` is the regularised determinant of the flow off its kernel. Ours: `RH.StrongBSD.StrongBSD` has the coefficient as arithmetic; no determinant of this kind found in the tree.
15. **[new] Selmer and the centre.** Bloch–Kato in weight −1 (`ComparatorChallenges/BlochKato.lean`): for an elliptic curve it is `weakBSD` with Ш finite. What it adds is every symmetric power. To name when something asks for it.

## D. Comparisons, not joins

16. **The two limits do not commute.** Theirs (Newtonian V; in Lean, `NewtonianSemiclassicalEscape`): `ħ → 0` and then a large detector gives the chance of survival; the other order gives 1; they differ exactly from six bodies on. Ours: Root II with the points to infinity first at fixed `ħ` (`RootII`, `RootIIRen`, open) against `ħ → 0` with the points (`rootIIJoint`, proved). A warning that the open forms may be a different question and not a harder one. It proves nothing about them.
17. **What leaves the region.** Theirs: what explodes goes to one point at infinity and does not come back; only what reaches a collision is unaccounted for. Ours: `InTable`, metrics whose points stay in one copy of the table; those that touch the walls are open. **[guess]** the walls are our collisions, and the part of the statement before the first touch can be had for every metric.
18. **SU(2), not SO(3).** Theirs (curve X.A): no factor of the kernel loses its centre, so the spin-½ representation is always there. Ours: waves in `SU(2)` (`RH.GLnGalois.wave_langlands`).
19. **The same curve.** Their Hilbert space, constantterm/gln's flow (`PointsFlow`), our Schwarzschild epoch and the node at 7 are all on `y² = x³ − x`. Already noted in joins 676 and 682.

## E. Done tonight

Joins 676 (censorship), 680 (six bodies), 681 (Navier–Stokes at every viscosity), 682 (Hecke characters), 690 (Hasse–Weil).

## F. Leave

Halting probabilities in gravity (Newtonian IV); symplectic maps by three bodies and steering by tides (II, III); the preparation and feedback of vortex layers (Navier–Stokes I to III); many futures of one past (collapse I, §7) until item 5 of the emad list is wanted; Abel–Jacobi images and higher cycles (XVI to XVI.D); Fontaine–Mazur (XVII); transfer and multiplicities for other groups (XIX, XXII to XXIV, XXVI.A); one quartic that counts all zeros (XX); integral and `p`-adic packets, eigenvarieties, Shimura towers (XXV to XXVIII); periods and the choice of curve (XXIX).
