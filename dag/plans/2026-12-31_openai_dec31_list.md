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
   - Left: that its energy is the energy of the ripples of the states. **Corrected (Tom: "the geometry might force it"):** this item said that the guess looks false for ripples as short as the lattice spacing. For the energy round the whole circle that was wrong: kinetic and potential energy are equal in the mean and every frequency falls as `e^(−τ)`, so the energy falls as that of light for ripples of every length. What short ripples do not do is carry their energy round the circle at the speed of light.
3. **[done 2026-12-31: `Vendor/Whole/Dec31/UniverseMix/`, `RH.UniverseMix`, join 696] Superpositions of universes.** Theirs (Newtonian V, Theorem 1.1): the limit starts from any probability of classical states, and pure states reach every one of them, by superposing with the square roots of the weights.
   - Proved, no hypothesis: different universes become orthogonal as `ħ → 0` (`orthogonal`); a superposition is a mixture with weights `|a_i|²` (`superposition`) and follows no single metric (`not_one_universe`); on Root II's lattices every finite probability is followed (`rootII_mix`).
   - The converse for finite mixtures (join 710, `RH.GravityLaw.MixConverse`): every metric of positive weight is a solution by itself.
   - Left: whether every limit of states of bounded energy is a mixture of metrics at all.
4. **[done 2026-12-31: `Vendor/Whole/Dec31/OnePrimeDecides/`, `RH.OnePrimeDecides`, join 742] In the band, or exactly the vacuum.** Theirs (curve XXI, Theorem 1.1): for a representation weakly contained in automorphic `L²`, either it is tempered at every spherical prime or `q_v` is exactly an eigenvalue of the adjoint parameter at every one. One prime decides all.
   - Ours: `RH.PastExtremal.Step.Root` and `vacuum_two_horizons`: every state above the vacuum has no two horizons, and the vacuum's hole is `q + 1`. In rank 2 the adjoint eigenvalue is the ratio of the two roots, so "`q` is an eigenvalue" says that the two horizons are in the ratio `q`: the vacuum's hole.
   - To write: the rank-2 algebra as a lemma (adjoint eigenvalue `q` iff hole `± (q + 1)` at unit determinant), and their theorem named. Nothing of the kind is known for the lattice; that there is no state in between is what a gap would say there.
   - Proved for our networks, not for their groups: one prime decides, because the weighted sum does.
5. **[done 2026-12-31: `Vendor/Whole/Dec31/FluidBreakdown/`, `RH.FluidBreakdown`, join 681] Breakdown at one viscosity is breakdown at all.** Theirs (Navier–Stokes V, (1.2)): a change of amplitude is a change of viscosity.
   - Ours: `RH.FiveProved.AlpogeBuckmaster` has one `ν`. If `u` solves at `ν`, then `a u(at, x)` solves at `aν`. So `AlpogeBuckmaster` alone gives every `ν > 0`, and `RH.FluidBreakdown.breakdown_every_viscosity` needs no second source.
   - Nothing to do: `breakdown_every_viscosity` has every `ν > 0` from OpenAI's theorem.

## B. Short joins

6. **[done 2026-12-31: `Vendor/Whole/Dec31/EnergyTime/`, `RH.EnergyTime`, join 744] How sharp an energy can be.** Theirs (Newtonian V, Theorem 9.4): if the lifetimes lie in an interval of length `L`, the spread of the energy is at least `πħ/L` in the limit, and the constant is attained. So spread times time is at least `πħ = h/2`. Ours: Tom's flip is `h/π = 2ħ` (`StiffLattice`, light's two hands); `RH.MeasurementFrobenius.anticomm_uncertainty`. The two constants differ by the factor `π/2`: two different questions, so a comparison and not an identity. The inequality itself (first Dirichlet eigenvalue of an interval) is short in Lean.
   - The inequality and its equality case. Their limit is not in it.
7. **[done 2026-12-31: `Vendor/Whole/Dec31/ExactRipple/`, `RH.ExactRipple`, join 728] The exact wave that gravitates.** Theirs (collapse III, (1.4)): `−2du dv + R₊²dx² + R₋²dy²`, `R± = a e^{±sin(Nu)/N}`, is vacuum exactly when `a'' + cos²(Nu) a = 0`; as `N → ∞`, `a → cos(u/√2)` and the limit has Ricci curvature 1. An exact example of item 2, and the first step of it. Ours: `gowdy_isVacuum_iff`, `wavy_isVacuum`.
8. **[done 2026-12-31: `Vendor/Whole/Dec31/LateHorizon/`, `RH.LateHorizon`, join 741] When a horizon is late.** Theirs (collapse VI): near the second threshold the last signal is delayed by `(1/κ) log(1/(C − b))`, `κ` the surface gravity of the final Kerr hole. Ours: `RH.GravityLaw.KerrGeodesic.tortoise_is_time`, the surface gravity `kp M a`, the boost at the horizon. To prove on exact Kerr: a light ray that starts at distance `ε` outside the horizon leaves at time `(1/2κ)·log(1/ε)` or its double, whichever the coordinate gives; the constant is to be computed, not copied.
   - The constant is `1/κ` for a falling body and `1/(2κ)` from a fixed time. More than asked: the turning, and the mass and spin read back.
9. **[done 2026-12-31: `Vendor/Whole/Dec31/WholeCounts/`, `RH.WholeCounts`, join 745] Why multiplicities are whole numbers.** Theirs (curve I and II): a multiplicity `3/2` would give the rank `(3/2)(1/2)(−1/2) < 0` on three copies. As a lemma: `m ≥ 0` real with `m(m − 1)⋯(m − k + 1) ≥ 0` for every `k` is a natural number. Usable wherever a dimension is known only as a trace.
   - And `φ` is not one: three copies have rank `−φ⁻²/6`.
10. **[done 2026-12-31: `Vendor/Whole/Dec31/ShortCounts/`, `RH.ShortCounts`, join 749] The square and its counts.** Theirs (curve IV, (1.5)): on `n` copies the cyclic count is `μⁿ + νⁿ − Tr Aⁿ`. Ours: `#E(𝔽_{qⁿ}) = 1 + qⁿ − (αⁿ + βⁿ)` (`RH.FrobeniusCount`), and the trace formula of the line (`RH.MeetIntegers.flow_trace`). Same shape, with `A` an average over a short time. Theirs says a time interval as short as you like already fixes all the zeros.
   - For `ζ` on the line: the counts of one short step give every `Â(ρ)` with its multiplicity (`short_counts`). Not where the zeros are: that needs `Â` one to one on the line.
11. **[done 2026-12-31: `Vendor/Whole/Dec31/DatedLeg/`, `RH.DatedLeg`, join 743] A leg with a date.** Theirs (curve VII.A, §1.1): in rank two, a step made at time `s` and undone at time `t` has degree `e^t − e^s`; round a full turn, `p − 1`. Ours: a leg is one turn of length `log p` (`RH.MeetIntegers.leg_is_one_turn`), and the network's mass is `(p − 1)/12` (`RH.RootTriangle.mass_is_zeta`). **[guess]** that the two `p − 1` are one. Aim: shtukas.
   - The guess holds, with its reason: Frobenius multiplies a degree by `p`, and the Hasse invariant is that step.
12. **[done 2027-01-01: `Vendor/Whole/Jan01/EchoRay/`, `RH.EchoRay`, join 768] The profile that turns as it shrinks.** Theirs (Navier–Stokes V): `W(s + D) = R·W(s)`. Ours: `TurnedPeriod` in `RH.HiggsTorus`, read from Alpöge and Buckmaster. The collapse papers have the same with no turn (an "echo", `E*g = e^(−2L) g`). Three uses of one definition: the fluid, collapse, and the scaling flow's loops (`RH.MeetIntegers.closed_iff`), where the period is `log p`.
   - The echo's consequences proved: finite length, curvature `d^(−b)` times a periodic function with `b = 4/(2 − κ)`, both signs unbounded. Not the existence of the metric.

## B2. Global Langlands (missed in the first pass; Tom: "didn't they release global langlands as well")

20. **[have in part, join] One group for every number field.** Theirs (curve VIII; in Lean `ComparatorChallenges/GlobalLanglandsGroup.lean`, `globalLanglandsGroup`, solution in their tree, not built here): for every number field one group `ℝ × K`, `K` compact, whose irreducible unitary representations of dimension `n` are the cuspidal representations of `GL_n`, one to one, with inertia and Frobenius right at the unramified places.
   - Ours: `RH.GLnGalois.LanglandsGroup`, named from constantterm/gln on 29 December, and `wave_langlands`: each wave of the billiard is a two-dimensional representation of one group. A second source for the same object, not a new one.
   - Theirs is more in one place: the group is a product `ℝ × K`. The `ℝ` is the clock on which Frobenius at `q` is `−log q`.
21. **[corrected: have, and done] Functoriality for `GL_n`.** `LanglandsFunctoriality.lean`, `langlandsFunctoriality`: cuspidal representations and any continuous homomorphism of their dual groups give a sum of cuspidal representations with the image parameters. **This list said that it was not in our tree; that was wrong:** `RH.GLnGalois.Functoriality` and `waves_lift` (`Dec31/GLnLanglands`, from constantterm/gln) were there. New: `RH.WavePowers.wave_powers` (join 729): every symmetric power of a wave is one cusp form.
22. **[have in part] Galois representations and cusps, one to one.** `GaloisReciprocity.lean`, `galoisReciprocity`: irreducible geometric `p`-adic representations of every number field against algebraic cusps, with Hodge–Tate weights and signs. Ours has this in part, from constantterm/gln: `RH.GLnGalois.Reciprocity` and `reciprocity` (Galois systems of weight `k` and cusp forms), and `curve_automorphic`, `curve_symPow_automorphic` (`Dec31/GLnLanglands`): every elliptic curve over a number field is modular, with its symmetric powers. Theirs adds the Hodge–Tate weights, the signs and the places above `p`.

**Paper VIII read** (31 December: the introduction, the local part, the converse, functoriality, Artin, the geometric correspondence; not the estimates of §§7 to 9 in detail, and not the papers on the curve that it rests on). What to take from it:
   - **The group.** `Z_F = ℝ × K_F`. The `ℝ` is time; the first return of a place `v` is at time `log q_v`, with a compact part `h_v`. At a finite place the local group is the Weil group times `SU(2)`; at infinity the Weil group alone.
   - **How existence is forced.** From local data alone make two sums over the same lattice, one over rows and one over columns. Their lengths agree outside the cusp forms that a pole detects (Theorem 10.1). At small determinant one is rapidly small and the other is not (Theorem 11.1). So a cusp form is there. Nobody puts it in, and the root numbers need not be known.
   - **What the two sums differ by.** `a − b = (e^(−x/2) φ̂(0) − e^(x/2) φ(0)) f` (Theorem 13.1): each sum leaves out the origin, and the cusp form is exactly what the two missing origins are worth. It is Poisson summation. **[guess]** that this is the same use of Poisson summation as in our `flow_trace`.
   - **Zeros as multiplicities.** At the frequency `t` the cusp form of `P` paired with `P` occurs as often as the order of the zero at `½ + it` (Corollary 14.1).
   - **A limit they state.** Two choices of curve give the same classes of each motion; that one conjugation does it for a whole local group is a separate question (Example 17.4), taken up in paper X.
   - All three Lean statements have a solution file in their tree. Not built here.

## B3. The series read in full (1 January; Tom: "you barely touched its global langlands")

Four readers, one per cluster (I–III, VII, X, X.A and the guide; V, VI, IX, XI–XIV, XVII; XV–XVI.D, XVIII, XXIX; XIX, XX, XXII–XXVIII), each searching the tree by object first. Done: joins 799 (`HeckeLegs`), 800 (`KummerPhoton`), 801 (`EpochTwist`), 802 (`BoundaryPoisson`). Found and left for later: their `BlochKato.lean`, `GrandRiemannHypothesis.lean` and `GlobalLanglandsGroup.lean` as named statements (Rankin–Selberg on the line for `ψ ⊗ ψ`, Ramanujan over every number field), Lerch's formula (item 14 and `L′(χ₅, 0) = log φ`), the rank of `E₂₁` in the port's idiom, the `E6` split of `E8`, XXII's `F₃² ⋊ Q₈`, the centralizers of IX Example 12.5, Deligne–Drinfeld's words against the `E_n` tail (a guess). Found in the tree: the FLT file's `eisensteinScattering_one_half` is the value assigned at the poles, not the limit (`−1`, now beside it).

## B4. The named statements and the open items filled (1 January)

OpenAI's accepted Langlands statements, named word for word: Bloch–Kato, weight–monodromy, unramified Fontaine–Mazur, Galois reciprocity (join 828); the grand Riemann hypothesis, the global Langlands group, generalized Ramanujan, functoriality, strong Artin (join 829); Deligne–Drinfeld (join 832). Hasse–Weil and the Hecke Riemann hypothesis were already in (`Dec31/VarietyZeros`, `Dec31/HeckeLine`). Lerch's formula (item 14): the value at 0 and the even half, `L′(χ₅, 0) = log φ` (join 830); the odd half is open (`OddLerch`). The `E6` split and `F₃² ⋊ Q₈` (join 831); the commutant and Zagier's count (join 832). **The main open item:** the bridge from OpenAI's cusps to constantterm/gln's, which would give `RamanujanPetersson` and Selberg's ¼ for congruence subgroups from the named generalized Ramanujan.

## C. For BSD

13. **[new] A point shared among the zeros.** Theirs (curve XVIII, Theorem 1.1): move the Euler factors a little and a zero of order `r` splits; each rational point splits into `r` orthogonal parts, one on each branch, whose squared lengths add to twice its height. Ours: `weakBSD_rat`, `order_curveL_eq_finrank`, the height pairing in `RH.StrongBSD`. Provable here now: the linear algebra (a real skew operator with simple eigenvalues splits the height).
   - Looked at 2026-12-31: what is provable here without their deformed Euler products is the linear algebra (a skew operator with simple eigenvalues splits a height), which says nothing new. Left.
14. **[new] The leading coefficient is a determinant.** Theirs (curve XV, (1.1)): up to powers of `2π`, `L^(r)(A, 1)/r!` is the regularised determinant of the flow off its kernel. Ours: `RH.StrongBSD.StrongBSD` has the coefficient as arithmetic; no determinant of this kind found in the tree.
   - Looked at 2026-12-31: the first step for `ζ` alone is Lerch's formula `∂_w ζ(0, a) = log Γ(a) − ½ log 2π`, which Mathlib does not have; their identification with the BSD term also uses their numerical BSD. Left for now.
15. **[new] Selmer and the centre.** Bloch–Kato in weight −1 (`ComparatorChallenges/BlochKato.lean`): for an elliptic curve it is `weakBSD` with Ш finite. What it adds is every symmetric power. To name when something asks for it.

## D. Comparisons, not joins

16. **The two limits do not commute.** Theirs (Newtonian V; in Lean, `NewtonianSemiclassicalEscape`): `ħ → 0` and then a large detector gives the chance of survival; the other order gives 1; they differ exactly from six bodies on. Ours: Root II with the points to infinity first at fixed `ħ` (`RootII`, `RootIIRen`, open) against `ħ → 0` with the points (`rootIIJoint`, proved). A warning that the open forms may be a different question and not a harder one. It proves nothing about them.
17. **What leaves the region.** Theirs: what explodes goes to one point at infinity and does not come back; only what reaches a collision is unaccounted for. Ours: `InTable`, metrics whose points stay in one copy of the table; those that touch the walls are open. **[guess]** the walls are our collisions, and the part of the statement before the first touch can be had for every metric.
18. **SU(2), not SO(3).** Theirs (curve X.A): no factor of the kernel loses its centre, so the spin-½ representation is always there. Ours: waves in `SU(2)` (`RH.GLnGalois.wave_langlands`).
19. **The same curve.** Their Hilbert space, constantterm/gln's flow (`PointsFlow`), our Schwarzschild epoch and the node at 7 are all on `y² = x³ − x`. Already noted in joins 676 and 682.

## E. Done tonight

Joins 676 (censorship), 680 (six bodies), 681 (Navier–Stokes at every viscosity), 682 (Hecke characters), 690 (Hasse–Weil).

## F. Leave

**Changed 2027-01-01:** the Newtonian family is mined in `dag/plans/2027-01-01_six_bodies_mining.md` (join 846): the closest pair pays, any floor stops it, and two to five bodies are proved here.

Halting probabilities in gravity (Newtonian IV); symplectic maps by three bodies and steering by tides (II, III); the preparation and feedback of vortex layers (Navier–Stokes I to III); many futures of one past (collapse I, §7) until item 5 of the emad list is wanted; Abel–Jacobi images and higher cycles (XVI to XVI.D); Fontaine–Mazur (XVII); transfer and multiplicities for other groups (XIX, XXII to XXIV, XXVI.A); one quartic that counts all zeros (XX); integral and `p`-adic packets, eigenvarieties, Shimura towers (XXV to XXVIII); periods and the choice of curve (XXIX).
