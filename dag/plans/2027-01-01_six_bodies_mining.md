# Six bodies to infinity in less than a second: what was mined, and what is left

Tom, 2027-01-01: "mine this: Holy fucking shit. OpenAI claims its AI has mathematically demonstrated that six objects interacting solely through Newtonian gravity can travel infinitely far in less than a second", then "wire it all up and prove it".

**Source.** `openai/math` at `a2bbc6fd79ca`, family 391, "Newtonian explosions, computation and the semiclassical limit", five papers of 29 December 2026, 894 pages. The theorem was already joined on 31 December (join 680, `RH.SixBodies`).
**Read.** Paper I: §§1 to 3, 5, 13.4, 13.7, 14 to 14.6, and every statement. Papers II to V: the introductions and every statement. **Not read:** the proofs of II, III, most of IV and V, and §§4, 6 to 12 and 15 to 29 of I. Lean: the statement files, and the top of the proof.

Marks: **[done]** in Lean here · **[join]** both halves exist, the join does not · **[new]** not found here · **[guess]** a reading · **[leave]** no use seen.

## A. Done (join 846, `Vendor/Whole/Jan01/ShrinkingPair/`)

1. **[done] "Less than a second" is a similarity.** `(x, v, t) → (a²x, v/a, a³t)`: one flight to infinity gives one in every time (`any_lifetime`). The content is that the time is finite.
2. **[done] The closest pair pays.** Energy is conserved; in every flight the closest pair closes to zero and the greatest speed is unbounded (`pair_closes`, `speeds_diverge`), faster than every power below `(T − t)²` (`pair_closes_fast`). A collision closes as `(T − t)^(2/3)` and is too slow (`free_fall_is_too_slow`).
3. **[done] Any floor stops it.** A least distance (`floor_stops_it`); a horizon (`horizon_stops_it`), where the well is at most `(N − 1)M/8` deep, and for two bodies below what Penrose's process can take (`two_bodies_below_penrose`); Planck's constant, which puts the bottom of the well at `−g²/2ħ²` (`quantum_floor`).
4. **[done] It leaves Newton's law first.** Before the end some pair is inside its own horizon and some body is faster than light (`leaves_newton`).
5. **[done] Painlevé and von Zeipel.** Every motion lasts for ever, or ends in a collision, or flies off to infinity (`every_start`); a singularity that is not a collision is a flight to infinity (`no_limit_iff`, `bs1B_iff`). A proof by convexity, not theirs.
6. **[done] Two to five bodies, proved here.** OpenAI's Part II, 140 modules, compiled on our pin: `almost_every_motion_lasts`, `almost_every_motion_has_velocities`. Coley's BS1 (A) is true up to five bodies with no hypothesis (`bs1A_through_five`).
7. **[done] Why four, five, six.** One exponent, `3k − f = d(2N − 10 − d) + 4`: `1` for six bodies in space, `0` for five in the plane, `−5` for five in space (`margin`, `explosive_iff`, `outrun_iff`), and its sign decides (`count_decides_escape`).
8. **[done] The quantum theorems, proved here.** `semiclassical_escape`, `six_entangle`, with `orders_agree_iff_five`, `share_lost`, `no_product_again`.

8b. **[done] The force is the tree's own.** `einstein_gives_the_pull`, `others_vacuum`, `pull_is_gradient` (from `Dec24/GravityLaw/Linearised/Newton.lean`), `kepler_third`, `kepler_four_nine` (thesis chapter 4's `4³ = 8²`, `9³ = 27²`).
8c. **[done] The vacuum's push.** `kepler_exact`, `rest_iff`, `light_circles`, `balance_in_the_open` in the exact hole with `Λ`; `kepler_push`, `push_needs_the_pair` for the bodies (`VacuumPush.lean`).
8d. **[done] The chance to last is a halting probability.** OpenAI's last module of Paper IV, compiled with no repair (`Halting.gaussian_halting_probability`). Joined to Mathlib's halting problem: the chance is not computable and not a fraction, and for two or more bodies it is computable exactly up to five (`survival_not_computable`, `survival_irrational`, `computable_iff_five`). With positive chance the time of the flight cannot be worked out even from the exact start (`end_not_computable_from_start`).
8e. **[done] A speed limit ends the flight.** `LightLimit.lean`: special relativity's velocity from momentum, no force gets anybody to infinity in a finite time (`no_force_gets_to_infinity`), and with Newton's force the flight exists exactly when there is no limit (`flight_iff_no_limit`).
8f. **[done] The waves of the flight.** `FlightWaves.lean`, with join 870: no first-order wave for any number of bodies (`first_silent`), a source at the second order whose trace passes every bound (`source_diverges`), and a Kepler pair's strain as the depth of the well, capped by a speed limit (`strain_is_the_well`, `strain_capped`).
8g. **[done] The speed limit brings in a fall.** `PairFalls.lean`: two bodies fall together from a set of positive volume exactly when there is a speed limit (`fall_iff_limit`); Newton's mechanics has the flight and not the fall, every other the fall and not the flight (`flight_or_fall`). Left: the sharp angular momentum `m₀m₁/2c`, and more than two bodies.
8g. **[done] Several bodies in Einstein's exact equations.** `SideBySide.lean`, `Holonomy.lean`, `Ring.lean` (join 874).

## B. Left, in the order to do it

9. **[done] The six-body construction itself.** 1,328 modules with item 6, 34 MB of source, compiled on our pin the same day: `six_fly_off`, `five_outrun`, `simon_is_false`, `painleve`, `lasts_iff`, no hypothesis (`SixFly.lean`). The two quantum theorems as well, 97 more modules (`QuantumProved.lean`: `semiclassical_escape`, `six_entangle`).
10. **[new] The rate at a collision.** Their Theorem 2.1 has `q = q* + O((T − t)^(2/3))`; `every_end` has the limit and no rate. Their proof is one page (a maximum over subsets of the bodies). With it, `free_fall_is_too_slow` becomes a statement about every collision.
11. **[join] No return.** Theirs (V, Theorem 1.1, Proposition 4.2): what has gone to infinity as `ħ → 0` does not come back into a bounded window. Ours: `InTable` and the walls of Root II (item 17 of `2026-12-31_openai_dec31_list.md`). Their tool is a radius that is a maximum of finitely many linear functions, each blind to the nearby collisions. **[guess]** the walls of the table can be treated so.
12. **[join] A tide is a list of power sums.** Theirs (III, Theorem 2.1): the highest harmonics of the field of far bodies are `Σ wᵢ bᵢ^m`, and finitely many of them give back the bodies. Ours: the counts of a curve over `𝔽_{q^n}` are `1 + qⁿ − αⁿ − βⁿ` (`RH.FrobeniusCount`), and `RH.ShortCounts`. The same linear algebra (Prony). Worth one lemma if something asks for it.
13. **[new] Entropy between the points of the lattice.** Theirs: as `ħ → 0` the entropy across every division of six bodies passes every bound. Ours: Root II's states, whose points are coupled; nothing in the tree says whether their entropy across a cut stays bounded. A question about `rootIIJoint`, in our objects.
14. **[new] The virial identity for the other systems.** `(Σ m|q|²)'' = K + U + 3E` gave item 5 in one page. Gowdy's fields and the billiard have a second moment too. To look at before the walls.
15. **[leave]** Symplectic maps by three bodies (II), the one result file of the family that is not in the tree. True, and no use seen here.
16. **[new] Deciding one given start.** Item 8d has the chance over all starts, and the time of the flight from one start. Whether a program can decide, from six given starts, if those six last was not looked for in Paper IV.
17. **[done] With a speed limit, every motion lasts for ever or ends in a collision.** `LimitEnds.lean`: `limit_every_start`, `limit_ends_iff`, with the longest motion for any smooth law (`longest`).
18. **[done in part] What a detector feels.** `Holonomy.strain_is_holonomy` (join 874): for any number of bodies both polarisations seen from above are the second change of `Σ m (x + iy)²`, a contour integral of their force. Left: whether that part passes every bound in the flight, as the trace does (`source_diverges`).
19. **[done] An exact field of two slow bodies.** `Weyl.lean`, `Rods.lean`, `TwoHoles.lean` (join 920): any number of black holes at rest on a line, and the force between two, `m₀m₁/(d² − (m₀ + m₁)²)`.
20. **[done] Two bodies that stay at rest by themselves.** `StaticLight.lean`, `ChargedHoles.lean`, `Balanced.lean` (join 936): with charge the force is `(m₀m₁ − q₀q₁)/(d² − (σ₀ + σ₁)²)`; with `q = m` any number of bodies rest anywhere.
21. **[new] That the rods are horizons for two holes.** `one_hole` has it for one.
22. **[new] Two charged holes with different charge for each unit of mass.** One can balance with the other at one distance only (Alekseev and Belinski, 2007). The boost of `charged_empty` gives one ratio to all.
23. **[done in part] Bodies with as much charge as mass that move slowly.** `SmallMoves.lean`, `MergeOrPass.lean` (join 941): the small body derived, exactly and at every speed; for two of like size the law of Ferrell and Eardley is put in and its motion worked out, `b₀ = (3 + √3)/2 · M` for equal ones. Left: to derive that law. It needs the field to first order in the speeds and one integral over space.
24. **[done] Making a pair.** `PairMaking.lean` (join 944): the positron as the electron backward in time, the price `2/V`, and the charged hole that pays it. `LightPays`, `OneWave`, `ElectronWave`, `HowOften` (join 982): what light must bring, and how often a uniform field makes a pair.
25. **[done in part] How often at a hole.** `HalfTurn`, `ThroatWave`, `Throat` (join 989): exact at the edge of a hole with as much charge as mass, for a particle without spin. Left: with spin (`OneWave` has it for the uniform field), the whole hole, and holes with less charge than mass.

## C. What it teaches

The flight is paid for by a pair of points that falls for ever. So it is a theorem about a law with no smallest length. Each of the two things that Newton left out, the horizon and `ħ`, puts a floor under the pair, and either floor alone stops it (`horizon_stops_it`; `quantum_floor` for one pair). A speed limit stops it with no floor at all (`flight_iff_no_limit`). Six is where there is enough room among the other bodies to carry a set of positive volume: in space it passes by `1`, and five bodies in the plane miss by exactly `0`.
