# Reading OpenAI's censorship paper, from the paper

Tom, 2027-01-02: "CAN you fuckign read the whole thing". The paper: *Vacuum gravitational collapse I: Failure of weak and strong cosmic censorship in vacuum*, 30 December 2026, 732 pages (`openai/math`, family 390).
It leans on II (radiation, null infinity), III (waves that focus as a gas of light) and IV (stabilising), which are separate papers and are not read here beyond what I quotes.

## Ledger: pages read in full, in order

| pages | what | read |
|---|---|---|
| 1–9 | theorems A and B, why, how to read it | yes |
| 10–16 | §2 crossing the outgoing null face | yes |
| 17–24 | §3 the end of the Cauchy development | yes |
| 24–27 | §4 the geometry from waves | yes |
| 27–35 | §5 one evolution across all scales | yes |
| 36–41 | §6 common data, incoming radiation | yes |
| 41–55 | §7 many smooth futures of one past | yes |
| 55–59 | §8 the joint proof, §9 first arrivals | yes |
| 60–66 | §10 what is used from II–IV | yes |
| 67–103 | §11 Z: two clocks, connecting periodic solutions, regular ends, repairing the constraints | yes |
| 104–184 | §12 R: the second stream of light, random waves on two cuts, what light feels through them | yes |
| 185–191 | §13 X: the isolated neutral ray, its statement (Xa) | yes |
| 192–289 | §13 X: the isolated neutral ray, its proof | yes |
| 290–341 | §14 A: the closed horizon whose source is that ray | yes |
| 342–407 | §15 C, first part: the response, the gates, the sensors, the feedback, the wave inverse | yes |
| 408–475 | §15 C, second part: passage of waves past a periodic ray, which rays carry signal, matching the two frequency ranges | yes |
| 476–542 | §15 C, last part: the spectral model, binary memory, writing a profile, stability of the exact solution | yes |
| 543–608 | §16 V, first part: changing the wavelength in one evolution, the local rule, the spectra | yes |
| 609–638 | §16 V, last part: tuning the periodic metrics, finite search, an open ball of evolutions | yes |
| 639–649 | §17 L: attaching the inner solution to a flat end | yes |
| 650–670 | §18 I, first part: launches, the null face to infinity, the two emitters | yes |
| 671–672 | end of §18: the exponents of light falling to the tip, the clocks | yes |
| 673–690 | §19 G: from a shrinking region to a visible singularity | yes |
| 691–728 | §20 A2: smooth passage, the repair across the face, the full development, first arrivals | yes |
| 729–732 | references | yes |

## What it says, short

1. **No hole.** Every event is seen from infinity; no trapped surface; yet curvature is unbounded along a light ray and a falling clock, with both signs, and infinity ends at a finite time in every direction.
2. **Two regions, two clocks.** A contracting region I (time `τ`, lengths `e^{−τ}`) and an expanding one E (time `t`, lengths `e^t`), joined at a spacelike rim with `t = −τ`. Each repeats in the logarithm of scale.
3. **The Cauchy horizon is at a double root.** In E the outgoing radial light obeys `dX/dT = c₂X² + p` (p. 11); the return on the centre curve is `x ↦ x + d − x²`, `d = b²/l → 0` slowly. Two roots for `d > 0`, none for `d < 0`. At the pole `N` frequency growth is exactly neutral; that neutral orbit is what lets smoothness of every order pass through the face.
4. **One generator is left.** At the opposite pole frequency grows at the rate `χ > 0`; there the face is only finitely smooth, as far as is known. It can be found from inside: the gap of first arrivals goes as `s^{k₀}`, `k₀ = χ/(2 − κ)`, at that one angle and as `s^0` at every other (Theorem 9.1). Always `P = f · g`: remaining affine length = frequency ratio × time gap.
5. **Redshift is the slope of the return.** Lemma 4.1: for the return `f` of light to a periodic ray, `f′ = 1/μ`, `μ` the frequency ratio, and `f″ = −(log μ)′/μ`.
6. **Why waves focus.** A narrow pulse turns rays by an impulse `Φ` with `−ΔΦ = ∫ |σ|² dv`, `σ` the shear (p. 65, from IV, Theorem 32.2).
7. **How long a near-miss takes.** At `d = −D² < 0` the passage takes the time `π/D` (p. 66).
8. **Light is the lever and the gauge.** Rays are what must be controlled, and their flight times measure the error: a delay `δT` at frequency `ω` is a phase `ω δT` at a focus, and the focus sends back a correcting wave.
9. **It computes.** Wave amplitudes carry binary digits; four-wave interactions update them by `Φ(z) = (4/3)|z|⁴ − (1/3)|z|¹⁶`, which fixes 0 and 1 with slope zero at both, so errors shrink. A fixed finite program makes infinitely many different waveforms.
10. **Many futures need only one smooth patch** (Theorem 7.2, independent of the rest). Even flat space does it: the past of a point, with a hyperboloid as the start, has inequivalent vacuum futures (Example 7.3).
11. **The tip cannot be added** even with a continuous metric: the tide has trace zero, so small diamonds have too much volume (Lemma 3.2).

12. **What can block a repair** (Lemma 11.5). Vacuum data can be corrected inside a region, leaving the rest alone, exactly when no symmetry (Killing field) lives there.
13. **The double root is made by a second stream** (Ra2, Ra3). Inside the first horizon one stream of light makes the collapse. A second stream that never enters the interior is turned up until the next zero of the radial speed of light is double. With `q` that speed, `q′ = −k`, and `k → χ > 0` at a simple zero; `χ = 1` with no second stream.
14. **Waves are drawn at random, one solution is chosen.** Gaussian waves with the covariance of the gas; the estimates hold with probability tending to one, and one exact vacuum metric is taken.
15. **A gas of light, exactly** (Zb1.1, Ra1.1): the stress is the second moment of a brightness carried along rays; waves of weight ±2 cannot pass their energy to each other when they run side by side (Rf2.4).

### From §13 (pp. 185–289)

16. **How the double root is tuned.** A second stream of gas at amplitude `η` moves the least value of the radial speed of light strictly upward (Xb); at the boundary shot `q = x²/4 + …`. A bump of size `µ = η²` in angle leaves one lowest point, the "pin". Its three cases: **split** (`d_e > 0`, two periodic rays), **tangent** (`d_e = 0`, one), **clear** (`d_e < 0`, none).
17. **What "neutral" means, exactly.** At the pin the contact rate is zero, so frequency neither grows nor falls; the four angular rates are `±√` of the Hessian's eigenvalues and are not zero. The paper's words are *neutral* and *saddle-node*. It never calls the pin cold, extremal or degenerate in the sense of a hole's temperature.
18. **Why neutral gives every order of smoothness** (Xg). The rate for a wave measured with `j` derivatives is `−1 + (j − ½)·(rate)`. At rate zero this is `−1` for every `j`. That is the whole mechanism.
19. **Tangency is chosen, never reached by drift.** The parameter `d_e` runs from split to clear, and the zero is found by a degree argument on the edge of the split region, so that split solutions approach it (Xl, Xm). The station itself is an exact periodic vacuum metric with `d_e = 0`.
20. **The mixed response of the pin to two probes is `O(K⁻²)`** at probe frequency `K` (Xp2), since the two probes leave by disjoint tubes that miss it.
21. **Steering a collapse** (Xn): rays in and rays out must between them see and move every slow mode (the Popov–Belevitch–Hautus test). If some mode were unseen, the metric would have to be a symmetry along every visible ray, and it has none.

### From §14 (pp. 290–341)

22. **The closed null graph** (Aa–Ac). Put the drift of light round the sphere from a pole `P` to the opposite pole `S`: speed of light `c₂X² + K(θ)X + ½|W + B|² + p`, `K(P) = 0`, `K = 1` elsewhere. Then `X = 0` is a null sphere. Every generator but one runs back to `P`; the one left is at `S`, where the normal rate is `−1` and the angular rate `−b₀` is much slower.
23. **The model metric near it** (p. 306): `−2 dT dX + 2(c₂X² + KX) dT² + |dθ + B dT|²`. On the axis `X′ = c₂X² + p`.
24. **The side facing the data has a finite past.** A ray with an infinite past there would have to shadow an orbit of the scalar map above its larger root, and no such orbit stays (Ac2.2). Only causality and the sign of `c₂` enter.
25. **Rates trade off** (Ac1.1): on the normal directions the differential is `m·(a⁻¹)ᵗ`, `a` the angular map, `m` the contact factor; the frequency gain is `1/m`.
26. **Rays falling to the sink keep a label**: `λ = lim D⁻ⁿ vₙ` exists and has full rank in the starting direction (Ad4.2). Light that piles onto the last generator still remembers, in two numbers, where it came from.
27. **Curvature that turns** (Ag4–Ag7). Two circularly polarised plane waves with different directions: each has both curvature invariants zero, their sum has `K + iP_W = 2c·e^{−i(ω₁+ω₂)u}`, `c ∝ (k₁·k₂)²`. That is why the curvature blows up with both signs.

### From §15, first part (pp. 342–407)

28. **Four waves make one** (Cc4). Two waves running along the same ray, frequencies `k` and `−k`: the residual is `c·(k⊗k)·(H : H′)`, which is the weight `∫σ²` again. A sum of four null waves that nearly vanishes has a simple pole, `Σ cᵢ kᵢ⊗kᵢ/(kᵢ·l)`, and contraction with `l` forces `Σ cᵢkᵢ = 0`, so **all the `cᵢ` are equal**. This is Weinberg's soft factor, and the paper cites Weinberg for it.
29. **Gain against spreading** (Cc3.2). Shrinking multiplies a wave by `h^{−t}`, spreading in two transverse directions costs `h^{λt−1}`; the balance sets each passage.
30. **Two waves bend a ray only through `A : A′`** (Cd4): the change of optical action is `K^{−1/2}·(number)·(A : A′)`; equal helicities give nothing, opposite ones do.
31. **Light can measure every error that is not a change of coordinates** (Cf3): the kernel of the phase readings is exactly the pure changes.
32. **Errors are measured before they are played back** (Cg2): write, check, then play, with a gap of about `S·log(1/h)` between check and playback. That gap is why the correction can arrive in time.
33. **Near the source, light only loses frequency** (Ch3): over a time `T` the ratio lies between `e^{−(κ±0.1κ²)T}`. So a long history near the source cannot return to high frequency.

### From §15, second part (pp. 408–475)

34. **The size of a wave after a passage is a determinant of rays** (Ci3): `(K/2π)·|det ∂(ray)|^{−1/2}`, the van Vleck factor, times the transport `h^{−t}`. The leading phase varies by `δU = −½∫ g′(l,l) ds`: a change of metric is read by light as an integral along the ray.
35. **Only designed meetings of four waves matter** (Ck6): at most four strong waves can meet with the size needed, and they meet only at the chosen gates.
36. **Two null covectors that add to a nearly null one are nearly parallel** (Ck6.3): `|o||k|θ² ≍ |(o−k)²|`. So a third direction needs three strong waves.

### From §15, last part (pp. 476–542)

37. **Bits hold because 0 and 1 are both flat** (Cp3): `Ψ(z) = (4/3)|z|⁴ − (1/3)|z|¹⁶` fixes 0 and 1 and its whole derivative vanishes at each, so an error shrinks on every pass. A complex signal is averaged out of many bits with the three cube roots of 1: the constant and the conjugate cancel in the sum over residues mod 3.
38. **Dark interference as a sensor** (Co3): tune two terms of a wave to cancel; the first thing left is the response to a change of the metric.
39. **Stability by losing frequency** (Cv2): transport in a norm of `l` derivatives grows at most like `e^{1.01t − 0.99κ(l − ½)t}`, so for large `l` it decays. Same formula as (18): there the rate of loss is zero and smoothness is free; here it is `κ` and stability is bought with derivatives.

### From §16, first part (pp. 543–608)

40. **The double root is a limit only** (Va1, Va3). In "year" `l` the split is `d_e = b²/l`, the wavelength is `h_l = 2^{−b_Y l}`, and the year holds between `exp(h^{−0.04})` and `exp(h^{−0.30})` cycles, so `l ≍ log log τ`. Paper's words (p. 545): "At each finite stage the root must remain split on the prescribed side." The error must always beat the split, which is why accuracy has to grow during the collapse.
41. **A cellular automaton runs in the light** (Vh): each bit is one frequency tile, the rule is local, the clock is synchronised by two pulses at speeds 1 and 1/3 meeting at the middle. It computes the next wavelength's signal while the present one is running.
42. **Two sets of paths take turns**: one carries the signal while the other is retuned; a path is switched off by adding a positive quadratic to its lens, which spreads the wave.

### From §16, last part, §17 and §18, first part (pp. 609–670)

43. **The passage time again, with its next term** (Vr3.3): at `d = −D²` the clock difference is `π/D + R(D)`, `R` smooth to zero. This is exact in the paper, not only leading order.
44. **The return, in the normal direction of time** (Ib1): `x′ = x + d_e − x² + …`; upper fixed point `√d_e`, and it contracts by `1 − 2√d_e` a period. So the rate at the split root is `2√d_e` a period and goes to zero as the roots merge.
45. **The errors die while the clock runs** (Vu2): a perturbation decays like `e^{−0.003σ}`, `σ` counting macros; two launches from nearby data become the same exponentially fast (corollary, p. 637). That is why an open set of data does it.
46. **The remaining life of the emitted ray** (Ih3): `s ≍ L²/ν` with `L = e^{−τ}` and `ν ≍ e^{−kτ}`, so `s = e^{−(2−k)τ}`; curvature on it grows at least like `s²|K| ≳ ν^{−2}`.
47. **Almost no observer falls into the tip** (Ih1.4): the launches that reach it have measure zero. The cells `|µ| ≤ ε` have phase-space volume `ε³`, and the flow keeps volume.
48. **The sign that lets the past be regular** (Ir1): each expanding mode pairs with a shrinking one by `z_E = e^{−2P} z_S`, so shrinking rates at most 1 leave no expanding rate at `−0.92` or above (they use `−0.90`). Duality, not estimate.

### From the end (pp. 671–728)

49. **Why the tip cannot be added** (Gd2): in the limit along a null segment the metric is a plane wave, `−2dt dv + |dz|² + (−1 + zᵀA(t)z)dt²`, with `A` symmetric and of trace zero. The diamond between two points then holds more volume than the flat one: the mean of `zᵀBz` over angles is zero, and the positive part is convex. A continuous metric would force the flat volume.
50. **A gate through the face** (Aj1): a spacelike surface can run just beyond the horizon near the neutral ray and just before it elsewhere. With the cones narrowed by `δ`, passage takes at most `π/√(c c′ δ)`. Same law as (7).
51. **Smooth everywhere but on one generator** (Aj2). Inside the gate the only ray that never leaves is the neutral one, where the exponent is `−1` at every order. Traced back, every other generator enters that patch. Whether the last one is smooth is left open.
52. **The gain of light at the split root** (Ao1.4): `2√d_e + O(1/l)` in log frequency a period, and the sum over the life of the ray is of size `a/√l`.
53. **What the observer sees** (Ao1, Ao2): with `s` the time the emitter has left, `f` the frequency ratio and `g` the gap to the last arrival, `f·g = s` up to powers of `log log|log s|`. At the one special angle `g = s^{k₀}`, `f = s^{1−k₀}`, `k₀ = χ/(2−κ)`, up to `s^{o(1)}`; elsewhere `f = s^{1−o(1)}`. Since `χ < 0.01/S`, `f → 0` at every angle: the singularity is seen, and its light fades out by redshift.

## My guesses, tested against the whole paper

**Guess 1: "the edge of prediction is a cold horizon." Wrong for the horizon, right for one ray of its periodic limit.**
- On the face, log frequency grows at a rate that plays the part of the surface gravity. At the source it is `2√d_e` a period, the gap between the two roots `±√d_e`. Our `kp M a = (r₊ − r₋)/(2(r₊² + a²))` is also the gap between two roots, and `cold_iff` puts its zero at the double root. The two agree as algebra.
- A cold hole has zero rate on **every** generator. Here the rate is zero on the source ray alone, and only in the limit. All other generators run from that source to a sink where the rate is `χ > 0`. So this is not a cold horizon, and the paper never calls it one.
- In the actual spacetime the root is split at every stage (`d_e ≈ b²/l`, `l ≍ log log τ`). The source ray cools for ever and is never cold. That resembles the third law; no theorem here joins it to `third_law`, which is about a chain of bodies and not about horizons.

**Guess 2: "quantum gravity must choose a future, or give a mixture." Nothing in the paper supports or tests it.** The paper is classical throughout. Its many futures come from one smooth patch of any Cauchy horizon (item 10), not from the singularity. It stays my speculation.

## Where it meets the tree (to check in Lean, not claims)

| paper | tree | what to check |
|---|---|---|
| (6) `−ΔΦ = ∫|σ|²` | `RH.PulseRow.pair_rate`, `pulses_become_light`; `RH.PairWaves.wave_weighs` | same law: two directions of power `q²w` add to `∫ 2σ²` |
| (7) `π/D` | `RH.PenroseFocusing` RicciFocus: a source `b²` ends every solution of `y′ = y² + b²` before `π/b` (`life_of_energy`) | same equation |
| (3) two roots, double root, none | `forever_iff` (`4q ≤ λ²`), `horizon_flow`; cold hole `cold_iff` | algebra only: rate = gap between the two roots in both. The paper's face is neutral on one ray, not cold (see Guess 1) |
| echo | `RH.EchoRay` | done, join 768 |
| (27) one wave has zero curvature invariants, two crossing waves do not | `RH.PairWaves`, `RH.VacuumCensorship` | whether the tree has `W₁ : W₂ ≠ 0` for two crossing waves; searched 2 January: Kretschmann is in the tree for Kerr, Kerr–NUT and plane changes of chart; no statement on two crossing waves found |
| (49) trace-zero tide gives a larger diamond | `RH.PenroseFocusing`, `PairWaves` tide files | not searched |
