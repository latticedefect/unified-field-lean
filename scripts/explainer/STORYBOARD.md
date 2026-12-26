# One hole per prime: the explainer video, storyboard (2D cut)

Nine scenes, 11:03 as rendered (`dag/viewer/explainer_2d.mp4`). Every scene is written as beats: one sentence each, and what is built on screen as it is said (the lists in `video2d.py` are the source; the timings below are the rendered ones). Each scene has its frames (what is drawn, and how it is computed), the formulas on screen,
the narration word for word, and its sources. Every source is a theorem in this tree, checked by reading its statement on
2026-12-26, with its file. Tags in the sources:

- **[Lean]**: the statement is a theorem here, standard axioms.
- **[Lean, hyp]**: a theorem with a hypothesis that the narration states.
- **[classical]**: standard mathematics the tree does not prove.
- **[reading]**: the project's reading of an identity, not itself a theorem.
- **[open]**: not proved, said so on screen.

Running numbers: the prime `q = 5` wherever one prime is shown (`λ = q + 1 = 6` is light, `2√5 ≈ 4.472` is the edge).
Style: dark background, one gold curve per idea, formulas in white, the Lean name of each claim small in the bottom
corner while the claim is on screen.

---

## 1. One quadratic per prime (0:00–1:07)

**Frames.** The complex plane. The circle `|x| = √5`. The two roots of `x² − λx + 5` as two gold dots; `λ` slides from
`0` to `6` and back. While `λ² ≤ 20` the dots move on the circle; at `λ = 2√5` they meet on the real axis; past it they
separate along the real line, and at `λ = 6` they sit at `1` and `5`. Computed: the roots `(λ ± √(λ² − 20))/2`.

**On screen.** `x² − λx + q` · `λ² ≤ 4q  ⇔  |α| = |β| = √q` · at `λ = q + 1`: roots `1` and `q`.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 1.1 | Everything in this tree starts from one quadratic, one for each prime q. | `x² − λx + q` |
| 1.2 | Lambda is the number that a step at the prime gives back: its Hecke eigenvalue. | labels: `q` a prime, `λ` the Hecke eigenvalue at `q` |
| 1.3 | Call its two roots alpha and beta. They add up to lambda, and they multiply to q. | `α + β = λ`, `αβ = q` |
| 1.4 | The quadratic formula gives them: lambda, plus or minus the square root of lambda squared minus four q, all over two. | `α, β = (λ ± √(λ² − 4q))/2`; the complex plane appears |
| 1.5 | Take q equal to five. When lambda squared is less than twenty, that square root is imaginary, so the two roots are complex conjugates. | `q = 5: λ² < 20 ⇒ β = ᾱ`; the roots appear at `λ = 2` (`1 ± 2i`), and the λ slider |
| 1.6 | Then alpha times its conjugate is q. So both roots have size exactly root q: they lie on this circle. | `|α|² = αᾱ = q ⇒ |α| = |β| = √5`; the circle `|x| = √5`; readout `|α| = 2.236068` |
| 1.7 | As lambda changes, the two roots move around the circle. | `λ` runs `2 → −3.6 → 2`; the roots go round the circle |
| 1.8 | At lambda equals two root q, they meet on the real axis. The inequality, lambda squared at most four q, is Ramanujan's bound. | `λ → 2√5`: the roots meet at `√5`; boxed `λ² ≤ 4q`, Ramanujan's bound; the interval `|λ| ≤ 2√q` shaded on the slider |
| 1.9 | Past it, the square root is real, and the roots split apart along the line. | `λ → 5.2`: the roots split along the real axis; readout of both |
| 1.10 | At lambda equals q plus one, they are one and q. That value belongs to the state that every step leaves alone; the tree reads it as light. | `λ → 6`: roots at `1` and `5`; `λ = q + 1: {α, β} = {1, q}` |
| 1.11 | Which side of this edge something lives on is the question the rest of the video keeps asking. | labels: `λ² ≤ 4q`: on the circle; `λ² > 4q`: on the line |

**Sources.** Roots on the circle iff `λ² ≤ 4q`: elementary algebra, shown on screen. The name "Ramanujan's bound" for
`λ² ≤ 4q` in this normalisation: `ErgoTemp.ergo_outside_iff_ramanujan` [Lean]
(`Theorems/Thm_RH_ErgoTemp_ergo_outside_iff_ramanujan.lean`). "Light" for the trivial eigenvalue: [reading], from the
README's dictionary.

---

## 2. The same quadratic is a black hole (1:07–2:25)

**Frames.** Left: the function `Δ(r) = r² − 2Mr + a²` with `M = λ/4`, `a = √5/2`, its zeros marked. Right: the two
horizons drawn as two rings of radius `r₊`, `r₋`. `λ` comes down from `6` (rings at `5/2` and `1/2`, half the roots
`5` and `1`) to the edge `2√5` (the rings merge at `r = a`) and below it (the rings vanish; `Δ` has no real zero).
A readout shows `r₊ = α/2`, `r₋ = β/2`, `T_L`, `T_R` while they are real.

**On screen.** `M = λ/4, a = √q/2` · `Δ(r) = ((2r)² − λ(2r) + q)/4` · `α = 2r₊, β = 2r₋` ·
for `λ² ≥ 4q`: `α, β = √q · 2π(T_L ± T_R)` · `S_Cardy = Area/4` · `S₊S₋ = (2πJ)²`, `αβ = q`.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 2.1 | Now a spinning black hole. Its horizons are where this function vanishes: r squared, minus two M r, plus a squared, for mass M and spin a. | `Δ(r) = r² − 2Mr + a²`; its graph |
| 2.2 | Choose the mass to be lambda over four, and the spin to be root q over two. | `M = λ/4, a = √q/2` |
| 2.3 | Then delta, written in the variable x equal to two r, is exactly our quadratic, divided by four. | `Δ(r) = ¼((2r)² − λ(2r) + q)` (`kerrDelta_hole`) |
| 2.4 | So the horizons sit at half the roots: r plus is alpha over two, and r minus is beta over two. | `r₊ = α/2, r₋ = β/2`; the zeros marked; the two horizon rings |
| 2.5 | At lambda equals q plus one, that is five halves and one half: two real horizons. | `λ = 6: r± = 5/2, 1/2` |
| 2.6 | When the hole has two real horizons, the tree proves its thermodynamics. Its left and right temperatures are r plus, plus or minus r minus, over four pi a, | `T_L = (r₊ + r₋)/(4πa)`, `T_R = (r₊ − r₋)/(4πa)`; readout `T_L = 0.2135, T_R = 0.1424` |
| 2.7 | and the two roots are root q, times two pi, times the sum and the difference of those temperatures. | `α, β = √q·2π(T_L ± T_R)` for `λ² ≥ 4q` (`frobenius_of_temps`); readout `5.000000, 1.000000` |
| 2.8 | Its entropy is a quarter of its area. The two horizons' entropies multiply to two pi J, squared. And alpha times beta is q. | `S = A/4, S₊S₋ = (2πJ)², αβ = q` (`cardy_eq_area`, `entropy_product`) |
| 2.9 | And the first law holds, with the area computed from the metric itself. | `dA = (8π/κ)(dM − Ω dJ)` (`first_law_of_metric`) |
| 2.10 | Now lower lambda. The two horizons close in, and meet when lambda squared equals four q: the extremal hole, at zero temperature. | `λ → 2√5`: the rings merge at `r = a`; `λ² = 4q: r₊ = r₋ = a, T = 0` |
| 2.11 | Below that edge, inside Ramanujan's bound, there is no real horizon at all. The hole is spun past extremal. | `λ → 3.6`: `Δ > 0`, the rings vanish; `λ² < 4q: disc Δ = (λ² − 4q)/16 < 0` |

**Sources.**
- Horizons are half the roots: `HeckeHoles.kerrDelta_hole` [Lean] (`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean`):
  `kerrDelta (λ/4) (√q/2) r = ((2r)² − λ(2r) + q)/4`.
- Temperatures: `KerrCFT.frobenius_of_temps` [Lean, hyp `4q ≤ λ²`] (`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`), with
  `T_L = (r₊ + r₋)/(4πa)`, `T_R = (r₊ − r₋)/(4πa)`.
- Entropy: `FabricEntropy.cardy_eq_area`, `entropy_product` [Lean, hyp `4q ≤ λ²`]
  (`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`): `S_Cardy = Area/4`; `(Area/4)(Area₋/4) = (2πJ)²` and `αβ = q`.
- First law: `GravityLaw.Horizon.first_law_of_metric` [Lean, sub-extremal Kerr] (`Vendor/Whole/Dec24/GravityLaw/Horizon.lean`).
- No real horizon inside the bound, extremal at the edge: the discriminant of `Δ` is `(λ² − 4q)/16` [elementary].
- "Cold" at the edge: surface gravity zero for extremal Kerr [classical]; on the tree's rung family, `κ = 0` exactly where
  the horizons meet: `ThermoHalf.cold_rung_wired` [Lean] (`Vendor/Whole/Dec22/HartnollAdelic/ThermoHalf.lean`).

---

## 3. One flip (2:25–3:45)

**Frames.** The upper half-plane, with the outline of the modular table (`|z| = 1`, `Re z = 0`, `Re z = ½`). The two
horizons as the points `i r₊/a` and `i r₋/a` on the imaginary axis; for `λ = 6`, `q = 5` they are `i√5` and `i/√5`.
The map `τ ↦ −1/τ` carries one to the other along a semicircle. Then `λ` comes down past `2√5`: the two points leave the
axis and run along the unit circle, as `z = i r/a` with `r` complex, `|z| = 1`. Second panel, small: `i/√5` and the
Fricke map `τ ↦ −1/(5τ)` fixing it.

**On screen.** `r ↦ a²/r` swaps the horizons · `α ↦ q/α` · `S: τ ↦ −1/τ` · prime's hole: `i√q ↔ i/√q` ·
`W_q: τ ↦ −1/(qτ)` fixes `i/√q` · past full spin: `|z| = 1` · `RamanujanPetersson ⇔ every wave's points on |z| = 1`.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 3.1 | Swapping the two roots, alpha to q over alpha, swaps the two horizons. Because r plus times r minus equals a squared, the swap is r goes to a squared over r. | `α ↦ q/α`; `r₊r₋ = a² ⇒ r ↦ a²/r` |
| 3.2 | Now place each horizon on the upper half plane, at the point i times r over a. | `z± = i r±/a`; the upper half-plane with the two points |
| 3.3 | At lambda equals q plus one, r plus over a is root q, and r minus over a is one over root q: the points i root five and i over root five. | `λ = q + 1: z₊ = i√5, z₋ = i/√5` |
| 3.4 | The flip, tau goes to minus one over tau, sends i r plus over a to i a over r plus, which is i r minus over a. It exchanges the two horizons, for every hole that has two. | `S(τ) = −1/τ: S(ir₊/a) = ia/r₊ = ir₋/a`; ghost points trade places along the axis; `S` fixes `i` |
| 3.5 | The inner horizon of the prime's own hole is the fixed point of Fricke's involution of level q: tau goes to minus one over q tau. | `W_q(τ) = −1/(qτ)`, `W₅(i/√5) = i/√5`; the inner point ringed |
| 3.6 | Now spin the hole past extremal. The horizons become complex: r equals M plus or minus i times the root of a squared minus M squared, and each has size exactly a. | `λ² < 4q: r± = M ± i√(a² − M²)`, `|r±|² = a²` |
| 3.7 | So the points i r over a have size one. As lambda falls, the two points meet at i, then leave the axis and travel along the unit circle. | `⇒ |z±| = 1`; `λ` falls from 6: the points meet at `i`, then run along `|z| = 1`; readout `|z₊| = 1.000000` |
| 3.8 | That circle is one wall of the modular table, which comes next. | the table outlined and shaded |
| 3.9 | The tree proves that Ramanujan's bound for its waves is the same statement as: every wave's horizon points lie on this circle. It is an equivalent form. For these waves, the bound itself is still open. | `Ramanujan–Petersson ⇔` every wave's points on `|z| = 1`; "an equivalent form, proved; the bound itself is open" |

**Sources.**
- `InversionPath.kerr_inversion` [Lean] (`Vendor/Whole/Dec24/InversionPath/HoleJoin.lean`): `a²/ρ₁ = ρ₂` for the two zeros.
- `HoleComplexTime.flip_swaps_horizons` [Lean, hyp `a < M`] (`Vendor/Whole/Dec25/HoleComplexTime/TwoHorizons.lean`).
- `HoleComplexTime.rung_fricke` [Lean, hyp `q > 1`]: the inner horizon of the hole `M = (q + 1)/4`, `a = √q/2` is `1/√q`,
  and `fricke q (i/√q) = i/√q`.
- `HoleComplexTime.horizon_wall` [Lean]: two horizons, `Re z = 0`; past full spin, `|z| = 1`.
- `HoleComplexTime.rp_iff_circle` [Lean]: `RamanujanPetersson ↔` the horizon points of every Hecke wave are on `|z| = 1`.
  `RamanujanPetersson` itself [open] (an open input of Root I, `LIVE_PROOF.md`).

---

## 4. One table (3:45–5:09)

**Frames.** The table `0 ≤ Re z ≤ ½, |z| ≥ 1`, open to the top. First a billiard: a hyperbolic geodesic (a semicircle
centred on the real axis) running across the table and reflecting in its three walls, traced for some bounces. Computed:
the geodesic flow of `ℍ`, with reflection in `Re z = 0`, `Re z = ½` and `|z| = 1`. Then a wave: the first odd Hecke–Maaß
form of the table, `ψ(z) = Σ cₙ √y K_{iγ}(2πny) sin(2πnx)`, `γ ≈ 9.5337`, drawn as colour on the table, found by Hejhal's
method as on the gallery page (`scripts/galleryview.py`, "waves on the table"); its first coefficients on screen.

**On screen.** Einstein's vacuum equations → Bianchi IX → billiard on `PGL₂(ℤ)\ℍ` · table area `π/6` · the flow is
ergodic · states `s^{−s_j} ψ_j(z)` · `Δψ_j = s_j(1 − s_j)ψ_j`, `Re s_j = ½` · `T_p ψ = λ_p ψ` · covers of degree `p`
summed `= T_p`.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 4.1 | That table is the region of the upper half plane with real part between zero and one half, above the unit circle. It is open to the top. | `0 < Re z < ½, |z| > 1`; the table with its mirror half |
| 4.2 | Its geometry is hyperbolic: lengths are divided by the height y, the straight lines are vertical lines and semicircles centred on the real axis, and its area is pi over six. | `ds² = (dx² + dy²)/y²`, area `π/6`; three geodesics |
| 4.3 | The tree derives from Einstein's vacuum equations that, near its singularity, a homogeneous universe moves like a ball on this table, bouncing off its three walls. | "Einstein's vacuum equations → Bianchi IX → a billiard"; the ball, ten bounces |
| 4.4 | And it proves that the motion is ergodic: a typical path fills the table evenly. | "the billiard flow is ergodic"; the path fast-forwards to 420 bounces |
| 4.5 | Now quantise, with the wave operator of the DeWitt metric and the walls as a boundary condition. The states are waves psi on the table, eigenfunctions of the Laplacian with eigenvalue s times one minus s, vanishing on the walls. | `Δψ = s(1 − s)ψ`, `Δ = −y²(∂x² + ∂y²)`, `ψ = 0` on the walls |
| 4.6 | Here is the first of them, computed: a sum of Bessel functions times sines, with s equal to one half plus i times nine point five three three seven. | `ψ = Σ cₙ √y K_{iγ}(2πny) sin(2πnx)`, `γ = 9.53369526…`; the wave as colour on the table, with its nodal line |
| 4.7 | For every such wave, the real part of s is one half. And the waves are Hecke: psi at p z, plus psi at the p points z plus j over p, is lambda p times psi at z. | `Re s = ½`, `ψ(pz) + Σ ψ((z + j)/p) = λ_p ψ(z)`; check line: relative error `3e−13`, `c₄ − c₂² + 1 = 3e−13` |
| 4.8 | That lambda p is the lambda of our quadratic. For this wave, lambda two is about minus one point five one, and the two roots of its quadratic lie on the circle of radius root two. Summing a wave over a Kerr hole's covers of degree p is this same operator. | `λ₂ = √2 c₂ = −1.5109`: roots of `x² − λ₂x + 2` have size `1.414214 = √2`; covers of degree `p` summed = `T_p` |

**Sources.**
- `GravityLaw.Root.RootI` [Lean, with the quantisation named as a choice] (`Vendor/Whole/Dec24/GravityLaw/Root/Path.lean`):
  Kasner, the bounce law, Bianchi IX limits are billiards on the table, area `π/6`, `GaussErgodic.billiard_ergodic`, the
  DeWitt wave operator, solutions `s^{−s_j} ψ_j`, `HeckeWave.half` (`Re s = ½`), `WaveBasis.exists_waveBasis`,
  `WeylLaw.table_weyl_law`.
- `BilliardBound.exists_hecke_wave` [Lean] (`Vendor/Whole/Dec21/BilliardBound/HeckeWave.lean`): an odd wave, Hecke at every
  prime, with `4π² − ¼ ≤ (Im s)²`.
- `GravityLaw.CoverJoins.coverOp_eq_heckeOp` [Lean] (`Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean`).
- "Between its horizons a Kerr hole is such a universe": README, "Physics comes in by derivation" [reading, as the README
  states it].
- The pictured wave: computed numerically by Hejhal's method (`scripts/explainer/maass.py`, ported from the gallery), not a theorem;
  the tree proves such waves exist. On screen: `γ = 9.533695261353`, `c₄ − c₂² + 1 = 3·10⁻¹³`, `c₂c₃ − c₆ = 2·10⁻¹⁰`, the Hecke
  clause at `p = 2, 3` to `3·10⁻¹³` of `ψ`'s size; `λ₂ = √2 c₂ = −1.5109` and its quadratic's roots have size `√2` (numerical, for
  this wave; Ramanujan–Petersson in general is open).

---

## 5. Where a wave can put its mass (5:09–6:32)

**Frames.** A point `z` on the table and its Hecke points for `p = 2`: the sublattices of index `2ᵏ`, the points
`(2^{k−i} z + b)/2ⁱ`, folded back into the table, coloured by `k = 1, 2, 3` (`3`, `6`, `12` points: `(p + 1)p^{k−1}`).
Beside it, the tree of the prime 2, three levels. Then the tuned kernel: the curve `hh g_T(r)` with its bump at `r = T`,
the band `|r − T| ≤ 1` shaded, the level `(∫φ)/8` dashed (the live cell of notebook 10.72).

**On screen.** `|Hecke sphere k| = (p + 1)p^{k−1}` · two neighbouring spheres hold
`p/(p+1) · ((p+1)² − λ_p²)/(p²(1 + |λ_p|/(2√p))) · |ψ(z)|²` · `k(0) = (1/4π) ∫ h(r) r tanh(πr) dr` ·
`|ψ_j(a)|² ≤ C |Im s_j|` away from the walls.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 5.1 | Now a question about the waves. As the energy grows, does each wave spread out evenly over the table? | `|ψ|²` of the first and third odd waves (`γ = 9.5337, 14.3585`) |
| 5.2 | That is quantum unique ergodicity. For these waves it is a theorem of Lindenstrauss, with Soundararajan's work on the cusp: the mass of the j-th wave tends to six over pi times the area. | `|ψ_j|² dμ → (6/π) dμ` |
| 5.3 | In the tree, Soundararajan's half is proved, and Lindenstrauss's half is an open input. Today we built the first pieces of his route. | Soundararajan (no escape): proved in Lean; Lindenstrauss (limits are area): an open input |
| 5.4 | His route runs through the Hecke points. From a point z, take p to the k minus i, times z, plus b, all over p to the i. | `(p^{k−i}z + b)/p^i`; the point `z` and its 3 Hecke points at `k = 1`, `p = 2` |
| 5.5 | The primitive ones at level k number p plus one, times p to the k minus one. They are the spheres of a tree with p plus one branches at every point. | `|S_k| = (p + 1)p^{k−1}: 3, 6, 12`; levels 2 and 3 appear; a small 3-regular tree |
| 5.6 | For a Hecke wave, the sums over these spheres keep a conserved energy, so two neighbouring spheres always hold a definite share of psi at z, set only by p and lambda p. Here, for the first wave and the prime two, they hold more than the bound requires. | the pair-spread inequality; check line: first wave, `p = 2, k = 1`: `2.310 |ψ(z)|² ≥ 0.730 |ψ(z)|²` |
| 5.7 | Then a kernel tuned to energy T. The tree's trace formula gives its value at the origin as the density of the spectrum: one over four pi, times the integral of h of r, times r tanh pi r. | `k(0) = (1/4π)∫ h(r) r tanh(πr) dr`; the tuned `h` with its band and the level `(∫φ)/8` |
| 5.8 | With h peaked at T, that value grows like T. So no wave can put more than a multiple of T of its mass at any point away from the walls. | `k₂(0) ≤ A + B|T| ⇒ |ψ_j(a)|² ≤ C |Im s_j|`; the density `(1/4π) h² r tanh πr` shaded |
| 5.9 | The next step of the route is counting the Hecke points that come back near z. | "next: count the Hecke points that return near z" |

**Sources.**
- `QUE.card_heckeSet`, `QUE.wave_pair_spread` [Lean] (`Vendor/Whole/Dec26/QUE/HeckeSpheres.lean`). On screen, computed for the first
  wave at `z = 0.27 + 1.25i`, `p = 2`, `k = 1`: the two spheres hold `2.310 |ψ(z)|²`, the theorem's floor is `0.730 |ψ(z)|²`.
- `QUE.kinv_zero_spec`, `QUE.local_weyl_table` [Lean] (`Vendor/Whole/Dec26/QUE/LocalKernel.lean`).
- `noEscape` [Lean] (`Vendor/Whole/Dec25/NoEscape/Join.lean`); `ClassicalLimit.LimitsAreArea` [open], `LIVE_PROOF.md`. Lindenstrauss 2006, Soundararajan 2010
  [classical].

---

## 6. The ladder (6:32–7:36)

**Frames.** The `2 × b` grid quiver, the seed of the Grassmannian `Gr(3, b + 4)`, for `b = 1, 2, 3, 4`. Next to it two
matrices drawn as coloured squares: the seed's form `2I + |B|`, and the Milnor form of `z² + x³ + y^{b+1}` with the signs
`(−1)^{i+j}`, equal entry by entry (as in the live cell of 10.68). Under them the Dynkin diagrams `A₂, D₄, E₆, E₈` and a
small table of determinants by `b mod 6`. For `b = 4`, a note that this `E₈` is the icosian lattice.

**On screen.** seed of `Gr(3, b + 4)` = Milnor lattice of `z² + x³ + y^{b+1}` (up to signs) · `b = 1, 2, 3, 4`:
`A₂, D₄, E₆, E₈` · `det = 1, 3, 4, 3, 1, 0` by `b mod 6` · `b → b + 6` adds `E₈ ⊕ U ⊕ U`.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 6.1 | A second thread. The Grassmannian of three-planes in b plus four dimensions has a cluster seed: a grid of two rows and b columns, joined by arrows. | seed of `Gr(3, b + 4)`: the `2 × 4` grid quiver |
| 6.2 | Its form puts a two on the diagonal, and a one for every arrow. | `2I + |B|` as coloured squares |
| 6.3 | Now take the singularity z squared, plus x cubed, plus y to the b plus one. Sebastiani and Thom's formula builds its lattice from two chains, as a tensor product. | `V = V(x³) ⊗ V(y^{b+1})`, `V(x^{n+1}) = I − N`; `V + Vᵀ` beside it |
| 6.4 | Change the signs on a checkerboard, and the two matrices agree, entry by entry. The tree proves this for every b. | the checkerboard signs flip it: "entries that differ: 0 of 64" |
| 6.5 | Climbing the ladder, b equals one, two, three and four give the lattices A two, D four, E six and E eight. | Dynkin diagrams `A₂, D₄, E₆, E₈` appear one by one |
| 6.6 | The fourth is E eight, the same lattice as the icosians. Classically, the link of z squared plus x cubed plus y to the fifth is Poincaré's homology sphere. | `b = 4`: `E₈` = the icosian lattice; Poincaré's homology sphere (classical) |
| 6.7 | For b from one to six, the determinants are three, four, three, one, zero, one, and then they repeat every six rungs. And every six rungs, the lattice gains one more E eight plus two hyperbolic planes. | "b = 1 … 6: det = 3, 4, 3, 1, 0, 1; then the same again"; the determinants plotted for `b = 1 … 18`; `grid(2, b + 6) ≅ grid(2, b) ⊕ E₈ ⊕ U ⊕ U` |

**Sources.**
- `GrassmannCluster.milnor_ladder` [Lean] (`Vendor/Whole/Dec26/GrassmannCluster/Milnor.lean`); the Milnor form is defined
  by Sebastiani and Thom's formula (Mathlib has no Milnor fibres) [classical].
- `GrassmannCluster.milnor_icosian` [Lean]: `b = 4` is isometric to the icosian `E₈` (`RH.Cert.IcosianE8.G`).
- `GrassmannCluster.milnor_det` [Lean]: `det = 1, 3, 4, 3, 1, 0` by `b mod 6`, `b ≥ 1`.
- `GrassmannCluster.ladder_step` [Lean] (`Vendor/Whole/Dec26/GrassmannCluster/LadderLattice.lean`):
  `grid 2 (b + 6) ≅ grid 2 b ⊕ W₁₂`, and `W₁₂ = E₈ ⊕ U ⊕ U` (`W12_blocks`).
- `A₂, D₄, E₆` at `b = 1, 2, 3`: the Milnor lattices of `x³ + y², x³ + y³, x³ + y⁴` [classical]; the tree has the forms
  and determinants.
- Poincaré's sphere as the link of `z² + x³ + y⁵` [classical].

---

## 7. The glue and the balance (7:36–9:11)

**Frames.** Left: the classes of even unimodular lattices, dots in three rows, `1` at rank 8, `2` at rank 16, `24` at
rank 24. Rank 16 enlarged: the two classes `E₈ ⊕ E₈` and `D₁₆⁺`, arrows for the step at a prime, the vector `(1, 1)`
staying fixed, the vector `(405, −286)` scaled by `691·t(p)`. Right: the product formula for one rational number,
`12/35`: bars `log|x|_v` at `v = 2, 3, 5, 7, ∞` (`−2 log 2, −log 3, log 5, log 7, log(12/35)`) adding to zero.

**On screen.** ranks 8, 16, 24: `1, 2, 24` classes · step at `p`: Kneser's neighbours · `(1, 1)` fixed ·
`(405, −286) ↦ 691·t(p) · (405, −286)` · `∏_v |x|_v = 1`.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 7.1 | The holes at different primes are tied together in finitely many classes. For even lattices of determinant one, there is one class in rank eight, two in rank sixteen, and twenty-four in rank twenty-four. | three rows of classes: 1, 2, 24 |
| 7.2 | At a prime p, Kneser's step takes a lattice to its p-neighbours. At rank sixteen, the numbers of steps between the two lattices make a two by two matrix. | `E₈ ⊕ E₈ ⇄ D₁₆⁺` with `N₀₁(p) = 405 t(p)`, `N₁₀(p) = 286 t(p)` |
| 7.3 | On the uniform vector, one one, the step's energy is zero: every step leaves it alone. The tree reads it as the vacuum, and as light. | `H(p)(1, 1) = 0`: the vacuum |
| 7.4 | The other eigenvector, four hundred five, minus two hundred eighty-six, has energy six hundred ninety-one times t of p, where t of p is the number of steps from E eight plus E eight to D sixteen plus, divided by four hundred five. That is the gap, at every prime. | `H(p)(405, −286) = 691 t(p)(405, −286)`; `t(p)` = steps from `E₈ ⊕ E₈` to `D₁₆⁺`, divided by 405 |
| 7.5 | How far a step pushes everything off the vacuum is the one number that matters. The same kind of number is Ramanujan's bound on supersingular curves, and the mass gap of a lattice gauge theory, which the tree proves at strong coupling. | the same kind of number: Ramanujan for the supersingular step; the gauge-theory gap at `β ≤ 1/160` |
| 7.6 | And everything balances. Take twelve over thirty-five, and measure its size at every prime and at infinity. | `x = 12/35 = 2²·3/(5·7)` |
| 7.7 | At two it is a quarter, at three a third, at five it is five, at seven, seven, and at infinity, twelve over thirty-five. The product is one. | bars `log|x|_v` at `2, 3, 5, 7, ∞` appear one by one; `∏ |x|_v = 1`; `Σ log|x|_v = −2.2e−16` |
| 7.8 | Every global proof in the tree closes this way: a change at finitely many primes, measured at every place, adding to zero. The proofs ported into the tree, of the Riemann hypothesis, abc, Beal's conjecture, and the rank part of Birch and Swinnerton-Dyer, are among them. | "a change at finitely many primes, measured at every place, adds to zero"; the ported proofs named |

**Sources.**
- `mordellRank8` (`Vendor/Whole/Dec24/WittEight/Mordell.lean`), `wittRank16` (`Vendor/Whole/Dec24/WittSixteen/Witt.lean`),
  `niemeier` (`Vendor/Whole/Dec24/NiemeierClasses/NiemeierTheorem.lean`) [Lean].
- `D16Rung.massGap_lattices_691` [Lean, hyp `WittRank16`, which `wittRank16` proves] (`Vendor/Whole/Dec24/D16Rung/Reciprocity.lean`):
  `H(p)(1, 1) = 0`, `H(p)(405, −286) = 691·t(p)·(405, −286)`, with `t(p) = N₀₁(p)/405` (`gap_eq_691`, `D16Rung/Gap.lean`), a whole
  number: the narration says so rather than calling it a cusp-form coefficient.
- Ramanujan for the supersingular step at every prime level: `FltInputs.ramanujan_every_level` [Lean, hyp: integrality of
  the Hecke roots `hαc`, `hβc`] (`Vendor/Whole/Dec23/FltInputs/EveryLevel.lean`), so the narration does not say "proved".
  Wilson transfer operator: `TransferOperator.uniformGap_small` [Lean] for `β ≤ 1/160`
  (`Vendor/Whole/Dec23/TransferOperator/SmallCoupling.lean`).
- The product formula for `12/35`: arithmetic on screen (`Σ log|x|_v = −2.2·10⁻¹⁶` in floating point). "Each global proof closes the same way": big picture §1,
  "The balance" [reading]. The ported proofs: `RH.riemann_hypothesis`, `OAI…ABC.abc`, `OAI…Beal.conjecture`,
  `weakBSD` [Lean] (`CLAUDE.md`, "What is proved in Lean").

---

## 8. One object (9:11–10:34)

**Frames.** The Gaussian integers `L = ℤ[i]` as grey dots; `π = 2 + i`; the sublattice `M = πL` in gold (index 5); the
lattice `L′ = (π/π̄)L`, which is `L` turned by the angle of `(3 + 4i)/5`, in blue; `L ∩ L′ = M`. Labels
`[L : M] = [L′ : M] = 5`. Then the five readings appear around it, one line each.

**On screen.** `L = ℤ[i]`, `π = 2 + i`, `L′ = (π/π̄)L`, `L ∩ L′ = πL`, `[L : πL] = [L′ : πL] = 5` ·
legs `5` and `∞`, degree balanced, Frobenius equation · ranks 2, 4, 8: no hypothesis · the step at `p`: a Lorentz boost
of rapidity `log p` · `E₈ ⊕ E₈` and `D₁₆⁺` are one lattice at rank 18.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 8.1 | So what is the object? Start with the Gaussian integers: a square lattice in the plane. | the Gaussian integers as grey dots |
| 8.2 | Pi equals two plus i has norm five. Multiplying by pi gives a sublattice, pi L, of index five. | `π = 2 + i, N(π) = 5, [L : πL] = 5`; `πL` in gold with a square of area 5 |
| 8.3 | Now turn the whole lattice by pi over pi bar, which is three plus four i over five, a number of size one. That gives a new lattice, L prime. | `L′ = (π/π̄)L`, `π/π̄ = (3 + 4i)/5`; a blue copy turns by `arctan(4/3)` |
| 8.4 | L and L prime meet in exactly pi L, which has index five in each. The change is at one prime, and it is balanced. | `L ∩ L′ = πL`, `[L : πL] = [L′ : πL] = 5`; count in a disc of radius 30: 2821, 2821, 569, `= πL` |
| 8.5 | With infinity as a second place and a Frobenius equation, this is the tree's shtuka over the rationals. It exists with no hypothesis at ranks two, four and eight. | legs 5 and ∞, degree balanced, Frobenius equation: the shtuka over ℚ (ranks 2, 4, 8) |
| 8.6 | Its step at a prime p is a Lorentz boost of rapidity log p, in one added plane. So E eight plus E eight, and D sixteen plus, different at rank sixteen, are one lattice at rank eighteen. | the step: a boost along a hyperbola `(x, y) ↦ (px, y/p)`; `E₈ ⊕ E₈ ≇ D₁₆⁺` at rank 16, one lattice at rank 18 |
| 8.7 | Read that step's quadratic as arithmetic, and it is Frobenius and Ramanujan. As gravity, the horizons of a spinning hole. As spectral theory, waves on one billiard table. | three readings: arithmetic, gravity, spectral |
| 8.8 | As gauge theory, the Yang–Mills torus, whose area transform is gamma of s times zeta of two s. As topology, a ladder of singularities that reaches E eight. | two more: gauge theory (`Γ(s)ζ(2s)`), topology |
| 8.9 | One family of holes, one for each prime, exchanged by one flip, measured by one rapidity, glued into lattices whose changes balance over every place. | the closing sentence |

**Sources.**
- On screen: in a disc of radius 30, `|L| = |L′| = 2821`, `|L ∩ L′| = 569`, and `L ∩ L′ = πL` as sets (computed).
- `GaussianShtuka.gaussShtuka`, `gaussShtukaInf` [Lean] (`Vendor/Whole/Dec14/GaussianShtuka/GaussianShtuka.lean`):
  `M = πL`, `L′ = (π/π̄)L`, `L ⊓ L′ = M`, `[L : M] = [L′ : M] = p` at `p ≡ 1 mod 4`, `∞` as a leg.
- `AbsoluteShtuka.AbsShtuka` (definition) and `HurwitzShtuka.doubling_run` [Lean]: ranks 2, 4, 8 with no hypothesis.
- `D16Rung.map_nbrIso` [Lean]: Kneser's step is a boost in the added plane; `e8e8_d16_one_lattice` [Lean]
  (`Vendor/Whole/Dec24/D16Rung/Rank18.lean`).
- `YangMillsTheta.mellin_ymTorus` [Lean] (`Vendor/Whole/Dec22/YangMillsTheta/AreaTransform.lean`), for `Re s > ½`.
- The closing sentence: big picture §1, last paragraph [reading].

---

## 9. What is open (10:34–11:03)

**Frames.** The four hubs as four labelled nodes (quadratic, rapidity, table, inversion); the open items appear as
dashed links.

**On screen.** Yang–Mills gap at weak coupling · Ramanujan–Petersson for the waves · Lindenstrauss's step in Lean
(`LimitsAreArea`) · the coupling has to run with the scale · the object above rank 24.

**Beats.** One sentence each; each thing on screen appears when its sentence starts.

| beat | narration | builds on screen |
|---|---|---|
| 9.1 | What is not done yet. | (title) |
| 9.2 | The Yang–Mills mass gap at weak coupling. | ○ the Yang–Mills mass gap at weak coupling |
| 9.3 | Ramanujan's bound for the waves on the table. | ○ Ramanujan–Petersson for the waves |
| 9.4 | Lindenstrauss's theorem in Lean, where the next piece is the Hecke return count. | ○ Lindenstrauss in Lean: next, the Hecke return count |
| 9.5 | The coupling has to run with the scale, which is where the two big targets meet. | ○ the coupling has to run with the scale |
| 9.6 | And the object above rank twenty-four. | ○ the object above rank 24 |
| 9.7 | Every other claim in this video is a named theorem in the repository, checked by Lean, with nothing assumed beyond its three standard axioms. | "every other claim: a named theorem in the repository, checked by Lean"; the three axioms |

**Sources.** `LIVE_PROOF.md`; README "What is open" (items 1, 2, 4); big picture §1, "What is open, by name". The last
sentence: true for each claim tagged [Lean] above; the [reading] and [classical] lines are said as such in the narration.

---

## Notes for the render

- Voice: macOS `say -v Samantha -r 165`, one audio file per beat, each beat followed by 0.45 s, each scene by 1 s.
- Frames: Sage's Python with matplotlib, 1280 × 720, 24 fps; every curve computed from the formulas above.
- Numerical checks printed while rendering: roots on the circle (`| |α| − √q |`), `Δ(r±) = 0`, `|z| = 1` past full spin,
  `S(i r₊/a) = i r₋/a`, the wave's Hejhal residual, the Hecke sphere counts, the product formula, `[L : M] = 5` by counting
  points in a large box.
