Boyle, Turok, *Thermodynamic solution of the homogeneity, isotropy and flatness puzzles (and a clue to the cosmological constant)*, arXiv:2210.01142 (v2, 6 Oct 2022); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2022_boyle_turok_thermodynamic_solution_puzzles_2210.01142.txt` (341 lines, whole).

## Read in full against the tree, 2026-12-28

**The text copy.** Equations (1)–(21) survive; (7), (10), (12) and (18)–(19) are broken across lines and legible
(`a±± = ½[(e±) ± √(−(e±)² − 2µ̃/(e±) + 6κ̃)]`, `e± = ±(2κ̃ + z − P/z)^{1/2}`, `z = (−Q + √(Q² + P³))^{1/3}`,
`P = −(4/3)r̃ − κ̃²`, `Q = −µ̃²/2 + κ̃³ − 4κ̃r̃`). The ESU condition (7) is legible except for the grouping of one square root.
Figures 1–4 are absent; captions survive. Footnotes [28], [29] are cut.

### (a) What the paper does

**Setting.** Einstein gravity with `λ`, FRW with lapse (2), radiation `r/a⁴` and non-relativistic matter `µ/a³`;
`ħ = c = k_B = 8πG = 1`. The minisuperspace action (3) with (4) `V(a) = −λa⁴ + 3κa² − µa − r = −λ(a⁴ − 3κ̃a² + µ̃a + r̃)`.

**Derived.**
- Friedmann (5) `3ȧ² + V(a) = 0`, acceleration (6) `6ä + V′(a) = 0`.
- (7) the ESU boundary between "turnaround" universes (which reverse) and those that run from the bang to the dS
  boundary.
- (8)–(12) the general solution: `V` has four roots (9)–(10); with `m = a₂₃a₁₄/(a₁₃a₂₄)` (11a),
  `ζ = ½(λ/3)^{1/2}√(a₁₃a₂₄)` (11b), `F(ϕ, m) = ζτ + C` inverts to (12)
  `a(τ) = (a₂a₃₁ − a₁a₃₂ sn²(ζτ + C, m))/(a₃₁ − a₃₂ sn²(ζτ + C, m))`, valid also for complex roots; `C = 0` (turnaround)
  or `2iK(1 − m)`. An elliptic function with one real and one imaginary period, two poles of opposite residue;
  (13) `Δτ = ±2iK(1 − m)/ζ`.
- (14)–(16) the Gibbons–Hawking argument with `H = 0`: `e^{S_g}` counts states and
  `S_g = iV₃∫^{Δτ}dτ(−3ȧ² + V)` over a non-contractible cycle; the physical contour keeps `Re a` large and positive.
- (17) `S_g = 4√3V₃∫_{a₂}^{a₁}da√V` and the closed form (18)–(19) in `K`, `E`, `Π`. Checks: `r̃, µ̃ → 0` gives
  `S_λ = 24π²/λ`; every ESU has `S_g = 0`.
- (20) `T_g = i/Δt` from the first imaginary period of `t = ∫a dτ`: positive for turnaround universes, negative otherwise
  (ours). The second imaginary period gives `T_λ = (2π)⁻¹√(λ/3)`. For `λ < 0` no consistent contour.
- (21) `Ω_κ(a)` and its maximum at `a⁴_* − ½µ̃a_* − r̃ = 0`.

**Interpreted / proposed.** Universes with large `S_g` have small `|Ω_κ^max|`: flatness. Perturbations `h`, `ζ` are even at
the bang, so real on the imaginary axis, and lower `S_g`: homogeneity and isotropy. Taking `λ` as an ensemble parameter,
`S_g ∼ S_rλ^{−1/4}` or `Mλ^{−1/2}` grows as `λ → 0⁺`: "a tiny positive λ". **Open:** the ensemble; the meaning of
`T_g < 0`; nothing for `λ < 0`.

### (b) The overlap table

| Paper | What it says | The library: name, `file:line`, statement | Relation | Difference |
|---|---|---|---|---|
| (4)–(5) at `µ = 0` | `3ȧ² = λa⁴ − 3κa² + r` | `RH.GravityLaw.Friedmann.constraint_iff_turning`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:33`: "`Constraint Λ K r a t ↔ deriv a t ^ 2 = turning Λ K r (a t ^ 2) / 3`" | ours is a special case of theirs | the tree has no dust term in Einstein's equations |
| (6) at `µ = 0` | `6ä + V′(a) = 0` | `RH.GravityLaw.Friedmann.IsUniverse.deriv_deriv`, `Friedmann.lean:51`: "`deriv (deriv a) t = a t * (2 * Λ * a t ^ 2 - 3 * K) / 3`" | ours is a special case of theirs | — |
| (4), the dust term | `−µa` is the one odd term of `V` | `RH.AeonCurve.dust_iff`, `Vendor/Whole/Dec25/AeonCurve/Epochs.lean:60`: "`(∀ x : ℝ, x ≠ 0 → x ^ 4 * ((-1 / x) ^ 4 - K * (-1 / x) ^ 2 + μ * (-1 / x) + 1) = x ^ 4 - K * x ^ 2 + μ * x + 1) ↔ μ = 0`" | same object, different statement | the Lean: dust breaks the crossover `a ↦ −1/a`. It also breaks `a ↦ −a`, which is why this paper keeps to the contour where `Re a > 0` and drops the two-sheet picture |
| (7) | the ESU and the turnaround boundary, with dust | `RH.GravityLaw.Friedmann.static_universe_iff`, `Friedmann.lean:82`: "`… ↔ 0 < Λ ∧ 0 < K ∧ (3 * K) ^ 2 = 4 * Λ * radConst G ρ₀`"; `far_from_flat_universe_iff`, `:167`; `close_to_flat_universe_iff`, `:125` | ours is a special case of theirs | the Lean is `µ = 0`; there "turnaround" is far from flat |
| (11a) | `m = a₂₃a₁₄/(a₁₃a₂₄)`, the cross-ratio of the four roots of `V` | `RH.SheetSwap.sheet_quotient_isogenous`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean:101`: "`(hx : x ≠ 4) : phi2 (jSn x) (jTurok x) = 0`"; `RH.CMCorners.jLegendre_eq_jTurok`, `Vendor/Whole/Dec14/CMCorners/CMCorners.lean:380`: "`jLegendre m = jTurok (turokX m)`" | same object, different statement | at `µ = 0` the roots are `±√A₁, ±√A₂`, and (11a) gives `m = 4√m′/(1 + √m′)²` with `m′ = A₂/A₁`, the `m` of 2109.06204 (Landen). Then `jLegendre(m) = jSn(x)` and `jLegendre(m′) = jTurok(x)` (checked exactly for `A₂/A₁ = 1/9, 4/25, 9/49`). The two papers' moduli are those of the torus and of its sheet-swap quotient, and the Lean's `Φ₂ = 0` is the statement that they are 2-isogenous (new) |
| (12), the torus | `a(τ)` is meromorphic on a torus with two poles | `RH.AeonCurve.Epoch`, `Vendor/Whole/Dec25/AeonCurve/Crossover.lean:56`; `constraint_iff_epoch`, `Epochs.lean:34`; `exists_epoch`, `Crossover.lean:227` | same object, different statement (`µ = 0`) | the Lean has the curve `y² = x⁴ − Kx² + 1` (units `λ = r`), not the function (12) or the periods (13) |
| (13), (20) | `T_g = i/Δt` from the imaginary period; `T_λ` from the residue | `RH.KerrComplexTime.rotation_periodic`, `Vendor/Whole/Nov07/KerrComplexTime.lean:171`: "`Complex.exp (Complex.I * κ * (τ + 2 * π / κ)) = Complex.exp (Complex.I * κ * τ)`" | analogy only | the tree's temperature-from-period statements are for holes; `T_g`, `T_λ` are not in Lean (READING_THERMO, 2026-12-22: "Not built: `S_g = 0`, `T_dS`, `T_g`"; still so) |
| (14)–(19) | `S_g = 4√3V₃∫√V da`, closed form, `S_λ = 24π²/λ`, ESU `S_g = 0` | `RH.GravityLaw.AdsHole.action_euclid`, `Vendor/Whole/Dec24/GravityLaw/AdsHole/Action.lean:178` (the Euclidean action of the AdS black hole over its thermal circle) | analogy only | same method (Euclidean action over an imaginary period), a different spacetime; no FRW `S_g` in the tree |
| ESU, `S_g = 0` | horizon-free, the cycle pinches | `RH.SheetSwap.einstein_static_iff`, `SheetSwap.lean:151` (a double root: `kerrDelta … = (ρ − r₀)²`); `RH.HawkingRungs.turok_cold_iff`, `Vendor/Whole/Dec22/HartnollAdelic/ThermoHalf.lean:146` | same object, different statement (`µ = 0`) | the Lean gives the double root and the zero surface gravity of the Kerr analogue, not `S_g` |
| "clue to Λ" | `S_g` grows as `λ → 0⁺`; no thermodynamics for `λ < 0` | `RH.VacuumUniverse.vacuum_universe`, `Vendor/Whole/Dec21/FrontierDeSitter/VacuumUniverse.lean:69` (a local minimum of the reference potential with `6.96/10³⁵ < λ < 7.04/10³⁵`) | same object, different statement | the tree certifies one positive `λ` from its flux potential, with Hubble rate `4.8·10⁻¹⁸` (`hubble`, `:29`); the paper weighs an ensemble of `λ`. Neither bears on the other |
| (21) | `Ω_κ` and its maximum | none | — | — |

### (c) Where each answers the other

**The library answers.** The paper's modulus (11a) and the 2021 paper's modulus (6) are different numbers for the same
universe. For `µ = 0` they are related by Landen's transformation; one is the modulus of the time torus and the other of its
quotient by `a ↦ −a`. The tree proves the two tori are 2-isogenous (`sheet_quotient_isogenous`, `curves_isogenous`) and
gives their `j`-invariants as functions of `x = (3κ)²/(λr)` alone (`jSn`, `jTurok`). So the two papers' elliptic functions
are one isogeny apart, and the gravitational entropy (a period of the torus) and the 2021 sheet structure (the quotient) sit
on the two ends of it.

**The paper has, the library lacks.** Everything with dust: the quartic with an odd term, the ESU condition (7), the
solution (12), and the general periods. Everything thermodynamic: `S_g` (17)–(19), `T_g`, `T_λ`, `S_λ`, `Ω_κ^max`, and the
perturbation signs.

### (d) What is going on

This paper is the dust-bearing version of the elliptic universe, and the tree sits at its `µ = 0` edge. There it has the
Friedmann quartic, the trichotomy and the ESU as theorems about Einstein's equations. It has the curve, as the aeon curve
in the self-dual normalisation, and the sheet-swap quotient with its 2-isogeny. The paper's new modulus, the cross-ratio
of the four roots, is the modulus of the torus itself. The 2021 paper's `m` is the modulus of the quotient by `a ↦ −a`.
The tree's `Φ₂(jSn x, jTurok x) = 0` is the identity that links them, which the papers never state. Dust is exactly what
ends the tree's reading. The term `−µa` is odd, so the sheet swap is no longer a symmetry of `V`. `dust_iff` proves the
same for Penrose's crossover. Boyle and Turok respond by abandoning the second sheet and integrating only where `Re a > 0`.
Past `µ = 0` the curve still has its four points of order two, and translation by them still acts on `a` by Möbius maps that
pair the roots of `V`. Those maps are no longer `a ↦ −a`, `c/a`, `−c/a`, so they are no longer sheet swap, duality and
crossover. The thermodynamics (`S_g`, the sign of
`T_g`, the preference for small `λ`) is a statement about periods, and the tree has no period integrals of these curves.

## Since this reading, 2026-12-28

At `µ = 0` the entropy (16) is now in Lean: `RH.TwistedTime` (`Vendor/Whole/Dec28/TwistedTime/GravitationalEntropy.lean`) has the action around the loop, the same on every line of imaginary time (`exponent_eq`), the two checks (`tendsto_deSitter`, `entropy_static`), Figs. 2 and 4 read together (`entropy_strictAnti`) and the signs of `T_g` from a first law (`temperature_neg`, `temperature_pos`), with the loop in conformal time where (20) has ordinary time. As printed, (20) `T_g = i/Δt` has the opposite sign to (15), `Δt = −i/T`; the text's signs are those of (15). Where the tables above say there is no `S_g`, read this.
