Turok, Boyle, *Gravitational entropy and the flatness, homogeneity and isotropy puzzles*, arXiv:2201.07279 (v1, 18 Jan 2022); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2022_turok_boyle_gravitational_entropy_flatness_puzzles_2201.07279.txt` (436 lines, whole).

## Read in full against the tree, 2026-12-28

**The text copy.** Equations (1)–(5) survive; (2), (4) and (5) are broken across lines and legible. Table I (the six
instantons: scale factor, `N`, `S_g/S_Λ`, `m`, branch points `z±`) survives as a scramble of fragments; the caption and the
`m` and `z±` columns are legible, the closed forms for `S_g/S_Λ` only partly (`(1 + m)E(1 − m) − 2mK(1 − m)` over
`(1 + m)^{3/2}`, and its CW⁻ analogue `2(1 + m)E(m) − (1 − m)K(m)`). Figures 1–4 are absent; their captions survive.
Footnote [26] (the entropy density approximation) is cut.

### (a) What the paper does

**Setting.** FRW (1) `ds² = a²(t)(−n²dt² + γ_ij dxⁱdxʲ)` with lapse `n`, compact space (`S³` for `κ > 0`, a compact
quotient of `H³` for `κ < 0`), radiation `ρ_r = L_Pl⁻² r/a⁴` and dark energy `ρ_Λ = L_Pl⁻²λ`. The partition function
`Z = Tr ∫dn e^{−iHn} = e^S` counts states because `H = 0`; tracing the conformal radiation at temperature `T` gives
`Z = e^{S_r} Tr_g ∫dn e^{−i(H_g + U_r)n}`, with the radiation entropy `S_r` as the control parameter.

**Derived.**
- (2) the exponent `iS/ħ = iL_Pl⁻²V∫dt(−3ȧ²/n + n(3κa² − λa⁴ − r))`, odd under `n → −n`. Equations of motion (3a)
  `3(ȧ/n)² + 3κa² − λa⁴ = r`, (3b) `3ä/n² + 3κa − 2λa³ = 0`. The Einstein static universe at `κ > 0`, `r = r_s = 9κ²/4λ`.
  Lorentzian classes `L±_a` (above the potential) and, for `κ > 0`, `r < r_s`, the inner `L+_i` and outer `L+_o`.
- Two Euclidean rotations: W (`n = −iN`) gives instantons only for `κ > 0`, `r ≤ r_s`; CW (`n = −iN` and `a = ib`) gives
  them for all `κ` and all `r, λ > 0`. CW follows from their bang boundary conditions: `a` is odd, so it becomes imaginary
  under rotation about `t = 0`. A positive exponent needs `N > 0` in the first case and `N < 0` otherwise.
- Table I: the instantons are Jacobi functions periodic in `t` with period one; `m/(1 + m)² = λr/(3κ)²`, with
  `m = e^{−α}` for `0 < r ≤ r_s` and `m = e^{iθ}` for `r ≥ r_s`.
- (4) after `a = cz` with `z₊z₋ = 1`, `iS ∝ ∮dz √((z² − z₋²)(z² − z₊²))`, a closed contour; the contour can be moved to
  run between two branch points, so `iS` is a period. The branch points annihilate at `r = r_s` (`S_g = 0`: the ESU has no
  horizon) and then move apart on the unit circle, to `e^{±iπ/4}` as `r → ∞`. The `t`-plane torus and the `z`-sphere
  torus are identified (Fig. 3).
- Flat limit: `b(t) = (r/λ)^{1/4}e^{−iπ/4} sn(2K(½)e^{iπ/4}t, −1)`, and the Euclidean `b(t)` is the same function as the
  Lorentzian `a(t)` ("self-dual"). (5) `S_g ≈ CVr^{3/4}λ^{−1/4}L_Pl⁻² ≈ DS_rS_Λ^{1/4}`, `S_Λ = 24π²λ⁻¹L_Pl⁻²`,
  `C = 8K(½)/√3 ≈ 8.56`, `D = 2^{1/4}Γ(¼)²/(3^{3/4}π) ≈ 2.18`.
- Perturbations: tensors and scalars (even, so real under CW) and conformal perturbations `δb` all give `iS^{(2)} ≤ 0`
  with `N < 0`, a zero mode at `r = r_s`.

**Proposed / interpreted.** `iS/ħ` as gravitational entropy; the most probable universe is flat (curvature term at most
1% when `S_g ≈ 1000 S_Λ`, Fig. 4), homogeneous and isotropic; two Euclidean descriptions (radiation and gravity) for a
far-from-equilibrium ensemble; the link to Penrose's Weyl curvature hypothesis and Newman's conformal Cauchy problem.
**Open:** the Lorentzian ensemble; non-conformal matter, massive fields, black holes.

### (b) The overlap table

| Paper | What it says | The library: name, `file:line`, statement | Relation | Difference |
|---|---|---|---|---|
| (3a) | `3ȧ² + 3κa² − λa⁴ = r` (`n = 1`) | `RH.GravityLaw.Friedmann.constraint_iff_turning`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:33`: "`Constraint Λ K r a t ↔ deriv a t ^ 2 = turning Λ K r (a t ^ 2) / 3`" | same statement | the Lean also derives it from the Einstein tensor (`einstein_iff_turning`, `:40`); the lapse `n` is gauge-fixed to 1 |
| (3b) | `3ä + 3κa − 2λa³ = 0` | `RH.GravityLaw.Friedmann.IsUniverse.deriv_deriv`, `Friedmann.lean:51`: "`deriv (deriv a) t = a t * (2 * Λ * a t ^ 2 - 3 * K) / 3`" | same statement | — |
| ESU, `r_s = 9κ²/4λ` | Einstein's static universe at `κ > 0`, `r = r_s` | `RH.GravityLaw.Friedmann.static_universe_iff`, `Friedmann.lean:82`: "`(∃ c : ℝ, c ≠ 0 ∧ IsUniverse Λ K G ρ₀ (fun _ => c) univ) ↔ 0 < Λ ∧ 0 < K ∧ (3 * K) ^ 2 = 4 * Λ * radConst G ρ₀`"; `static_value`, `:102`: "`c ^ 2 = 3 * K / (2 * Λ)`" | same statement | — |
| Fig. 1 i), `L±_a`, `L+_i`, `L+_o` | above the potential no turning; inner recollapses, outer bounces | `close_to_flat_universe_iff`, `Friedmann.lean:125`; `far_from_flat_universe_iff`, `:167`: "`(4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 ↔ Bounces Λ K G ρ₀) ∧ (4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 ↔ Recollapses Λ K G ρ₀)`" | same statement | the Lean's hypotheses are `Λ, K > 0`; `κ < 0` (always above the potential) is not stated |
| CW rotation, `a = ib`, `n = −iN` | the rotation that gives instantons for every `κ` | `RH.FriedmannBilliard.pt_flip`, `Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean:178`: "`pt lam (-κ) r = -(starRingEnd ℂ) (pt lam κ r)`" | same object, different statement | in (3a), `a = ib`, `n = −iN` gives `3(ḃ/N)² = λb⁴ + 3κb² + r`: the CW instanton of `(λ, κ, r)` solves the Lorentzian equation of `(λ, −κ, r)`. The Lean has only what `κ ↦ −κ` does to the root (reflection in `Re z = 0`); no Lean of the rotation itself (new) |
| Table I caption | `m/(1 + m)² = λr/(3κ)²`; `m = e^{−α}` for `r ≤ r_s`, `m = e^{iθ}` for `r ≥ r_s` | `RH.HartnollTurok.turokX_cay`, `Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean:67`: "`turokX (cay s) = 1 / lap 2 s`"; `turok_eq6_wdw`, `:159`: "`turokX (cay s) = … ∧ ((3 * κ) ^ 2 < 4 * lam * r ↔ s.re = 1 / 2 ∧ s.im ≠ 0) ∧ (4 * lam * r < (3 * κ) ^ 2 ↔ s.im = 0 ∧ s.re ≠ 1 / 2)`"; `RH.SpinHalf.turok_swap_conj`, `SpinHalf.lean:216`: "`1 / m = (starRingEnd ℂ) m ↔ ‖m‖ = 1`" | same statement | with `s = m/(1 + m)`, `m/(1 + m)² = s(1 − s)`: the paper's parametrisation is the tree's `lap 2` under `cay⁻¹`. `r ≥ r_s` is close to flat, `|m| = 1`; `r ≤ r_s` is far from flat, `m` real |
| (4), the integrand | `√((z² − z₋²)(z² − z₊²))`, `z₊z₋ = 1`, on a closed cycle | `RH.AeonCurve.Epoch`, `Vendor/Whole/Dec25/AeonCurve/Crossover.lean:56`: "`Epoch (K x y : F) : Prop := y ^ 2 = x ^ 4 - K * x ^ 2 + 1`"; `constraint_iff_epoch`, `Vendor/Whole/Dec25/AeonCurve/Epochs.lean:34` (units `Λc⁴ = r`) | same object, different statement | the paper's normalisation `z₊z₋ = 1` is the tree's `λ = r`; then the integrand is `y` on `y² = z⁴ − Kz² + 1` with `K = z₊² + z₋²`, `K² = (3κ)²/(λr)` (new). `S_g` is a period of the second-kind differential `y dz`; the tree has no period integrals |
| Fig. 3 | the `t`-plane torus and the `z`-sphere torus are one torus | `RH.AeonCurve.exists_epoch`, `Crossover.lean:227`: "`P = 0 ∨ P = scri K ∨ ∃ p : {p : F × F // Epoch K p.1 p.2}, epochPoint p.2 = P`"; `epochPoint_injective`, `:259` | same statement | the Lean is algebraic: every point of the curve is an epoch `(a, a')` or an infinity; the paper's is the uniformisation by `t` |
| `r → r_s` | the branch points annihilate, `S_g = 0`, no horizon | `RH.SheetSwap.einstein_static_iff`, `SheetSwap.lean:151`: "`(3 * κ) ^ 2 = 4 * lam * r ↔ ∃ r₀ : ℝ, ∀ ρ, RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) ρ = (ρ - r₀) ^ 2`"; `RH.HawkingRungs.turok_cold_iff`, `Vendor/Whole/Dec22/HartnollAdelic/ThermoHalf.lean:146`: "`RH.KerrComplexTime.kp ((3 * κ / lam) / 4) (Real.sqrt (r / lam) / 2) = 0 ↔ (3 * κ) ^ 2 = 4 * lam * r`" | same object, different statement | the double root is the pinching of the paper's cycle (and the singular aeon curve `K = ±2`); the Lean's "cold" is the surface gravity of the Kerr analogue hole, not the paper's `S_g` or `T_g` |
| flat limit, `m = −1`, self-dual, `K(½)`, `Γ(¼)` | the flat Euclidean solution is the Lorentzian one; `C`, `D` carry `K(½)`, `Γ(¼)²` | `RH.CMCorners.turokX_neg_one`, `CMCorners.lean:517`: "`turokX (-1 : K) = 0`"; `RH.CMTorus.HodgeLocus.turok_zero_iso`, `Vendor/Whole/Dec27/CMTorus/JInvariant.lean:68`: the Legendre curve with `turokX m = 0` is isomorphic to "`(PeriodPair.ofTau UpperHalfPlane.I).weierstrassCurve`"; `RH.AeonCurve.aeonCurve_zero`, `Epochs.lean:90`: "`aeonCurve (0 : ℚ) = cn 2`"; `RH.SheetSwap.corner_isogenies`, `SheetSwap.lean:125`: "`phi2 (1728 : ℚ) 1728 = 0 ∧ …`" | same object, different statement | the flat universe's torus is the square torus `E_i` (`j = 1728`); its automorphism `[i]`, `sn(iu, −1) = i sn(u, −1)`, is the CW rotation fixing the flat universe, which is the paper's self-duality (new). `K(½) = Γ(¼)²/(4√π)` is a period of `E_i`; the tree has the curve, not its periods |
| (5) | `S_g ≈ DS_rS_Λ^{1/4}`, `S_Λ = 24π²/λL_Pl²` | `RH.FabricEntropy.cardy_eq_area`, `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:199` (Cardy = `A/4` for the Kerr analogue) | analogy only | no gravitational entropy of an FRW universe, and no de Sitter entropy, in the tree |
| perturbations, `N < 0` | tensor, scalar, conformal modes lower `S_g` | none | — | — |
| "cosmologies with a horizon have a Hawking temperature" | (from 2109.06204) | `RH.KerrComplexTime.rotation_periodic`, `Vendor/Whole/Nov07/KerrComplexTime.lean:171` | analogy only | imaginary-period temperatures for holes only |

### (c) Where each answers the other

**The library answers.**
- The paper finds that one `m` labels both continuations. The algebra says why. CW is `κ ↦ −κ`, which preserves
  `x = (3κ)²/(λr)` and so the complex torus; the two rotations are two real slices of one complex curve.
- The tree's `turok_eq6_wdw` adds the dictionary `r ≷ r_s` ⇔ `s` real or on the line `Re s = ½`, with eigenvalue
  `s(1 − s) = m/(1 + m)²`.
- The flat self-duality is a symmetry of a CM torus, and the tree has that torus three ways. It is `E_i` (`turok_zero_iso`).
  It is the congruent-number curve of 2, whose only rational epoch is the bang (`flat_epochs`, Fermat; `L(E, 1) ≠ 0`,
  `flat_curveL_ne_zero`). And its sheet-swap quotient is 2-isogenous to itself (`corner_isogenies`).

**The paper has, the library lacks.** The partition function and the semiclassical exponent; the instanton table; the
periods `iS`, the constants `C`, `D`; the perturbation signs; the thermodynamic reading. In the tree the curve is there and
the integrals are not.

### (d) What is going on

This paper turns Boyle and Turok's elliptic universe into thermodynamics by integrating over a cycle of its torus. The tree
has the torus exactly, as the aeon curve `y² = z⁴ − Kz² + 1` in the paper's own normalisation `z₊z₋ = 1` (`λ = r`). It has
the trichotomy as theorems about solutions, and it has the parametrisation `m/(1 + m)² = λr/(3κ)²` as `turokX_cay`. The
paper's conformal Wick rotation is, in these terms, the map `κ ↦ −κ` on the Friedmann data. It fixes `x` and therefore the
complex curve, and it moves the universe's point by the reflection `pt_flip` in the flat wall. On that wall it maps the
universe to itself: the automorphism `[i]` of the square torus `E_i`. That is why the flat Euclidean instanton is the
Lorentzian solution, and why the lemniscatic constants `K(½)` and `Γ(¼)²` appear in `C` and `D`. The tree stops at the
curve: there is no period integral, so no `S_g`, no `S_Λ`, no `T_g`. The flat corner is, however, the one place where it
has more than the paper. Its curve is the congruent-number curve of 2, with `L(E, 1) ≠ 0` and only the bang rational.
The `AeonCurve` docstring records, as computation only, that the conformal length of the flat aeon is twice `L(E, 1)`.
Proving that one period identity in Lean would join Turok–Boyle's flat-limit constants to a central `L`-value.

## Since this reading, 2026-12-28

The entropy is now in Lean, without the radiation's: `RH.TwistedTime` (`Vendor/Whole/Dec28/TwistedTime/GravitationalEntropy.lean`) has (2) as an integral over complex time, the same on every loop (`exponent_eq`), `S_g = 0` at `r = r_s` (`entropy_static`), (5) in the flat case with `C = 8K(½)/√3` (`entropy_flat`), Fig. 4's limits (`tendsto_deSitter`, `tendsto_flat`) and, not in the paper, the first law (`first_law`) and `S_g > S_Λ ⇒` the universe never turns (`never_turns_of_deSitter_lt`). Where the tables above say there is no `S_g`, read this.

Later the same day the radiation's entropy followed (`RH.RadiationEntropy`, `Vendor/Whole/Dec28/RadiationEntropy/`): `Tr e^{−βH} = e^{S − βU}` on the three-sphere (`gas_trace`), the adiabatic invariance (`adiabatic`), (5) with the numerical factors of note [26] kept (`entropy_flat_radiation`) and with their rounding, which gives `D` (`turok_D`), Fig. 4 as a strictly rising function (`entropy_lt_iff`), and, not in the paper, `S_r⁴ > (π⁴g/720) S_Λ³` exactly when a closed universe never turns (`never_turns_iff_radiation`).
