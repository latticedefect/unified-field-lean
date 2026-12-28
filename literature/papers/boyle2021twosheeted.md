Boyle, Turok, *Two-Sheeted Universe, Analyticity and the Arrow of Time*, arXiv:2109.06204 (v1, 13 Sep 2021); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2021_boyle_turok_two_sheeted_universe_arrow_of_time_2109.06204.txt` (314 lines, whole), with `…_two_sheeted_universe_arrow_of_time.md`.

## Read in full against the tree, 2026-12-28

**The text copy.** All eighteen numbered equations survive in the `.txt`; (8) and (15) are broken across lines but legible
(`t = (α/β)m^{−1/2} ln[(dn(βη, m) − m^{1/2}cn(βη, m))/(dn(0, m) − m^{1/2}cn(0, m))]`; `p ≡ −½ + i√(3/r)k²/(2µ)`,
`γ ≡ e^{−iπ/4}(4rµ²/3)^{1/4}`). The `η*` table survives. Figures 1–3 are absent (captions survive).
`TUROK_READING.md` (2026-12-18) read this paper equation by equation; this reading agrees with it and adds the rows marked
new below.

### (a) What the paper does

**Setting.** FRW (1) with curvature `κ`, Friedmann (2), `ħ = c = 8πG = 1`. The simplest matter with the right ends:
radiation and vacuum energy, `ρ = r/a⁴ + λ`, so (3) `ȧ² = (r − 3κa² + λa⁴)/3` (`ȧ = da/dη`, conformal time).

**Derived.**
- (4) the duality: `a = 1/b` turns (3) into itself with `r ↔ λ`.
- (5)–(7) the solution `a(η) = α sn(βη, m)`, `m` either root of (6) `(1 + m)²/m = (3κ)²/(λr)`,
  `α = √(r(1 + m)/(3κ))`, `β = √(κ/(1 + m))`. Convention: for close-to-flat `(3κ)² < 4λr`, `m` complex, take the root in
  the upper half plane; for far-from-flat, `m` real, the root `m < 1`. Periods `4K`, `2iK'`; zeros at `2nK + 2n'iK'`,
  poles at `2nK + (2n' + 1)iK'`. The table of `η*` (the first pole or zero after the bang).
- The three close-to-flat cases grow from a simple zero (bang) to a simple pole (de Sitter infinity); the far-from-flat
  `κ > 0` case recollapses, and its shift by `iK'/β` is a bouncing universe (Fig. 1).
- The maximal extension is periodic with period `2η*`, odd under reflection across the bang (`η = 2nη*`) and across the
  dS boundary (`η = (2n + 1)η*`): a two-sheeted cylinder with an isometry that swaps adjacent points of the sheets and
  sends `a → −a` (Fig. 2). The conformal metric `a⁻²g` and tetrad are regular.
- (8)–(9) physical time `t = ∫a dη` is defined modulo `Δt = 2πi(α/β)m^{−1/2} = 2πi√(3/λ)`, so the system has temperature
  `T = i/Δt`, `T_dS = H/2π`, `H = √(λ/3)`: set by the residue of `a` at its pole, independent of `κ` and `r`.
- Matter: a massive scalar (10), conformally rescaled (11) `ϕ̃ = aϕ`, `µ̃ = aµ`. The symmetry demands (12)
  `ϕ̃(η) = ϕ̃(η + 2η*)` and (13a,b) `ϕ̃` even or odd across the bang and across the dS boundary. Near the bang
  (14)–(15): parabolic cylinder functions, analytic, so the reflection imposes the boundary condition (18)
  `ϕ̃(0) = ±ϕ̃(0)`, `ϕ̃'(0) = ∓ϕ̃'(0)`. Near the dS boundary (16)–(17): Bessel functions with an essential singularity, so
  no boundary condition there.

**Proposed / interpreted.** The asymmetry of boundary conditions (one at the bang, none at the dS end) as "a fundamental
new explanation" of the thermodynamic arrow of time. The lower sign of (18) for a canonical scalar (Dirichlet `ϕ̃`, Neumann
`ϕ`); tetrad `ẽ` even, `e` odd, which reproduces the 2018 results. The bang as a spacelike mirror (AdS boundary as the
timelike analogue). Remarks: (iii) dust (`∝ a⁻³`, odd under `a → −a`) does not spoil the symmetry if matter obeys (18);
(iv) massless fields are analytic at dS infinity and might quantise comoving wavenumbers; (v) a path integral over
symmetric configurations as the wavefunction of the universe. **Open:** higher-spin boundary conditions; the scalar
spectrum (deferred); the path integral.

### (b) The overlap table

| Paper | What it says | The library: name, `file:line`, statement | Relation | Difference |
|---|---|---|---|---|
| (1)–(3) | `ȧ² = (r − 3κa² + λa⁴)/3` | `RH.GravityLaw.Friedmann.einstein_iff_turning`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:40`: "`EinsteinEquation (flrw a K) Λ (8 * Real.pi * G) (radiation a K ρ₀) (slab I K) ↔ ∀ t ∈ I, deriv a t ^ 2 = turning Λ K (radConst G ρ₀) (a t ^ 2) / 3`", with `RH.SheetSwap.turning`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean:58`: "`turning (lam κ r A : K) : K := lam * A ^ 2 - 3 * κ * A + r`" | same statement | the Lean derives (3) from the Einstein tensor of `flrw a K` with a radiation fluid (hypothesis: `a` constant on no interval) |
| (3), turning points | `ȧ = 0` at the roots of the quartic | `RH.GravityLaw.Friedmann.IsUniverse.turns_iff`, `Friedmann.lean:58`: "`deriv a t = 0 ↔ turning Λ K (radConst G ρ₀) (a t ^ 2) = 0`"; `RH.SheetSwap.turning_vieta`, `SheetSwap.lean:61`: "`A₁ + A₂ = 3 * κ / lam ∧ A₁ * A₂ = r / lam`" | same statement | — |
| (4) | `a = 1/b` is (3) with `r ↔ λ` | `RH.SheetSwap.duality`, `SheetSwap.lean:88`: "`turning lam κ r A = A ^ 2 * turning r κ lam (1 / A)`"; `RH.GravityLaw.Friedmann.einstein_inversion_iff`, `…/Friedmann/Swaps.lean:168`: "`EinsteinEquation (flrw (fun t => 1 / a t) K) r 1 (radiation (fun t => 1 / a t) K Λ) (slab I K) ↔ EinsteinEquation (flrw a K) Λ 1 (radiation a K r) (slab I K)`" | same statement | the Lean proves it for the full Einstein equations (constraint and second order); `einstein_inversion_same_iff`, `Swaps.lean:190`: `1/a` solves the same equations iff `Λ = κρ₀` or `a⁴ = 1` |
| (5) | `a = α sn(βη, m)`; the time torus | `RH.CMCorners.snCurve`, `Vendor/Whole/Dec14/CMCorners/CMCorners.lean:429`: "`{ a₁ := 0, a₂ := 2 * (1 + m), a₃ := 0, a₄ := (1 - m) ^ 2, a₆ := 0 }`", `snCurve_j`, `:447`: "`(snCurve m).j = 16 * (m ^ 2 + 14 * m + 1) ^ 3 / (m * (m - 1) ^ 4)`"; `RH.AeonCurve.constraint_iff_epoch`, `Vendor/Whole/Dec25/AeonCurve/Epochs.lean:34`: "`Constraint Λ K r a t ↔ Epoch (K / s ^ 2) (a t / c) (deriv a t / (s * c))`" with `Epoch K x y := y ^ 2 = x ^ 4 - K * x ^ 2 + 1` (`Crossover.lean:56`) | same object, different statement | the Lean has the curve, not the function `sn`: no theorem that (5) solves (3). `constraint_iff_epoch` works in units `Λc⁴ = r`; its curvature is `K_e = 3κ/√(λr)`, so `K_e² = x = (3κ)²/(λr)` (new) |
| (6) | `(1 + m)²/m = (3κ)²/(λr)`, `m` either root | `RH.SheetSwap.turok_eq6`, `SheetSwap.lean:76`: "`turokX (A₁ / A₂) = (3 * κ) ^ 2 / (lam * r) ∧ turokX (A₂ / A₁) = (3 * κ) ^ 2 / (lam * r)`"; `turok_hecke`, `:39`: "`m ^ 2 - (turokX m - 2) * m + 1 = 0 ∧ (1 / m) ^ 2 - (turokX m - 2) * (1 / m) + 1 = 0`"; `turokX_inv`, `:33` | same statement | the Lean derives (6) from (3): `m` is the ratio of the two turning points `A = a²` (for `α sn`, these are `α²` and `α²/m`) |
| close/far from flat, Fig. 1 | close to flat: bang to dS, no turning; far from flat, `κ > 0`: recollapse, and a bounce | `RH.GravityLaw.Friedmann.close_to_flat_universe_iff`, `Friedmann.lean:125`: "`(3 * K) ^ 2 < 4 * Λ * radConst G ρ₀ ↔ ∀ (a : ℝ → ℝ) (I : Set ℝ), IsUniverse Λ K G ρ₀ a I → ∀ t ∈ I, deriv a t ≠ 0`"; `far_from_flat_universe_iff`, `:167`: "`(4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 ↔ Bounces Λ K G ρ₀) ∧ (4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 ↔ Recollapses Λ K G ρ₀)`"; `static_universe_iff`, `:82` | same statement | the Lean's hypotheses are `Λ, K > 0`; the Kerr-hole form `RH.SheetSwap.close_to_flat_iff` (`SheetSwap.lean:144`) is a rewriting, `turning(2ρ) = 4λ·kerrDelta` (`turning_kerr`, `:131`) |
| (6), the root convention | close to flat: `m` complex | `RH.SpinHalf.turok_swap_conj`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SpinHalf.lean:216`: "`1 / m = (starRingEnd ℂ) m ↔ ‖m‖ = 1`"; `RH.FriedmannBilliard.turokX_pt`, `Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean:223`: "`turokX (pt lam κ r / (starRingEnd ℂ) (pt lam κ r)) = (((3 * κ) ^ 2 / (lam * r) : ℝ) : ℂ) ∧ (3 * κ) ^ 2 / (lam * r) = 4 * (pt lam κ r).re ^ 2 / ((pt lam κ r).re ^ 2 + (pt lam κ r).im ^ 2)`" | ours adds to theirs | close to flat, the two turning points are complex conjugates, so `m = pt/p̄t` lies on the unit circle, the swap `m ↦ 1/m` is `m ↦ m̄`, and `x = 4cos²θ` with `θ = arg pt` |
| Fig. 2, the two sheets | the extension is odd across the bang; the isometry swapping the sheets sends `a → −a` | `RH.GravityLaw.Friedmann.einstein_sheetSwap_iff`, `…/Friedmann/Swaps.lean:121`: "`EinsteinEquation (flrw (fun t => -a (-t)) K) Λ κ (radiation (fun t => -a (-t)) K ρ₀) (slab {t \| -t ∈ I} K) ↔ EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K)`"; `exists_two_sheeted`, `…/Friedmann/Solutions.lean:107` (an odd `C²` solution through `a = 0`) | same statement | local near the bang; the Lean excludes `a = 0` from `IsUniverse` and joins the two sides by `C²` continuity |
| the sheets on the torus (new) | `a → −a` and the periodicity of `sn` | `RH.AeonCurve.epochPoint_sheet`, `Vendor/Whole/Dec25/AeonCurve/Crossover.lean:197`: "`epochPoint h + scri K = epochPoint h.sheet`"; `epochPoint_crossover`, `:164`: "`epochPoint h + bang K = epochPoint (h.crossover hx)`"; `RH.HalfTurns.epochPoint_dual`, `Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean:214`: "`epochPoint h + third K = epochPoint (epoch_dual h hx)`" | same object, different statement | the Lean's sheet map `(a, a') ↦ (−a, −a')` is translation by a 2-torsion point (`sn(u + 2K) = −sn u`); the paper's isometry `(η, a) ↦ (−η, −a)` is the reflection `u ↦ −u`, which fixes the bang. Both send `a ↦ −a`. The duality (4) is, in units `λ = r`, the translation by the third 2-torsion point |
| quotient (new) | — | `RH.SheetSwap.sheet_quotient_isogenous`, `SheetSwap.lean:101`: "`(hx : x ≠ 4) : phi2 (jSn x) (jTurok x) = 0`"; `curves_isogenous`, `:108`: "`phi2 (snCurve m).j (legendreCurve m).j = 0`" | ours adds to theirs | the time torus and its quotient by `a ↦ −a` (Legendre's curve in `A = a²`) are 2-isogenous, for every `m ≠ 0, 1` |
| (8)–(9) | `t` defined modulo `2πi√(3/λ)`, `T_dS = H/2π` | `RH.KerrComplexTime.rotation_periodic`, `Vendor/Whole/Nov07/KerrComplexTime.lean:171`: "`Complex.exp (Complex.I * κ * (τ + 2 * π / κ)) = Complex.exp (Complex.I * κ * τ)`" | analogy only | the tree reads temperatures off imaginary periods for holes, not for de Sitter; no Lean of `t(η)` or `T_dS` |
| (12)–(13), (18) | even/odd across the bang; Dirichlet `ϕ̃(0) = 0` (lower sign) | `RH.OddDirichlet.odd_fixed`, `Vendor/Whole/Dec18/TurokCmHartnollMp/OddDirichlet.lean:34`: "`(hodd : ∀ x, f (σ x) = -f x) {p : α} (hp : σ p = p) : f p = 0`" | same statement | trivially (`f(0) = −f(0)`); the Neumann half `ϕ̃'(0) = 0` and the analyticity argument (14)–(17) are not in the tree |
| AdS analogue | AdS boundary conditions (Avis–Isham–Storey, Breitenlohner–Freedman) as the timelike case | `RH.SelbergHalf.selberg_iff`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean:82` (for real `λ`, `λ > spinAxis(D)²` iff `s = spinAxis D + it`, `t ≠ 0`) | analogy only | the bottom `(D − 1)²/4` of the hyperbolic Laplacian is the Breitenlohner–Freedman number on Euclidean AdS; the tree does not state boundary conditions |
| remark (iii) | dust `∝ a⁻³` is the one term odd under `a → −a` | `RH.AeonCurve.dust_iff`, `Vendor/Whole/Dec25/AeonCurve/Epochs.lean:60`: "`(∀ x : ℝ, x ≠ 0 → x ^ 4 * ((-1 / x) ^ 4 - K * (-1 / x) ^ 2 + μ * (-1 / x) + 1) = x ^ 4 - K * x ^ 2 + μ * x + 1) ↔ μ = 0`" | same object, different statement | the Lean shows dust breaks the crossover `a ↦ −1/a`; the paper's map is `a ↦ −a`, which dust breaks too |
| the point of the table | — | `RH.FriedmannBilliard.pt`, `FriedmannBilliard.lean:42`: "`pt (lam κ r : ℝ) : ℂ := attractor (3 * κ / lam) (r / lam)`"; `walls_pt` `:110`, `billiard_pt` `:138`, `pt_duality` `:151`: "`pt r κ lam = σUnit (pt lam κ r)`", `pt_flip` `:178`: "`pt lam (-κ) r = -(starRingEnd ℂ) (pt lam κ r)`" | ours adds to theirs | see (d): exact algebra, but only the angle of `pt` is independent of the unit of `a` |

### (c) Where each answers the other

**The library answers.**
- (6) is not an independent input: `m` is the ratio of the two roots of (3) in `A = a²` (`turok_eq6`), and "either root"
  is the swap of the roots (`turokX_inv`).
- Close to flat, the roots are conjugate and `|m| = 1` (`turok_swap_conj`, `turokX_pt`); the paper's "upper half plane"
  convention is the choice between `m` and `m̄ = 1/m`.
- The trichotomy is a theorem about solutions of Einstein's equations (`close_to_flat_universe_iff`,
  `far_from_flat_universe_iff`, `static_universe_iff`).
- The paper never forms the quotient of its torus by the sheet swap. The tree proves the quotient is 2-isogenous to the
  torus (`sheet_quotient_isogenous`), with `j` a function of `x` alone on both sides (`jSn x`, `jTurok x`).

**The paper has, the library lacks.** The function `sn` and the statement that (5) solves (3); the periods, the zero and
pole lattice and `η*`; the thermal period (8)–(9); the field equations (10)–(17), the analyticity argument that fixes (18)
at the bang and none at the dS end; the arrow-of-time argument itself. READING_THERMO (2026-12-22) lists `T_dS`, `S_g`,
`T_g` as not built; that is still so.

### (d) What is going on

Boyle and Turok's universe is one binary quadratic form, `λA² − 3κA + r` in `A = a²`, and nearly everything the tree proves
on their side is a statement about it. Its two roots are the turning points; their ratio is `m`, and (6) is Vieta. Its
discriminant `(3κ)² − 4λr` is the close-to-flat / far-from-flat divide, which the tree also reads as the over- and
sub-extremal Kerr hole `M = 3κ/4λ`, `a = √(r/λ)/2`. The curve `(a, a')` is genus one, BT's time torus. The tree has it as
`RH.AeonCurve`, in units `λ = r`, with curvature `K_e = ±√x`. There `(a, a′) ↦ (−a, −a′)`, Penrose's crossover and the
duality are the translations by the three points of order two (`aeon_swaps_are_half_turns`), and the quotient by the first
is 2-isogenous to the torus. BT's own isometry is the reflection through the bang, which takes the state
`(a(η), a′(η))` to `(a(−η), a′(−η)) = (−a(η), a′(η))`. On the curve that is `(X, Y) ↦ (X, −Y)` in the Weierstrass
coordinates `X = 2(a′ + a²) − K`, `Y = 2aX` of `epochPoint`, i.e. `P ↦ −P`, which fixes the bang point and the other
points of order two. Both maps send `a ↦ −a`; the boundary condition (18) belongs to the reflection, which has fixed points.
The 2-isogeny belongs to the translation, which has none.

The reading of the universe as a point of the modular table is the classical Gauss map: a definite form
`(a, b, c) = (λ, −3κ, r)` goes to its root `pt` in `ℍ`. The wall reflections are the three generators of `PGL₂(ℤ)` acting
on forms: `b ↦ −b` (`pt_flip`), `a ↔ c` (`pt_duality`), and `(a, b, c) ↦ (a, −2a − b, a + b + c)` (`pt_reflect_half`).
The table `0 ≤ 3κ ≤ λ ≤ r` (`billiard_pt`) is Gauss reduction `|b| ≤ a ≤ c`.

Where it stops. The unit of `a` is a gauge choice. `(a, η, κ) ↦ (ca, η/c, c²κ)` is a change of coordinates, it sends
`(λ, κ, r) ↦ (λ, c²κ, c⁴r)`, and it moves `pt` to `c²·pt`. So a universe is a ray in `ℍ`, not a point. Only its angle is
physical: `x = 4cos²θ`, `m = e^{2iθ}`, `s = pt/(2 Re pt)`. The walls `3κ = λ` and `λ = r`, the corners `i` and `e^{iπ/3}`,
and the table itself depend on the unit; only the flat wall `κ = 0` does not. Fix the unit by `λ = r`, the only choice in
which the duality maps a universe to itself. Then every close-to-flat universe lies on the unit circle. There `κ ↦ −κ` is
the one reflection that acts, `λ ↔ r` is the identity, and `z ↦ 1 − z̄` leaves the slice. The physical group is `ℤ/2`, not
`PGL₂(ℤ)`. Far-from-flat universes, with real roots, are not in `ℍ` at all.

The sheet swap as a half-turn is true on the `a`-line: the Klein four-group of 2-torsion translations acts on `a` by
`w ↦ −w, 1/w, −1/w`, the π-rotations of `P¹` about three orthogonal axes. It stops at spacetime. BT's isometry is
`η ↦ −η`, a time reflection. `RH.HalfTurns.move_sheetM` (`HalfTurns.lean:133`) acts on events as a spatial rotation that
keeps `t`. The two share only the map `a ↦ −a`.
