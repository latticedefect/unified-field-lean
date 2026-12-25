# ModeStability: check of the statements

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. The checker did not write the module. The seven files of `Greybody/Whiting/`,
`Greybody/ModeStability.lean`, `Greybody/Phase.lean`, `Axioms/ModeStability.lean` and `notes/ModeStability.md` were read in full.

## Findings first

**No false statement, no hypothesis that hides the conclusion, and no link that fails to connect was found.** `hole_noMode_all` has exactly the
hypotheses `0 ≤ a`, `a < M`, `ω ≠ 0`, `ω − mΩ₊ ≠ 0` (type printed by Lean, below). It is not trivial: solutions with one of the two
end conditions exist and are not zero, and the theorem says that the two are never proportional (item 1). What was found is in the words.

1. **The content is not stated in its plainest form.** `NoMode` concludes `T = 0`, and the module does not state what shows that this is not
   empty. Three statements were compiled outside the repository (standard axioms), for `0 ≤ a < M`, `ω ≠ 0`, every real `lam`:
   - a solution with `Asymp atTop ω 0 1` exists and is not the zero function;
   - for `ω ≠ mΩ₊`, a solution with `Asymp atBot (ω − mΩ₊) 1 0` exists and is not the zero function (from `hole_ingoing`);
   - for `ω ≠ mΩ₊` the Wronskian of any two such solutions is not zero at any `x`. This one uses `hole_noMode_all`.

   The third would be worth adding to `Greybody/ModeStability.lean`. An `example` with `0 < ω`, `ω − mΩ₊ < 0` (`M = 2`, `a = 1`) also compiled:
   the band is not empty.
2. **`ContourMode` is met only by the zero pair, and no text says so** (`Greybody/Whiting/Contour.lean:134`; for `ω > 0`, `0 ≤ a < M`). By
   `contourMode_eq_zero` every one has `L = 0`; then `Rc → 0`, `Pc → 0`, and (by hand, for `K₊ ≠ 0`) `Rc = Pc = 0`. So every theorem that
   assumes a `ContourMode` is a step of a proof by contradiction, not a fact about a function that exists. This is how such a proof has to
   look, and it is not a defect: each half of the structure is met by a nonzero solution (table below), and
   without `horizon_P` the equation of `Gw_equation` fails by a computed boundary term (test e).
3. **`notes/ModeStability.md:61`, "The phase at infinity is not linear because `PhiW − ω² ∼ (4ωK₋/d)/x`", needs `K₋ ≠ 0`.** `K₋ = 0` for
   every mode when `a = 0`, and for `a > 0` at `ω = am/(r₋² + a²)`. Then there is no `1/x` term.
4. **The explicit phase and constant are not in the statement.** The note (56) and the header of `Greybody/Whiting/Ends.lean` (15-16) give
   `θ = ωx − 2Mω log(x − r₊) + 2(K₊/d) log((2ω/d)(x − M))`. `transform_asymp_infinity` (`Ends.lean:460`) says only `∃ θ c, c ≠ 0 ∧ …`; the
   phase is `Ends.farPhase`, inside the proof. The existential does no harm: `flux_identityP` holds for every real function `θ`, so any
   `θ` and any `c ≠ 0` give `L = 0`.
5. **The decay is quoted more sharply than it is stated.** The note (54) has `≤ C t e^{−ωt}`; `Greybody/ModeStability.lean:26` has "decays like
   `e^{−ωt}`". `contour_decay` (`InfinityEnd.lean:714`) has `C t^N e^{−ωt}` with some `N`. The proof gives `N = 1`, so the note is true of the proof.
6. **Physical words that do not say they rest on `absorbed`.** `Greybody/ModeStability.lean:41` and `:176` ("the area of the hole increases
   strictly under the scattering") are about a derivative of the area along the vector `absorbed`, which is a definition. The note (70) says so;
   the two Lean texts do not. `:169`, "the hole gives energy to the wave", is about the sign of `1 − |holeR|²`.
7. **`Greybody/ModeStability.lean:144`**, "The transmission coefficient of the hole is not zero", leaves out `ω ≠ 0`, `ω ≠ mΩ₊`.
8. **Stale references.** `Greybody/Whiting/HolomorphicODE.lean:25` names `Whiting/Continuation.lean`, which does not exist (it is
   `HorizonEnd.lean`). `notes/Greybody.md:80-86` and `:114` still list `NoMode` on the band as open.
9. **The note's line 79 undersells the theorem.** It says that a solution with other behaviour at the ends "is not covered". For `ω ≠ 0`,
   `ω ≠ mΩ₊` there is no other behaviour: solutions with every pair of amplitudes exist at each end (`exists_jost_atBot`, `exists_jost_atTop`).

10. **The word "scalar" is missing.** The title of `Greybody/ModeStability.lean`, its docstring at `:99` and the note (1) say "mode stability of the Kerr hole" with
    no restriction. The equation is that of a scalar wave (`s = 0`). The Teukolsky equation for electromagnetic and gravitational waves
    (`s = ±1, ±2`), which Andersson–Ma–Paganini–Whiting treat, is not covered, and the note's list of what is not said leaves this out.

## Build and axioms

- `sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Greybody.ModeStability`: `Build completed successfully (17196 jobs).` Only the last lines
  of the log were read.
- `sh scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/ModeStability.lean`: exit 0, 52 lines, each
  `[propext, Classical.choice, Quot.sound]`. A first run printed the same 52 lines and then exited 2 with a shell syntax error in
  `scripts/lean_queue.sh` itself. The script passed `sh -n` when it was looked at afterwards; it has uncommitted changes, and was probably
  edited while that run was going.
- Scratch file outside the repository, exit 0. The same three axioms for `hole_noMode_all`, the three statements of finding 1, `hole_ingoing`,
  `flux_identityP`, `wronP_tendsto`, `eq_zero_of_asymp_atBot`, `Bogoliubov.kerr_mode`, `hole_wave_exterior`, `Continued.contour_ode`,
  `Transform.flux_hasDerivAt`, `.flux_tendsto_zero`, `.flux_tendsto_atTop`, `Ends.lapl_tendsto`, `.pref_mul_Gw`, `HorizonEnd.real_defect`,
  `.real_amplitude`, `.amp_contour`, `InfinityEnd.height_limits`, `.gronwall_from_infinity`, `.amplitudes_bounded`.
- Lean prints: `∀ {M a om m : ℝ}, 0 ≤ a → a < M → om ≠ 0 → om - m * omp M a ≠ 0 → ∀ (lam : ℝ), NoMode (Qx M a om m lam) om (om - m * omp M a)`.
- Scan of the ten Lean files for `sorry`, `axiom`, `native_decide`, `unsafe`, `admit`, `implemented_by`, `#eval`, `partial`, `opaque`, `maxHeartbeats`,
  `decide`, `instance`, `notation`, `macro`, `syntax`, `elab`, `attribute`, `Classical`, `choose`: no `sorry` and none of the others in a proof
  except `choose` at `HolomorphicODE.lean:194` and `:265`, which name the Picard primitives and the local solutions, with their properties
  proved. One attribute, `@[simp]` on `pairCoeff_apply` (`:282`). `sh scripts/forbidden-scan.sh`: `forbidden-scan: clean`.

## Is it the right object

- **`Qx`.** Derived independently in Sage from the Kerr line element: the inverse metric computed, `Σ□` on `e^{−iωt + imφ} S R` separated, giving
  `(ΔR′)′ + (K²/Δ − lam)R = 0` with `K = (r² + a²)ω − am` and `S″ + cot θ S′ − (aω sin θ − m/sin θ)² S = −lam S`. With
  `u = √(r² + a²) R` and `d/dr* = (Δ/(r² + a²)) d/dr` this is `u″ + Q u = 0` with the tree's `Qr`. All differences are 0.
- **Ingoing.** The horizon-regular coordinates are `v = t + r*`, `φ_in = φ + ∫ a/Δ dr`, and `∫ a/Δ dr = Ω₊r* + ` (regular) at `r₊`. So
  `e^{−iωv + imφ_in}` is `e^{−iωt + imφ} e^{−i(ω − mΩ₊)r*}` times a regular factor: `T e^{−iqr*}`, `q = ω − mΩ₊`, for both signs of `q`. That is
  `Asymp atBot q T 0`.
- **Outgoing.** With `e^{−iωt}`, `B e^{iωr*}` depends on `t − r*`, for both signs of `ω`. That is `Asymp atTop ω 0 B`.
- **`wave`** is `A e^{−ipx} + B e^{ipx}` (`outProfile p x = e^{ipx}`). The scan found no notation that changes it.
- `rOf` is a choice (`invFunOn`), but `tort_rOf` and `rOf_tort` prove it is the inverse of `tort` for `0 ≤ a < M`.

## The chain

T1: the same expression twice. T2: the conclusion put in by hand. T3: empty.

| Link | In plain words | T1 | T2 | T3: met by something not zero | Used by the next link as stated |
|---|---|---|---|---|---|
| `radial_system` | `u″ + Qx u = 0` gives `R′ = P/Δ`, `P′ = −(K²/Δ − lam)R` | no, change of variables | no | yes, any solution | yes, in `exists_continued` |
| `kern_radial` | `L_r kern = rhoL·kern`, no poles in `rhoL` | no; `rhoL` is a definition and the identity is proved | no | does not need a mode | yes, in `flux_hasDerivAt` |
| `kernel_identity` | `A₂κ² + A₁κ + A₀ = c·rhoL` | an identity, for every `r`; both sides are different expressions | `PhiW` sits inside `A₀`, so it is the coefficient that makes this hold. Not a cheat: it is explicit and real, and what is needed of it is proved | does not need a mode | yes, in `Gw_equation` |
| `liouville`, `solves_of_transformed` | `pref·G` solves `ũ″ + PhiW ũ = 0` if `A₂G″ + A₁G′ + A₀G = 0` | no | no | yes, any solution of the second-order equation | yes, in `transform_solves` |
| `exists_holomorphic_solution` | a holomorphic linear system on a convex open set is solvable | no | no | yes, any initial value | yes, through `exists_pair_solution` |
| `exists_continued` | every solution on the line continues to `Hdom` | no | no | yes, any solution | yes |
| `horizon_limits` | ingoing with `q ≠ 0`: `R/(it)^ξ → L`, `P − ξdR → 0`, `R`, `P` bounded, `L = 0 → T = 0` | no | no; `L = c₀ T e^{−ξ log d}`, `c₀ ≠ 0` proved in `real_amplitude` | yes, the ingoing solution (test b) | yes |
| `contour_decay` | outgoing: `\|R\| + \|P\| ≤ C t^N e^{−ωt}` for `t ≥ 1` | no | no | yes, the outgoing solution (test c) | yes |
| `Whiting.exists_contourMode` | a mode on the line gives a `ContourMode` | no | no; the six fields come from the three links above | a mode is zero, so only by zero (finding 2) | yes |
| `Gw_hasDerivAt` | derivatives in `x` under the integral | no | no | see finding 2; the proof uses only the system, `bounded` and `decay`, which the outgoing solution meets | yes |
| `Gw_equation` | the integral solves the transformed equation | no | no; `horizon_P` is used and is needed (test e) | finding 2 | yes |
| `transform_solves` | `pref·Gw 0` solves `ũ″ + PhiW ũ = 0` on the line | no | no | finding 2 | yes, in the flux identity |
| `transform_asymp_horizon` | one wave `Ã e^{−i(dω/r₊)y}` | no | no | finding 2; does not use `horizon_P` | yes |
| `transform_asymp_infinity` | one wave `cL e^{iθ}`, `c ≠ 0` | no | no; `c` has the factor `Γ(2ξ + 1)`, `Re = 1` | finding 2; does not use `horizon_P` | yes, any `θ` will do |
| `flux_identityP` | `ω(\|A\|² − \|B\|²) = q(\|C\|² − \|D\|²)` | no, constancy of the Wronskian | no; needs `Q` real, and its type is `ℝ → ℝ` | yes | yes |
| `contourMode_eq_zero` | `−ω\|cL\|² = (dω/r₊)\|Ã\|²`, so `L = 0` | no | no; `dω/r₊ > 0` from `gap_pos`, `rp_pos'` | finding 2 | yes |
| `hole_noMode_pos` | `T = 0` for `ω > 0` | no | no | yes, in the sense of finding 1 | yes |
| `Qx_neg`, `asymp_neg` | `(ω, m) ↦ (−ω, −m)`; exchange of amplitudes | bookkeeping, true for any input | no | yes | yes: `q ↦ −q`, amplitudes `T̄`, `B̄` |
| `hole_noMode_all` | `T = 0` for `ω ≠ 0` | no | no | yes, finding 1 | `hole_mode_eq_zero` |

`ContourMode` is built field by field in `Greybody/ModeStability.lean:67-75`: `ode_R`, `ode_P` from `Continued.contour_ode`; `horizon_R`, `horizon_P`,
`bounded` from `horizon_limits`; `decay` from `contour_decay`. Nothing is assumed there.

## The mathematics by hand

- **Kernel and coefficient.** In Sage, with `r±` symbolic: `(𝒟² + PhiW)(pref·kern)/(pref·kern) − c(x)(L_r kern)/kern = 0`, with
  `K̃² = ω²(x² − r₋²)² + (4ωK₋/d)(x − r₋)²(x − r₊)`. So a transform with vanishing boundary terms does solve the radial equation with `K̃²` for `K²`.
- **Against the literature.** The kernel and the prefactor are those of Shlapentokh-Rothman, (2.4)-(2.5). His potential `Φ`, with
  `lam = λ + a²ω² − 2amω`, equals `PhiW`: difference 0 in Sage. The horizon value `(dω/r₊)²` and the half line `r₊ + it` for `s = 0` agree with
  Andersson–Ma–Paganini–Whiting, and so does the constant `Γ(2ξ + 1)` with both papers.
- **Horizon.** `aa = (R + P/(ξd))/(2E)`, `bb = (R − P/(ξd))E/2` satisfy a system with the bounded coefficient `Vr/(2ξd)`, because `K² − K₊²` has the
  factor `r − r₊`, and `|E^{±1}|` is bounded because `ξ` is imaginary. Gronwall on a segment of length `≤ 2t` changes the amplitudes by `O(t)`. `q ≠ 0`
  is used (division by `ξ`). Not circular.
- **Far end.** `b`, `c` have a coefficient `O(|r|⁻²)`: `x′(Q − ω²)` has no `1/r` term, because the logarithm is in the tortoise coordinate. At fixed height
  the limits `2iωB`, `0` come from the real ray; then `e^{2ωt}c` is of the size of `b`, uniformly in `t`, because `Im x − Im r` is bounded. This gives
  `R = O(e^{−ωt})`. `c → 0` at every height is where "outgoing" is used. Not circular.
- **Convergence.** For `x ≥ r₊` the kernel is `O(e^{−ωt})` on the contour (`2ω(x − r₋)/d ≥ 2ω`), and the mode decays too, so the bound at `x = r₊` is uniform.

## Numbers (a test, not a proof; printed only)

`M = 1`. Taylor and Frobenius series for the radial system in the complex plane, 45 digits; the outgoing solution from its series at `r = 500`. A first run had
too long a step for the outgoing solution (its flux test failed) and its outgoing rows were discarded; the ones below pass the flux test.
`|A|`, `|B|`: amplitudes at infinity of the ingoing solution with `T = 1`.

| `a, ω, m, lam` | `q` | `\|W\|` | `\|A\|` | `\|B\|` | `\|B/A\|` | `\|A\|² − \|B\|² − q/ω` |
|---|---|---|---|---|---|---|
| 0.9, 0.25, 1, 2 (band) | −0.06339 | 9.35414 | 18.70828 | 18.71506 | 1.00036219 | −1e-42 |
| 0.9, 0.5, 2, 6 (band) | −0.12679 | 88.71067 | 88.71067 | 88.7121 | 1.00001611 | 1e-42 |
| 0.5, 0.1, 1, 2 (band) | −0.03397 | 14.17097 | 70.85484 | 70.85724 | 1.00003384 | −3e-42 |
| 0.9, 0.4, 1, 2 | 0.08661 | 1.902839 | 2.378549 | 2.332591 | 0.98067822 | 2e-42 |
| 0.9, 0.3, −1, 2 | 0.61339 | 0.8811361 | 1.46856 | 0.3346946 | 0.22790667 | 6e-42 |
| 0.5, 0.3, 1, 2.5 | 0.16603 | 2.279455 | 3.799091 | 3.725543 | 0.98064076 | 2e-42 |
| 0, 0.3, 1, 2 | 0.3 | 0.8299428 | 1.383238 | 0.955692 | 0.69090934 | 3e-43 |

- **(a)** Kernel identity at 40 random `x > r₊` and complex `r` for each mode: largest relative error 4e-46.
- **(b)** Ingoing solution, first row, `t = 1e-2, 1e-4, 1e-6`: `R/(it)^ξ` = 0.597067 + 0.013283i, 0.590168 + 0.000133i, 0.590099 + 0.0000013i, so `L ≈ 0.5901 ≠ 0`
  (`1/√(r₊² + a²)`); `|P − ξdR|` = 9.1e-3, 9.0e-5, 9.0e-7. The same pattern in all seven. It grows along the contour: `|R|` = 9.2, 28.6, 235, 2094 at
  `t = 5, 10, 20, 30`.
- **(c)** Outgoing solution, first row, `t = 1, 5, 10, 20, 30`: `|P| e^{ωt}/t` = 4.855, 0.478, 0.255, 0.174, 0.152 and `|R| e^{ωt}/t` = 2.06, 0.035, 0.0067, 0.0014,
  0.00058: within `contour_decay`. At the horizon `|P − ξdR| → 22.006034 ≠ 0`, which is `2|ξdβ (it)^{−ξ}|`, `β` the amplitude of `(it)^{−ξ}`. Not zero in any of the seven.
- **(d)** The Wronskian column: not zero in any of the seven. `|B/A| > 1` in the band rows only.
- **(e)** For the outgoing solution, `A₂G″ + A₁G′ + A₀G` at `x − r₊ = 0.5, 2, 6` is not zero (0.07 to 0.97 of its largest term). It equals the boundary term
  `−c(x)·2ξdβ·[kern/(it)^ξ]_{t=0}` to a relative error of at most 1.4e-15 in all 21 cases. First row, `x − r₊ = 2`: both are 0.5719695 − 0.0116353i. So the equation
  fails exactly by the term that `horizon_P` removes.
- **(f)** `PhiW(r₊)` against `(dω/r₊)²`: 0.02303835 both in the first row, equal in all seven. `x(PhiW − ω²)` at `x = 1e8`: −0.7088315 against `4ωK₋/d = −0.7088315`;
  for `a = 0`, −2e-8 against 0 (finding 3).

## What was tried in order to break it

- `a = 0`: the tree has `1/(2κ₋) = 1/0 = 0`, which is the right coefficient there. `K₋ = 0` and the seventh run cause no trouble.
- `ω < 0`, `m < 0`, `m` not an integer, `lam` of any sign: nothing in a statement or a proof depends on them beyond the listed hypotheses.
- An empty `NoMode`: excluded by finding 1. A complex or badly signed transformed equation: `PhiW` is real by its type, and `dω/r₊ > 0` for `ω > 0`.
- The existentials for `θ`, `c`, `L`, `C`, `N`: each is used only through what its statement gives.
- The point `t = 0`: `Gw_equation` sets the flux to 0 there by `Function.update`, and proves the limit from the right to match; the value is not assumed.
- `Hdom`: it contains neither `r₊` nor `r₋`, and both logarithms are on their principal branch on it, so `(it)^ξ` on the contour is the continuation of
  `(r − r₊)^ξ` on the real ray. The numerical continuation agrees with `L`.

## Not checked

- `Bogoliubov.kerr_mode`, `Tortoise.lean`, `Jost.lean`: used and in part read, taken from their own checks. The radial equation was derived again, above.
- Whiting's paper of 1989 was not looked at. The other two were read on ar5iv through a fetching tool that answers questions about the page: statements,
  formulas and outline of the proof, not every line.
- Whether the literature covers every real `lam`: Shlapentokh-Rothman takes `lam` from the angular eigenvalue and `m` an integer. The Lean theorem is for all real
  `lam`, `m`, and its proof uses nothing about them.
- The converse part of finding 2 (`L = 0` gives `Rc = Pc = 0`) is by hand, not in Lean.
- `a = M`, `ω = mΩ₊`, `ω = 0`, complex `ω`, decay in time: not in the module, and the note says so. Spin other than 0: finding 10.
- The build log above its last lines, and the note's section "Search".
