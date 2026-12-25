# ModeStability: no mode of the Kerr hole on the real axis (scalar wave)

Lean: `Greybody/ModeStability.lean` (the join and what follows for the hole) and `Greybody/Whiting/`: `Kernel`, `HolomorphicODE`,
`Contour`, `HorizonEnd`, `InfinityEnd`, `Transform`, `Ends` (3,605 lines in all). Namespaces `RH.GravityLaw.Greybody` and
`RH.GravityLaw.Greybody.Whiting`. No named Prop is a hypothesis.

Tom, 2026-12-24: "yea lets try bth", to the two open items of the Greybody module, the extremal hole (`notes/Extremal.md`) and
`NoMode` on the superradiant band. This note is the second.

## The statement

```lean
theorem hole_noMode_all (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    NoMode (Qx M a om m lam) om (om - m * omp M a)
```

`NoMode Q ω q` (`Greybody/Line.lean`): a solution of `u″ + Q u = 0` on the line with `u ~ T e^{−iqx}` at `−∞` (ingoing at the
horizon) and `u ~ B e^{iωx}` at `+∞` (outgoing at infinity), derivatives included, has `T = 0`. `Qx M a om m lam` is the radial
coefficient of the Kerr hole in the tortoise coordinate (`Greybody/Potential.lean`; by `Bogoliubov.kerr_mode` its solutions are the
separated solutions of the wave equation on `kerrBL M a`). `m` and `lam` are arbitrary real numbers. `Greybody.lean` had this only
for `ω (ω − mΩ₊) > 0`, from the sign of the flux (`hole_noMode`). On the band `ω (ω − mΩ₊) < 0` the flux identity
`−ω |B|² = (ω − mΩ₊) |T|²` has a solution with `T ≠ 0`, so another argument is needed.

`hole_mode_eq_zero`: such a solution is identically zero. `hole_wronskian_ne_zero`: the plainest form. The solution that is
ingoing at the horizon with unit amplitude and the one that is outgoing at infinity with unit amplitude both exist (`hole_ingoing`,
`hole_outgoing`), and their Wronskian is not zero at any point. So the statement is not empty: it is the nonvanishing of a number
attached to two solutions that exist.

## Search

One Opus pass over the whole tree (the same pass as `notes/Extremal.md`) for mode stability, Whiting, confluent Heun, Frobenius,
integral transforms of the radial equation, quasinormal: no theorem beyond `noMode_of_pos`. Usable Lean found: `Bogoliubov/Gamma.lean`
(`gammaLaplace`, a parametric integral), `HartnollAdelic/BesselUnique.lean` (`whitSol_zero`), `Greybody/Line.lean`
(`eq_zero_of_asymp_atBot`). Each builder searched again for its own step: no linear ODE in the complex domain, no Watson lemma
(nearest: `RH.Shot.besselKernel_tendsto_Gamma`, for the Bessel kernel only), no complex tortoise coordinate in the tree. In Mathlib
at the pin: `Convex.exists_forall_hasDerivWithinAt` (primitives of holomorphic functions on convex sets), `hasDerivAt_tsum_of_isPreconnected`,
`norm_le_gronwallBound_of_norm_deriv_right_le`, `ODE_solution_unique_of_mem_Ioo`, `Complex.Gamma_eq_integral`.

The published proofs: Whiting (1989, `Im ω > 0`), Shlapentokh-Rothman (arXiv:1302.6902, real `ω`), Andersson–Ma–Paganini–Whiting
(arXiv:1607.02759, real `ω`, with the contour rotated so that the transform converges absolutely). The route here is the third. The
two papers were read on ar5iv by a fetching agent (SR's appendices and the end of its Lemma 6.1 not read); the formulas used were
re-derived, not copied: the kernel identity and the closed form of the transformed coefficient by hand and then in Sage and in Lean.

## The route, and where each step is

`r± = rp, rm`, `d = r₊ − r₋`, `K(r) = (r² + a²)ω − am`, `K± = K(r±)`, `ξ = −iK₊/d`, `η = iK₋/d`, `Δ = (r − r₊)(r − r₋)`. First `ω > 0`.

| Step | Lean | What it says |
|---|---|---|
| The radial system | `radial_system`, `rOf_hasDerivAt` (`Kernel`) | `u″ + Qx u = 0` is `R′ = P/Δ`, `P′ = −((K² − lam Δ)/Δ) R` for `R = u/√(r² + a²)`, `P = ΔR′` |
| The kernel | `kern`, `kern_hasDerivAt`, `kern_radial`, `kern_hasDerivAt_x` | `kern = e^{(2iω/d)(x − r₋)(r − r₋)} (r − r₋)^η (r − r₊)^ξ e^{−iωr}`; the radial operator multiplies it by a polynomial `rhoL` |
| The kernel identity | `kernel_identity`, `liouville`, `solves_of_transformed` | the operator in `x` on `pref·kern` is `c(x)·pref·L_r kern`; the transformed coefficient is `PhiW = K̃²/(x² + a²)² − pot`, `K̃² = ω²(x² − r₋²)² + (4ωK₋/d)(x − r₋)²(x − r₊)` |
| Why the band disappears | `KtSq_horizon`, `PhiW_horizon`, `horizon_freq_mul_pos` | `K̃(r₊)² = (2Mωd)²`: the horizon frequency of the transformed equation is `dω/r₊`, of the sign of `ω` |
| Holomorphic linear systems | `exists_holomorphic_solution`, `holomorphic_solution_unique`, `norm_sub_le_of_segment` (`HolomorphicODE`) | existence, uniqueness and a Gronwall bound on a convex open set |
| Continuation | `exists_continued` (`HorizonEnd`) | a solution on the line continues to `Hdom`, a convex set containing the real ray and the contour `r₊ + it` |
| Horizon end of the contour | `horizon_limits` | for an ingoing solution, `R/(it)^ξ → L` with `L = 0 → T = 0`, and `P − ξdR → 0` |
| Far end of the contour | `contour_decay` (`InfinityEnd`) | for an outgoing solution, `‖R‖ + ‖P‖ ≤ C t^N e^{−ωt}` on the contour for some `N` (the proof gives `N = 1`) |
| The transform | `Gw`, `Gw_hasDerivAt`, `Gw_equation`, `transform_solves` (`Transform`) | `G(x) = ∫ kern(x, r₊ + it) R i dt` converges, and `pref·G` solves `ũ″ + PhiW ũ = 0` on the line (two integrations by parts; the boundary terms vanish by the two rows above) |
| Its two ends | `transform_asymp_horizon`, `transform_asymp_infinity`, `Ends.watson` (`Ends`) | one ingoing plane wave of frequency `dω/r₊` at the horizon; one outgoing wave at infinity with some phase `θ` and amplitude `c·L`, `c ≠ 0` (Watson's lemma); the statement is existential, and in the proof `θ` is `Ends.farPhase`, `ωx − 2Mω log(x − r₊) + 2(K₊/d) log((2ω/d)(x − M))` |
| The conclusion | `contourMode_eq_zero` | `flux_identityP` for `ũ`: `−ω |cL|² = (dω/r₊) |Ã|²`, both frequencies positive, so `L = 0` |
| The join | `Whiting.exists_contourMode`, `hole_noMode_pos` (`ModeStability`) | `L = 0 → T = 0` |
| `ω < 0` | `Qx_neg`, `asymp_neg`, `hole_noMode_all` | conjugation: `(ω, m) ↦ (−ω, −m)` leaves `Qx` unchanged |

When `K₋ ≠ 0` the phase at infinity is not linear, because `PhiW − ω² ∼ (4ωK₋/d)/x`: the transformed equation has a Coulomb tail.
(`K₋ = 0` for every mode when `a = 0`, and for `a > 0` at the one frequency `ω = am/(r₋² + a²)` for each `m`; then there is no `1/x`
term.) `flux_identityP` holds for every real function `θ`, so any phase and any `c ≠ 0` give the conclusion. The flux identity
with a phase (`Greybody/Phase.lean`, written for the extremal hole) is what makes the last step possible without constructing
solutions of the transformed equation.

## What follows for the hole (`ModeStability.lean`), with no hypothesis

For `0 ≤ a < M`, `ω ≠ 0`, `ω ≠ mΩ₊`, real `m`, `lam`: `exists_hole_scattering_all` (the scattering solution exists),
`hole_coeff_all`, `hole_coeff_unique_all` (`holeR`, `holeT` are its coefficients, uniquely), `holeT_ne_zero`, `greybody_eq_all`;
`holeR_gt_one` (`|holeR| > 1` on the band `0 < ω < mΩ₊`), `holeR_lt_one` (above the threshold), `greybody_neg_on_band`;
`hole_area_increases_all` (the derivative of the area along `absorbed`, with the hole's own coefficient, is positive).

## What the theorems do not say

- Complex frequencies: nothing about `Im ω ≠ 0` (Whiting's original theorem, quasinormal modes).
- The extremal hole `a = M`: the transformation divides by `d = r₊ − r₋`. `Extremal.lean` keeps `NoModeP` as a hypothesis on its band
  (literature: Teixeira da Costa, arXiv:1910.02854).
- The thresholds `ω = mΩ₊` and `ω = 0`.
- The angular equation: `lam` is any real number. Nothing is proved about the spheroidal eigenvalues, and no use is made of them.
- The Teukolsky equation for spin `±1`, `±2` (electromagnetic and gravitational perturbations), which Andersson–Ma–Paganini–Whiting
  also treat: the equation here is the scalar wave's.
- A mode is defined by `Asymp`: limits of `u − wave` and of `u′ − wave′`. For `ω ≠ 0`, `ω ≠ mΩ₊` this leaves nothing out: solutions
  with every pair of amplitudes exist at each end (`exists_jost_atBot`, `exists_jost_atTop`), so every solution has amplitudes.
- `ContourMode` is the hypothesis of a proof by contradiction. By `contourMode_eq_zero` every one has `L = 0` (and then, by hand, the
  pair is zero), so `transform_solves` and the theorems of `Ends` are steps of the argument, not facts about a function that exists.
  Each half of the structure is met by a nonzero solution (`horizon_limits` by the ingoing one, `contour_decay` by the outgoing one).
- Decay of solutions of the wave equation in time: this is a statement about separated solutions of real frequency only.
- The values of `holeR`, `holeT`.

## Build

`sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Greybody.ModeStability`: "Build completed successfully (17196 jobs)".
`Axioms/ModeStability.lean`: 54 lines, each `[propext, Classical.choice, Quot.sound]`. `sh scripts/forbidden-scan.sh`:
`forbidden-scan: clean`; no `sorry`, `axiom`, `native_decide`, `unsafe`, `admit`, `implemented_by`, `#eval` in the files. No
`maxHeartbeats` is raised.

`Contour.lean` and `ModeStability.lean` were written in this session; `Kernel`, `HolomorphicODE`, `HorizonEnd`, `InfinityEnd`,
`Transform`, `Ends` each by one Opus agent to a brief that opened with the search rule, listed the hits, and fixed the names and
statements of the targets. The seven targets that carry the proof (`kernel_identity` with `solves_of_transformed`,
`exists_holomorphic_solution`, `exists_continued`, `horizon_limits`, `contour_decay`, `transform_solves`, `contourMode_eq_zero`)
came back with the statements of the briefs, unchanged. Differences in the proofs: `HolomorphicODE` sums Picard increments using
Mathlib's primitive on convex sets instead of differentiating under the integral; `InfinityEnd` uses the amplitudes
`b = e^{−iωx}(υ′ + iωυ)`, `c = e^{iωx}(υ′ − iωυ)` and a monotone quantity along horizontal rays instead of integral equations;
`HorizonEnd` defines `E = exp(ξ(Log(r − r₊) − Log(r − r₋)))`. The case `a = 0` needed no separate treatment in any file.

## After the check

The independent check is `notes/ModeStability.verify.md` (one Opus agent that did not write the module, briefed with Tom's "just make
sure its not trivial" as three tests: same expression twice, true by construction, vacuous). It found no false statement, no
hypothesis that hides the conclusion and no link that fails to connect; Lean prints `hole_noMode_all` with exactly the hypotheses
`0 ≤ a`, `a < M`, `ω ≠ 0`, `ω − mΩ₊ ≠ 0`. It derived the radial equation from the Kerr metric independently (it is `Qx`), checked the
kernel identity and the transformed coefficient in Sage (the coefficient is Shlapentokh-Rothman's potential), and ran seven modes
numerically, three on the band: the Wronskian is nonzero in all seven, `|R| > 1` only on the band, and for the outgoing solution
the transformed equation fails by exactly the boundary term that `horizon_P` removes (relative error at most 1.4e-15), so that
hypothesis is used in an essential way. Its findings were in the words, and all were applied: the word "scalar"; the Coulomb tail
needs `K₋ ≠ 0`; the phase and the power of `t` are those of the proof, not of the statements; three docstrings that did not say they
rest on `absorbed` or left out conditions; a stale file name in `HolomorphicODE.lean`; `notes/Greybody.md` still listing `NoMode` as
open; a sentence here that undersold the definition of a mode; and that `ContourMode` is met only by the zero pair. Added on its
suggestion: `hole_outgoing`, `hole_wronskian_ne_zero`. No existing Lean statement was changed. Not checked by it: Whiting's 1989
paper; the other two papers line by line; `kerr_mode`, `Tortoise.lean`, `Jost.lean` (taken from their own checks).
