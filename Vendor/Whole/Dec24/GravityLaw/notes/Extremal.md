# Extremal: the hole with `a = M`, waves with a phase, and the area under a scattered wave

Lean, all in `Greybody/`, namespace `RH.GravityLaw.Greybody`: `Phase` (the flux identity with a reference phase), `PhaseLine`
(reflection and transmission with phases), `PhaseJost` (solutions with prescribed amplitudes against a phase), `ExtremalTortoise`,
`ExtremalPotential` (the radial coefficient of the extremal hole on the line), `ModeGeneral` (`kerr_mode` for any tortoise function),
`HoleArea` (the first law for a scattered wave, `a < M`), `Extremal` (the join). One named Prop is a hypothesis, and only on the
superradiant band and only for the normalised solution: `NoModeP` (below).

Tom, 2026-12-24, after the Greybody module: "yea lets try bth", to "Shall I take the extremal hole next, so that the mirror at `a = M`
is a statement about a solution and not only a threshold?" and to the open item `NoMode` on the band. This note is the extremal half;
the other half is `notes/ModeStability.md`.

## Search

One Opus pass over the whole tree before any Lean was written, for: extremal, throat, NHEK, `a = M`, double root, mode stability,
Whiting, area law, first law, overspin, WKB, Coulomb, cut-off functions, derivative of an inverse. The patterns match 5,416 files; 60
were opened, 4,718 of the rest contain none of "kerr", "black hole", "event horizon", "tortoise", "superradian" (checked by script),
and 642 mention a hole and were read by matching line only. Not searched: PDFs, JSON/CSV, `work_unit*`. What it found:

- No extremal tortoise coordinate, no wave solution on the extremal hole or its throat, no reflection statement there, in Lean.
- At `a = M` the tree's `tort` (`Bogoliubov/Modes.lean`) and `rstar` (`Horizon/Ingoing.lean:98`) are the wrong functions:
  `kp M M = km M M = 0` and Lean's `1/0 = 0` give `tort M M r = r`. So `hole_flux`, `hole_mirror`, `IsHoleScattering`, which carry no
  hypothesis `a < M`, typecheck at `a = M` and say nothing about the extremal hole.
- `Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean` (another session, same day): `area_grows_iff`, `area_fixed_iff`,
  `penrose_step`, `superradiant_iff_area`, `angMom_le_mass_sq`. `Horizon/AreaLaw.lean`: `first_law`, `first_law_mass`, `smarr`,
  stated on `subExtremal` only; the area `8π(M² + √(M⁴ − J²))` is not differentiable at `J = M²`.
- Lemmas that hold at `a = M`: `Del_eq`, `rp_sq_add`, `sig_mul_waveOpC_mode`, `separation`, `kerr_wave`, `pot`, `Qr`,
  `Qr_continuousAt`, `Qr_sub_infinity`, `blExterior_subset`. `radial` and `kerr_mode` assume `a < M` but use of `tort` only its
  derivative.
- Notes on the throat: `intake/raw/thesis_other/experiments/sage/ch14_number_theory/071b_*dilation.sage` (the throat's radial
  equation is an Euler equation); `.../ch13_engagements/RH_throat_papers*.md:19-22` (`K_crit = 2m² − 1/4`);
  `.../ch13_engagements/117_*cone.sage:9-11` (modes at the threshold "TOTALLY REFLECTED"); `ReflectionUnitarity.lean:101`
  (`amsel_evaded : True`).
- `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.8: the condition `L = 2GME/c³`, stated there as the condition for a quantum to be absorbed
  while the hole stays extremal, from which it concludes that every other quantum must be reflected.

Reused by import: `Greybody.lean` and its files (all of the plane-wave layer), `Bogoliubov/Modes.lean` (`pot`, `deriv_comp_mul`,
`kerr_wave`), `PenroseProcess.lean` (`penrose_step`, `angMom_le_mass_sq`), `Horizon/AreaLaw.lean` (`first_law_mass`, `spin`,
`subExtremal`, `mem_subExtremal_iff`), `Bogoliubov/Kruskal.lean` (`kp_pos`), `Vendor/Whole/Nov08/Superradiance.lean`
(`Superradiant`), Mathlib's `Real.smoothTransition`.

## Targets

| Target | Lean | Status |
|---|---|---|
| Waves with a phase `θ`: `u ~ A e^{−iθ} + B e^{iθ}` | `AsympP`, `asympP_linear` (plane waves are `θ = p x`) | proved |
| Wronskian limit, reciprocity, flux identity with phases | `wronP_tendsto`, `reciprocityP`, `flux_identityP` | proved, no hypothesis on the phases |
| Change of phase by a function with a limit | `AsympP.of_phase_tendsto`, `IsScatteringP.of_phase_tendsto` | proved |
| All of `Line.lean` with phases | `PhaseLine.lean` (25 theorems), bridges `Coefficient.toP`, `isScatteringP_linear`, `noModeP_linear` | proved |
| Solutions with prescribed amplitudes against a phase | `exists_jostP_atBot_of_ne_zero`, `exists_jostP_atBot`, `exists_jostP_atTop` | proved |
| The old plane-wave theorem is a special case | `exists_jost_atBot_of_phase` (same type as `exists_jost_atBot`, by `rfl`) | proved |
| Extremal tortoise coordinate and its inverse | `tortE`, `tortE_hasDerivAt`, `rOfE`, `rOfE_hasDerivAt`, `rOfE_mul_tendsto` (`(r − M) x → −2M²`) | proved |
| The coefficient is long-range at the extremal horizon | `QxE_coulomb` (`x (Q − q²) → −2qm`), `QxE_not_integrableOn_Iic` (`m ≠ 0`, `q ≠ 0`) | proved |
| Against the phase the error is integrable | `QxE_sub_kE_sq`, `thetaE_hasDerivAt`, `QxE_phase_integrableOn`, `thetaE_eq` | proved |
| The throat: at `ω = m/(2M)` the horizon coefficient is Euler's | `throat_euler` (`x² Q → m² − lam`) | proved; nothing about its solutions |
| `kerr_mode` for any tortoise function | `radial_of_tortoise`, `kerr_mode_of_tortoise`, `wave_of_tortoise`, `kerr_mode_eq_of_tortoise` | proved; `0 < r` not needed |
| Extremal hole: solutions with prescribed amplitudes | `extremal_coefficient` (`ω ≠ 0`, `ω ≠ m/(2M)`) | proved |
| Flux identity, `T ≠ 0`, loss and gain | `extremal_flux`, `extremal_T_ne_zero`, `extremal_norm_R`, `extremal_superradiant_iff` | proved |
| Ingoing solution, gain on the band with no hypothesis | `extremal_ingoing`, `extremal_gain` | proved |
| Existence and uniqueness of `R`, `T` | `exists_extremal_scattering` (`ω q > 0`), `exists_extremal_scattering_of_noMode`, `extremal_unique` | proved; on the band under `NoModeP` |
| The wave leaving the horizon | `extremal_up` | proved |
| Solutions are waves on `kerrBL M M` | `extremal_wave` (at a point, spheroidal equation for `S` there a hypothesis), `extremal_wave_exterior` | proved |
| First law for a scattered wave, `a < M` | `hole_area_change`: `(κ₊/8π) δA = ((ω − mΩ₊)/ω)² |T|²`; `hole_area_grows`, `hole_area_increases`, `hole_area_fixed` | proved |
| Superradiant scattering is a Penrose step | `superradiance_is_penrose_step` | proved (`0 < a < M`) |
| The extremal hole is not overspun | `extremal_gap_change`: `δ(M² − J) = (2M/ω²)(ω − m/(2M))² |T|²`; `extremal_gap_nonneg`, `extremal_gap_pos`; finite step: `gapMJ_add`, `extremal_step_nonneg` | proved, along `absorbed`, for a given scattering solution |
| The mode that keeps it extremal | `extremal_gap_zero_iff` (`m = 2Mω`), `extremal_mirror` | proved, for a scattering solution taken as hypothesis |
| `NoModeP` on the band `ω (ω − m/(2M)) < 0` | hypothesis | not proved |
| A solution at the threshold `ω = m/(2M)` | none | not constructed |

## Conventions

As in `notes/Greybody.md`: time factor `e^{−iωt}`; `A e^{−iθ}` travels to the left (into the horizon), `B e^{iθ}` to the right.
`AsympP l θ p A B u u′` asks `u − (A e^{−iθ} + B e^{iθ}) → 0` and `u′ − (−ip A e^{−iθ} + ip B e^{iθ}) → 0`; `p` is the limit of `θ′`
and the definition does not mention `θ′`. At the extremal horizon `θ = thetaE M om m`, `thetaE x = ω x + mM/(r − M)`, `r = rOfE M x`,
`p = q = ω − m/(2M)`; at infinity `θ = ω x`. For `m ≠ 0`, `thetaE − q x = m r/(2M) + m log(r − M)` has no limit at the horizon, so `T`
here is not comparable with a plane-wave `T` (for `m = 0` the phase is `ω x`); `|T|` does not depend on the choice of phase up to a function with a limit
(`IsScatteringP.of_phase_tendsto`). `absorbed om m R = (1 − |R|², (m/ω)(1 − |R|²))` is what the hole takes of a wave of unit
incident energy; `gapMJ (M, J) = M² − J`.

## What the theorems do not say

- Nothing at the threshold `ω = m/(2M)`: `extremal_coefficient` needs `q ≠ 0`. There the horizon coefficient is `(m² − lam)/x²`
  (`throat_euler`), whose solutions are `|x|^{1/2 ± √(1/4 + lam − m²)}`. For `lam > m²` the smaller exponent is negative and that
  solution decays; for `m² − 1/4 ≤ lam ≤ m²` neither decays; for `lam < m² − 1/4` both oscillate in `log|x|` with growing size. No
  statement about these solutions is proved in Lean. `extremal_mirror` and the "if" half of `extremal_gap_zero_iff` are about a
  solution of the wave form, which is a hypothesis there. By the independent check (asymptotics and a numerical test): for `lam > m²`
  the decaying solution is such a solution, with `T = 0` and `|R| = 1`, so the two theorems apply; for `lam ≤ m²` there is none and
  they are empty. Both cases occur for the hole's own angular functions (`l = m = 1`: `lam = 1.19971 > 1`; `l = m = 2`:
  `lam = 2.855 < 4`). (An earlier version of this note said that for `lam > m² − 1/4` "one grows and one grows slower"; that was
  wrong for `lam > m²`.)
- `NoModeP` on the band of the extremal hole is a hypothesis of `exists_extremal_scattering_of_noMode`, `extremal_unique`. The
  Whiting transformation of `notes/ModeStability.md` divides by `r₊ − r₋` and does not cover `a = M`. In the literature the statement
  is R. Teixeira da Costa, "Mode stability for the Teukolsky equation on extremal and subextremal Kerr spacetimes", arXiv:1910.02854,
  Theorem 1.2 (reported by the checker from the statement and introduction; whether it covers every real `lam` was not checked).
- `extremal_wave` is at one point, with the spheroidal equation for `S` there as a hypothesis; nothing is proved about the angular
  functions or their eigenvalues.
- The values of `R`, `T`.
- `absorbed` is a definition: that the energy and angular momentum carried by the mode are in the ratio `ω : m` is not derived from
  a stress tensor, and the hole is not evolved. `hole_area_change` and `extremal_gap_change` are derivatives of `area` and of
  `M² − J` along that direction.
- The document's `L = 2GME/c³`. As the condition for absorbing a quantum while staying extremal, it is `extremal_gap_zero_iff`. Its
  conclusion that every other quantum must be reflected is contradicted as an exact statement: for `ω > 0`, `ω ≠ m/(2M)` a
  scattering solution has `|R| ≠ 1` (`extremal_norm_R`, `extremal_T_ne_zero`) and moves the hole to `J < M²` (`extremal_gap_pos`).
  What the document assumes without reason is that the hole has to stay extremal. The size of `1 − |R|²` is not in Lean; in the
  checker's band runs it is at most `3.2e-3`, so "nearly reflects" fits the numbers there and "reflects" does not. The statements are
  for a given scattering solution; on the band its existence is known here only under `NoModeP`.

## Build

`sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Greybody.Extremal`: "Build completed successfully (17194 jobs)".
`Axioms/Extremal.lean` prints `[propext, Classical.choice, Quot.sound]` on each of its lines: the main theorems of the eight files
(the count is in "After the check" below), not every lemma.
`Phase.lean`, `HoleArea.lean`, `Extremal.lean` were written in this session; `PhaseLine`, `PhaseJost`, `ExtremalTortoise`,
`ExtremalPotential`, `ModeGeneral` each by one Opus agent to a brief that opened with the search rule and listed the hits; their
statements were read here against the briefs. Two constants in the briefs were worked by hand (`−2qm`, `m² − lam`) and were proved
as given. `ModeGeneral` dropped the hypothesis `0 < r` (not needed: `Δ ≠ 0` gives `r² + a² > 0`); `PhaseLine` dropped `q ≠ 0` from
`exists_ingoingP`, `exists_scatteringP_of_noMode`, `flux_coeffP`.

## After the check

The independent check is `notes/Extremal.verify.md` (one Opus agent that did not write the module; it rebuilt, re-derived the
coefficient, the phase and the two limits in Sage, and integrated ten modes numerically). It found no false Lean statement and no
theorem with unsatisfiable hypotheses. It found: a wrong sentence in this note about the threshold solutions (corrected above, and
it settles when the threshold theorems apply: `lam > m²`); a header sentence about total reflection at `m = 2Mω` without that
condition; the document's condition quoted without "while staying extremal", and the conflict with the document understated; the
case `m = 0` forgotten in four places; five docstrings that did not say they are about `absorbed`; "every mode" where the theorems
are for a given scattering solution; stale counts. All were corrected in the docstrings and here; no existing Lean statement was
changed. Added on its suggestion: `gapMJ_add`, `extremal_step_nonneg` (the finite step), `extremal_wave_exterior`, and more lines
in the axioms file. Not done: a Lean construction of the decaying threshold solution for `lam > m²`.
