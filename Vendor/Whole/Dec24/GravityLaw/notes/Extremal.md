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
- `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.8: the condition `L = 2GME/c³`, read there as the condition for absorption.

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
| The coefficient is long-range at the extremal horizon | `QxE_coulomb` (`x (Q − q²) → −2qm`), `QxE_not_integrableOn_Iic` | proved |
| Against the phase the error is integrable | `QxE_sub_kE_sq`, `thetaE_hasDerivAt`, `QxE_phase_integrableOn`, `thetaE_eq` | proved |
| The throat: at `ω = m/(2M)` the horizon coefficient is Euler's | `throat_euler` (`x² Q → m² − lam`) | proved; nothing about its solutions |
| `kerr_mode` for any tortoise function | `radial_of_tortoise`, `kerr_mode_of_tortoise`, `wave_of_tortoise`, `kerr_mode_eq_of_tortoise` | proved; `0 < r` not needed |
| Extremal hole: solutions with prescribed amplitudes | `extremal_coefficient` (`ω ≠ 0`, `ω ≠ m/(2M)`) | proved |
| Flux identity, `T ≠ 0`, loss and gain | `extremal_flux`, `extremal_T_ne_zero`, `extremal_norm_R`, `extremal_superradiant_iff` | proved |
| Ingoing solution, gain on the band with no hypothesis | `extremal_ingoing`, `extremal_gain` | proved |
| Existence and uniqueness of `R`, `T` | `exists_extremal_scattering` (`ω q > 0`), `exists_extremal_scattering_of_noMode`, `extremal_unique` | proved; on the band under `NoModeP` |
| The wave leaving the horizon | `extremal_up` | proved |
| Solutions are waves on `kerrBL M M` | `extremal_wave` | proved |
| First law for a scattered wave, `a < M` | `hole_area_change`: `(κ₊/8π) δA = ((ω − mΩ₊)/ω)² |T|²`; `hole_area_grows`, `hole_area_increases`, `hole_area_fixed` | proved |
| Superradiant scattering is a Penrose step | `superradiance_is_penrose_step` | proved (`0 < a < M`) |
| The extremal hole is not overspun | `extremal_gap_change`: `δ(M² − J) = (2M/ω²)(ω − m/(2M))² |T|²`; `extremal_gap_nonneg`, `extremal_gap_pos` | proved |
| The mode that keeps it extremal | `extremal_gap_zero_iff` (`m = 2Mω`), `extremal_mirror` | proved, for a scattering solution taken as hypothesis |
| `NoModeP` on the band `ω (ω − m/(2M)) < 0` | hypothesis | not proved |
| A solution at the threshold `ω = m/(2M)` | none | not constructed |

## Conventions

As in `notes/Greybody.md`: time factor `e^{−iωt}`; `A e^{−iθ}` travels to the left (into the horizon), `B e^{iθ}` to the right.
`AsympP l θ p A B u u′` asks `u − (A e^{−iθ} + B e^{iθ}) → 0` and `u′ − (−ip A e^{−iθ} + ip B e^{iθ}) → 0`; `p` is the limit of `θ′`
and the definition does not mention `θ′`. At the extremal horizon `θ = thetaE M om m`, `thetaE x = ω x + mM/(r − M)`, `r = rOfE M x`,
`p = q = ω − m/(2M)`; at infinity `θ = ω x`. `thetaE − q x = m r/(2M) + m log(r − M)` has no limit at the horizon, so `T` here is
not comparable with a plane-wave `T`; `|T|` does not depend on the choice of phase up to a function with a limit
(`IsScatteringP.of_phase_tendsto`). `absorbed om m R = (1 − |R|², (m/ω)(1 − |R|²))` is what the hole takes of a wave of unit
incident energy; `gapMJ (M, J) = M² − J`.

## What the theorems do not say

- Nothing at the threshold `ω = m/(2M)`: `extremal_coefficient` needs `q ≠ 0`. There the horizon coefficient is `(m² − lam)/x²`
  (`throat_euler`), whose solutions are `|x|^{1/2 ± √(1/4 + lam − m²)}`: for `lam > m² − 1/4` one grows and one grows slower, for
  `lam < m² − 1/4` both oscillate in `log|x|`. No statement about these solutions is proved; `extremal_mirror` and the "if" half of
  `extremal_gap_zero_iff` are about a solution of the wave form, which is a hypothesis there and need not exist.
- `NoModeP` on the band of the extremal hole is a hypothesis of `exists_extremal_scattering_of_noMode`, `extremal_unique`. The
  Whiting transformation of `notes/ModeStability.md` divides by `r₊ − r₋` and does not cover `a = M`.
- The values of `R`, `T`.
- `absorbed` is a definition: that the energy and angular momentum carried by the mode are in the ratio `ω : m` is not derived from
  a stress tensor, and the hole is not evolved. `hole_area_change` and `extremal_gap_change` are derivatives of `area` and of
  `M² − J` along that direction.
- The reading of the document's `L = 2GME/c³`: the theorems say that every mode with `ω ≠ m/(2M)` is partly absorbed or amplified
  (`extremal_T_ne_zero`, `extremal_norm_R`) and moves the hole to `J < M²` (`extremal_gap_pos`); the mode `m = 2Mω` is the only one
  for which a scattering solution would leave it extremal. They do not say that an extremal hole reflects all other light.

## Build

`sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Greybody.Extremal`: "Build completed successfully (17194 jobs)".
`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all 24 theorems printed from `Extremal`, `ExtremalPotential`,
`PhaseJost`, `ModeGeneral` (list in `Axioms/Extremal.lean`), for the 25 of `PhaseLine`, and for the 5 of `HoleArea`.
`Phase.lean`, `HoleArea.lean`, `Extremal.lean` were written in this session; `PhaseLine`, `PhaseJost`, `ExtremalTortoise`,
`ExtremalPotential`, `ModeGeneral` each by one Opus agent to a brief that opened with the search rule and listed the hits; their
statements were read here against the briefs. Two constants in the briefs were worked by hand (`−2qm`, `m² − lam`) and were proved
as given. `ModeGeneral` dropped the hypothesis `0 < r` (not needed: `Δ ≠ 0` gives `r² + a² > 0`); `PhaseLine` dropped `q ≠ 0` from
`exists_ingoingP`, `exists_scatteringP_of_noMode`, `flux_coeffP`.

The independent check is `notes/Extremal.verify.md`.
