# Greybody: the reflection and transmission coefficients of the Kerr hole

Lean: `Greybody.lean` (the hole and the joins) and `Greybody/`: `Wronskian`, `Jost`, `Line` (waves on the line), `Tortoise`, `Potential`
(the radial coefficient of Kerr on the line). Namespace `RH.GravityLaw.Greybody`. One named Prop is a hypothesis, and only on the
superradiant band and only for the normalised solution: `NoMode` (below).

Tom, 2026-12-24: "Build seed 1. Build the hole's reflection and transmission coefficients with the flux identity in GravityLaw". The seed is
the spinning mirror of `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.8 (line 5768): a node reflects light and can absorb only if `L = 2GME/c³`. It is
also the first "Next step" of `notes/Bogoliubov.md`.

## Search

Eight passes over the tree before any Lean was written (Tom: "deploy some agent to explore this over the code base", "make sure you look
everywhere in my rh lean vendor solutions intake don't skim"): the Kerr and horizon modules; the ODE and Wronskian machinery in the tree and in
Mathlib at the pin; every scattering, reflection, transmission, flux and resonance statement; the notes, Sage and Python; the upstream
checkouts and ports; then full passes over `Solutions`, `Theorems`, `Definitions`, over all Lean under `intake`, and over the Kerr modules of
`Vendor` outside this folder. Patterns: kerr, superradian, hawking, tortoise, rstar, greybody, absorption, transmi, reflection coeff, refl,
wronsk, Jost, Volterra, Picard, Gronwall, ingoing, outgoing, teukolsky, radial, scatter, flux, mirror, bounce, escape, mode map. No pass found
a reflection or transmission coefficient of a hole, a flux identity `|R|² + c|T|² = 1`, a Jost solution, an inverse of the tortoise
coordinate, or a map from Weil modes to `(ω, m)`. `.lake/alpo` is not on this disk. The `intake` pass opened about 75 of the files its
patterns matched and classified the rest by script; its report lists what was not opened.

Reused by import:
- `Bogoliubov/Modes.lean`: `tort`, `tort_hasDerivAt`, `Del_pos`, `pot`, `kerr_mode`, `Del_horizon`, `outProfile`, `outProfile_deriv`,
  `norm_outProfile`. `Bogoliubov/Kruskal.lean`: `kp_pos`, `lapse_eq`, `lapseReg_tendsto`, `tort_atBot`. `Bogoliubov.lean`: `hawking_kerr`,
  `occupation`, `toU`, `packet`.
- `Vendor/Whole/Dec22/HartnollAdelic/BesselUnique.lean`: `wron` (the Wronskian; its `wron_const` is for the Whittaker equation only).
- `Vendor/Whole/Nov07/KerrComplexTime.lean`: `rp rm kp omp`, `rp_sq_add`. `Horizon/Basic.lean`: `Del`, `Del_eq`, `Sig`, `kerrBL`,
  `kerrExterior`, `rp_pos'`, `rm_lt_rp`.
- `Vendor/Whole/Nov08/Superradiance.lean`: `Superradiant`, `flux_neg_iff`, `omegaH`. `Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean`: `omg`,
  `omg_eq_kerr`. `KerrTorus.lean`: `rung_lt`. `KerrWave/Join.lean` and `Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`: the frequency and azimuthal
  number of `weight_eq_mode`, `tL`, `tR`.

Seen, not used: `Vendor/Nov01/Scattering.lean` (`phi`, `norm_phi_critical`: the modular surface's reflection coefficient, one channel, no
transmission); `Vendor/Whole/Nov18/Reflection.lean` (Levinson reflection coefficients of the Weil form); `BianchiNine/Existence.lean`,
`Root/SkewOde.lean` (existence of solutions of ODEs: not needed, the Jost construction gives solutions on the whole line);
`.lake/ym_gap/YM/Work/G02.lean` (a Volterra operator on `[0, 1]`); `QueensKerr/StaticLimit.lean` `exists_smooth_inverse` (needs a function
smooth on all of `ℝ`); `Definitions/Def_U63_KerrModeMap.lean` (`omega ρ = −i(ρ − ½)`: a frequency, no azimuthal number).

## Targets

| Target | Lean | Status |
|---|---|---|
| 1 Wronskian of two solutions of `u″ + Qu = 0`, real `Q` | `wron_const`, `eq_zero_of_wron_eq_zero` | proved |
| 1 Wronskian of two solutions with wave behaviour | `wron_tendsto` (`2ip(AD − BC)`), `reciprocity` | proved |
| 1 flux identity | `flux_identity`: `ω(\|A\|² − \|B\|²) = q(\|C\|² − \|D\|²)`, no hypothesis on `Q`, `ω`, `q` | proved |
| 2 solution with prescribed behaviour at an end | `Jost.op_contracting`, `Jost.exists_volterra`, `Jost.solves_of_system`, `exists_jost_atBot`, `exists_jost_atTop` | proved |
| 3 the ingoing solution and its amplitudes | `exists_ingoing`, `eq_zero_of_asymp_atBot`, `amplitudes_zero` | proved |
| 3 scattering solutions on the line | `IsScattering.flux`, `.norm_sq`, `.norm_R`, `.norm_R_eq_one`, `.T_ne_zero`, `.unique`, `exists_scattering`, `flux_coeff` | proved; existence for `ωq > 0` |
| 3 the solution that leaves `−∞` | `IsUpScattering.flux`, `IsScattering.exists_up`, `.trans_up` (`ωT′ = qT`), `.up_fraction` (`(ω/q)\|T′\|² = 1 − \|R\|²`), `.norm_up_refl` | proved, from a scattering solution with `T ≠ 0` |
| 4 the tortoise coordinate inverted | `tort_strictMonoOn`, `tort_atTop`, `tort_surjOn`, `rOf`, `tort_rOf`, `rOf_tort`, `rOf_continuous`, the two limits | proved |
| 4 the radial coefficient on the line | `Qx_continuous`, `Qx_tendsto_atBot`, `Qx_tendsto_atTop`, `Qx_integrableOn_Iic`, `Qx_integrableOn_Ici`, rates `Qx_isBigO_atBot` (`e^{2κ₊x}`), `Qx_isBigO_atTop` (`x⁻²`) | proved |
| 5 the hole: equation, flux | `kerr_coefficient`, `hole_wave`, `hole_wave_exterior`, `hole_flux`, `hole_norm_sq`, `hole_T_ne_zero` | proved |
| 5 loss, mirror, gain | `hole_norm_R`, `hole_mirror`, `superradiant_iff`, `gain_iff_flux_neg` | proved, for a given scattering solution |
| 5 superradiance with no hypothesis | `hole_ingoing` (exists for `ω ≠ 0`, `ω ≠ mΩ₊`; `ω(\|A\|² − \|B\|²) = ω − mΩ₊`), `hole_gain` (`\|A\| < \|B\|` on the band) | proved |
| 5 the wave that leaves the horizon | `IsHoleUp`, `hole_up` (exists; reaches infinity with the factor `1 − \|R\|²`) | proved, from a scattering solution |
| 5 existence and uniqueness of `R`, `T` | `exists_hole_scattering`, `hole_coeff_unique`, `holeR`, `holeT`, `greybody_eq`, `greybody_mem` | proved for `ω(ω − mΩ₊) > 0`; on the band from `NoMode` |
| 6 the product `Γ/(e^{q/T} − 1)` | `emission`, `hawking_at_infinity` (any real `Γ`), `hawking_greybody` (`Γ = greybody`, above the threshold), `emission_pos` (`Γ = 1 − \|R\|²`, both sides) | proved as statements about the product; that it counts particles at infinity is not a theorem |
| 7 rungs, extremal threshold, hidden symmetry | `omp_rung`, `rung_gain_iff`, `omp_extremal`, `extremal_threshold`, `weight_threshold` | proved |

**How 2 is made.** Write `u = a e^{−iqx} + b e^{iqx}`, `u′ = −iq a e^{−iqx} + iq b e^{iqx}`. Then `u″ + Qu = 0` is the first-order system
`(a, b)′ = N(x)(a, b)` with `‖N‖ ≤ |q² − Q|/|q|`. The integral equation `F(x) = c + ∫_{−∞}^x N F` is a fixed point of a contraction of constant
`½` on bounded continuous functions `G = e^{−2φ/|q|} F`, `φ(x) = ∫_{−∞}^x |q² − Q|`, on the whole line at once. So the solution exists
globally with no theorem on continuation of solutions, and `F → c` at `−∞`. The other end is the reflection `x ↦ −x`.

**How 3 is made.** The ingoing solution `f` and the two Jost solutions `g₁ ~ e^{−iωx}`, `g₂ ~ e^{iωx}` at `+∞` have constant Wronskians; with
`W(g₁, g₂) = 2iω ≠ 0`, `f = A g₁ + B g₂` holds pointwise by two-by-two algebra (`eq_zero_of_wron_eq_zero`), with no uniqueness theorem for
ODEs. The flux gives `ω(|A|² − |B|²) = q`, so `A ≠ 0` when `ωq > 0`, and `u = f/A`, `T = 1/A`, `R = B/A`.

**Conventions.** `outProfile p x = e^{ipx}` and the time factor of `kerr_mode` is `e^{−iωt}`; `wave p A B = A e^{−ipx} + B e^{ipx}`, so `A`
multiplies the wave travelling towards `x = −∞` (the horizon) and `B` the one travelling towards `+∞`. `IsScattering Q ω q R T u u′`:
`(T, 0)` at `−∞` and `(1, R)` at `+∞`. `Bogoliubov.horizon_outgoing` is about the other horizon wave, `e^{iqr*}` (`outProfile q`), the one
Hawking's packets are made of: its solution is `IsHoleUp`, `(R′, 1)` at `−∞` and `(0, T′)` at `+∞`. The two transmission coefficients are
not equal: `ωT′ = qT` (`hole_up`, from `reciprocity`), so `|T′|² = (q/ω)²|T|²`. What agrees is the flux fraction,
`(ω/q)|T′|² = (q/ω)|T|² = 1 − |R|²`, and `|R′| = |R|`. `tort` fixes the additive constant of `r*`; another constant changes `R` and `T` by
phases and leaves `|R|`, `|T|` and every statement here unchanged (not stated as a theorem).

## What the theorems do not say

- **`NoMode` on the band.** For `ω(ω − mΩ₊) < 0` the existence and uniqueness of the normalised `R`, `T`
  (`exists_hole_scattering_of_noMode`, `hole_coeff`, `hole_coeff_unique`, `greybody_eq`) take `NoMode (Qx M a ω m lam) ω (ω − mΩ₊)` as a
  hypothesis: a solution that is ingoing at the horizon and outgoing at infinity has zero amplitude. For `ω(ω − mΩ₊) > 0` it is proved
  (`noMode_of_pos`). On the band it is mode stability on the real axis; it is not proved in this module, and it is proved since in
  `Greybody/ModeStability.lean` (`hole_noMode_all`, `notes/ModeStability.md`), which restates these results with no hypothesis
  (`hole_coeff_all`, `holeR_gt_one`). (Whiting 1989 excludes modes with
  `Im ω > 0`; the real-frequency statement is Shlapentokh-Rothman, arXiv:1302.6902. Both are known here from summaries, not read, and it is
  not checked whether they cover every real `lam`, as `NoMode` is stated per `lam`.) Without it the
  ingoing solution still exists on the band and has `|A| < |B|` (`hole_gain`); `NoMode` is only what gives `A ≠ 0`, so that one can divide.
  `hole_flux`, `hole_norm_R`, `superradiant_iff`, `emission_pos` hold for every scattering solution that is given.
- The values of `R` and `T` are not computed; nothing bounds `|R| − 1` on the band.
- `hole_wave` takes the angular function `S` with its spheroidal equation at the point as a hypothesis, as `kerr_mode` does. No spheroidal
  eigenfunction is constructed and `lam` is any real number.
- The threshold `ω = mΩ₊` (`q = 0`): `hole_mirror` says every scattering solution has `|R| = 1` there, where "scattering solution" means
  `u → T`, `u′ → 0` at the horizon. No such solution is constructed at `q = 0`. At `ω = 0` the definition is degenerate: the zero function
  is a scattering solution with `R = −1`, `T = 0`; the theorems that matter assume `ω ≠ 0`.
- `holeR`, `holeT` are chosen values: they are the coefficients of a scattering solution where one exists (`hole_coeff`), and `0`
  otherwise, so `greybody = 1` where none exists. `greybody_eq`, `greybody_mem`, `hawking_greybody` are stated where one exists.
- The extremal hole `a = M`: only `omp_extremal` and `extremal_threshold`. At `a = M` the tree's `tort` is not the extremal tortoise
  coordinate (`kp M M = 0`), and nothing above is stated there. The document's nodes are extremal.
- No map from the modes of the Weil form, Hecke eigenvalues or zeros to `(ω, m)` is built (`Superradiance.lean` header). `weight_threshold`
  says where the hidden-symmetry weights sit (at `q = 0`) and nothing about zeros.
- The flux identity is the Wronskian of the radial equation. That it is the flux of the Klein-Gordon current of the field on `kerrBL` through
  the horizon and through a large sphere is not stated.
- `hawking_at_infinity` multiplies the limit of `hawking_kerr` by any real number `Γ`; `hawking_greybody` takes `Γ = greybody`. That the
  particles counted at the horizon reach infinity with probability `greybody` is the physical reading, not a theorem (`hole_up` gives the
  flux fraction of the outgoing horizon wave, for one sharp frequency, not for the packets). `emission` on the band is the product formula,
  not a limit of occupation numbers (`hawking_kerr` assumes `ω − mΩ₊ > 0`).
- `hole_wave` concludes at a point where the angular equation holds; `hole_wave_exterior` on the exterior when it holds at every angle off
  the axis. Neither asks for regularity of `S` on the axis.
- `weight_threshold`: the frequency and azimuthal number of the weights are complex unless `s` is imaginary; the theorems on `R`, `T` are for
  real `ω`, `m`.
- `α` as an escape probability per bounce, and the 137 windows, are not touched.

## Next step

- `NoMode` on the band for the Kerr coefficient (Whiting's transformation), or a bound that gives it. Done: `Greybody/ModeStability.lean`.
- The scattering solution at `q = 0` and at `a = M` (the extremal tortoise coordinate has a pole term `1/(r − M)`), so that the document's
  extremal mirror is a statement about a solution and not only a threshold. Done for `a = M`, `q ≠ 0`: `Greybody/Extremal.lean`
  (`notes/Extremal.md`). At `q = 0` nothing is constructed.
- The Wronskian as the flux of the Klein-Gordon current of `kerrBL` (`kgForm` at the horizon).
- Whether the per-bounce weight `1/β` of `AlphaDigits.resolvent_hasSum` is a transmission of this kind.

## Build

`sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Axioms.Greybody`, last lines as printed (the build of the final sources, after
the second check; `Wronskian`, `Jost`, `Tortoise`, `Potential` were built before and replayed):

```
✔ [17163/17165] Built Vendor.Whole.Dec24.GravityLaw.Greybody.Line (12s)
✔ [17164/17165] Built Vendor.Whole.Dec24.GravityLaw.Greybody (11s)
ℹ [17165/17165] Built Vendor.Whole.Dec24.GravityLaw.Axioms.Greybody (10s)
Build completed successfully (17165 jobs).
```

`sh scripts/forbidden-scan.sh`: `forbidden-scan: clean`.

`Axioms/Greybody.lean`: 59 theorems, each `[propext, Classical.choice, Quot.sound]`. No warning from the seven files. No `sorry`, `axiom`,
`native_decide`, `unsafe`, `#eval`.

## After the check

`Greybody.verify.md` was written against the first version (49 theorems). It found no false Lean statement; it found one false sentence in
this note (`|T|²` "the same for both" horizon waves: corrected above, and the true relation is now `hole_up`), docstrings that said more than
the statements, and two statements the module could make and did not. Changed in response: the headers and docstrings of `Greybody.lean`,
`Greybody/Line.lean`, `Greybody/Wronskian.lean` now name their hypotheses; added `IsUpScattering` with `IsScattering.exists_up`,
`.trans_up`, `.up_fraction`, `.norm_up_refl`; `hole_ingoing`, `hole_gain` (gain on the band with no hypothesis); `IsHoleUp`, `hole_up`;
`hole_wave_exterior`; `hawking_greybody`. The second check (`Greybody.verify.md`, as it now stands) found no false Lean statement in the
59 theorems; it found one header sentence without its hypothesis `ω > 0` (`emission_pos`), header lines that left out `ω ≠ 0`,
`ω ≠ mΩ₊`, integer `m`, the citation above, and stale build lines here. All are corrected; no Lean statement changed. Its numbers (12 modes, two holes) agree with the theorems: `|R| > 1` in the four band cases and
in no others, e.g. `M = 1`, `a = 0.9`, `lam = 2`, on the band: `|R|² − 1 = 6.4·10⁻⁴`.

Who wrote what: `Wronskian`, `Jost`, `Line`, `Greybody.lean` in the main session; `Tortoise`, `Potential` by one Opus agent to a brief with
the target statements, read and rebuilt in the main session (all its target statements proved as worded). `Vendor.lean` lists the seven
modules (added by hand in place: `scripts/mk_roots.sh` would also have listed other sessions' unfinished files). `LIVE_PROOF.md` and
`dag/STATE.md` are not touched: other sessions have uncommitted changes in them. The independent check is `Greybody.verify.md`.
