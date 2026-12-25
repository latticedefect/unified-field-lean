# Greybody: check of the statements

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. The checker did not write the module. This describes the second version (59 axiom lines);
the first check is summarised at the end.

## Findings first

- No Lean statement was found false, and none has hypotheses that contradict each other. The new theorems say what their docstrings say.
- **One header line is false as worded.** `Greybody.lean:39-40` says `emission_pos` is positive "on both sides of the threshold" and does not say
  `ω > 0`. For `ω < 0`, `ω ≠ mΩ₊`, the flux identity makes the same product negative on both sides. The theorem (294) and its docstring have `ω > 0`.
- **`hole_up` is the solution Hawking's outgoing packets need, at one sharp frequency.** That the packets of `hawking_kerr` reach infinity with
  probability `greybody` is not a theorem; the header (50) and `notes/Greybody.md` (100-103) say so.
- **On the superradiant band `hole_gain` needs no `NoMode`.** The normalised `R`, `T`, and so `hole_up` there, still need a scattering solution,
  which comes from `NoMode`.
- `notes/Greybody.md` has two sentences to correct: the reference for `NoMode` and the printed build lines (last section but one).

## Build and axioms

- `sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Axioms.Greybody`: last line `Build completed successfully (17165 jobs).`, exit 0. The
  modules were already built from the present sources, so this run replayed them.
- `Axioms/Greybody.lean` prints 59 `depends on axioms` lines, each exactly `[propext, Classical.choice, Quot.sound]`.
- No warning or error from the seven files.
- Not in the 59, though named in a header or docstring: `hole_norm_sq`, `hole_noMode`, `omp_rung`, `omp_extremal`, `IsScattering.norm_sq`,
  `exists_isScattering_coeff`, `IsScattering.eq_coeff`, `amplitudes_zero`, `Qx_isBigO_atBot`, `Qx_isBigO_atTop`. Some are used by theorems that are.

## Forbidden words

`sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `partial`: no hit in the seven files.

## Verdicts

| Target | Lean | Verdict |
|---|---|---|
| Wronskian constant; its limit `2ip(AD − BC)` | `Greybody/Wronskian.lean:60, 210` | ok |
| reciprocity, flux identity | `Greybody/Wronskian.lean:228, 241` | ok, checked by hand below |
| solutions with prescribed waves at an end | `Greybody/Jost.lean:228, 255, 287, 331, 362` | ok, for `q ≠ 0`, `ω ≠ 0` |
| ingoing solution and its amplitudes | `Greybody/Line.lean:72, 91` | ok, on the band too, with no `NoMode` |
| flux, `\|R\|` against 1, `T ≠ 0` | `Greybody/Line.lean:136, 148, 173, 183` | ok |
| **new:** the up solution and its flux | `Greybody/Line.lean:198, 202` | ok |
| **new:** `ωT′ = qT` | `Greybody/Line.lean:208` | ok, no hypothesis on `ω`, `q` |
| **new:** `(ω/q)\|T′\|² = 1 − \|R\|²`, `\|R′\| = \|R\|` | `Greybody/Line.lean:214, 226` | ok, for `ω ≠ 0`, `q ≠ 0` |
| **new:** existence of the up solution | `Greybody/Line.lean:240` | ok, from a scattering solution with `T ≠ 0` |
| uniqueness and existence | `Greybody/Line.lean:267, 279, 294, 312` | ok; unconditional for `ωq > 0`, from `NoMode` otherwise |
| `r*` inverted | `Greybody/Tortoise.lean:53, 67, 81, 85, 105, 108, 116` | ok, for `0 ≤ a < M` |
| `Q` on the line: continuity, limits, rates, integrability | `Greybody/Potential.lean:50, 55, 94, 115, 160, 190, 198` | ok |
| wave equation of `kerrBL`, at a point | `Greybody.lean:98` | ok, with the angular equation as a hypothesis |
| **new:** on the whole exterior | `Greybody.lean:120` | ok, with the angular equation at every `θ` with `sin θ ≠ 0` |
| flux, loss, gain, mirror | `Greybody.lean:136, 146, 152, 160, 168, 174` | ok, for a given scattering solution |
| **new:** ingoing solution of the hole | `Greybody.lean:182` | ok, for `ω ≠ 0`, `ω ≠ mΩ₊` |
| **new:** gain on the band | `Greybody.lean:189` | ok, with no `NoMode` |
| existence above the threshold | `Greybody.lean:202, 248` | ok, no named hypothesis |
| existence and coefficients on the band | `Greybody.lean:207, 219, 225, 238` | conditional on `NoMode` |
| **new:** the wave that leaves the horizon | `Greybody.lean:262, 267` | ok, from a given scattering solution |
| the product `Γ/(e^{q/T} − 1)` | `Greybody.lean:279, 282, 294` | ok, as statements about the product |
| **new:** with `Γ = greybody` | `Greybody.lean:318` | ok, for `ω > 0`, `ω > mΩ₊`, no `NoMode` |
| rung, extremal threshold, weights | `Greybody.lean:330, 334, 342, 353, 361` | ok; the last two are algebra on parameters |

**Conventions.** `outProfile p x = e^{ipx}` and the time factor is `e^{−iωt}`. So `e^{−iωr*}` depends on `t + r*` and comes in from infinity, and
`e^{iωr*}` goes out, for either sign of `ω`. At the horizon `Bogoliubov.outgoing_corotating` makes `e^{iqr*}` a function of `t − r*` in the
co-rotating angle, so `e^{−iqr*}` is ingoing, for either sign of `q = ω − mΩ₊`. `IsScattering` puts `(T, 0)` on `(e^{−iqx}, e^{iqx})` at `−∞` and
`(1, R)` on `(e^{−iωx}, e^{iωx})` at `+∞`: the amplitudes are on the right waves.

**`flux_identity` by hand.** For `u = A e^{−ipx} + B e^{ipx}` the conjugate has amplitudes `(B̄, Ā)`, so `u ū′ − u′ ū = 2ip(AĀ − BB̄)`. The Wronskian is
constant because `Q` is real; equating the two ends and dividing by `2i` gives `ω(|A|² − |B|²) = q(|C|² − |D|²)`.

**`Asymp`** asks that `u` and `u′` differ from the waves by a term tending to 0. For `p ≠ 0` this fixes both amplitudes (`amplitudes_zero`). At
`p = 0` it sees only `A + B`, so at `q = 0` "purely ingoing" is only `u → T`, `u′ → 0`.

**The up solution.** `IsUpScattering` puts `(R′, 1)` on `(e^{−iqx}, e^{iqx})` at `−∞` and `(0, T′)` on `(e^{−iωx}, e^{iωx})` at `+∞`. So the unit wave is
`e^{iqx}`, which leaves the horizon; `R′ e^{−iqx}` returns to it; `T′ e^{iωx}` goes out at infinity, and nothing comes in from there. The unit wave is
`outProfile q`, the profile of `Bogoliubov.horizon_outgoing`, and `outgoing_corotating` makes it a function of `t − r*`: it is the right wave.

- `trans_up`: `reciprocity` with `(C₁, D₁, A₁, B₁) = (T, 0, 1, R)` and `(C₂, D₂, A₂, B₂) = (R′, 1, 0, T′)` is `ω(T′ − 0) = q(T − 0)`.
- `exists_up`: `v = αu + βū` with `α = −R̄/T̄`, `β = 1/T̄`. The conjugate `ū` has amplitudes `(0, T̄)` and `(R̄, 1)`. So `v` has
  `(αT, βT̄) = (−R̄T/T̄, 1)` at `−∞` and `(α + βR̄, αR + β) = (0, (1 − |R|²)/T̄)` at `+∞`, as stated.
- `up_fraction` is `ω²|T′|² = q²|T|²` with `q|T|² = ω(1 − |R|²)`.

**`hole_gain`** assumes `0 ≤ a < M`, `0 < ω` and `ω < mΩ₊`, with `lam` any real number, and nothing else. The band is not empty for `a > 0`, `m > 0`.
`A = 0` is not excluded; that is what `NoMode` would give.

## Hypotheses and chosen values

- The only named Prop taken as a hypothesis is `NoMode`: in `hole_coeff`, `hole_coeff_unique`, `exists_hole_scattering_of_noMode`, `greybody_eq`, and
  in `IsScattering.unique`, `.eq_coeff`, `exists_scattering_of_noMode`, `flux_coeff`. It is proved for `ωq > 0` (`noMode_of_pos`). No new theorem takes it.
- `holeR`, `holeT` are pinned down by `hole_coeff_unique` for `ω ≠ 0` and `NoMode`, so for `ωq > 0` with nothing further assumed. If there is no
  scattering solution both are 0 and `greybody = 1`; the docstring of `greybody` now says so. If there are several, one is chosen.
- `greybody` is meaningful in `greybody_mem`, `hawking_greybody` (`ω > 0`, `q > 0`) and in `greybody_eq` (under its `NoMode`).
- `trans_up` fixes `T′ = (q/ω)T` for every up solution when `ω ≠ 0`. That `R′` is unique is not stated; its modulus is (`norm_up_refl`).
- At `ω = 0` the zero function is a scattering solution with `R = −1`, `T = 0`. `hole_mirror` (`q = 0`) assumes a solution that is not constructed.
- `rOf` is the inverse of `tort` for `0 ≤ a < M`; outside that range it is a chosen value, and `hole_flux` says nothing about a hole there.
- `hole_wave` and `hole_wave_exterior` do not ask for regularity of `S` on the axis, nor that `lam` be an eigenvalue or `m` an integer.

## Does it supply what was asked (`notes/Bogoliubov.md:52-68`)

- "The exact solution of the radial equation with the horizon behaviour `e^{iqr*}`, and its transmission coefficient": `hole_up`. With
  `exists_hole_scattering` it exists for `ωq > 0` with nothing further assumed; on the band from `NoMode`. It is the solution with nothing coming in
  from infinity, and `T′` is its transmission coefficient.
- "Superradiant modes are not treated": gain is now proved on the band with no `NoMode` (`hole_gain`). The normalised `R`, `T` there are under it.
- "Hawking's `Γ/(e^{q/T} − 1)` at infinity": `hawking_greybody` proves the limit with `Γ = greybody` as a product, for `ω > 0`, `q > 0`. That this counts
  particles at infinity is not reached. On the band the product is a formula: `hawking_kerr` assumes `q > 0`.

## Numbers (quick test, printed only; not a receipt)

`Qr` and `tort` transcribed from the Lean; neither has changed since. `u″ + Qu = 0` integrated in `log(r − r₊)` by DOP853 (relative and absolute
tolerance 1e-11, step at most 0.02), from `e^{−iqr*}` at `r* = −60` to `r = 2·10⁴`, then `A`, `B` read from `u`, `u′` at the last point.

| hole, `lam` | mode | `ω` | `q` | `ω(\|A\|² − \|B\|²)` | `\|R\|² − 1` | `\|T\|²` |
|---|---|---|---|---|---|---|
| `M = 1, a = 0.9`, 2 | `m = 1`, above | 0.470092 | +0.15669725 | +0.15669725 | −4.19330e-1 | 1.25799 |
| 2 | `m = 1`, band | 0.219376 | −0.09401835 | −0.09401835 | +6.38708e-4 | 1.49032e-3 |
| 2 | `m = −1` | 0.313395 | +0.62678901 | +0.62678901 | −9.66708e-1 | 4.83354e-1 |
| 6 | `m = 1`, above | 0.470092 | +0.15669725 | +0.15669725 | −4.50885e-4 | 1.35265e-3 |
| 6 | `m = 1`, band | 0.219376 | −0.09401835 | −0.09401833 | +1.48374e-7 | 3.46205e-7 |
| 6 | `m = −1` | 0.313395 | +0.62678901 | +0.62678901 | −2.17752e-2 | 1.08876e-2 |
| `D = 4` (`a = √3/2`), 2 | `m = 1`, above | 0.433013 | +0.14433757 | +0.14433757 | −2.36895e-1 | 7.10683e-1 |
| 2 | `m = 1`, band | 0.202073 | −0.08660254 | −0.08660254 | +5.68340e-4 | 1.32613e-3 |
| 2 | `m = −1` | 0.288675 | +0.57735027 | +0.57735027 | −9.17596e-1 | 4.58798e-1 |
| 6 | `m = 1`, above | 0.433013 | +0.14433757 | +0.14433757 | −2.31747e-4 | 6.95242e-4 |
| 6 | `m = 1`, band | 0.202073 | −0.08660254 | −0.08660254 | +1.38936e-7 | 3.24184e-7 |
| 6 | `m = −1` | 0.288675 | +0.57735027 | +0.57735027 | −7.48191e-3 | 3.74095e-3 |

- They agree with the Lean: `|R| > 1` in the four band rows and in no other; there `|B| > |A|`, as in `hole_gain`. `Ω₊ = 0.313395` and `0.288675`.
- `Q − q²` at `r* = −60` is between 2e-10 and 8e-9 in size; `Q − ω²` at `r = 2·10⁴` is between 4e-9 and 2e-8.
- For `a = 0.9`, moving the outer cut from `2·10³` to `2·10⁴` changes `|T|²` by at most 1.4e-5 relative; moving the inner cut to `r* = −90` (with tolerance
  1e-12) changes no digit shown of `|T|²`. The outer cut was not moved for `D = 4`.
- `|T|²` can exceed 1 (first row). It is not a probability; `(q/ω)|T|²` is the flux fraction.

**The up solution** (second check), `M = 1`, `a = 0.9`, `m = 1`, `lam = 2`: integrated inward from `e^{iωr*}` at `r = 2·10⁴` to `r* = −60`, `(C, D)` read there,
`T′ = 1/D`, `R′ = C/D`. `R`, `T` are from the outward run with the same cuts.

| mode | `(ω/q)\|T′\|²` | `1 − \|R\|²` | `ωT′` | `qT` |
|---|---|---|---|---|
| above, `ω = 0.470092` | +0.419329865 | +0.419329864 | −0.169723825 + 0.0456348103i | −0.169723825 + 0.0456348105i |
| band, `ω = 0.219376` | −6.38708296e-4 | −6.38708296e-4 | 3.44264354e-3 − 1.14969968e-3i | 3.44264354e-3 − 1.14969967e-3i |

- `|T′|²` is 0.139777 and 2.73732e-4, against `|T|²` 1.25799 and 1.49032e-3: the two coefficients differ and the flux fractions agree.
- `|R′| − |R|` is at most 3e-14, `R′ + R̄T/T̄` at most 3e-14 and `T′ − (1 − |R|²)/T̄` at most 1.1e-9 in size.
- With the outer cut at `2·10³` the two sides agree to the same accuracy, while the phase of `T` moves by 1.4e-3 (above) and 2.5e-3 (band) between the cuts.
- Amplitudes read this way turn every one of these identities into constancy of a numerical Wronskian, so the agreement tests the integration and
  the signs, not the asymptotics. The changes under the cuts are what tests the asymptotics.

## Joins not stated in Lean

Searched in the first check in `Vendor`, `Theorems`, `Definitions` for greybody, grey body, transmission and reflection coefficient, Jost, scattering,
mode stability, Whiting, quasinormal, Volterra, superradian, `KerrModeMap`. No proof of `NoMode` for Kerr came up under these names.

- The up solution with the packets: no theorem follows a packet of `hawking_kerr` out to infinity.
- `greybody` as the fraction for the up solution: `hole_up` has `1 − |R|²` for a given scattering solution, `greybody` is `1 − |holeR|²`. They join
  through `hole_coeff`; no theorem states it.
- The Wronskian as the flux of the field on `kerrBL`. `Bogoliubov/Packets.lean:37, 161` (`kgForm`, `kg_slice`) are for one null coordinate.
- `emission` at the rung with `hawkT D`: `hawking_rung` has `kp/2π = hawkT D`, and `Greybody.lean` does not use it.
- `RH.KerrModeMap.omega` (`Definitions/Def_U63_KerrModeMap.lean`) is not used; the header says no map from the Weil form is built.
- `weight_threshold` is not stated on `weight` or `mode3`; it is the identity between the two parameters `weight_eq_mode` displays.
- Not missing: `Vendor.lean` lists the seven files.

## Words that still say more than the statement

All are in the header of `Greybody.lean`, except the last. Each theorem's own docstring has the hypothesis unless noted.

- `:39-40`, `emission_pos`: `ω > 0` is missing, and without it the sentence is false (first section). `hawking_greybody` also assumes `ω > 0`.
- `:35-37`, `hole_up`: "exists whenever a scattering solution does"; the theorem has `ω ≠ 0` and `ω ≠ mΩ₊`.
- `:36`, "the fraction of it that reaches infinity": on the band `1 − |R|²` is negative. It is a signed ratio of fluxes, a fraction only for `ωq > 0`. The
  docstring of `greybody` (233) uses "fraction" in the same way.
- `:41-42`, `rung_gain_iff`: the theorem has `ω > 0` and `ω ≠ m·omg D`.
- `:23-25`, `superradiant_iff`, `gain_iff_flux_neg`: `m` is an integer in both. The docstring of the first says so, that of the second does not.
- `:53`, "supplies the first Next step of `notes/Bogoliubov.md`": that step ends with Hawking's number at infinity, which line 50 lists as not here.
- `Greybody/Line.lean:24-25`, `up_fraction`, `norm_up_refl`: for `ω ≠ 0`, `q ≠ 0`; neither the header nor their docstrings say so.

"What is not here" (`Greybody.lean:48-51`) is right as it stands.

## `notes/Greybody.md`

- Line 83: "mode stability on the real axis (Whiting 1989 for Kerr)". Whiting's theorem excludes growing modes, `Im ω > 0`. The statement for real `ω`
  is Shlapentokh-Rothman, "Quantitative Mode Stability for the Wave Equation on the Kerr Spacetime", Ann. Henri Poincaré 16 (2015) 289-345,
  arXiv:1302.6902, for `|a| < M`, by an extension of Whiting's transformation. Read from search summaries, not from the papers. Whether it covers every
  real `lam`, as `NoMode (Qx M a ω m lam)` is stated, was not checked.
- Lines 120-126: the build lines shown are those printed for the first version (49 theorems); line 128 gives 59.
- The false sentence on `|T|²` and the one on `ω = 0` are corrected, and the relations now given (70-76, 90-91) are right. No other false sentence found.

## First check (2026-12-24, 49 axiom lines)

| Finding | Answer |
|---|---|
| `notes/Greybody.md` said `\|T\|²` is the same for both horizon waves; it is the flux fraction that agrees | corrected; `trans_up`, `up_fraction` |
| no scattering solution on the band without `NoMode`, while the header read as if there were | header names the given solution; `hole_gain` needs no `NoMode` |
| no theorem with `greybody` in the place of `Γ` | `hawking_greybody` |
| the wave `e^{iqr*}` had no coefficients | `IsHoleUp`, `hole_up` |
| `hole_wave` concludes at one point, its docstring said the exterior | docstring corrected; `hole_wave_exterior` |
| `greybody = 1` where no scattering solution exists | said in the docstring; the definition is unchanged |
| the zero function is a scattering solution at `ω = 0` | said in `notes/Greybody.md` |
| docstrings in the three files that said more than the statement | reworded; what remains is listed above |
| the Wronskian as a flux on `kerrBL`; the rung with `hawkT D`; `weight_threshold` on `weight` | still not stated |
