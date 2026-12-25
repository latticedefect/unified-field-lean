# Extremal: check of the statements

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. The checker did not write the module. The eight Lean files, `Axioms/Extremal.lean` and
`notes/Extremal.md` were read in full.

## Findings first

**No Lean statement was found false, and no theorem has hypotheses that contradict each other for every value of its parameters.** The definitions
mean what their names say. The errors are in the words, and the first one is a mathematical error in the note.

1. **`notes/Extremal.md:82-83` is false for `lam > m²`.** It says that at the threshold the solutions are `|x|^{1/2 ± √(1/4 + lam − m²)}` and "for
   `lam > m² − 1/4` one grows and one grows slower". The smaller exponent is negative when `lam > m²`, so that solution decays. This decides the
   question the module leaves open, whether `extremal_mirror` (`Greybody/Extremal.lean:126`) and the "if" half of `extremal_gap_zero_iff` (269) are
   about anything (`m ≠ 0`, since `ω ≠ 0`):
   - `lam > m²`: the decaying solution has `u → 0`, `u′ → 0` at the horizon, so it satisfies `AsympP atBot Θ 0 0 0`. It is real and not zero, so at
     infinity `|A| = |B| ≠ 0`. Divided by `A` it is an `IsExtremalScattering` with `T = 0`, `|R| = 1`. The theorems are not empty there.
   - `lam ≤ m²`: there is no scattering solution. For `lam < m²` every nonzero solution is unbounded at the horizon. At `lam = m²` the
     bounded one tends to a nonzero constant, which `T e^{−iΘ}` cannot match, because `Θ` is unbounded. The two statements are empty there.
   - Both cases occur for the angular functions of the hole (`Mω = m/2`, computed below): `l = m = 1` has `lam = 1.19971 > 1`;
     `l = m = 2, 3, 4` have `lam = 2.855, 4.995, 7.627`, below `4, 9, 16`.
   - This is an argument by asymptotics with a numerical test, not a Lean proof. The Lean only has the limit `throat_euler`.
2. **`Greybody/Extremal.lean:41-42` is not qualified**: "it is the one mode that leaves the hole extremal, and that mode is reflected totally". Both
   hold for a given scattering solution. By finding 1 the mode `l = m = 2` has none of this form. Lines 44-46 say that none is constructed and that
   one "need not exist"; the sentence itself should carry the condition, `lam > m²`. "One mode" is one `m` for each `ω`, with any `lam`.
3. **The relation to the document is put too softly, and its condition is shortened.** `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.8 states `L = 2GME/c³` as
   the condition to be absorbed *while maintaining extremality*. As algebra that is what `extremal_gap_zero_iff` says. The document then concludes that
   all other light "must REFLECT" and "Extremal Kerr at T = 0 can only reflect, not absorb".
   - The header (40-42) and the note (34, "read there as the condition for absorption") leave out the words about extremality, so the document's
     correct step reads as its mistake. `Greybody.lean:357` has it right.
   - The note (93) says the theorems "do not say that an extremal hole reflects all other light". They say more: for `ω > 0`, `ω ≠ m/(2M)`,
     `extremal_norm_R` gives `|R| ≠ 1`. The document's conclusion is contradicted as an exact statement. What it assumes without reason is that
     the hole has to stay extremal.
   - The size of `1 − |R|²` is not in Lean. In the band runs below it is at most `3.2e-3` in size, so "nearly reflects" is compatible with the
     numbers and "reflects" is not.
   - For the document's photon (`L = ħ`, `ω` far below `1/(2M)`) the mode with `m = 1` is on the superradiant band: amplified, not absorbed.
4. **The case `m = 0` is forgotten in four places.** `Greybody/Extremal.lean:14-16` ("approaches its limit only like `1/x` … So the wave that goes
   into the horizon is not a plane wave"), the docstring of `QxE_coulomb` (`Greybody/ExtremalPotential.lean:171`), and the note at 52 and 74
   ("has no limit at the horizon"). For `m = 0`, `thetaE M om 0 = fun x => om * x` (checked in Lean), the horizon wave is the plane wave and the limit in
   `QxE_coulomb` is 0. For `m ≠ 0`, `q = 0` it is 0 too. The header of `ExtremalPotential.lean` (12) and `QxE_not_integrableOn_Iic` have the conditions.
5. **Physical docstrings that do not say they rest on `absorbed`.** The headers say that `absorbed` is a definition. These docstrings do not:
   - `extremal_gap_nonneg` (250) "never overspun by a scattered wave", `extremal_gap_pos` (257) "pushes it off extremality",
     `extremal_gap_zero_iff` (266) "the hole stays extremal"; `hole_area_grows` (`Greybody/HoleArea.lean:76`);
     `superradiance_is_penrose_step` (105) "takes mass from the hole".
   - Each is about a derivative of `M² − J` or of the area at one point along `(1 − |R|², (m/ω)(1 − |R|²))`, or about the signs of those two numbers.
   - For `M² − J` the first order is enough: `gapMJ((M, M²) + v) − gapMJ(M, M²) = (derivative along v) + v₁²` (checked in Lean), so a finite step
     cannot overspin either. The module does not state this. For the area no such statement is made.
6. **"every mode" in the header, 37-41** ("it becomes positive for every mode with `ω ≠ m/(2M)`"): the theorems are for a given scattering solution
   with `ω ≠ 0`. On the band its existence is known here only under `NoModeP`.
7. **The other half is not finished.** The note (11, 86) cites `notes/ModeStability.md`, which does not exist. `Greybody/Extremal.lean:49` says that
   `ModeStability.lean` "treats the band for `a < M`": `Greybody/ModeStability.lean` appeared on disk while this check was running and was not read.
8. **The note's axiom counts (98-99) are not those of the axioms file.** It says 24 for `Extremal`, `ExtremalPotential`, `PhaseJost`, `ModeGeneral`, 25
   for `PhaseLine`, 5 for `HoleArea`. `Axioms/Extremal.lean` prints 61: `Phase` 5, `PhaseLine` 12, `PhaseJost` 4, `ExtremalTortoise` 3,
   `ExtremalPotential` 8, `ModeGeneral` 4, `HoleArea` 5, `Extremal` 20. The header of the axioms file, "for the theorems of …", reads as all of them.
9. **Smaller.**
   - Note, 61: "Solutions are waves on `kerrBL M M`". The theorem is at one point, with the spheroidal equation for `S` there as a hypothesis. The
     note's list of what is not said leaves out the angular functions. There is no counterpart of `hole_wave_exterior`.
   - `Greybody/Extremal.lean:68`: "The horizon frequency of the extremal hole is `ω − mΩ₊`". That is the wave's frequency at the horizon.
   - `extremal_flux` (89) "No hypothesis": true, and for `M ≤ 0` it says nothing about a hole.
   - `hole_area_fixed` (`Greybody/HoleArea.lean:99`): "the hole is unchanged" is for a given scattering solution, which is not constructed at
     `ω = mΩ₊`. The docstring does not say so.
   - `Greybody.lean:50` still lists solutions for `a = M` as not here. True of that file; it could point to `Greybody/Extremal.lean`.
10. **A reference the note lacks.** `NoModeP` on the band of the extremal hole is in the literature: R. Teixeira da Costa, "Mode stability for the
    Teukolsky equation on extremal and subextremal Kerr spacetimes", Commun. Math. Phys. (2020), arXiv:1910.02854, Theorem 1.2: no modes on extremal
    Kerr for real `ω` other than `0` and `mω₊`, by a new transformation for `|a| = M`. Its section 6 is on solutions at the threshold. Read: the
    statement and part of the introduction. Whether it covers every real `lam`, as `NoModeP (QxE M om m lam)` is stated, was not checked.

## Build and axioms

- `sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Greybody.Extremal`: `Build completed successfully (17194 jobs).` The last 30 lines were read:
  replayed modules, with warnings only from `Ports/OpenaiYm`. The full log was not read for warnings.
- `sh scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/Extremal.lean`: exit 0, 61 lines, each `[propext, Classical.choice, Quot.sound]`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `admit`, `implemented_by`, `#eval`, `partial` in the eight files: no hit.
  `sh scripts/forbidden-scan.sh`: `forbidden-scan: clean`.
- Every theorem the note names exists. `exists_jost_atBot_of_phase` has the type of `exists_jost_atBot` by `rfl`, and `tort M M r = r`: both compiled
  in a scratch file outside the repository.
- Named in a header or the note, and not in the axioms file: `exists_ingoingP`, `eq_zero_of_asympP_atBot`, `IsScatteringP.up_fraction`, `.trans_up`,
  `.norm_up_refl`, `flux_coeffP`, `isUpScatteringP_linear`, `AsympP.congr_phase`, `exists_reference`, `exists_volterra`, `solves_of_system`,
  `norm_kerP_le`, `kE_hasDerivAt`, `QxE_continuous`, `QxE_tendsto_atBot`, `QxE_tendsto_atTop`, `extremal_q_eq`, `rho_pos`, `Del_extremal`, and the
  `tortE_…`, `rOfE_…` lemmas other than three. Many are used by theorems that are printed. `flux_coeffP`, `isUpScatteringP_linear` are not used by any
  that is, so nothing on record covers them.

## Verdicts

| Target | Lean | Verdict |
|---|---|---|
| Wronskian limit, reciprocity, flux with phases | `Greybody/Phase.lean:231, 249, 263` | ok, for arbitrary `θm`, `θp` |
| change of phase | `Greybody/Phase.lean:197`, `Greybody/PhaseLine.lean:384` | ok |
| scattering layer with phases | `Greybody/PhaseLine.lean` | ok; existence under `PCoefficient`, and `NoModeP` unless `ωq > 0` |
| solutions with prescribed amplitudes | `Greybody/PhaseJost.lean:339, 372, 385` | ok |
| extremal tortoise coordinate and inverse | `Greybody/ExtremalTortoise.lean` | ok, for `0 < M` |
| coefficient, phase, limits | `Greybody/ExtremalPotential.lean` | ok; words in finding 4 |
| wave equation for any tortoise function | `Greybody/ModeGeneral.lean:64, 119, 207` | ok, at a point |
| first law, `a < M` | `Greybody/HoleArea.lean:61, 78, 87, 100, 108` | ok, about `absorbed` |
| solutions, flux, gain, `a = M` | `Greybody/Extremal.lean:74-184` | ok |
| threshold | `Greybody/Extremal.lean:126, 269` | ok; empty for `lam ≤ m²`, not for `lam > m²` |
| `M² − J` | `Greybody/Extremal.lean:222-269` | ok, about `absorbed` |

**`flux_identityP` by hand.** For `f ~ (A, B)`, `g ~ (C, D)` with the same `θ`, `p`: `f g′ − f′ g` tends to `2ip(AD − BC)`, because
`e^{−iθ} e^{iθ} = 1` whatever `θ` is and the waves are bounded. With `g = ū ~ (B̄, Ā)` the limit is `2ip(|A|² − |B|²)`. `Q` is real, so the
Wronskian is constant, and the two ends agree. Nothing about `θ′` is used.

**Can `AsympP` be misused with a `p` that is not the limit of `θ′`?** Not to get anything false: the identity is then still one between limits of a
constant Wronskian. If `θ′ → k ≠ p` the hypotheses force zero amplitudes. For `u ~ A e^{−iθ}`, integrating `u′ ~ −ipA e^{−iθ}` over a bounded interval
gives `p/k` times the change of `u` (for `k = 0`, a change `−ipAh` where there is none), so `A = 0`. `PCoefficient` with such a `p` cannot be satisfied. In
`extremal_coefficient` the `p` are the limits of the derivatives: `kE → q` (`kE_tendsto_atBot`) and `om`.

**`extremal_coefficient`** proves both fields for `0 < M`, `ω ≠ 0`, `q ≠ 0`, every `lam`, with nothing assumed: the left from `exists_jostP_atBot`, whose
five hypotheses are theorems of `ExtremalPotential.lean`, the right from `exists_jost_atTop` and `QxE_integrableOn_Ici`.

**`exists_jostP_atBot`.** The system in the header, put into `u = a e^{−iθ} + b e^{iθ}`, gives `u′ = −ik a e^{−iθ} + ik b e^{iθ}` and `u″ + Qu = 0`
identically (Sage: both differences are 0). The bound on the kernel is right: `2(|K| + |L|) = (|Q − k²| + |k′|)/|k|`. The cut-off is sound:
`k₂ = q + (k − q)σ` stays within `|q|/2` of `q`, because `σ = 0` where `k` is not controlled; it is `k` for `x ≤ x₁ − 1`, and the phase correction is an
integral from `x₁ − 1` of a function that vanishes to its left, so the phases agree there exactly. This is where `q ≠ 0` is used.

**The coefficient, derived independently** (Sage, starting from `(ΔR′)′ + (K²/Δ − lam)R = 0`, `K = (r² + M²)ω − Mm`, `R = u/√(r² + M²)`):
`tortE′ = (r² + M²)/(r − M)²`; the coefficient equals `Qr M M om m lam`; `thetaE′ = kE`; `kE′` is the derivative;
`thetaE = qx + mr/(2M) + m log(r − M)`. All differences are 0. The first-order term gives `x(Q − q²) → −2qm`; at `q = 0` the second-order term gives `m² − lam`.

**`extremal_wave`**: `□Φ = 0` for `kerrBL M M` at a point `p` with `r > M`, `sin θ ≠ 0`, for `S` of class `C²` on the line that satisfies the spheroidal
equation at `p 2`. No regularity on the axis, no eigenvalue condition, `m` real. The docstring says so.

**`hole_area_change`, `extremal_gap_change`** differentiate `area y.1 (spin y)` and `y.1² − y.2` in `y = (M, J)`, at `(M, Ma)` and `(M, M²)`, along
`absorbed om m R`. By hand: `2M(1 − |R|²) − (m/ω)(1 − |R|²) = (2M/ω)(ω − m/(2M))(1 − |R|²)`, which with the flux is `(2M/ω²)q²|T|²`.
`superradiance_is_penrose_step` applies `penrose_step` with `J = Ma > 0`.

## Numbers (a test, not a proof; printed only)

`M = 1`. `u″ + Qr u = 0` with `r` carried along by `dr/dx = (r − 1)²/(r² + 1)`, DOP853 (relative tolerance 1e-11, absolute 1e-13, step at most 0.5), from
`u = e^{−iΘ}`, `u′ = −i kE u` at `r − 1 = s₀` to `x = 2·10⁴`. `s₀ = 4e-3, 2e-3, 1e-3, 5e-4`, that is `x₀ = −510, −1011, −2013, −4014`. `|T|² = 1/|A|²` is
extrapolated linearly in `s₀` from the last two.

| `ω, m, lam` | `q` | `\|R\|` at `s₀ = 5e-4` | `\|T\|²` | `ω(1 − \|R\|²)` | `q\|T\|²` |
|---|---|---|---|---|---|
| 0.75, 1, 2 | +0.25 | 0.00604808 | 2.999883 | 0.749973 | 0.749971 |
| 1.0, 1, 2 | +0.5 | 0.00008529 | 1.999999 | 1.000000 | 1.000000 |
| 0.6, 1, 6 | +0.1 | 0.99939153 | 7.29892e-3 | 7.2994e-4 | 7.2989e-4 |
| 0.3, −1, 2 | +0.8 | 0.19853423 | 0.360219 | 0.288175 | 0.288175 |
| 0.5, −2, 6 | +1.5 | 0.03966316 | 0.332809 | 0.499213 | 0.499213 |
| 0.3, 1, 2 | −0.2 | 1.00032573 | 9.77343e-4 | −1.95470e-4 | −1.95469e-4 |
| 0.45, 1, 2 | −0.05 | 1.00008121 | 1.46152e-3 | −7.3092e-5 | −7.3076e-5 |
| 0.45, 1, 1.2 | −0.05 | 1.00157599 | 2.83863e-2 | −1.41951e-3 | −1.41931e-3 |
| 0.7, 2, 6 | −0.3 | 1.00001399 | 6.5310e-5 | −1.9586e-5 | −1.9593e-5 |
| 0.9, 2, 3 | −0.1 | 1.00121979 | 2.19676e-2 | −2.19696e-3 | −2.19676e-3 |

- `|R| > 1` in the five band rows and in no other. The two flux columns agree to between three and six digits.
- The flux test is weak as evidence: a run keeps the Wronskian, so it returns `kE(x₀)`, and `kE(x₀) → q` (for the first row 0.25199600, 0.25099900,
  0.25049975, 0.25024994). What tests the asymptotics is that `A` itself converges, next item.
- **The phase is needed.** With the phase the argument of `A` settles (first row 1.85727, 1.86124, 1.86323, 1.86423). Started from the plane wave `e^{−iqx}`,
  `u′ = −iqu`, it does not: 3.1210, 2.4308, 1.7392, 1.0468, a step of about `−m log 2 = −0.693` for each halving of `s₀`. For `m = 2` the step is
  `−1.39`, for `m = −1`, `+0.69`. Only the argument fails to converge: `|A|`, and so `|R|` and `|T|`, tend to the same values.
- Moving the outer cut from `2·10³` to `2·10⁴` (four modes, `s₀ = 1e-3`) changes `|T|²` by less than 1e-6 relative and `|R|` by at most 1.7e-7.
- `x(Q − q²)` at `r − 1 = 1e-3, 1e-6, 1e-9` (60 digits): for `(0.3, 1, 2)` 0.40286382, 0.40000563, 0.40000001 against `−2qm = 0.4`; for `(0.5, −2, 6)`
  6.0364272, 6.0000779, 6.0000001 against 6. All ten modes agree in the same way.
- `x²Q` at `ω = m/2`: for `(m, lam) = (1, 2)` −1.0108, −1.0000246, −1.0 against −1; `(1, 0.5)` → 0.5; `(2, 6)` → −2; `(2, 3)` → 1; `(3, 20)` → −11.

**The threshold solution of finding 1.** `ω = m/2`, started as `u = 1`, `u′/u = p/x₀`, `p = 1/2 − √(1/4 + lam − m²)`, at `r − 1 = 1e-2, 1e-3, 2.5e-4`:

| `m, lam` | `p` | `u(x₀)/u(−10)` | `u′/u` at `x = −10` | `\|R\|` |
|---|---|---|---|---|
| 1, 2 | −0.6180 | 0.1364, 0.03256, 0.01381 | 0.06182199, 0.06182384, 0.06182384 | 1.0000000000 |
| 1, 1.2 | −0.1708 | 0.5772, 0.3878, 0.3059 | 0.01674309, 0.01675253, 0.01675260 | 1.0000000000 |
| 2, 6 | −1.0000 | 0.04796, 0.004786, 0.001196 | 0.08037410, 0.08037438, 0.08037438 | 1.0000000000 |

The solution tends to 0 at the horizon and its value away from the horizon does not depend on the start. `|R| = 1` is automatic for a real solution.
`lam` at `Mω = m/2`: lowest eigenvalues of the spheroidal equation of `extremal_wave`, in 30 associated Legendre functions, `m = 1`: 1.19971, 5.14261;
`m = 2`: 2.85516, 8.66441; `m = 3`: 4.99479, 12.62925; `m = 4`: 7.62673, 17.06207. Only the lowest for `m = 2, 3, 4` is below `m²`.

## What was tried in order to break it

- `m = 0`, `q = 0`, `ω < 0`, `M ≤ 0`, `lam` of either sign, in every statement of `Extremal.lean`: only the words fail (findings 1, 2, 4, 9).
- A false `p` or an arbitrary `θ` in `AsympP`: above.
- `PCoefficient` as a hidden assumption: it is proved for the extremal hole.
- `rOfE` as a chosen value: it is the inverse for `0 < M`, and every statement that uses it as such assumes `0 < M`.
- The band in case `A = 0`: `extremal_gain` allows it, and says only `|A| < |B|`. In the five band runs `A ≠ 0`.

## Not checked

- That `Bogoliubov.kerr_wave`, on which `kerr_mode_of_tortoise` rests, is right for `waveOpC (kerrBL M M)`: taken from its own check. The radial equation
  it leads to agrees with the known one (above).
- `first_law_mass`, `penrose_step`, `Jost.lean`, `Line.lean`: read or used, not checked again.
- The note's section "Search": its file counts, and the Sage and Markdown files it cites. A search of `Vendor`, `Theorems`, `Definitions` for "extremal"
  with wave, throat, tortoise, reflect, mode, scatter found no earlier Lean statement of these theorems.
- The existence and non-existence claims of finding 1 in Lean. A theorem that builds the solution for `lam > m²` would settle the threshold there.
- `NoModeP` on the band.
- That the energy and angular momentum of the mode are in the ratio `ω : m`.
