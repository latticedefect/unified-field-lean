# ClassicalLimit: the waves against the classical billiard

Lean: `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean` and the files of `ClassicalLimit/`, namespace
`RH.GravityLaw.ClassicalLimit`. Main theorems: `waves_and_cycles`, `odd_trace_formula`, `determinants_not_entire`, `que_of_lindenstrauss_soundararajan`, `que_iff_limits`.

## Targets

| Target | Lean | Status |
|---|---|---|
| 1. Trace formula of the odd spectrum, `TraceData.Trace` for the `TraceData` built from the waves | `odd_trace_formula`, `exists_odd_trace`, `odd_trace_converges` | Proved, no hypothesis |
| 2a. `mayer s` nuclear on a Banach space of holomorphic functions on a disc | `mayerOp_nuclear`, `fn_mayerOp` | Proved, `Re s > 1/2` |
| 2b. The determinants entire in `s` | `determinants_not_entire` (`detMinus_not_entire`, `detPlus_not_entire`, `detMinus_pole`, `detPlus_pole`, `detE_neg_half_ne`, `detE_pos_zero_ne`) | **Refuted, negation proved**: neither is entire; the true form `Gamma(2s-1)` times an entire function is proved |
| 2c. Their product is the Selberg zeta function of the modular surface | `selbergZeta_classes`, `orbitClasses` | Proved, no hypothesis, `Re s > 1` |
| 2d. The `s_j` of the odd waves are zeros; which factor | `detPlus_wave`, `basis_zeros`, `wave_mem_extU` | Proved: the factor `det(1 + L_s)`; `s_j` is in the region, `s_j != 1/2` |
| 3. Quantum unique ergodicity | `que_of_lindenstrauss_soundararajan`, `que_of_limits_noEscape`; also `que_iff_limits`, `que_of_limit`, `mean_equidist`, `mean_count` | **Proved under two named Props**: `LimitsAreArea` (Lindenstrauss) and `NoEscape` (Soundararajan) |

### 2b, refuted in Lean

The target "det(1 - L_s) and det(1 + L_s) are entire in s" is false, and its negation is now a theorem (`determinants_not_entire`, `ClassicalLimit.lean`):
- `detMinus_not_entire`, `detPlus_not_entire` (`ClassicalLimit/Poles.lean`): no entire `D` equals `Det (mayerOp s)` (resp. `Det (-mayerOp s)`) on `Re s > 1`.
- `detMinus_pole`: `(s - 1/2) det(1 - L_s)` tends to `(1/2) detE (-1) (1/2) != 0`, a simple pole at `s = 1/2`.
- `detPlus_pole`: `s Gamma(2s-1) detE 1 s` tends to `-(1/2) detE 1 0 != 0`, a simple pole at `s = 0` of the continuation of `det(1 + L_s)`
  (whose part on `Re s > 0` is holomorphic, `detPlusC`).
- What is proved positively: `det(1 -/+ L_s) = Gamma(2s-1) detE(-/+1, s)` with `detE` entire (`Meromorphic.lean`).

How the two values are shown nonzero, all in Lean:
1. `FredholmKer.lean`: `exists_ker_of_fdet_eq_zero`, the converse of `fdet_eq_zero`: for a matrix bounded by `a_i b_k` with `a, b` summable,
   `fdet A = 0` gives a nonzero null vector of `1 + A` in `l1`. Proof: the operator is compact (`isCompactOperator_of_rowBound`, a norm limit of
   rank-one operators); by Mathlib's Fredholm alternative (`IsCompactOperator.hasEigenvalue_or_mem_resolventSet`) either `-1` is an eigenvalue or
   `1 + T` is invertible; in the second case `det(1 + A_N) det(1 + B_N) -> 1` for the matrix `B` of `(1 + T)^{-1} - 1`, which contradicts `fdet A = 0`.
2. `GaussRigid.lean`, two maximum principles for the Gauss map on `[0, 1]`: `gauss_rigid_one` (`g = L_1 g + C`, `g` continuous, `g(0) = 0` gives
   `g = 0`; the maximum of `g(x)(1 + x)` is carried to the points `1/(x + n) -> 0`) and `gauss_rigid_half` (`a = L_{1/2} a + C`, `a` C1, `a(0) = 0`
   gives `a = 0`; the maximum of `|a'(x)|(1 + x)^2` is carried with the opposite sign).
3. `Poles.lean`: a null vector of the regularised matrix at `s = 1/2` (for `-1`) is a function `a` on the disc with `a(0) = 0` and
   `a = L_{1/2} a + C` after division by `z` (`exists_div`, `arr_half_one`); at `s = 0` (for `+1`) its derivative `g` satisfies `g = L_1 g + C`, `g(0) = 0`
   (`arr_zero_one`, `hasSum_arr_row_one`, where the pole of zeta leaves the constant). By the rigidity, real and imaginary parts vanish on `[0, 1]`, and
   a power series vanishing on a segment is zero (`eq_zero_of_fn`).

The numbers of the first check (`compute/sage/gravity_law/ClassicalLimit/verify/poles.out`, `colloc.out`: residues -0.81421 at `1/2`, 0.86726 at `0`) agree in sign with
`(1/2) detE(-1)(1/2)` and `-(1/2) detE(1)(0)`; the Lean does not compute the values, only that they are not zero.

### 3, what is proved and what is missing

`que_of_lindenstrauss_soundararajan : LimitsAreArea -> NoEscape -> QuantumUniqueErgodicity` (`ClassicalLimit.lean`; the proof is
`que_of_limits_noEscape`, `ClassicalLimit/QueLimits.lean`). Proved in Lean: `waveP hb j`, the probability measure `|psi_j|^2 dA` on the table;
tightness of the family from `NoEscape` (`isTight_waveP`, with the compact `lowTile Y`); Mathlib's Prokhorov theorem
(`isCompact_closure_of_isTightMeasureSet`) and the metrizability of the weak topology give, for every subsequence, a further subsequence converging
to a probability measure `nu`; `LimitsAreArea` makes `nu = c * area`, mass one fixes `c = 1/area`, and the subsequence criterion gives the limit.

The two named Props, the exact missing statements:
- `LimitsAreArea` (`QueLimits.lean`): for every wave basis, every `phi : N -> N` tending to infinity and every probability measure `nu` on the half plane
  with `waveP hb (phi n) -> nu` weakly, `nu = c * volume.restrict tile` for some `c`. This is Lindenstrauss's theorem (Annals 163, 2006: every quantum
  limit of Hecke-Maass forms on `SL2(Z)\H` is a constant multiple of the area).
- `NoEscape` (`QueLimits.lean`): for every wave basis and `eps > 0` there is `Y` with `int_{tile, Im z > Y} |psi_j|^2 <= eps` for all `j`. This is
  Soundararajan's theorem (Annals 172, 2010, which gives the bound `O(log Y / sqrt Y)`).
Neither is equivalent to QUE as a statement: `LimitsAreArea` says nothing about mass escaping, and `NoEscape` nothing about the shape of the limit.
The earlier route, `que_iff_limits` (QUE iff `WaveLimitsExist`), is kept; `WaveLimitsExist` is as strong as QUE, which is why the new route was built.
No microlocal lift, entropy bound or measure classification (Lindenstrauss), and no Hecke-multiplicative bound on the cusp mass (Soundararajan), is in
these files.

## The proof of the trace formula

1. `PointPair`, `WaveEigen`: every odd Hecke wave is an eigenfunction of every point-pair kernel `k(u(z,w))`, `k` continuous of compact
   support, with eigenvalue `hsel k s` (`opk_wave`). By the Fourier coefficients of the wave (`coeff_numbers`), the Fourier integral of a power
   of the height for `Re s > 1/2`, and continuity down to the line.
2. `PreTrace`: Parseval in `L2(tile)` against an approximate identity (`kapF` of `WaveBasis/Family`):
   `sum_j hsel k s_j` is the integral over the tile of the kernel summed over the reflection group (`pretrace`).
3. `Unfold`: the sum over a union of conjugacy classes is one integral for each class (`unfold_classes`), from two fundamental domains of the
   group on `H x classes`.
4. `Classes`, `ClassesTwo`: one class of order two, one of order three, the translations by `n >= 1`, the two walls `x = 0`, `x = 1/2`, each
   with a domain of its centraliser. `GaussReduction`, `OrbitClasses`, `HypClasses`: the hyperbolic classes are the primitive closed orbits of
   the Gauss map with their repetitions (`cd_hyp`).
5. `Ray`, `OrbTerms`, `CuspTerm`: the integrals. Parabolic elements and walls each diverge; below a height `Y` their logarithms cancel
   (`cusp_limit`).
6. `GeoSide`: `trace_kernel`, the formula for a kernel. `AbelInv`: a kernel for every even `g`, `C4` of compact support. `Kernels`, `HSide`: the
   terms as integrals against `h` (`trace_GT`).
7. `TraceAdm`: extension to the class `Adm` (even, holomorphic on `|Im z| < 1/2 + d`, `O((1+|z|)^(-2-d))`), using Weyl's law
   (`WeylLaw.weyl_of_waveBasis`) on the waves and the periodic-point bounds (`summable_mult`) on the orbits.

The constants of `oddKernel`, which an earlier version recognised from a fit, come out of the integrals unchanged. The earlier numerical test
(`compute/sage/gravity_law/ClassicalLimit/odd_trace.py`, `verify/trace_exact.py`: 57 eigenvalues, 75 orbits, largest residual 2.0e-5 on 185 Gaussians) agrees.

## Defects of the check, and what was done

First check: `OddTraceFormula`, `OrbitClasses`, `MayerMeromorphic` replaced by theorems; `detPlusC`; `wave_mem_extU`; `oddKernel` derived.

Second check (`notes/ClassicalLimit.verify.md`):
- 2b "weakened, neither proved nor refuted": refuted, `determinants_not_entire`, with both poles proved (`detE_neg_half_ne`, `detE_pos_zero_ne`).
- 3 "conditional on `WaveLimitsExist`, as strong as the conclusion": QUE now follows from `LimitsAreArea` and `NoEscape`, the two theorems of the
  literature, each a different statement (`que_of_lindenstrauss_soundararajan`).
- Meromorphic.lean:13 docstring: rewritten, it no longer calls the factorisation the true form of "entire"; `Poles.lean` proves the poles.
- QueMean.lean:295 docstring of `mean_equidist`: now states the limit `cW g * int_tile f`.
- QueMean.lean:10 `que_of_limits` -> `que_of_limit`; CompTrace.lean:10 `hasSum_diag` -> `tendsto_diag`.
- PreTrace.lean:10-11: `pretrace_point` is now described at a point where the series converges absolutely, and both lines carry the conjugates.
- Vendor.lean lists none of the files of `ClassicalLimit/`: not repaired here. `Vendor.lean` is not one of this module's files and the brief forbids
  editing it; `sh scripts/mk_roots.sh` adds them. The module target `Vendor.Whole.Dec24.GravityLaw.ClassicalLimit` builds them all.

## Searched and reused

This pass, `rg --no-ignore --hidden -i` over `*.lean`, `*.md`, `*.tex`, `*.sage`, `*.py` of the whole repository (outside `.lake/packages`):
`lindenstrauss|soundararajan|unique ergodic|quantum unique|QUE`; `subconvex|triple product|ichino|watson`; `quantum ergodic|shnirelman|zelditch|
microlocal|egorov|semiclassical measure`; `measure rigidity|measure classification|ratner|entropy.*ergodic|kolmogorov.sinai|metric entropy`;
`rankin.?selberg`; `ergodic theorem|birkhoff ergodic|hopf`; `geodesic flow`. Matches outside this module for QUE: only `READ_BILLIARD.md`, `NEEDS.md`
(the request), a Sierra reading note and an errata note; no Lean. Rankin-Selberg: `Vendor/Whole/Dec22/HartnollAdelic/RankinPole.lean`,
`RankinAverage.lean`, `WaveSymSq*.lean` and `Vendor/Whole/Dec24/GravityLaw/WaveRamanujan` were found; none states a cusp-mass bound, so `NoEscape`
does not follow from them as they stand. `Vendor/Whole/Dec24/GravityLaw/GaussErgodic/Birkhoff.lean` (another module) is the ergodic theorem for the
Gauss map, a classical statement; it does not enter the quantum limit. Mathlib (searched in `.lake/packages/mathlib`): Prokhorov's theorem
(`MeasureTheory/Measure/Prokhorov.lean`), metrizability of the weak topology (`LevyProkhorovMetric.lean`), the Fredholm alternative for compact operators
(`Analysis/Normed/Operator/Compact/FredholmAlternative.lean`); all three are used.

Earlier passes: `serret|gauss reduction|eventually periodic|reduced form|continuant|hyperbolic class|cutting sequence`; `selberg transform|abel
transform|point-pair`; `selberg trace|pretrace|trace_formula` over `*.lean`.

Reused by import:
- `BilliardBound` (`ReflectionGroup`, `Fold`, `Kernel`, `Operator`), `WaveBasis` (basis, approximate identity), `WeylLaw`.
- `HartnollAdelic` (`WaveCoeff`, `WaveEuler`, `WaveL`, `Whittaker`, `GaussMeasure`, `CycleDilation`).
- `Nov03/TriangleGeometric` (`digamma_re_series`), the definitions of `TraceData`, `gFun`, `reDigammaHalf`.

## Next

1. `NoEscape`: Soundararajan's bound on the mass of `|psi_j|^2` above height `Y`, from the Hecke relations of the waves (`HeckeWave.hecke`) and the
   Fourier expansion (`coeff_numbers`); the `RankinAverage` / `WaveSymSq` files are the nearest Lean.
2. `LimitsAreArea`: Lindenstrauss's measure classification (microlocal lift to `SL2(R)`, Hecke recurrence, positive entropy, rigidity).

## Build and axioms

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.ClassicalLimit`: `Build completed successfully (11016 jobs).` No `sorry`, `axiom`, `native_decide`,
`unsafe`, `implemented_by` or `#eval` in the files. New files this pass: `ClassicalLimit/FredholmKer.lean`, `GaussRigid.lean`, `Poles.lean`,
`QueLimits.lean`.

`scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/ClassicalLimit.lean` (output also in `compute/sage/gravity_law/ClassicalLimit/axioms3.out`):

```
'RH.GravityLaw.ClassicalLimit.waves_and_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.basis_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.wave_mem_extU' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.selbergZeta_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.orbitClasses' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.differentiable_detE' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detMinus_eq_Gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detPlus_eq_Gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.differentiableOn_detPlusC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mayer_meromorphicOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.odd_trace_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.odd_trace_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.exists_odd_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.que_iff_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.que_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mean_equidist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mean_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.trace_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.trace_GT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.pretrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.opk_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.unfold_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.cd_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.cd_ell2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.cd_ell3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.cd_par' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.cd_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.orb_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.cusp_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.adm_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detPlus_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mayerOp_nuclear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.fn_mayerOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.Tr_eq_of_nuclear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.Det_mayerOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.hasSum_Tr_Fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mayer_selberg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.perR_three_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mayer_perW' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.exists_perW_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detPlus_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.bkl_cycle_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.no_extension_at_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.determinants_not_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detMinus_not_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detPlus_not_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detE_neg_half_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detE_pos_zero_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detMinus_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detPlus_pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.exists_ker_of_fdet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.isCompactOperator_of_rowBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.Rigid.gauss_rigid_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.Rigid.gauss_rigid_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.que_of_lindenstrauss_soundararajan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.ClassicalLimit.que_of_limits_noEscape' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.isTight_waveP' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.integral_waveP' depends on axioms: [propext, Classical.choice, Quot.sound]
```
