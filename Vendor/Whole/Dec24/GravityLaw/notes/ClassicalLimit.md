# ClassicalLimit: the waves against the classical billiard

Lean: `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean` and 18 files in `ClassicalLimit/`, namespace
`RH.GravityLaw.ClassicalLimit`. Main theorem: `waves_and_cycles`.

## What is proved, with no hypothesis

`L_s` is the tree's `mayer s` (`GaussMeasure.lean`), the transfer operator of the Gauss map (the eras of `bkl`).

1. **The space.** `W`: functions `∑ a_j (⅔(z−1))^j` with `∑|a_j| < ∞`, holomorphic on `|z−1| < 3/2` (`DiscSpace`).
   `mayerOp s : W →L W` is `mayer s` on the disc (`fn_mayerOp`) and is nuclear (`mayerOp_nuclear`), for `Re s > ½`.
2. **The trace and the determinant.** `Tr` is the diagonal sum; `Tr_eq_of_nuclear`: it equals `∑ φ_n(x_n)` for every nuclear
   representation. `fdet` is the limit of the `N × N` determinants (`tendsto_detN`); `Det_eq_exp`: it is
   `exp(−∑ Tr Tⁿ/n)` whenever that series converges absolutely.
3. **Traces are sums over orbits.** `hasSum_Tr_Fix`: `Tr L_sⁿ = ∑ μ^{−2s}/(1 − (−1)ⁿ μ^{−2})` over the points of `(0,1)` of period
   `n` under the Gauss map. The convergence bound `summable_mult` uses the tree's `mayer_one_gauss`.
4. **Mayer's identity** (`hasProd_mayer_selberg`, `mayer_selberg`), `Re s > 1`:
   `det(1 − L_s) det(1 + L_s) = ∏_O ∏_{k≥0} (1 − e^{−(s+k) len O})`, over the primitive closed orbits `O` of the square of the Gauss
   map. `len O` is computed from the orbit; for the cycles of `bkl_cycle` it is the `2 log(x+1)` of `cycle_dilation`
   (`bkl_cycle_orbit`).
5. **Continuation.** `detMinus`, `detPlus` are holomorphic on `Re s > 0`, `s ≠ ½`, and equal the two determinants on `Re s > ½`.
6. **The odd waves.** For every `HeckeWave ψ s lam`:
   - `perR_three_term`: `P(ζ) − P(ζ+1) = −ζ^{−2s} P(1 + 1/ζ)`, `P(ζ) = ∫₀^∞ (t/(ζ²+t²))^s ∂ₓψ(it) dt`. Green's form of `ψ` and the
     kernel over the ideal triangle `(−1, 0, ∞)`, on whose sides `ψ` vanishes; at the cusps only the finite energy is used.
   - `mayer_perW`: `mayer s f = −f` for `f(z) = P(z+1)`, at the wave's own `s` on `Re s = ½`. The tree's series converges
     there because `f(0) = P(1) = 0` (`perR_one`, `summable_perW`).
   - `exists_perW_ne_zero`: `f ≠ 0`.
   - `detPlus_wave`: `detPlus s = 0`. `detPlus` has no zero in `Re s > 1` (`detPlus_ne_zero`).

## Targets

| Target | Lean | Status |
|---|---|---|
| 1. Trace formula of the odd spectrum | `OddTraceFormula` (the exact statement), `oddTraceData`, `oddKernel`, `orbTerm`, `Adm`, `adm_example` | **Not proved.** Stated as a `Prop`; the tree's `TraceData` is built from the waves |
| 2a. `mayer s` nuclear on a space of holomorphic functions | `mayerOp_nuclear`, `fn_mayerOp` | Proved for `Re s > ½` |
| 2b. The determinants entire in `s` | `differentiableOn_detMinus`, `differentiableOn_detPlus`, `no_extension_at_half` | **Corrected**, below |
| 2c. The product is the Selberg zeta function | `mayer_selberg` | Proved over the closed orbits of the era map |
| 2c'. The same over the classes of `SL₂(ℤ)` | `selbergZeta_classes` | Proved under the named `Prop` `OrbitClasses` |
| 2d. The `s_j` of the odd waves are zeros; which factor | `detPlus_wave`, `basis_zeros` | Proved: the factor `det(1 + L_s)` |
| 3. Quantum unique ergodicity | `QuantumUniqueErgodicity` (the exact statement) | **Not proved.** Stated as a `Prop` |

### What was corrected in 2b

"Entire in `s`" is not kept.
- The tree's `mayer s` is a `tsum`; on a function with `f(0) ≠ 0` it diverges for `Re s ≤ ½`, where Lean gives it the value `0`.
- `(L_s 1)(0) = ζ(2s)` has a pole at `s = ½`. `no_extension_at_half` proves no operator-valued function continuous at `½` agrees with
  `mayerOp` on `Re s > ½`.
- What is proved instead is holomorphy on `Re s > 0`, `s ≠ ½`. The continuation to `ℂ` is the unproved `Prop` `MayerMeromorphic`.
- Not proved: that a determinant itself (rather than the operator) has a pole at `½`.

### The named `Prop`s

- `OrbitClasses`: a length-preserving bijection between `Orb` and the primitive hyperbolic classes of `SL₂(ℤ)` (Gauss reduction).
  Used only by `selbergZeta_classes`.
- `MayerMeromorphic`, `OddTraceFormula`, `QuantumUniqueErgodicity`: used by no theorem.

## The numerical test behind `OddTraceFormula`

`scratch/ClassicalLimit/odd_trace.py`, output `odd_trace.out`; a quick test, not a receipt. Odd level-one spectral parameters below 45
from LMFDB `maass_rigor` (57 values, typed in to 8 digits), 75 orbits of length at most 6, 185 test functions
`cos(r u) e^{−r²/162}`. The area term is fixed; six coefficients are fitted.
- With the sign `(−1)^{rn}` on the orbits: largest residual `2.04e-5` against values up to `4.50`.
- Without the sign: `1.44`.
- Fitted: `0.06251, 0.09623, −0.08274, −0.00001 (Re ψ(1+ir)), −0.07957, 0 (h(0))`. `oddKernel` uses
  `1/16, 1/(6√3), −3 log 2/(8π), 0, −1/(4π), 0`. These closed forms were recognised from the fit, not derived.
- The `h(0)` column was entered as the constant `1` with every test function having `h(0) = 1`.

The script tests the formula on Gaussians; it says nothing about the class `Adm` beyond them.

## What was searched, and what was reused

Searched with `rg --no-ignore --hidden` over `*.lean`: `HeckeWave|mayer_const_zero|TraceData|cycleMatrix_eigen|cycle_dilation`;
`fredholm|nuclear operator|traceclass|trace_class|IsNuclear`; `quantum unique ergod|QUE|Lindenstrauss|Soundararajan|selberg
zeta|Selberg trace`; `trace.?formula`. Over `*.md, *.sage, *.py, *.tex`: `mayer's operator|determinant`, `transfer operator`,
`selberg zeta`, `quantum unique ergod`, `bkl_mayer`. Listings were cut at 30 to 100 files and most matches were not opened, so this is not a
claim that nothing more is on disk. In particular the kernel and determinant files of `RankCircuits/LT/Kernel` and the Yang–Mills port were
not opened.

Reused: `HartnollAdelic/GaussMeasure` (`mayer`, `mayer_const_zero`, `mayer_one_gauss`, `gaussMap_inv_add`, `hasSum_sub_succ`), `CMEpochs`,
`CycleDilation`, `WaveCoeff`, `WaveMellin` (`gx`, `gx_S`, `series_bound`), `WaveLambda` (`lambda`), `BilliardBound`, `GravityLaw/WaveBasis`,
the horn and triangle definitions.

Seen and not used:
- `Ports/GrhCompact/Lib/Shimura/TraceFormula`: by its lemma names, traces over definite quaternion forms.
- `Vendor/P2M` `fredholmDeterminant`: finite free modules, polynomial.

Earlier test in the record: `intake/raw/plans_2026-12-22/hartnoll_adelic/scratch/bkl_mayer_zeros.out` has the odd parameters at zeros of
`det(1+L)`, the even one and the `ρ/2` at zeros of `det(1−L)`. The odd half of that is now `detPlus_wave`.

## Next

1. `OrbitClasses`: Gauss reduction in `SL₂(ℤ)`.
2. `OddTraceFormula`: the operators `Kop` of `WaveBasis` have the waves as eigenvectors; the step is their trace as an integral of the kernel over the
   tile, unfolded over the conjugacy classes of the reflection group.
3. `QuantumUniqueErgodicity`.

## Build and axioms

`check.sh Vendor.Whole.Dec24.GravityLaw.ClassicalLimit`: `Build completed successfully (10976 jobs).` No `sorry`, `axiom`,
`native_decide`, `unsafe`, `implemented_by` or `#eval` in the files.

```
'RH.GravityLaw.ClassicalLimit.waves_and_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.basis_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detPlus_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.selbergZeta_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.adm_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mayerOp_nuclear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.fn_mayerOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.Tr_eq_of_nuclear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.Det_mayerOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.hasSum_Tr_Fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mayer_selberg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.hasProd_mayer_selberg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.perR_three_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.mayer_perW' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.exists_perW_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.detPlus_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.differentiableOn_detPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.differentiableOn_detMinus' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.det_mul_eq_selbergZeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.bkl_cycle_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.ClassicalLimit.no_extension_at_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```
