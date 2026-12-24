# ClassicalLimit: the waves against the classical billiard

Lean: `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean` and the files of `ClassicalLimit/`, namespace
`RH.GravityLaw.ClassicalLimit`. Main theorems: `waves_and_cycles`, `odd_trace_formula`, `que_iff_limits`.

## Targets

| Target | Lean | Status |
|---|---|---|
| 1. Trace formula of the odd spectrum, `TraceData.Trace` for the `TraceData` built from the waves | `odd_trace_formula`, `exists_odd_trace`, `odd_trace_converges` | Proved, no hypothesis |
| 2a. `mayer s` nuclear on a Banach space of holomorphic functions on a disc | `mayerOp_nuclear`, `fn_mayerOp` | Proved, `Re s > 1/2` |
| 2b. The determinants entire in `s` | `differentiable_detE`, `detMinus_eq_Gamma`, `detPlus_eq_Gamma`, `differentiableOn_detPlusC`, `mayer_meromorphicOn` | Corrected and proved, below |
| 2c. Their product is the Selberg zeta function of the modular surface | `selbergZeta_classes`, `orbitClasses` | Proved, no hypothesis, `Re s > 1` |
| 2d. The `s_j` of the odd waves are zeros; which factor | `detPlus_wave`, `basis_zeros`, `wave_mem_extU` | Proved: the factor `det(1 + L_s)`; `s_j` is in the region, `s_j != 1/2` |
| 3. Quantum unique ergodicity | `que_iff_limits`, `que_of_limit`, `mean_equidist`, `mean_count` | **Not closed.** Equivalent to the unproved `Prop` `WaveLimitsExist` |

### 2b, the correction

"Entire" is not what holds. Proved instead: `det(1 - L_s) = Gamma(2s-1) E_-(s)` and `det(1 + L_s) = Gamma(2s-1) E_+(s)` with `E_-`, `E_+`
entire (`detE (-1)`, `detE 1`), on `Re s > 0`, `s != 1/2`. So both continue meromorphically to the plane, with poles at most at
`s = 1/2, 0, -1/2, ...`; and `E_+(1/2) = 0` (`detE_half`), so `det(1 + L_s)`, the factor of the odd waves, is holomorphic on all of
`Re s > 0` (`detPlusC`).
- Not proved in Lean: that a pole is really there. The numbers are in `scratch/ClassicalLimit/verify/poles.out`
  (`det(1 - L_s)` at `1/2`, residue -0.81421; `det(1 + L_s)` at `0`, residue 0.86726).
- The vector that gives `E_+(1/2) = 0`: `(1 + L_s)(1 - (z+1)^(-2s)) = 1` (`nullV_eq`), and that function vanishes at `z = 0`.

### 3, what is missing

`WaveLimitsExist` (ClassicalLimit.lean): for every Hilbert basis of Hecke waves and every continuous `f` of compact support,
`int_tile f |psi_j|^2` converges, to whatever limit. `que_iff_limits` proves that this is equivalent to `QuantumUniqueErgodicity`: by the
trace formula a limit can only be the mean of `f`. `mean_equidist` with `mean_count` is the equidistribution in the mean, with a smooth
cut-off in the frequency. The literature's proof of the convergence (Lindenstrauss 2006, Soundararajan 2010) was not started: no
microlocal lift, entropy bound, measure classification or bound on the mass in the cusp is in these files.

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
(`scratch/ClassicalLimit/odd_trace.py`, `verify/trace_exact.py`: 57 eigenvalues, 75 orbits, largest residual 2.0e-5 on 185 Gaussians) agrees.

## Defects of the check, and what was done

- `OddTraceFormula` a `Prop`: replaced by the theorem `odd_trace_formula`.
- `OrbitClasses` a `Prop`: replaced by the theorem `orbitClasses`; `selbergZeta_classes` has no hypothesis.
- `MayerMeromorphic` a `Prop`: replaced by `mayer_meromorphicOn` and the sharper Gamma factorisation.
- `detPlus` excluding `1/2`: `detPlusC`. `s != 1/2` for the waves: `wave_mem_extU`, now in `waves_and_cycles`.
- `oddKernel` not derived: derived.
- Docstrings of `Joins`, `FiniteDet`, `TraceOrbits`, `PeriodFn`, `ClassicalLimit`: corrected.
- `QuantumUniqueErgodicity`: still open, reduced to `WaveLimitsExist`.

## Searched and reused

Searched in this pass with `rg --no-ignore --hidden` over `*.lean`: `serret|gauss reduction|eventually periodic|reduced form|continuant|hyperbolic
class|cutting sequence`; `lindenstrauss|soundararajan|measure rigidity|unique ergodic`; `selberg transform|abel transform|point-pair`;
`selberg trace|pretrace|trace_formula`. The listings were cut at 30 to 60 files and not every match was opened, so this is not a claim that
nothing more is on disk; the notes, Sage and Python files were not searched again in this pass.

Reused by import:
- `BilliardBound` (`ReflectionGroup`, `Fold`, `Kernel`, `Operator`), `WaveBasis` (basis, approximate identity), `WeylLaw`.
- `HartnollAdelic` (`WaveCoeff`, `WaveEuler`, `WaveL`, `Whittaker`, `GaussMeasure`, `CycleDilation`).
- `Nov03/TriangleGeometric` (`digamma_re_series`), the definitions of `TraceData`, `gFun`, `reDigammaHalf`.

## Next

1. `WaveLimitsExist`.
2. A Lean proof that `detE (-1) (1/2) != 0`, which would make the pole of `det(1 - L_s)` at `1/2` a theorem.

## Build and axioms

`check.sh Vendor.Whole.Dec24.GravityLaw.ClassicalLimit`: `Build completed successfully (11012 jobs).` No `sorry`, `axiom`, `native_decide`,
`unsafe`, `implemented_by` or `#eval` in the files.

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
```
