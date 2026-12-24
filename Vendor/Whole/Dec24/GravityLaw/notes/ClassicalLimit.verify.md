# ClassicalLimit: check of the Lean against its targets

Files read in full: `ClassicalLimit.lean`, the 18 files of `ClassicalLimit/`, `Axioms/ClassicalLimit.lean`, `Defs.lean`, `notes/ClassicalLimit.md`.
Scratch and outputs: `scratch/ClassicalLimit/verify/`.

## Build

- `check.sh Vendor.Whole.Dec24.GravityLaw.ClassicalLimit`: `Build completed successfully (10976 jobs)`, exit 0 (`build.out`).
- `check.sh Axioms/ClassicalLimit.lean`: 21 theorems, each `[propext, Classical.choice, Quot.sound]`, exit 0 (`axioms.out`).
- No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`. The word search hits only "partial" in three docstrings.
- The module does not use `Defs.lean` (no metric occurs in it).

## Verdicts

| Target | Lean | Verdict |
|---|---|---|
| 1. Trace formula of the odd spectrum | `OddTraceFormula`, ClassicalLimit.lean:166, a `def : Prop` | missing |
| 2a. Nuclear | `mayerOp_nuclear` MayerOp.lean:307, `fn_mayerOp` :268 | ok, `Re s > 1/2` |
| 2b. Determinants entire | `differentiableOn_detMinus/Plus` Continuation.lean:453, 457 | weakened |
| 2c. Product over the closed orbits | `hasProd_mayer_selberg` SelbergProduct.lean:345 | ok, `Re s > 1` |
| 2c'. Selberg zeta function of the modular surface | `selbergZeta_classes` ClassicalLimit.lean:78 | conditional on `OrbitClasses` (:74) |
| 2d. The odd `s_j` are zeros, parity | `detPlus_wave` Continuation.lean:491, `mayer_perW` PeriodFn.lean:283 | ok, factor `det(1 + L_s)` |
| 3. Quantum unique ergodicity | `QuantumUniqueErgodicity`, ClassicalLimit.lean:174, a `def : Prop` | missing |

## 2b: what is true, and what the module says

Computed from the operator's matrix, continued with Hurwitz zeta values, sizes 36 and 50 (`poles.out`):

| `s0` | `det(1 − L_s)` | `det(1 + L_s)` |
|---|---|---|
| 1/2 | pole, `(s − 1/2) det → −0.81421` | finite, `2.3183` |
| 0 | finite, `4.4777` | pole, `s det → 0.86726` |
| −1/2 | pole, `0.90721` | finite, `−1.2415` |
| −1 | finite (near 0) | finite, `−0.42154` |
| −3/2 | pole, `0.23927` | finite, `−0.17919` |
| −5/2 | pole, `0.08177` | finite, `−0.03422` |

- "Entire" is false for both factors, so a correction is needed.
- At `s = 1/2` only `det(1 − L_s)` has a pole. `det(1 + L_s)`, the factor of the odd waves, has a removable singularity there. The Lean excludes 1/2 for both.
- The proved region is `Re s > 0`, `s ≠ 1/2`. The continuation to the plane is the unproved `MayerMeromorphic` (ClassicalLimit.lean:89).
- `no_extension_at_half` (Joins.lean:73) is about the operator, not the determinants.

## Checks that passed

- Wave parameters are in the region of continuation: `scratch/.../verify/Check.lean` proves `HeckeWave ψ s lam → s ∈ extU`, and that a zero of `detPlus` in `extU` exists
  (from `wave_on_half_line`, `exists_heckeWave`); standard axioms. So `detPlus s = 0` is not a value at the excluded point. The module does not state this.
- `IsWaveBasis` is satisfiable (`exists_waveBasis`), so the two open Props do not have an empty hypothesis.
- Product: at `s = 3`, `det det = 0.995266921804`, orbit product to length 12 `0.995266921806`; at `3 + i` agreement to 1e-11 (`mayer.out`).
- Parity: `|det(1+L)|` is `6e-10`, `4e-6` at the odd parameters 9.5337, 12.1730 and `2.19` at the even 13.7798, where `|det(1−L)|` is `2e-4`.
- `OrbitClasses`: the numbers of cyclic even words and of `SL2(Z)` classes (narrow class numbers) agree for every trace 3 to 60 (`classes.out`). A count, not a proof.
- `oddKernel` with its exact constants, nothing fitted: largest residual `2.0e-5` with the sign, `4.49` without (`trace_exact.out`), on 185 Gaussian tests.
  This uses the same 57 eigenvalues and 75 orbits as the original fit, so it is not independent data.

## Docstrings that say more than the Lean

- Joins.lean:10-11: "the determinants of `mayer s` … continue past the point ½, not through it". Not proved, and numerically false for `det(1 + L_s)`.
- Joins.lean:72: "The operator has a pole". Proved: no family continuous at 1/2 extends it.
- FiniteDet.lean:18-19: the determinant's "value at `z = ±1` is the Selberg zeta function". Only the product of the two values is.
- TraceOrbits.lean:13-14: "becomes the Selberg zeta function of the modular surface". Unconditionally only the product over Gauss-map orbits; the surface needs `OrbitClasses`.
- ClassicalLimit.lean:37-38: "there every odd Hecke wave has …", `there` being `Re s > 0`, `s ≠ 1/2`. The statement does not give `s ≠ 1/2` (true, see above).
- ClassicalLimit.lean:109: "The area, elliptic and boundary terms of the table". No theorem derives them; the constants were recognised from a fit.
- PeriodFn.lean:145: "`perR (1/a) = −a^{2s} perR a`". Proved only: `perR ψ s 1 = 0`.
