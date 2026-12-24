# ClassicalLimit: check of the Lean against its targets (second check, 2026-12-24)

Read: `ClassicalLimit.lean`, `Axioms/ClassicalLimit.lean`, `Defs.lean`, `notes/ClassicalLimit.md`, and in the 38 files of `ClassicalLimit/` every
docstring, definition and theorem statement. Of the proofs only a few were read (`ClassicalLimit.lean`, the end of `TraceAdm.lean` and of
`QueMean.lean`); the others are left to the kernel. Scratch and outputs: `scratch/ClassicalLimit/verify/`.

## Build

- `check.sh Vendor.Whole.Dec24.GravityLaw.ClassicalLimit`: `Build completed successfully (11012 jobs)`, no error.
- `check.sh Axioms/ClassicalLimit.lean`: 43 theorems, each `[propext, Classical.choice, Quot.sound]` (`axioms2.out`).
- No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`. The word search hits only "partial" in docstrings.
- The module does not use `Defs.lean`: no metric occurs in it.

## Verdicts

| Target | Lean | Verdict |
|---|---|---|
| 1. Trace formula of the odd spectrum | `odd_trace_formula` TraceAdm.lean:612, `exists_odd_trace` ClassicalLimit.lean:137 | ok |
| 2a. Nuclear | `mayerOp_nuclear` MayerOp.lean:307, `fn_mayerOp` :268 | ok, `Re s > 1/2` |
| 2b. Determinants entire | `differentiable_detE` Meromorphic.lean:451, `detMinus_eq_Gamma` :552, `detPlus_eq_Gamma` :556 | weakened: the target as written is false (numerically), and the Lean has neither it nor its negation |
| 2c. Product is the Selberg zeta function | `selbergZeta_classes` ClassicalLimit.lean, `orbitClasses` OrbitClasses.lean:587 | ok, `Re s > 1` |
| 2d. The odd `s_j` are zeros; parity | `basis_zeros` ClassicalLimit.lean:84, `detPlus_wave` Continuation.lean:491 | ok, factor `det(1 + L_s)` |
| 3. Quantum unique ergodicity | `que_iff_limits` ClassicalLimit.lean:161 | conditional on `WaveLimitsExist` (:154) |

## Target 1

- The left side is the sum over an arbitrary Hilbert basis of Hecke waves. `exists_waveBasis` shows that one exists, and `adm_example` that `Adm` is not empty.
- `oddKernel` is a closed formula, but it is not assumed: `GT.geoK_kinv` (HSide.lean:265) derives it from the orbital integrals.
- `odd_trace_converges` rules out a `tsum` that is 0 for lack of convergence.
- Numbers, with the Lean's constants and nothing fitted (57 eigenvalues up to 45, 75 orbits up to length 6), largest residual by Gaussian width `S`
  (`trace_widths.out`): `S = 2`: 2e-7, 3: 3e-11, 4: 3e-10, 5: 1e-9, 6.5: 3e-9, 8: 6e-7, and `S = 9`: 2.0e-5 (`trace_exact.out`). Without the sign `(-1)^(rn)` it is 4.49 at
  `S = 9`. A small `S` needs longer orbits and a large `S` more eigenvalues than the lists hold; that this accounts for the larger residuals was not tested.

## Target 2b

A second discretisation, by interpolation on [0.2, 1.8], not the Lean's matrix (`colloc.sage.py`, `colloc.out`), agrees with the first check (`poles.out`):

| | `det(1 - L_s)` | `det(1 + L_s)` |
|---|---|---|
| `s = 1/2` | pole, residue -0.81421 | finite, 2.3183 |
| `s = 0` | finite, 4.4777 | pole, residue 0.86726 |

- So neither factor is entire. What is proved, `Gamma(2s-1)` times an entire function, is an upper bound on the poles and agrees with these values.
- What would settle the target in Lean: `detE (-1) (1/2) ≠ 0` and `detE 1 0 ≠ 0`, which would prove that the two poles are there.
- At `s = 3` the product is 0.99526692180, equal to the orbit product to length 12.
- `|det(1 + L_s)|` is 5.5e-12 and 3.1e-12 at the odd parameters 9.5337 and 12.1730, and 2.19 at the even 13.7798, where `|det(1 - L_s)|` is 1.3e-10.

## Target 3

- `QuantumUniqueErgodicity` (:146) is the target's statement. No theorem proves it.
- `WaveLimitsExist` is equivalent to it by `que_iff_limits`, so the hypothesis is as strong as the conclusion.
- Proved without hypothesis: `que_of_limit`, `mean_equidist`, `mean_count` (QueMean.lean:613, 296, 469).
- A search of the repository's Lean, `.md` and `.tsv` files for Lindenstrauss, Soundararajan, "quantum unique" finds no Lean outside this module.

## Docstrings that say more than, or differ from, the Lean

- Meromorphic.lean:13: "the true form of 'the determinants are entire in `s`'". That the poles occur is not proved.
- QueMean.lean:295: "The mean of the waves is the area". The statement is the limit `cW g * ∫_tile f`.
- PreTrace.lean:10: "at almost every point of the table". `pretrace_point` is at a point where the series is assumed to converge absolutely.
- PreTrace.lean:11: `∑_j hsel k s_j`. The statement has the complex conjugates.
- QueMean.lean:10 names `que_of_limits`, and CompTrace.lean:10 names `hasSum_diag`. The theorems are `que_of_limit` and `tendsto_diag`.

## Not in the library root

`Vendor.lean` lists none of the 38 files of `ClassicalLimit/` (checked by name); `sh scripts/mk_roots.sh` was not run here.
