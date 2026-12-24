# ClassicalLimit: check of the Lean against its targets (third check, 2026-12-24)

Read: `ClassicalLimit.lean`, `ClassicalLimit/QueLimits.lean`, `ClassicalLimit/FredholmKer.lean`, `Axioms/ClassicalLimit.lean`, `Defs.lean`,
`WaveBasis.lean` and `notes/ClassicalLimit.md` in full; parts of the proofs in `Poles.lean` and `GaussRigid.lean`; in the other files of
`ClassicalLimit/` every docstring, definition and theorem statement, not the proofs, which are left to the kernel.
Scratch and outputs: `compute/sage/gravity_law/ClassicalLimit/verify/`.

## Build

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.ClassicalLimit`: `Build completed successfully (11016 jobs)`, no error (`build3.out`).
- `scripts/lean_queue.sh Axioms/ClassicalLimit.lean`: 58 theorems, each `[propext, Classical.choice, Quot.sound]` (`axioms3.out`).
- No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`. The search hits only the word "partial" in docstrings.

## Verdicts

| Target | Lean | Verdict |
|---|---|---|
| 1. Trace formula of the odd spectrum | `odd_trace_formula` TraceAdm.lean:612, `odd_trace_converges` :619, `exists_odd_trace` ClassicalLimit.lean | ok |
| 2a. Nuclear | `mayerOp_nuclear` MayerOp.lean:307, `fn_mayerOp` :268 | ok, `Re s > 1/2` |
| 2b. Determinants entire | `determinants_not_entire` ClassicalLimit.lean:183; Poles.lean:596, 607, 614, 641 | **the target is false and its negation is proved** (entered as ok: the list of verdicts has none for a refuted target) |
| 2c. Product is the Selberg zeta function | `selbergZeta_classes` ClassicalLimit.lean, `orbitClasses` OrbitClasses.lean:587 | ok, `Re s > 1` |
| 2d. The odd `s_j` are zeros; parity | `basis_zeros` ClassicalLimit.lean, `detPlus_wave` Continuation.lean:491 | ok, factor `det(1 + L_s)` |
| 3. Quantum unique ergodicity | `que_of_lindenstrauss_soundararajan` ClassicalLimit.lean:175 | conditional on `LimitsAreArea` (QueLimits.lean:68) and `NoEscape` (:74) |

## Target 1

- The sum runs over any Hilbert basis of Hecke waves; `exists_waveBasis` gives one, and `adm_example` shows that `Adm` is not empty.
- `oddKernel` (HSide.lean:27) is a closed formula, but `GT.geoK_kinv` (HSide.lean:265) derives it from the orbital integrals.
- `odd_trace_converges` rules out a `tsum` that is 0 for lack of convergence. `lenT_eq` (HypClasses.lean:500) gives the lengths `2 log μ`.
- The numerical test is the second check's and was not rerun: largest residual 2.0e-5 at width 9 (`trace_exact.out`, `trace_widths.out`).

## Target 2b

`detMinus_not_entire` and `detPlus_not_entire` say that no entire function equals `Det (mayerOp s)`, or `Det (-mayerOp s)`, on `Re s > 1`; neither has a
hypothesis. The poles are at `s = 1/2` (`detMinus_pole`) and `s = 0` (`detPlus_pole`).

New numbers, from the Lean's own matrix `matE` cut at 40 x 40 (`dete.py`, `dete.out`), against the second check's interpolation (`colloc.out`):

| | Lean's matrix | interpolation |
|---|---|---|
| `detE (-1) (1/2)` | -1.6284219 | |
| residue of `det(1 - L_s)` at 1/2 | -0.8142109 | -0.81421 |
| `detE 1 0` | -1.7345215 | |
| residue of `det(1 + L_s)` at 0 | 0.8672607 | 0.86726 |
| product at `s = 3` | 0.995266921804 | 0.99526692180 |

`detE 1 (1/2)` is 2e-12 (Lean: 0). At the odd parameter 9.5337, `|detE 1| / |detE (-1)|` is 4e-12.

## Target 3

- `QuantumUniqueErgodicity` is the target's statement. It is proved only from the two Props; no theorem of the tree proves either Prop.
- The hypotheses on a basis can be met (`exists_waveBasis`), so the Props are not empty statements.
- Each Prop alone is a different statement from the conclusion. Together they are equivalent to it: a hand argument, not in Lean, gives the converse
  (test functions of compact support fix the weak limit, and bound the mass above a height for all but finitely many `j`).
- Proved without hypothesis: `que_of_limit`, `mean_equidist`, `mean_count` (QueMean.lean:613, 296, 469).
- `lindenstrauss|soundararajan|quantum unique` over all `*.lean` of the repository: only this module's files.

## Docstrings

The six defects of the second check are repaired. No docstring read in this check claims more than its statement.

## Not in the library root

`Vendor.lean` imports of `GravityLaw` only `Defs` and `OpenaiTwo` (lines 8115, 8116), so neither `ClassicalLimit` nor its files are in it.
