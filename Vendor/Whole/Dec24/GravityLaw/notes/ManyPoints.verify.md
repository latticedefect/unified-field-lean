# ManyPoints: verification

Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`. Outputs: `scratch/ManyPoints/verify/` (`build.out`, `axioms.out`, `numeric.py`, `numeric.out`).

**Build.** `check.sh Vendor.Whole.Dec24.GravityLaw.ManyPoints`: "Build completed successfully (10964 jobs).", exit 0, no errors.
`check.sh .../Axioms/ManyPoints.lean`: 62 lines, all `[propext, Classical.choice, Quot.sound]`.
**Forbidden constructs** (`sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `extern`, `partial def`): none.

| Target | Verdict | Where |
|---|---|---|
| 1 products of waves | ok | `ManyPoints/WaveProducts.lean:121,129,141,151,159`; hypothesis removed by `Continuum.lean:39` |
| 2 uncoupled evolution | ok | `ManyPoints/FreeEvolution.lean:48,51,61,102,114,120` |
| 3 coupled operator and eigenvalues | ok, for `ε ≥ 0` | `ManyPoints/Coupled.lean:126,131,169,179,240,269,292,299,305,310` |
| 4 symmetry | weakened | `ManyPoints/Symmetry.lean:101,160,268,323,364`, `Obstruction.lean:53`, `Shift.lean:179,195` |
| 5 continuum | conditional on `ContinuumRemaining T` | `ManyPoints/Continuum.lean:51,96,112,210,214,218`, `Lattice.lean:233,270` |

## Target 3
`mem_op_iff` (`FormOperator.lean`) says the operator is that of the form, `re_inner_formM` (`Coupled.lean:109`) that the form is
gradient plus `ε ∫ (∑ d²)|u|²`. `lamN` is tied to a Hilbert basis of eigenvectors, so it counts multiplicity. The space is infinite-dimensional
(`Coupled.lean:61`). `ham_core` has the hypothesis `hV : (∑ d²) F ∈ L²` (`Coupled.lean:180`); no lemma shows it for a nonzero `F`.

## Target 4
- `hamH_W`, `hamH_heckeDiag` are about `hamH` (`Symmetry.lean:46`), a pointwise differential expression on `C²` functions of all of `ℍᴺ`, with the
  unfolded distance. The coupled operator of target 3 is `ham` on `L²(tileᴺ)`. No theorem says anything about `ham` and `W`, or `ham` and a Hecke operator.
- `heckeDiag_not_oddEach` (`Obstruction.lean:53`) and `heckeH_not_comm` (`Symmetry.lean:364`) use a function supported on orbits of single points
  (`Obstruction.lean:61`, `Symmetry.lean:397`). Such a function is `0` in `L²`, so neither gives a statement on the state space.
- Quick test (`numeric.out`, `N = 2`, `z = (0.3+10i, 0.1+7i)`): the coupling of the table representatives is `0.255553` at `z` and `0.254714` at `2z`,
  while the unfolded one is unchanged. So the coupling of the state space is not invariant under the Hecke maps, and the commutation proved for `hamH`
  does not carry over. The `L²` statement is not in the Lean.
- What is proved about `ham` itself is translation along the circle.

## Target 5
- `continuumExistence_iff` is correct, and `ContinuumRemaining` is open. No clause is `True`.
- `Isotropic` (`Continuum.lean:179`) does not say what its docstring says (speed `1`). Take a Gaussian field with mode weights `|p|^{-1-α}`, `0 < α < 1`, and
  energies `E = c|p|`. The ratio of the falls tends to `c^α / cos(πα/2)`. At speed `c = 1` that is not `1` (`α = 1/2`: limit `1.4142`, computed `1.4083`
  at `r = 10⁻⁴`); at `α = 1/2` it is `1` for speed `c = 1/2` (computed `0.9970`). So the clause rejects a speed-1 field and accepts a speed-½ one.
  This is a quick test of the covariance of the field, not of `connTwo` for a bounded observable.
- `Interacting` (`Continuum.lean:185`) asks only that a connected two-point function depends on time; a free field does that. The model
  (`ChallengeSpec.lean`, `TraceTest.excludes`) has a clause that excludes free fields; there is none here.
- `latK` is built on `eigB`, an eigenbasis picked by `Classical.choose` (`Lattice.lean:115,137`). The lowest eigenvalue is not proved simple, so the correlations
  are not shown to be independent of that choice.

## Docstrings that say more than the Lean
- `Symmetry.lean:18`: "with coupled points only the diagonal ones are [conserved]". No conserved Hecke operator of `ham` is proved, and `Obstruction.lean` says they do not act.
- `Obstruction.lean:10-12`: "on the state space ... they do not act". The theorem is about pointwise functions, with a witness that is null in `L²`.
- `Coupled.lean:10,178`: "acts on the core as" leaves out the hypothesis `hV`.
- `Continuum.lean:175-178`: "waves travel along the circle with speed 1"; see above.
- `Continuum.lean:209`: "interacting"; the clause also admits free fields.
