# transfer_operator (2026-12-23): the time transfer operator of the 4D Wilson lattice

Tom, 2026-12-23: "can we move on YM now?", "update the notes on where we are with YM", then "Start the operator".

The Lean is in the tree: `Vendor/Whole/Dec23/TransferOperator/`, namespace `RH.TransferOperator`, 88 theorems.
`Axioms.lean` prints the axioms of each into `axioms.out`: all `[propext, Classical.choice, Quot.sound]` or fewer. No theorem
has an open input. Each module compiles in under 10 s at about 3.4 GB.

## What it is

The lattice is the one already in the tree, `StatementsV3.LatticeSite L = (ℤ/L)⁴` with links in `SU(N)`, Wilson action
`β ∑ (1 − Re tr/N)` and product Haar measure (`Vendor/Whole/Dec18/SethWilsonNotes/Seth/Statements.lean`). Time is the
coordinate 0. The operator acts on the real `L²` of the spatial links of one time slice.

| Module | Theorems | What |
|---|---|---|
| `KernelOperator` | 15 | the operator of a continuous kernel on a compact space: symmetric, compact, composition, Hilbert–Schmidt pairing (Mathlib has none of this) |
| `KernelTrace` | 11 | the cyclic integral of a kernel is the trace of the power of its operator; a compact symmetric operator has a countable eigenbasis; `∑ λ_i^T` is the cyclic integral for `T ≥ 2` |
| `SliceKernel` | 29 | the slice, its action, the kernel with the time links integrated out: continuous, positive, at most 1, symmetric, blind to a gauge transformation of either slice (Gauss's law) |
| `LatticeTrace` | 13 | the 4D lattice cut into slices, and the partition function as the trace |
| `KernelGap` | 4 | a symmetric kernel bounded below, with a positive operator, has a simple top eigenvalue and a ratio `r < 1` |
| `LatticeGap` | 16 | positivity, a gap at every volume, and the statement of the uniform gap |

## The results

1. **It is the transfer operator of that lattice** (`partition_eq_cyclic`, `transfer_spectrum`): for `L ≥ 2`,
   `wilsonPartitionFunction N L β = ∑ λ_i^L` over the eigenvalues of `transfer N L β`, with a countable Hilbert basis of
   eigenvectors.
2. **It is positive for `β ≥ 0`** (`transfer_nonneg`, `transfer_spectrum_nonneg`): the `λ_i` are `≥ 0`. The kernel is the
   gauge average of `exp(β/N ∑ Re tr(V U⁻¹))`, the exponential of a Gram kernel (`exp_form_nonneg`).
3. **It has a gap at every volume** (`transfer_hasRatio`): for each `L` and `β ≥ 0` there is `r < 1` with the top eigenvalue
   `λ` simple and `‖transfer f‖ ≤ r λ ‖f‖` off its eigenvector.
4. **The uniform gap is stated** (`UniformGap N β`): one `e^{−δ}` for every `L ≥ L₀`. It holds at `β = 0`
   (`uniformGap_zero`), where the operator is the projection onto the constants.

## What it does not say

- Nothing about `UniformGap` at any `β > 0`. The `r` of result 3 depends on `L` and the proof gives no rate: it uses only
  that the kernel has a positive minimum, which goes to 0 as the slice grows.
- Nothing about the continuum. `δ` is in lattice units at one coupling.
- It is not yet `ym_gap`'s `FoldTrajectory.RatioBaseAt`. That is the same statement for OpenAI's lattice law
  (`YM.Wilson`), at their reference coupling and for every compact simple group. A bridge between the two lattice laws is
  not in Lean. The plaquette weight has the same form, `e^{−β(1 − Re tr/N)}`.
- The operator is on all of `L²`, not on the gauge-invariant functions. The kernel is blind to gauge transformations, so
  nothing outside them survives a step; that is not stated as a theorem about the operator.

## Searched before starting

`Vendor/` and `Definitions/` for definitions and theorems named `transfer`, `timeStep`, `kineticKernel`, `sliceKernel`,
`sliceOp`, `osHilbert`, `osTransfer`: only the 2D `YMCentre.Toy2D.toyS`. The spec read was `ym_gap`'s `SliceGaussLaw`
(declarations) in `intake/raw/ym_gap_wick_2026-12-14/YMGap/`; nothing was copied from it.

## Attack points

- `UniformGap N β` for small `β > 0`: `ym_gap` has it on OpenAI's lattice for `18 tanh β < 1` (`StrongSlice.sliceRatio_strong`).
- `UniformGap 2 β` at large `β`: the open input of the 4D mass gap (`dag/YM_MAP.md` §8.5). Nothing in the record supplies a
  mechanism.
- The bridge from `latticeHaar` with `wilsonAction` to OpenAI's `YM.Wilson.law`.
