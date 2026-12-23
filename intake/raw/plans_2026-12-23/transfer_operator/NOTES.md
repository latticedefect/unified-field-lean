# transfer_operator (2026-12-23): the time transfer operator of the 4D Wilson lattice

Tom, 2026-12-23: "can we move on YM now?", "update the notes on where we are with YM", then "Start the operator", then "Start
small-β gap".

The Lean is in the tree: `Vendor/Whole/Dec23/TransferOperator/`, namespace `RH.TransferOperator`, 158 theorems.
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
| `SwapExpansion` | 20 | two copies of a local weight: exchanging them kills every term with no chain of cells between two sets of sites (`swap_bound`) |
| `KernelChain` | 13 | `n` steps of a kernel operator as an integral over chains; eigenvectors are continuous; the ratio from the other eigenvalues |
| `SlabWeight` | 20 | the links and plaquettes of `n` time steps; at most 40 cells share a link with a given one, whatever `L` |
| `SmallCoupling` | 17 | the uniform gap for `0 ≤ β ≤ 1/160` |

## The results

1. **It is the transfer operator of that lattice** (`partition_eq_cyclic`, `transfer_spectrum`): for `L ≥ 2`,
   `wilsonPartitionFunction N L β = ∑ λ_i^L` over the eigenvalues of `transfer N L β`, with a countable Hilbert basis of
   eigenvectors.
2. **It is positive for `β ≥ 0`** (`transfer_nonneg`, `transfer_spectrum_nonneg`): the `λ_i` are `≥ 0`. The kernel is the
   gauge average of `exp(β/N ∑ Re tr(V U⁻¹))`, the exponential of a Gram kernel (`exp_form_nonneg`).
3. **It has a gap at every volume** (`transfer_hasRatio`): for each `L` and `β ≥ 0` there is `r < 1` with the top eigenvalue
   `λ` simple and `‖transfer f‖ ≤ r λ ‖f‖` off its eigenvector.
4. **The uniform gap is stated** (`UniformGap N β`): one `e^{−δ}` for every `L ≥ L₀`. At `β = 0` the
   operator is the projection onto the constants (`uniformGap_zero`).
5. **The uniform gap at small coupling** (`transfer_hasRatio_rate`, `uniformGap_small`): for every `N`, every side `L ≥ 1` and
   `β ≥ 0` the ratio is at most `40(1 − e^{−4β})`, so `UniformGap N β` holds for `0 ≤ β ≤ 1/160`.

## The proof of result 5

Let `λ` be the top eigenvalue with eigenfunction `ω`, and `κ > 0` another with `h ⊥ ω`. Both functions are continuous.

1. Take two copies `U, U'` of the slab of `n` steps, and `F = (ω h' − h ω')` on the first slice times the same on the last. Its
   integral against both weights is `2 λⁿ κⁿ` (`integral_twist`, `chainZ_eigen`).
2. Each plaquette has weight `w w' = c² + r` on the two copies, `c = e^{−2β}`, `0 ≤ r ≤ (1 − c²) w w'`. Expand in the set `A` of
   plaquettes that contribute `r`. If `A` does not join the first slice to the last, exchange the two copies on the links that `A`
   reaches from the first slice: `F` changes sign and nothing else moves, so the term is 0.
3. Otherwise `A` contains a chain of `n` distinct plaquettes from the first slice. There are at most `|P| 40^(n−1)` such chains,
   and each costs `(1 − e^{−4β})ⁿ`.
4. So `(κ/λ)ⁿ ≤ C n (40(1 − e^{−4β}))ⁿ` for every `n` (`eigen_pow_le`). `C` depends on `L`; since `n` is free, the rate does not.

This is not `ym_gap`'s proof (a cluster expansion of the free energy); nothing was copied from it.

## What it does not say

- Nothing about `UniformGap` for `β ≥ log(40/39)/4 ≈ 0.0063`. There the ratio of result 3 depends on `L` and its proof gives no rate: it uses
  only that the kernel has a positive minimum, which goes to 0 as the slice grows.
- The method of result 5 stops where the chains outnumber their cost, at `40(1 − e^{−4β}) = 1` (`β = log(40/39)/4 ≈ 0.0063`).
  A sharper count moves that edge; it does not reach weak coupling.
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

- A larger range of small `β`: `ym_gap` has `18 tanh β < 1` (`β < 0.0556`) on OpenAI's lattice (`StrongSlice.sliceRatio_strong`).
- `UniformGap 2 β` at large `β`: the open input of the 4D mass gap (`dag/YM_MAP.md` §8.5). `RH.OneBox.uniformGap_of_box`
  (`plans_2026-12-23/one_box/`, another session, the same day) reduces it, at each `β`, to one inequality on one finite box.
  That folder also has `UniformGap N β` for `β < 1/245760` by its own route.
- The bridge from `latticeHaar` with `wilsonAction` to OpenAI's `YM.Wilson.law`.
