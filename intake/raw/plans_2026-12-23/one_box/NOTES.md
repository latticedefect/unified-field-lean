# one_box (2026-12-23): one finite box gives the uniform gap of the 4D Wilson lattice

Tom, 2026-12-23: "can you please look at seths repo and the new stuff there", then "Write the join".

The Lean is in the tree: `Vendor/Whole/Dec23/OneBox/`, namespace `RH.OneBox`, 72 theorems. `Axioms.lean` prints the axioms of
each into `axioms.out`: all `[propext, Classical.choice, Quot.sound]`. Each module compiles in under 10 s.

## The result

`Z(t, a, b, c)` is the Wilson partition function of `SU(N)` on the periodic box `t × a × b × c` (`boxZ`), and

    boxDefect N β L₀ = 1 − Z(2L₀, 2L₀, 2L₀, 2L₀) / Z(L₀, 2L₀, 2L₀, 2L₀)².

- **`uniformGap_of_box`**: for `β ≥ 0`, if `boxDefect N β L₀ < 1/80` for one `L₀ ≥ 2`, then
  `RH.TransferOperator.UniformGap N β`.
- **`transfer_hasRatio_of_box`**, with the rate: if the defect is at most `u`, `0 < u < 1/80`, then `transfer N L β` has the
  ratio `e^{−δ}`, `δ = −log(80u)/L₀`, at every side `L ≥ 2L₀`, not only at multiples of `L₀`.
- **`uniformGap_strong`**: for `0 ≤ β < 1/245760` the box `L₀ = 2` satisfies it (`smallBox_strong`), so `UniformGap N β` holds
  there for every `N`. This shows that the hypothesis can be met at `β > 0`. The bound is crude: it uses only
  `0 ≤ 1 − Re tr/N ≤ 2`.

`UniformGap` asks about every volume. `SmallBox N β` asks for one inequality between two integrals over finitely many links.

| Module | Theorems | What |
|---|---|---|
| `Doubling` | 17 | the criterion for a positive function of four periods (`Box Z`): Mathlib only, no lattice |
| `SiteKernel` | 26 | the transfer kernel on any finite slice with three shift maps, symmetric and positive; at `(ℤ/L)³` it is `transferKernel` by `rfl` (`siteKernel_cube`) |
| `BoxTorus` | 19 | the partition function on a box, unchanged when two axes are exchanged (`siteZ_congr`), and the trace of the slice kernel (`siteZ_time`); `box_boxZ`: it satisfies `Box`; `boxZ_wilson`: at `L⁴` it is `wilsonPartitionFunction N L β` |
| `OneBox` | 10 | the join to `transfer`, `HasRatio` and `UniformGap`, and small coupling |

## The proof

1. In one direction `Z(n) = ∑ λ_i^n` with `λ_i ≥ 0`. A purity `Z(2n)/Z(n)² ≥ 1 − v` becomes `≥ 1 − (2/3)v²` at `2n`
   (`Spectral.double`).
2. Exchanging axes carries this to boxes with one more side doubled, at the cost of `v ↦ 2v` (`cross`, `Box.side`). After the
   four directions the defect at the next scale is at most `80v²` (`Box.scale`, `Box.scales`), so `80v` squares at each scale.
3. All four sides doubled: `Z(4M, …) ≥ (1 − 80v²) Z(2M, …)^16` (`Box.whole`). For `2M ≤ L ≤ 4M` the purity on the cube `L` is at
   least the same `1 − 80v²`, from `Z(q)^p ≤ Z(p)^q` for `p ≤ q` in each direction (`Box.between`).
4. Purity `≥ 1 − u` with `u < 1/2` leaves one eigenvalue `λ`, the others with `λ_i^n ≤ u/(1−u) λ^n` (`exists_top`).

## Where it comes from

The statement is Seth Schultz's, for `SU(2)`: `CoupledBoxData.uniform_gap_4D` and
`wilson_conditional_physical_rate_unrestricted`, in his private `lattice-collab`, branch `yang-mills` at `a85548f47b`
(`scratch/antigravity/coupled-purity-doubling-4d-lean-2026-12-08`, `…/rect-wilson-unrestricted-purity-4d-2026-12-14`). His 17 files
were compiled at our pin outside the repository on 2026-12-23 (his flags, `maxHeartbeats = 4000000`): no error, standard axioms on
the seven main theorems. Nothing of his is imported or copied here. What differs:

- every `SU(N)`, on this tree's `transfer`;
- step 3 replaces his induction on the dimension. His covers every spatial box with sides `≥ 2L₀`; this covers cubes, which
  is what `UniformGap` asks;
- one ratio for the operator (`HasRatio`), where his is for the ordered eigenvalues.

`ym_gap` has the four-direction criterion with the threshold `2⁻¹⁴` on the defect of all four directions
(`TraceDoublingFour.gap_of_delta`), and a one-box start on OpenAI's lattice for every compact group, at the sides
`n₀ b₀ ⋯ b_{k−1}` (`TorusFactor.wilson_block_ratio`, `FoldTrajectory.ratioBaseAt_of_barBlockStart`), at its own pin.

## What it does not say

- **`SmallBox 2 β` at weak coupling is open.** Nothing here bounds the defect at large `β`. This is a reduction, not a mass gap.
- `SmallBox` is sufficient for `UniformGap`. The converse is not proved.
- `δ` is in lattice units at one coupling. Nothing about the continuum, and the bridge from this lattice law to OpenAI's is
  still missing.

## The rest of Seth's branch, as read on 2026-12-23

No push since 2026-12-15; his checkpoint says the work is paused. Read: the write-ups and statements of the two spectral
packets, the continuum map and pair, and the main notes of the block estimates (`r36-wilson-blocks`). Not read: the other
packets of 13–15 December beyond their headers, and the roughly 250 commits from 15 November to 9 December (numerical
experiments, the 2D O(3) work, his modules 88–101).

- **An equivalent form of the box input** (`wilson_purity_deficit_equiv_hellinger`, SU(2)): with `p_x` the law of the slice at
  half the period given the slice `x` at time 0, `E[H²(p_X, p_Y)] ≤ defect ≤ 2 E[H²(p_X, p_Y)]`, `H` the Hellinger distance.
  It turns the input into the forgetting of one slice by another. Not in this tree.
- **Model controls** (his Lean, on free-field spectra, not on the lattice theory): a massless free model has defect above `0.63`
  at every size, and a free field of mass `M ≥ 12` in units of the box has defect below `1/80`.
- **A negative**: his test on neighbouring time blocks fails on every fixed box once `β` is large (`fixed_obstruction`,
  `TWIST.md`), so for that test the size must grow with `β`.

## Attack points

- `SmallBox 2 β` at large `β`, directly or through the half-period form above.
- A larger range of small `β` than `1/245760`.
- The bridge from this lattice law to OpenAI's `YM.Wilson.law`.
