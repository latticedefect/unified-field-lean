# one_box (2026-12-23): one finite box gives the uniform gap of the 4D Wilson lattice

Tom, 2026-12-23: "can you please look at seths repo and the new stuff there", then "Write the join"; for the flux split
(below), "Start on SmallBox 2 β at weak coupling", then "Write the three-direction flux split is this joined on preoperly with
the other work".

The Lean is in the tree: `Vendor/Whole/Dec23/OneBox/`, namespace `RH.OneBox`, 159 theorems (72 for the join, 87 for the flux
split). `Axioms.lean` prints the axioms of each into `axioms.out`: all within `[propext, Classical.choice, Quot.sound]`. Each
module compiles in under 20 s.

## The result

`Z(t, a, b, c)` is the Wilson partition function of `SU(N)` on the periodic box `t × a × b × c` (`boxZ`), and

    boxDefect N β L₀ = 1 − Z(2L₀, 2L₀, 2L₀, 2L₀) / Z(L₀, 2L₀, 2L₀, 2L₀)².

- **`uniformGap_of_box`**: for `β ≥ 0`, if `boxDefect N β L₀ < 1/80` for one `L₀ ≥ 2`, then
  `RH.TransferOperator.UniformGap N β`.
- **`transfer_hasRatio_of_box`**, with the rate: if the defect is at most `u`, `0 < u < 1/80`, then `transfer N L β` has the
  ratio `e^{−δ}`, `δ = −log(80u)/L₀`, at every side `L ≥ 2L₀`, not only at multiples of `L₀`.
- **`uniformGap_strong`**: for `0 ≤ β < 1/245760` the box `L₀ = 2` satisfies it (`smallBox_strong`), so `UniformGap N β` holds
  there for every `N`. This shows that the hypothesis can be met at `β > 0`. The bound is crude: it uses only
  `0 ≤ 1 − Re tr/N ≤ 2`. `RH.TransferOperator.uniformGap_small` (another session, same day) proves `UniformGap N β` for
  `β ≤ 1/160` directly, so as a gap this one is superseded; `smallBox_strong` is still the only statement that a box is small.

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

## The flux split: `SmallBox` is confinement and a gap on one box

Tom, 2026-12-23: "Start on SmallBox 2 β at weak coupling". This splits the one input into two statements on the same box.

`z ∈ SU(N)` central with `z² = 1` (for `SU(2)`, `z = −1`, `negOne`). On the slice `a × b × c`, `flip z` multiplies by `z` the
links in the first direction that start on the plane `x₁ = 0`. It is a symmetry of the transfer kernel
(`siteKernel_flip`, from `sAct_twist`, `tAct_twist`: the factors cancel in every plaquette). So `J f = f ∘ flip` commutes with
the transfer operator, `J² = 1`, and the states of a slice split into the even ones (no electric flux through the plane) and
the odd ones (odd flux). The partition function of the box splits the same way, `Z = noFluxZ + fluxZ` (`boxZ_eq_sec`), each a
sum of powers of eigenvalues `≥ 0` (`spectral_sec`), and `0 ≤ fluxZ < noFluxZ` (`fluxZ_nonneg`, `fluxZ_lt`; the second from
`tw_pos`: the trace of `T^n J`, the partition function with 't Hooft's twist on the seam, is positive).

With `φ = fluxZ(L₀)/Z(L₀)` on the box `L₀ × (2L₀)³`, the weight of odd flux in the thermal state at temperature `1/L₀`, and
`u₊ = 1 − noFluxZ(2L₀)/noFluxZ(L₀)²` the defect of the sector with no flux:

    φ ≤ boxDefect N β L₀ ≤ u₊ + 2φ                         (fluxFrac_le_boxDefect, boxDefect_le; boxDefect_two for SU(2))

- **Necessary** (`fluxFrac_lt_of_box`): a small box has `φ < 1/80`. The thermal state of the box must be confined: less than
  `1/80` of its weight on odd electric flux through a plane of side `2L₀`.
- **Sufficient** (`smallBox_of_sectors`): `φ < 1/320` and `u₊ < 1/160` give `SmallBox N β`, so `UniformGap N β`.

The lower bound is the doubling of a positive operator on its two sectors, `Z(2n) = noFluxZ(2n) + fluxZ(2n) ≤ noFluxZ(n)² +
fluxZ(n)² ≤ noFluxZ(n) Z(n)` (`double_le`), since `fluxZ ≤ noFluxZ`. The upper bound uses `noFluxZ(2n) ≤ Z(2n)`.

| Module | Theorems | What |
|---|---|---|
| `Flux` | 25 | a positive symmetric kernel with a measure-preserving involution that is a symmetry of it: `J`, its two sectors, their traces, positivity, the two inequalities (no lattice) |
| `BoxFlux` | 29 | the central twist of the links of a slice, a symmetry of the transfer kernel; the two sectors of a box; the bounds on the box defect; `−1 ∈ SU(2)` |

**What it is the same as.** `ym_gap`'s `FluxCost.double_le_noFlux` (`Z(2N) ≤ Z₀(N) Z(N)`) and `FluxSplit.doublingDefect_split`,
on OpenAI's lattice at its pin; this is the same idea on this tree's operator, in the form of the purity of the box. Nothing
was copied. There, `vortexDeficit_le` is `Φ ≤ 2 D` for the cubic doubling defect; here it is `φ ≤ u` for the box of
`SmallBox`, with no factor.

**What it does not say.**
- Neither half is bounded at weak coupling. `φ` is small exactly when the 't Hooft twist on the seam costs nothing
  (`φ = (1 − Z_twisted/Z)/2`): confinement of the electric flux at temperature `1/L₀`. `u₊` is small when the states with no
  flux have a gap. Both are open, and both are the physics of the problem.
- With one direction, the sector "with no flux" still holds the flux along the other two directions. The three-direction split
  below removes it.
- Nothing about a fixed box at large `β`. With one plane twisted, a flat twisted configuration exists for `SU(2)` (by hand,
  not in Lean: the holonomies of the twisted plane can anticommute), so the twisted partition function does not vanish as `β → ∞`; a lower
  bound on `φ` there needs the weak-coupling analysis of the flat connections, which is not done.

## The flux split in three directions (`FluxThree`, 33 theorems)

The flips through the planes `x₁ = 0`, `x₂ = 0`, `x₃ = 0` (`flipAt z d`, the links in the direction `d` that start on the plane
`x_d = 0`) are three twists of the transfer kernel, and they commute (`twistLinks_comm`: central factors). Nesting the
one-direction construction (`Twist.under`: a twist commuting with `τ` is a twist of each sector kernel of `τ`) gives eight
sectors, one for each sign `(s₁, s₂, s₃)` (`Twist3.leaf`), each a sum of powers of eigenvalues `≥ 0` (`spectral_leaf`).

- **`leaf_eq`**: `leaf s = (1/8) ∑_k s^k T(κ^k)`, `k ∈ {0, 1}³`, with `T(g) = ∫ iter(x, g x)` the trace of `T^n` composed with `g`
  (`twAt`); every `T(κ^k) > 0` (`twAt_pos`).
- `sum_leafB`: the eight sectors add up to the trace. `leafB_le`: the sector `(+, +, +)`, no flux in any direction, is the
  largest. **`double_le_three`**: `Z(2n) ≤ Z₀(n) Z(n)`, `Z₀` that sector.
- On the box: `noFlux3Z` is that sector; `Φ = 1 − noFlux3Z(L₀)/Z(L₀)` on `(2L₀)³` (`fluxFrac3`) is the weight of all the states
  with odd electric flux through at least one of the three planes, and `u₀` (`noFlux3Defect`) the defect of the rest.

      fluxFrac ≤ Φ ≤ boxDefect N β L₀ ≤ u₀ + 2Φ
      (fluxFrac_le_fluxFrac3, fluxFrac3_le_boxDefect, boxDefect_le_three; boxDefect_two_three for SU(2))

- `fluxFrac3_lt_of_box`: a small box has `Φ < 1/80`. `smallBox_of_sectors3`: `Φ < 1/320` and `u₀ < 1/160` give `SmallBox N β`.
- The lower bound is now the flux in all directions, so it is at least the one-direction bound (`noFlux3Z_le_noFluxZ`), and the
  sector in the upper bound has no flux at all: its defect is the gap of the flux-free states only.
- The algebra of the two bounds is one lemma, `defect_between`.

**What it does not say.** The sectors are those of the flux through one plane in each direction, mod 2. Neither `Φ` nor `u₀` is
bounded at weak coupling.

## What it is joined to (checked from the Lean, 2026-12-23)

- **Joined.** It is built on `RH.TransferOperator` (another session's): `transfer`, `transferKernel`, `HasRatio`, `UniformGap`,
  `transfer_nonneg`, `transfer_symm` (`LatticeGap`, `LatticeTrace`) and `iter`, `cyclic`, `hasSum_eigenvalues` (`KernelTrace`).
  The slice kernel here is `transferKernel` by `rfl` at `(ℤ/L)³` (`siteKernel_cube`), and the box `L⁴` is
  `wilsonPartitionFunction` of `Statements.lean` (`boxZ_wilson`). The door is `uniformGap_of_smallBox : SmallBox N β →
  UniformGap N β`.
- **Not used by anything.** No module imports `RH.OneBox`, and no theorem takes `UniformGap` as a hypothesis: in this tree it is an
  end. It does not reach `JointExistenceWithGap`, because the bridge from this lattice law to OpenAI's `YM.Wilson.law` is not in
  Lean.
- **Not on the map.** `dag/ROUTES.md` and `dag/graph.jsonl` were last generated on 2026-12-22. Neither has `RH.TransferOperator` or
  `RH.OneBox`.
- **Overlap with the other session's modules.** `SiteKernel` proves positivity for every finite slice, and `LatticeGap` proves it again
  for the cube (`transfer_nonneg`). `hasRatio_of_eigenbasis` (here, from a Hilbert basis of eigenvectors) and `KernelChain.
  hasRatio_of_eigen` (there, from a known ratio below one) give the same conclusion from different hypotheses.
  `uniformGap_strong` is weaker than `uniformGap_small`.
- **Not joined in Lean.** `ym_gap`'s `FluxCost`, `FluxSplit`, `TraceDoublingFour` and `FoldTrajectory` are the same ideas on
  OpenAI's lattice at another pin. The number-theory side of the tree (`RH.WilsonHecke`, `RH.BrandtLoops`, …) does not refer to
  this lattice. Seth Schultz's mid-slice Hellinger form of the box input is not built here.

## Attack points

- `SmallBox 2 β` at large `β`: through the split, `φ < 1/320` (electric flux confinement on the box) and `u₊ < 1/160`.
- The bound on `φ` is a bound on the ratio of the twisted to the untwisted partition function of one box, a statement about
  finitely many integrals at one `β`.
- A larger range of small `β` than `1/245760` (another session's `uniformGap_small` has `β ≤ 1/160`).
- The bridge from this lattice law to OpenAI's `YM.Wilson.law`.
