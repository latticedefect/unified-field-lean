# openai_ym_port: the import cone of ym_gap's `ClassClock`, ported to this pin (2026-12-23)

Tom, 2026-12-23: "Port ClassClock first", then "Add the library".

## Why

`YangMills.IcosianBaseChange` (`intake/raw/ym_gap_wick_2026-12-14/YMGap/IcosianBaseChange.lean`, the base-change route to the
icosian levels' bound) ends with four declarations on `YMGap.ClassClock`:
- `ClassTimeInputEveryLevel`;
- `kappa_level`;
- `classTimeInput_of_everyLevel`;
- `jointExistenceWithGap_of_classTimeEveryLevel`.

`ClassClock`'s import cone is 30 ym_gap modules and 9,465 modules of OpenAI's Yang–Mills submission. Of the ym_gap modules,
27 are not in the tree. When `Level23` and `IcosianTower` were moved in, their `ClassClock` parts were dropped. This port
brings the cone in, so that `IcosianBaseChange` can come in whole.

## Sources (read as text, never built in place)

- **ym_gap:** `intake/raw/ym_gap_wick_2026-12-14/YMGap/`, latticedefect/ym_gap @8fa51115. Lean v4.32.0, Mathlib 81a5d257.
- **OpenAI's Yang–Mills submission of 2026-10-28:** `intake/raw/yangmills_ym/submissions/openai-20261028/submission/`.
  Lean v4.32.0, Mathlib 81a5d257, options `maxHeartbeats = 0`, `maxRecDepth = 4096`. Its `LICENSE`, `NOTICE` and
  `THIRD_PARTY.md` are copied to `Ports/OpenaiYm/OpenaiYm/`.
- The sha256 of every source file is in `MANIFEST.sha256`.

## What the port is

- **Library** `OpenaiYmPort` in `lakefile.lean`, srcDir `Ports/OpenaiYm`, built only when targeted. Its options are the
  submission's.
- **Module names:**
  - `YMGap.X` becomes `YmGapWick.X` (27 modules);
  - a module `M` of the submission becomes `OpenaiYm.M` (9,465 modules);
  - only the import lines change (`tools/stage.py`, checked on all 9,492 files).
- **Imports of what the tree already has** become the tree's names:
  - `YM.Analysis.Nonnegative` and `YM.Hilbert.Kolmogorov` become `Vendor.Whole.Nov11.YangmillsYm.*`, moved raw on
    2026-11-11;
  - `YMGap.ClassField` becomes `Vendor.Whole.Nov17.YmGapNewer.ClassField`;
  - `YMGap.LatticeClasses` and `YMGap.WalkEntropy` become the vendored `Definitions.Def_U64_*` and `Theorems.Thm_YangMills_*`
    list that the tree's `ClassField` and `Level23` carry.
- **Build order:** `cone.txt`, ported names, every module after the modules it imports.
- **Tools:**
  - `tools/build.py` builds at most `K` ready modules per round under `tools/sysguard.sh`. It is the alpoge_zeros_port driver
    with this port's paths and prefixes, logging to `build_log.tsv` and `build_errors/`.
  - `tools/stage.py` stages the files.

## Forbidden words in the staged files

Searched every staged file for `sorry`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial def`, `#eval`
and `debug.skipKernelTC`:
- In comments only: `sorry` (ym_gap's notes on `Challenge.lean`), `axiom`, `unsafe`.
- In code: two `private partial def`s in `OpenaiYm/YM/UVExtension/Orchard/Barrel.lean`. They are the `vintage` command's
  metaprogram, which runs `Lean.addDecl` on proof terms the kernel checks. `Ports/OpenaiErh` has the same kind
  (`RankCircuits/Trop/*`).

## Repairs (`-- PORT:` lines)

- `OpenaiYm/YM/Space/Orthogonal.lean` (`mirrored`): our simp hits the maximum recursion depth on `eq_comm`, so the two cases are
  done by hand.
- `OpenaiYm/YM/Gauge/Lie.lean` (`tangent_generates`): our simp leaves the `OneHom` coercion (`G.mat u`), closed by `hu`.
- `OpenaiYm/YM/Gauge/Nearest.lean` (`tubularDeriv`): after `convert!` the right side is on another instance path, and the `1` is
  the identity matrix acting on the map. Restated with `change`, then `one_mul`, `add_comm`.
- `OpenaiYm/YM/Labels/Jet.lean` (`turn_value`): our simp leaves the coercion of a linear map; closed by `rfl`.
- `OpenaiYm/YM/Next/MULTISOURCE/Packs.lean` (`labeled`): our simp unfolds `PairwiseDisjoint` inside the filter of `clears`
  before it can use `mem_filter`; two passes.
- `OpenaiYm/YM/Pert/Lattice/Cubical.lean`: our simp closes the goal, so the `positivity` after it is removed.
- `OpenaiYm/YM/PertExtension/OrbHessian.lean` (`at_identity`): our `unfold genJet` rewrites inside the proofs of the
  `variation` structure and leaves the goal ill-typed; `genJet` is unfolded after `dsimp`.
- `OpenaiYm/YM/Slice/Sequence.lean` (`closed_eval`): our simp leaves a `Fin.cast` of the index; closed by `rfl`.
- `OpenaiYm/YM/UVExtension/Lamppost/Loom.lean` (`finance`): our `rw` does not find `g ⟨f y, _⟩`; the same step by `congrArg`.
- `OpenaiYm/YM/Work/F05/PiDensity.lean`: our `simp_rw` rewrites `succAbove 0` inside the product's measurable space and leaves
  it ill-typed. The integral is restated over `j.succ` with `change`, then simplified.
- `OpenaiYm/YM/Next/STATIONARY/Infrastructure/Jets.lean` (`atom_left`): our `congr!` does not split this structure; it uses
  `OrderedFinpartition.ext`, with the dependent fields as `HEq` (`Function.hfunext`).
- `OpenaiYm/YM/Euclid/Table.lean` (`update_front`): our simp does not reduce `Fin.cons` with an explicit motive; `rfl`.
- `OpenaiYm/YM/Next/FREE_KERNELS/Glue.lean`: our `dsimp` does not open membership in a set-builder `let`; stated with `show`.
- `OpenaiYm/YM/Next/MULTISOURCE/Split.lean` (`one_inj`): our simp does not reduce an equality of subtypes; through `sites`.
- `OpenaiYm/YM/Exterior/Complex.lean` (`d_sites`): our simp does not rewrite the condition `b ∈ {i}` inside a `dite`;
  `dif_neg` with that condition.
- `OpenaiYm/YM/Pert/Fourier/Inversion.lean` (`toroid_even`): our simp leaves the imaginary part of the natural number `n⁴`;
  expanded with `pow_succ`, `Complex.mul_im`.
- `OpenaiYm/YM/Next/STATIONARY/Lift/ManyLegs.lean` (`jets_cob`): our `unfold` leaves a `have` and beta-redexes, cleared by
  `dsimp only`. The sum is then pointwise, so `IsBigO.fun_sum`, which our Mathlib generates separately by `to_fun`. In the
  same file a `simp` leaves an embedding applied; `rfl`.
- `OpenaiYm/WilsonBridge.lean` (`smear_eq`, `fromWilson`): our simp does not match `moment_eq`, whose tokens are
  `C.book.Token` while the goal's are `(wilsonFamily C).Token` (the same by unfolding). The `rfl` after it then unfolds the
  integral without end: over an hour with the submission's `maxHeartbeats 0`, where the driver's round was stopped. Now
  `moment_eq` is applied term by term (`congrArg₂`, `Finset.sum_congr`; `congr 1` itself loops on its `rfl` attempts), and
  `fromWilson` rewrites the one limit. It compiles in 4 s, also under a limit of 400000 heartbeats.
- After the first pass of the driver (778 built, the other 8,701 behind these 13):
  - `Cells/Packing` (`original`): our dsimp leaves the value of the subtype `half`; stated with `show`, then `omega`.
  - `Pert/Fourier/Floor`: our dsimp makes no progress with `List.map_cons`, `List.prod_cons`; `simp only`.
  - `Euclid/Words` (`readAt`): our simp leaves components at a `Fin.cast` of the index; `rfl`.
  - `Next/FREE_KERNELS/Masks` (`mask_value`): our simp leaves a product through `Equiv.ofBijective`; restated over `coord x`.
  - `Next/RANK/Determinant` (`mask_law`) and `Push/ABSOLUTE_SUMS/Labels`: our simp leaves two sides with different
    `Decidable` instances of one condition; `by_cases` on it.
  - `SectorNext/GAUSSIAN_SECTOR_CHANGE/Counting` (`fibre_volume`): our simp leaves an equiv's `symm` applied; `Iff.rfl`.
  - `Further/DENSE_MIXED_KERNELS/Port`: our Mathlib names `Set.restrict` `Set.domRestrict`.
  - `SectorNext/RECONNECTED_LOCALITY/Rose` (`fold_node`): no equation theorem of `WType.elim` for `rw`; `rfl`.
  - `UVNext/FREE_STRESS_CERTIFICATE/Components`: our simp leaves `valueAt` applied as a structure in the hypothesis only;
    `simp ... at H ⊢`, `exact`.
  - `Push/LOOP_COEFFICIENT/LogDet`: our simp does not apply the composite with the trace (another instance path on the
    matrices); the left side restated with `change`.
  - `AnalyticNext/QUARTIC_MATCH/Cells/Long` (`Cohere.smooth`): our `split` leaves the `if` on the same condition in the
    other summand and in the other case; `if_pos`, `if_neg` with the case hypothesis.
  - `Work/E03`: after our dsimp the target is not type-correct at implicit transparency, so `rw`, `split` and `simp` fail;
    the same bounds through `le_of_le_of_eq`, `le_of_eq_of_le`, `ite_nonneg`.
- After the second pass (915 built):
  - `Euclid/OtherPlanes` (`read_lift`, `preserves`): entries at a `Fin.cast` of the index; `rfl`.
  - `Cells/OnGrid` (`belongs`): our rw finds the target ill-typed at implicit transparency; `copy_home` by `Eq.trans`.
  - `AnalyticNext/CONNECTED_LOG_IDENTITY/Prices` (`logWeighed`): two `Decidable` instances inside a lambda; `convert`, then
    `by_cases`.
  - `Push/CORRECTED_COLUMNS/FinalBill` and `Next/FREE_KERNELS/Portions`: statements type-correct only by unfolding, so our
    `rw` cannot match; `erw`.
  - `Next/RANK/Finite` (`profile_pair`): `Subtype.ext_iff` for `simp_all`.
  - `Next/FLUCTUATIONS/Linear`: `ContinuousLinearMap.adjoint_id` for simp.
  - `Heat/Rows`: `Set.restrict` is `Set.domRestrict`.
  - `Next/RANK/EntryWord`: `split_ifs` leaves an `if` on the same condition; `simp_all` with the case hypotheses.
- After the third pass (1,000 built):
  - `Next/MULTISOURCE/Birth`: two `Decidable` instances of one condition; `by_cases`.
  - `Next/RANK/Anima` (five places): our `unfold iris piano` leaves `iris`'s structure ill-typed (its proofs mention
    `piano`). Each goal is stated through `piano`, which `iris` applies, with `show`.
  - `Next/RANK/Coordinates` (two places) and `Work/I03`: no equation theorems of `Tiling.copyMap`, `camp` for `rw`; `unfold`.
  - `Next/RANK/Matrices`: our simp stops at the conjugate of an entry; restated by unfolding, then `simp [map_ofNat]`.
  - `Next/WARD_BIN/Alone`: our `simp only` does not use the `if_neg` given to it; applied after it.
- After the fourth pass (1,180 built):
  - `Push/RELAY_DIFFERENCE/Placement` (three places): statements type-correct only by unfolding; `erw`, and the product
    rewritten whole with `Finset.prod_congr`.
  - `Next/FOUNDATIONS/JetReads`, `Extra/MULTISOURCE_TRAJECTORIES/Bands`: two `Decidable` instances; `by_cases`, and
    `simp_all` after `split_ifs`.
  - `Push/STATIONARY_UNIFORM/BranchJets`: `erw [iteratedFDeriv_one_apply]`.
  - `Work/C07/Continue`: `Set.restrict` is `Set.domRestrict`.
  - `Work/B16` (`nowSlot_limit`): our `split` does not find an `if` under a lambda; `by_cases` on its condition.
  - `Work/C05`: our simp splits the coercion of `g s - g t` before it can use `vanish_j`; `rw` first.
  - `Work/C23`: entries at a `Fin.cast`; `rfl`.
  - `Extra/ITERATION_NO_LOSS/Atoms` (`blank_silent`): an `if` with zero on both sides under sums; `by_cases`.
- After the fifth pass (1,315 built):
  - `ProjectorNext/PROJECTOR_EQUIVARIANCE/Pricing` (two places): our simp meets the edge as `bonds s b e`, the hypothesis
    has `sendEdge s b e` (the same by unfolding); the hypothesis restated.
  - `Push/FINITE_DETECTION/Response`: a linear map applied as a structure; `rfl`.
  - `Push/CORRECTED_COLUMNS/Pieces`: our `split` decides one of two `if`s on one condition; `by_cases`.
  - `Next/UV_STRESS/Atom`, `Next/UV_STRESS/Stack`: statements type-correct only by unfolding; `erw`. `Stack` also has
    `unfold Tiling.copyMap`.
  - `Push/FINITE_DETECTION/Pairs`: two updates at numerals; `rfl`.
  - `Next/BOUNDARY/Heights` (`hot_profile`): entries at a `Fin.cast` under an integral; `rfl`.

## Status

First three rounds (K = 4): 10 built, 2 failed. After 108 rounds: 418 built and 16 failed, 10 of them repaired above, at about one
failure in 40 modules. The driver runs in the background; `build_log.tsv` has the count.

## Next

- When `YmGapWick.ClassClock` builds, `IcosianBaseChange` comes in whole.
- It imports the port, so it cannot sit in the `Vendor` library: `lake build` would then build the port. It goes into the
  port's library next to `ClassClock`, or into a library of its own built only when targeted. That is decided when it is
  moved.
