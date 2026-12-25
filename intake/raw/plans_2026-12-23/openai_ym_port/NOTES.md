# openai_ym_port: OpenAI's Yang–Mills Lean at this pin, the 43 modules the tree uses (2026-12-23, cut 2026-12-24)

Tom, 2026-12-23: "Port ClassClock first", then "Add the library". Tom, 2026-12-24: "I think we should remove it and just
cherry pick what we need", then "Start the port cut".

## What is in `Ports/OpenaiYm` now

43 modules, library `OpenaiYmPort` in `lakefile.lean` (srcDir `Ports/OpenaiYm`, built only when targeted, the submission's
options `maxHeartbeats = 0`, `maxRecDepth = 4096`):

- **The import cone of `RH.OpenaiLawBridge`** (`Vendor/Whole/Dec24/OpenaiLawBridge/`, links 1–2 of the Yang–Mills chain in
  `LIVE_PROOF.md` §2). The bridge imports ten port modules: `OpenaiYm.PublicWilson`, `OpenaiYm.YM.Gauge.Lie`,
  `OpenaiYm.YM.Slice.{Calendar, Hamilton, Positive, Reflection}`, `OpenaiYm.YM.TimeKernel.Trace`, `OpenaiYm.YM.Wilson.Law`,
  `YmGapWick.{LetterCoupling, SpecialUnitary}`. Their closure is 42 modules:
  - `OpenaiYm.PublicTheory`, `OpenaiYm.PublicWilson`;
  - `OpenaiYm.YM.Analysis.{MomentPD, Projected, Quadrature}`, `OpenaiYm.YM.Cells.{Cut, Interior}`,
    `OpenaiYm.YM.Complex.{Columns, Gaps, Holder}`, `OpenaiYm.YM.Gauge.{Lie, MatrixGroup}`;
  - `OpenaiYm.YM.Lattice.{Box, Faces, Path, Site, Subdivision, Support}`;
  - `OpenaiYm.YM.Slice.{Calendar, Copies, Gate, Hamilton, Independent, Levels, Mirror, Positive, Reflection, Segment,
    Sequence, Strips, Tour}`;
  - `OpenaiYm.YM.Space.Index`, `OpenaiYm.YM.TimeKernel.{Trace, Unit}`, `OpenaiYm.YM.Wilson.{Law, Symmetry}`;
  - `YmGapWick.{LatticeLetter, LetterCoupling, PlaquetteDecay, PlaquetteLetter, SpecialUnitary, UnitaryCommutant}`.
- **`OpenaiYm.ChallengeSpec`**, the statement of OpenAI's theorem (`JointExistence`, line 186), which `LIVE_PROOF.md` §2
  names as the target and `Vendor/Whole/Dec24/GravityLaw/notes/ManyPoints.md` follows. It imports only modules of the cone
  above.
- The submission's `LICENSE`, `NOTICE` and `THIRD_PARTY.md`, in `Ports/OpenaiYm/OpenaiYm/`.

Built at this pin, 2026-12-24 after the cut: `lake build OpenaiYmPort` and the four `Vendor.Whole.Dec24.OpenaiLawBridge`
modules, "Build completed successfully (9074 jobs)". The 43 files contain none of `sorry`, `axiom`, `native_decide`, `unsafe`,
`extern`, `implemented_by`, `partial def`, `#eval`, `skipKernelTC`.

## Sources

- **OpenAI's Yang–Mills submission of 2026-10-28:** `intake/raw/yangmills_ym/submissions/openai-20261028/submission/`.
  Lean v4.32.0, Mathlib 81a5d257. All of it stays there.
- **ym_gap:** `intake/raw/ym_gap_wick_2026-12-14/YMGap/`, latticedefect/ym_gap @8fa51115. Lean v4.32.0, Mathlib 81a5d257.
- **Module names:** a module `M` of the submission is `OpenaiYm.M`; `YMGap.X` is `YmGapWick.X`. Only import lines were
  changed when the files were copied.

A further module of either source is copied in, under the same names, when a theorem of ours imports it.

## What the cut removed

On 2026-12-23 the whole import cone of ym_gap's `YMGap.ClassClock` was copied in (9,492 modules: 9,465 of the submission and
27 of ym_gap), so that `YangMills.IcosianBaseChange` could come in with its four `ClassClock` declarations. That was not
needed. The class model on fields was already in the tree (`Vendor/Whole/Nov17/YmGapNewer/ClassField.lean`,
`FieldFamily`, `classProfile_contracts`). And the icosian levels' readings were built on the tree's own objects
(`Vendor/Whole/Dec24/IcosianStitch/`). When the build stopped, 2,581 of the 9,492 were built.

The cut removed:
- the other 9,449 modules and their build outputs in `.lake/build`;
- this folder's tools (`stage.py`, `build.py`, `sysguard.sh`), `MANIFEST.sha256`, `cone.txt`, `build_log.tsv`, the build logs
  and `build_errors/`.

The removed files are in the git history up to commit b4d18c857.

## Repairs (`-- PORT:` lines)

Two of the 43 carry repairs for this pin:
- `OpenaiYm/YM/Gauge/Lie.lean` (`tangent_generates`): our simp leaves the `OneHom` coercion (`G.mat u`), closed by `hu`.
- `OpenaiYm/YM/Slice/Sequence.lean` (`closed_eval`): our simp leaves a `Fin.cast` of the index; closed by `rfl`.

The other repairs were made on removed modules. They are kept here because the same version gaps will come up again, from
v4.32.0 / 81a5d257 to v4.33.1 / 0df444a:
- **Coercions and `Fin.cast`:** simp or dsimp leaves a coercion (a linear map, an equiv's `symm`, a structure applied) or an
  entry at a `Fin.cast` of the index. Closed by `rfl`, `show` or `Iff.rfl`. (Jet, Table, Words, OtherPlanes, C23, Heights,
  Response, Counting.)
- **Two `Decidable` instances of one condition:** closed by `by_cases` on the condition, or by `simp_all` after `split_ifs`.
  (Determinant, Labels, Prices, Birth, JetReads, Bands, Pieces, B16, Atoms, EntryWord, Long.)
- **Statements type-correct only by unfolding:** `rw` and `simp` cannot match, so `erw`, `change`, `Eq.trans` or
  `le_of_le_of_eq`. (FinalBill, Portions, Placement, Atom, Stack, OnGrid, E03, LogDet, Nearest.)
- **Renames:** `Set.restrict` is `Set.domRestrict` (DENSE_MIXED_KERNELS.Port, Rows, Continue). `IsBigO.sum` on a pointwise
  sum is `IsBigO.fun_sum` (ManyLegs).
- **No equation theorem for `rw`:** `WType.elim`, `Tiling.copyMap`, `camp` are handled with `unfold` or `rfl` (Rose,
  Coordinates, I03, Stack).
- **`unfold` leaves an ill-typed goal:** state the goal through the inner definition with `show`, or unfold after `dsimp`.
  (Anima, OrbHessian, ManyLegs.)
- **Structures with dependent fields:** `congr!` does not split them; use the `ext` lemma with `HEq` fields (Jets,
  `OrderedFinpartition.ext`).
- **`rfl` that unfolds an integral without end under `maxHeartbeats 0`:** apply the equation term by term with
  `congrArg₂` and `Finset.sum_congr`; `congr 1` loops (WilsonBridge).
- **One-offs:**
  - simp hits the recursion depth on `eq_comm` (Orthogonal);
  - simp closes the goal before `positivity` (Cubical);
  - `simp_rw` rewrites inside a measurable-space instance (PiDensity);
  - `rw` misses `g ⟨f y, _⟩`, so `congrArg` (Loom).

## Added 2026-12-24, evening: five modules for `SurfaceGravity`, and nine ym_gap files beside `LadderGap`

Tom: "bring SurfaceGravity ErgoHecke BlockAndCurve ZeroPair into the build". As written, each of the four imports the whole
of OpenAI's construction (import cones of 9,511 to 9,555 modules, 9,456 of them `YM.*`), through `TimeDefectRoute`,
`SecondDifference`, `HeckeStep`, `CubicRoute` and `ClassClock`. They were brought in the way
`Vendor/Whole/Nov17/YmGapNewer/Level23.lean` was on 2026-11-17: whole, with the declarations that need that stack cut and
marked `-- PORT` where they stood. The tool is `scripts/ymgap_port/bring_in.py`; it holds every import mapping and cut range.

- **This port, 43 to 48 modules.** `OpenaiYm.YM.Mink.{Boost, Lorentz, Geometry}` and `OpenaiYm.YM.Space.{Orthogonal,
  Configurations}`, the import cone of `YM.Mink.Boost`, which `SurfaceGravity`'s part 5 uses. Four are copied with only their
  import lines changed. `Orthogonal.lean` is restored from b4d18c857, where its repair for this pin (`mirrored`: simp hits the
  recursion depth on `eq_comm`) was already made. `lakefile.lean`'s comment on `OpenaiYmPort` still says 43.
- **ym_gap, into `Vendor/Whole/Nov17/YmGapNewer/`** (source `.lake/ym_gap/YMGap`, the same files as
  `intake/raw/ym_gap_wick_2026-12-14/YMGap` where a copy is there):

  | file | source lines | cut | what is cut, and what it needs |
  |---|---|---|---|
  | `HorizonFlip` | 1,105 | 66 | sections `Chamber`, `ChamberLevels` (4 theorems): `GapAbove`, `heckeFactor`, `IsHeckeStep` |
  | `SurfaceGravity` | 706 | 62 | part 4, "To the terminal" (5 declarations): `TimeDefectRoute` |
  | `ErgoHecke` | 332 | 0 | |
  | `ZeroPair` | 869 | 85 | part 4, "To the terminal" (12 declarations): `ClassClock`, `JointExistenceWithGap` |
  | `BlockAndCurve` | 334 | 127 | section `Wilson` (10 declarations): `CubicRoute` |
  | `PlaquetteCell`, `LadderBridge`, `NormTwo`, `QuaternionLadder` | 207, 355, 180, 379 | 0 | needed by `BlockAndCurve` |

  `HorizonFlip` is needed by `SurfaceGravity` and `ErgoHecke`. `KerrOrbits` is taken from the pipeline's
  `Definitions.Def_U64_KerrOrbits` and three `Theorems.Thm_YangMills_KerrOrbits_*`; `WilsonPencil` from
  `Vendor/Whole/Nov15/YmKreinPencil`. No line of any of the nine needed a repair for this pin.
- Built 2026-12-24: the nine and `Vendor.Whole.Dec24.RapidityFreeze`, which uses them, "Build completed successfully (11114
  jobs)"; every theorem of the nine and of the five on `propext`, `Classical.choice`, `Quot.sound`.
- **Still at the source only:** the 31 cut declarations. Each is a door to OpenAI's theorem, and each needs the stack that the
  cut of this morning removed.

## Next

`YangMills.IcosianBaseChange` (`intake/raw/ym_gap_wick_2026-12-14/YMGap/IcosianBaseChange.lean`) comes into
`Vendor/Whole/` without its four `ClassClock` declarations. Its other imports are in the tree
(`Vendor.Whole.Nov17.YmGapNewer.{Level167Curves, E8Block}`), so it needs nothing from this port.
