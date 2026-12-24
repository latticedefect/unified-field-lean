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

## Status

First three rounds (K = 4): 10 built, 2 failed, both repaired above. The driver then runs in the background. `build_log.tsv`
has the count.

## Next

- When `YmGapWick.ClassClock` builds, `IcosianBaseChange` comes in whole.
- It imports the port, so it cannot sit in the `Vendor` library: `lake build` would then build the port. It goes into the
  port's library next to `ClassClock`, or into a library of its own built only when targeted. That is decided when it is
  moved.
