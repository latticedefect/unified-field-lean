# R36 Wilson block estimates

This is the local source record for the December 14, 2026 pause (Pacific time), based on commit `4b716a3c3c60c136996cde49e0e55e5993605d31`. The proof target remains open. See the [three-track checkpoint](../../../coordination/codex/checkpoints/2026-12-14-wilson/README.md) for evidence and unresolved assumptions.

## Read the chain

1. [Block geometry and comparison](RESULT.md) and [the interface test](PINNED.md) identify which signed interactions remain. [Small coupling](SINGLE.md), [a fixed-volume counterexample](TWIST.md) and [exceptional exteriors](RESCUE.md) specify the range and failure modes.
2. [Weighted tests](WEIGHTED.md), [dyadic comparison](DYADIC.md) and [the volume-first schedule](GRID.md) track the hypotheses needed for a physical rate.
3. [Parity](PARITY.md), [winding suppression](SUPPRESSION.md), [spread rotations](SPREAD.md), [Haar averaging](HAAR.md), [class functions](CLASS.md), [joint paths](JOINT.md) and [long products](CHUNKS.md) address selected classes of observables.
4. [The predictor](FRONT.md), [variance along the chain](VARIANCE.md), [binary tests](BINARY.md) and [signed plaquette sums](SHORT.md) constrain a failure of contraction. [SLAudit](SLAudit.lean) records the latest typed checks. The [log](short-replay.txt) reports five kernel replays, nine typed applications and 49 axiom reports.

The last bound is independent of volume for the sum of incident energies. Recovering the squared total from these energies costs the number of marked links. No estimate here supplies uniform contraction for general observables. Source reviews of the local estimate and row corollary do not constitute a referee decision on the full proof.

## Verify the record

From the repository root, use Python 3.10 or later. Both commands below run offline and use no build slot.

```sh
packet=scratch/codex/r36-wilson-blocks-2026-12-14
python3 -B "$packet/checkpoint.py"
python3 -B "$packet/checkpoint.py" --audit all
```

The first command resolves the exact imports of SLAudit, including 278 prerequisite and proof modules. The second checks all 22 audit roots. Both check hashes of 184 packet sources and 167 tracked prerequisites. The standalone smoke test is preserved separately. The [checkpoint manifest](../../../coordination/codex/checkpoints/2026-12-14-wilson/SHA256SUMS) covers the source, notes, runner scripts and proof logs.

## Reproduce a check from source

The original incremental runners used a 151-module cache and a 24-module cache. Object digests identify those caches. The objects themselves are excluded from Git. The additional [source runner](checkpoint.py) resolves the imports without either project cache. It calls the same pinned compiler, kernel checker, axiom audit and shared reservation helper as the incremental runs. It needs the project's prebuilt external Lean packages in `lean/.lake/packages`, the offline ARM64 image pinned by [the gate](../r35-wilson-projected-response-2026-12-13/replay.py), and the [shared compute setup](../../../tools/LAUNCH.md).

Only after resumption, from the YM root, with an authorized session and no outer lease, run

```sh
packet=scratch/codex/r36-wilson-blocks-2026-12-14
python3 -B "$packet/checkpoint.py" --replay --agent human --session "$SESSION_ID"
```

Choose `--audit all` to include the earlier branches. The source runner was checked statically at preservation time. The recorded successful Lean runs predate this runner. No fresh compilation was part of the pause. The original [variance log](variance-replay.txt) contains a truncated section. Its remaining lines include the final status. The latest short-loop log contains the setup and final replay, omitting development attempts. Examples in two notes and one smoke-test command now use variables for the local cache and session. The historical temporary paths in the branch log identify outputs only.

The archived, partial `BLCheck` scratch draft and editing fragments are outside the verified module lists and excluded. Historical service availability described in the notes applies to the individual run.
