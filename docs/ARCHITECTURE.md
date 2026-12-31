# Architecture

One repository, one tree. The goal is a unified field theory for number theory and physics in kernel-checked Lean 4.

Everything on disk in this folder is the tree. No folder is "outside" it and none is second class.

| Path | What is in it |
|---|---|
| `Theorems/`, `Solutions/`, `Definitions/` | statements, their proofs, definitions. Edit them like any file: a header that says `Generator: scripts/pipeline/…` names the script that first wrote it, removed on 2026-12-30 (`git show f7537e8a0:scripts/pipeline/gen.py`) |
| `Vendor/` | Lean of the work; new Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` so that `lake build` compiles it |
| `Ports/` | whole proofs carried to this pin: GrhCompact, OpenaiErh, OpenaiYm, AlpogeZeros, AlpogeP05, AlpogeRow0b, AxiomWeil |
| `intake/` | Lean, papers, Sage, notes and readings, by date |
| `.lake/alpoge_dl`, `.lake/ym_gap`, `.lake/flt_fetch` | Alpöge's release, the `ym_gap` repository, the Fermat tree |
| `LIVE_PROOF.md` | the two targets link by link; statuses are in §§1–4, §5 is a dated record |
| `dag/` | the maps: `STATE.md`, `YM_MAP.md` §8, the joins record `dag/plans/2026-12-23_missing_joins.md`, the statement graph, the viewer. `ROUTES.md` is the closed path to RH |
| `compute/`, `paper/`, `docs/`, `literature/` | Sage and receipts, write-ups, documents, references |

Lean `v4.33.1`, Mathlib `0df444a`. One module is built with
`sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh <Module>`; the module `FinalCheck` prints the axioms of the two roots.

Proved means `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. Docstrings, notes and this page are
text; the Lean is what was proved.

Work is committed on `main`. There are no branches, gates, seals or locks.
