# Architecture

One repository, one tree. The goal is a unified field theory for number theory and physics in kernel-checked Lean 4.

Everything on disk in this folder is the tree. No folder is "outside" it and none is second class.

| Path | What is in it |
|---|---|
| `Theorems/`, `Solutions/`, `Definitions/` | statements, their proofs, definitions |
| `Vendor/` | Lean of the work; new Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` so that `lake build` compiles it |
| `Ports/` | whole proofs carried to this pin: GrhCompact, OpenaiErh, AlpogeZeros, OpenaiYm |
| `intake/` | Lean, papers, Sage, notes and readings, by date |
| `.lake/alpo`, `.lake/alpoge_dl`, `.lake/ym_gap`, `.lake/flt_fetch` | Alpöge's proof, the `ym_gap` repository, the Fermat tree |
| `dag/` | the maps: `STATE.md`, `ROUTES.md`, `YM_MAP.md`, the viewer |
| `compute/`, `paper/`, `docs/`, `literature/` | Sage and receipts, write-ups, documents, references |

Lean `v4.33.1`, Mathlib `0df444a`. `lake build` builds `Solutions`; `lake build <Module>` builds one module;
`lake build FinalCheck` prints the axioms of the two roots.

Proved means `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. Docstrings, notes and this page are
text; the Lean is what was proved.

Work is committed on `main`. There are no branches, gates, seals or locks.
