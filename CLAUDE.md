# CLAUDE.md — unified-field-lean

The goal (Tom 2026-12-21): a unified field theory for both number theory and physics, in kernel-checked Lean 4. `SKILL.md`
and `references/` are the Prove2me platform's own docs.

## What is proved in Lean
- **RH.** `RH.riemann_hypothesis` (Mathlib's `RiemannHypothesis`) through OpenAI's ERH port; `RH.generalized_riemann_hypothesis`
  (GRH for Dirichlet `L` right of ½) is grh-compact's `New.grh`. `lake build FinalCheck` prints the standard axioms for both.
  Levent Alpöge's Lean proof (`.lake/alpo`) was certified by the Lean FRO and Mathlib Initiative on 2026-11-21.
- **BSD, the rank statement.** `weakBSD` is proved in OpenAI's Lean (openai/math, `OAI.NumberTheory.BSD.WeakBSD`); its port here
  stopped at 6,049 of 14,688 modules, so in this tree `WeakBSD` is a hypothesis of `RH.BsdRank`.
- **Yang–Mills, the existence half.** OpenAI's submission of 2026-10-28 (`intake/raw/yangmills_ym/`); the tree's 4D lattice is
  identified with its Wilson law in `RH.OpenaiLawBridge`.

## Environment
Lean `v4.33.1` / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. `lake build` builds Solutions; `lake build <Module>` builds
one module; `lake build FinalCheck` prints the roots' axioms. Proved means `#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`.

## One tree
Everything on disk in this folder is the tree (Tom 2026-12-24: "everything you see is the tree", "ALL OF IT IS IN THE TREE").
That is every folder: `Theorems/`, `Solutions/`, `Definitions/`, `Vendor/`, `Ports/`, `intake/`, `.lake/alpo`, `.lake/ym_gap`,
`.lake/alpoge_dl`, `.lake/flt_fetch`, `docs/`, `paper/`, `compute/`, the Sage, the Python and the notes. The folder a file is
in says nothing about whether it counts. Never call any of it "outside", "intake only", "not in the built tree" or "not in the
tree", and never report work by which folder holds it.

Search all of it before saying something is not there, with no directory left out:
`rg --no-ignore --hidden -i -e '<every name of the idea>' .` over the Lean, and again over the notes, Sage and Python. Read
the files that match. Not searched is "not searched yet", never "not there".

New Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` so that `lake build` compiles it (`sh scripts/mk_roots.sh` lists it in
`Vendor.lean`). The maps are `dag/STATE.md`, `dag/ROUTES.md`, `dag/YM_MAP.md`.
