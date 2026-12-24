# CLAUDE.md — rh-lean

The goal (Tom 2026-12-21): a unified field theory for both number theory and physics, in kernel-checked Lean 4. Layout and
flow: `docs/ARCHITECTURE.md`. `SKILL.md` and `references/` are the Prove2me platform's own docs.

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

## Where things are
`Theorems/` statements · `Solutions/` their proofs · `Definitions/` · `Vendor/` the Lean of the work (new Lean goes in
`Vendor/Whole/<MonDD>/<Folder>/`, its notes in `intake/raw/plans_<date>/<folder>/NOTES.md`; `sh scripts/mk_roots.sh` puts
modules into `Vendor.lean`) · `Ports/` outside proofs ported whole (GrhCompact, OpenaiErh, AlpogeZeros, OpenaiYm) · `intake/`
material not yet in the tree · `dag/STATE.md`, `dag/ROUTES.md`, `dag/YM_MAP.md` the maps · `compute/` Sage and receipts.

Search the whole repository (every `*.lean`, intake included, and the notes) before saying something is not there (Tom 2026-12-22).
