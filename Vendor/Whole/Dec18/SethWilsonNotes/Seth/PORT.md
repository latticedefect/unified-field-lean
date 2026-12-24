# What happened to the rescued files that belong to no single packet (2026-12-24)

Source: `intake/raw/scratch_rescue_2026-12-24/579291257367/` at commit 5e595429b. The packets have their own `PORT.md` in their folders.

- `seth/CONTENTS.md`: moved to `CONTENTS.md` (the research catalogue of Seth Wilson's repository; its links are paths of that repository).
- `seth/f/coordination/codex/checkpoints/2026-12-14-wilson/README.md`: moved to `CHECKPOINT_2026-12-14_WILSON.md` (what the three tracks proved, `R36WilsonBlocks`, `R35P1ConditionalMean` with `ContinuumPair`, and `RectWilson*Purity4d`).
- `seth/f/lean/src/Statements.lean`, `chk/src/Statements.lean`: deleted as copies of `Statements.lean` here; the two texts differ only in two docstring lines, every declaration is the same.
- `sk.lean`: deleted as a copy of `Vendor/Whole/Dec23/OneBox/SiteKernel.lean`, which has every line of it and continues with `stepForm_nonneg`, `siteKernel_nonneg`, `siteKernel_cube`.
- `part/graph_part.lean`, `part/routes_part.lean`: deleted as copies of `scripts/graph.lean`, `scripts/routes.lean` cut to one folder's modules for one run (session tooling).
- `ROUTES.before.md`: deleted, byte-identical to `dag/ROUTES.md` at commit c3cd15bc7.
- `tools/build.py`, `tools/guard.py`: deleted, session tooling (a build runner and a memory watchdog).
- `seth/f/AGENTS.md`, `seth/f/tools/LAUNCH.md`: deleted, the source repository's rules for its agents and its compute-lock instructions.
