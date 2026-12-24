# Check of the SethOther port (2026-12-24)

Originals: `intake/raw/scratch_rescue_2026-12-24/579291257367/` at commit 5e595429b, less the codex folders `r36-*`, `r35-*`, `asterism-*`. All 82 files were compared, 54 of them Lean.

- Source: the folder 579291257367 is gone from disk.
- Build: the 28 modules, `Statements` and `Vendor.Whole.Dec23.OneBox.SiteKernel` all build; no error, no sorry.
- Moved Lean (28): identical to the originals apart from import lines, and `set_option maxHeartbeats 4000000` with its comment in `RectWilsonSpectralPurity4d/PeriodicArcsCore.lean`.
- Moved notes (23): byte-identical.
- Copies: 16 `chk/` modules equal the packets' files; both `Statements.lean` differ from the tree's in two docstring lines; every line of `sk.lean` is in `SiteKernel.lean`; `ROUTES.before.md` equals `dag/ROUTES.md` at c3cd15bc7; `part/*.lean` are per-folder variants of `scripts/graph.lean` and `scripts/routes.lean`.
- Probes (5): no named declaration. Rerun against the moved modules: every `#print axioms` is within propext, Classical.choice, Quot.sound, and every `example` checks.

Remarks:
- The typed `example`s of the two antigravity audit files (instances at concrete parameters) are in no file of the tree, only in git.
- `seth/f/AGENTS.md` and `seth/f/tools/LAUNCH.md` were deleted though no copy of either is in the tree; they are only in git.
- `Vendor.lean` does not import the 28 modules until `sh scripts/mk_roots.sh` is run.
