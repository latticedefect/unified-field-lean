# alpoge_zeros_port: project-zeros ported into the tree (2026-12-23)

Tom, 2026-12-23: "Redo the port". The first port of 2026-12-16 was stopped, moved out of the repo into a session scratchpad,
and lost there on 2026-12-21, when macOS's `/usr/libexec/tmp_cleaner` removed every file under `/tmp` untouched for three
days (`../../plans_2026-12-17/scratch_audit/review/849481793763.tsv`). This port is committed as it goes.

## What it is

- Alpöge–Anonymous–Claude's project-zeros, the edition published with Andrew Sutherland's verification report:
  `https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part12of14.tar.gz`.
- All 14 parts were downloaded on 2026-12-23 into `.lake/alpoge_dl/` (gitignored, re-fetchable). Each matches the
  sha256 recorded in `../../plans_2026-12-14/alpoge_verified/NOTES.md`.
- Project-zeros is wholly in part 12: 6,525 Lean files in `P/`, `Q/` and `Statements/`, on Lean v4.34.1 and Mathlib
  `d13f23b7` (`upstream_lean-toolchain`, `upstream_lakefile.toml`, `upstream_lake-manifest.json`).
- There is no licence file in the archive. The report's site states none either (the Dec 17 audit).
- Sutherland's report checked its four proof targets outside this tree with several kernels. Each depends only on
  `propext`, `Classical.choice` and `Quot.sound`. The targets:
  - `Statements.ArtinHolomorphyProved`: Artin holomorphy, every nontrivial irreducible Artin L-function entire;
  - `Statements.DedekindConjectureProvedC`: the Dedekind quotient `ζ_K/ζ_k` entire;
  - `Statements.DedekindConjectureProvedE`: the compositum form;
  - `Statements.ExtendedRiemannHypothesisProvedB`: ERH.
- The reading of the project is `../../plans_2026-12-16/dedekind_line/zeros_map.md`.

## The stage (done)

- `cone.txt`: the import cone of the four targets, 6,408 modules in build order (6,366 `P`, 35 `Q`, 7 `Statements`), by
  `tools/cone.py` from import lines. It is the same count as the Dec 16 port.
- `tools/stage.py` copied them to `Ports/AlpogeZeros/AlpogeZeros/`. The only change is in import lines: `P.*`, `Q.*` and
  `Statements.*` become `AlpogeZeros.P.*` and so on.
- `MANIFEST.sha256` holds the sha256 of every source file as downloaded. Every staged file was checked equal to its source
  once the prefix is removed (6,408 of 6,408).
- 6,164 of the files are `module` files and 244 are plain.
- Libraries in `lakefile.lean`, with project-zeros' own options:
  - `AlpogeZerosPort` (`AlpogeZeros.P.*`, `AlpogeZeros.Statements.*`): `autoImplicit` and `relaxedAutoImplicit` off,
    `maxSynthPendingDepth` 3;
  - `AlpogeZerosQ` (`AlpogeZeros.Q.*`): `autoImplicit` and `relaxedAutoImplicit` on.
- Built only when targeted, like `GrhCompact` and `OAIPort`.

## Repairs and build

Each repair is marked with a `-- PORT:` line in the file. The Dec 16 port's repairs, from the audit row, are the ones to
expect:
- `ite_eq_left`, `ite_eq_right`, `dite_eq_left` and `dite_eq_right` missing at our pin;
- `| zero => simp` in six `TensorProduct` inductions;
- two Mathlib import renames;
- `TensorProduct.inductionOn` renamed to `induction_on`;
- `Measurable.of_eval` replaced by `measurable_pi_lambda`;
- the five failures of its first pass: `P/M67636`, `P/M35620`, `P/M76478`, `P/M23278` and `P/M30363`.

## State (2026-12-24)

- `lake build AlpogeZerosPort AlpogeZerosQ` builds all 6,418 modules at our pin. The repairs are the `-- PORT:` lines in the
  files. Heartbeat budgets were raised per theorem in M91596, M29408, M80924, M96343 and M87104.
- The four targets are on `[propext, Classical.choice, Quot.sound]` from the tree's build.
- Two names had a second copy in the tree, and Lean refuses to import both copies. The port now uses the tree's:
  - `Measurable.of_eval`: `OAI.PortShim2` has it, so `PortShim.lean` no longer states it, and its four users write
    `measurable_pi_lambda _`;
  - `Polynomial.add_divByMonic`: `Backport/PolynomialDivByMonic.lean` imports it from
    `Vendor.Whole.Dec19.MordellWeil.MathlibPolynomialDiv`.
- No other declaration name is shared with any other module built in the repository. A scan of the built `.olean` files
  found none apart from auto-generated `eq_n` and `congr_simp` lemmas, which Lean allows in several modules.
- The ERH target on the tree's statements: `../../plans_2026-12-24/alpoge_port_erh/`. The Artin and Dedekind targets:
  `../../plans_2026-12-24/alpoge_port_targets/`.
