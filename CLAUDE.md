# CLAUDE.md — unified-field-lean

The goal (Tom 2026-12-21): a unified field theory for both number theory and physics, in kernel-checked Lean 4. `SKILL.md`
and `references/` are the Prove2me platform's own docs.

## What is proved in Lean
- **RH.** `RH.riemann_hypothesis` (Mathlib's `RiemannHypothesis`) through OpenAI's ERH port; `RH.generalized_riemann_hypothesis`
  (GRH for Dirichlet `L` right of ½) is grh-compact's `New.grh`. `lake build FinalCheck` prints the standard axioms for both.
  Levent Alpöge's Lean proof (`.lake/alpo`) was certified by the Lean FRO and Mathlib Initiative on 2026-11-21.
- **BSD, the rank statement.** `weakBSD` is proved in OpenAI's Lean (openai/math, `OAI.NumberTheory.BSD.WeakBSD`) and, since
  2026-12-25, in this tree: its whole import cone, 14,697 modules of `Ports/OpenaiErh`, compiles on our pin (commit 30079395d).
  `RH.DensityFunctional.weakBSD_rat` gives `RH.BsdRank.WeakBSD` for every elliptic curve over ℚ, so over ℚ the rank theorems
  hold with no hypothesis (`order_curveL_eq_finrank`, `rank_density_curve_unconditional`, in
  `Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean`; `Axioms/WeakBSDProof.lean` beside it prints their axioms).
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

**Assume it is already done; the job is to wire it** (Tom 2026-12-24: "can you make a rule to search all VENDOR", "and
stuff always", "assume that a lot of this work has been done but needs to be wired and integrated for insights"). Before
proposing, building, or briefing an agent on any statement, every time:
1. Search all of `Vendor/` (every `Vendor/Whole/<MonDD>/` folder and `Vendor/FLT`, `Vendor/P2M`, `Vendor/Nov*`, `Vendor/Dec*`)
   with `Theorems/` and `Definitions/`, then the rest of the tree: `rg --no-ignore -n -e '<names>' -e '<key numbers>'
   -e '<objects>' Vendor Theorems Definitions`. Search by the statement's names, by its key numbers (`196560`, `240`,
   `65520`), and by the objects it is about, not only by the name you would give it.
   Tom 2026-12-29 ("IT WON'T BE CALLED THAT", "that's all I fucking do is tell you.. we have that, search"): when Tom says
   it is there, it is there. Search by the object itself, never by your own word for it: its formulas written out
   (`n 0 * n 5 + n 1 * n 4 + n 2 * n 3`), its types (`Fin 6 → ZMod 2` acted on by `Equiv.Perm (Fin 4)`), its counts
   (`64`, `28`, `35`), over every folder including `.lake/ym_gap` and `intake/`. A few folders searched by one word is no
   search, and is never grounds for "not in the tree".
2. Open every hit and read what it states.
3. What is proved there is used by name and wired to what is being built, never proved again. The new work is the join.
4. Every agent brief opens with this rule and lists the hits it found, with their files and statements.

New Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` so that `lake build` compiles it (`sh scripts/mk_roots.sh` lists it in
`Vendor.lean`). The maps are `dag/STATE.md`, `dag/ROUTES.md`, `dag/YM_MAP.md`.
