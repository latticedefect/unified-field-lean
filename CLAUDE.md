# CLAUDE.md — unified-field-lean

The goal (Tom 2026-12-21): a unified field theory for both number theory and physics, in kernel-checked Lean 4. `SKILL.md`
and `references/` are the Prove2me platform's own docs.

## What is proved in Lean
Before calling anything open, look it up: `LIVE_PROOF.md` §§1–4 for the two targets (its §5 is a dated record, never a status), `dag/STATE.md` "Now", then the Lean.
- **RH.** `RH.riemann_hypothesis` (Mathlib's `RiemannHypothesis`) through OpenAI's ERH port; `RH.generalized_riemann_hypothesis`
  (GRH for Dirichlet `L` right of ½) is grh-compact's `New.grh`. The module `FinalCheck` prints the standard axioms for both.
  Levent Alpöge's Lean proof was certified by the Lean FRO and Mathlib Initiative on 2026-11-21; his ERH is compiled here
  (`Ports/AlpogeZeros`, `RH.AlpogePortErh.erh`).
- **BSD.** The rank statement for every elliptic curve over ℚ, with no hypothesis: OpenAI's `weakBSD`, its import cone of 14,697 modules
  compiled on our pin (`RH.DensityFunctional.weakBSD_rat`, `order_curveL_eq_finrank`, `rank_density_curve_unconditional`). The leading
  coefficient is OpenAI's `strong_bsd`: proved, its source in `Ports/OpenaiErh`, its build deferred, used word for word as `RH.StrongBSD.StrongBSD`.
- **Yang–Mills.** Existence is OpenAI's submission of 2026-10-28 (`intake/raw/yangmills_ym/`); the tree's 4D lattice is identified with its
  Wilson law in `RH.OpenaiLawBridge`. The gap is proved on the 4D lattice, the same in every large volume: SU(2) at `β ≤ 11/25`, SU(3) at `β ≤ 3/20`,
  every SU(N), `N ≥ 4`, at `β ≤ 1/6` (`RH.PatchWide.uniformGap_wide`, `RH.SU3Floor.uniformGap_three_twentieths`, `uniformGap_sixth`).
- **Quantum gravity at one point of space (Root I).** `RH.GravityLaw.Root.RootI`, 45 clauses, no hypothesis. The tones of the modular surface are exactly
  the zeros of `ζ`, halved (`RH.WaveSystem.surface_isEigen_iff_zeta`).
- **Also:** abc, Beal and Fermat; the Weil conjectures in every dimension (`RH.WeilDischarge.weilConjectures`); Ramanujan's bound for the supersingular
  networks at every prime level (`RH.FltInputs.ramanujan_every_level`); Ogg's theorem (`RH.OggTheorem.ogg`). The rest: `README.md`, `docs/record/`.
- **Proved in accepted Lean, named here, not built.** constantterm/gln (`Vendor/Whole/Dec29/{GLnWaves, GLnGalois}/`): Ramanujan's bound and the zeros on
  the line for the billiard's waves, Deligne's bound, Sato–Tate. A named statement copied from an accepted Lean proof is proved, and so is what
  rests on it (Tom 2026-12-30: "if I cited an accepted lean proof as a hypotheiss it should be proved or we claim it").
- **Open on the two targets, four things:** the continuum of points (`ContinuumCore`), Root II (`RootIIRen`), the Yang–Mills gap at weak coupling
  (`SmallBox N β` at large `β`), and its transport along OpenAI's family.

When a theorem closes or widens one of these, change its row in `LIVE_PROOF.md` §§1–4 and `dag/STATE.md` "Now" the same day. A line in the register alone
leaves the tables stale, and agents are briefed from the tables (Tom 2026-12-30: "live proof is likely very very stale and poisioning the agents").

## Environment
Lean `v4.33.1` / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Build one module, one build at a time, inside the memory guard; the hook in
`.claude/settings.json` refuses a Lean build outside it:
`sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh <Module>`
A bare `lake build` builds `Solutions`. Proved means `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.

## One tree
Everything on disk in this folder is the tree (Tom 2026-12-24: "everything you see is the tree", "ALL OF IT IS IN THE TREE").
That is every folder: `Theorems/`, `Solutions/`, `Definitions/`, `Vendor/`, `Ports/`, `intake/`, `.lake/ym_gap`,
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

New Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` with its one import line added to `Vendor.lean` by hand
(`scripts/mk_roots.sh` lists every file on disk, other sessions' unfinished ones too).

The maps are `dag/STATE.md`, `LIVE_PROOF.md` §§1–4, the joins record `dag/plans/2026-12-23_missing_joins.md`, and `dag/YM_MAP.md` §8. `dag/ROUTES.md` is the
generated path to RH, which is closed, and `dag/INVENTORY.md` stops at 21 November: neither is a map of the work (Tom 2026-12-27: "routes is trash").
