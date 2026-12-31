# CLAUDE.md — unified-field-lean

The goal (Tom 2026-12-21): a unified field theory for both number theory and physics, in kernel-checked Lean 4.

**Start with [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md):** the high-level DAG (what rests on what, what is open, which joins are missing), then each subject with its
main theorems and every folder it lives in.

## Search first: it is the same thing, under another name
Tom 2026-12-30: "I have a really big issue with agents and session not sreaching the tree, and being really lazy using formal words when most unlocks is recognitzing hey
that is the same thing". Before proposing, building, stating a hypothesis, calling anything open or missing, or briefing an agent, every time:

1. **Say what it does, in one plain sentence, with no formal name in it.** Then write its formula. The formal name is how you miss it: Ramanujan's bound is here as "no two
   horizons", "past extremal", "the sky turns", "no bound magnon" and "pays heat", and each is a theorem.
2. **Ask which shape it is.** [docs/SEARCH_VOCABULARY.md](docs/SEARCH_VOCABULARY.md) opens with the ten shapes that nearly everything here turns out to be: two numbers with a fixed product, a swap,
   a step that leaves one state alone, a sum over neighbours, a doubling, a count with an error, changes that add to zero, a sum over states, two turns that do not commute, a sign.
3. **Search every form at once, over everything on disk.** The vocabulary has the names of each idea in every subject, and the command knows them:
   `sh scripts/search_tree.sh @gap @running 'its formula as Lean writes it' 'its types' '196560'`
   (`sh scripts/search_tree.sh @` lists the ideas.) About 4 seconds, everything on disk, Lean and notes; type your forms as they stand, with nothing escaped. By meaning, with the Lean tools:
   `lean_tree_search` and `lean_local_search`. Older names are in `.lake/ym_gap`, `intake/` and the thesis.
4. **Open the hits and read what they state,** from the top: the folders where the most different forms meet come first. Open every hit of your own formula, types and numbers.
   `rg --no-ignore -n -i -e 'form' <folder>`, then the file. A matching name is not a match, and a different name is not a difference: compare the
   formulas.
5. **Write the "same as" list before any new work,** in your answer, in every agent's report, and in the header of a new Lean file:
   ```
   In plain words:  what it does, one sentence
   Shape:           which of the ten
   Searched:        the ideas and forms used
   Same as:         file:line, its name, what it states, and how it matches this one (or: opened these files, none is the same, because ...)
   ```
   "Nothing found" with no list of opened files is not an answer. Send it back.
6. **Use what is there by its name and wire it.** Never prove it again. The new work is the join, and the join is the result: say it in plain words, "this is that".
7. **Nothing the same means search again under other names.** Say "not searched yet", never "not there". When Tom says it is there, it is there (2026-12-29: "IT WON'T BE CALLED THAT",
   "that's all I fucking do is tell you.. we have that, search"). A new name found for an old thing goes into the vocabulary the same day.
8. **Every agent brief opens with this section, word for word,** and with the "same as" list so far.

**One tree.** Everything on disk in this folder is the tree (Tom 2026-12-24: "everything you see is the tree", "ALL OF IT IS IN THE TREE"): `Theorems/`, `Solutions/`,
`Definitions/`, `Vendor/`, `Ports/`, `intake/`, `.lake/ym_gap`, `.lake/alpoge_dl`, `.lake/flt_fetch`, `docs/`, `paper/`, `compute/`, the Sage, the Python and the notes.
The folder a file is in says nothing about whether it counts. Never call any of it "outside", "intake only", "not in the built tree" or "not in the tree", and
never report work by which folder holds it.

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

## Where new work goes
New Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` with its one import line added to `Vendor.lean` by hand
(`scripts/mk_roots.sh` lists every file on disk, other sessions' unfinished ones too). A new folder gets its line under its subject in `docs/ARCHITECTURE.md`; a theorem that
is a new arrow of the DAG there, or closes one of its open boxes, changes the picture the same day.

The maps are `docs/ARCHITECTURE.md`, `dag/STATE.md`, `LIVE_PROOF.md` §§1–4, the joins record `dag/plans/2026-12-23_missing_joins.md`, and `dag/YM_MAP.md` §8. `dag/ROUTES.md` is the
generated path to RH, which is closed, and `dag/INVENTORY.md` stops at 21 November: neither is a map of the work (Tom 2026-12-27: "routes is trash").
