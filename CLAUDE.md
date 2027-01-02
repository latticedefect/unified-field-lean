Visitors and their agents: read [AGENTS.md](AGENTS.md) first. This file is for the project's own sessions.

# CLAUDE.md — unified-field-lean

The goal (Tom 2026-12-21): a unified field theory for both number theory and physics, in kernel-checked Lean 4.

**Start with [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md):** the high-level DAG (what rests on what, what is open, which joins are missing), then each subject with its
main theorems and every folder it lives in.

## Finding things
Most of what you need is already here, usually under another name. [docs/SEARCH_VOCABULARY.md](docs/SEARCH_VOCABULARY.md) is the list of what we have: each thing with its formal name, its plain name,
what else it is called here, its Lean names and where it is. To search the whole tree, Lean and notes, in about 4 seconds:
`sh scripts/search_tree.sh @gap 'a formula, a type, a number or a word'` (`@gap` searches every name of that entry; `sh scripts/search_tree.sh find 'sigma model'` finds the entry for a word). It shows the statements that match best, with what
their docstrings say, then the files and folders. By meaning, with the Lean
tools: `lean_tree_search`, `lean_local_search`. Tom 2026-12-29: "IT WON'T BE CALLED THAT", "that's all I fucking do is tell you.. we have that, search".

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
  Wilson law in `RH.OpenaiLawBridge`. The gap is proved on the 4D lattice, the same in every large volume: SU(2) at `β ≤ 11/25`, SU(3) at `β < 9/40`,
  every SU(N), `N ≥ 4`, at `β < N²/40` (`RH.PatchWide.uniformGap_wide`, `RH.CurvatureGap.gap_ranges`), with no zeros near the real couplings to the same ends (`noZeros_ranges`); the area law for every SU(N) at `β < N²/24` (`wilson_loop_area`).
- **Quantum gravity at one point of space (Root I).** `RH.GravityLaw.Root.RootI`, 45 clauses, no hypothesis. The tones of the modular surface are exactly
  the zeros of `ζ`, halved (`RH.WaveSystem.surface_isEigen_iff_zeta`).
- **Many points on a circle, at one time.** `RH.GravityLaw.FreeString.continuumCore` and `circleExistence`, no hypothesis: at small coupling the circle of tables is a free
  string, and what survives is light: one massless free field, the wave that is the same at every table (`light_on_tables`). The table's curvature and walls do not enter,
  and the statement does not ask that they do.
- **The quantum circle of tables follows Einstein's solutions, and what it follows solves the field equations (Root II).** `RH.GravityLaw.EinsteinLimit.rootIIJoint`, no hypothesis: the lattice with Planck's constant `ħ`, not renormalised, on `⌈ħ^(−1/49)⌉` points,
  follows every Gowdy solution of Einstein's vacuum equations as `ħ → 0`, by states of bounded energy (`everySolution_rate`), while its points stay in one copy of the table; and what such states follow
  solves Einstein's field equations for `P`, `P'` (`onlySolutions_rate`). The momentum constraint is a condition on the states (`follows_nonzero_flux`):
  with their energy that of the metric's waves and their total momentum round the circle zero, they follow every Gowdy vacuum metric in the table and only vacuum metrics, all of Einstein's equations (`rootIIVacuum`, no hypothesis).
- **Also:** abc, Beal and Fermat; the Weil conjectures in every dimension (`RH.WeilDischarge.weilConjectures`); Ramanujan's bound for the supersingular
  networks at every prime level (`RH.FltInputs.ramanujan_every_level`); Ogg's theorem (`RH.OggTheorem.ogg`). The rest: `README.md`, `docs/record/`.
- **Proved in accepted Lean, named here, not built.** constantterm/gln (`Vendor/Whole/Dec29/{GLnWaves, GLnGalois}/`): Ramanujan's bound and the zeros on
  the line for the billiard's waves, Deligne's bound, Sato–Tate. A named statement copied from an accepted Lean proof is proved, and so is what
  rests on it (Tom 2026-12-30: "if I cited an accepted lean proof as a hypotheiss it should be proved or we claim it").
- **Open on the two targets, two things, both of Yang–Mills:** the gap at weak coupling (`SmallBox N β` at large `β`), and its transport along OpenAI's family. Root II is a theorem in the form Tom adopted on 2026-12-30 (`rootIIJoint`);
  its earlier forms `RootII`, `RootIIRen`, with the points taken to infinity first at a fixed `ħ`, stay open.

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
