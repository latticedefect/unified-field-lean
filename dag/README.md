# dag/ — the map of the tree

| file | what it is | how it is kept |
|---|---|---|
| `STATE.md` | where everything stands: "Now", and a row in §5 for every folder of work | by hand, in the pass that proves the thing |
| `graph.jsonl`, `routes.jsonl`, `graph_modules.tsv` | every theorem of `Theorems/` and `Vendor/Whole/` and what it uses, the port theorems it rests on, its hypotheses, whether it uses `sorry`, which doors reach it; and for each module the version of its source that was read | `/usr/bin/python3 scripts/graph_update.py`, after the day's modules are compiled: it reads only what is new or changed |
| `ROUTES.md` | the routes to the Riemann hypothesis, rendered from `routes.jsonl`; it is proved, so this is a record and not a map of the work | `/usr/bin/python3 scripts/routes.py` |
| `viewer/` | the site; `graph.html` is the graph, `state.html` is `STATE.md` | `scripts/viewer.py`, `scripts/stateview.py`, then `scripts/viewer_nav.py` |
| `plans/2026-12-23_missing_joins.md`, `plans/2026-12-25_big_picture.md` | the joins record and the notebook, one section to a result | by hand, in the same pass |
| `../LIVE_PROOF.md` | the two targets link by link: statuses in §§1–4, a dated register in §5 | by hand: a theorem that closes or widens a link changes its row the same day |
| `YM_MAP.md` | the Yang–Mills mass gap in detail (§8) | by hand |
| `nodes.yaml`, `transfer.yaml` | the registry of `Theorems/` below, and the ledger of what moved from where | in the commit that adds the statement |
| `INVENTORY.md`, `inventory/` | every Lean declaration of `intake/`, as of 2026-11-21 | `scripts/inventory.py` |

**Is it up to date?** `/usr/bin/python3 scripts/graph_update.py --check` reads no Lean. It lists every module with theorems that is new or changed
since the graph was made and every folder since 23 December that `STATE.md` never names, and it fails if there is one.

# The node registry

`nodes.yaml` registers every node of the proof DAG: the metadata a human needs to find, judge and cite a node. It is
the natural-language side of a statement in `Theorems/`; the Lean statement is authoritative.

## Rules
- **No status field, ever.** Open, reduced, proved or refuted is computed from the compiled Lean (the FinalCheck axiom
  check, the blueprint's `\leanok`, the declaration graph). A status written here could drift or be self-reported.
- One entry per `Theorems/Thm_<id>.lean`, same `id` as the file's slug. An entry is added in the same commit as its
  statement; the entry carries only prose and may be corrected.
- `tier` is one of: `Theorem` (a proved or provable mathematical statement), `Computation` (a finite check backed by a
  certificate in `Certificates/`), `Identification` (an equality of two objects from different sources, to be proved),
  `Conjecture` (open mathematics), `Imported` (a classical result not in Mathlib, kept visible as a leaf until proved).
- `statement` is one paragraph, KaTeX allowed, every variable explained; written so a reader outside the subfield can
  judge whether the Lean says the same thing. `source` cites the paper, page and theorem number, or the Mathlib
  declaration. `receipts` lists `compute/receipts/` folders that bear on the node.

## Entry schema
```yaml
- id: <slug, as in Theorems/Thm_<slug>.lean>
  name: <fully-dotted Lean name>
  tier: Theorem | Computation | Identification | Conjecture | Imported
  statement: >-
    <one paragraph>
  source: <citation or Mathlib declaration>
  receipts: []            # compute/receipts/<date>_<name>/ folders
  blueprint: <LaTeX label used in @[blueprint]>
```

## The transfer ledger: `transfer.yaml`

Every declaration of a source project that the plan selects gets exactly one row, written in the same commit as the
file it describes. It is the only answer to "did X move, and where": no orphan copies, no silent omissions.

```yaml
- source: vendor/<name>@<commit>/<Module>.lean :: <fully.qualified.name>
  node: <id> | inline:<consumer id> | def:<Def bundle name>
  stage: planned | statement-registered | solution-generated | verified | superseded | dropped
  note: <why dropped / what drift repair the generated file needed / what superseded it>
```

Rules: a `Solutions/` or `Definitions/` file with no row is an error (CI, Phase 4); a row never changes `source`;
`stage` only moves forward except to `superseded` or `dropped`, each with a `note`.
