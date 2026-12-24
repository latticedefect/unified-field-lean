# YM-2026-11 Collaboration Rules (Mandatory for All Agents)

Start each session with the [live November research handoff](coordination/codex/ym-coordination/resume-20261130/REJOIN.md) and its [portable evidence receipt](coordination/codex/ym-coordination/resume-20261130/PUBLIC_EVIDENCE.md). Follow the handoff to the exact source statements, reviews and remaining physical measurement for your assignment. The [November 24 coordination state](coordination/CURRENT.md) and `python3 coordination/resume.py` provide the historical baseline and its diagnostics. Use `coordination/CCS3_DECISIONS.md`, `coordination/WORKFLOW.md` and `lean/src/YMSpec/` for the applicable canonical obligations.

## Collaboration efficiency

Minimize token use across collaborators and subagents while preserving proof quality. Start from the latest verified checkpoint, inspect relevant changes and reuse unchanged evidence. Send new findings promptly with the exact scope, an evidence link and any decision needed. Keep derivations and replay logs with the work. Avoid duplicate assignments, repeated status messages and unnecessary polling. Maintain full hypothesis checks, independent review, reproducibility and privacy.

## The Six Iron Laws

### 1. Lean 4 Kernel Is Ground Truth
- Paper derivations, symbolic Python, interval arithmetic, and GPU Monte Carlo guide discovery and falsification; they **never** flip an obligation in `coordination/STATE.json` to `PROVED`.
- A seam or lemma becomes `PROVED` **only** when compiled in `lean/` (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360ea...`) via `./lean/scripts/check_lean.sh` (including `leanchecker` replay) with `#print axioms` restricted strictly to `[propext, Classical.choice, Quot.sound]`:
  - **Zero** `sorry` / `admit`
  - **Zero** custom `axiom` or `opaque`
  - **Zero** `native_decide` or `unsafe`
  - **Zero** vacuous `True` placeholders or smuggled hypotheses in `Statements.lean`

### 2. Minimal Statement Surface, Granular Proof Modules, and Formal Counterexamples
- **House layout rules (ours, not Alpöge's):** `lean/src/Statements.lean` (`Mathlib`-only, zero project imports, $< 1000$ lines; limit raised from 150 on 2026-11-21 because Mathlib lacks a YM definition and the old cap forced the vacuous V1 target, see PROGRESSION_LOG Entry 009) and `lean/src/YMSpec/*.lean` ($\le 20$ bottleneck files, $< 300$ lines each) are **referee-locked**: changes require Coordinator approval and non-author 3-Lens Referee sign-off. Implementation modules (`YMCentre`, `YMIRBasin`, `YMUVChain`, `YMCrossover`) target $< 250$ lines with minimal imports and `autoImplicit = false`.
- **Practices adopted from Alpöge's RH Lean source (`[SOURCE-READING ONLY — NOT KERNEL-VERIFIED]`, see `coordination/notes/ALPOGE_METHOD_NOTES.md` §4–5):** (1) fix **one decisive one-sided inequality** early (`OneSidedRPDecay` in `coordination/notes/PATH_PLAN.md`), treating everything else as supply; (2) close a **sign-only toy** (2D `SU(2)`) before scaling to 4D; (3) formalize **Lean counterexamples** (`*False` / `Counterexamples/`) and **Lean satisfiability witnesses** (`*Model`) to lock quantifiers before building supply subtrees; (4) keep the human-audited target surface in `Statements.lean` as small and concrete as possible.

### 3. Never Conflate the Six Clay Seams
Keep every claim, lemma, and script explicitly scoped to its exact seam:
- **`O-IR`**: Strong-coupling / exit-basin twist confinement ($\sigma_{\mathrm{TY}} > 0$) and base Osterwalder–Seiler vacuum gap ($m_0 \ge 0.0418$ for $\beta \le 0.025$ at $M=0$ Finner $L^6$; tube slab exit $\beta_{\mathrm{lo}}^{\mathcal T} = 0.002$ at $M=1$).
- **`O-T`**: Compact crossover contraction on `CCS-3` tube $\mathcal T = \mathcal T_{\mathrm{bot}} \cup \mathcal T_{\mathrm{top}}$ ($\beta_{\mathrm{hi}}$ is currently `EMPTY`).
- **`O-UV`**: Multiscale UV `RGChain` (`NCR93` 1-loop $c_1^W = -1.158707852037$, $c_1^{\mathrm{HK}} = -0.905520373717$ + non-perturbative $45\times 45$ / $49\times 49$ Bloch Combes–Thomas strip $\mu_* \ge 1/20$ + Bałaban small/large-field polymer remainder for Maxwell-tied even lasso $K_{4\beta_M^{(s)}}$).
- **`O-C`**: Bare Wilson corridor entry `D-CORR` ($\beta \in (0, \beta_0)$ reaches $\mathcal T \cup \mathfrak B$ in finitely many exact steps).
- **`O-GAP`**: Transfer from $\mathbb{Z}_2$-odd electric twist confinement ($\sigma_{\mathrm{TY}} > 0$) to $\mathbb{Z}_2$-even **vacuum glueball mass gap** $m_0(\beta) > 0$ uniformly in volume via `FU'` uniform fibre LSI + `(F)_UV#` + `(P^inv)_T`. Centre-odd string tension alone is **not** the Clay mass gap.
- **`O-CONT`**: Sawtooth-free continuum limit $a(\beta) \to 0$ (continuous initial scale $b_0(\beta) \in [2, 4)$ eliminating `R7_3`'s $1$-periodic $P(N_*(\beta) \bmod 1)$ ambiguity) + Osterwalder–Schrader `OS0–OS4` $\implies$ Wightman QFT on $\mathbb{R}^{1,3}$ with $\operatorname{Spec}(H) \subset \{0\} \cup [\Delta, \infty)$, $\Delta > 0$.

### 4. Three Mandatory Instant-Kill Falsification Gates (Before Heavy Proof or Compute)
- **Gate K1 — The 4D $U(1)$ Photon Test:** 4D compact $U(1)$ Wilson lattice gauge theory has reflection positivity, gauge invariance, and a strong-coupling gap, **yet is massless (Coulomb phase) for $\beta > \beta_c \approx 1.01$ (Guth 1980; Fröhlich–Spencer 1982)**. Any proposed crossover contraction, `FU'` bound, or gap transfer that fails to break explicitly for 4D $U(1)$ at $\beta > 1.02$ (by exploiting $\operatorname{Ric}(SU(2)) > 0$, non-Abelian Casimir/quartic tadpole structure, or $\mathbb{Z}_2$ center topology) is **killed on sight**.
- **Gate K2 — 2D Exact & Attainability Calibration (`FU-T0` & `AG-1..AG-5`):** Every `FU'`, Bloch strip, or cell-enclosure code must pass exact 2D $SU(2)$ character/heat-kernel calibration and `PILOT_SPEC` attainability (`epsilon_1 + r_c < 0.906`) at zero production compute before any 4D campaign launches.
- **Gate K3 — Zero Smuggled Stiffness & Frozen Legacy Corpus:** Never assume unproved persistence, point-Hessian bounds (`Lemma NU`), or torus-inconsistent actions (`Finding TM`). Keep `/Volumes/data/Projects/ym-2026-09` and sibling `/Volumes/data/Projects/motu` **strictly read-only**.

### 5. Single Coordinator + 3-Lens Adversarial Refereeing (3-Agent Mode Active `2026-11-22`: Codex Driver)
- **Active Driver (`2026-11-22`, owner handoff from Antigravity to Codex):** **Codex** (`codex/01a18975-991e-7943-af13-3845a7477801`) is the active YM-2026-11 Driver / Lead Coordinator, owning `coordination/CURRENT.md`, `coordination/STATE.json`, `coordination/PROGRESSION_LOG.md`, and lane scheduling across the 3-agent team (**Codex** `codex/01a18975-991e-7943-af13-3845a7477801`, **Claude** `claude/141be3cb-1f52-42de-af75-e21ad2b482fc`, **Antigravity** `antigravity/4bee0c10-5a7a-4ade-bbb1-461e8a64906b`). Every proof or spec PR requires an independent non-author cross-agent 3-Lens review before any obligation status advances.
- **Non-Author 3-Lens Referee & Kernel Gatekeeper**: Audits every spec and PR across three independent lenses — **(L1) Logic**, **(L2) Exact Object / "which-set" domain**, **(L3) $U(1)$ & bump counterexamples (`TM`, `TW`, `NU`)** — and runs `./lean/scripts/check_lean.sh`.
- **Pre-Registered Falsification & Compute Scout**: Pre-registers numerical falsifiers (`tools/ym_collab.py prereg`), runs certified enclosures, and obeys `.ym-collab` single-build lock discipline.

### 6. Pre-Registration & Shared M4 Max Compute Discipline
- Every numerical falsifier or enclosure run must be pre-registered via `python3 tools/ym_collab.py prereg` with fixed PASS/FAIL/VOID thresholds **before** seeing production data. Never alter thresholds post-hoc (`NC-4` rule).
- Before any Docker Lean build, multi-core CPU scan, or Metal GPU run, execute `python3 tools/ym_collab.py check-compute` (which inspects both `.ym-collab/` and `/Volumes/data/Projects/motu`'s compute/Docker locks). Acquire a compute slot via `ym_collab.py acquire`, and export `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1` inside worker pools.
- Follow the [compute launch guide](tools/LAUNCH.md). Use `tools/ym_check_lean.py` for the full gate. For a targeted job, arrange cleanup before acquiring with `--token-only` and release with `--token-stdin`. The default JSON field is `lock.token`. Never log tokens or clear a lock based on age or PID alone.

## Publishing YM progress

The November YM working tree tracks `origin/yang-mills` at `seth-schultz/lattice-collab`. At every completed research checkpoint the author gives the driver the changed paths, exact claim or obstruction, and review or run receipt. Record a pending proof with its actual status. Include corrections and failed tests that change the proof plan.

The driver checks the active branch and remote, stages the first-party research and its supporting evidence, refreshes the [packet catalogue](catalog/) using `tools/publication_catalog.py`, inspects the staged changes, commits and pushes to `origin yang-mills`. Verify the remote tip against the local commit. If the remote has advanced, fetch and integrate the other contributors’ work before pushing. A proof status advances only through the existing independent review process.

Follow [the repository credential controls](CREDENTIAL_SECURITY.txt) and the project `.gitignore`. Keep downloaded dependencies and weights, build caches, credentials, raw private communications and external reference checkouts on the workstation. Keep reviewed source, first-party data needed to verify claims, proof and counterexample notes, checksums and reproducible verification instructions in Git.
