# Attribution

This repository is built on the **Prove2me workspace** (https://github.com/prove2me/prove2me_workspace), snapshot of
tag `v0.13.2` (commit `7368165`), Apache License 2.0: the `Definitions/ Theorems/ Solutions/` layout is theirs. Its platform docs, upload example,
declaration extractors and smoke test were here, unmodified, until 2026-12-30 (`git show f7537e8a0`).

Later commits add tooling taken verbatim from **anthropics/fermats-last-theorem** (Apache License 2.0; see
`LICENSE.flt-tools`), named file by file where it lands.

## From anthropics/fermats-last-theorem (Apache-2.0, `LICENSE.flt-tools`)
- `P2M/Util.lean` — verbatim (`p2m_exact_reverting`, `#p2m_type_eq`, namespace plumbing).
- `scripts/forbidden-scan.sh` — the forbidden-construct list from its README (`axiom`, `sorry`, `native_decide`,
  `unsafe`, `extern`, `implemented_by`, `partial def`, `#eval`), plus `debug.skipKernelTC`; the script itself is ours.
- `Definitions/Def_RH_Bessel.lean` and `Theorems/Thm_RH_Bessel_*.lean` (15; unit 6, 2026-10-26) — generated from Prove2me public
  content (the definition `LanglandsTunnell_ArchBessel` and 15 theorem statements, `intake/raw/prove2me/bessel/`), which the
  platform records as imported from anthropics/fermats-last-theorem @ aa2d8b3 (Apache-2.0); namespace root renamed to
  `RH.Bessel`, option lines dropped. Their solutions (Gate B) are generated from the platform's accepted submissions.
- `verification/comparator/run.sh`, `verification/nanoda/run.sh`, `verification/nanoda/patches/*.diff`,
  `verification/nanoda/nanoda-config.json`, `verification/comparator/config.json` — from the same repository; theorem
  names changed to this tree's root, otherwise unchanged.

`README.md` was Prove2me's until 2026-12-24, when this project's own replaced it.

Files in `Ports/` are changed only in module names and to build at this repository's Lean and Mathlib; the repairs are marked
`-- PORT:`.

## From OpenAI (Apache-2.0)
- `Ports/OpenaiErh/` — from [openai/math](https://github.com/openai/math), folder `lean/`: the extended Riemann hypothesis
  (commit `0a7d702b`), then the abc, Beal and Birch–Swinnerton-Dyer modules, whose sources and commits are recorded in
  `intake/raw/plans_2026-12-14/abc_port/` and `intake/raw/plans_2026-12-20/bsd_rank/NOTES.md`. Licence:
  `Ports/OpenaiErh/LICENSE`. `RH.riemann_hypothesis` rests on this proof. Also there: `OAI/MathematicalPhysics/NewtonianGravity/`, their family 391 on Newton's
  bodies (commit `a2bbc6fd79ca`), on which `RH.ShrinkingPair.six_fly_off` and `lasts_iff` rest.
- `Ports/OpenaiYm/OpenaiYm/` and `intake/raw/yangmills_ym/` — OpenAI's Yang–Mills submission of 2026-10-28, as packaged in
  [yang-mills-group/YM](https://github.com/yang-mills-group/YM) (commit `55ba9fc36293`). Licence and notice: `LICENSE` and
  `NOTICE` in `Ports/OpenaiYm/OpenaiYm/`.
- `Vendor/Whole/Dec24/MetricCodes/`, `Vendor/P2M/Definitions/Def_SpherePacking.lean` — from
  [openai/ten-proofs](https://github.com/openai/ten-proofs) (commit `94bc0feb`), itself adapted in part from the two Sphere
  Packing projects below; the notices are kept in the files.
- `Vendor/Dec13/OAIStatements.lean` — statements copied from openai/math (commit `0a7d702b`).

## From grh-compact (Apache-2.0)
- `Ports/GrhCompact/` — from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead10`), folder
  `grh-compact/src`: the generalised Riemann hypothesis for Dirichlet `L`-functions. Copyright 2026 Anthropic, PBC. Its notice
  states that it is a rewriting of Levent Alpöge's Lean proof. Licence, notice and Mathlib credits: `LICENSE`, `NOTICE` and
  `ATTRIBUTION.md` in that folder. `RH.generalized_riemann_hypothesis` is its theorem `New.grh`.

## From Levent Alpöge
- `Ports/AlpogeZeros/` — the Alpöge–Anonymous–Claude proofs of Artin holomorphy, Dedekind's conjecture and the extended Riemann
  hypothesis, from the edition published with Andrew Sutherland's verification report
  (<https://math.mit.edu/~drew/alpoge-anon-claude/>, `source/Arithmetic_part12of14.tar.gz`). The archive has no licence file.
- `Ports/AlpogeP05/` — his project 05, abc over every number field (2,254 modules), from the same edition; the source files, their
  hashes and the edits are in `intake/raw/plans_2026-12-25/alpoge_p05_port/`, whose notes record it as Apache-2.0.
- `Ports/AlpogeRow0b/` — 4,986 files of his release of 2026-11-20, copied unchanged from an exact copy of it,
  [tamnd/riemann-lean](https://github.com/tamnd/riemann-lean) (commit `54f24d40`): the statement of `Row0b` and his proof of Harish-Chandra's
  finiteness. `Ports/AlpogeRow0b/NOTICE.md` says what is copied and that the release has no licence.
- `Vendor/Whole/Dec13/AlpogeStatements/` — statements from `alpo.ge/statements_only.tar.gz`.

## More from anthropics/fermats-last-theorem (Apache-2.0, `LICENSE.flt-tools`)
- `Vendor/FLT/` — its modules on modular curves, Hecke operators and Frobenius (commit `6e837e753555`).

## Other Lean libraries (all Apache-2.0)
- `Vendor/Whole/Dec19/MordellWeil/Stoll/` — Michael Stoll,
  [EllipticCurves](https://github.com/MichaelStollBayreuth/EllipticCurves) (commit `3e6f7182`): the Mordell–Weil theorem.
- `Vendor/P2M/` — modules from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) (commits
  `6a380f0c` and `10e12189`), from Guanghao Li's
  [riemann-roch-function-fields](https://github.com/vaca22/riemann-roch-function-fields) (commit `dbca5bee`), and Jason
  Hickey's Weil–Stepanov proof (`Vendor/P2M/Sol/S_WeilStepanov_weil_stepanov.lean`); each file names its source.
- `Vendor/Whole/Dec14/LeechLattice/SP/` and parts of `Vendor/Nov01/` — Math, Inc.'s
  [Sphere-Packing-Lean](https://github.com/math-inc/Sphere-Packing-Lean), a fork of
  [Sphere Packing in Lean](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) by Christopher Birkbeck, Sidharth
  Hariharan, Seewoo Lee, Gareth Ma, Bhavik Mehta and Maryna Viazovska.
- `intake/raw/axiommath_weil/` and `intake/raw/axiommath_stacks/` — [AxiomMath/Weil](https://github.com/AxiomMath/Weil) (commit
  `27cdb2049be6`) and [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) (commit `012108f61d7f`), and their port to this repository's
  Lean and Mathlib, `Ports/AxiomWeil/` (licence: `Ports/AxiomWeil/LICENSE`).
- `intake/raw/grothendieck_riemann_roch/` —
  [grothendiecklabs/grothendieck-riemann-roch](https://github.com/grothendiecklabs/grothendieck-riemann-roch) (commit
  `2287b558a9c5`).

`intake/MANIFEST.md` records every copy into `intake/`, with its source and commit.
