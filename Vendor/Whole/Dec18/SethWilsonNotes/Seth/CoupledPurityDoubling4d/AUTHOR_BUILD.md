# AUTHOR_BUILD: 4D Hypercubic 1-Variable Coupled-Purity Doubling Theorem (`R24-A1a`, `R24-A1b`), Concrete PSD Matrix Instance, and Uniform 4D Spectral-Gap Capstone (`YMCentre.IR.CoupledPurityDoubling4D`, Module 99)

Verdict: **PASS** (offline container compile in Lean 4.33.1 on Attempt 9 in `27.6 s`, 0 warnings,
0-byte elaboration log, `leanchecker -v` kernel replay, strict standard axioms
`⊆ {Classical.choice, Quot.sound, propext}` on all 28/28 non-private local declarations).

## Scope & Strict Honesty Banner
- `clay_complete = false`; `0` 4D Clay Yang–Mills seams closed.
- **Module 99 (`YMCentre/IR/CoupledPurityDoubling4D.lean`, `237` lines, `<= 243` target, `< 250` hard cap):**
  Standalone pure-Mathlib `v4.33.1` Lean module (`0/0` pure-Mathlib standalone closure; `0` upstream `.olean` dependencies; `0` `ym2026` canon dependencies). Formalizes the complete Round 24 4D coupled-purity doubling engine (`R24-A1a` + `R24-A1b`), concrete finite-dimensional PSD transfer-matrix instantiation, and uniform all-box 4D spectral-gap extraction:
  1. **Part 1 — Positive Trace-Class Spectrum, Theorem `R24-A1a`, `L^p`-Monotonicity, Gap Extraction, and Concrete PSD Matrix Instance (`:11–:66`):**
     - `structure PosSpectrum` (`lam : ℕ → ℝ`, `lam_nonneg`, `lam_antitone`, `lam0_pos`, `summable_lam`), `PosSpectrum.Z`, `PosSpectrum.purity`, `summable_pow`, `Z_pos`, `purity_pos`, `purity_le_one`.
     - **`PosSpectrum.Z_le_Z_rpow`** (`L^p`-monotonicity): `1 ≤ p ≤ q → s.Z q ≤ s.Z p ^ ((q : ℝ) / (p : ℝ))`.
     - **`PosSpectrum.finset_purity_sq_ineq`**: finite-sum core `2 * ((∑ y²)² - ∑ y⁴) ≤ ((∑ y)² - ∑ y²)²` via off-diagonal pair symmetry (`S.offDiag`).
     - **`PosSpectrum.one_sub_purity_doubling_le` (`Theorem R24-A1a`)**: sharp unconditional 1D purity-squaring contraction `1 - s.purity (2 * L) ≤ (1 - s.purity L) ^ 2 / (2 * s.purity L ^ 2)` (`L ≥ 1`).
     - **`PosSpectrum.purity_doubling_two_thirds`**: rational majorant `1 - (2 / 3) * v ^ 2 ≤ s.purity (2 * L)` on `0 ≤ v ≤ 1 / 8`.
     - **`PosSpectrum.ratio_pow_le_of_purity`** and **`PosSpectrum.lam1_lt_lam0_of_purity`**: for `1 ≤ L`, `u < 1 / 2`, `1 - u ≤ s.purity L`, proves `(s.lam 1 / s.lam 0) ^ L ≤ u / (1 - u)` and strict ground-state uniqueness `s.lam 1 < s.lam 0`.
     - **`PosSpectrum.ofPosSemidefMatrix`** and **`PosSpectrum.Z_ofPosSemidefMatrix`**: concrete finite-dimensional Hermitian PSD matrix constructor (for arbitrary `[Fintype n] [DecidableEq n]`, `A : Matrix n n ℝ`, `A.PosSemidef`, `0 < A.trace`) via Mathlib's `Matrix.IsHermitian.spectral_theorem` and antitone `eigenvalues₀`, proving exact trace-power agreement `(ofPosSemidefMatrix A hA htr).Z L = (A ^ L).trace` for all `L ≥ 1`.
  2. **Part 2 — `CoupledBoxData d`, Hypercubic Update, Dimension Drop (`C = 80`), Theorem `R24-A1b` (All 4 Rectangular Orderings), and Uniform 4D Spectral-Gap Capstone (`:68–:236`):**
     - `structure CoupledBoxData (d : ℕ)` (`Z`, `symm`, `spec`), `purityLast`, `fixFirst` (`d + 1 → d`), `fixPrefix` (`d → d - s`), `spec_update`, `Z_pos`, `cross_axis_purity_ge`, `stepBox`, `padWith2m`.
     - **`CoupledBoxData.hypercubic_step`**: for `d ≤ 3`, `2 ≤ L`, `0 ≤ u ≤ 1 / 80`, `1 - u ≤ B.purityLast (fun _ => 2 * L) L`, proves all `k : Fin (d + 1)` satisfy `1 - (2 / 3) * 4 ^ (k : ℕ) * u ^ 2 ≤ B.Z (stepBox (2 * L) (k.1 + 1)) / B.Z (stepBox (2 * L) k.1) ^ 2`.
     - **`CoupledBoxData.dimension_drop`**: for `d ≤ 3`, `s ≤ d`, and `Ls : Fin s → ℕ` in `[2 * L, 4 * L]`, proves `1 - 80 * u ^ 2 ≤ B.purityLast (padWith2m Ls (4 * L)) (2 * L)` via exact `L^p`-monotonicity, telescoping `∏ q_j^{2^{s-j}}`, and exact Bernoulli ceiling `(2/3) * 120 = 80`.
     - **`CoupledBoxData.rectangular_purity_decay` (`Theorem R24-A1b`)**: master strong induction on `d ≤ 3` covering all 4 rectangular orderings in 4D (`L : Fin d → ℕ`, `∀ i, 2 * L₀ ≤ L i`), proving `∃ k ≥ 1, 1 - B.purityLast L (2 ^ k * L₀) ≤ (1 / 80) * (80 * u₀) ^ (2 ^ k)`.
     - **`CoupledBoxData.uniform_gap_4D` (Main 4D Capstone)**: for `B : CoupledBoxData 3`, `2 ≤ L₀`, `0 < u₀ < 1 / 80`, `1 - u₀ ≤ B.purityLast (fun _ => 2 * L₀) L₀`, every rectangular spatial box `L : Fin 3 → ℕ` (`∀ i, 2 * L₀ ≤ L i`), and its transfer spectrum `s`, proves unconditionally:
       1. `s.lam 1 / s.lam 0 ≤ (80 * u₀) ^ (1 / (L₀ : ℝ))`,
       2. strict ground-state uniqueness `s.lam 1 < s.lam 0`,
       3. strictly positive uniform gap floor `0 < -Real.log (80 * u₀) / (L₀ : ℝ)`, and
       4. for every non-rank-1 spectrum (`0 < s.lam 1`), `-Real.log (80 * u₀) / (L₀ : ℝ) ≤ -Real.log (s.lam 1 / s.lam 0)` (note: `0 < s.lam 1` is mathematically necessary in Mathlib because `Real.log 0 = 0` for rank-1 spectra).
- **Honest Mathematical Scope Boundary:**
  - Proves the abstract 4D coupled-purity doubling engine (`R24-A1a`, `R24-A1b`) and instantiates `PosSpectrum` on arbitrary finite-dimensional real PSD matrices.
  - Concrete infinite-dimensional 4D `SU(2)` Wilson transfer-matrix Mercer diagonalization into `CoupledBoxData 3` is a separate follow-up module (`WilsonTransferMercer.lean`).
  - The single-box physical purity input `P_4(2 L₀, 2 L₀, 2 L₀, L₀) ≥ 1 - u₀` (`u₀ < 1 / 80`) remains an **open problem in Regime II** (`clay_complete = false`, `0` Clay seams closed).

## Artifacts & Hashes
- Module 99: `candidate/YMCentre/IR/CoupledPurityDoubling4D.lean` (`237` lines, `<= 243` target, `< 250` hard cap, `48875` bytes)
  - sha256: `1406e649342de906eea7182ba41aaf6003dd4e879ed486ca714ddc2b729d354d`
- Audit file: `candidate/AuditCoupledPurityDoubling4D.lean` (`30` lines, `28/28` non-private local roots, `2174` bytes)
  - sha256: `df2b9ca27156102e97e442bf066baf48df685ffadc0f1e41b2e3428e4de65a59`
- Closure (`CLOSURE.sha256`, **`0/0` pure-Mathlib standalone closure**, verified 0 bytes both host & in-container; `0` upstream `.olean` dependencies, `0` `ym2026` canon files):
  - `CLOSURE.sha256` (`0` bytes): `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- Harness scripts:
  - `inner.sh` (`1573` bytes): `9d72b8aedf8a9619abb564e439ed9c7b300d43f81313eb3c539efef5c723ec44`
  - `run.py` (`9312` bytes): `a661b541b6b2efeb825f5e2e29c6dafdfab7ef6c08495e3d27d3dca08cacfa3c`
- Passing run directory: `runs/20261209T031303Z/01-author/`
  - `out/obj/YMCentre/IR/CoupledPurityDoubling4D.olean` (`4979760` bytes):
    `38c4410d6a7bf40dbba71db3fa6cfe1db1346bc3c273f0a9c70dc72e3a36ba55`
  - `out/obj/YMCentre/IR/CoupledPurityDoubling4D.ilean` (`178754` bytes):
    `c7f1d7f65eea2c13153d9af8fde8611da6528097063a48691d8f2e4b691cb38b`
  - `out/elaboration-CoupledPurityDoubling4D.log` (`0` bytes):
    `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
  - `out/audit.txt` (`3422` bytes):
    `eee7fc05fb6f77d6427943c05d9d62bf8dab58c32367a15ef454336c18ca715c`
  - `out/input-check.log` (`149` bytes):
    `190220e01ffb38713e79f6a4f23df1136ae35b307865f601ab2588a89b517255`
  - `axioms.json` (`3527` bytes):
    `67fb7a45923a7e850ed24539ac2295960e089e631e6454253cd8967a38652137`
  - `terminal.log` (`5352` bytes):
    `7c1438352f574151080f391623d509fdef576588bb7914abca85e7527cf30fc1`
  - `runs/20261209T031303Z/gate.log` (`830` bytes):
    `aba19c787082e32e066ec8dc6caa654c57c89b705398525522353e66059df814`

## Container, Flags & Imports
- Offline image: `sha256:ebb4093836057053d02fb8d1ed29bb05ffbba56470b2adf7bb9b4468922c6871`
- Lean version: `Lean (version 4.33.1, aarch64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- Isolation: `--rm --pull never --network none --cpus 4 --memory 48g --memory-swap 48g`
- Read-only mounts:
  - `/Volumes/data/Projects/ym-2026-11/lean/.lake/packages` -> `/pkgs:ro`
  - `CLOSURE.sha256` -> `/runner/CLOSURE.sha256:ro` (`0/0` pure-Mathlib standalone closure verified inside container)
- Direct imports (`3` pure Mathlib `v4.33.1` modules, `0` upstream scratch or `ym2026` canon imports):
  - `Mathlib.Analysis.Matrix.PosDef`
  - `Mathlib.Analysis.SpecialFunctions.Pow.Real`
  - `Mathlib.Topology.Algebra.InfiniteSum.Real`
- Compiler flags:
  `-j4 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true --tstack=400000`
- Kernel replay: `leanchecker -v YMCentre.IR.CoupledPurityDoubling4D` -> **PASS**
  (`replaying YMCentre.IR.CoupledPurityDoubling4D`)

## Build Attempts & Lock Discipline
- Task lease: `r24-coupled-purity-doubling-4d`, agent `antigravity`, session
  `4bee0c10-5a7a-4ade-bbb1-461e8a64906b`, `threads: 4`.
- Attempt 1 (`10.5 s`, `rc=1`, `runs/20261209T030248Z`): `236` lines; initial full-module build; identified localized Mathlib `4.33.1` API/tactic fixes (`push Not`, `Finset.sum_product`, `Fin.cons_snoc_eq_snoc_cons`, explicit `d` in `stepBox`, dependent `interval_cases`).
- Attempt 2 (`11.9 s`, `rc=1`, `runs/20261209T030556Z`): `237` lines; cleared Part 1 (`Z_le_Z_rpow`, `purity_le_one`, `finset_purity_sq_ineq`, `one_sub_purity_doubling_le`, `purity_doubling_two_thirds`, `ratio_pow_le_of_purity`, `lam1_lt_lam0_of_purity`), `fixFirst`, `spec_update`, `Z_pos`, and `cross_axis_purity_ge`.
- Attempt 3 (`10.6 s`, `rc=1`, `runs/20261209T030826Z`): `237` lines; cleared `uniform_gap_4D` 100%; narrowed remaining sites to `dite` motive in `numBox`/`denBox` (eliminated `min j s` in favor of `i.1 < s ∧ i.1 < j`) and `Fin.last d` boundary proofs.
- Attempt 4 (`11.2 s`, `rc=1`, `runs/20261209T031000Z`): `237` lines; cleared `ofPosSemidefMatrix`, `hypercubic_step` `succ` branch, `hnum`, `hden`, `htel`, `hXle1`, `hc_bnd`, `hXge`, `hsum`.
- Attempt 5 (`10.6 s`, `rc=1`, `runs/20261209T031101Z`): `237` lines; cleared `Z_ofPosSemidefMatrix`, `hypercubic_step`, `dimension_drop`, and `uniform_gap_4D` 100%; narrowed to 3 identical `Fin.snoc _ _ ⟨(Fin.last d).1 - s, _⟩` goals.
- Attempt 6 (`10.8 s`, `rc=1`, `runs/20261209T031148Z`): `237` lines; added `convert Fin.snoc_last` (identified dependent `α` argument).
- Attempt 7 (`10.6 s`, `rc=1`, `runs/20261209T031213Z`): `237` lines; passed `(α := fun _ => ℕ)` to `Fin.snoc_last`.
- Attempt 8 (`10.7 s`, `rc=1`, `runs/20261209T031239Z`): `237` lines; observed `convert` already reduced goal to `↑(Fin.last d) - s = ↑(Fin.last (d - s))`.
- Attempt 9 (`27.6 s`, `rc=0`, `runs/20261209T031303Z`): **PASS** — `237` lines (`<= 243`, `< 250`), 0-byte elaboration log (`e3b0c442...`), `leanchecker -v` kernel replay passed, all `28/28` audited roots strictly `⊆ {Classical.choice, Quot.sound, propext}`.
- Lock hygiene:
  - `check-compute` confirmed `heavy_compute_idle: true` before every attempt (`check1..9-pre.json`).
  - Raw lease secrets held strictly in memory, released inside `try ... finally`, and all lease secret fields plus their SHA-256 digests and prefixes scrubbed from `acquire1..9.json` and `release1..9.out` (`0` persisted lease secret fields across all saved `.json`/`.out`/`.log`/`.txt`/`.md`/`.sha256` files).
  - Clean release verified after every attempt (`release1..9.out`, `"released": true`).
  - Final `check-compute` (`check9-post.json` & post-seal check): `heavy_compute_idle: true`, `ym_local_lock: null`.

## Hygiene & Export Inventory (28/28 Audited Non-Private Local Roots)
- Forbidden-substring scan (`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `opaque`, `partial`, `unsafe`, `LC.lean`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`, `skipKernelTC`, `csimp`, `#eval`, `dbg_trace`, `sorryAx`; case-insensitive): **0 matches**.
- `.DS_Store` files in artifact directory: **0**.
- Complete axiom audit table (`runs/20261209T031303Z/01-author/axioms.json`, all `28/28` strictly `⊆ {Classical.choice, Quot.sound, propext}`):

| # | Declaration (`YMCentre.IR.CoupledPurityDoubling4D.*`) | Line | Axioms |
|---:|---|---:|---|
| 1 | `PosSpectrum` | `:11` | `[Classical.choice, Quot.sound, propext]` |
| 2 | `PosSpectrum.Z` | `:17` | `[Classical.choice, Quot.sound, propext]` |
| 3 | `PosSpectrum.purity` | `:18` | `[Classical.choice, Quot.sound, propext]` |
| 4 | `PosSpectrum.summable_pow` | `:19` | `[Classical.choice, Quot.sound, propext]` |
| 5 | `PosSpectrum.Z_pos` | `:20` | `[Classical.choice, Quot.sound, propext]` |
| 6 | `PosSpectrum.purity_pos` | `:21` | `[Classical.choice, Quot.sound, propext]` |
| 7 | `PosSpectrum.Z_le_Z_rpow` | `:22` | `[Classical.choice, Quot.sound, propext]` |
| 8 | `PosSpectrum.purity_le_one` | `:30` | `[Classical.choice, Quot.sound, propext]` |
| 9 | `PosSpectrum.finset_purity_sq_ineq` | `:31` | `[Classical.choice, Quot.sound, propext]` |
| 10 | `PosSpectrum.one_sub_purity_doubling_le` | `:41` | `[Classical.choice, Quot.sound, propext]` |
| 11 | `PosSpectrum.purity_doubling_two_thirds` | `:46` | `[Classical.choice, Quot.sound, propext]` |
| 12 | `PosSpectrum.ratio_pow_le_of_purity` | `:47` | `[Classical.choice, Quot.sound, propext]` |
| 13 | `PosSpectrum.lam1_lt_lam0_of_purity` | `:50` | `[Classical.choice, Quot.sound, propext]` |
| 14 | `PosSpectrum.ofPosSemidefMatrix` | `:51` | `[Classical.choice, Quot.sound, propext]` |
| 15 | `PosSpectrum.Z_ofPosSemidefMatrix` | `:62` | `[Classical.choice, Quot.sound, propext]` |
| 16 | `CoupledBoxData` | `:68` | `[Classical.choice, Quot.sound, propext]` |
| 17 | `CoupledBoxData.purityLast` | `:72` | `[Classical.choice, Quot.sound, propext]` |
| 18 | `CoupledBoxData.fixFirst` | `:73` | `[Classical.choice, Quot.sound, propext]` |
| 19 | `CoupledBoxData.spec_update` | `:77` | `[Classical.choice, Quot.sound, propext]` |
| 20 | `CoupledBoxData.Z_pos` | `:81` | `[Classical.choice, Quot.sound, propext]` |
| 21 | `CoupledBoxData.cross_axis_purity_ge` | `:82` | `[Classical.choice, Quot.sound, propext]` |
| 22 | `stepBox` | `:88` | `[]` |
| 23 | `padWith2m` | `:89` | `[]` |
| 24 | `CoupledBoxData.hypercubic_step` | `:90` | `[Classical.choice, Quot.sound, propext]` |
| 25 | `CoupledBoxData.dimension_drop` | `:119` | `[Classical.choice, Quot.sound, propext]` |
| 26 | `CoupledBoxData.fixPrefix` | `:176` | `[Classical.choice, Quot.sound, propext]` |
| 27 | `CoupledBoxData.rectangular_purity_decay` | `:185` | `[Classical.choice, Quot.sound, propext]` |
| 28 | `CoupledBoxData.uniform_gap_4D` | `:224` | `[Classical.choice, Quot.sound, propext]` |

All durable files, 0/0 pure-Mathlib `CLOSURE.sha256`, and compiled artifacts are sealed in `SHA256SUMS`.
