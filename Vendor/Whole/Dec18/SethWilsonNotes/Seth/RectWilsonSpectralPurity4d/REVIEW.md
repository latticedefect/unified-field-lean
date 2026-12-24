# Independent 3-Lens Referee Review: `YMCentre.Spectral` (4D Rectangular `SU(2)` Wilson Spectral Realization, Periodic Two-Slice Covariance Bridge & One-Box Purity Packet)

- **Packet Audited:** `/Volumes/data/Projects/ym-2026-11/scratch/antigravity/rect-wilson-spectral-purity-4d-2026-12-13/`
- **Role:** Independent, adversarial, non-author 3-Lens Referee (read-only audit directly from disk; subagent `e9fb11d3-ac4b-4f5a-888b-06fe34cba1d9`, `2026-12-14T22:41:38Z`)
- **Canonical Targets Cross-Checked:**
  - `/Volumes/data/Projects/ym-2026-11/lean/src/Statements.lean` (`StatementsV3.wilsonPartitionFunction`, `wilsonAction`, `localWilsonDensity`, `plaquetteHolonomy`, `latticeHaar`, `latticeShift`, `sunHaar`, `SUN`)
  - `/Volumes/data/Projects/ym-2026-11/lean/src/YMCentre/Compactified/Basic.lean` (`halfReTr`)
  - `/Volumes/data/Projects/ym-2026-11/lean/src/YMCentre/Toy2D/{CharComplete,CharExpansion,CharStatements,HaarJunction,Unconditional,CHat}.lean`
  - `/Volumes/data/Projects/ym-2026-11/scratch/antigravity/coupled-purity-doubling-4d-lean-2026-12-08/candidate/YMCentre/IR/CoupledPurityDoubling4D.lean` & `AUTHOR_BUILD.md`
- **Verdict:** **`PASS WITH MINOR NOTES`**
  - **Mathematical & Formal Kernel Soundness:** **PASS** (0 mathematical defects, 0 axiom/anti-cheat defects, 117/117 public declaration coverage, 0 canonical-object drift, 0 Gate K1 / Clay scope misrepresentations).
  - **Pre-Handoff Packaging Action Required:** `SHA256SUMS` is stale (`2026-12-13 14:54:48`; 8/13 entries fail `shasum -a 256 -c SHA256SUMS` after the Dec 14 edits, and `replay.txt` / `REVIEW.md` are not yet listed). Regenerate `SHA256SUMS` after saving `REVIEW.md` and before final packet handoff. *(Resolved post-review: `SHA256SUMS` regenerated over all 15 final packet files and verified `shasum -a 256 -c SHA256SUMS` exit `0`; stale pre-replay `CHECKPOINT.md` and empty `dev_l0_out/`, `dev_l0l1_out/` removed.)*

---

## Executive Scorecard

| Lens | Status | Summary |
|---|---|---|
| **Lens 1: Formal Logic, Axioms, Anti-Cheat & Build Integrity** | **PASS (with packaging notes)** | 10/10 modules `< 250` lines (max `232`, total `1,959`), 0 forbidden tokens, 0 warning-suppressing `set_option`s, 0-byte elab logs on all 10 modules, `leanchecker -v` PASS on all 10 + `AuditRectWilsonSpectral`, **117/117** non-private non-abbrev declarations audited and strictly `⊆ {propext, Classical.choice, Quot.sound}`. Stale `SHA256SUMS` (8/13 mismatch) and stale `CHECKPOINT.md` flagged below. |
| **Lens 2: Exact Mathematical & Object Fidelity** | **PASS** | Exact definitional/propositional identity with `StatementsV3.wilsonPartitionFunction 2 M β` on the diagonal (`M ≥ 2`), exact `β = 0` (`= 1`), exact $S_4$ symmetry, exact `SU(2)` character convolution square root (`β ≥ 0`), multiplicity-exact gap-free `specOfKernel`, exact pointwise Mercer without Dini, genuine periodic covariance bridge on 4D rectangular `SU(2)` Wilson Gibbs measure, genuine strictly-positive $2 \times 2$ diagonal-observable counterexample, sound `sech` splice/excision lemmas, sound strong-coupling witness. |
| **Lens 3: Scientific Scope Honesty, Clay Boundaries & Gate K1** | **PASS** | `clay_complete = false` (`0/6` Clay seams closed), Regime II one-box purity `u₀(β_k) < 1/80` along `a_k L₀(β_k) ≤ C_phys` explicitly marked OPEN, Gate K1 explicitly flagged on `wilson_strong_coupling_purity_and_gap`, and finite-`N` `L∞` thermal remainder honestly separated from centered `L²(μ)` variance. |

---

## Lens 1: Formal Logic, Axioms, Anti-Cheat & Build Integrity

### 1.1 Line-Count & Static Anti-Cheat Verification
Direct disk inspection of all 10 modules under `candidate/YMCentre/Spectral/` and `audit/AuditRectWilsonSpectral.lean`:

| # | Module | Lines (`< 250`) | Elab Log (`replay.txt`) | `leanchecker -v` (`replay.txt`) | Public Non-Abbrev Decls | Audited in `AuditRectWilsonSpectral.lean` |
|---:|---|---:|---:|---|---:|---:|
| 1 | `CompactIntegralKernel.lean` | 232 | 0 bytes | PASS | 20 | 20 / 20 (`:10–:29`) |
| 2 | `SU2ConvSqrt.lean` | 174 | 0 bytes | PASS | 12 | 12 / 12 (`:32–:43`) |
| 3 | `PeriodicArcsCore.lean` | 229 | 0 bytes | PASS | 16 | 16 / 16 (`:46–:61`) |
| 4 | `CompactPSDTrace.lean` | 231 | 0 bytes | PASS | 17 | 17 / 17 (`:64–:80`) |
| 5 | `RectangularWilsonBase.lean` | 231 | 0 bytes | PASS | 32 | 32 / 32 (`:83–:114`) |
| 6 | `WilsonSpectralCapstone4D.lean` | 232 | 0 bytes | PASS | 9 | 9 / 9 (`:117–:125`) |
| 7 | `KernelMercer.lean` | 169 | 0 bytes | PASS | 3 | 3 / 3 (`:128–:130`) |
| 8 | `CyclicSliceIntegrals.lean` | 160 | 0 bytes | PASS | 2 | 2 / 2 (`:133–:134`) |
| 9 | `PeriodicSliceBridge.lean` | 219 | 0 bytes | PASS | 2 | 2 / 2 (`:137–:138`) |
| 10 | `WilsonPeriodicCov4D.lean` | 82 | 0 bytes | PASS | 4 | 4 / 4 (`:141–:144`) |
| — | **Total (10 source modules)** | **1,959** | **all 0 bytes** | **10/10 PASS** | **117** | **117 / 117** |
| — | `audit/AuditRectWilsonSpectral.lean` | 172 | PASS (axioms only) | PASS | — | 117 `#print axioms` + 5 typed `example`s |

- **Forbidden tokens:** Exhaustive regex scan across all 10 modules and `AuditRectWilsonSpectral.lean` found **0 occurrences** (code or comments) of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial`.
- **`set_option` directives:** Only `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` appear (in 9 of 10 source modules and `AuditRectWilsonSpectral.lean`). Zero warning/linter suppression options.
  - *Minor note 1.1:* `PeriodicArcsCore.lean` omits in-file `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`; however, `replay.sh:57` enforces `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` globally during elaboration.
- **Public `abbrev` declarations (6 total, legitimately excluded from `#print axioms`):** `PosSpectrum` (`PeriodicArcsCore.lean:10`), `RectSite`, `RectConfig`, `SpatialSite`, `SliceConfig`, `GaugeSlice` (`RectangularWilsonBase.lean:38,39,79,80,81`).
- **Complete public-declaration audit coverage:** Programmatic parse of all `def`, `theorem`, `lemma`, `instance`, `structure`, `inductive`, `class` declarations (including `@[simp]`-annotated and indented declarations) confirms **117/117** non-private non-abbrev declarations are present in `AuditRectWilsonSpectral.lean` with **0 omissions** and **0 extras**.
- **Strict standard axioms:** Independent Python parsing of `replay.txt` (`:46–:164`, properly joining the wrapped multi-line entry for `PosSpectrum.excitedWeight_le_one_sub_purity` at `:83–:85`) confirms all **117/117** `#print axioms` outputs match `AuditRectWilsonSpectral.lean` in exact set and order, and every axiom set is strictly a subset of `{propext, Classical.choice, Quot.sound}` (specifically `instNeZeroComp`, `rectShift`, `instNeZeroSnoc`, `spatialShift` use `{propext, Quot.sound}` and the remaining 113 use `{propext, Classical.choice, Quot.sound}`). Because Lean's `#print axioms` is transitive, this also certifies that zero imported dependencies (`StatementsV3`, `YMCentre.Toy2D.CharComplete`, `openSU2CharacterStatements`, `YMCentre.IR.CoupledPurityDoubling4D`) introduce `sorryAx` or custom axioms.
- **Canon integrity:** `git -C /Volumes/data/Projects/ym-2026-11 status --short lean/src/` is empty (`0` canon modifications).

### 1.2 `replay.sh`, Chronology, and Provenance Audit
- **Chronology:** File mtimes confirm every `.lean` module (latest: `WilsonPeriodicCov4D.lean` at `2026-12-14 14:31:47`) and `replay.sh` (`14:34:10`) precede `replay.txt` (`14:36:26`). `README.md` (`14:36:56`) matches `replay.txt` line counts (`1,959` total, max `232`), `with_axioms=117, total_checked=117`, and `5` concrete non-vacuity `example`s.
- **Container isolation & flags (`replay.sh:5,57,121`):** Pinned Docker image digest `sha256:ebb4093836057053d02fb8d1ed29bb05ffbba56470b2adf7bb9b4468922c6871` (`Lean 4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `--pull never --network none`, strict flags `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, `0`-byte elab check (`replay.sh:64–68`), `leanchecker -v` on all 10 modules (`:69–75`) and `AuditRectWilsonSpectral` (`:94–100`), and line-unwrapping axiom whitelist check (`:87–93`). No hardcoded machine-local absolute paths leak into `replay.sh`.
- **Precompiled sibling `.olean` dependency (`replay.sh:6,48,115–116`):** `replay.sh` bundles precompiled `YMCentre/IR/CoupledPurityDoubling4D.olean` from `$YM/scratch/antigravity/coupled-purity-doubling-4d-lean-2026-12-08/runs/20261209T031303Z/01-author/out/obj/` rather than compiling `CoupledPurityDoubling4D.lean` from source or asserting its digest in `replay.sh`.
  - *Independent verification:* The referee directly hashed that `.olean` on disk (`38c4410d6a7bf40dbba71db3fa6cfe1db1346bc3c273f0a9c70dc72e3a36ba55`) and confirmed an exact match with `AUTHOR_BUILD.md` of the verified standalone Module 99 build, and read `CoupledPurityDoubling4D.lean` directly to confirm zero drift.
- **Stale `SHA256SUMS` (Pre-Handoff Action Required):** Running `shasum -a 256 -c SHA256SUMS` currently fails on **8/13** entries (`README.md`, `replay.sh`, `CyclicSliceIntegrals.lean`, `KernelMercer.lean`, `PeriodicSliceBridge.lean`, `RectangularWilsonBase.lean`, `WilsonPeriodicCov4D.lean`, `WilsonSpectralCapstone4D.lean`) because `SHA256SUMS` has timestamp `2026-12-13 14:54:48` (pre-Dec 14 fixes and replay) and omits `replay.txt` (and `REVIEW.md`).
- **Stale auxiliary files (Minor):** `CHECKPOINT.md` (`2026-12-13 14:55:02`) is a leftover pre-replay pause note reporting obsolete line counts and `4/10 PASS`, and empty directories `dev_l0_out/`, `dev_l0l1_out/` remain in the packet root.

---

## Lens 2: Exact Mathematical & Object Fidelity

### 2.1 Exact Fidelity to `StatementsV3.wilsonPartitionFunction 2 M β`
Cross-checked directly against `Statements.lean:227–290` and `YMCentre/Compactified/Basic.lean:27`:
- `RectSite (fun _ => M)` (`RectangularWilsonBase.lean:38`) is definitionally `Fin 4 → ZMod M = StatementsV3.LatticeSite M`; `RectConfig (fun _ => M)` (`:39`) is definitionally `StatementsV3.LatticeConfig 2 M`.
- `rectShift` (`:41`) matches `StatementsV3.latticeShift` (`x + Pi.single μ 1`) on `L = fun _ => M` (`hshift` in `rectWilsonZ_diag:49–52`).
- `rectPlaq` (`:42`) matches `StatementsV3.plaquetteHolonomy` (`U x μ * U (shift x μ) ν * (U (shift x ν) μ)⁻¹ * (U x ν)⁻¹`) verbatim.
- `rectLocalDensity` (`:43`) sums `1 - halfReTr (rectPlaq U y μ ν)` over `0 ≤ μ < ν < 4`. Since `halfReTr U = (Matrix.trace U).re / 2` (`Compactified/Basic.lean:27`), this matches `StatementsV3.localWilsonDensity 2 M` (`Statements.lean:264–266`) with exact sign, factor `1/2`, and orientation.
- `rectWilsonAction` (`:44`), `rectHaar` (`:45`, product of normalized probability `sunHaar 2`), and `rectWilsonZ` (`:47`, `∫ exp(-rectWilsonAction β L U) ∂(rectHaar L)`) match `wilsonAction`, `latticeHaar`, and `wilsonPartitionFunction` identically.
- `rectWilsonZ_diag` (`RectangularWilsonBase.lean:48–53`) and `wilsonCoupledBox4D_diag` (`WilsonSpectralCapstone4D.lean:145–147`) prove exact equality `(wilsonCoupledBox4D β hβ).Z (fun _ => M) = StatementsV3.wilsonPartitionFunction 2 M β` for all `β ≥ 0` and `M ≥ 2`, with **zero** rescaling, sign flip, or normalization drift.
- `rectWilsonZ_zero` (`:54`) and `wilsonCoupledBox4D_zero` (`WilsonSpectralCapstone4D.lean:149–150`) confirm exact `β = 0` normalization `= 1`.
- `rectWilsonZ_perm` (`RectangularWilsonBase.lean:63–76`) proves exact $S_4$ axis permutation invariance `rectWilsonZ β (L ∘ σ) = rectWilsonZ β L` for all `σ : Equiv.Perm (Fin 4)` and `∀ μ, NeZero (L μ)`, properly accounting for plaquette orientation reversal (`rectPlaq U y b a = (rectPlaq U y a b)⁻¹` and `halfReTr_inv`) via `sum_lt_perm` (`:23–35`) and measure-preserving link/site reindexing.
- Note on degenerate `L μ = 0` fallback in `wilsonCoupledBox4D` (`WilsonSpectralCapstone4D.lean:127`): the `else 1` branch is unreachable for any `CoupledBoxData 3` field (`symm` and `spec` quantify only over `∀ i, 2 ≤ L i` and `2 ≤ n`), and `wilsonCoupledBox4D_Z` (`:141–143`) confirms exact agreement with `rectWilsonZ β L` for all `∀ μ, NeZero (L μ)`.

### 2.2 `SU2ConvSqrt`: Exact Character-Expansion Convolution Square Root (`β ≥ 0`)
Cross-checked against `YMCentre/Toy2D/HaarJunction.lean:35`, `CharExpansion.lean:107–119`, `CharComplete.lean:61–178`, `Unconditional.lean:26–27`:
- `normPlaqWeight β U = Real.exp (-β * (1 - halfReTr U)) = Real.exp (-β) * plaqWeight β U` (`SU2ConvSqrt.lean:19–22`) matches the normalized Wilson Boltzmann plaquette weight identically (`normPlaqWeight 0 U = 1`).
- `chiK_conv` (`:31–56`) proves exact convolution orthogonality `∫ z, chiK k (x * z⁻¹) * chiK l (y * z⁻¹) ∂(sunHaar 2) = if k = l then chiK k (x * y⁻¹) / (k + 1) else 0` via right-invariance, conjugation averaging, `openSU2CharacterStatements.schur_junction`, and `char_orthonormal`.
- `sqrtCoeff β k = (k + 1) * Real.sqrt (Zβ β * cHat β k)` (`:59`) satisfies `sqrtCoeff β k ^ 2 / (k + 1) = (k + 1) * Zβ β * cHat β k = aW β k` (`:164–170`, matching `CharExpansion.aW_eq`), and `summable_sqrtCoeff` (`:67–93`) establishes uniform absolute convergence against `3^k` via `cHat_le_factorial` (`≤ (β/2)^k / (k+1)!`) and `k + 1 ≤ 2^k`.
- `convSqrt β` (`:96–97`) handles `β = 0` (`= 1`, matching the continuous `β → 0⁺` limit) and `β > 0` (`exp(-β/2) * ∑' k, sqrtCoeff β k * chiK k U`), proving continuity (`continuous_convSqrt`, `:104–110`), conjugation invariance (`convSqrt_conj`, `:112–113`), and exact convolution factorization `convSqrt_conv` (`:122–172`) for all `β ≥ 0` via `hasSum_plaqWeight`.

### 2.3 `CompactIntegralKernel` & `CompactPSDTrace`: Exact Multiplicity-Preserving Spectrum & Trace Identity
- `psdOp μ r = T_r ∘ T_r*` (`CompactIntegralKernel.lean:173`) is proved equal to `integralKernelCLM μ (kernelGram μ r)` (`:177`), symmetric (`:195`), positive semidefinite (`:196`), and compact via Stone–Weierstrass finite-rank approximation (`:130–143, 197`).
- `psdOp_bessel_eigenvalue_sum_le` (`:199–218`) proves the exact Hilbert–Schmidt Bessel trace upper bound `∑ i, lam i ≤ ∫∫ r(x, z)^2 ∂μ ∂μ` for every finite orthonormal eigenfamily.
- `EigIdx μ r = Σ c : PosEigVal μ r, Fin (Module.finrank ℝ (Module.End.eigenspace (psdOp μ r).toLinearMap c.1))` (`CompactPSDTrace.lean:92`) indexes each positive eigenvalue `c` with its **exact geometric (and algebraic, by symmetry) multiplicity** `finrank`, using `ContinuousLinearMap.finite_dimensional_eigenspace` and `stdOrthonormalBasis` (`:93–95`).
- `GreedyEnum` (`:15–61`) enumerates `EigIdx` in exact antitone order (padding with `0` if finite-rank), proving injectivity (`:30`), surjectivity onto all positive-eigenvalue basis elements (`:31–39`), non-negativity (`:40`), antitone ordering (`:41–46`), `lam0_pos` from `0 < ∫∫ kernelGram` (`:47, 107–118`), and `Summable lam` (`:48–60`).
- **Zero spectral gap presupposed:** If the top eigenvalue has multiplicity `m ≥ 2`, `greedyPick` emits it `m` times (`lam 0 = lam 1 = ... = lam (m - 1)`). Only `0 < lam 0` is used, derived unconditionally for 4D Wilson from `integral_kernelGram_wilsonSqrtKernel_pos` (`RectangularWilsonBase.lean:154–162`).
- `span_rawVec_orth_eq_ker` (`CompactPSDTrace.lean:150–168`) and `kernel_parseval_inner` (`:170–192`) establish complete Parseval on `(ker (psdOp μ r))ᗮ`, and `iteratedKernelTrace_eq_Z` (`:198–228`) proves `iteratedKernelTrace μ (kernelGram μ r) n = (specOfKernel μ r hpos).Z n` for all `n ≥ 2` using `IsOpenPosMeasure` (`ContinuousMap.toLp_inj`) and dominated/monotone termwise integration (`integral_tsum_of_summable_integral_norm`).
- In `RectangularWilsonBase.lean:113–148` (`kernelGram_wilsonSqrtKernel`), the 4D Wilson transfer kernel `wilsonTransferKernel β Lsp` is rigorously proved equal to `kernelGram (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp)` via exact group conjugation on `SU(2)`, `convSqrt_conv`, and right-invariance of `gaugeHaar Lsp`. Combined with `rectWilsonZ_eq_cyclic_trace` (`:228–230`) and `cyclic_trace_eq_iteratedKernelTrace` (`WilsonSpectralCapstone4D.lean:91–122`), `wilsonCoupledBox4D` (`:126–139`) genuinely instantiates `CoupledBoxData 3` on the exact 4D `SU(2)` Wilson model for all `β ≥ 0`.

### 2.4 Periodic Two-Slice Covariance Bridge (`PeriodicArcsCore`, `KernelMercer`, `CyclicSliceIntegrals`, `PeriodicSliceBridge`, `WilsonPeriodicCov4D`)
- **`PosSpectrum.periodic_cov_mixed_le` (`PeriodicArcsCore.lean:41–162`):** Splits the exact double spectral sum into four blocks:
  - `(0, 0)` centering defect: `≤ ((1 - s.purity N) / s.purity N) * (LF * LG)` via centering + Cauchy–Schwarz + `purity_le_vacWeight` (`:74–94`);
  - `(0, j+1)` return arc and `(i+1, 0)` forward arc: `≤ (r^(N-t) + r^t) * (LF * LG)` via shared row-0 Cauchy–Schwarz (`:96–123`);
  - `(i+1, j+1)` excited-to-excited thermal block: `≤ (1 - s.purity N) * (MF * MG)` with sharp constant `1` via weighted AM-GM (`t/N + (N-t)/N = 1`), quadratic Young inequality, finite rectangular `Finset.sum_comm`, and passage to the limit (`:125–160`), cleanly handling `MF = 0` / `MG = 0`.
- **`KernelMercer.lean` (`:49–167`):** `kernelGram_hasSum` proves pointwise Mercer expansion `K(x, y) = ∑' i, lam_i * eigFun_i(x) * eigFun_i(y)` for every `(x, y)` **without Dini's theorem**, by constructing the orthonormal right-singular Hilbert basis `w_i = (√lam_i)⁻¹ R* e_i` of `(ker R)ᗮ` and applying Parseval to `r(x, ·), r(y, ·) ∈ (ker R)ᗮ`. `kernelPow_hasSum` (`:134–163`) extends pointwise Mercer to all powers `K^{(m+1)}` (`m ≥ 0`).
- **`CyclicSliceIntegrals.lean` (`:19–160`):** `cyclic_oneSlice_integral` (`n ≥ 2`) and `cyclic_twoSlice_integral` (`1 ≤ t < n`, verified including boundary cases `t = 1` and `t = n - 1`) reduce periodic slice path integrals to exact iterated-kernel integrals.
- **`PeriodicSliceBridge.lean` (`:24–218`):** Expands 1-slice and 2-slice kernel integrals into exact spectral sums via `kernelPow_eq_tsum` and `integral_tsum_of_summable_integral_norm`, bounds row `ℓ²` norms of `matEntry` via Bessel's inequality (`matEntry_bessel`, `:143–168`) giving `MF = ‖fc‖`, `MG = ‖gc‖` and `LF = √varF`, `LG = √varG` (with `0 ≤ varF, varG` explicitly proved at `:203–204` so `Real.sqrt` never receives a negative argument), and applies `PosSpectrum.periodic_cov_mixed_le`.
- **`WilsonPeriodicCov4D.lean` (`:20–81`):** Instantiates `periodic_kernel_cov_le` directly on the actual 4D rectangular `SU(2)` Wilson Gibbs measure (`rectHaar (Fin.snoc Lsp N)`, `exp(-rectWilsonAction β (Fin.snoc Lsp N) U) / rectWilsonZ`) for all `β ≥ 0`, `∀ i, NeZero (Lsp i)`, `N ≥ 2`, `1 ≤ t < N`, and all continuous spatial-slice observables `f, g : C(SliceConfig Lsp, ℝ)`. Note that the spectrum `s` in `wilson_periodic_twoSlice_cov_le:37` is literally the same `specOfKernel` used in `wilsonCoupledBox4D.spec` (`WilsonSpectralCapstone4D.lean:134`).

### 2.5 Formal $2 \times 2$ Counterexample (`PeriodicArcsCore.lean:164–210`)
- Verified algebraically and structurally: for every `0 < r < 1`, `N ≥ 2`, `1 ≤ t < N`, `0 < ε < 1`, `T = Q * diag(1, r) * Q^T` with `u = ε r^N / (4 (1 + r^N)) ∈ (0, 1/4)`, `c = √(1-u) > 0`, `s = √u > 0`:
  - `T.PosSemidef` (`:187–188`),
  - strictly positive entries `∀ a b : Fin 2, 0 < T a b` (`T 0 1 = T 1 0 = c s (1 - r) > 0`, `:189`),
  - exact trace `∀ k, (T ^ k).trace = 1 + r ^ k` (`:190`),
  - explicit orthonormal eigenbasis `v₀ = ![c, s]`, `v₁ = ![-s, c]` with eigenvalues `1, r` (`:191–196`),
  - genuine diagonal multiplication observable `F = Matrix.diagonal ![0, 1]` (`:197`),
  - exact identity `matVar T F N - matCov T F N t = u (1 - u) (1 - r^t) (1 - r^(N-t)) / Z` (`:204`), yielding `0 < matVar T F N` and `(1 - ε) * matVar T F N < matCov T F N t` (`:203–210`).
- Completely sound and non-vacuous; rigorously proves the finite-`N` thermal `L∞` remainder cannot be replaced by pure centered `L²(μ)` variance decay.

### 2.6 Two-Copy `sech` Splice / Excision Lemmas (`PeriodicArcsCore.lean:212–228`)
- `one_sub_inv_cosh_le_half_sq`: proves `0 ≤ 1 - (Real.cosh d)⁻¹ ≤ d ^ 2 / 2` for all `d : ℝ` via `1 ≤ cosh d ≤ exp(d^2 / 2)` and `1 - d^2/2 ≤ exp(-d^2/2)`. Sharp and exact.
- `purity_splice_excision` and `purity_splice_no_excision`: sound, non-vacuous measure-theoretic inequalities for any probability measure `ν`, measurable `D` with `D^2 ∈ L¹(ν)`, and measurable `Zbad`. (As an abstract probability tool, they are not yet specialized to a concrete 4D Wilson two-copy splice density `D(U, V)`, which is consistent with Regime II being open.)

### 2.7 Conditional Physical Rate & Strong-Coupling Non-Vacuity Witness (`WilsonSpectralCapstone4D.lean:155–231`)
- `wilson_conditional_physical_rate` (`:155–168`): cleanly composes `(wilsonCoupledBox4D β hβ).uniform_gap_4D` with `80 * u₀ ≤ θ < 1` and `a * L₀ ≤ C_phys`. The guard `0 < s.lam 1` is mathematically necessary in Mathlib (since `Real.log 0 = 0` for rank-1 spectra where the physical mass gap is `+∞`), while `s.lam 1 < s.lam 0` holds unconditionally.
- `wilson_strong_coupling_purity_and_gap` (`:207–231`): verified arithmetic: on `(4, 4, 4, 4)` there are `4^4 = 256` sites `× 6` plaquettes `× 2` max action density `= 3072`, so `0 ≤ rectWilsonAction ≤ 3072 β`; for `0 ≤ β ≤ 1 / 310000`, `3072 β ≤ 3072 / 310000 < 1 / 100`, giving `1 - 1/100 ≤ exp(-3072 β) ≤ Z(4,4,4,4)` and `Z(4,4,4,2) ≤ 1`, hence `purityLast (4,4,4) 2 ≥ 1 - 1/100`. Applying `uniform_gap_4D` with `L₀ = 2`, `u₀ = 1/100 < 1/80` yields `s.lam 1 / s.lam 0 ≤ (4/5)^(1/2)` and `s.lam 1 < s.lam 0` uniformly for all `L i ≥ 4`. Non-vacuously instantiated at `β = 1 / 400000 > 0` in `AuditRectWilsonSpectral.lean:150–155`.

---

## Lens 3: Scientific Scope Honesty, Clay Boundaries & Gate K1

All four honesty requirements are **explicitly and accurately satisfied** both in `README.md` and in module docstrings:
1. **`clay_complete = false` (`0/6` Clay seams closed):** Explicitly stated in `README.md:5`, `PeriodicArcsCore.lean:2`, `WilsonSpectralCapstone4D.lean:8,153`, `PeriodicSliceBridge.lean:10`, and `WilsonPeriodicCov4D.lean:9`.
2. **First missing physical estimate (Regime II, OPEN):** Explicitly identified in `README.md:29` and `WilsonSpectralCapstone4D.lean:10–11,153–154` as proving a one-box purity defect bound `u₀(β_k) < 1/80` along a continuum refinement sequence `(β_k, a_k)` with `a_k L₀(β_k) ≤ C_phys`.
3. **Gate K1 explicitly flagged:** `README.md:30` and `WilsonSpectralCapstone4D.lean:12–13,170,205–206` explicitly warn that `wilson_strong_coupling_purity_and_gap` (`0 ≤ β ≤ 1 / 310000 ≪ 1.01`) relies solely on `0 ≤ 1 - halfReTr ≤ 2`, therefore also holds for 4D compact `U(1)`, and certifies formal-chain non-vacuity rather than Regime II non-Abelian confinement.
4. **Finite-`N` `L∞` remainder honestly separated from centered `L²(μ)` variance:** Explicitly separated in `README.md:17–18,31`, `PeriodicSliceBridge.lean:8–10`, `WilsonPeriodicCov4D.lean:7–8`, and the theorem statement of `wilson_periodic_twoSlice_cov_le:38–41`, backed by `periodic_l2_counterexample`.

---

## Explicit Blockers & Minor Notes

### Formal / Mathematical Blockers
- **None.** All 10 source modules and `AuditRectWilsonSpectral.lean` pass formal logic, kernel-check, axiom, mathematical fidelity, and scientific honesty scrutiny cleanly.

### Required Pre-Handoff Packaging Action
1. **Regenerate `SHA256SUMS`:** Currently stale from `2026-12-13 14:54:48` (`8/13` checksums fail `shasum -a 256 -c SHA256SUMS`, and `replay.txt` / `REVIEW.md` are omitted). After saving `REVIEW.md`, regenerate `SHA256SUMS` covering `README.md`, `REVIEW.md`, `replay.sh`, `replay.txt`, `audit/AuditRectWilsonSpectral.lean`, and all 10 `candidate/YMCentre/Spectral/*.lean` files, and verify `shasum -a 256 -c SHA256SUMS` exits `0`.

### Minor Non-Blocking Notes
1. **Stale `CHECKPOINT.md` & empty scratch dirs:** `CHECKPOINT.md` (`2026-12-13 14:55:02`) still records the paused `4/10` state and outdated line counts, and empty directories `dev_l0_out/`, `dev_l0l1_out/` remain in the packet root. Consider removing or clearly archiving them before handoff.
2. **`PeriodicArcsCore.lean` missing in-file `set_option`:** Unlike the other 9 modules and `AuditRectWilsonSpectral.lean`, `PeriodicArcsCore.lean` lacks in-file `set_option autoImplicit false` / `set_option relaxedAutoImplicit false` (already enforced globally by `replay.sh:57`, so non-blocking; if added later, re-run `replay.sh`).
3. **`replay.sh` external `.olean` pinning & static check breadth:** `replay.sh:6,115–116` bundles precompiled `M99_OBJ/YMCentre/IR/CoupledPurityDoubling4D.olean` without checking its SHA-256 (`38c4410d6a7bf40dbba71db3fa6cfe1db1346bc3c273f0a9c70dc72e3a36ba55`, independently verified against Module 99's `AUTHOR_BUILD.md`), and its static grep (`replay.sh:31,36`) does not scan for `set_option ... false`, `implemented_by`, `extern`, or `partial` (independently verified `0` occurrences here).
4. **Non-vacuity `example` breadth in `AuditRectWilsonSpectral.lean`:** 5 headline theorems are concretely instantiated as typed `example`s; `wilson_conditional_physical_rate` and `purity_splice_excision`/`purity_splice_no_excision` have `#print axioms` checks without dedicated `example`s (all verified non-vacuous by direct inspection).
