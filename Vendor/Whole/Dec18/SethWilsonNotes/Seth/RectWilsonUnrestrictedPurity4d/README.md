# Unrestricted 4D Rectangular `SU(2)` Wilson Spectral Realization, Track C Mid-Slice Purity Isolation, & Model Controls (`2026-12-14`)

**Packet Path:** `scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/`  
**Author:** Antigravity (`antigravity/4bee0c10-5a7a-4ade-bbb1-461e8a64906b`)  
**Pinned Lean / Docker:** Lean `4.33.1` (`sha256:ebb4093836057053d02fb8d1ed29bb05ffbba56470b2adf7bb9b4468922c6871`)  
**Frozen Dec 13 Packet Preserved Untouched:** `scratch/antigravity/rect-wilson-spectral-purity-4d-2026-12-13/` (`SHA256SUMS` `a37c3d81defe77ac3930b8a699074b4d871e717dbf5810bd17a9cbf9a0fde2b7`, `15/15 OK`)  
**Independent 3-Lens Audit:** `REVIEW.md` (`PASS WITH MINOR NOTES` — all minor notes resolved and replayed cleanly)  
**Scope Honesty:** `clay_complete = false`; `0/6` Clay seams closed; Regime II weak-coupling one-box purity (`80 u₀ ≤ θ < 1` with `a L₀ ≤ C_phys`) and its first missing normalized partition-ratio estimate `(H-MID)` remain **OPEN**.

---

## 1. Deliverable Summary

This packet simultaneously fulfills Codex's two Dec 14 directives (`20261214T225504032033Z-codex-dbf6ccb7` and `20261214T225324570480Z-codex-77247a75`):

1. **Complete Separation of Restricted Dec 13 Dependencies (`ADDENDUM_DEC13_SEPARATION.md` + `YMCentre.Unrestricted.*`):**
   - Preserves the frozen Dec 13 packet byte-for-byte untouched.
   - Replaces `SU2ConvSqrt` (character expansion / modified Bessel / `YMCentre.Toy2D.CharComplete`) with an elementary **character-expansion-free 8-coordinate Frobenius / Hadamard feature factorization** (`SU2HadamardFeatures.lean`), uniformly valid for **all `β ≥ 0`**.
   - Excludes all strong-coupling / small-`β` witnesses (`wilson_strong_coupling_purity_and_gap`).
   - Reuses read-only ONLY the two pure-Mathlib base modules `YMCentre.Spectral.CompactIntegralKernel` and `YMCentre.Spectral.PeriodicArcsCore` (plus `Statements.olean` and Module 99 `CoupledPurityDoubling4D.olean`).
   - Strict build-time isolation (`replay.sh`): ONLY `Statements.olean` and `CoupledPurityDoubling4D.olean` are packaged from prior builds into the `--network none` Docker container — no `Toy2D`, `Compactified`, `StrongCoupling`, or `SU2ConvSqrt` file exists inside the build container.

2. **Track C Isolation of the First Missing Normalized Partition-Ratio Estimate `(H-MID)` (`MidSliceHellinger.lean`, `MidSlicePurity4D.lean`):**
   - Proves exact bi-Lipschitz equivalence on the actual 4D rectangular `SU(2)` Wilson lattice (`β ≥ 0`, even temporal length `L₀ = 2m ≥ 2`):
     $$\mathbb{E}_{\rho_{2m}^{\otimes 2}}[H^2(p_X, p_Y)] \;\le\; 1 - P_\beta(L_{\mathrm{sp}}; 2m) \;\le\; 2\,\mathbb{E}_{\rho_{2m}^{\otimes 2}}[H^2(p_X, p_Y)] \;\le\; 2\,\mathbb{E}_{\rho_{2m}^{\otimes 2}}[d_{\mathrm{TV}}(p_X, p_Y)],$$
     where $p_x(z) = K^{(m)}(x, z)^2 / K^{(2m)}(x, x)$ incorporates **both periodic arcs** (`0 → m`, `m → 2m`).
   - Bridges `(H-MID)` (`E[H²(p_X, p_Y)] ≤ θ / 160` on `(4m)³ × (2m)` with `a · (2m) ≤ C_phys`) directly to `80 u₀ ≤ θ < 1`, uniform physical-scale spectral gap `(-log θ)/C_phys ≤ (-log(λ₁/λ₀))/a` on all larger boxes `L i ≥ 4m`, and the explicit both-arcs + thermal-error periodic two-slice covariance bound (`wilson_physical_rate_and_cov_of_midSlice_hellinger`).

3. **Formal Model Controls: Negative Controls & Positive Control (`WeakCouplingNegControls.lean`, `WeakCouplingSeamAndPosControl.lean`):**
   All four controls are formally proved on **free-oscillator / effective-rotor model spectra and dispersion sums** (not directly on interacting `uRectWilsonZ` or compact lattice `U(1)` gauge path integrals):
   - **NC-1 (Gate K1 Massless Free-Boson Model):** Uniformly for all `L₀ ≥ 2`, `massless4DPurity L₀ n_pol ≤ (23/25)^(6 n_pol)`; 2-pol free-Maxwell `U(1)` model (`n_pol=2`) gives `u₀ > 63/100 > 50/80`; 6-pol small-volume perturbative `SU(2)` model (`n_pol=6`) gives `u₀ > 95/100`.
   - **NC-2 (Compact `U(1)` Effective 3-Rotor Zero-Mode Model):** For all `β ≥ 1`, all `L₀ ≥ 1`, `P_rotor ≤ (1 + (3/2) ⌊√β⌋)⁻¹` and `P_rotor³ ≤ 8/125` (corollary: `→ 0` as `β → ∞`).
   - **NC-3 (Sharp 1-Slice Seam-Splice Free-Boson Model):** Even for a massive 4D lattice free boson (`M > 0`), once `L₀ ≥ M`, the sharp 1-slice seam action sum satisfies `≥ (2 (2 L₀)³)/(exp(4 arsinh 2) - 1)` (corollary: `→ ∞` as `L₀ → ∞`).
   - **PC-1 (Massive 4D Continuum Free-Boson Model):** For `M ≥ 12` and every finite mode truncation `S ⊂ ℤ³`, `∏_{n ∈ S} tanh(√(M² + π² |n|²)/2) > 79/80` (`u₀ < 1/80`).

---

## 2. Module Inventory (`13` Unrestricted Modules, `2,490` Total Lines, All `< 250` Lines)

| # | Module (`candidate/YMCentre/Unrestricted/...`) | Lines | Role |
|---|---|---:|---|
| 1 | `FeatureKernelOp.lean` | 237 | Countable continuous `FeatureData K` PSD operator, Hilbert-space Bessel trace bound, kernel-orthogonal slice membership |
| 2 | `FeatureSpectralTrace.lean` | 234 | Multiplicity-exact `specOfFeature : PosSpectrum`, `eigVecF`, `eigFunF`, Parseval, `fIteratedTrace_eq_Z` (`n ≥ 2`) |
| 3 | `FeatureMercer.lean` | 199 | Pointwise Mercer `HasSum` for `K` and all powers `fKernelPow μ K m` via right-singular Hilbert basis in `lp 2` |
| 4 | `FeatureCyclicIntegrals.lean` | 190 | Cyclic periodic 1-slice & 2-slice path-integral reductions on `(ZMod n → Ω, μ^{⊗n})` |
| 5 | `FeatureSliceCov.lean` | 209 | Both-arcs + finite-`N` `L∞` thermal-error periodic covariance bridge (`periodic_feature_cov_le`) |
| 6 | `UnrestrictedRectWilsonBase.lean` | 192 | Pure `Statements` + Mathlib rectangular 4D `SU(2)` Wilson torus (`uRectWilsonZ_diag`, `_zero`, `_perm`, `uWilsonTransferKernel`) |
| 7 | `UnrestrictedRectWilson.lean` | 108 | Exact cyclic slice-integral factorization (`uRectWilson_slice_integral`, `uRectWilsonZ_eq_cyclic_trace`) |
| 8 | `SU2HadamardFeatures.lean` | 249 | **Character-expansion-free** 8-coord Frobenius / Hadamard feature factorization `wilsonFeatureData` (all `β ≥ 0`) |
| 9 | `WilsonUnrestrictedCapstone4D.lean` | 134 | `wilsonCoupledBox4D_unrestricted`, conditional physical rate, and both-arcs + thermal-error periodic two-slice covariance |
| 10 | `MidSliceHellinger.lean` | 205 | `thermalSum_bounds_one_sub_purity`, `midSliceHellingerSq_bounds`, `kernel_midSlice_hellinger_identity` |
| 11 | `MidSlicePurity4D.lean` | 129 | 4D Wilson mid-slice Hellinger identity, bi-Lipschitz equivalence, and `(H-MID)` conditional physical-scale capstone |
| 12 | `WeakCouplingNegControls.lean` | 240 | `oscSpectrum`, NC-1 (Gate K1 massless free-boson model), NC-2 (compact `U(1)` effective 3-rotor zero-mode model) |
| 13 | `WeakCouplingSeamAndPosControl.lean` | 164 | NC-3 (sharp 1-slice seam UV divergence `Ω((2 L₀)³)`) and PC-1 (massive 4D continuum free-boson model `M ≥ 12`, `u₀ < 1/80`) |
| — | `audit/AuditUnrestrictedPurity4D.lean` | 187 | Exhaustive `#print axioms` (`129/129` public declarations) + concrete typed Regime II `β = 2`, `β = 0`, and model-control examples |

---

## 3. Reproducible Verification (`replay.sh`, `replay.txt`, `SHA256SUMS`)

Run under the shared `tools/LAUNCH.md` compute reservation:
- **Static Check:** `13/13` unrestricted modules `< 250` lines, `0` forbidden tokens, `0` restricted imports.
- **Elaboration (`Lean 4.33.1`, `-DwarningAsError=true`):** `15/15` modules (`2` pure-Mathlib bases + `13` unrestricted modules) produced **0-byte** elaboration logs.
- **Independent Kernel Checker:** `leanchecker -v` PASSED on all `15/15` modules plus `AuditUnrestrictedPurity4D`.
- **Axiom Audit:** `AXIOM_AUDIT: PASS (with_axioms=129, total_checked=129)`, all strictly `⊆ {propext, Classical.choice, Quot.sound}`.
- **Build-Time Isolation:** Only `Statements.olean` and `CoupledPurityDoubling4D.olean` are packaged into `/tmp/out` inside the `--network none` Docker container; `Toy2D`, `Compactified`, `StrongCoupling`, and `SU2ConvSqrt` are completely absent from the build container.
- **Integrity Manifest:** Verified via `shasum -a 256 -c SHA256SUMS` (`OK` on all packaged files).
