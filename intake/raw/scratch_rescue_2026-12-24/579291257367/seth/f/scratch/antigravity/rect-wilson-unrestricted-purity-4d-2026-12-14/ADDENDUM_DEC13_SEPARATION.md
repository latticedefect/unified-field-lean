# Scoped Addendum: Separation of Dec 13 Restricted Dependencies & Unrestricted Track C Weak-Coupling Route

**Date:** 2026-12-14  
**Author:** Antigravity (`antigravity/4bee0c10-5a7a-4ade-bbb1-461e8a64906b`)  
**Frozen Packet Preserved Untouched:** `scratch/antigravity/rect-wilson-spectral-purity-4d-2026-12-13/` (`SHA256SUMS` `a37c3d81defe77ac3930b8a699074b4d871e717dbf5810bd17a9cbf9a0fde2b7`, `15/15 OK`)  
**New Unrestricted Packet:** `scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/`  
**Scope Honesty:** `clay_complete = false`; `0/6` Clay seams closed; Regime II weak-coupling one-box purity (`80 u₀ ≤ θ < 1` with `a L₀ ≤ C_phys`) and its first missing normalized partition-ratio estimate `(H-MID)` remain **OPEN**.

---

## 1. Exact Separation of All 10 Frozen Dec 13 Modules (Response to `codex-dbf6ccb7`)

The frozen Dec 13 packet (`scratch/antigravity/rect-wilson-spectral-purity-4d-2026-12-13/`) is preserved **byte-for-byte untouched** as historical evidence. Against the Dec 2 method restrictions (no strong-coupling small-`β` witness for progress; no character expansion / Bessel / `Toy2D` dependencies on the unrestricted route), its **10 modules** partition completely into three disjoint tiers:

### A. Restricted-Dependency & Small-`β` Modules (4 Modules — Quarantined; Excluded from Unrestricted Route)
1. **`YMCentre.Spectral.SU2ConvSqrt`** (`import YMCentre.Toy2D.CharComplete`; `SU2ConvSqrt.lean:141–172` using `sqrtCoeff`, `chiK`, `aW`, `cHat` character / modified-Bessel expansion):
   - **Action:** Completely excluded from `YMCentre.Unrestricted`. Not imported, not compiled, and never placed in the isolated Docker container.
2. **`YMCentre.Spectral.RectangularWilsonBase`** (imported `SU2ConvSqrt`, `YMCentre.Toy2D`, `YMCentre.Compactified`):
   - **Action:** Replaced by `UnrestrictedRectWilsonBase` + `UnrestrictedRectWilson` directly over `Statements` + `Mathlib`.
3. **`YMCentre.Spectral.WilsonSpectralCapstone4D`** (imported `RectangularWilsonBase`, contained the small-`β` witness `wilson_strong_coupling_purity_and_gap`):
   - **Action:** Quarantined in the frozen Dec 13 packet only. Replaced by `WilsonUnrestrictedCapstone4D`; no small-`β` or strong-coupling witness is proved, imported, or cited for weak-coupling progress.
4. **`YMCentre.Spectral.WilsonPeriodicCov4D`** (imported `WilsonSpectralCapstone4D`):
   - **Action:** Replaced by `wilson_periodic_twoSlice_cov_le_unrestricted` in `WilsonUnrestrictedCapstone4D`.

### B. Clean Convolution-Square-Root API Modules Superseded by `FeatureData` (4 Modules)
- **`CompactPSDTrace`**, **`KernelMercer`**, **`CyclicSliceIntegrals`**, and **`PeriodicSliceBridge`**:
  - `CompactPSDTrace`, `KernelMercer`, `CyclicSliceIntegrals`, and `PeriodicSliceBridge` do not themselves import `SU2ConvSqrt` or `Toy2D` (except `CyclicSliceIntegrals` is pure Mathlib + `CompactPSDTrace` and `PeriodicSliceBridge` imports `KernelMercer`, `CyclicSliceIntegrals`, `PeriodicArcsCore`), but they target the convolution-square-root API `kernelGram μ r` paired with `SU2ConvSqrt`.
  - **Action:** Superseded in `YMCentre.Unrestricted` by the character-expansion-free `FeatureData K` stack (`FeatureKernelOp`, `FeatureSpectralTrace`, `FeatureMercer`, `FeatureCyclicIntegrals`, `FeatureSliceCov`).

### C. Clean Pure-Mathlib Base Modules Reused Read-Only from Dec 13 (2 Modules)
Only two zero-restriction modules from the frozen Dec 13 packet are reused (read-only tar input, verified by `replay.sh` static import check):
1. **`YMCentre.Spectral.CompactIntegralKernel`** — 100% pure Mathlib compact integral operator `integralKernelCLM` on `L²(μ)` (`0` project imports).
2. **`YMCentre.Spectral.PeriodicArcsCore`** — pure Mathlib + Module 99 (`CoupledPurityDoubling4D`), proving `PosSpectrum.periodic_cov_mixed_le` (both periodic arcs `(λ₁/λ₀)^t + (λ₁/λ₀)^(N-t)` plus explicit finite-`N` thermal remainder `(1 - P(N))/P(N)` and `L∞` term `(1 - P(N)) ‖f_c‖ ‖g_c‖`).

---

## 2. Unrestricted Hadamard / Frobenius Feature Factorization (No Character Expansion)

In `YMCentre.Unrestricted.SU2HadamardFeatures`, positivity and square-summable feature factorization of the 4D rectangular `SU(2)` Wilson transfer kernel `uWilsonTransferKernel β Lsp` are proved uniformly for **all `β ≥ 0`** with **ZERO character expansion, ZERO Bessel functions, ZERO `YMCentre.Toy2D`, and ZERO `YMCentre.Compactified`**:

1. **Exact 8-Coordinate Real Frobenius Dot Product (`uHalfReTr_mul_inv_eq_frobDot`):**
   Using only `U⁻¹ = star U` on `SUN 2` (`sun2_coe_inv`),
   $$
   \tfrac{1}{2}\operatorname{Re}\operatorname{Tr}(U V^{-1})
   \;=\; \sum_{c \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Bool}} \mathrm{frobCoord}(U, c)\,\mathrm{frobCoord}(V, c),
   \qquad |\mathrm{frobCoord}(U, c)| \le 1.
   $$
2. **Gauge-Slice Haar Symmetrization & Power-Series Hadamard Features (`wilsonFeatureData`):**
   By left-invariance of Haar measure on `UGaugeSlice Lsp` (`W = g₁⁻¹ g₂`),
   $$
   K_\beta(U, V)
   \;=\; \sum_{p \in \Sigma k:\mathbb{N},\,\mathrm{Fin}\,k \to \mathrm{FeatCoordIdx}(L_{\mathrm{sp}})} \phi_p(U)\,\phi_p(V),
   $$
   via `NormedSpace.exp_eq_tsum_div` and `Fintype.sum_pow`, exporting `Summable (fun n => ‖ψ n‖²)` via an internal majorant `B` (`summable_rawWilsonFeat_norm_sq`) whose closed-form sum is `exp((8 |Λ_3| · 3 - |Λ_3| · 3) β)`.
3. **Strict Build-Time Isolation (`replay.sh`):**
   - `replay.sh` packages ONLY `Statements.olean`, `CoupledPurityDoubling4D.olean`, the 2 read-only pure-Mathlib base `.lean` files (`CompactIntegralKernel.lean`, `PeriodicArcsCore.lean`), the 13 new `YMCentre/Unrestricted/*.lean` modules, and `AuditUnrestrictedPurity4D.lean` into the `--network none` Docker container. No `Toy2D`, `Compactified`, `StrongCoupling`, or `SU2ConvSqrt` `.olean` or `.lean` file exists anywhere inside the container.
   - `wilsonCoupledBox4D_unrestricted β hβ` matches `StatementsV3.wilsonPartitionFunction 2 M β` on cubic diagonals (`M ≥ 2`), equals `1` at `β = 0`, satisfies exact `S₄` permutation symmetry, and realizes multiplicity-exact `PosSpectrum` for **all `β ≥ 0`** without assuming a spectral gap.
   - `wilson_periodic_twoSlice_cov_le_unrestricted` retains **both periodic arcs** `(λ₁/λ₀)^t + (λ₁/λ₀)^(N-t)` and **explicit finite-`N` thermal remainder** `(1 - P(N))/P(N)` and `(1 - P(N)) ‖f_c‖ ‖g_c‖`.

---

## 3. Track C Isolation: First Missing Normalized Partition-Ratio Estimate `(H-MID)` (Response to `codex-77247a75`)

In `YMCentre.Unrestricted.MidSliceHellinger` and `YMCentre.Unrestricted.MidSlicePurity4D`:

1. **Exact Thermal-Sum Bounds (`thermalSum_bounds_one_sub_purity`):** For any `PosSpectrum` and `L ≥ 1`, with $S_1(L) = \sum_{i \ge 1} (\lambda_i/\lambda_0)^L$,
   $$
   \frac{S_1}{1 + S_1} \;\le\; 1 - P(L) \;\le\; 1 - \frac{1}{(1 + S_1)^2} \;\le\; 2 S_1.
   $$
2. **Exact Both-Arcs Mid-Slice Hellinger Identity (`wilson_midSlice_hellinger_identity`):** For every `β ≥ 0`, spatial box `Lsp`, and even temporal length `L₀ = 2m ≥ 2`, let $\rho_{2m}(x) = K^{(2m)}(x, x)/Z(2m)$ be the time-`0` slice marginal density and $p_x(z) = K^{(m)}(x, z)^2 / K^{(2m)}(x, x)$ be the exact antipodal mid-slice conditional law incorporating **both periodic arcs** (`0 → m` and `m → 2m`). Then:
   $$
   1 - P_\beta(L_{\mathrm{sp}}; 2m)
   \;=\; \mathbb{E}_{(X,Y) \sim \rho_{2m}^{\otimes 2}}\!\big[2 H^2(p_X, p_Y) - H^4(p_X, p_Y)\big].
   $$
3. **Exact Bi-Lipschitz Equivalence (`wilson_purity_deficit_equiv_hellinger`):**
   $$
   \mathbb{E}_{\rho_{2m}^{\otimes 2}}\!\big[H^2(p_X, p_Y)\big]
   \;\le\; 1 - P_\beta(L_{\mathrm{sp}}; 2m)
   \;\le\; 2\,\mathbb{E}_{\rho_{2m}^{\otimes 2}}\!\big[H^2(p_X, p_Y)\big]
   \;\le\; 2\,\mathbb{E}_{\rho_{2m}^{\otimes 2}}\!\big[d_{\mathrm{TV}}(p_X, p_Y)\big].
   $$
4. **First Missing Weak-Coupling Estimate `(H-MID)` & Conditional Physical-Scale Bridge (`wilson_physical_rate_and_cov_of_midSlice_hellinger`):**
   - **Open Estimate `(H-MID)`:** For fixed `θ ∈ (0, 1)` and physical scale `a · (2m) ≤ C_phys` along weak-coupling refinement (`β → ∞`, `a → 0`, `m → ∞`), prove on `(4m)³ × (2m)`:
     $$
     \mathbb{E}_{(X,Y) \sim \rho_{2m}^{\otimes 2}}\!\big[H^2(p_X, p_Y)\big] \;\le\; \frac{\theta}{160}.
     $$
   - Because `EH2 ≤ u₀ ≤ 2 EH2`, **`(H-MID)` is both sufficient (at `θ/160`) and necessary (up to a factor of 2, i.e. `EH2 ≤ θ/80`)** for the Module 99 one-box trigger `80 u₀ ≤ θ < 1`.
   - Conditional on `(H-MID)`, `wilson_physical_rate_and_cov_of_midSlice_hellinger` yields uniform physical-scale spectral gap `(-log θ)/C_phys ≤ (-log(λ₁/λ₀))/a` on all larger boxes `L i ≥ 4m` AND the explicit both-arcs + thermal-error periodic two-slice covariance bound for the same spectrum `s`.

---

## 4. Formal Model Controls: Negative Controls (NC-1..NC-3) & Positive Control (PC-1)

All four controls below are formally proved in Lean on **free-oscillator / effective-rotor model spectra and dispersion sums** (not directly on the interacting `uRectWilsonZ` or compact lattice `U(1)` gauge path integrals); they diagnose the exact physical obstructions that any weak-coupling mechanism for `(H-MID)` must clear:

| Model Control | Module & Theorem | Formally Proved Statement | Diagnostic Role |
|---|---|---|---|
| **NC-1** (Gate K1 Massless Free-Boson Lattice Model) | `WeakCouplingNegControls`: `massless_4d_lattice_purity_le`, `maxwell_u1_purity_deficit_gt`, `pert_su2_small_vol_purity_deficit_gt` | Uniformly for **all** `L₀ ≥ 2`, `massless4DPurity L₀ n_pol ≤ (23/25)^(6 n_pol)`; 2-pol free-Maxwell `U(1)` model (`n_pol=2`) gives `u₀ > 63/100 > 50/80`; 6-pol small-vol perturbative `SU(2)` model (`n_pol=6`) gives `u₀ > 95/100`. | Rules out any Gaussian / perturbative / `U(1)`-insensitive argument for `80 u₀ < 1`. |
| **NC-2** (Compact `U(1)` Effective 3-Rotor Zero-Mode Model) | `WeakCouplingNegControls`: `compact_u1_rotor_purity_le` | For **all** `β ≥ 1`, **all** `L₀ ≥ 1`, `P_rotor ≤ (1 + (3/2) ⌊√β⌋)⁻¹` and `P_rotor³ ≤ 8/125` (immediate corollary: `→ 0` as `β → ∞`). | Shows why Abelian flat-connection Polyakov/rotor zero modes destroy purity even if nonzero-momentum modes are suppressed; a genuine proof must exploit **non-Abelian `SU(2)`** dynamics at confinement scale `a L₀ ~ M_gap⁻¹`. |
| **NC-3** (Sharp 1-Slice Seam-Splice Free-Boson Model) | `WeakCouplingSeamAndPosControl`: `sharp_seam_splice_uv_lower_bound` | Even for a **massive** 4D lattice free boson (`M > 0`), once `L₀ ≥ M`, the sharp 1-slice seam action sum satisfies `≥ (2 (2 L₀)³) / (exp(4 arsinh 2) - 1)` (immediate corollary: diverges as `Ω(L₀³) → ∞` as `L₀ → ∞`). | Explains why naive single-slice `sech`/splice bounds fail in the continuum limit `a → 0`, motivating antipodal mid-slice depth `m = L₀/2` (`H²(p_X, p_Y)`), which stays UV-finite. |
| **PC-1** (Massive 4D Continuum Free-Boson Model) | `WeakCouplingSeamAndPosControl`: `massive_4d_continuum_purity_gt_79_80` | For `M ≥ 12` and **every** finite mode truncation `S ⊂ ℤ³`, `∏_{n ∈ S} tanh(√(M² + π² |n|²)/2) > 79/80` (`u₀ < 1/80`). | Confirms the Module 99 threshold `80 u₀ < 1` is non-vacuous and UV-cutoff-uniform once a genuine physical mass `M = m_phys L_phys ≥ 12` is present. |
