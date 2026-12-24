# Independent 3-Lens Referee Audit: Unrestricted 4D Rectangular `SU(2)` Wilson Spectral Realization, Track C Mid-Slice Purity Isolation, & Controls (`2026-12-14`)

**Packet Audited:** `/Volumes/data/Projects/ym-2026-11/scratch/antigravity/rect-wilson-unrestricted-purity-4d-2026-12-14/`  
**Audit Mode:** Independent Non-Author (`research` subagent `edd02379-01b7-4195-99c5-af5432b09f5b`), Direct-from-Disk, Read-Only (`0` files modified)  
**Verdict:** **PASS WITH MINOR NOTES** *(all minor notes subsequently resolved and replayed cleanly — see Section "Post-Audit Resolution" below)*

All mathematical constructions, Lean proofs, kernel verification (`leanchecker -v`), exhaustive `129/129` axiom audits, character-expansion/strong-coupling isolation, both-arcs + thermal-remainder fidelity, and byte-for-byte preservation of the frozen Dec 13 packet **PASS** with zero mathematical or soundness defects. The minor notes below concern purely documentation/comment precision and explicit model-control phrasing in `AuditUnrestrictedPurity4D.lean`, `ADDENDUM_DEC13_SEPARATION.md`, and `README.md`.

---

## Lens 1: Statement Fidelity & Scope Honesty — **PASS**

### 1.1 Zero Restricted Dependencies & Zero Strong-Coupling Witnesses
- Inspected all 13 modules under `candidate/YMCentre/Unrestricted/*.lean`, `audit/AuditUnrestrictedPurity4D.lean`, the 2 reused Dec 13 base modules (`CompactIntegralKernel.lean`, `PeriodicArcsCore.lean`), `Statements.lean`, and pinned Module 99 (`CoupledPurityDoubling4D.lean`).
- **Transitive external non-Mathlib imports (complete closure):**
  1. `Statements` (0 project imports; pure Mathlib)
  2. `YMCentre.IR.CoupledPurityDoubling4D` (0 project imports; pure Mathlib)
  3. `YMCentre.Spectral.CompactIntegralKernel` (0 project imports; pure Mathlib)
  4. `YMCentre.Spectral.PeriodicArcsCore` (`CoupledPurityDoubling4D` + pure Mathlib)
- **Zero imports or dependencies** on `YMCentre.Toy2D`, `YMCentre.Compactified`, `YMCentre.Spectral.SU2ConvSqrt`, `RectangularWilsonBase`, `WilsonSpectralCapstone4D`, `WilsonPeriodicCov4D`, character expansions, or modified Bessel functions. (The word "Bessel" in `FeatureKernelOp.op_bessel_eigenvalue_sum_le` refers solely to Hilbert-space Bessel's inequality `Orthonormal.sum_inner_products_le`.)
- **Zero strong-coupling or small-`β` witnesses** exist anywhere in the packet. `SU2HadamardFeatures.wilsonFeatureData` uses an elementary 8-coordinate Frobenius dot product (`uHalfReTr_mul_inv_eq_frobDot`), left-invariant gauge Haar symmetrization (`W = g₁⁻¹ * g₂`), and the exponential power series (`NormedSpace.exp_eq_tsum_div`, `Fintype.sum_pow`) valid uniformly for **all `β ≥ 0`**.

### 1.2 Exact `StatementsV3` Match & `β = 0` Normalization
- `UnrestrictedRectWilsonBase.uRectWilsonZ_diag` proves `uRectWilsonZ β (fun _ => M) = StatementsV3.wilsonPartitionFunction 2 M β` for all `β : ℝ` and `[NeZero M]` directly by unfolding the identical Haar measure (`sunHaar 2`), plaquette holonomy, action density `1 - (Re Tr U) / 2`, and `β` normalization—with **no silent rescaling, normalization shifts, or parameter tricks**.
- `UnrestrictedRectWilsonBase.uRectWilsonZ_zero` proves `uRectWilsonZ 0 L = 1`.
- Both are lifted cleanly to `wilsonCoupledBox4D_unrestricted_diag` and `wilsonCoupledBox4D_unrestricted_zero` (`WilsonUnrestrictedCapstone4D.lean`) and instantiated concretely at `β = 2, M = 2` and `β = 0, L = (2,2,2,2)` in `AuditUnrestrictedPurity4D.lean:157–162`.
- `specOfFeature` (`FeatureSpectralTrace.lean`) enumerates all positive eigenvalues with **exact multiplicity** (`EigIdxF`) using only positivity of the double kernel integral (`integral_uWilsonTransferKernel_pos`), with **no hidden spectral-gap presupposition** (`lam 1 < lam 0` is never assumed).

### 1.3 Mid-Slice Hellinger Equivalence, Both Periodic Arcs, Thermal Remainder, & Open `(H-MID)`
- **Index convention verified:** `fKernelPow μ K k` represents $K^{(k+1)}$, so for $m \ge 1$:
  - `sliceMarginalDensity μ K m x = K^{(2m)}(x, x) / Z(2m)` matches the exact slice-0 marginal density on `ZMod (2m)` (`uCyclic_oneSlice_integral`).
  - `midSliceDensity μ K m x z = K^{(m)}(x, z)^2 / K^{(2m)}(x, x)` incorporates **both periodic arcs** (`0 → m` via $K^{(m)}(x, z)$ and `m → 2m` via $K^{(m)}(z, x) = K^{(m)}(x, z)$ by symmetry; matches `uCyclic_twoSlice_integral` at $n = 2m, t = m$).
- `wilson_midSlice_hellinger_identity` (`MidSlicePurity4D.lean:21–34`) and `wilson_purity_deficit_equiv_hellinger` (`MidSlicePurity4D.lean:38–97`) rigorously establish:
  $$1 - P_\beta(L_{\mathrm{sp}}; 2m) = \mathbb{E}_{\rho_{2m}^{\otimes 2}}[2 H^2 - H^4], \qquad \mathbb{E}[H^2] \le u_0 \le 2\,\mathbb{E}[H^2] \le 2\,\mathbb{E}[d_{\mathrm{TV}}]$$
  for all `β ≥ 0` and `m ≥ 1`, instantiated concretely at `β = 2, Lsp = (4,4,4), m = 1` in `AuditUnrestrictedPurity4D.lean:180–187`.
- `wilson_physical_rate_and_cov_of_midSlice_hellinger` (`MidSlicePurity4D.lean:102–128`):
  - Takes the open weak-coupling hypothesis `(H-MID)`: `E[H²(p_X, p_Y)] ≤ θ / 160` on `(4m)³ × (2m)` with `a · (2m) ≤ C_phys`, `0 < θ < 1`, `0 < a`, `0 < C_phys`.
  - Non-vacuous (e.g., satisfied trivially at `β = 0`, where `midSliceHellingerSq = 0`), passes `u₀ := θ / 80 > 0` cleanly to `wilson_conditional_physical_rate_unrestricted` (avoiding any `u₀ = 0` degeneracy), and yields for all larger boxes `L i ≥ 4m`:
    1. `80 * (1 - purityLast (fun _ => 4 * m) (2 * m)) ≤ θ`,
    2. `0 < -Real.log θ / C_phys`, `s.lam 1 < s.lam 0`, and `0 < s.lam 1 → -Real.log θ / C_phys ≤ (-Real.log (s.lam 1 / s.lam 0)) / a`,
    3. For the **same** `s`, the exact periodic two-slice covariance bound (`wilson_periodic_twoSlice_cov_le_unrestricted`) retaining **both periodic arcs** `(s.lam 1 / s.lam 0)^t + (s.lam 1 / s.lam 0)^(N - t)` **and** both explicit finite-`N` thermal remainder terms `(1 - s.purity N) / s.purity N` (multiplying `√Var(f) √Var(g)`) and `(1 - s.purity N)` (multiplying `‖f_c‖_∞ ‖g_c‖_∞`).
  - Scope honesty is strictly preserved: `clay_complete = false`, `0/6` Clay seams closed, and Regime II `(H-MID)` is explicitly flagged as **OPEN**.

### 1.4 Mathematical Accuracy & Scope Labeling of the 4 Controls
- **NC-1 (`WeakCouplingNegControls.lean`):** `oscSpectrum`, `oscSpectrum_Z`, `oscSpectrum_purity` (`tanh(ω L / 2)`), `massless_4d_lattice_purity_le`, `maxwell_u1_purity_deficit_gt`, `pert_su2_small_vol_purity_deficit_gt`: numerically and algebraically exact.
- **NC-2 (`WeakCouplingNegControls.lean`):** `rotorChargeSq`, `compactU1RotorSpectrum`, `compact_u1_rotor_purity_le` (`P ≤ (1 + (3/2) ⌊√β⌋)⁻¹`, `P^3 ≤ 8/125` for all `β ≥ 1, L₀ ≥ 1`): algebraically airtight.
- **NC-3 (`WeakCouplingSeamAndPosControl.lean`):** `sharp_seam_splice_uv_lower_bound`: algebraically exact `Ω((2 L₀)³)` lower bound.
- **PC-1 (`WeakCouplingSeamAndPosControl.lean`):** `massive_4d_continuum_purity_gt_79_80`: airtight and UV-cutoff-uniform `> 79/80` for `M ≥ 12`.
- **Minor Scope-Labeling Note (L1-N1):** All four controls (NC-1, NC-2, NC-3, PC-1) are proved on free-oscillator / effective-rotor model spectra and dispersion sums, not directly on interacting `uRectWilsonZ` or compact lattice `U(1)` gauge path integrals. Prose in `README.md` / `ADDENDUM_DEC13_SEPARATION.md` should explicitly label them as free-boson / effective-rotor model controls.

---

## Lens 2: Axiom, Kernel, Build-Isolation & Static Hygiene Audit — **PASS**

### 2.1 Line Counts & Static Hygiene (Direct from Disk)
- All `13/13` unrestricted modules are strictly `< 250` lines (min `108`, max `249` for `SU2HadamardFeatures.lean`, total `2,490` lines); `AuditUnrestrictedPurity4D.lean` is `187` lines; the 2 reused Dec 13 bases are `232` and `229` lines.
- Direct scan across all 13 unrestricted modules, 2 reused base modules, and `AuditUnrestrictedPurity4D.lean` confirms **ZERO** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `unsafe` in Lean code.

### 2.2 Build-Time Isolation, Replay Integrity, & Kernel Verification
- `replay.sh` deletes restricted `.olean` trees inside the isolated `--network none` Docker container (`Lean 4.33.1`, `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`) before elaborating any module. *(Minor hygiene note L2-N1: copying only `Statements.olean` instead of all of `build/lib/lean/.` tightens build-time isolation further.)*
- `replay.txt` confirms `STATIC_CHECK: PASS`, `15/15` `0`-byte elab logs, `16/16` `PASS_LEANCHECKER` (`15` modules + `AuditUnrestrictedPurity4D`), zero warnings/errors.

### 2.3 Exhaustive Independent Public-Declaration & Axiom Audit (`129/129`)
- Independently extracted every non-`private`, non-`abbrev` declaration across all 13 unrestricted modules (`23 + 9 + 3 + 5 + 2 + 40 + 4 + 7 + 9 + 11 + 3 + 11 + 2 = 129`, plus `6` transparent `abbrev`s).
- Exact 1-to-1 match (`129/129`, exact order, `0` missing, `0` extra) in `AuditUnrestrictedPurity4D.lean` and `replay.txt`; every declaration depends strictly on a subset of `{propext, Classical.choice, Quot.sound}`.

### 2.4 Frozen Dec 13 Packet Integrity
- `shasum -a 256 SHA256SUMS` = `a37c3d81defe77ac3930b8a699074b4d871e717dbf5810bd17a9cbf9a0fde2b7`; `shasum -a 256 -c SHA256SUMS` = **`15/15 OK`**; zero extra files added.

---

## Lens 3: Documentation & Packaging Completeness — **PASS WITH MINOR NOTES**

1. Stale `128` / `(22)` comments in `audit/AuditUnrestrictedPurity4D.lean` (lines 7, 12, 13; actual counts `129` and `23`).
2. `ADDENDUM_DEC13_SEPARATION.md` Section 1A omitted `CyclicSliceIntegrals.lean`, grouped `CompactPSDTrace`/`KernelMercer` with restricted-import modules instead of superseded `kernelGram`-API modules, and cited `su2CharCoeff` instead of `SU2ConvSqrt.lean`'s actual declarations (`sqrtCoeff`, `chiK`, `aW`, `cHat`, `import YMCentre.Toy2D.CharComplete`).
3. Explicit model-control wording & corollary status of `→ 0` / `→ ∞` in `README.md` / `ADDENDUM_DEC13_SEPARATION.md`; note that `exp((8|Λ_3|·3 - |Λ_3|·3)β)` is the internal majorant sum inside `summable_rawWilsonFeat_norm_sq`; fill in `187` line count for `AuditUnrestrictedPurity4D.lean`; generate `SHA256SUMS`.

---

## Post-Audit Resolution (Author Checklist — All Minor Notes Addressed)
- **L1-N1 & Lens 3 (Docs):** Updated `ADDENDUM_DEC13_SEPARATION.md` (complete 10/10 Dec 13 three-tier partition including `CyclicSliceIntegrals`, exact `SU2ConvSqrt` declarations, internal majorant note, explicit free-oscillator/effective-rotor model-control phrasing) and `README.md` (`187` lines for `AuditUnrestrictedPurity4D.lean`, explicit model-control phrasing, `REVIEW.md`/`SHA256SUMS` references).
- **Lens 3 (Audit Comments):** Updated stale `128`/`22` comments in `audit/AuditUnrestrictedPurity4D.lean` to `129`/`23`.
- **L2-N1 (Strictest Build Isolation):** Tightened `replay.sh` to copy **only** `build/lib/lean/Statements.olean` and `CoupledPurityDoubling4D.olean` into the `--network none` Docker container (excluding all other prebuilt `.olean` files completely).
- **Fresh Clean Replay & Checksums:** Re-ran `replay.sh` under a fresh reserved compute lease after all final edits (`replay.txt` strictly newer than all source/audit/script files) and generated + verified `SHA256SUMS`.
