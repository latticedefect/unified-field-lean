# 4D Rectangular `SU(2)` Wilson Spectral Realization, Periodic Two-Slice Covariance Bridge, and One-Box Purity Packet (`YMCentre.Spectral`)

- **Lane / Author:** Antigravity (`4bee0c10-5a7a-4ade-bbb1-461e8a64906b`)
- **Pinned Lean / Mathlib:** Docker image `sha256:ebb4093836057053d02fb8d1ed29bb05ffbba56470b2adf7bb9b4468922c6871` (`Lean 4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Clay Scope Honesty:** `clay_complete = false`; `0/6` Clay seams closed. No canon (`lean/src/`) or peer scratch files were modified.

## What Is Proved (Exact Scope)

1. **Exact Finite Rectangular 4D `SU(2)` Wilson Spectral Realization (`CoupledBoxData 3`, all $\beta \ge 0$):**
   - `SU2ConvSqrt.lean`: Character-expansion convolution square root `convSqrt β` of `normPlaqWeight β g = exp (-β (1 - halfReTr g))` for all $\beta \ge 0$ (including $\beta = 0$), using only canonical `YMCentre.Toy2D.CharComplete.hasSum_plaqWeight` and `openSU2CharacterStatements.schur_junction`.
   - `CompactIntegralKernel.lean` & `CompactPSDTrace.lean`: Pure-Mathlib compact PSD Gram operator `psdOp μ r = T_r ∘ T_r*`, Stone–Weierstrass compactness, finite Bessel trace bound, multiplicity-exact antitone `specOfKernel : PosSpectrum`, and exact iterated trace equality `iteratedKernelTrace_eq_Z` ($n \ge 2$).
   - `RectangularWilsonBase.lean` & `WilsonSpectralCapstone4D.lean`: Exact rectangular 4D `SU(2)` Wilson partition function `rectWilsonZ β L`, exact $S_4$ axis permutation symmetry (`rectWilsonZ_perm`), exact transfer kernel factorization (`kernelGram_wilsonSqrtKernel`), concrete `wilsonCoupledBox4D (β : ℝ) (hβ : 0 ≤ β) : CoupledBoxData 3` with zero spectral gap presupposed, exact diagonal equality `wilsonCoupledBox4D_diag` matching `StatementsV3.wilsonPartitionFunction 2 M β` (`M ≥ 2`), and exact `β = 0` normalization `wilsonCoupledBox4D_zero` (`= 1`).

2. **Both-Arcs Periodic Two-Slice Covariance Bridge & $2 \times 2$ Counterexample:**
   - `PeriodicArcsCore.lean`:
     - Thermal vacuum-weight / purity control (`purity_le_vacWeight`, `excitedWeight_le_one_sub_purity`, `tsum_excitedWeight`).
     - Both-arcs mixed $L^2(\mu)/L^\infty$ bound (`PosSpectrum.periodic_cov_mixed_le`): leading forward/return arcs and $(0,0)$ centering defect use centered physical $L^2(\mu)$ variance, while the excited-to-excited thermal block carries an explicit `(1 - P(N)) * MF * MG` sup-norm term.
     - **Formal $2 \times 2$ counterexample (`periodic_l2_counterexample`):** For every $0 < r < 1$, $N \ge 2$, $1 \le t < N$, and $0 < \varepsilon < 1$, there exists a strictly positive PSD $2 \times 2$ matrix $T$ with $\mathrm{Tr}(T^k) = 1 + r^k$ and genuine diagonal multiplication observable $F = \mathrm{diag}(0, 1)$ satisfying $\mathrm{Cov}_N(F(0), F(t)) > (1 - \varepsilon)\mathrm{Var}_N(F)$. Thus the `L∞` thermal remainder cannot be dropped in favor of pure centered $L^2(\mu)$ at fixed finite $N$.
     - Two-copy `sech` splice and bounded exceptional-set excision (`one_sub_inv_cosh_le_half_sq`, `purity_splice_excision`, `purity_splice_no_excision`).
   - `KernelMercer.lean`, `CyclicSliceIntegrals.lean`, `PeriodicSliceBridge.lean`, `WilsonPeriodicCov4D.lean`:
     - Pointwise Mercer expansion `kernelPow_hasSum` / `kernelPow_eq_tsum` for all powers $m + 1 \ge 1$ (without Dini's theorem), cyclic 1-slice and 2-slice path-integral reductions for all $N \ge 2$, $1 \le t < N$, and instantiation `wilson_periodic_twoSlice_cov_le` directly on the actual 4D rectangular `SU(2)` Wilson Gibbs measure for all $\beta \ge 0$ and all continuous spatial-slice observables $f, g$.

3. **Conditional Physical-Rate Capstone & Strong-Coupling Non-Vacuity Witness:**
   - `wilson_conditional_physical_rate`: Exact conditional physical-rate transfer (`-log θ / C_phys ≤ (-log (λ₁ / λ₀)) / a`) from one-box purity `1 - u₀ ≤ P_β(2L₀, 2L₀, 2L₀; L₀)` with `80 * u₀ ≤ θ < 1` and `a * L₀ ≤ C_phys`.
   - `wilson_strong_coupling_purity_and_gap`: Unconditional non-vacuity witness for `0 ≤ β ≤ 1 / 310000` (`L₀ = 2`, `1 - 1/100 ≤ P_β(4,4,4;2)` and uniform spectral gap for all `L i ≥ 4`).

## First Missing Physical Estimate & Explicit Honesty Boundaries

- **First missing physical estimate (Regime II, OPEN):** Proving a one-box purity defect bound $u_0(\beta_k) < 1/80$ along a continuum refinement sequence $(\beta_k, a_k)$ with $a_k L_0(\beta_k) \le C_{\mathrm{phys}}$ remains open. The spectral realization and doubling transfer alone cannot supply a continuum physical mass gap without that Regime II estimate.
- **Gate K1 warning:** The unconditional witness `wilson_strong_coupling_purity_and_gap` (`0 ≤ β ≤ 1 / 310000 ≪ 1.01`) uses only elementary plaquette action bounds (`0 ≤ 1 - halfReTr ≤ 2`) and therefore also holds for 4D compact `U(1)`; it certifies non-vacuity of the formal chain, not non-Abelian Regime II confinement.
- **Finite-$N$ periodic thermal term:** As proven by `periodic_l2_counterexample`, at fixed finite temporal extent $N$, a pure centered $L^2(\mu)$ decay estimate without `L∞` (or structural restriction on the probe) is false even for strictly positive $2 \times 2$ kernels at arbitrarily high purity.

## Replay

Run under the `tools/LAUNCH.md` compute-reservation wrapper:

```bash
/bin/bash scratch/antigravity/rect-wilson-spectral-purity-4d-2026-12-13/replay.sh
```

## Verification Summary (2026-12-14T22:36:26Z)

- **Modules verified:** 10/10 (`1,959` total lines; max `232 < 250` lines/module; zero `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`unsafe`).
- **Elaboration:** `PASS_ELAB` with `0`-byte logs on all 10 source modules under `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`.
- **Kernel checker:** `PASS_LEANCHECKER` (`leanchecker -v`) on all 10 source modules plus `AuditRectWilsonSpectral`.
- **Exhaustive axiom audit:** `AXIOM_AUDIT: PASS (with_axioms=117, total_checked=117)` across every non-private declaration in all 10 modules, strictly `⊆ {propext, Classical.choice, Quot.sound}`, plus 5 concrete typed non-vacuity `example`s.
- **Evidence files:** `replay.sh`, `replay.txt` (exit code `0`), `REVIEW.md` (independent 3-lens review), and `SHA256SUMS`.
