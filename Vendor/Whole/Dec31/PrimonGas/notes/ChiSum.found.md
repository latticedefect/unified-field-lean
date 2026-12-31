# ChiSum: found table (2026-12-31)

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Nov21/DrhChallenge/DRHDoors.lean:74 | `RH.DRHDoors.PrimeSeriesRight` | `∃ F, TendstoLocallyUniformlyOn (Σ_{p ≤ x} χ(p) p^{−s}) F atTop {Re s > ½}` | the target |
| Vendor/Whole/Dec31/PrimonGas/PrimeSum.lean | `cauchy_bound`, `uniformCauchy`, `primeSum_sub_EN_tendsto`, `sqrt_log_sq_le`, `norm_wt_le`, `norm_wtD_le'`, `norm_integral_le_rpow`, `rpow_le_of_le` | the ζ proof: partial summation, `O(P^{−δ})` tail, uniform Cauchy | template; size lemmas reused by name |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:26,29,52,68,277 | `wt`, `wtD`, `hasDerivAt_wt`, `wtD_cont`, `prime_sum_abel` | `wt s u = u^{−s}/log u`; Abel for real weights `log p` | weight; Abel step redone for `χ(p) log p` |
| .lake/packages/mathlib/Mathlib/NumberTheory/AbelSummation.lean:175 | `sum_mul_eq_sub_sub_integral_mul'` | Abel summation for complex `c : ℕ → ℂ` | the Abel step for `χ(p) log p` |
| Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean:341,462 | `psiAP`, `psiAP_bound_uniform` | `|ψ(x;Q,a) − x/φ(Q)| ≤ C(1+log(Q+1))² √x log² x`, `x ≥ 16`, `a` unit | the GRH input |
| .lake/packages/mathlib/Mathlib/NumberTheory/LSeries/PrimesInAP.lean:88 | `vonMangoldt.residueClass` | `{n | (n : ZMod q) = a}.indicator Λ` | `Σ_a χ(a) residueClass a n = χ(n)Λ(n)` |
| .lake/packages/mathlib/Mathlib/NumberTheory/MulChar/Basic.lean:607 | `MulChar.sum_eq_zero_of_ne_one` | `χ ≠ 1 → Σ_a χ a = 0` | the main terms `x/φ(Q)` cancel |
| .lake/packages/mathlib/Mathlib/NumberTheory/DirichletCharacter/Bounds.lean:33 | `DirichletCharacter.norm_le_one` | `‖χ a‖ ≤ 1` | sizes |
| .lake/packages/mathlib/Mathlib/NumberTheory/Chebyshev.lean:473,494 | `Chebyshev.psi_sub_theta_eq_sum_not_prime`, `psi_sub_theta_le` | `ψ − θ = Σ_{n non-prime} Λ`, `≤ 2√x log x` | `ψ(x,χ) → θ(x,χ)` |
| Vendor/Whole/Dec26/PrimesInAP/DirichletRiesz.lean:41,56 | `chiLam`, `psi1Chi`, `riesz_error_chi` | Riesz mean of `χΛ` | not needed (psiAP route) |

Failed patterns: `thetaChi`, `psiChi`, `theta_chi`, `chiTheta` (only χ₄ `KFarPairing.psiChi`, theta kernels in SyntheticRR: not the twisted Chebyshev θ). No twisted `θ(x,χ)` bound ready in the tree.
