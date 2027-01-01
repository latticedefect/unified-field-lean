# perron_sharp: found-table (2026-12-31)

| Name | File | Statement | Use |
|---|---|---|---|
| `RH.ZetaDirac.perronKernel`, `norm_perronKernel`, `differentiableAt_perronKernel` | `Vendor/Whole/Dec25/ZetaDirac/PerronSharp.lean` | `y^s/s`, `‖y^s/s‖ = y^{Re s}/‖s‖` | the kernel |
| `RH.ZetaDirac.perron_one_term` | same | `y>0, y≠1, b>0, T>0`: `‖verticalEdge (perronKernel y) b (−T) T − [1<y]‖ ≤ y^b/(πT|log y|)` | per-term bound away from `y = 1` (two rectangles of OpenAI's `Rectangle.residues`) |
| `RH.ZetaDirac.term_mul_perronKernel` (pattern), `hasSum_perronInvZeta` (pattern) | same | `term a s n · x^s/s = a n · (x/n)^s/s`; dominated convergence on `[−T,T]` | the interchange, copied for general `a` |
| `OAI.…Rectangle.verticalEdge`, `xy` | `Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/Rectangle.lean` | `verticalEdge f x c d = (∫ t in c..d, f (x + t I))/(2π)` | `perronInt a u c T = verticalEdge (L·kernel) c (−T) T` |
| `Zeta23.RvM.norm_riemannZeta_le_of_re_pos` | `Vendor/P2M/Theorems/Thm_Zeta23_RvM_norm_riemannZeta_le_of_re_pos.lean` | `0<Re s, s≠1 → ‖ζ s‖ ≤ 1/2 + 1/‖1−s‖ + ‖s‖/Re s` | `Σ n^{−σ} ≤ 3/2 + 1/(σ−1)` |
| `zeta_eq_tsum_one_div_nat_cpow` | Mathlib | `1<Re s → ζ s = Σ' 1/n^s` | real zeta as a sum |
| `ArithmeticFunction.LSeriesSummable_vonMangoldt` | Mathlib | `1<Re s → LSeriesSummable Λ s` | absolute convergence |
| `ArithmeticFunction.vonMangoldt_le_log` | Mathlib | `Λ n ≤ log n` | crude size of `Λ` |
| `Real.log_le_rpow_div` | Mathlib | `0≤x, 0<ε → log x ≤ x^ε/ε` | `Σ Λ(n) n^{−c} ≤ C log² u` |
| `harmonic_le_one_add_log` | Mathlib | `H_n ≤ 1 + log n` | the terms near `u` |
| `intervalIntegral.hasSum_integral_of_dominated_convergence` | Mathlib | termwise integration | step 2 |

New here: the near-diagonal bound `‖I(y) − [y>1]‖ ≤ 3 y^c` when `T|log y| ≤ 1` (including `y = 1`), by comparing
`y^{−c} I(y)` with `y'^{−c} I(y')` at `log y' = 1/T` (`|e^{itL} − e^{itL'}| ≤ |t||L − L'|`, `|c + it| ≥ |t|`) and
`perron_one_term` at `y'`.
