# TailRate: hits in the tree

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Nov17/LocalisedLimit.lean:566 | `RH.Connections.NullWindow.xiKernel_abs_le_dexp` | `∃ C ≥ 0, ∀ u, |xiKernel u| ≤ C exp(9/2|u| − π e^{2|u|})` | the pointwise bound |
| Vendor/Whole/Nov17/LocalisedLimit.lean:577 | `integrable_dexp_abs` | `Integrable (exp (L|u| − π e^{2|u|}))` | template for the half-coefficient version (reflection to Iic) |
| Vendor/Nov01/Polya.lean:146 | `RH.Thesis.Polya.poly_le_exp_two_mul` | eventually `t u² + L u ≤ π e^{2u}` | with `t = 0`, `L ↦ 2(L+1)`: `(L+1)u ≤ (π/2)e^{2u}` |
| Vendor/Nov01/Polya.lean:172 | `integrableOn_gauss_dexp` | `IntegrableOn (exp (A u² + L u − π e^{2u})) (Ioi 0)` | template: `integrable_of_isBigO_exp_neg` |
| Vendor/Nov01/Polya.lean:182 | `Phi_bound` | `|Φ u| ≤ C e^{9u/2 − π e^{2u}}`, `u ≥ 0` | under `xiKernel_abs_le_dexp` |
| Vendor/Whole/Nov17/MollifiedCut.lean:25-30 | `xiTail`, `xiTail_measurable`, `abs_xiTail_le` | `xiTail X u = xiKernel u − xiCut X u`, `|xiTail| ≤ |xiKernel|` | definition, bound |
| Vendor/Whole/Nov17/KernelCut.lean:59 | `xiCut_eq` | `0 ≤ X → |u| ≤ X → xiCut X u = xiKernel u` | tail vanishes inside the cut |
| Vendor/Whole/Nov17/KernelTail.lean:39 | `xiKernel_tail_le` | `∫|Φ−Φ_X|e^{c|u|} ≤ e^{−bX}∫|Φ|e^{(c+b)|u|}` | integral_mono_of_nonneg pattern copied |

Failed patterns: no lemma in Nov17/Nov01 with the coefficient `π/2` in front of `e^{2|u|}` (grep `dexp`, `Real.pi / 2 \* Real.exp`); proved here as `integrable_halfdexp_abs`.
