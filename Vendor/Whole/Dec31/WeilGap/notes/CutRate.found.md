# CutRate: found table (before any Lean)

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Nov17/MollifiedCut.lean:177 | `abs_weilBInf_xiCut_le` | `|B_∞(Φ_X,h)| ≤ 2|M₀h|∫|T|e^{|u|/2} + (1/π)∫|T|∫_{Ioi0}|ĥk| + 2(H e^{3 log y/2}∫|T|e^{3|u|})Σ1/n²` | the main bound, `h = ρ⋆e_X` |
| Vendor/Whole/Nov17/MollifiedCut.lean:298 | `nearNull_mol_xiCut` | template: the same three terms for `ρ⋆θ` | proof pattern (haw, s1–s3) |
| Vendor/Whole/Nov17/Mollify.lean:285 | `weilBInf_mol` | `B_∞(ρ⋆g, θ) = B_∞(g, ρ⋆θ)` | move ρ across, `g = Φ_X`, `θ = e_X` |
| Vendor/Whole/Nov17/Mollify.lean:238 | `isWindow_mol` | `ρ⋆f` window of level `yρ·x` | `ρ⋆e_X` window of level `e⁴·e⁴·e^{2(X+1)}` |
| Vendor/Whole/Nov17/Mollify.lean:45 | `poleMoment_mol` | `M₀(ρ⋆f) = M₀ρ·M₀f` | pole term |
| Vendor/Whole/Nov17/Mollify.lean:109 | `cosTransform_mol` | `(ρ⋆f)^ = ρ̂ f̂` (ρ even) | arch term, twice |
| Vendor/Whole/Nov17/Mollify.lean:27 | `mol_apply` | `(ρ⋆f)(w) = ∫ρ(v)f(w−v)` | sup bound `∫|ρ|·sup|f|` |
| Vendor/Whole/Nov17/Mollify.lean:224 | `abs_mol_le` | `|ρ⋆f| ≤ sup|ρ|·∫|f|` | sup of `e_X` |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:224 | `RH.Door1.isWindow_molCut` | `e_X` window, level `yρ e^{2(X+1)}` | `e_X` window |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:231 | `RH.Door1.poleMoment_molCut` | `M₀ e_X = M₀ρ M₀Φ_X` | pole term |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:43 | `RH.Door1.window_integrable'` | window integrable | `e_X` integrable |
| Vendor/Whole/Nov17/KernelTail.lean:107 | `abs_poleMoment_sub_xiCut_le` | `|M₀Φ − M₀Φ_X| ≤ ∫|T|e^{|u|/2}` | `|M₀Φ_X|` bounded |
| Vendor/Whole/Nov17/KernelLimit.lean:68 | `abs_cosTransform_xiCut_le` | `|Φ̂_X| ≤ ∫|Φ|` | arch term |
| Vendor/Whole/Nov17/KernelLimit.lean:139 | `window_cos_arch_integrable` | `ĥ·k` integrable on Ioi 0 | arch integral of ρ |
| Vendor/Whole/Nov17/KernelLimit.lean:213 | `window_bounded` | window bounded | `R = sup|ρ|` |
| Vendor/Whole/Nov17/KernelCut.lean:55,63 | `xiCut_isWindow`, `abs_xiCut_le` | `Φ_X` window; `|Φ_X| ≤ |Φ|` | |
| Vendor/Whole/Nov17/CutOverlap.lean:72 | `xiCut_integrable` | | `∫|Φ_X| ≤ ∫|Φ|` |
| Vendor/Whole/Nov17/MollifiedCut.lean:167 | `abs_cosTransform_le_integral` | `|f̂| ≤ ∫|f|` | `|ρ̂| ≤ ∫|ρ|` |
| Vendor/Whole/Dec31/WeilGap/Massless.lean:26,29 | `massBump`, `massBump_window` | `ρ` window of level `e⁴` | ρ |
| Vendor/Whole/Dec31/WeilGap/TailRate.lean | `xiTail_weight_le_dexp` | `∫|T|e^{c|u|} ≤ K e^{−(π/2)e^{2X}}` | the three tails (c = 1/2, 0, 3) |

Route chosen: avoid `∫|e_X|` altogether: `sup|ρ⋆e_X| ≤ ∫|ρ| · R ∫|Φ|`, `|(ρ⋆e_X)^| ≤ |ρ̂|·∫|ρ|·∫|Φ|`,
`|M₀(ρ⋆e_X)| = M₀ρ² |M₀Φ_X| ≤ M₀ρ² (|M₀Φ| + K_{1/2})`. Level `y = e^{2X+10}`, `e^{3 log y/2} = e^{15}e^{3X} ≤ e^{15}e^{4X}`.

Failed patterns: `Real.one_lt_exp.mpr` (unknown constant; used `← Real.exp_zero` with `Real.exp_lt_exp`).
