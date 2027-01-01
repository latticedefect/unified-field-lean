# Found-table for `DeepLine/Quarter.lean` (`explicitFormulaQuarter`)

| name | file | statement |
|---|---|---|
| `RH.DeepLine.perron_sharp`, `perronInt` | Vendor/Whole/Dec31/DeepLine/Perron.lean | `|a n| ≤ Λ n`, `u, T ≥ 2`: `‖Σ_{Icc 1 ⌊u⌋₊} a − perronInt a u (1 + 1/log u) T‖ ≤ C (u log²u/T + log u)` (another agent's; `sorry` until then) |
| `RH.DeepLine.Gχ`, `entireOne_G`, `G_eventually`, `G_eq_zero_iff`, `order_G`, `zerosIn_eq_box`, `zsumR_eq_box`, `zfin`, `zsumR_eq`, `zeroCount_holds`, `countNear_G_le`, `recip_main`, `recip_one_le`, `modulus_one_of_primitive_one'`, `isContinuation_trivChar₁_one` | Vendor/Whole/Dec31/DeepLine/Zeros.lean | `Gχ` = `L(χ,·)` (χ ≠ 1) or `(s−1)L(1,s)`; entire, `G(1) ≠ 0`, strip zeros and orders = those of `L`; unit-window count `≤ A log(q(|t|+2))`; dyadic `Σ 1/|ρ|` from a count `a + b log(|t|+2)` |
| `RH.DeepLine.grhChi` | Vendor/Whole/Dec31/DeepLine/Inputs.lean | primitive χ: zeros with `0 < Re < 1` have `Re = ½` |
| `RH.PrimesInAP.chiLam`, `LSeries_chiLam_eq`, `norm_LSeries_chiLam_le` | Vendor/Whole/Dec26/PrimesInAP/DirichletRiesz.lean | `χΛ`; `L(χΛ, s) = −L′/L(s, χ)` on `Re s > 1` |
| `RH.PrimesInAP.chi_rect` (template), `chiKernel_residue` (template) | same | `Rectangle.residues` at the zeros for `χ ≠ 1`; residue of `Φ·κ` at a zero is `−m·κ` |
| `RH.PrimesInAP.good_height_L` | Vendor/Whole/Dec26/PrimesInAP/DirichletZeros.lean | `χ ≠ 1`, `Y ≥ 2`: `T ∈ [Y, Y+1]`, `L(σ ± iT) ≠ 0`, `|L′/L(σ ± iT)| ≤ C log²((Q+1)(Y+3))`, `¼ ≤ σ ≤ 2` |
| `RH.PrimesInAP.logDeriv_left_line_L` | same | `χ ≠ 1`: `|L′/L(¼ + it)| ≤ C log((Q+1)(|t|+2))` |
| `RH.PrimesInAP.entireOne_L`, `zero_re_L` | same | `L` entire with `L(1) ≠ 0`; zeros with `Re > 0` on `Re = ½` (χ ≠ 1) |
| `RH.NFExplicit.good_height`, `logDeriv_left_line` | Vendor/Whole/Dec26/NFExplicit/LogDerivBound.lean | the same two bounds for an `IsContinuation K g` (used at `K = ℚ`, `g = (s−1)ζ`): `C log²(Y+2)`, `C log(|t|+2)` |
| `RH.NFExplicit.riesz_rect`, `rieszKernel_residue_one` (template) | Vendor/Whole/Dec26/NFExplicit/RieszVonKoch.lean | residues at `1` and the zeros, the pole put in the finite set by `insert 1` |
| `RH.NFExplicit.zerosBox`, `zerosBox_finite_of`, `zsumR_eq_of`, `countNear` | Vendor/Whole/Dec26/NFExplicit/NFExplicitDefs.lean | the box of zeros of `g`, finite for `EntireOne g` |
| `RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order` | Vendor/Whole/Dec24/DensityFunctional/Rank.lean | `(z − z₀) f′/f(z) → order` |
| `OAI...Rectangle.residues`, `boundaryIntegral`, `verticalEdge`, `horizontalEdge`, `xy` | Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/Rectangle.lean | residue theorem on a rectangle; `boundaryIntegral f a b c d = V_b − V_a + (H_c − H_d)` |
| `RH.ZetaDirac.perronKernel` idea (`y^s/s`, `norm_perronKernel`) | Vendor/Whole/Dec25/ZetaDirac/PerronSharp.lean | the kernel `u^s/s`; its norm `u^{Re s}/|s|` (restated inline, one line) |
| Mathlib `DirichletCharacter.LFunction_ne_zero_of_one_le_re`, `logDeriv_mul`, `Real.hasDerivAt_arsinh`, `ArithmeticFunction.vonMangoldt_le_log` | Mathlib | nonvanishing on `Re ≥ 1`; `(fg)′/(fg)`; `∫ dt/√(1/16 + t²) = 2 arsinh(4T)` for the left edge; `Λ(n) ≤ log n` |

Route: one generic rectangle lemma (`QuarterEdges`) for an entire `g` with `g(1) ≠ 0`, all zeros with `Re > 0` on `Re = ½`,
`Φ = e/(s−1) − g′/g`, `|e| ≤ 1`, the edge bounds as hypotheses; instantiated with `g = Gχ χ`, `e = [χ = 1]`.
Small `u < e` (where `c = 1 + 1/log u > 2`): bounded directly, `|ψ₀| ≤ 2u`, `|zsum| ≤ √u Σ_{|γ|≤T} 1/|ρ| ≤ √u · C log²(qT)` by `recip_main`.
