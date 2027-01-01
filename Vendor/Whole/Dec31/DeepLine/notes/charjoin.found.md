# CharJoin.lean — found table (2026-12-31)

Target: join `RH.DeepLine.DeepEquiv.DeepRHPrimitive` (Conrad, ψ₀(χ,x) = o(√x log x)) to the comparator's `RH.DRHDoors.DeepRHChar`.

Tree (joined by name, nothing re-proved):
- `RH.ClockSum.zc`, `clockSum`, `rem`, `summable_rem`, `prod_eq_exp`, `tendsto_prod_of_clockSum` (clock sum converges ⇒ products → exp(C + Σ rem) ≠ 0),
  `one_sub_zc_ne_zero`, `norm_zc_le`, and the log-lifting body of `clockSum_of_deepRHChar` (products → L ≠ 0 ⇒ clock sum converges),
  Vendor/Whole/Nov21/DrhChallenge/ClockSum.lean.
- `RH.DRHDoors.DeepRHChar`, `exists_tendsto_of_tendsto_exp`, `norm_neg_log_one_sub_sub_le`, `rpow_neg_le_three_quarters`,
  `norm_char_mul_cpow_le`, Vendor/Whole/Nov21/DrhChallenge/DRHDoors.lean.
- `RH.DeepLine.DeepEquiv.SharpEuler`, `DeepRHPrimitive`, `sharpEuler_iff_psiLittleO_primitive` (primitive χ, L(χ, sPt t) ≠ 0),
  `exists_ne_zero_on_line`, Vendor/Whole/Dec31/DeepLine/DeepEquiv.lean.
- `RH.DeepLine.EulerLog.eulerLog` (Σ_{n ≤ ⌊x⌋} Λ(n)χ(n)n^{−s}/log n, no integral for χ ≠ 1), EulerLog.lean.
- `RH.DeepLine.ZeroDist.sPt`, `norm_integral_mul_antitone_le` (integration by parts against a decreasing weight: the
  oscillating ∫ u^{−1−2it}/log u), ZeroDist.lean.
- `RH.PrimonGas.primeSeriesRight` (χ ≠ 1: Σ_p χ(p)p^{−s} converges locally uniformly on Re s > ½; used for χ² at 1 + 2it),
  `RH.PrimonGas.chiSum`, ChiSum.lean.
- `RH.PrimonGas.primeSum_sub_EN_tendsto` (Σ_{p<N} p^{−s} − E_N(s) converges on Re s > ½), `EN_sub` (E_M − E_N = ∫ wt − ∫ wt/u),
  `norm_wt_le`, `norm_integral_le_rpow`, `wt_intervalIntegrable`, PrimeSum.lean; `RH.BlowupReader.Line.wt`.
- `RH.DeepLine.Moments.deepRH_of_subGaussian`, Moments.lean.

Mathlib:
- `DirichletCharacter.primitiveCharacter`, `primitiveCharacter_isPrimitive`, `changeLevel_primitiveCharacter`,
  `primitiveCharacter_apply_of_isCoprime`, `conductor_ne_zero`, `LFunction_changeLevel` (L(changeLevel χ', s) = L(χ', s) ∏_{p | N}(1 − χ'(p)p^{−s})).
- `ArithmeticFunction.vonMangoldt_ne_zero_iff`, `vonMangoldt_apply_prime`, `vonMangoldt_apply_pow`, `vonMangoldt_le_log`, `isPrimePow_nat_iff`.
- `Function.Injective.summable_iff`, `Summable.mul_of_nonneg`, `Nat.Primes.summable_rpow`, `summable_geometric_of_lt_one`.
- `MulChar.pow_apply'`, `Complex.natCast_mul_natCast_cpow`, `Nat.le_sqrt`, `Nat.sqrt_eq`, `tendsto_nat_floor_atTop`, `Nat.floor_natCast`.

Not in the tree (written here): the prime-power decomposition eulerLog(x) = clockSum(x) − T(x) + Σ_{p^k ≤ x, k ≥ 3} z_p^k/k; the
square tail T(x) → c; the transfer of the products from χ to its primitive character.

Statement check: `DeepRHPrimitive` includes the trivial character of modulus 1 (ψ(x) − x = o(√x log x), deep RH for ζ). The
comparator's statements quantify over χ ≠ 1 only, so `DeepRHCharOffZeros → DeepRHPrimitive` would prove deep RH for ζ from
the characters: not a consequence. The iffs are stated with `DeepRHPrimitiveChar` (primitive χ ≠ 1).

## Zero case (ZeroAtLine.lean)
Tree, joined by name: `RH.DeepLine.IntegralConv.window_step` (explicit formula on a window, no `L ≠ 0`), `zInt`, `kw`, `Jint`,
`zterm_intervalIntegrable`, `psi0kw_intervalIntegrable`, `zInt_add`; `RH.DeepLine.ZeroDist.dirichlet_integral_bound`, `recip_dist_le_far`,
`sum_ite_le_zsumR`; `RH.DeepLine.ZeroSq.zsumR_recip_sq_le`; `RH.DeepLine.grhChi`, `explicitFormulaQuarter`;
`RH.PrimesInAP.one_le_order_of` + `entireOne_L` (multiplicity ≥ 1 at a zero); `RH.DeepLine.DeepEquiv.tendsto_boundary_iff`;
`RH.DeepLine.EulerLog.eulerLog_eq`. Copied with the zero ρ₀ = ½+it split out (IntegralConv/ZeroDist not edited):
`zsumR_recip_dist_le'` (the original proof never used its `L ≠ 0`), `norm_zInt_le'` (ρ ≠ ρ₀ instead), `windows_glue'`
(also records that a zero present at `X` is integrated from `X`).
