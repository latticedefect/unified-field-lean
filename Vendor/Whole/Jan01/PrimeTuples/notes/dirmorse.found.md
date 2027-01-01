# DirMorse (part F): found-table, 2027-01-01

Searched the whole disk (`lean_tree_search`, `lean_local_search`) by the mathematics: `dirLine`, Morse / critical values,
the Wronskian `g'v − gv'`, resultants along a direction (`C c * v`, `Res_X`), coefficients of `∏(X − r)` in the field of the
roots (Vieta, `esymm`), the algebraic matroid (`AlgebraicIndependent.matroid`, `matroid_closure_eq`), root multiplicity by
derivatives. Nothing on disk treats lines `g + t v` with `v ≠ 1`; every piece below is reused by name.

| what | Lean name | where | use here |
|---|---|---|---|
| base points `Xⁿ + Σ_{j<n−1} aⱼ Xʲ` | `RH.PrimeTuples.dirLine` | `PrimeTuples/DirCover.lean` | the statement |
| few generators (matroid) | `RH.ChowlaAll.card_le_of_isAlgebraic_adjoin` | `ChowlaAll/DiscrNonzero.lean` | via `no_small` |
| closure as a subfield, `n − 1` independent in `≤ n − 2` generators is impossible | `ResNonzero.clF`, `no_small`, `mem_clF_of_mem`, `mem_clF_of_root`, `mem_clF_of_cubic`, `aeval_mem_clF`, `algebraMap_mem_clF`, `mem_of_mul_mem` | `ChowlaAll/ResNonzero.lean` | every generic lemma |
| generic point in `K = (Frac F[a])^alg`, independence | pattern of `resultant_ne_zero_generic`, `Dgen_zero_separable` | `ChowlaAll/ResNonzero.lean`, `DiscrNonzero.lean` | `Φ ≠ 0` |
| `Res = lc^n ∏ g(α)` over the roots | `Polynomial.resultant_eq_prod_eval` | Mathlib `Resultant/Basic.lean` | `E(s) = Res_X(W, g + s v)` as a product |
| `Res = 0 ↔ not coprime`, `Res ≠ 0` from coprime, map | `resultant_eq_zero_iff`, `resultant_ne_zero`, `resultant_map_map` | Mathlib | certificates |
| nonzero resultant ⇒ coprime (formal degree) | `RH.ChowlaAll.isCoprime_of_resultant_ne_zero` | `ChowlaAll/NonSquare.lean` | specialisation |
| degree of a determinant / Sylvester entries | `totalDegree_det_le`, `sylvester_entry_le`, `totalDegree_resultant_le`, `totalDegree_coeff_derivative_le`, `jsymm`, `coeff_le_jdeg`, `jdeg_C_le`, `jdeg_X` | `ChowlaAll/Count.lean` | `deg Φ ≤ 16(m+1)²n²` |
| good-line pattern (lc, Res(D, D'), Res(D, D_h) at `a`) | `RH.PrimeTuples.Assembly.good_of_PhiMany` | `PrimeTuples/Assembly.lean` | adapted to `E_i` |
| Morse from distinct critical values (`v = 1`) | `Assembly.morse_of_nodup`, `nodup_criticalValues` | `PrimeTuples/Assembly.lean` | adapted: a root of multiplicity `e` of `g + cv` is a root of `W = g'v − gv'` of order `≥ e − 1` |
| `(X−β)^{e−1} ∣ P'` | `Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd` | Mathlib | Morse |
| order `≥ 3` from `P = P' = P'' = 0`, `2 ≠ 0` | `Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors` | Mathlib `FieldDivision.lean` | no double root of `W` |
| Wronskian | `Polynomial.wronskian` (`W = wronskian v g`) | Mathlib `Wronskian.lean` | not needed by name |

## The route taken (Carmon–Rudnick §3–4 along `v`, in a form that needs no rank computation)

* `W = g'v − gv'` has degree `2n − 2` and leading coefficient `lc v` in every characteristic; `W = P'v − Pv'` for every
  `P = g + cv`. `E(s) = Res_X(W, g + s v) = lc(v)ⁿ ∏_{W(ρ)=0} (g(ρ) + s v(ρ))`, and with `g, v` coprime `v(ρ) ≠ 0`.
* Generic Morse, one line: over `K`, `P_s = g + s v` is monic of degree `n`, its coefficients lie in `F(roots of P_s)`, and
  `(a, s)` is an affine image of them; so `n − 1 ≤ #(distinct roots)`. A double root of `W` would give `P_s = P_s' = P_s'' = 0`
  (order 3, `char ≠ 2`), two roots of `W` with one value would give two double roots: both leave `≤ n − 2` distinct roots.
* Shared value of two shifts: `P` has a double root `ρ`, `P + δ` (`δ = hⱼ − hᵢ ≠ 0`) a double root `σ`. Write
  `P = (X − ρ)² Q`: `ρ = σ` puts `ρ` in `F^alg` and the coefficients in `F(q₀..q_{n−3})`; `ρ ≠ σ` solves `q₀, q₁` from
  `Q(σ), Q'(σ)` (`n ≥ 4`), or gives a cubic for `σ − ρ` (`n = 3`), or `σ − ρ = −δ₁/2` (`n = 2`).
* `v = X^{n−1} − 1` if `(n − 1 : F) ≠ 0` (so `X − 1` at `n = 2`), `X^{n−1} − X` if `p ∣ n − 1` (then `n ≥ 3`, `v' = −1`):
  separable of degree `n − 1` (`DirMorse.exists_dir`).

## Lean names in `DirMorse.lean`

`dirW`, `dirW_natDegree`, `res_eq_prod`, `E_eq`, `morse_dir`, `res_zero_of_not_separable` (over any algebraically closed
field); `gen_distinct`, `gen_nodup`, `two_double_roots`, `gen_cross`, `gen_coprime` (the generic point); `Egen`, `Egen_eval`,
`genK_form`, `Egen_res_deriv_ne_zero`, `Egen_res_ne_zero`, `resGV_ne_zero` (`Φ ≠ 0`); `dirPhi`, `dirPhi_totalDegree_le`
(`≤ 12 m (m+1) n² + 5 m n ≤ 16 (m+1)² n²`); `spec_one` (at a point off `Φ = 0`); `RH.PrimeTuples.dir_good_lines`.
