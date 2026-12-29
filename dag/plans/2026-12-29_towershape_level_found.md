# Eichler–Selberg at every level n: found-table (2026-12-29)

Goal: `Vendor/Whole/Dec29/EichlerSelbergLevel/`, namespace `RH.EichlerSelbergLevel`: Kronecker–Hurwitz,
weights 4 and 6, and `τ(n)` at every `n ≥ 1`, from Popa–Zagier's `T̃_n` (arXiv 1711.00327, 1604.02822).

Searched with `rg --no-ignore -n` over `Vendor Theorems Definitions` (and `intake/`, `Ports/OpenaiErh/OAI` for the
Hecke and class-number names), by name, key number and object.

## Hits used by name

| path:line | name | statement | use |
|---|---|---|---|
| EichlerSelberg/Weights.lean:23–271 | `Mat`, `Tt`, `TtE`, `TtF`, `TtG`, `Er`, `Hr`, `T1r..T4r`, `sym`, `even_reduce` | PZ's `T̃` and its pieces as functions on all of `ℤ⁴` | unchanged at det `n` |
| EichlerSelberg/Support.lean:16–60 | `InBox`, `Boxed`, `bound_*` | every piece at det `n > 0` lies in the box of radius `n` | finiteness at det `n` |
| EichlerSelberg/HeckeOp.lean | `hk w p ξ`, `FinAt`, `hk_right/left/negArg/sym` | formal sums at any det `p ≠ 0` act on `V_w` | `hk w n Tt` at level `n` |
| EichlerSelberg/PropB.lean:192 | `trace_W_eq_trace_V` | `tr(T̃ | V_w) = tr(T̃ | W_w)`, even `w ≥ 2`, every `p > 0` | as is, at `p = n` |
| EichlerSelberg/PropB.lean:146,167 | `maps_B_A`, `maps_A_B` | `T̃` swaps `A`, `B`, every `p > 0` | as is |
| EichlerSelberg/TraceSide.lean:43 | `trace_hk` | `tr(hk w p ξ) = Φ w p ξ` | as is |
| EichlerSelberg/TraceSide.lean:160 | `Φ_Tt` | `Φ(T̃) = −Φ(E) + Φ(H)`, every `p > 0` | as is |
| EichlerSelberg/TraceSide.lean:416 | `Φ_E` | `Φ w p (sym Er) = 24 · weightedClassSum p w`, every `p > 0` | elliptic part at level `n` |
| EichlerSelberg/TraceSide.lean:431,483 | `Hr_support`, `Φ_H` (prime) | hyperbolic part at a prime | generalized: `Hr` at det `n` |
| EichlerSelberg/TraceSide.lean:100 | `Φ_sym`, `symTrace_neg` | `Φ(sym f) = 2Φ(f)` | as is |
| EichlerSelberg/PolyAction.lean:220 | `symTrace_cast` | `h_w(t, n)` from roots `l + m = t`, `lm = n` | `(d − a) h_w(a + d, ad) = d^{w+1} − a^{w+1}` |
| EichlerSelberg/Orbit.lean:174,205 | `orbit_principle`, `descent`, `os_*` | general `p ≠ 0` | as is |
| EichlerSelberg/PropA.lean:211–264 | `osz_S`, `osz_U`, `osz_T`, `osz_cd`, `osz_c0`, `zeta`, `bound_zeta`, `finAt_zeta`, `zeta_eval`, `os_zeta_neg` | every `p > 0` | as is |
| EichlerSelberg/PropA.lean:316,369 | `osz_upper`, `osz_lower` (prime) | orbit sums `12`, `−12` | generalized to `(a b; 0 d)`, `ad = n` |
| EichlerSelberg/HeckeA.lean:20–161 | `rawInf`, `Tinf`, `tauP`, `os_Tinf_upper`, `os_eta` (prime) | `T^∞_p` | generalized: `T^∞_n = Σ_{ad=n, b<d}` |
| EichlerSelberg/SlashA.lean:21–302 | `slashF*`, `Gsum`, `heckeA_fun`, `heckeA_poly`, `hk_eval`, `eq_of_eval_upper`, `eisP`, `hk_eisP` | prime | `slashF*`, `hk_eval`, `eq_of_eval_upper`, `eisP` as is; `heckeA_*`, `hk_eisP` at level `n` |
| EichlerSelberg/PeriodRel.lean:42,123 | `period_mem_W`, `hk_real` | general | as is |
| EichlerSelberg/Assemble.lean:46–150 | `reV`, `imV`, `real_split`, `mem_W_parts`, `eisP_coeff`, `trace_restrict_congr` | general | as is in the level assembly |
| EichlerSelberg/DimW.lean:98 | `finrank_W10 = 3`, method of `finrank_A10/B10` | | same method: `finrank W₂ = finrank W₄ = 1` |
| EichlerSelberg/EichlerInt.lean:50–190 | `cE`, `KE`, `eser`, `eichlerΔ`, `hasSum_eser`, `cE_hecke`, `gsum_eichlerΔ` (prime) | | `Δ̃` reused; Hecke at level `n` new |
| EichlerSelberg/PeriodDataDelta.lean:108–227 | `periodPolyΔ`, `period_eq_on_upper`, `coeff_odd_im`, `coeff_even_re`, `coeff_one_ne`, `coeff_two_ne`, `aΔ_eq_tau` | | reused unchanged in `PeriodData` at level `n` |
| Dec25/EichlerNew/Operators.lean | `RH.EichlerNew.trace_restrict_span`, `mapsTo_span` | trace on an eigenbasis span | level assembly |
| Dec18/TurokCmHartnollMp/HeckeTau.lean:336 | `RH.HeckeTau.hecke_eigen` | `τ(pn) + p¹¹ τ(n/p) = τ(p)τ(n)` | Hecke relation at every `n` |
| Dec18/TurokCmHartnollMp/DeltaEuler.lean:64,68 | `tau_mul_of_coprime`, `tau_prime_pow` | Mordell; `τ(p^e) = eulerCoeff` | Hecke relation at every `n` |
| Ports/OpenaiErh/OAI/.../Modularity/Euler.lean:28–61 | `eulerCoeff`, `eulerCoeff_add_two` | the recursion | `τ(p^k)τ(p^e) = Σ_j p^{11j} τ(p^{k+e−2j})` |
| WeilES/TraceClassSum.lean:30 | `weightedClassSum` | `Σ_{t² < 4n} h_w(t, n) H(4n − t²)`, every `n` | the statements |
| WeilES/DeuringSelberg.lean:88,101 | `hurwitzH`, `EichlerSelberg12` | `H = hurwitz12/12`; prime form | level form with the divisor term `λ₁₁(n)` |
| DeuringCount/PZReduction.lean:40–150 | `chiMinus12`, `minusTerm`, `hurMinus12`, `hurwitz12_eq_two_mul_hurMinus12` | `12H(D) = 2 · Σ_{F⁻}` | KH at level `n` |
| DeuringCount/PZTriangles.lean | `triW`, `plusW`, `minusW`, `plus_split`, `minus_split` (stated for all integers `c, d, f, g`) | cone identities | applied with `(Dc, Dd)` for the coset `(y x; 0 D)` |
| DeuringCount/PZTree.lean | `inTP`, `TP`, `mulT`, `mulT'`, `parentT`, `parentT'`, tree lemmas, `sum_TP_wt` (unscaled) | tree `T⁺` | tree lemmas reused; the telescoping redone with scale `D` |
| DeuringCount/PZCore.lean | `inTP_of_wt`, `inTP_of_wt_neg`, `pzCoset`, `khPrime` (prime, points `(r, p)`) | | generalized to the rational points `(x/D, y/D)` |
| HurwitzP2/Cosets.lean:27–171 (pointed out mid-run) | `Ar`, `exists_Ar_mul`, `Ar_mul_inj`, `card_det_eq_sum` | right cosets of det-`p` matrices (Mathlib `Matrix`, prime `p` only) | not used: the level-`n` Hermite form is written on `RH.EichlerSelberg.Mat` (`exists_coset`, `coset_unique`) |
| DeuringCount/ClassRelations.lean:34–45 | `classSum_zero`, `classRelation_two_proved`, `classRelation_four_proved` (prime) | | the level statements specialize to these |

## Planned lemmas: patterns that found nothing

| lemma | patterns searched (no hit outside the prime-only versions above) |
|---|---|
| `Hr` support / `Φ_H` at det `n` | `Hr_support`, `Φ_H`, `hyperbolic.*level`, `min d \(n / d\)`, `minDivSum`, `lambdaMin` |
| orbit sums of `ζ` on `(a b; 0 d)` | `osz_upper`, `zeta_one`, `zeta_p`, `os_zeta` (prime only) |
| `T^∞_n`, `Gsum` at level `n` | `Tinf`, `rawInf`, `Gsum`, `heckeA` (prime only) |
| `T̃_n(1 − X^w) = σ_{w+1}(n)(1 − X^w)` | `hk_eisP`, `eisP`, `sigma \(w \+ 1\)` |
| `dim W₂ = dim W₄ = 1` | `finrank_W2`, `finrank_W4`, `finrank_W6`, `finrank_W\b` |
| `τ(n)τ(N) = Σ_{d∣(n,N)} d¹¹ τ(nN/d²)` | `hecke_mul`, `heckeT_mul`, `T_mT_n`, `tau_mul_tau`, `\^ 11 \* tau`, `gcd m n\).divisors` (Mathlib, OAI `Euler.lean`, FLT `FormalHeckeOperators`: `T_p` only) |
| `Δ̃|T_n = τ(n) Δ̃` | `gsum_eichlerΔ`, `cE_hecke` (prime only) |
| Hermite normal form / right cosets `M_n/Γ` | `hermite`, `Hermite`, `cosetReps` (only `Γ₀(ℓ)` cosets at a prime), `upperTriangular.*coset` |
| scaled PZ triangles at `(x/D, y/D)` | `PZCoset`, `N12`, `wt`, `kPlus` (integer points only) |
| Kronecker–Hurwitz at every `n` | `kronecker.?hurwitz`, `class.?number.?relation`, `KHPrime`, `ClassNumberComb` (`intake/.../ClassNumberComb.lean`: kernel instances `n ≤ 5` only) |
