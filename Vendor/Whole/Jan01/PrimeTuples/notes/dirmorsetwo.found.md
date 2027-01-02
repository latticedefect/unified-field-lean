# DirMorseTwo (part C2a): found-table, 2027-01-01

Part C2a of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md` ("Characteristic 2: the route"): `dir_good_lines_two`,
the Morse, one-collision and coprimality conditions along `v` in characteristic 2, `n ≥ 3`, `deg Φ ≤ 64 (m+1)² n²`.

Searched the whole disk (`lean_tree_search`, `lean_local_search`) by the mathematics: characteristic 2 (`ringChar F = 2`,
`CharP _ 2`, Berlekamp), square roots of polynomials with zero derivative (`expand`, `contract`, Frobenius on coefficients),
roots of `expand`, Hasse derivatives and root multiplicity (`hasseDeriv`, `taylor`, `natTrailingDegree`), the Wronskian
`g'v − gv'` along a direction. Nothing on disk treats the Morse conditions in characteristic 2 (the char-2 hits are elliptic
curves, Artin–Schreier sums, codes, quadratic extensions); every piece below is reused by name.

| what | Lean name | where | use here |
|---|---|---|---|
| the whole odd-characteristic part F | `dirW`, `dirW_add`, `dirW_map`, `derivative_dirW`, `dirW_natDegree`, `eval_v_ne_zero`, `deriv_eval_zero_of_W`, `res_eq_prod`, `E_eq`, `res_zero_of_not_separable`, `count_sub_dedup`, `card_toFinset_add_two_le`, `two_le_of_two_double`, `two_le_of_triple`, `coeff_*_mem`, `line_monic`, `dirLine_add_monic`, `coeff_dirLine`, `a_mem_of_coeff_mem`, `false_of_coeff_mem`, `gen_distinct`, `gen_coprime`, `Egen`, `GG`, `vGen`, `Egen_eval`, `GG_map_eval`, `vGen_map_eval`, `KK`, `aK`, `gK_eq`, `vK_eq`, `ιK_injective`, `aK_indep`, `genK_form`, `Egen_ne_zero`, `Egen_natDegree_le`, `Egen_coeff_le`, `genK_root`, `resGV_ne_zero`, `totalDegree_resGV_le`, `totalDegree_GG_coeff`, `totalDegree_vGen_coeff`, `totalDegree_coeff_mul_le`, `res_ne_zero_of_map`, `res_ne_zero_of_coprime`, `coprime_of_map_res`, `roots_C_mul_prod`, `C_mul_prod_ne_zero`, `exists_dir` | `PrimeTuples/DirMorse.lean` | every step that does not use `2 ≠ 0` is used as it is |
| where `2 ≠ 0` entered | `gen_nodup` (double root of `W` ⇒ triple root), `two_double_roots` (branch `n = 2` only), `two_lt_rootMultiplicity` | `PrimeTuples/DirMorse.lean` | replaced below |
| algebraic matroid | `ResNonzero.clF`, `no_small`, `mem_clF_of_mem`, `mem_clF_of_root`, `mem_clF_of_cubic`, `aeval_mem_clF`, `algebraMap_mem_clF`, `mem_of_mul_mem` | `ChowlaAll/ResNonzero.lean` | the generic lemmas |
| degrees | `totalDegree_det_le`, `sylvester_entry_le`, `totalDegree_resultant_le`, `totalDegree_natCast`, `totalDegree_coeff_derivative_le` | `ChowlaAll/Count.lean` | `deg Φ` |
| resultant ⇒ coprime with a formal degree | `isCoprime_of_resultant_ne_zero` | `ChowlaAll/NonSquare.lean` | `Res_X(W, U)` at `a` |
| `f' = 0` ⇒ `f = expand p (contract p f)` | `Polynomial.expand_contract` | Mathlib `Algebra/Polynomial/Expand.lean` | `E(s) = Ẽ(s²)` |
| contract and maps, expand and maps, `eval (expand)` | `map_contract`, `coeff_contract`, `map_expand`, `expand_eval` | Mathlib `Expand.lean` | specialisation |
| roots of `expand p f` over a perfect domain | `Polynomial.roots_expand` (`= p • f.roots.map (frobeniusEquiv R p).symm`) | Mathlib `FieldTheory/Perfect.lean` | `W = S²`, `E = R²` at the level of roots |
| algebraically closed ⇒ perfect | `IsAlgClosed.perfectRing` | Mathlib `IsAlgClosed/Basic.lean` | the instance for `roots_expand` |
| Hasse derivative, Taylor coefficients, multiplicity as trailing degree | `hasseDeriv_coeff`, `hasseDeriv_one'`, `hasseDeriv_zero'`, `natDegree_hasseDeriv_le`, `taylor_coeff`, `taylor_apply`, `rootMultiplicity_eq_natTrailingDegree`, `le_natTrailingDegree`, `coeff_eq_zero_of_lt_natTrailingDegree` | Mathlib `HasseDeriv.lean`, `Taylor.lean`, `RingDivision.lean`, `TrailingDegree.lean` | triple roots without dividing by `2` |

## The route taken

In characteristic 2, `P'' = 0` for every `P`, so `W = g'v + gv'` has `W' = P''v + Pv'' = 0`: `W = expand 2 (contract 2 W)`, and over
`F̄` every root of `W` has even multiplicity (`roots_expand`). So `E(s) = Res_X(W, g + s v) = κ ∏_{W(ρ)=0}(s + g(ρ)/v(ρ))` is a
square, `E' = 0`, `E = expand 2 Ẽ`, `Ẽ = contract 2 E ∈ F[a][t]` (no square roots of coefficients are needed: `Ẽ` has the
coefficients of `E`). `Ẽ(t) = κ ∏_{S(σ)=0}(t − τ_σ²)` with `τ_σ = g(σ)/v(σ)` over the roots of `S = √W`, and Frobenius is
injective, so `Ẽ` squarefree ⟺ `S` squarefree and the critical values distinct.

* **At a point off `Φ = 0`.** `Ẽ(a)` separable gives `E(a).roots = 2 • N`, `N` nodup; each root of `W` has multiplicity `≥ 2`,
  so two distinct roots of `W` with one value would give a root of `E(a)` of multiplicity `≥ 4`. A triple root `β` of
  `P_c = g + cv` is excluded by `U = D²g · v − g · D²v` (Hasse `D²`, the same for every `P_c`): at a double root `β`,
  `U(β) = v(β) · D²P_c(β)`, and `D²P_c(β) = 0` iff the multiplicity is `≥ 3` (Taylor). `Res_X(W, U)(a) ≠ 0` gives `U ≠ 0` on the
  roots of `W`. So every `P_c` has at most one repeated root, of multiplicity 2: `≥ n − 1` distinct roots. An inseparable
  `P_c` is a root `c` of `E(a)`, i.e. `c²` a root of `Ẽ(a)`; `Res(Ẽᵢ, Ẽⱼ)(a) ≠ 0` forbids two at one `c`.
* **Generically** (`K = Frac(F[a])^alg`): distinct roots of `W` have distinct values (two double roots: `gen_distinct`); a root
  of `W` is never a root of `v'` (else `g'(ρ) = 0` puts `a₁` over the other `aᵢ`, `n ≥ 3`); no root of `W` has multiplicity
  `≥ 4`: with `P_c = (X − ρ)² Q`, `W = (X − ρ)² (Q'v − Qv')` in characteristic 2, so `Q'(ρ) v(ρ) = Q(ρ) v'(ρ)` solves `q₀` from
  `ρ, q₁, …, q_{n−3}` (`n − 2` generators); `W, U` have no common root (triple root, `gen_distinct`); two shifts share no value
  (`two_double_roots` in its `n ≥ 3` branches, which never divide by `2`).
* `Φ = ∏ᵢ lc(Ẽᵢ) Res(Ẽᵢ, Ẽᵢ') Res_X(gᵢ, v) Res_X(Wᵢ, Uᵢ) ∏_{j≠i} Res(Ẽᵢ, Ẽⱼ)`, `deg ≤ m(12n² + 9n + 12mn²) ≤ 64(m+1)²n²`.
* `v` from `DirMorse.exists_dir` (`X^{n−1} − 1` if `n − 1` odd, `X^{n−1} − X` if `n − 1` even): any separable `v` of degree `n − 1` works.
* Why `n ≥ 3`: the `a₁` step and the `n = 2` branch of `two_double_roots` (`2d = −δ₁`); in degree 2 the two shifts with one
  linear coefficient are inseparable at one `c` (the route file's degree-2 obstruction).
