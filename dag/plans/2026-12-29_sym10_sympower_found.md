# Sym^k of a 2x2 matrix: found-table (2026-12-29)

Target: `Vendor/Whole/Dec29/SymPower/` (namespace `RH.SymPower`): `symPow k : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (k+1)) (Fin (k+1)) R`,
`symPowGL`, continuity, `trace_symPow = symTraceR k tr det`, `charpoly_symPow = ∏ (X − C(αⁱβ^{k−i}))`, the weight-0 twist
`(det)⁻¹^m • symPow`, its `GL` hom, charpoly and trace. Feeds `Sym10PointSide.lean`'s `ρ` (character `χ₁₀` of `σ`).

Searched: `rg --no-ignore -n` over `Vendor Theorems Definitions Ports/AxiomWeil .lake/packages/mathlib` for `symPow`, `SymPow`,
`symTrace`, `symTraceR`, `symmetricPower`, `SymmetricPower`, `sym_pow`, `Sym10`, `Sym¹⁰`, `charpoly` with `triang`/`prod`/`upper`,
`BlockTriangular`, `IsUpperTriangular`, `upper triangular`, `trace_units_conj`, `charpoly_units_conj`, `continuous_eval`,
`Units.continuous_iff`, `GeneralLinearGroup.scalar`.

## Found

| path:line | name | statement | use |
|---|---|---|---|
| `Vendor/Whole/Dec18/TurokCmHartnollMp/LefschetzTau.lean:33` | `RH.LefschetzTau.symTrace` | `ℕ → ℤ → ℤ → ℤ`, `h₀ = 1, h₁ = a, h_{k+2} = a h_{k+1} − q h_k` | target of `symTraceR_intCast` (joins file) |
| `Vendor/Whole/Dec29/EichlerSelberg/PolyAction.lean:24` | `RH.EichlerSelberg.actL` / `actLT` | `P ↦ Σ_j p_j (aX+b)^j (cX+d)^{w−j}` on `degreeLT ℂ (w+1)`, over `ℂ` | **join**: `toMatrix monoBasis (actLT w M) = symPow w Mᵀ`; same coefficient formula, transposed convention |
| `…/PolyAction.lean:108` | `actL_mul` | `actL w (M*N) P = actL w N (actL w M P)` for `det M, det N ≠ 0`, `deg P ≤ w`, over `ℂ` (evaluation at infinitely many points) | our `map_mul` holds over every commutative ring with no `det` hypothesis; the join removes `det ≠ 0` from `actLT_mul` |
| `…/PolyAction.lean:228` | `trace_actLT` | `trace (actLT w M) = symTrace w t n` for `det M ≠ 0` over `ℂ` (triangularise by `g = !![l − M₁₁, 1; M₁₀, 0]`) | same triangularisation used here, over any field; join gives it for every `M` |
| `…/PolyAction.lean:197` | `trace_actLT_triangular` | `M₁₀ = 0 → trace = Σ M₀₀ⁱ M₁₁^{w−i}` | model for the triangular diagonal |
| `…/PolyAction.lean:220` | `symTrace_cast` | `l + m = t, l m = n → (symTrace w t n : ℂ) = Σ lⁱ m^{w−i}` | reproved over any `CommRing` for `symTraceR` (`symTraceR_add_mul`) |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/RankinPower.lean:48` | `RH.RankinPower.symTrace_eq_symSum` | `(symTrace k t q : R) = symSum α β k` over `CommRing R` | same identity for integer `symTrace`; ours is for `symTraceR` |
| `Vendor/Whole/Dec29/WeilFamily/Sym10PointSide.lean:46` | `RH.WeilFamily.symTraceR`, `symTraceR_intCast` | the recursion over any `CommRing`; cast of `symTrace` | imports the AxiomWeil port: redefined here (same recursion), `symTraceR_intCast` reproved; consumer `pointSum_eq_sym10PointSum` needs `ρ` with `trace ρ g = χ₁₀ g` |
| `…/Sym10PointSide.lean:60` | `trace_pow_fin_two` | `Tr(M^m) = powSum t P m` (Cayley–Hamilton) | port file; not needed |
| `Vendor/Whole/Dec29/TauWeilII/TauTrace.lean:96` | `pointSum` lemmas | take `ρ : π₁ →* GL (Fin r) ℚ_[ℓ]` with `Continuous ρ` | why `continuous_symPowGL` / `continuous_twistSymPowGL` are stated on `GL` with the units topology |
| `Vendor/Whole/Dec22/HartnollAdelic/SymPowerDoor.lean:42` | `RH.BilliardBound.symTrace` | `Σ α^{k−j} β^j` over `ℂ` | the same sum, reversed index |
| `Vendor/Whole/Dec27/Collatz/Holonomy.lean:83` | `upper_pow` | powers of `!![a, b; 0, d]` over `ℤ` | not needed |
| `Ports/AxiomWeil/StacksFrontier/LinearAlgebra/SymmetricPower/Presentation.lean:120` | `SymPow.symMap`, `symMap_comp` | functorial `Sym^n` of modules | port (heavy): not imported; ours is the matrix in the monomial basis |
| `…/SymmetricPower/MonomialBasis.lean` | `SymPow.basisSymmetricPower` | monomial basis of `Sym^n` from `MvPolynomial.basisHomogeneousSubmodule` | port: not imported |
| Mathlib `LinearAlgebra/Matrix/Charpoly/Basic.lean:175` | `Matrix.charpoly_map` | `(M.map f).charpoly = M.charpoly.map f` | base change `K → L` |
| Mathlib `…/Charpoly/Basic.lean:202` | `Matrix.charpoly_of_isUpperTriangular` | `IsUpperTriangular M → charpoly = ∏ (X − C (M i i))` | `symPow` of an upper triangular `T` is lower triangular: use its transpose |
| Mathlib `…/Charpoly/Basic.lean:167` | `Matrix.charpoly_transpose` | `Mᵀ.charpoly = M.charpoly` | with the above |
| Mathlib `…/Charpoly/Basic.lean:285` | `Matrix.charpoly_units_conj` | `(U N U⁻¹).charpoly = N.charpoly` | conjugation invariance |
| Mathlib `LinearAlgebra/Matrix/Trace.lean:194` | `Matrix.trace_units_conj` | `trace (U N U⁻¹) = trace N` | conjugation invariance |
| Mathlib `RingTheory/MvPolynomial/Homogeneous.lean:216` | `MvPolynomial.IsHomogeneous.coeff_eq_zero` | `d.degree ≠ n → coeff d φ = 0` | the homogeneous decomposition behind `map_mul` |
| Mathlib `Data/Finsupp/Weight.lean:225` | `Finsupp.degree_eq_sum` | `d.degree = Σ i, d i` | same |
| Mathlib `Topology/Algebra/MvPolynomial.lean:28` | `MvPolynomial.continuous_eval` | `Continuous fun x ↦ eval x p` | continuity: entries are a universal polynomial evaluated at `g` |
| Mathlib `Topology/Algebra/Constructions.lean:155` | `Units.continuous_iff` | continuity into `Mˣ` = of `val` and of `val ∘ inv` | `GL` continuity, no continuity of inversion in `K` needed |
| Mathlib `LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean:55` | `Matrix.GeneralLinearGroup.scalar` | `Rˣ →* GL n R` | the twist |
| Mathlib `LinearAlgebra/TensorPower/Symmetric.lean` | `SymmetricPower` (`Sym[R]^n M`) | quotient of `PiTensorProduct`; no matrices, no basis | not used |

## Patterns that found nothing

- No matrix-valued `Sym^k` of a `2 × 2` matrix (any name: `symPow`, `SymPow`, `symMatrix`, `binaryForm`, `sym_pow`) in
  `Vendor`, `Theorems`, `Definitions`; none in Mathlib.
- No `charpoly` of a symmetric power anywhere in the tree or Mathlib.
- No continuity statement for any `Sym^k` / twisted representation into `GL (Fin r) ℚ_[ℓ]` in the tree (the `TauTrace`
  lemmas take `Continuous ρ` as hypothesis).
- No light (port-free) `symTraceR` over a general commutative ring: the only one is in `Sym10PointSide.lean` (port).

## Plan

`SymPower/SymPower.lean` (Mathlib only): entries are coefficients of `X^i Y^{k−i}` in the image of `X^j Y^{k−j}` under
the substitution `X ↦ g₀₀X + g₁₀Y, Y ↦ g₀₁X + g₁₁Y` in `MvPolynomial (Fin 2) R`; `map_mul` from composition of the
substitutions plus the homogeneous decomposition; naturality in ring maps; continuity through the universal matrix;
triangularisation over a field (the `PolyAction` conjugator); trace over a commutative ring through the universal matrix
in `AlgebraicClosure (FractionRing ℤ[gᵢⱼ])`. `SymPower/Joins.lean`: `symTraceR_intCast` and the `PolyAction` join.
