# A2 `BrightFringes.lean`: found-table (2027-01-01)

Searched the whole tree (`lean_tree_search`, `lean_local_search`) and Mathlib (`leansearch`, `loogle`) by the mathematics
before any Lean. What each step of the paper proof uses, and where it is.

| step | what is needed | found | where | use |
|---|---|---|---|---|
| GRH, Riesz form | `‖ψ₁(x+h,χ) − ψ₁(x,χ)‖ ≤ C(1+log(Q+1))²(h√y log²y + √h y^{3/4} + 1)`, every `χ ≠ 1`, one `C` | `RH.PrimesInAP.riesz_error_chi` | `Vendor/Whole/Dec26/PrimesInAP/DirichletRiesz.lean` | de-smoothed at `h = √m` (below) |
| RH for `ψ` | `|ψ(x) − x| ≤ C √x log² x`, `x ≥ 16` | `RH.PrimesInAP.psiAP_bound_uniform` at `Q = 1` (`residueClass` mod 1 is `Λ`) | `Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean` | principal character, `S₁ − T` |
| prime powers not prime to `q` | `Σ_{n ≤ y, (n,q)>1} Λ(n) ≤ 2 log(q+1) log y` | `RH.PrimesInAP.sumW_bad_le`, `badW` | same file | the `n` with `(n, q) > 1` |
| de-smoothing for complex weights | `|ψ(x,χ)| ≤ |Δψ₁|/h + h log(x+h)` | not in the tree for complex `χ` (`bound_of_riesz` is the squeeze for nonnegative weights); `PrimonGas/ChiSum.lean` has `ψ(x,χ) = O_χ(√x log²x)` through `psiAP`, which loses `φ(N)`; `DeepLine/ExplicitPull.psi_bound` is for primitive `χ` with a `q²` factor | — | proved here (`psiChi_bound`), from `riesz_error_chi`; arithmetic of `bound_of_riesz` and `RH.NFExplicit.sqrt_sqrt_mul_le` reused |
| orthogonality of characters | `Σ_χ χ(a⁻¹)χ(b) = φ(q)[a = b]` | `DirichletCharacter.sum_char_inv_mul_char_eq`; `card_eq_totient_of_hasEnoughRootsOfUnity` | Mathlib | expansion of `e(m/q)` and Gauss-sum Parseval |
| `conj χ = χ⁻¹` | `star (χ a) = χ⁻¹ a` | `MulChar.star_apply'` | Mathlib | Parseval |
| additive character | `e(j/q)` on `ZMod q` | `ZMod.stdAddChar`, `ZMod.stdAddChar_coe` | Mathlib | `e(na/q) = ψ_q(n a)` |
| Gauss sums, size | `|τ(χ)| ≤ √q` for every `χ` mod `q` | Mathlib has `gaussSum_mul_gaussSum_eq_card` only over fields / primitive (`gaussSum_mulShift_of_isPrimitive`); imprimitive reduction not in the tree | — | replaced by Parseval `Σ_χ |τ(χ)|² = φ(q)²` and Cauchy–Schwarz `Σ_χ |τ(χ)| ≤ φ(q)^{3/2}` (Mathlib `sq_sum_le_card_mul_sum_sq`), proved here; gives the same `√φ(q) ≤ √q` |
| `τ(χ₀) = μ(q)` (Ramanujan's sum at 1) | sum of primitive `q`-th roots of unity | not in Mathlib or the tree (`ramanujanSum` in `Defs` is the divisor form; `intake/raw/lattice_collab/.../MixedCellIdentities.lean` has `ramSum` and the Möbius helpers `sum_moebius_gcd_divisors`, `sum_Icc_gcd_divisors_comm`, `sum_filter_dvd_Icc`) | intake (not importable) | those three helpers ported by hand; `Σ_{m ≤ M} e(m/M) = [M = 1]` from `IsPrimitiveRoot.geom_sum_eq_zero` |
| partial summation | `|Σ cₙ e(nβ)| ≤ (1 + 2π|β|x) max |Σ_{n≤t} cₙ|` | Mathlib `Finset.sum_range_by_parts`; the tree's Abel summations are integral forms (`CombFloor`, `FamilyDoor`) | — | proved here by induction (`abel_ee`), with `Real.norm_exp_I_mul_ofReal_sub_one_le` |
| Dirichlet approximation | `∃ j k, 0 < k ≤ N, |kα − j| ≤ 1/(N+1)` | `Real.exists_int_int_abs_mul_sub_le` | Mathlib | `faint_background` |
| reduced fraction | `j = j'g, k = k'g, gcd(j',k') = 1` | `Int.exists_gcd_one'`, `Int.isCoprime_iff_gcd_eq_one` | Mathlib | `faint_background` |
| totient lower bound | `φ(n) ≫ √n` | `le_totient_mul_log` (`n ≤ φ(n)(2 log n + 1)`) in `Ports/GrhCompact/Lib/General/Analysis/OstrowskiTaussky.lean`; its import `Lib.General.LinearAlgebra.Base` resets global instance priorities, so not imported | GrhCompact | `2 φ(n)² ≥ n` proved here from Mathlib's `Nat.totient_mul_prod_primeFactors`, `Nat.prod_primeFactors_dvd` |
| `e` basics | `e(s+t) = e(s)e(t)`, `|e(t)| = 1` | `RH.AlmostEveryGap.Fringes.ee_add` (A1, built) | `Fringes.lean` | not imported (task fixes imports to `Defs`, `PrimesInAP`); restated in `BrightFringes` namespace |
