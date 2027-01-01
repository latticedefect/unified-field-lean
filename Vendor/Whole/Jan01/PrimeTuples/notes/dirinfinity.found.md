# DirInfinity.lean: what the tree already has (2027-01-01)

Targets: `RH.PrimeTuples.closure_stabilizers_eq_top_of_unramified` (a Galois cover of the line unramified over `∞` is generated
by its inertia over the finite points, no condition on the characteristic) and `RH.PrimeTuples.dir_stabilizer_infty` (the
stabilizer of a place over `t = ∞` of the cover of `∏ᵢ (gᵢ + t·v)` is trivial: `∞` is unramified).
Searched with `lean_tree_search` / `lean_local_search` over every folder: `dirFactor|dirCover`, `unramified at ∞|unramified
everywhere`, `simply connected|no unramified cover`, `Gauss … valuation`, `1 - C … * X`, `exists_eq_C_mul_monic_mul`,
`ValuationSubring inv_mem`, `separable_prod_X_sub_C_iff`, `roots tend to … infinity|∉ O_W`.

## Generation by inertia (part 1): the proof of `closure_stabilizers_eq_top`, with tameness replaced

| name | file | what it gives |
|---|---|---|
| `RH.PrimeTuples.closure_stabilizers_eq_top` | Vendor/Whole/Jan01/PrimeTuples/LineCover.lean:410 | the template: `H` = closure, `L = Fix H`, `e(w/K(t)) = 1` over the finite points, Riemann–Hurwitz on `L`; its only use of `htame` is to make `L / K(t)` tame over `∞` |
| `LineCover.ramificationIndex_le_fixedField` | LineCover.lean:375 | `Stab W ⊆ H ⇒ e(W/K(t)) ≤ e(W/Fix H)`; with `hinf` (`Stab W = 1` over `∞`) the hypothesis holds at every place, so `e(w/K(t)) = 1` at every place of `L` |
| `LineCover.ramificationIndex_eq_mul_restrict` | LineCover.lean:340 | `e(W/K(t)) = e(W/L) · e(W|_L / K(t))` |
| `LineCover.riemannHurwitz_line` | LineCover.lean:205 | `2 g_L − 2 = −2[L:K(t)] + Σᶠ (e_w − 1) deg w`, needs `(e_w : L) ≠ 0`, which is `1 ≠ 0` once every `e_w = 1` |
| `LineCover.isCurveOver_of_ratFunc`, `isScalarTower_intermediateField`, `IsGalois.tower_top_intermediateField`, `IntermediateField.fixingSubgroup_fixedField`, `finrank_eq_one_iff`, `fixingSubgroup_bot` | LineCover.lean, Mathlib | `L` is a curve, `Gal(M/L) = H`, `L = K(t) ⇒ H = ⊤` |
| `AlgebraicCurve.Place.exists_restrict_eq` | Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_exists_restrict_eq.lean | every place of `L` is below a place of `M` |

## `∞` is unramified in direction `v` (part 2)

| name | file | what it gives |
|---|---|---|
| `Ws14Port.exists_eq_C_mul_monic_mul_of_valuationSubring` (with `inv_mem_maximalIdeal_of_not_mem`, `map_red_eq_of_factorisation`) | Vendor/FLT/P2M/Sol/S_AlgebraicCurve_RationalFunctionField_mapDomain_eq_ord_div_map_of_primitive.lean:19–219 | **Gauss's lemma over a valuation subring, explicitly**: `P = c · ∏_{ρ ∈ O}(X − ρ) · ∏_{ρ ∉ O}(1 − ρ⁻¹X)`, the last factor `≡ 1` mod `m`, `c ∈ O` because the `deg Pint` coefficient of `Pint · Pout` is a unit. Stated for `L` algebraically closed and the roots as a multiset; restated here for the split `∏ₐ (X − ρᵢₐ)` of `hρ` in `M` (not algebraically closed), indexed by `Fin n` |
| `GenusBound.apply_mem_and_residue_eq` | Vendor/Whole/Jan01/PrimeTuples/GenusBound.lean:66 | a stabilizer element keeps `O_W` and residues |
| `GenusBound.eq_one_of_forall_root` (pattern), `AlgHom.ext_of_adjoin_eq_top`, `SplittingField.adjoin_rootSet` | GenusBound.lean:190, Mathlib | fixing every root of `dirPoly` forces `τ = 1` |
| `LineMonodromy.exists_eq_rho` (pattern) | Vendor/Whole/Jan01/PrimeTuples/LineMonodromy.lean:175 | a root of a factor is one of the `ρ i b` (restated for `dirFactor`) |
| `Polynomial.separable_prod_X_sub_C_iff'` | Mathlib FieldTheory/Separable.lean:318 | `∏_{a ∈ s}(X − f a)` separable ⇔ `f` injective on `s`: the integral roots have distinct residues |
| `ValuationSubring.mem_or_inv_mem`, `valuation_le_one_iff`, `valuation_lt_one_iff`, `IsLocalRing.residue_ne_zero_iff_isUnit`, `IsLocalRing.residue_eq_zero_iff` | Mathlib | `t ∉ O ⇒ t⁻¹ ∈ m`; `ρ ∉ O ⇒ ρ⁻¹ ∈ m`; a coefficient with residue `1` is a unit |
| `Polynomial.separable_map`, `natDegree_map_eq_of_injective`, `natDegree_finset_prod_X_sub_C`-type lemmas | Mathlib | `v̄` separable of degree `n − 1`, so `#{a : ρᵢₐ ∈ O} = n − 1` |

## Patterns that found nothing

- A statement that the family `f + t·v` (or any family) is unramified over `∞`, or that its roots at `∞` tend to the roots of `v`:
  none (only the route `dag/plans/2027-01-01_prime_tuples_small_characteristic.md` names it); proved here.
- A characteristic-free "a cover of the line unramified everywhere is trivial" / "the line is simply connected": none
  (LineCover's is the tame form); proved here from Riemann–Hurwitz.
- No other session's file uses `dirFactor`/`dirCover` yet (DirLift, DirMonodromy not on disk).
