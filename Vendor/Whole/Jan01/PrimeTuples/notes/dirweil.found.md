# DirWeil.lean: what the tree and Mathlib already have (2027-01-01)

Part C of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`, `RH.PrimeTuples.dir_twisted_weil`:
`|N_τ − (Q + 1)| ≤ 2 g_M √Q` on `M = dirCover k g v` (splitting field of `∏ᵢ (gᵢ + t·v)` over `K(t)`), for every `Q = #k`.
Searched: `lean_local_search` (`dir_twisted_weil`, `weil_of_model`), `lean_tree_search` over every folder
(`dirTwistedCount|dir_twisted_weil|DirWeil`). Nothing on disk states the twisted Weil bound on `dirCover`; the only use of
`dirTwistedCount` is `DirClasses` (the class count). The model `TwistedWeil.twisted_weil` is read whole; its two general helpers
apply to `dirCover` unchanged. All oleans below are built (TwistedWeil 15:39, DirLift 16:34, DirCover 16:03).

## Family-independent: used as they are

| path:line | name | what it gives |
|---|---|---|
| Vendor/Whole/Jan01/PrimeTuples/TwistedWeil.lean:78 | `RH.PrimeTuples.TwistedWeil.descent` | `φ` a `Q`-Frobenius endomorphism of `M/K`, `K` alg. closed, `R` finite with `π R ⊆ R`, `π^d = 1` on `R`, `φ(π r) = r^Q` ⊢ finite `S`, `φ s = s^Q`, `S ⊆ span_K R`, `R ⊆ span_K S` (Galois descent, FLT `Submodule.span_fixedPoints_semilinear_eq_top`) |
| TwistedWeil.lean:56 | `RH.PrimeTuples.TwistedWeil.isIntegral_of_mem_span` | the `K`-span of elements integral over `E ⊆ M` is integral over `E` (`K/F` integral) |
| TwistedWeil.lean:252 | `RH.PrimeTuples.TwistedWeil.weil_of_model` | `t` transcendental, `φ = (·)^Q` on `t` and on `S` integral over `k⟮t⟯`, `K(t, S) = M` ⊢ `|#Fix(φ^*) − (Q+1)| ≤ 2 g_M √Q` (FLT zeta rationality + P2M RH for curves, geometric genus) |
| Vendor/Whole/Jan01/PrimeTuples/ChebotarevTwisted.lean:53 | `RH.PrimeTuples.comp_algEquiv_isIntegral` | `ψ ∘ τ` integral |
| ChebotarevTwisted.lean:59 | `RH.PrimeTuples.fixedPoints_restrictAlong_comp_algEquiv` | `Fix((ψ∘τ)^*) = {W : ψ^*W = τW}`: `dirTwistedCount` (same definition as `twistedCount`) is a fixed-point count |
| ChebotarevTwisted.lean:77 | `RH.PrimeTuples.isFrobeniusEndo_comp_algEquiv` | `ψ ∘ τ` is a Frobenius endomorphism |
| Vendor/Whole/Jan01/PrimeTuples/FrobeniusLift.lean:209 | `RH.PrimeTuples.FrobeniusLift.eval_prod_X_sub_C_self` | `ρ a` is a root of `∏_b (X − ρ b)` |
| Vendor/Whole/Jan01/PrimeTuples/FamilyCover.lean:54 | `RH.PrimeTuples.frobRat_X` | `frobRat t = t^Q`: `φ t = t^Q` |

## Family-specific: the `dirCover` analogues

| path:line | name | what it gives |
|---|---|---|
| Vendor/Whole/Jan01/PrimeTuples/DirCover.lean:30–49 | `dirFactor`, `dirPoly`, `dirCover`, `dirTwistedCount` | `dirFactor k g v i = gᵢ.map constMap + C t * v.map constMap`; `dirTwistedCount` is `twistedCount` word for word on `dirCover` |
| Vendor/Whole/Jan01/PrimeTuples/DirLift.lean:175 | `RH.PrimeTuples.DirLift.dirFactor_map` | `(gᵢ + t·v).map f = gᵢ^f + f(t)·v^f` |
| DirLift.lean:197 | `RH.PrimeTuples.DirLift.dir_algebraMap_mem_adjoin_X` | `K(t) ⊆ K⟮t⟯` inside `M` (replaces `FrobeniusLift.algebraMap_mem_adjoin_X`) |
| DirLift.lean:240 | `RH.PrimeTuples.DirLift.dirCover_induction` | a property of `K(t)`, the roots, sums, products holds on `M` (replaces `familyCover_induction`; gives `K(t, S) = M`) |
| DirLift.lean:182 | `RH.PrimeTuples.DirLift.dirFactor_monic` | `gᵢ + t·v` monic of degree `n` when `deg v < n`; **not used**: the statement has no degree hypothesis |

## The one change: roots of `gᵢ + t·v` are integral over `k⟮t⟯`

The model shows `P = gᵢ + t ∈ k⟮t⟯[X]` nonzero by its constant term (`t` transcendental). Here `P = gᵢ + t·v ∈ k⟮t⟯[X]`, and
no hypothesis on `gᵢ`, `v` is in the statement. Its image in `M[X]` is `dirFactor.map (L → M) = ∏ₐ (X − ρᵢₐ)` (by `hρ`, after
`dirFactor_map` and `(L → M) ∘ constMap = (k → M)`), which is monic (`Polynomial.monic_prod_of_monic`, `monic_X_sub_C`), hence
nonzero; so `P ≠ 0`, and `aeval ρᵢₐ P = eval ρᵢₐ (∏ (X − ρ)) = 0`. Over the field `k⟮t⟯`, algebraic is integral
(`IsAlgebraic.isIntegral`). No degree or coprimality hypothesis on `v` is needed.

## Mathlib

| name | what it gives |
|---|---|
| `Polynomial.monic_prod_of_monic`, `Polynomial.monic_X_sub_C`, `Polynomial.Monic.ne_zero` | `∏ₐ (X − ρᵢₐ) ≠ 0` |
| `Polynomial.map_add`, `Polynomial.map_mul`, `Polynomial.map_map`, `Polynomial.map_C`, `IsScalarTower.algebraMap_eq` | `P.map (k⟮t⟯ → M) = dirFactor.map (L → M)` |
| `Polynomial.eval_map_algebraMap` | `eval x (p.map (algebraMap R A)) = aeval x p` |
| `IsAlgebraic.isIntegral`, `IsScalarTower.of_algebraMap_eq` | integral over the field `k⟮t⟯`; `IsScalarTower k K M` as in TwistedWeil |
