# DirGenus.lean: what the tree already has (2027-01-01)

Target: `RH.PrimeTuples.dir_genus_le` (part D2 of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`):
`2 g(M) ≤ 2 m² n [M : K(t)]` for `M` the splitting field of `∏ᵢ (gᵢ + t·v)` over `K(t)`, `K = k̄`, `char k ≠ 2`.
Searched with `lean_tree_search` / `lean_local_search` over every folder: `placeInfty X`, `ord_placeInfty`, `two_ne_zero`,
`IsSwap.sign`, `stabilizer.*≤ 2`, `dir_genus`, `dirBadSet`, `derivative u * v - u * derivative v`, `g'v − gv'`,
`stabilizer.*transposition`, plus the found-tables `genus.found.md`, `dirinfinity.found.md`, `dirmonodromy.found.md`, `dirlift.found.md`.

## Riemann–Hurwitz and the places of the line (used as in GenusBound)

| name | file | used for |
|---|---|---|
| `LineCover.riemannHurwitz_line` | Vendor/Whole/Jan01/PrimeTuples/LineCover.lean | `2g − 2 = −2N + Σᶠ_W (e_W − 1) deg W`, given `(e_W : M) ≠ 0` for every `W` |
| `LineCover.card_stabilizer_eq`, `placeAction`, `smul_place_def`, `inertiaDeg_eq_one_of_deg_eq_one` | same file | `e_W = #Stab_G W` (deg `W` = 1); the action on places; `f = 1` |
| `Place.sum_ramificationIndex_mul_inertiaDeg`, `Place.mem_fiber`, `Place.restrict_mem_fiber`, `finsum_eq_sum_of_support_subset`, `Finset.sum_biUnion` | Vendor/FLT/Theorems, Mathlib | `Σ_{W | c} (e_W − 1) ≤ N` per fibre; the finite sum over the branch fibres (GenusBound's block, reused word for word) |
| `P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty` | Vendor/FLT/Theorems/Thm_AlgebraicCurve_RationalFunctionField_eq_placeOfPoint_or_eq_placeInfty.lean | every place of the line is `t = c` or `∞` |
| `AlgebraicCurve.RationalFunctionField.ord_placeInfty_X` | Vendor/FLT/Theorems/Thm_AlgebraicCurve_RationalFunctionField_ord_placeInfty_X.lean (built) | `ord_∞ t = −1`; with `Place.ord_restrict` (`ord_W = e · ord_{W|}`) and `P2M.Dup.AlgebraicCurve.Place.mem_iff_ord_nonneg`: over `∞`, `t ∉ O_W` |
| `GenusBound.residue_X_of_restrict_eq` | Vendor/Whole/Jan01/PrimeTuples/GenusBound.lean | over `t = c`: `t ∈ O_W` with residue `c` |

## The family along `v` (built, standard axioms)

| name | file | used for |
|---|---|---|
| `dir_stabilizer_infty` | Vendor/Whole/Jan01/PrimeTuples/DirInfinity.lean | over `∞` the stabilizer is trivial, so `e_W = 1` |
| `DirMonodromy.dir_exists_residues` | Vendor/Whole/Jan01/PrimeTuples/DirMonodromy.lean | at `W` with `t ∈ O_W`: residues `f` of the roots of each block, `gᵢ + c·v = ∏(X − f a)`, kept by the stabilizer (used for tameness) |
| `DirMonodromy.finLift`, `map_subtype_finLift`, `map_residue_finLift`, `dir_root_mem` | same file | the same residue statement with the `c` of `W.restrict = placeOfPoint c` given (re-run of `dir_exists_residues`' proof, 20 lines, for the unramified points) |
| `DirMonodromy.blockHom`, `blockHom_spec`, `exists_eq_rho` | same file | `G →* ∏ᵢ Sym(Fin n)`, `τ(ρᵢₐ) = ρᵢ,(blockHom τ i a)`; a root of `gᵢ + t·v` is some `ρᵢb` |
| `LineMonodromy.perm_eq_one_or_isSwap`, `perm_eq_one_of_injective`, `card_roots_le_card_image` | Vendor/Whole/Jan01/PrimeTuples/LineMonodromy.lean | on each block the stabilizer acts as `1` or a transposition (`hmorse`); as `1` when the residues are distinct |
| `dir_exists_roots` | Vendor/Whole/Jan01/PrimeTuples/DirLift.lean | the enumeration `ρ` of the `m n` distinct roots |
| `DirLift.W_ne_zero` | same file | `W_i = gᵢ'v − gᵢv' ≠ 0` in every characteristic (leading coefficient `lc v`) |
| `dirW`, `dirW_natDegree` | Vendor/Whole/Jan01/PrimeTuples/DirMorse.lean | the same `W` with `deg W = 2n − 2`: not imported (being written, not built); the bound `natDegree W_i ≤ 2n − 2` is re-proved from `natDegree_sub_le`, `natDegree_mul_le`, `natDegree_derivative_le` |
| `GenusBound.mem_badSet_of_not_separable`, `card_badSet_le` (model) | Vendor/Whole/Jan01/PrimeTuples/GenusBound.lean | the pattern for the bad set along `v`: `c = −gᵢ(ρ)/v(ρ)`, `ρ` a root of `W_i` (`isCoprime_iff_aeval_ne_zero_of_isAlgClosed`, `FrobeniusLift.not_isCoprime_of_common_root`, Vendor/Whole/Jan01/PrimeTuples/FrobeniusLift.lean:214, for `v(ρ) ≠ 0`) |

## Group theory (Mathlib)

| name | used for |
|---|---|
| `Equiv.Perm.sign`, `Equiv.Perm.IsSwap.sign_eq`, `MonoidHom.finset_prod_apply`, `Pi.evalMonoidHom` | `χ(τ) = ∏ᵢ sign(τ on block i)`, a hom `G → ℤˣ`; on the stabilizer of a finite place `χ(τ) = −1` unless `τ = 1` (`hmorse`, `hone`), so it is injective there |
| `MonoidHom.finsetProd_apply` (current name; `finset_prod_apply` is its alias), `units_ne_neg_self` | `χ` as a product of homs; `−1 ≠ 1` in `ℤˣ` |
| `Nat.card_le_card_of_injective`, `Fintype.card_units_int` | `#Stab ≤ #ℤˣ = 2`, so `e_W ∈ {1, 2}` |
| `Ring.two_ne_zero` | `ringChar k ≠ 2 ⇒ (2 : k) ≠ 0`, moved to `M` by the injective `k → M`: tameness |
| `SplittingField.adjoin_rootSet`, `AlgHom.ext_of_adjoin_eq_top` | an automorphism fixing every root is `1` |

## Patterns that found nothing

- A bound `#Stab ≤ 2` / `e ≤ 2` for covers whose inertia is a transposition: none; proved here by the block sign.
- A genus bound for the family along `v` (`dir_genus`, `dirBadSet`): none.

## The proof, as written

Tame: `e_W = #Stab_G W ≤ 2` (over `∞` trivial; over a finite point the block sign is injective), `p ≠ 2`. Riemann–Hurwitz.
Over `∞` and over `t = c` with every `gᵢ + c·v` separable, `e_W = 1`: only the fibres over `dirBadSet` (the values `−gᵢ(ρ)/v(ρ)`,
`W_i(ρ) = 0`, at most `m (2n − 2)`) contribute, each at most `N`. So `2g ≤ m(2n − 2) N ≤ 2m²n N`. The collisions between
two blocks (`gᵢ + c·v`, `gⱼ + c·v` sharing a root) do not ramify: the stabilizer keeps each block, so it needs only each
factor separable.
