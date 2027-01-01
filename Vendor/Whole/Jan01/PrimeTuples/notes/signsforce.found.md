# SignsForce.lean (Part 1 of PRODUCT.md): what was found before writing Lean

Target: `RH.PrimeTuples.eq_top_of_signs` (a subgroup of `S_nᵐ` onto every factor, with every sign character `∏_{i∈T} sign gᵢ`
nontrivial, is everything).

Route: induction on `m`, splitting off coordinate `0` (`Fin.cases`). No Goursat lemma is needed: with the tail projection `G'`
equal to `S_nᵐ` by induction and `N = {x | mulSingle 0 x ∈ G}` normal in `S_n`, either `N = ⊤` (then `G = ⊤`) or `N ≤ A_n`, and
then `sign (g 0)` factors through the tail (`MonoidHom.liftOfSurjective`) as a hom `S_nᵐ → ℤˣ`, which is `∏_{T'} sign`
(`MonoidHom.pi_ext` + `eq_sign_of_surjective_hom`); the character of `insert 0 (T'.map succ)` is then trivial on `G`.

## Mathlib (pin 0df444a3), `.lake/packages/mathlib/`

| path:line | name | statement | use |
|---|---|---|---|
| Mathlib/GroupTheory/SpecificGroups/Alternating/Simple.lean:88 | `Equiv.Perm.alternatingGroup_le_of_normal` | `5 ≤ Nat.card α → [N.Normal] → Nontrivial N → alternatingGroup α ≤ N` | proper normal `N ≤ A_n`, `n ≥ 5` |
| Mathlib/GroupTheory/SpecificGroups/Alternating.lean:205 | `Equiv.Perm.closure_three_cycles_eq_alternating` | `closure {σ \| IsThreeCycle σ} = alternatingGroup α` | a normal subgroup with a 3-cycle contains `A_n` (`n ≤ 4`) |
| Mathlib/GroupTheory/Perm/Cycle/Type.lean:297 | `Equiv.Perm.isConj_iff_cycleType_eq` | `IsConj σ τ ↔ σ.cycleType = τ.cycleType` | all 3-cycles conjugate (`IsThreeCycle` is `cycleType = {3}`, :624) |
| Mathlib/GroupTheory/Perm/Cycle/Type.lean:685 | `Equiv.Perm.isThreeCycle_swap_mul_swap_same` | `a ≠ b → a ≠ c → b ≠ c → IsThreeCycle (swap a b * swap a c)` | the commutator `σ t σ⁻¹ t` is a 3-cycle when `σ` has a cycle of length ≥ 3 |
| Mathlib/Algebra/Group/End.lean:540 | `Equiv.swap_apply_apply` | `swap (f x) (f y) = f * swap x y * f⁻¹` | same commutator |
| Mathlib/GroupTheory/Perm/Sign.lean:121 | `Equiv.Perm.closure_isSwap` | `closure {σ \| IsSwap σ} = ⊤` | normal subgroup with a swap is `⊤` |
| Mathlib/GroupTheory/Perm/Sign.lean:151 | `Equiv.Perm.isConj_swap` | `w ≠ x → y ≠ z → IsConj (swap w x) (swap y z)` | all swaps conjugate |
| Mathlib/GroupTheory/Perm/Sign.lean:389, 396 | `Equiv.Perm.sign_swap`, `IsSwap.sign_eq` | `sign (swap x y) = -1` | parity bookkeeping |
| Mathlib/GroupTheory/Perm/Sign.lean:430 | `Equiv.Perm.eq_sign_of_surjective_hom` | `Surjective s → s = sign` for `s : Perm α →* ℤˣ` | each coordinate of a hom `S_nᵐ → ℤˣ` is `1` or `sign` |
| Mathlib/GroupTheory/Perm/Support.lean:570, 585 | `two_le_card_support_of_ne_one`, `card_support_eq_two` | `f ≠ 1 → 2 ≤ #f.support`; `#f.support = 2 ↔ IsSwap f` | `n ≤ 4`: an odd `σ` with `σ (σ a) = a` is a swap |
| Mathlib/GroupTheory/Perm/Support.lean:255 | `Equiv.Perm.mem_support` | `x ∈ f.support ↔ f x ≠ x` | same |
| Mathlib/Algebra/Group/Conj.lean:84 | `isConj_iff` | `IsConj a b ↔ ∃ c, c * a * c⁻¹ = b` | conjugates stay in a normal subgroup |
| Mathlib/Algebra/Group/Subgroup/Basic.lean:925–941 | `MonoidHom.liftOfSurjective`, `liftOfRightInverse_comp_apply` | `{g // f.ker ≤ g.ker} ≃ (G₂ →* G₃)`, `(lift g) (f x) = g x` | factor `g ↦ sign (g 0)` through the tail |
| Mathlib/Data/Finset/NoncommProd.lean:430 | `MonoidHom.pi_ext` | homs out of `∀ i, M i` (any monoids) agreeing on `mulSingle` are equal | hom `S_nᵐ → ℤˣ` is a product of signs |
| Mathlib/Algebra/BigOperators/Pi.lean:117 | `MonoidHom.functions_ext` | same, needs `CommMonoid (M i)` | not usable (`S_n` not commutative) |
| Mathlib/Algebra/Notation/Pi/Basic.lean:36 | `Pi.mulSingle_eq_of_ne` | `i' ≠ i → mulSingle i x i' = 1` | pointwise computations |
| Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:49, 347 | `Finset.prod_insert`, `Finset.prod_eq_single` | | the final character |
| Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean:396 | `Finset.prod_map` | `∏ x ∈ s.map e, f x = ∏ x ∈ s, f (e x)` | tail characters |
| Mathlib/Data/Int/Order/Units.lean:31 | `Int.units_mul_self` | `u * u = 1` | `sign (g 0)² = 1` |
| (used in Mathlib/GroupTheory/HNNExtension.lean:165) | `Int.units_eq_one_or` | `u = 1 ∨ u = -1` | `ℤˣ` has two elements |
| Mathlib/GroupTheory/SpecificGroups/Alternating.lean:91 | `Equiv.Perm.mem_alternatingGroup` | `f ∈ alternatingGroup α ↔ sign f = 1` | |
| Mathlib/GroupTheory/Goursat.lean | `Subgroup.goursat` | | not needed: the route above avoids it |

## The tree

- `grep -rn "alternatingGroup_le_of_normal\|eq_sign_of_surjective_hom\|closure_three_cycles_eq_alternating"` over `Vendor Theorems
  Solutions Definitions Ports`: no hits. `liftOfSurjective` hits are ring/algebra versions (Stacks ports, FLT P2M), not used.
- `sh scripts/search_tree.sh find 'alternating'`, `find 'Goursat'`: no entry. `sh scripts/search_tree.sh 'normal subgroup of the symmetric group'`:
  no match. `sh scripts/search_tree.sh 'Perm.sign'`: 38 hits, all computations with `sign` on `Perm (Fin 3)`/`Fin k` (SU3Form, CascadeBoxes,
  TwinNode, TetTurns), none on subgroups of `S_nᵐ`.
- `grep -rn "Subgroup (.* → Equiv.Perm\|eq_top_of_signs\|Normal.*Perm"`: nothing (only additive lattices `AddSubgroup (Fin n → ℚ)`).
- `Vendor/Whole/Jan01/PrimeTuples/Monodromy.lean`: Galois-side lemmas (`gal_card_shift`, `galActionHom_bijective_of_perm`), no group theory of products.

## Helpers written here (patterns that found nothing)

- `normal_le_alternating`: proper normal subgroup of `Perm (Fin n)` lies in `A_n`, every `n` (searched: "normal subgroup" + "alternating",
  `alternatingGroup_le_of_normal` only for `5 ≤ card`; nothing for `n ≤ 4`, no classification of normal subgroups of `S_4`).
- `hom_eq_signProd`: every hom `(Fin m → Perm (Fin n)) →* ℤˣ` is `∏_{i∈T} sign (p i)` (searched "pi_ext", "functions_ext", "noncommPiCoprod":
  the ext lemma exists, the classification does not).
- `tailHom` (the projection `Fin (m+1) → S` to `Fin m → S`) and the induction step.
