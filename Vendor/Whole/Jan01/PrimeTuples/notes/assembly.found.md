# Assembly.lean: what the tree and Mathlib already have (2027-01-01)

Step 3b of `dag/plans/2027-01-01_prime_tuples_every_degree.md`, `RH.PrimeTuples.prime_tuples_every_degree`. Searched with
`lean_local_search` / `lean_tree_search` over the whole disk (every folder): `IsFrobeniusEndo`, `genusFF`, `card_of_cycleType`,
`IsCycle … support = univ`, `(n - 1).factorial`, `hmorse`, `roots.toFinset.card`, `double root`, `Morse`, `squarefree … discr`,
`isCoprime_iff_aeval`, `separable_prod`, `isUnit_discr_iff_isCoprime_derivative`, `schwartz_zippel`, `adjoin_rootSet`,
`ext_of_adjoin_eq_top`; read whole: `FamilyCover.lean`, `ChowlaMany/Many.lean`, `ChowlaAll/{Defs,Reduce,DiscrRoots,Specialize}.lean`,
`ChowlaAll/DiscrNonzero.lean` §Fam and `separable_of_eval_discr`, `ChowlaAll/NonSquare.lean` head, `PrimeTuples/{SignDiscr,Product,Monodromy}.lean`
(root permutations), `PRODUCT.md`, `notes/linemonodromy.found.md`, Mathlib `RingTheory/Polynomial/Morse.lean`.

## The split into lines and the bad lines (tree)

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Jan01/ChowlaAll/Defs.lean:34,38 | `RH.ChowlaAll.monicOf`, `fam` | `Xⁿ + Σ cᵢXⁱ`; `Xⁿ + Σ aᵢX^{i+1}` | the statement's `monicOf`; the line `fam n a + t` |
| Vendor/Whole/Jan01/ChowlaAll/Reduce.lean:81 | `sum_monicOf_eq` | `Σ_c φ(monicOf n c) = Σ_a Σ_t φ(fam n a + C t)` (ℤ-valued) | `primeTupleCount = Σ_a goodCount (fam n a + hᵢ)` |
| Vendor/Whole/Jan01/ChowlaAll/Reduce.lean:73 | `fam_add_C_monic` | `fam n a + C t` monic of degree `n` | each `gᵢ` monic of degree `n` |
| Vendor/Whole/Jan01/ChowlaMany/Many.lean:160 | `RH.ChowlaMany.monicOf_add` | `monicOf n c + g = monicOf n (c + coeffs g)`, `deg g < n` | pattern for the recentring at `hⱼ` |
| Vendor/Whole/Jan01/ChowlaMany/Many.lean:39 | `PhiMany n h` | `lc(D₀) Res(D₀, D₀') ∏ᵢ lc(D_{hᵢ}) Res(D₀, D_{hᵢ})` | the bad-line polynomial, one per centre `j`, shifts `h (j.succAbove l) − h j` |
| Vendor/Whole/Jan01/ChowlaMany/Many.lean:58 | `PhiMany_ne_zero` | `ringChar ≠ 2`, shifts nonzero of degree `< n` ⊢ `PhiMany ≠ 0` | input of `bad_card_le_many` |
| Vendor/Whole/Jan01/ChowlaMany/Many.lean:262 | `bad_card_le_many` | `#{a : PhiMany(a) = 0} ≤ 10 (k+1) n² q^{n−2}` (Schwartz–Zippel) | at `k + 1 = m` per centre; union over the `m` centres gives `10 m² n² q^{n−2}` |
| Vendor/Whole/Jan01/ChowlaMany/Many.lean:185–235 | proof of `inner_bound_many` | from `PhiMany(a) ≠ 0`: `D₀` separable (`isCoprime_of_resultant_ne_zero` + `resultant_map_map`), `D₀` coprime to each `D_{hᵢ}` | copied pattern: squarefree `D_j`, coprime `D_i, D_j` on a good line |
| Vendor/Whole/Jan01/ChowlaAll/Specialize.lean:48,95 | `Dgen_map_eval`, `Dgen_eval_point` | `((Dgen n h).map φ).eval s = discr ((famGen n + h).map φ + C s)` for every ring map `φ` | `D` at a point of `k̄`, with `φ = ι ∘ eval a'` |
| Vendor/Whole/Jan01/ChowlaAll/NonSquare.lean:21 | `isCoprime_of_resultant_ne_zero` | `Res ≠ 0` ⊢ coprime | as in `inner_bound_many` |
| Vendor/Whole/Jan01/ChowlaAll/DiscrRoots.lean:30 | `discr_add_C_eq` | `k̄` alg. closed, `g` monic, `g' ≠ 0` ⊢ `disc(g + s) = c ∏_{g'(ρ)=0} (g(ρ) + s)`, `c ≠ 0` | the Morse lemma: `D` is `c ∏ (X + g(ρ))` |
| Vendor/Whole/Jan01/ChowlaAll/DiscrNonzero.lean:268 | `separable_of_eval_discr` | generic `a` ⊢ `D` separable, via `D = C c · ∏ (X − C(−g(ρ)))` and `nodup_roots_iff_of_splits` | the converse direction is the Morse lemma here; its first half (`hDeq`) is copied |
| Vendor/Whole/Dec19/MordellWeil/Stoll/Mathlib/Polynomial.lean:109 | `Polynomial.Monic.isUnit_discr_iff_isCoprime_derivative` | monic ⊢ `IsUnit (discr g) ↔ IsCoprime g g'` | `¬ Separable ⇒ discr = 0` (as in `RH.TwinPrime.pellet`) for `hone` |

## The cover (tree, `FamilyCover.lean` and neighbours)

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Jan01/PrimeTuples/FamilyCover.lean | `familyFactor`, `familyPoly`, `familyCover`, `cycleClass`, `classCount`, `goodCount`, `badCount` | shared definitions | — |
| Vendor/Whole/Jan01/PrimeTuples/SignDiscr.lean:30 | `exists_perm_of_map_eq_prod` | `P.map = ∏ (X − C (v a))`, `v` injective ⊢ every `g : L ≃ₐ[K] L` permutes the `v a` | `τ ↦ (πᵢ)ᵢ` |
| Vendor/Whole/Jan01/PrimeTuples/Product.lean:146–166 | proof of `gal_card_prod` (`hΦinj`) | agreement on the roots ⊢ equality, `AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet Q)` | `Gal → S_nᵐ` injective, so `|G| = (n!)ᵐ` with `line_full` |
| Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndo.lean:41 | `AlgebraicCurve.IsFrobeniusEndo.isIntegral` | `IsFrobeniusEndo ℓ φ`, `ℓ ≠ 0` ⊢ `φ` integral | `hψi` for `frobenius_class_count`, `twisted_weil` |
| Vendor/P2M/Definitions/Def_AlgebraicCurve_Repartitions.lean:149 | `AlgebraicCurve.genusFF` | `: ℕ` | the genus in `genus_familyCover_le`, `twisted_weil` |

## Mathlib

| path:line | name | statement | use |
|---|---|---|---|
| FieldTheory/Galois/Basic.lean:109 | `IsGalois.card_aut_eq_finrank` | `Nat.card Gal = finrank` | `2g ≤ (m²n+1)|G|` |
| FieldTheory/SplittingField/Construction.lean:282 | `SplittingField.adjoin_rootSet` | roots generate | injectivity on roots |
| Algebra/Algebra/Subalgebra/Lattice.lean:880 | `AlgHom.ext_of_adjoin_eq_top` | — | same |
| GroupTheory/Perm/Centralizer.lean:714 | `Equiv.Perm.card_of_cycleType_singleton` | `#{g | cycleType g = {n}} = (n−1)! · C(card α, n)` | `#{n-cycles in S_n} = (n−1)!`, so `nᵐ · #C = |G|` |
| GroupTheory/Perm/Cycle/Type.lean:118,122,150 | `IsCycle.cycleType`, `card_cycleType_eq_one`, `sum_cycleType` | — | `IsCycle ∧ support = univ ↔ cycleType = {n}` |
| FieldTheory/IsAlgClosed/Basic.lean:251 | `Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed` | coprime ↔ no common root in `k̄` | `badCount ≤ m²n`; `hone` |
| FieldTheory/Separable.lean:206 | `Polynomial.separable_prod` | pairwise coprime, each separable ⊢ product separable | `badCount`: a bad `c` is a critical value or a collision |
| FieldTheory/Separable.lean:451 | `nodup_roots_iff_of_splits` | separable ↔ roots nodup (split) | Morse lemma |
| Algebra/Polynomial/Derivative.lean:485 | `pow_sub_one_dvd_derivative_of_pow_dvd` | `q^e ∣ p ⊢ q^{e−1} ∣ p'` | Morse lemma: a root of multiplicity `e` of `g + c` is a root of `g'` of multiplicity `≥ e − 1` |
| Algebra/MvPolynomial/SchwartzZippel.lean:192 | `MvPolynomial.schwartz_zippel_totalDegree` | — | through `bad_card_le_many` |

## Not in the tree (proved in `Assembly.lean`)

- The Morse lemma: `D(t) = disc(g + t)` squarefree over `k` ⊢ every `g + c`, `c ∈ k̄`, has `≥ n − 1` distinct roots (`hmorse`).
  The tree has only the opposite direction for generic `a` (`separable_of_eval_discr`, `no_double_crit`, `no_two_crit`).
- `D_i`, `D_j` coprime ⊢ not both `gᵢ + c`, `gⱼ + c` inseparable (`hone`).
- `badCount ≤ m² n`: a bad `c` is `−gᵢ(β)` with `gᵢ'(β) = 0` or `(gᵢ − gⱼ)(β) = 0`.
- `|G| = (n!)ᵐ`, `nᵐ · #C = |G|` from `line_full` and the root action.
- The arithmetic on one line and the sum over lines.

## Upstream (pending protocol)

`FrobeniusLift`, `FrobeniusClasses`, `GenusBound`, `TwistedWeil`, `LineMonodromy`: no olean on 2027-01-01 at the start; declared as
`<name>_pending` with `sorry` in `RH.PrimeTuples.Assembly`, exact statements of the brief, to be replaced by the imports as they build.

## Restart after the OOM crash (2027-01-01, ~15:30)

Every name in the tables above was checked by use: `Assembly.lean` elaborates against them in the LSP.
`FamilyCover`, `FrobeniusLift`, `FrobeniusClasses`, `GenusBound`, `LineCover`, `LineMonodromy` now have oleans and are real imports
(`exists_roots`, `familyCover_isGalois`, `familyCover_isCurveOver`, `familyCover_fg`, `line_full`, `frobenius_lift`,
`frobenius_class_count`, `genus_familyCover_le`, `GenusBound.{badSet, card_badSet_le, mem_badSet_of_not_separable,
derivative_ne_zero, eq_one_of_forall_root, exists_factor_root}`, `LineMonodromy.{blockHom, blockHom_spec, exists_eq_rho,
rho_injective}`, `FrobeniusLift.not_isCoprime_of_common_root`). Only `TwistedWeil` is still pending: `twisted_weil_pending`
(the brief's statement, `sorry`) until `TwistedWeil.olean` exists.

Proved in `Assembly.lean` (namespace `RH.PrimeTuples.Assembly`), all new:

| name | statement |
|---|---|
| `nodup_criticalValues` | `s ↦ disc(G + s)` separable ⊢ `[G(ρ) : G'(ρ) = 0]` nodup (simple critical points, distinct critical values) |
| `morse_of_nodup` | that ⊢ `deg G ≤ #roots(G + c) + 1` for every `c ∈ k̄` (`hmorse`) |
| `good_of_PhiMany` | `PhiMany(a) ≠ 0` ⊢ `D₀` separable, coprime to each `D_{hᵢ}` (the `inner_bound_many` pattern, without `char ≠ 2`) |
| `fam_add_eq`, `Dspec_eval`, `centre_data`, `good_line` | recentring at each `j`; `hmorse`, `hone` on a good line |
| `badCount_le` | `badCount g ≤ m² n` (`badSet ∪` collisions over `offDiag`) |
| `card_fullCycles`, `blockHom_injective`, `blockHom_surjective`, `mem_cycleClass_iff`, `card_cycleClass` | `|G| = (n!)ᵐ`, `#C = ((n−1)!)ᵐ` |
| `line_bound` | one good line: `|nᵐ A − q| ≤ (m²n+1)((n!)ᵐ + nᵐ + 1) √q` |
| `card_filter_add_right`, `primeTupleCount_eq` | translation of the bad set; `N = Σ_a goodCount (f_a + hᵢ)` |

`RH.PrimeTuples.prime_tuples_every_degree`, the fixed statement, is proved from these.

15:39: `TwistedWeil.olean` landed (`RH.PrimeTuples.twisted_weil`, the brief's statement). `twisted_weil_pending` deleted, the import
added, the real theorem used; the LSP gives `prime_tuples_every_degree` the axioms `propext, Classical.choice, Quot.sound`. Every
upstream file is now a real import; nothing is pending.
