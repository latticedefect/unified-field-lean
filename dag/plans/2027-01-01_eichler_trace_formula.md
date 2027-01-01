# Eichler's trace formula for the Brandt matrices at prime level: paper proof and parts

**Status 2027-01-01: PROVED.** Every part is proved and assembled in `Vendor/Whole/Jan01/EichlerTrace/` (40 files, 9 831 lines; `Axioms.lean`: 18 main theorems on propext, Classical.choice, Quot.sound; `Lepton.lean`: `Tr B₅² = 136, 124, 178, 200` at 167, 197, 263, 349). Joins record §807. The size estimates below were the design agent's; D0 took 166 lines (FLT's Hasse–Minkowski), D3 about 4 300 with its two sub-parts D3u, D3v.

2027-01-01. Tom: "search the tree for Eichler's trace formula at prime level", "Prove the formula". Design step: the
statements below are fixed as `sorry` stubs that type-check against the tree (scratch, not yet in the tree:
`/private/tmp/claude-501/s/390760943063/scratchpad/eichler/`); each part is proved by one agent, in
`Vendor/Whole/Jan01/EichlerTrace/`, importing `Defs`.

## What the tree already had (found by search, read)

* **The formula as identities at 167**: `RH.CMCorners.trace_formula`, `eichler_sums`, `hurwitz_values`,
  `eichler_one_corners` (`Vendor/Whole/Dec14/CMCorners/CMCorners.lean` §4): `Tr B(n) = Σ_s H(4n − s²)` for
  `n = 1, 2, 3, 4, 6, 8, 9, 12` by `decide`, with `hurwitz167`, `eichler167`, `ordersOf`, `unitIndex`, `traceRange`; the
  formula itself cited. `RH.Gross23.photon_classNumber` (the ternary-lattice form at 23, `D ≤ 80`);
  `Vendor/Whole/Nov20/LevelJoin/HeckeTwoTrace.lean` (`m = 2` at the certified levels); `intake/.../RHClose/BrandtEichlerTrace.lean`
  (the simplified `H_p` of September, **wrong** when `p` divides the conductor: `65/3` against `20` at `p = 5, N = 19`; the
  definition below gets `20`, and `38` at `p = 7, N = 37`).
* **The objects** (FLT tree): `ClassSet`, `heckeKernel`, `primeHeckeSet`, `classSetHeckeMatrix`, `classWeight`,
  `conjByFiniteIdele`, `localBox`, `localBoxUnits`, `nrd`, `trd`, `IsUnitOf`, and — already — Eichler's embedding data:
  `EmbeddingDatum`, `IsOptimalDatum`, `HasEmbeddingConductor`, `UnitConj`, `EmbeddingClassSet`, `condEmbeddingCount`
  (`Definitions/Def_QuaternionAlgebra_Order.lean`, pasted from FLT, never used until now).
* **Brandt = supersingular**: `RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`
  (`Φ₁ : ClassSet ≃ ssPlaces p 1 κ`, `ssHeckeMatrixC (Φ₁ i) (Φ₁ j) = classSetHeckeMatrix … i j` at `ℓ ≠ p`, `End(W) ≅ O_x`);
  `ModularCurve.card_eq_ssCountFormula_of_ssPlaces` (`h = ⌊p/12⌋ + …`); `ModularCurve.eichlerMass` (the mass, as a definition).
* **Toward Eichler's embedding theorem**: `Vendor/Whole/Dec24/OggTheorem/DeuringEichler*.lean` proves the *injective* half
  for the one order `𝒪_{ℚ(√−p)}`: stable right ideals are `𝔞 · I₀` (`Root.exists_eq_idealAct`, `idealAct`, `key_step`),
  so the classes with an embedding number at most `h(ℚ(√−p))` (`Root.ncard_stableClasses_le`), type 1 at most `3h`
  (`ncard_type1Classes_le`); Skolem–Noether explicitly (`Root.skolem`); at the split places the transitivity of `F[H]^×` on
  optimal embeddings (`exists_eq_smul_add_smul_mul_mul`, `mem_of_smul_add_smul_mem`, `hasUnitColPair_of_disc`). FLT at the
  ramified place: `IsMaximalOrder.exists_units_forall_mem_localBox_iff_of_mem_asIdeal` (right ideals locally principal),
  `IsMaximalOrder.exists_conjByFiniteIdele_eq_of_isDefiniteRamifiedExactlyAt` (one genus). Inequalities only: no equality
  and no existence of embeddings.
* **Forms**: `RH.Gross23.hurwitz12`, `RH.DeuringCount.reducedForms`, `sum_reducedForms`, `IsReducedForm`, `formAut`,
  `exists_halfFD`, `exists_reducedForm`, `eq_of_root`, `jLattice_eq_of_form_eq` (`Vendor/Whole/Dec29/DeuringCount/`).
* **The local–global input**: grh-compact's `hasse_norm` (Hasse's norm theorem, from Albert–Brauer–Hasse–Noether),
  `Ports/GrhCompact/Lib/ClassField/Global/NormTheorems.lean`.

## Route chosen: the class set (quaternion) side

The modular-curve side (`Φ_ℓ(X, X)` mod `p`, `EntryMult`, Deuring lifting of `DeuringCount`) was considered: Deuring's count
closed by "injection into reduced forms + Kronecker–Hurwitz total `Σ_t H(4p − t²) = 2p`". For Brandt traces no independent
total exists: the multiplicity of a supersingular root of `Φ_ℓ(X, X)` is an intersection number, not the Brandt diagonal
entry (`EntryMult` is the entry of `Φ_ℓ(j(x), Y)`), and the `(1 ∓ {O/p})/2` split between ordinary and supersingular reductions
would need CM reduction theory (integrality of singular moduli) that neither Mathlib nor the tree has. The class-set side
uses only algebra on the FLT objects, the tree's Deuring–Eichler local lemmas, FLT's local structure at `p`, FLT's
supersingular count, and one named local–global theorem from grh-compact.

## The theorem (`Assembly.lean`)

For `p ≥ 5` prime, `IsDefiniteRamifiedExactlyAt a b p`, `Λ` maximal, every `m ≥ 1`:

    grossTrace Λ m := Σ_{[x] ∈ ClassSet} #{γ ∈ O_x : nrd γ = m} / |O_x^×|  =  eichlerSumP p m := Σ_{s² ≤ 4m} H_p(4m − s²)

`H_p(0) = (p − 1)/24`; for `N > 0`, `H_p(N) = Σ_{reduced (A,B,C), disc −N} (1/u) · (1 − {O/p})/2`, `O` the order of
discriminant `−N/g²` (`g` the content), `{O/p} = 1` if `p² ∣ N/g²`, else `(−N/g² / p)` (Euler's criterion, computably).
Corollaries: `Tr B(ℓ) = eichlerSumP p ℓ` (`brandt_trace`), `h = eichlerSumP p 1` (`card_classSet`),
`Tr B(ℓ)² = eichlerSumP p ℓ² + ℓ h` (`brandt_trace_sq`), `B(ℓ) = classSetHeckeMatrix (Λ̂^×) (primeHeckeSet Λ ℓ)`.
**The assembly is proved** from the part statements (no `sorry` of its own).

Checks of the definition (Python to stdout, the receipt's method): at 167, `n = 1 … 12`: `15 4 6 20 8 4 14 18 27 16 12 30`
(the receipt `compute/receipts/2026-12-14_cm_corners/log.txt`); `H_167(D)` as `RH.CMCorners.hurwitz_values`; `T(25) = 61`
at 167 (`= Tr B₅² − 5·15`); `p = 5, m = 19`: `20`; `p = 7, m = 37`: `38`; `T(25) = 39, 63, 55` and `T(1) = h = 17, 23, 29`
at `p = 197, 263, 349`. `decide +kernel` evaluates `eichlerSumP 167 2 = 4`, `hurwitzP 167 24 = 2`, `eichlerSumP 197 25 = 39`
(checked, ~1 min together).

## The parts

| part | statement (Lean name) | tree names used | new | size |
|---|---|---|---|---|
| **A** | `heckeKernel_diag`: `heckeKernel (Λ̂^×) (primeHeckeSet Λ ℓ) i i = normCount Λ i.out ℓ / |O_i^×|` (any order, definite, `ℓ` prime); `trace_classSetHeckeMatrix` (**proved** from it) | `heckeKernel_mk`, `mem_primeHeckeSet_iff`, `ClassSet.mk_surjective`, `mem_ofFiniteIdele_iff_localBox`, `conj_mem_localBox_of_mul_mem`, `mul_star_eq_coe_nrd` | the bijection `{hΛ̂^× : [xh] = [x]} ≃ {δ ∈ O_x : nrd δ = ℓ}/O_x^×`; `nrd δ ∈ {1, ℓ, ℓ²}` from `δ, ℓδ⁻¹ ∈ O_x`; finiteness | 500–800, medium |
| **B** | B1 `normCount_eq_sum_trace`; B2 `card_embeddingDatum_scalar`; B3 `card_embeddingDatum_div_units` (conductors and orbit–stabilizer, stabiliser `(ℚ(α) ∩ O)^×` of order `2u`); B4 `two_mul_classWeight`; B5 `normCount_one`; B6 `unitCount_pos`; `isOrder_conjByFiniteIdele` | `EmbeddingDatum`, `HasEmbeddingConductor`, `condEmbeddingCount`, `UnitConj`, `RH.CMCorners.mem_traceRange`, `nodup_traceRange`, `unitWeight` | all (elementary algebra in a definite quaternion algebra; units of imaginary quadratic orders) | 400–700, easy–medium |
| **C** | `mass_formula`: `Σ_i 1/|O_i^×| = (p − 1)/24`; `mass_formula_classWeight`: `Σ_i 1/classWeight i = eichlerMass 1 p` | `Φ₁` (Čerednik–Drinfeld), `card_eq_ssCountFormula_of_ssPlaces`, `nuTwo`, `nuThree`; Parts B5, D at `m = 1` | the subtraction `h − 2H_p(3) − H_p(4)`; closes the mass the tree cited (`RH.CMCorners` §2, `class_number_formula` hypotheses) | 200–300, easy given D |
| **D0** | `exists_quadraticDatum`: `p² ∤ e`, `(−e/p) ≠ 1` ⟹ a root of `X² − tX + n` (disc `−e`) in `B` | **done** (166 lines, no class field theory): FLT's Hasse–Minkowski for the pure norm `QuadraticForm.exists_rat_ternary_pureNrd_eq_of_forall_adicCompletion_of_real`, with `exists_ternary_pureNrd_eq_adicCompletion_of_not_isSquare_neg_of_not_split` at `p` and the isotropy at `ℓ ≠ p` from `IsDefiniteRamifiedExactlyAt` — the generalisation of the tree's `Rat.exists_ternary_eq_neg_prime_of_forall_padic_isotropic` (Ogg's `√−p`) to every `e` | the local representations at every place; `α = ⟨t/2, x/2, y/2, z/2⟩` | done |
| **D1** | `hasUnitColPair_of_not_scalar`, `not_scalar_of_optimal` (in `RH.OggTheorem`) | `exists_eq_smul_add_smul_mul_mul`, `hasUnitColPair_of`, `mem_of_smul_add_smul_mem` | the test vector for any optimal `O[M]` (three eigenlines make a scalar) | 80–150, easy |
| **D2** | D2a `localBox_conj_of_ramified` (every unit normalises `Λ_p`); D2b `card_doubleCoset_ramified` (`#ℚ_p(α)^× \ B_p^× / Λ_p^× = 1 − {O/p}`) | FLT `IsMaximalOrder.exists_units_forall_mem_localBox_iff_of_mem_asIdeal`, `baseChangeRight`, `localBoxUnits`, `DeuringEichlerAdic` | `Λ_p = {v(nrd) ≥ 0}`; `v(nrd B_p^×) = ℤ`; `v(N K_p^×) = 2ℤ` (inert) or `ℤ` (ramified) | 500–800, medium–hard |
| **D3** | `sum_condEmbeddingCount_eq_classGroup`: `Σ_i condEmbeddingCount O_i s m f = (1 − {O_e/p}) · #ClassGroup(O_e)` | D0, D1, D2; `Root.skolem` (generalise), `idealAct`, `Root.exists_eq_idealAct`, `ncard_stableClasses_le` (the injective half, for `𝒪_{ℚ(√−p)}`), FLT splittings `exists_pair_localBox_iff_conj_diagonal_pow_mem_adicCompletionIntegers` | the bijection `{([x], α)}/∼ ≃ K^× \ X_f / Λ̂^× ≃ Pic(O_f) × (K_p^× \ B_p^× / Λ_p^×)`, for every order | 1500–2500, **hard: the deepest step** |
| **D4** | `card_classGroup_quadOrder`: `#ClassGroup(O_e) = primClassNumber e` | `RH.DeuringCount.exists_halfFD`, `exists_reducedForm`, `eq_of_root`, `reducedForms`, `mem_reducedForms` | proper ideals of `O_e` ↔ primitive forms (Cox 7.7), invertibility ↔ primitivity | 1000–1500, hard |
| **E** | E1 `eulerSym_eq_legendreSym`; E2 `hurwitzP_eq_sum_orders` (forms regrouped by content = Gross's sum over orders); E3 `hurwitzP_167`, `eichlerSumP_167` (the join to `RH.CMCorners.hurwitz167`, `eichlerSum`); E4 `eichlerSumP_values` | `RH.CMCorners.legendre167_eq` (the model), `ordersOf`, `unitIndex`; `RH.Gross23.hurwitz12`'s index set | the content bijection (forms of disc `−N`, content `g` ↔ primitive forms of disc `−N/g²`) | 200–400, easy (E3, E4 by `decide +kernel`) |
| **F** | `trace_sq_classSetHeckeMatrix`: `Tr B(ℓ)² = grossTrace Λ ℓ² + ℓ h` | Part A off the diagonal, `RH.Dec12.HeckeCosets` (the `ℓ + 1` cosets), `RH.PastExtremal.CyclicTrace.heckeMat_add_two` | the chain count `I ⊃ J ⊃ K` | 500–800, medium; optional |

`D` itself (`sum_condEmbeddingCount`, with `primClassNumber`) is D3 + D4, proved in `Assembly.lean`.

### The paper proof

1. (A) `Tr B(ℓ) = Σ_i #{γ ∈ O_i : nrd γ = ℓ}/|O_i^×|`: cosets `hΛ̂^×` with `[xh] = [x]` are `x⁻¹δxΛ̂^×`, `δ ∈ O_x`, and the
   four conditions of `primeHeckeSet` are `nrd δ = ℓ`; `δ, δ'` give the same coset iff `δ⁻¹δ' ∈ O_x^×`.
2. (B) every `γ` has `γ² − sγ + m = 0`, `s = trd γ`, `s² ≤ 4m`; `s² = 4m` only for `γ = s/2`; for `s² < 4m`, `ℤ[γ]` has
   discriminant `−N`, `N = 4m − s²`, and `ℚ(γ) ∩ O_i = O_{−N/f²}` for one conductor `f`; the stabiliser of `γ` under
   `O_i^×`-conjugation is `O_{−N/f²}^×`, of order `2u`.
3. (D) Eichler: `Σ_i m(O_e, O_i; O_i^×) = h(O_e) Π_ℓ m_ℓ`, `m_ℓ = 1` (`ℓ ≠ p`, D1), `m_p = 1 − {O_e/p}` (D2), given one
   global embedding (D0) and Skolem–Noether; `h(O_e) = #Pic = #{primitive reduced forms}` (D4).
4. (C) `m = 1`: `h = 2Σ 1/|O_i^×| + 2H_p(3) + H_p(4)` and `h = (p − 1)/12 + (1 − (−4/p))/4 + (1 − (−3/p))/3` (FLT's count)
   give the mass `Σ 1/|O_i^×| = (p − 1)/24 = H_p(0)`.
5. Sum over `s`: `Σ_i #{nrd = m}/|O_i^×| = Σ_{s² = 4m} (p − 1)/24 + Σ_{s² < 4m} Σ_f (1 − {O/p}) h/(2u) = Σ_s H_p(4m − s²)` (E2).

**The deepest step is D3** (the global adelic bijection for orders of every conductor, with D0's existence of a global
embedding as its one local–global input). Everything else is algebra on objects the tree has, or a local computation.
Honest total: 5500–9500 lines, of which D0 + D3 + D4 are about three quarters.

## What this gives

With the FLT match `ssHeckeMatrixC = classSetHeckeMatrix`, `brandt_trace` is the trace of the supersingular Hecke matrix at
every prime level and every `ℓ ≠ p`: the moments `Tr T_ℓ`, `Tr T_ℓ²` that `RH.PastExtremal.TraceBound` bounds
(`trace_le`, `Tr T_ℓ ≤ (ℓ + 1) deg Φ_ℓ(X, X)`) become exact class-number sums, bounded independently of `p`
(`Σ_s H(4ℓ − s²) = 2ℓ`, `RH.DeuringCount.khPrime` / `classSum_zero_level`). The mass formula (C) replaces the cited
hypothesis of `RH.CMCorners.class_number_formula` at every `p`.
