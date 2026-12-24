# rh_hecke_euler (2026-12-24): OpenAI's Hecke Euler data, L-functions and characters written in grh-compact's, every OpenAI Hecke character a grh-compact Hecke character of an explicit infinity type, Hecke at s = 1 for every OpenAI L of a character with χ² ≠ 1, and OpenAI's Hecke statement over Q equivalent to Dirichlet GRH and proved from grh-compact's GRH

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts." and "run all three waves, don't wait for me".

This unit builds the five candidates of `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_hecke_euler.json` (R3-08,
R3-09, R3-10, R3-11, R3-18; the checker said "fix" for all five and listed no missed notes). All five are built, and R3-10
is carried past the brief to every finite-order character (`InfinityType`, below). No sorry. All 67 declarations in
`Axioms.lean` print `[propext, Classical.choice, Quot.sound]` (`axioms.out`).

## Where the Lean is

Five modules in `Vendor/Whole/Dec24/HeckeEulerStitch/`, namespace `RH.HeckeEulerStitch`:

- `Vendor.Whole.Dec24.HeckeEulerStitch.EulerDictionary` (R3-08, R3-09). Imports `Lib.ClassField.HeckeL.EulerProduct`
  (grh-compact) and `Vendor.Whole.Dec12.OpenaiErh.ERHDefs` (OpenAI).
- `Vendor.Whole.Dec24.HeckeEulerStitch.AlgebraicCharacters` (R3-18). Imports `EulerDictionary` and
  `Lib.ClassField.Places.AdeleNorm`.
- `Vendor.Whole.Dec24.HeckeEulerStitch.HeckeAtOne` (R3-10). Imports `EulerDictionary` and
  `Lib.ClassField.HeckeL.HeckeContinuation`.
- `Vendor.Whole.Dec24.HeckeEulerStitch.HeckeRat` (R3-11, with the Q-only door). Imports `EulerDictionary`,
  `Vendor.Whole.Dec22.HartnollAdelic.DirichletHecke` and `Vendor.Whole.Dec14.ProofStitch.ProofStitch`.
- `Vendor.Whole.Dec24.HeckeEulerStitch.InfinityType` (R3-10 for every finite-order character). Imports `HeckeAtOne`.

OpenAI's `LFunction/Hecke.lean` is a module file whose only public theorem is `heckeCriticalStrip_of_nonvanishing`, so
nothing of it is used: the open kernel of a finite-order character is restated (`isOpen_ker_character`, the argument of
`HeckeDirichlet.isOpen_ker_phi`), and the Euler denominators are built from grh-compact's coefficients instead of OpenAI's
`asHecke`. The hecke norm bound is restated (`norm_character`, the two lines of `RH.GeneralSeat.hecke_unit`) so that the
first three modules do not import `GeneralSeat`.

## R3-08: the dictionary (EulerDictionary)

- `finIncl`, `infIncl`, `finProj`, `infProj`: Mathlib's finite idèles into Mathlib's idèles `(AdeleRing (𝓞 K) K)ˣ` as
  `y ↦ (1, y)`, the infinite ones as `y ↦ (y, 1)`, and the two projections. `infIncl_infProj_mul_finIncl_finProj`: every
  idèle is the product of its two parts. `diag_eq_infIncl_mul_finIncl`: OpenAI's principal idèle of `x : Kˣ` is the infinite
  principal idèle times grh-compact's `principalIdele x`.
- `ideleSingle_eq_finIncl_locIdele`: OpenAI's `ideleSingle v x` equals `finIncl (locIdele v x)`, grh-compact's local idèle.
  Joins `OAI.NumberTheory.ExtendedRiemannHypothesis.ideleSingle` and grh-compact's `locIdele`.
- `finPart χ`: OpenAI's character `χ.character` on `finIncl`, as a hom `(𝔸f K)ˣ →* ℂˣ`, the type of grh-compact's
  characters.
- `isUnramifiedAt_iff_charUnramifiedAt`: `IsUnramifiedAt χ v ↔ CharUnramifiedAt (finPart χ) v`. Joins OpenAI's
  `IsUnramifiedAt` and grh-compact's `CharUnramifiedAt`.
- `isOpen_ker_character`, `isOpen_ker_finPart`: the kernels of `χ.character` and of `finPart χ` are open.
- `ramifiedPlaces χ` (the `v` with `¬ CharUnramifiedAt (finPart χ) v`) and `finite_ramifiedPlaces`: it is finite, by
  grh-compact's `eventually_unramified`.
- `heckeEulerDen χ v s = 1 − heckeCoeff (finPart χ) (ramifiedPlaces χ) v · N(v)^{−s}`.
  `hasHeckeEulerFactors_heckeEulerDen`: it satisfies OpenAI's `HasHeckeEulerFactors χ` (at every uniformizer, through
  `character_ideleSingle_eq_of_unramified`; the uniformizer of `exists_uniformizer` is grh-compact's `uniformizer v`).
  `hasHeckeEulerFactors_iff`: `HasHeckeEulerFactors χ D ↔ D = heckeEulerDen χ`. Joins OpenAI's `HasHeckeEulerFactors` and
  grh-compact's `heckeCoeff`.
- `eulerFactor_eq_heckeCoeff`: the checker's form, `D v s = if IsUnramifiedAt χ v then 1 − heckeCoeff (finPart χ) ∅ v ·
  N(v)^{−s} else 1` for every `D` with `HasHeckeEulerFactors χ D`.
- `TrivialAtInfinity χ` (`χ` is `1` on `infIncl` of every infinite idèle), `character_eq_finPart` (then
  `χ(x) = finPart χ (finProj x)`), `finPart_principalIdele` (then `finPart χ` is `1` on grh-compact's principal idèles).

## R3-09: OpenAI's L at real s > 1 is grh-compact's eulerProd (EulerDictionary)

- `isLFunction_ofReal_eq_eulerProd`: for `HasHeckeEulerFactors χ D`, `IsLFunction D S L` and real `s > 1`,
  `L s = eulerProd (heckeCoeff (finPart χ) (↑S ∪ ramifiedPlaces χ)) s`. Joins OpenAI's `IsLFunction` (its `euler` field)
  and grh-compact's `eulerProd` (`hasProd_eulerProd`, with the bound `norm_heckeCoeff_finPart_le`). The coefficient set
  `↑S ∪ ramifiedPlaces χ` is the checker's `if v ∈ S ∨ ¬ IsUnramifiedAt χ v then 0 else heckeCoeff ... ∅ v`, written as
  grh-compact's own `heckeCoeff` so that R3-10 applies its Hecke lemmas to it directly.

## R3-18: OpenAI's characters trivial at infinity are grh-compact's algebraic Hecke characters of type 0 (AlgebraicCharacters)

- `toAlgHeckeChar χ h`: for `h : TrivialAtInfinity χ`, the element `(finPart χ, 1)` of grh-compact's `AlgHeckeChar K`
  (infinity type `ofAdd 0`); `isUnramifiedAt_iff_toAlgHeckeChar`.
- `ofAlgHeckeChar θ h`: for `θ : AlgHeckeChar K` with `θ.1.2 = 1`, the OpenAI `HeckeCharacter K` with character
  `x ↦ θ.1.1 (finProj x)`. Continuity is grh-compact's `Continuous.of_isOpen_ker`; `principal` is `θ`'s condition
  `θ(x) = ∏_σ σ(x)^0`; finite order is the index of `ker θ`, finite by grh-compact's `finiteIndex_idele_subgroup_of_isOpen`.
  `trivialAtInfinity_ofAlgHeckeChar`.
- `algHeckeCharEquiv : {χ : HeckeCharacter K // TrivialAtInfinity χ} ≃ {θ : AlgHeckeChar K // θ.1.2 = 1}`. This is the
  identification the title names; the brief proposed only the one-way map and the unramified iff. Joins OpenAI's
  `HeckeCharacter` and grh-compact's `algHeckeChars`.

## R3-10: Hecke at s = 1 for OpenAI's L (HeckeAtOne)

- `isHeckeOfType_finPart`: `TrivialAtInfinity χ → IsHeckeOfType (finPart χ) 0`.
- `finPart_sq_ne_one`: for `χ` trivial at infinity, `∃ x, χ.character x ^ 2 ≠ 1` gives `finPart χ ^ 2 ≠ 1`.
- `analyticAt_ne_zero_of_tendsto_ofReal`: a function meromorphic in normal form at `1` whose values at real `s ↓ 1` tend
  to some `c ≠ 0` is analytic at `1` and nonzero there (by the three cases of its order at `1`).
- `isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType`: for `IsHeckeOfType (finPart χ) n` (any infinity type `n`),
  `finPart χ ^ 2 ≠ 1`, `HasHeckeEulerFactors χ D` and `IsLFunction D S L`: `AnalyticAt ℂ L 1 ∧ L 1 ≠ 0`. Joins grh-compact's
  `IsHeckeOfType.exists_hasPrimeDensity` (continuity of `eulerProd` on `[1, ∞)`) and `IsHeckeOfType.eulerProd_ne_zero`
  with OpenAI's `IsLFunction` (its `nf` field), through R3-09.
- `isLFunction_analyticAt_one_ne_zero_of_finPart`: the checker's hypotheses, `finPart χ (principalIdele x) = 1` for all
  `x : Kˣ` and `finPart χ ^ 2 ≠ 1`.
- `isLFunction_analyticAt_one_ne_zero`: OpenAI-side hypotheses, `TrivialAtInfinity χ` and `∃ x, χ.character x ^ 2 ≠ 1`.

## R3-11: OpenAI's Hecke statement over Q (HeckeRat)

- `HeckeCriticalStripRat`: OpenAI's `HeckeCriticalStrip` with `K = ℚ` fixed. `heckeCriticalStripRat_of_heckeCriticalStrip`.
- `dirichletCriticalLine_of_heckeCriticalStripRat`: `HeckeCriticalStripRat → HeckeOfDirichlet → DirichletCriticalLine`.
  The proof of `RH.OpenAIERH.dirichletCriticalLine_of_heckeCriticalStrip` with `hH ℚ ψ` replaced by `hH ψ`; this is the
  "Q-only version first" of the unit notes.
- `heckeCriticalStripRat_of_dirichletCriticalLine`: `DirichletCriticalLine → HeckeCriticalStripRat`. For `ψ`,
  `D = heckeEulerDen ψ`; `χ` mod `N` from `RH.BilliardBound.dirichlet_of_hecke ψ`; for `S`, `T = S ∪ {v : N(v) ∣ N}`, and
  `L` is `toMeromorphicNFOn` of `L(χ, s) · ∏_{v ∈ T} (1 − χ(N v) N(v)^{−s}) / (1 − a_v N(v)^{−s})` with
  `a = heckeCoeff (finPart ψ) (↑S ∪ ramifiedPlaces ψ)`. The Euler product is Mathlib's `LSeries_eulerProduct_hasProd`
  carried by `RH.OpenAIERH.primeEquiv`, times the finite correction (`hasProd_prod_of_ne_finset_one`); off `T`, `a_v = χ(N v)`
  by `dirichlet_of_hecke` and `isUnramifiedAt_iff_charUnramifiedAt`. The corrections are analytic and nonzero on
  `Re s > 0` (`one_sub_mul_cpow_ne_zero`, `analyticAt_one_sub_mul_cpow`); `L(χ, ·)` is meromorphic everywhere
  (`meromorphicAt_LFunction`, through `LFunctionTrivChar₁` at the pole of the trivial character). An off-line strip zero
  of `L` is a zero of `L(χ, ·)`, which the hypothesis excludes.
- `heckeCriticalStripRat_iff_dirichletCriticalLine`: `HeckeCriticalStripRat ↔ DirichletCriticalLine`, the second
  direction with `RH.BilliardBound.heckeOfDirichlet`.
- `heckeCriticalStripRat_grhCompact : HeckeCriticalStripRat`, from `RH.ProofStitch.dirichletCriticalLine_of_alpoge`
  (`New.zeros_on_line New.grh`). Joins grh-compact's `New.grh` with OpenAI's Hecke node at `ℚ`. Its conclusion was already
  a theorem from OpenAI's own proof (`RH.OpenAIERH.exists_heckeLFunction ℚ`); what is new is this route.

## R3-10 for every finite-order character: the infinity type (InfinityType)

The brief's R3-10 needs `χ` trivial at infinity. This module removes that hypothesis. An OpenAI `χ` has finite order `n`,
so it is `1` on `n`-th powers. In the completion at a complex place (`ringEquivComplexOfIsComplex`, `ℂ` algebraically
closed) every unit is an `n`-th power. At a real place (`ringEquivRealOfIsReal`) every positive unit is one (`r^{1/n}`).
So on the infinite idèles `χ` is a product of signs.

- `infUnitsEquiv`, `infSingle w`, `infAt w`, `prod_infSingle_infAt`: the units of Mathlib's `InfiniteAdeleRing K` are
  the families of units of the `w.Completion`, and every unit is the product of its components.
- `infPart χ` (`χ ∘ infIncl`), `localInf χ w` (`χ` on the units of `w.Completion`), `infPart_eq_prod`.
- `localInf_eq_one_of_isComplex`: `χ` is `1` on the units of a complex completion. `localInf_eq_one_of_pos`: at a real
  place `χ` is `1` where the real embedding is `> 0`. `localInf_eq_signAt_of_neg`: there it is `signAt χ w = χ(−1_w)`
  where the embedding is `< 0`. `signAt_sq`, `signAt_eq_one_of_isComplex`, `signAt_eq_neg_one_of_ne_one`.
- `trivialAtInfinity_iff`: `TrivialAtInfinity χ ↔ ∀ w real, χ(−1_w) = 1`.
- `infinityType χ w = if χ(−1_w) = 1 then 0 else 1`. `placeEmbedding_eq_embedding_of_isReal`: at a real place,
  grh-compact's chosen `Φ w` is Mathlib's `w.embedding`. `extensionEmbeddingOfIsReal_infAt_algebraMap`: the real
  component of the principal idèle of `x` is `embedding_of_isReal x`, via Mathlib's
  `InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp`. `localInf_algebraMap` and `infPart_algebraMap`:
  `χ(x_∞) = ∏_w (Φ_w(x) / |Φ_w(x)|)^{infinityType χ w}` for `x : Kˣ`.
- `isHeckeOfType_finPart_infinityType`: **for every OpenAI Hecke character `χ` (any `PlaceEmbedding K`),
  `IsHeckeOfType (finPart χ) (infinityType χ)`**. Joins OpenAI's `HeckeCharacter` (its `principal` and `finite_order`
  fields) with grh-compact's `IsHeckeOfType`, at the infinity type read off `χ`.
- `infPart_sq`: `χ² = 1` on the infinite idèles. `character_sq_eq`: `χ(x)² = (finPart χ)(x_fin)²`.
  `finPart_sq_ne_one_of_sq`: `(∃ x, χ x² ≠ 1) → (finPart χ)² ≠ 1`, for every `χ`.
- `isLFunction_analyticAt_one_ne_zero_of_sq`: **for every OpenAI Hecke character `χ` with `∃ x, χ.character x ^ 2 ≠ 1`,
  every `L` with `HasHeckeEulerFactors χ D` and `IsLFunction D S L` is analytic at `1` with `L 1 ≠ 0`**. This holds over
  every number field and for every character of order at least 3, odd or even. It is grh-compact's
  `IsHeckeOfType.eulerProd_ne_zero` and `exists_hasPrimeDensity` applied through `isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType`
  (HeckeAtOne) and `isLFunction_ofReal_eq_eulerProd` (EulerDictionary). HeckeAtOne's `isLFunction_analyticAt_one_ne_zero`
  (trivial at infinity) is the case `infinityType χ = 0`.

## Not built

Nothing from the brief was dropped. The quadratic and trivial characters (`χ² = 1`) are not covered at `s = 1`.
grh-compact's `eulerProd_ne_zero` takes `ψ² ≠ 1`, and for `ψ² = 1` its Hecke file has no nonvanishing statement to
apply. For a nontrivial quadratic `χ`, `L(1, χ) ≠ 0` needs a separate argument, such as the class number formula or
Landau's theorem on `ζ_K · L(χ)`. For the trivial character, `L` has a pole at `1`.

## Memory and time

Imports probe (`scratch/Imports.lean`, all five imports together): peak 7507 MB. `lake env lean` peaks: EulerDictionary
6082 MB, AlgebraicCharacters 6143 MB, HeckeAtOne 6036 MB, HeckeRat 7211 MB (117 s). `lake build` of the four modules:
EulerDictionary 78 s, AlgebraicCharacters 14 s, HeckeAtOne 10 s, HeckeRat 53 s (peak 7305 MB); every dependency was
already built (`lake build --no-build` reports all targets up to date). InfinityType (second pass, same day):
`lake env lean` 10 s, `lake build` 7.4 s, lowest available memory on the machine during the runs 10718 MB
(`sysguard.sh`). `Axioms.lean` with all five modules: 20 s, lowest available 10996 MB (`scratch/axioms.err`).

## How to check

`lake env lean intake/raw/plans_2026-12-24/rh_hecke_euler/Axioms.lean` (output saved in `axioms.out`). For the main
session: the five modules are not yet in `Vendor.lean`, `dag/backlog.tsv`, `dag/STATE.md` or `scripts/viewer.py`
(`AREA_OF_PREFIX` needs `RH.HeckeEulerStitch`).
