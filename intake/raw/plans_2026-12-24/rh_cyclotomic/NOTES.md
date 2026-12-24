# rh_cyclotomic (2026-12-24): ζ of ℚ(ζ_N) without the places over N is ∏ L(χ, s), ERH(ℚ(ζ_N)) ⇔ GRH mod N, OpenAI's Artin door to Dirichlet GRH, grh-compact's primes and Gauss sums in OpenAI's and the rungs' terms, and Hecke's functional equation for ℚ(ζ_p), ℚ(i)

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

This unit builds the brief `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_cyclotomic.json` (8 candidates; the
checker's missed notes are empty). Seven were built in the first pass: R3-04, R3-03 (with the checker's fix), R3-02,
R3-06, R3-07, R3-16, R3-12. The second pass built R3-15 by another route than the brief's (below): Hecke's functional
equation in `RH.NFExplicit`'s Γ-form for `ℚ(ζ_p)`, `p` an odd prime, with Gauss's sign as the one hypothesis, and
unconditionally for `ℚ(ζ_3)`, `ℚ(i) = ℚ(ζ_4)` and `ℚ(ζ_5)`. In all, 90 theorems, three definitions (`omitLocal`,
`omitDen`, `completedDedekind`), one Finset (`placesOver`), one representation (`galRep`), one instance (`instGaloisKc`), no
`sorry`. `axioms.out` prints all 96 of them; each depends on `propext`, `Classical.choice`, `Quot.sound` at most
(`neZero_of_prime` on `propext` alone).

## Where the Lean is

- `Vendor/Whole/Dec24/CyclotomicStitch/CyclotomicZeta.lean`, module `Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicZeta`,
  namespace `RH.CyclotomicStitch` (R3-04).
- `Vendor/Whole/Dec24/CyclotomicStitch/ArtinDirichlet.lean`, module `Vendor.Whole.Dec24.CyclotomicStitch.ArtinDirichlet`,
  namespace `RH.CyclotomicStitch.Artin` (R3-03, R3-12).
- `Vendor/Whole/Dec24/CyclotomicStitch/OaiNonvanishing.lean`, module
  `Vendor.Whole.Dec24.CyclotomicStitch.OaiNonvanishing`, namespace `RH.CyclotomicStitch.Nonvanishing` (R3-02).
- `Vendor/Whole/Dec24/CyclotomicStitch/PrimeWindows.lean`, module `Vendor.Whole.Dec24.CyclotomicStitch.PrimeWindows`,
  namespace `RH.CyclotomicStitch.Primes` (R3-06, R3-07, R3-16). It imports `CyclotomicZeta`.
- `Vendor/Whole/Dec24/CyclotomicStitch/CyclotomicFE.lean`, module `Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicFE`,
  namespace `RH.CyclotomicStitch.FE` (R3-15, ℚ(ζ_p)). It imports `CyclotomicZeta`.
- `Vendor/Whole/Dec24/CyclotomicStitch/GaussianFE.lean`, module `Vendor.Whole.Dec24.CyclotomicStitch.GaussianFE`,
  namespace `RH.CyclotomicStitch.FE` (R3-15, ℚ(i)). It imports `CyclotomicFE` and the tree's
  `Vendor.Whole.Dec16.ShtukaRH.ShtukaRH` (for `dedekindZeta_eq_gaussLFun`), which imports all of Mathlib; it is a separate
  module so that `CyclotomicFE` keeps targeted imports.
- `Axioms.lean` here imports the six modules and prints the axioms of every theorem, of the definitions `placesOver`,
  `omitDen`, `omitLocal`, `galRep`, `completedDedekind` and of the instance `instGaloisKc`; `axioms.out` is its output.
- `scratch/HeckeFEAdapter.lean` (output `scratch/HeckeFEAdapter.out`) is a quick test: it restates
  `RH.NFExplicit.IsContinuation`, `completed` and `HeckeFE` verbatim from
  `intake/raw/plans_2026-12-13/nf_explicit/NFExplicit.lean` (that file has two `sorry` nodes and no olean, so it cannot be
  imported), with that file's `open` line, and proves `HeckeFE (CyclotomicField p ℚ) g` (under Gauss's sign) and
  `HeckeFE` at `ℚ(ζ_3)`, `ℚ(i)`, `ℚ(ζ_5)` from `IsContinuation` by the tree theorems with no conversion
  (`hg.1`, `hg.2.2`); standard axioms.
- `scratch/Imports.lean` is the imports probe (the union of the four files' imports). `scratch/Uses.lean` is a quick
  test that walks the constant closure of three route theorems (output `scratch/uses.out`, run on the oleans built
  from the files as they now stand). `scratch/*.out` are the compile and build logs (`build3_*.out` the latest).

Imports from the ports: `New.Main`, `New.Endgame.PrimeError`, `Lib.Analytic.Primes.AuxiliaryPrimes`,
`Lib.Analytic.PolyaVinogradov.PolyaVinogradov` (Ports/GrhCompact) and OpenAI modules under `OAI.NumberTheory`
(Ports/OpenaiErh); none from Ports/AlpogeZeros. With `New.Main` imported, the bare name `FinPlace` is ambiguous
(grh-compact's root `FinPlace` and OpenAI's `OAI.NumberTheory.Transcendence.Arith.FinPlace`), so the files write OpenAI's
in full.

A finding for every file that imports `New.Main`: grh-compact's `Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean:68-69`
makes `Classical.propDecidable` (priority low) and `Classical.decEq` (priority 101, above Mathlib's default) global
instances, so `DecidableEq (ZMod n)`, `ℕ`, `ℤ` resolve to `Classical.decEq` and `decide` gets stuck on `Classical.choice`.
`CyclotomicFE` and `GaussianFE` put Mathlib's `ZMod.decidableEq` back with `attribute [local instance 1000]`.

The modules are not in `Vendor.lean`, the backlog, `dag/STATE.md` or the viewer's areas: the main session files them. The
namespace `RH.CyclotomicStitch` is new (grep found no other use); its viewer area is to be added.

## The theorems

### `RH.CyclotomicStitch` (R3-04): ζ of ℚ(ζ_N) and the L(χ, s) mod N

The characters at one unit:
- `card_filter_apply_eq_mul_orderOf`: for a unit `a` mod `N` of order `f` and `ζ` with `ζ^f = 1`,
  `#{χ mod N : χ(a) = ζ} · f = φ(N)`. From Mathlib's orthogonality `DirichletCharacter.sum_characters_eq` and the
  geometric sum over the `f`-th roots of unity.
- `prod_nthRootsFinset_one_sub_mul`: `∏_{ζ^f = 1} (1 − ζx) = 1 − x^f` in `ℂ` (Mathlib's `X_pow_sub_one_eq_prod` at `x⁻¹`).
- `prod_one_sub_char_mul`: `∏_{χ mod N} (1 − χ(a) x) = (1 − x^f)^{φ(N)/f}` with `f = orderOf a`.

The places (`placesOver K N`: the finite places of `K` over the primes dividing `N`; `omitDen K N s = ∏_{v | N}(1 − Nv^{−s})`;
`omitLocal K N s v`: `(1 − Nv^{−s})⁻¹` if the prime below `v` is prime to `N`, else `1`):
- `mem_placesOver`, `one_lt_absNorm` (`Nv ≥ 2`), `one_sub_cpow_ne_zero` (`1 − Nv^{−s} ≠ 0` on `Re s > 0`),
  `omitDen_ne_zero` (on `Re s > 0`), `differentiable_omitDen` (entire), `liesOver_of_resPrime`.
- `absNorm_eq_and_deg_eq`: at a place `v` of `ℚ(ζ_N)` over `p ∤ N`, `Nv = p^f` and `deg v = e f = f`, `f = ord_N(p)`.
  Joins Mathlib's `IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd` and `ramificationIdx_eq_of_not_dvd` to OpenAI's
  `FinPlace.absNorm_eq` and `FinPlace.deg`.
- `card_pPlaces_mul_orderOf`: `#(pPlaces (CyclotomicField N ℚ) p) · ord_N(p) = φ(N)` for `p ∤ N`, from
  `RH.OpenAIERH.Join.sum_deg_pPlaces` and `IsCyclotomicExtension.Rat.finrank`.
- `natCast_pow_cpow`: `(p^f)^s = (p^s)^f` for natural `p`.
- `prod_pPlaces_omitLocal`: at every prime `p`, `∏_{v | p} omitLocal = ∏_{χ mod N} (1 − χ(p) p^{−s})⁻¹`.
- `hasProd_omitLocal_mul`: for `Re s > 1` the omitted Euler product over the places of `ℚ(ζ_N)` has the value
  `ζ_{ℚ(ζ_N)}(s) · omitDen`, from OpenAI's `OAI.NumberTheory.Transcendence.Artin.Dedekind.euler`.
- `hasProd_primes_omitLocal`: the same product regrouped by the prime below (`HasProd.sigma`).
- `dedekindZeta_mul_omitDen`: `NumberField.dedekindZeta (CyclotomicField N ℚ) s · ∏_{v | N}(1 − Nv^{−s}) = ∏_{χ mod N}
  DirichletCharacter.LFunction χ s` for `Re s > 1`. Joins Mathlib's Dedekind zeta of every cyclotomic field with Mathlib's
  Dirichlet `L`-functions (through Mathlib's `DirichletCharacter.LSeries_eulerProduct_hasProd`). Before this only `N = 4`
  was in the tree (`RH.ShtukaRH.dedekindZeta_eq_gaussLFun`).
- `hasProd_omit_eq_prod_LFunction`: the brief's statement, the Euler product over the places of `ℚ(ζ_N)` with factor
  `(1 − Nv^{−s})⁻¹` when `Ideal.absNorm (v.asIdeal.under ℤ)` is prime to `N` and `1` otherwise has the value
  `∏_χ L(χ, s)`.

ERH and GRH:
- `differentiableOn_prod_LFunction`: `∏_χ L(χ, ·)` is holomorphic on `ℂ ∖ {1}`.
- `eqOn_continuation`: every continuation `Z` of `ζ_{ℚ(ζ_N)}` (Formal Conjectures' `IsDedekindZeta`) has
  `Z · omitDen = ∏_χ L(χ, ·)` on `ℂ ∖ {1}` (`RH.ERHBridge.ERHBridge.eqOn_compl_one`).
- `dirichletZerosOnLine_of_fc`: Formal Conjectures' `ExtendedRiemannHypothesis (CyclotomicField N ℚ)` gives: every zero of
  `L(χ, s)`, `χ mod N`, with `0 < Re s < 1` has `Re s = ½`. It uses the continuation of
  `RH.DedekindLine.exists_continuation` (OpenAI's entire `g / (s − 1)`), since ERH speaks of every continuation.
- `fc_of_dirichletZerosOnLine`: the converse; it needs no continuation from anywhere.
- `fc_cyclotomic_iff`: ERH for `ℚ(ζ_N)` ⇔ the strip zeros of every `L(χ, s)` mod `N` on `Re s = ½`. This is where
  OpenAI's ERH and grh-compact's GRH are one statement, at every cyclotomic field.
- `fc_cyclotomic_of_dirichletCriticalLine`, `dirichletCriticalLine_of_fc_cyclotomic`: the same with
  `RH.OpenAIERH.DirichletCriticalLine` (all moduli) on one side.
- `fc_cyclotomic_grhCompact`: ERH for every `CyclotomicField N ℚ` from grh-compact's `New.grh` (through
  `New.zeros_on_line`). The quick test `scratch/Uses.lean` shows its proof reaches `New.grh` and OpenAI's Euler product
  lemma `Dedekind.euler`, and not `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` nor either strip
  door (`scratch/uses.out`).
- `dirichletCriticalLine_dedekind_openai`: `DirichletCriticalLine` from OpenAI's `dedekindZeta_criticalLine` at every
  `ℚ(ζ_N)` (through `RH.ERHBridge.fc_of_openai`). Its proof reaches neither of OpenAI's strip theorems
  (`heckeCriticalStrip_of_criticalLine`, `artinCriticalStrip_of_criticalLine`) nor `New.grh` (`scratch/uses.out`): a
  route to Dirichlet GRH through Dedekind zeta functions alone, beside the Hecke route (`RH.OpenAIERH` with
  `HeckeOfDirichlet`) and the Artin route below.

### `RH.CyclotomicStitch.Artin` (R3-03, R3-12): OpenAI's Artin L at ℚ(ζ_N)/ℚ, and Alpöge's Artin statement

- `instGaloisKc`: `IsGalois ℚ (CyclotomicField N ℚ)` as an instance (the checker's fix: Mathlib has it only as the theorem
  `IsCyclotomicExtension.isGalois`).
- `galRep N χ`: `χ mod N` as the representation `g ↦ χ(galEquivZMod g)` of `Gal(ℚ(ζ_N)/ℚ)` on `ℂ`; `galRep_apply`.
- `frob_data`: at a place `w` of `ℚ(ζ_N)` over a prime `v` of `𝓞 ℚ`, an arithmetic Frobenius `g` over `𝓞 ℚ` (OpenAI's
  `IsArithFrobAt (𝓞 ℚ)`) has `w.resPrime = N(v)` and `g x ≡ x^{N(v)} mod w`: the checker's note on the exponent
  `Nat.card (𝓞 ℚ ⧸ w.under)`, done through `LiesOver` and `absNorm`.
- `galEquivZMod_inertia`: over `p ∤ N`, every element of the inertia group of `w` maps to `1` under `galEquivZMod` (if
  `τ` is in the inertia group and `g` is a Frobenius then `τ g` is one too, and both are `σ_p` by
  `RH.OpenAIERH.Join.galEquivZMod_eq_of_frob`).
- `inertiaInvariants_galRep_eq_top`: so OpenAI's `inertiaInvariants (galRep N χ) w = ⊤`.
- `det_galRep_restrict`: `det(1 − z · galRep(g)|_{inv}) = 1 − z χ(galEquivZMod g)` when the invariants are all of `ℂ`.
- `artinEulerFactor_galRep`: for every OpenAI `HasArtinEulerFactors (galRep N χ) D` and every prime `v = (p)` of `𝓞 ℚ`
  with `N(v)` a unit mod `N`, `D v s = 1 − χ(N v) (N v)^{−s}`. Joins OpenAI's Artin Euler factors to Mathlib's Dirichlet
  Euler factors through CountJoin's Frobenius dictionary.
- `zero_re_of_eulerFactors`: for any `D` with Dirichlet Euler factors at `p ∤ N` and any family of OpenAI
  `IsLFunction D S L` with `RegularOffCriticalLine L`, every strip zero of `L(χ, s)` has `Re s = ½`. It is the step the
  Artin door applies to the Euler denominators of `galRep N χ`; its proof is the argument of
  `RH.OpenAIERH.dirichletCriticalLine_of_heckeCriticalStrip`, written for any `D`.
- `dirichletCriticalLine_of_artinCriticalStrip`: OpenAI's `ArtinCriticalStrip` gives `DirichletCriticalLine`.
- `dirichletCriticalLine_artin`: `DirichletCriticalLine` from `artinCriticalStrip_of_criticalLine
  dedekindZeta_criticalLine`. **This is the Artin door for `dag/STATE.md`'s "third way" line** (the route OpenAI's
  FormalConjectures file takes through cyclotomic Artin `L`): `RH.CyclotomicStitch.Artin.dirichletCriticalLine_artin`,
  with the door itself `RH.CyclotomicStitch.Artin.dirichletCriticalLine_of_artinCriticalStrip`. The door uses no Hecke
  character and not `HeckeOfDirichlet`. Its proof reaches `artinCriticalStrip_of_criticalLine` and not
  `heckeCriticalStrip_of_criticalLine` nor `New.grh` (`scratch/uses.out`); inside OpenAI's tree the Artin strip theorem
  passes through their own `HeckeNonvanishing` (Brauer induction).
- `generalizedRH_artin`: the GRH root's statement (`L(χ, s) ≠ 0` for `Re s > ½`, `χ ≠ 1 ∨ s ≠ 1`) through that door and
  `RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine`.
- `isEulerFactor_of_hasArtinEulerFactors`: for every OpenAI Artin Euler denominator `D` of `ρ` over a Galois `F/K` and
  every prime `v` of `𝓞 K` there is `P` with Alpöge's `Alpoge.ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v P` and
  `D v s = P(Nv^{−s})`. Joins Alpöge's Artin statement layer (`inertiaInvariants`, `IsFrobeniusAt`, `IsEulerFactor`) with
  OpenAI's `HasArtinEulerFactors`: the two `inertiaInvariants` are the same term, and `IsArithFrobAt (𝓞 K)` is
  `IsFrobeniusAt` once `w.under = v` (`LiesOver`).
- `artinL_entire_zeros_on_line`: under Alpöge's `Alpoge.ArtinHolomorphy.Statement`, for every Galois `F/K` and every
  nontrivial irreducible `ρ` with some `ρ g ≠ 1`, there are OpenAI Artin Euler denominators `D` and an entire `f` with
  `∏_v (D v s)⁻¹ = f s` on `Re s > 1` and every zero of `f` in `0 < Re s < 1` on `Re s = ½` (OpenAI's `ArtinCriticalStrip`
  with `S = ∅`, `IsLFunction.unique`). Its open input is Alpöge's `ArtinHolomorphy.Statement` (the Artin conjecture form);
  the AlpogeZeros port's `ArtinHolomorphyProved` would discharge it. Nothing here imports `Ports/AlpogeZeros`.

### `RH.CyclotomicStitch.Nonvanishing` (R3-02)

- `heckeNonvanishing : OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeNonvanishing`: for every number field `K ⊆ ℂ`, every
  `χ : CFT.Hecke K`, every finite `S` and every `s` with `0 < Re s < 1`, `Re s ≠ ½`: `χ.L S s ≠ 0`.
- `artinNonvanishing : ArtinNonvanishing`: the same for `ρ.complexL S s`, `ρ : Artin qbar (GK K)`.
  Both are the body of OpenAI's private `criticalStrips_of_criticalLine` with `dedekindZeta_criticalLine` in place of the
  hypothesis; they join OpenAI's Transcendence-library `L`-functions (`CFT.Hecke`, `Artin`) to their Theorem on the
  Dedekind zeta function as public theorems.

### `RH.CyclotomicStitch.Primes` (R3-06, R3-07, R3-16)

- `splits_cyclotomic_of_modEq_one`: a prime `p ≡ 1 mod N` splits completely in `ℚ(ζ_N)` (OpenAI's `Primes.Splits`).
- `auxPrime_cyclotomic_of_grhCompact`: eventually in `m` there is a prime `p` with `m² ≤ log p ≤ 2m²` that splits
  completely in `CyclotomicField N ℚ`: the `auxPrime` field of OpenAI's `Primes.Chebotarev (CyclotomicField N ℚ)`, from
  grh-compact's `exists_prime_modEq_one_log_mem` at `M = 4N`, `A = 1`, `k = 2`, `U = W = m²`. The `band` field of
  `Chebotarev` is not built: OpenAI's `chebotarev` gives `Chebotarev K` for any Type `K` from `FrobAnalytic K`, and
  `FrobAnalytic` is proved (`frobAnalytic`) only for `K : IntermediateField ℚ ℂ`, not for the Type
  `CyclotomicField N ℚ`.
- `lambdaClass_eq_mass`: for a prime `d`, `M ≥ 1` and a prime `p` prime to `Md`, grh-compact's `lambdaClass d M p` is
  `2 log p · Σ mass σ_a p` over the classes `a mod Md` with `a ≡ 1 mod M` and `(a/d) = −1`, OpenAI's Frobenius mass on
  `ℚ(ζ_{Md})` (`RH.OpenAIERH.Join.mass_galPow`). Joins grh-compact's endgame weight (the prime sum of the inequality (⋆))
  with OpenAI's Frobenius-class count.
- `gaussSum_primitive_on_spin_circle`: for a primitive `χ mod q`, `q > 1`, the Gauss sum `g` is
  `RH.ShtukaRungs.satake q (arg g)`, `g` and `ḡ` are the roots of `X² − 2√q cos(arg g) X + q`,
  `‖g‖ = 2 · rungSpin (q + 1)`, `ḡ = q/g`, and `g = q^s` with `Re s = ½`. Joins grh-compact's
  `norm_gaussSum_of_isPrimitive` (every conductor) to `RH.ShtukaRungs.satake_facts`; `RH.ProofStitch` had prime moduli
  only.

### `RH.CyclotomicStitch.FE` (R3-15): Hecke's functional equation for ℚ(ζ_p) and ℚ(i)

The route is not the brief's (OpenAI's Tate thesis; see Not built). It writes `ζ_K` as a product of primitive Dirichlet
`L`-functions and applies Mathlib's functional equations `completedRiemannZeta_one_sub` and
`DirichletCharacter.IsPrimitive.completedLFunction_one_sub` (the template is the record's `RH.NFGolden.heckeFE_golden` for
`ℚ(√5)`, `intake/raw/plans_2026-12-13/nf_explicit/NFGolden.lean`).

- `completedDedekind K g s := |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} (g s/(s − 1))`, the body of `RH.NFExplicit.completed`
  (checked to be the same term by `scratch/HeckeFEAdapter.lean`).
- The place over `p` (`absNorm_deg_of_resPrime`, `card_pPlaces`, `omitDen_eq`): in `ℚ(ζ_p)` every place over `p` has norm
  `p` and degree `p − 1`, and there is one (Mathlib's `inertiaDeg_eq_of_prime`, `ramificationIdx_eq_of_prime`, with
  `RH.OpenAIERH.Join.sum_deg_pPlaces`), so `omitDen (ℚ(ζ_p)) p s = 1 − p^{−s}`.
- `prod_LFunction_eq`: `∏_{χ mod p} L(χ, s) = (1 − p^{−s}) ζ(s) ∏_{χ ≠ 1} L(χ, s)` for `s ≠ 1` (Mathlib's
  `LFunctionTrivChar_eq_mul_riemannZeta`).
- `dedekindZeta_eq`: **`ζ_{ℚ(ζ_p)}(s) = ζ(s) ∏_{χ ≠ 1 mod p} L(χ, s)` on `Re s > 1`, every place included**: the first
  pass's `dedekindZeta_mul_omitDen` divided by `1 − p^{−s}`.
- `continuation_eq`: every entire `g` with `g = (s − 1) ζ_{ℚ(ζ_p)}` on `Re s > 1` has `g(s)/(s − 1) = ζ(s) ∏_{χ ≠ 1} L(χ, s)`
  on `ℂ ∖ {1}` (`RH.ERHBridge.ERHBridge.eqOn_compl_one`).
- Characters: `isPrimitive_of_ne_one` (every `χ ≠ 1` mod `p` is primitive), `orderOf_neg_one_units`, `card_parity`,
  `card_even`, `card_not_even` (`(p − 1)/2` even and `(p − 1)/2` odd, from the first pass's
  `card_filter_apply_eq_mul_orderOf` at `a = −1`), `card_erase_one` (`p − 2` nontrivial).
- `prod_gammaFactor`: `∏_{χ mod p} gammaFactor χ s = Γ_ℂ(s)^{(p−1)/2}` (Mathlib's `Gammaℝ_mul_Gammaℝ_add_one`).
- `gammaR_ne_zero`, `gammaFactor_ne_zero` (off the integers), `absDiscr_cpow` (`|d_{ℚ(ζ_p)}|^{s/2} = (p^{s/2})^{p−2}`,
  Mathlib's `discr_prime`).
- `completedDedekind_eq`: off the integers, `Λ_{ℚ(ζ_p)}(s) = ξ(s) ∏_{χ ≠ 1} p^{s/2} Λ(χ, s)` (Mathlib's
  `nrRealPlaces_eq_zero`, `nrComplexPlaces_eq_totient_div_two`).
- Root numbers: `rootNumber_mul_rootNumber_inv` (`ε(χ) ε(χ⁻¹) = 1` for `χ ≠ 1`, from Mathlib's
  `gaussSum_mul_gaussSum_eq_card`), `prod_rootNumber` (`∏_{χ ≠ 1} ε(χ) = 1` when every real `χ ≠ 1` has `ε(χ) = 1`,
  `Finset.prod_involution` with `χ ↦ χ⁻¹`), `prod_erase_inv`.
- **`completedDedekind_one_sub`**: for an odd prime `p` and the hypothesis
  `hsign : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ⁻¹ = χ → χ.rootNumber = 1` (Gauss's sign of the quadratic Gauss sum:
  the only such `χ` is the Legendre symbol), every entire `g` with `g = (s − 1) ζ_{ℚ(ζ_p)}` on `Re s > 1` has
  `completedDedekind (ℚ(ζ_p)) g (1 − s) = completedDedekind (ℚ(ζ_p)) g s` for `s` not an integer: `RH.NFExplicit.HeckeFE`
  at `ℚ(ζ_p)`. Joins Mathlib's Dedekind zeta of `ℚ(ζ_p)` with Mathlib's Dirichlet functional equations, through OpenAI's
  Euler product (`dedekindZeta_mul_omitDen`) and Mathlib's cyclotomic ramification and discriminant.
- `stdAddChar_natCast`, `natCast_cpow_half`, `fact_prime_five`, `neZero_of_prime` (helpers; the last two local instances).
- `gaussSign_three`: the nontrivial `χ` mod `3` is odd with Gauss sum `i√3`, root number `1`. `gaussSign_five`: the real
  nontrivial `χ` mod `5` is even with Gauss sum `√5`, root number `1`.
- `completedDedekind_one_sub_three`, `completedDedekind_one_sub_five`: **Hecke's functional equation for `ℚ(ζ_3)` and
  `ℚ(ζ_5)`, unconditional**, for every continuation.
- `openai_continuation`: under `hsign`, OpenAI's continuation from `RH.OpenAIERH.dedekindZeta_criticalLine (ℚ(ζ_p))` is
  entire, `g(1) ≠ 0`, `g = (s − 1) ζ_K` on `Re s > 1`, its strip zeros are on `Re s = ½`, and it satisfies Hecke's
  equation: OpenAI's ERH object and the von Koch route's completed zeta on one `g`. `openai_continuation_three`,
  `openai_continuation_five`: the same with no hypothesis.
- In `GaussianFE`: `chiC_three`, `chiC_two`, `chiC_odd`, `chiC_isPrimitive` (conductor `4`: conductor `2` would make
  `χ₄(3) = 1`, through `factorsThrough_conductor` and `changeLevel_eq_cast_of_dvd'`), `chiC_inv`, `rootNumber_chiC`
  (Gauss sum `2i`), `discr_four` (`|d_{ℚ(i)}| = 4`), `nrRealPlaces_four`, `nrComplexPlaces_four`,
  `continuation_eq_four` (from `RH.ShtukaRH.dedekindZeta_eq_gaussLFun`), `completedDedekind_eq_four`
  (`Λ_{ℚ(i)} = ξ(s) · 4^{s/2} Λ(χ₄, s)`), **`completedDedekind_one_sub_four`** (Hecke's equation for `ℚ(i)`, for every
  continuation) and `openai_continuation_four` (OpenAI's continuation at `ℚ(i)`: ERH and Hecke's equation on one `g`).
  `χ₄` here is the tree's `RH.Plans.DedekindGaussian.chiC`.

## Not built

- R3-15 as the brief states it (OpenAI's Tate thesis gives `RH.NFExplicit.HeckeFE` for every number field). Built
  instead: `HeckeFE` at `ℚ(ζ_p)` under Gauss's sign and at `ℚ(ζ_3)`, `ℚ(i)`, `ℚ(ζ_5)` with no hypothesis, through
  Mathlib's Dirichlet functional equations (`RH.CyclotomicStitch.FE` above). What is still open on that route:
  - Gauss's sign for the Legendre symbol mod every prime `p` (`hsign`). It is not in Mathlib at the pin and not in the
    record: `grep -rniE "gauss.?sum.*(sqrt|sign)|sign.*gauss.?sum|gaussSign|quadraticGauss|gauss_sign|gaussSum_eq_sqrt"`
    over every `*.lean` outside Mathlib found NFGolden's `gaussSum_chi5` (`p = 5`), `‖g‖ = √p` statements
    (CyclicCode, ProofStitch, PrimeWindows) and grh-compact's `Lib/Weil/Construction/GaussSumSign.lean`
    (`eq_one_of_orbits`, a sign lemma for orbits of an order-four map, not the quadratic Gauss sum of `ℤ/p`; its one
    importer `Lib/General/Algebra/InertResidue.lean` counts fixed points of an involution); the same pattern over
    Mathlib found nothing. Mathlib has `gaussSum_sq` (`g² = χ(−1) p`) only. The cancellation of the
    nonreal pairs is proved (`prod_rootNumber`); the real character is the one place the sign enters.
  - Composite `N` other than `4`: the conductors of the imprimitive characters, the conductor–discriminant formula
    against Mathlib's `IsCyclotomicExtension.Rat.discr`, and the Euler factors at the ramified primes of `ℚ(ζ_N)`
    (Mathlib has `inertiaDeg_eq` and `ramificationIdx_eq` for `N = p^{k+1} m`).
  - Number fields that are not abelian: no route through Dirichlet characters. The Tate-thesis route below is the one.

  The Tate-thesis route as the brief proposed it does not work with what exists. The missing piece is an explicit evaluation of OpenAI's local zeta integral of the Fourier transform of
  their standard test at every place: their `Test.Z_fe` is the Tate identity `Z f ψ s = Z (hat f) ψ⁻¹ (1 − s)`, and the
  ratio of `Z (hat ψ⁻¹.standard)` to `Z ψ.standard` is only `dual_product`'s unevaluated entire `F`, and only for
  `[IsTotallyReal K]`. The Γ-form `|d_K|^{s/2} Γℝ^{r₁} Γℂ^{r₂}` needs, at a finite place, the transform of the indicator
  of `𝓞_v` (the inverse different and its norm), and at a complex place the transform of `exp(−2π|z|²)` in their measure
  (their `gammaFactor` there is `π · Gammaℂ`). Searched for a Lean completed Dedekind zeta with its functional equation:
  `grep -rlniE 'completed.?dedekind|dedekind.?(zeta)?.?(functional|_fe|FE\b)|HeckeFE|2610\.38870|completedZetaK|LambdaK'`
  over every `*.lean` outside `.lake`; only `intake/raw/plans_2026-12-13/nf_explicit/` (NFExplicit, and NFGolden's
  ℚ(√5) case) matched, and the outside Lean of arXiv:2610.38870 is not on disk. NFExplicit has two `sorry` nodes, so it
  cannot be moved into `Vendor/`; its own `IsContinuation` is a conjunction, not OpenAI's structure, and `FiniteOrder g`
  is a third open input of `lcmBoundK_of_criticalLine`.

## Memory and time

- Imports probe (`scratch/Imports.lean`): peak 7435 MB, 34 s.
- `lake env lean` on each file: `CyclotomicZeta` 7338 MB, 17 s; `ArtinDirichlet` 6768 MB, 6 s; `OaiNonvanishing`
  6697 MB, 8 s; `PrimeWindows` 7563 MB, 14 s.
- `lake build` of each module (dependencies replayed, nothing else rebuilt): `CyclotomicZeta` 17 s in Lake, 23 s in
  all (peak 7821 MB), `ArtinDirichlet` 14 s, 19 s (7150 MB), `PrimeWindows` 30 s, 37 s (7926 MB), `OaiNonvanishing` up
  to date (827 MB, 7 s). Earlier builds of the same modules peaked at most 8055 MB.
- `Axioms.lean`: 7524 MB, 28 s; 49 entries (44 theorems, `placesOver`, `omitDen`, `omitLocal`, `galRep`,
  `instGaloisKc`).
- The quick test `scratch/Uses.lean` (a walk over the constant closure, run under the same wrapper) peaked at 9821 MB
  and took 649 s on the current oleans (10205 MB, 208 s on an earlier run); it is a scratch run, not a module.
- Second pass (R3-15), under a watchdog in the session scratchpad: `lake env lean` on `CyclotomicFE` 7317 MB, on
  `GaussianFE` 7653 MB; `lake build` of `CyclotomicFE` 17 s in Lake (7557 MB) and of `GaussianFE` 17 s (7804 MB), with
  every dependency replayed; `scratch/HeckeFEAdapter.lean` 7659 MB; `Axioms.lean` 7787 MB, 96 entries.
- Highest peak of a module or of `Axioms.lean`: 8055 MB.

## How to check

`lake build Vendor.Whole.Dec24.CyclotomicStitch.GaussianFE Vendor.Whole.Dec24.CyclotomicStitch.PrimeWindows
Vendor.Whole.Dec24.CyclotomicStitch.ArtinDirichlet Vendor.Whole.Dec24.CyclotomicStitch.OaiNonvanishing`, then
`lake env lean intake/raw/plans_2026-12-24/rh_cyclotomic/Axioms.lean`; every entry of `axioms.out` shows at most
`propext`, `Classical.choice`, `Quot.sound`.
