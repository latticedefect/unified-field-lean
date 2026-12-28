# row0b_port — Alpöge's `Row0b` restated on our pin, and its representations as OpenAI's pure realizations

Tom, 2026-12-27: "do you need all of it? shouldnt don't we have this already", "can't you read it on asterism and see the graph on
how it owrks", then "Restate Row0b / Port Row0b's statement only; prove its output plus three named inputs gives IsPure". On the
build: "why is it so slow", "raise to 12", "can we jack it up please".

## Why this, and what the tree already had

The `GL_n` join of `../pole_port/` (`RH.GLnPolarized.zeros_on_line_of_pure`, `rankinSelberg_zeros_on_line`, `irred_of_order`)
takes OpenAI's `IsPure`: a Galois realization whose Frobenius roots are integral, in one number field, pure of weight `w`. The
input it needs from automorphic forms is the Galois representation of a regular algebraic polarized cuspidal `π`, with purity.

Searched first (`rg --no-ignore` over `Vendor`, `Theorems`, `Definitions`, `Ports`, `.lake`): grh-compact's
`sphericalCompat_std` (`Ports/GrhCompact`) is already in the tree: Galois representations for definite `U(n)` over CM fields with
`WeilData`; it has no purity. Alpöge's tree (`.lake/alpo`, lost 2026-11-27; public copy tamnd/riemann-lean) proves
`UpperTheory.GalStar.Row0b`. Read through ASTERISM Live (alpoge @54f24d40, the map only, not the source of the files): `Row0b`
is `galoisLocalGlobalStrong_recParameter := galoisRepresentations_of_thetaLift tLiftK`, Taylor's method: theta lifts, seeds
from Hecke characters through class field theory (`GeoOne`), congruences (`CongFinOdd`), trace limits (`LimWU4`,
`JointApprox`), then `CoreAll`, `Row0`, `Row0b`. Its proof cone is 66,168 modules; not ported.

**What the method teaches.** Congruences and limits of traces see the characteristic polynomials of Frobenius modulo `l^k`,
never the archimedean size `|α|`. So `PropsB` has no purity field, and cannot: purity is Ramanujan for `π`, a separate input.
Alpöge's literature form of the same theorem, `GlobalTheory.Published.GaloisRepOfPolarizedCuspidal` (BLGGT), carries it as
`IsGalRepOf.pure`.

## What was copied, and from where

From tamnd/riemann-lean `54f24d40f22dda515b978dfacfb3164991d30317`, folder `lean/src` (an exact copy of Alpöge's release of
2026-11-20; Lean v4.33.1, Mathlib `0df444a`, our pin; **no licence file**, copyright stays with the author:
`Ports/AlpogeRow0b/NOTICE.md`), the import cones of three statement files, walked by `scripts/row0b_cone.py`:

| root | cone |
|---|---|
| `Development/.../TypeConditions/WeightsConjBis` (`Row0b`, `PropsB`) | 3,151 |
| with `Development/.../LocalLanglands/IsRecTOfIsRec` (`UpperTheory.Zero.LLC.IsRecT`, the `recT` of `Row0b`) | 3,310 |
| with `Development/.../AutomorphicForms/BlochKatoSelmerVanishes` (`UpperTheory.V.Af.FrobEig`, `algSat`) | **3,437** |

`closure.txt` lists the 3,437; `MANIFEST.sha256` hashes them as copied. Scan: no `sorry`, `admit`, `native_decide`, `axiom`;
Mathlib imports only. **No repairs**: every file builds on our pin unchanged. `lakefile.lean` has `lean_lib «AlpogeRow0b»`
(`srcDir := "Ports/AlpogeRow0b"`, his lakefile's options: `autoImplicit false`, `maxSynthPendingDepth 3`, `maxHeartbeats
4000000`, `--tstack=400000`).

## Build

Inside `scripts/memguard.sh`, log `build.log` (progress and summary lines; the 10,624 linter warnings his files print are
dropped from the record).

1. `row0b_cone.py --batch 2` (the cap of 2026-12-25): 244 modules in 28 min.
2. `--batch 6` (Tom: "raise to 12"; the first pass measured a 7.2 GB largest process with 20.8 GB lowest free): to 291.
3. `--batch 12` (six at once had kept 26–33 GB free, about 750 MB a compile beyond the shared Mathlib pages): to 507, about 27
   modules a minute.
4. One `lake build` of the three roots, lake's own parallelism (Tom: "can we jack it up please"): the remaining ~2,930 in 23 min,
   about 125 a minute, **`Build completed successfully (12142 jobs)`**, lowest available 9.3 GB, largest Lean process 8.2 GB.

So the cap of two modules per lake call was the whole of the slowness; this cone builds safely at lake's own width on 48 GB.

## The dictionary: Alpöge's places are OpenAI's places

`Vendor/Whole/Dec27/GLnPolarized/AlpogeDictionary.lean` (`RH.GLnPolarized.Dict`). Alpöge reads a place of `K` in `Ω` as a
valuation subring `A` over a height-one prime `w` (`IsPlaceOver`, `Ine A`, `IsFrob A (normV w) σ`); OpenAI as a nonarchimedean
absolute value `P.abs` on `AlgebraicClosure K` over `v` (`Prolong v`, `Prolong.Inertia`, `Prolong.Arithmetic`). The join is
`vsub P := {x | P.abs x ≤ 1}`:
- `valuation_le_one_iff`, `valuation_lt_one_iff`, `abs_lt_one_iff`: its valuation and `P.abs` are below one at the same points;
- `isPlaceOver_vsub`; `normV_eq_q`: Alpöge's `normV` is OpenAI's `q` (both `Submodule.cardQuot`);
- `mem_dec_of_decomposition`, `mem_ine_of_inertia`, `isFrob_of_arithmetic`: OpenAI's decomposition group, inertia and arithmetic
  Frobenius at `P` are Alpöge's at `vsub P`; the two definitions are the same inequalities, one in a valuation, one in an
  absolute value;
- `standard_isFrob`, `standard_isPlaceOver`, `standard_mem_ine`: for OpenAI's `standard K` frame, `v.arithFrob` is an Alpöge
  Frobenius at `vsub (Prolong.canon v)` and `v.inertia ⊆ Ine`.

## The bridge

`Vendor/Whole/Dec27/GLnPolarized/AlpogeBridge.lean` (`RH.GLnPolarized.Alpoge`):
- `recT`, `row0bStatement := UpperTheory.GalStar.Row0b recT`: the statement, `recT` word for word his
  `UpperTheory.Gal.Int.recT` (which sits in a file importing the proof).
- `realization ι r`: the contragredient of `ι ∘ r` as an OpenAI `Rho`; `roots_realization`, `char_realization`.
- **`isPure_of_frobEig`**: continuous `r : Gal(K̄/K) →* GL_n(ℚ̄_ℓ)`, traces in a finite-dimensional `ℚ_ℓ`-subspace `L`, and at
  almost every `p` a multiset `B` with Alpöge's `FrobEig ι r p B`, `RootsPure (normV p) w B`, `RootsIntegral B`, `RootsIn E' B`
  ⟹ `IsPure (standard K) ℓ E' w (realization ι r)`. `Weak` from `L` (`LinearMap.continuous_of_finiteDimensional`); unramified
  from `standard_mem_ine`; the roots at OpenAI's Frobenius are `B` by `standard_isFrob` and `roots_multiset_prod_X_sub_C`.
- `isPure_of_props`: the same for the `r` of `PropsB recT`, whose `cont` field gives continuity.
- `row0b_isPure`: from `row0bStatement`, every regular algebraic polarized cuspidal `π` over a CM field has an `r` with `PropsB`
  whose realization is pure once the inputs hold.

`attribute [local instance high] instDecidableEqFin`: grh-compact sets `Classical.decEq` as an instance at priority 101
(`Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean:69`), which reaches this file through `Join.lean`; Alpöge's `FrobEig`
and `PropsB` were elaborated with `instDecidableEqFin` (as in `Vendor/Whole/Dec15/GlobalShtuka/GlobalShtuka.lean`).

**The inputs, corrected.** Not three but five: purity (Ramanujan, his `IsGalRepOf.pure`), integrality and one number field for
the roots (BLGGT), and two that the statement of `Row0b` does not reach: `FrobEig` at almost all places (his
`UpperTheory.Gal.SV.frob_of_props_alt`, from `PropsB recT`, his bundle `Hypotheses'` and the Satake parameters, with
`B = algSat n q (Satake)`; not ported), and the traces lying in a finite extension of `ℚ_ℓ` (Baire, for `Weak`).

**Not trivial.** `IsPure` is OpenAI's structure on `FPlace K` and `Prolong.canon`; the hypotheses are Alpöge's, on height-one
primes and valuation subrings; the content is the dictionary. The hypotheses are satisfiable: `r = 1`, `B` = `n` ones, `w = 0`,
`E' = ℚ`, `L = ℚ_ℓ`.

## Axioms

`Vendor/Whole/Dec27/GLnPolarized/Axioms/AlpogeBridge.lean`, built under memguard (14,878 jobs): all 18 declarations (12 of the
dictionary, 6 of the bridge) `[propext, Classical.choice, Quot.sound]` (`axioms.out`).

## `FrobEig` proved from the published local Langlands correspondence (`AlpogeLLC.lean`)

Tom, 2026-12-27: "yes port frob_of_props_alt", "use the asterid mcp", "what do we have that mirror that here", "is there a
cleaner local landands", "like we have the compact there is a clened up version no?", "do it".

**Why not `frob_of_props_alt` itself.** His `UpperTheory.Gal.SV.frob_of_props_alt`
(`ThresholdArguments/DenseThresholdCases/FrobOfProps.lean`) has an import cone of 31,718 modules (28,281 beyond this port).
Read through ASTERISM: it uses one field of his bundle `Hypotheses'` (`P.litN.aut.fin : AutomorphicFormsFiniteGL`), and
its local steps are his own construction of a correspondence (`UpperTheory.Zero.LLC.recTExists`: `artEx`, `cuspEx`,
`junkEx`, `extTw`, …, on `langlandsExhaustionGL_holds`, Bernstein–Zelevinsky finiteness, `chevalleyUnits'`,
`globalArtinReciprocity_holds`, `localArtinExists_holds`) and his principal-series theory (`unlFull`, `sphUnl`, `plainIff`,
`psForm`, `gdOf`). That is the substance of the 28,000 modules, not unused imports.

**The cleaner correspondence.** His tree states the published theorem, `GlobalTheory.Published.LocalLanglandsGL`
(Harris–Taylor 2001, Henniart 2000; `PublishedTheorems/AutomorphicForms₂/LocalLanglandsGL.lean`, in this port): a unique
`rc` with the laws `IsRec`, among them `sat` (Satake parameters `α` give `⊕ unr(α_i⁻¹)`) and `sph`. His own
`GlobalTheory.RealGal.satFrob_of_litN` (`IwahoriSphericalTransfer/RecAlgNormDiag.lean`) is this route for totally real
fields. grh-compact (Anthropic's compact edition of his GRH proof) removes the correspondence altogether: its
`SphericalCompat` states compatibility as "the Hecke polynomial kills Frobenius" (`sphericalCompat_std`, definite `U(n)`).

**Ported: 213 files** (1.9 MB, the cones of `HasSatakeOfIsSatVecGL`, `SatakeParameterSphericalProductSpehQuotients`,
`IsPolarizedTwistAbsPow`; listed in `closure.txt`, hashed in `MANIFEST.sha256`; scan clean), unchanged, one lake build:
10,856 jobs, 2 min, lowest available 17 GB. The port is 3,650 files.

**The Lean** (`Vendor/Whole/Dec27/GLnPolarized/AlpogeLLC.lean`, `RH.GLnPolarized.AlpogeLLC`, 13 theorems, `axioms.out`):
- copied word for word: `LocIsotypic`, `LocCompC`, `SatLoc` (definitions), `locCompC` (with `Hypotheses₂` narrowed to
  `AutomorphicFormsFiniteGL`), `satLoc` (his statement takes `Hypotheses₂`, his proof ignores it), `sat_equiv`,
  `hasSatake_of`, `val_inv_eq`; `rec_diag` and `frobEig_of_isRec` are his `rec_diag` and `frob_of` with an `IsRec`
  correspondence (its `sat` and `Laws.nu_eq`) in place of `extraV` and `recTExists`;
- new: `tor_diag`, `mono0_diag` (a diagonal Weil–Deligne representation has abelian image and no monodromy, which is what
  `PropsB.away`'s `AwayB.tor` asks, so no `gdOf`), `frobEig_of_props`, `frobEig_of_published`, `eventually_not_mem`,
  `isPure_of_published`, `row0b_isPure_published`.
- Elaboration needed `attribute [local instance high] instDecidableEqFin` (grh-compact's `Classical.decEq`),
  `set_option maxSynthPendingDepth 3` (his lakefile's), and `Formalism.ConjugateSelfDual.IsPlaceOver` written out
  (grh-compact has a root `IsPlaceOver`, the same definition).

**Inputs now.** `LocalLanglandsGL`, `DepthZeroTypeInertia` (used by his `isRecT_of_isRec`), `AutomorphicFormsFiniteGL`
(local components exist), and, for `IsPure`, the normalized Satake roots `algSat B` pure, integral and in one number field,
and the trace field. His tree proves `AutomorphicFormsFiniteGL` outright (`GlobalTheory.automorphicFormsFiniteGL`,
`Proofs/DivisorProofs/AutomorphicFormsFiniteGL.lean`, a further 1,336 files, not ported; my measurement fetched them into the
scratch cache, none is in the tree). `LocalLanglandsGL` and `DepthZeroTypeInertia` are proved nowhere in his tree; his
theorems take them as hypotheses too. **Not trivial, and what is not checked:** `FrobEig` and `IsPure` are substantive, and
the hypotheses are his formal statements of published theorems; that they are faithful (so the theorems are not vacuous) is
his formalization, not checked here.

## `AutomorphicFormsFiniteGL` discharged (`AlpogeFinite.lean`)

Tom, 2026-12-27: "Port the 1,336 files", "Download his proof's cone at ＠54f24d40, build it, discharge that input", "wait I
didn't say build the whole root", "okay thanks let it finish".

**Ported: 1,336 files**, the cone of his `GlobalTheory.automorphicFormsFiniteGL`
(`Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormsFiniteGL.lean`: Harish-Chandra's finiteness for `GL_n`
over totally complex fields, `harishChandra_finiteness_automorphic_GL_of_eigen` applied to
`harishChandraFinitenessTotallyComplexGL_proof`), unchanged: 995 `Development`, 183 `Formalism`, 133 `GroundTheory` (a new
top folder: added to the `AlpogeRow0b` globs), 21 `ReciprocityTheory`, 4 `Lemmata`. Scan clean (no `sorry`, `admit`,
`native_decide`, `axiom`); none was in the port before. The files are the ones fetched from raw.githubusercontent at the commit
while measuring the cone. One `lake build` of that one module (its import cone only, not the library): 12,273 jobs, 12 min,
lowest available 14.3 GB, largest Lean process 6.9 GB. The port is 4,986 files.

**The Lean.** `GlobalTheory.automorphicFormsFiniteGL`: `[propext, Classical.choice, Quot.sound]`. `locCompC_holds` (his
`LocCompC` with no hypothesis), `frobEig_of_localLanglands`, `isPure_of_localLanglands`, `row0b_isPure_localLanglands`:
`AlpogeLLC`'s theorems with it supplied, all standard (`axioms.out`). The inputs left on the Galois side: `LocalLanglandsGL`
and `DepthZeroTypeInertia` (hypotheses in his tree too), and purity, integrality, one number field for the Satake roots, the
trace field.
