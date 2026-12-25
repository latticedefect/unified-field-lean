# mordell_weil: where Mordell–Weil for E(ℚ) is, and what bringing it to our pin takes (2026-12-19)

Tom, 2026-12-19: "in RH lean with all the vendored stuff we should easily have BSD solved"; "Start Mordell–Weil";
"levent should have published it or stevenson links"; "did you check levents new stuff sutherland repo".

Then: "levent should have a path with heights we have lee yang okay why not read the bridge and then port and figure out
how to make this work".

Then: "Fetch and port" (Stoll's Mordell–Weil theorem; section "Fourth pass").

The Lean is in the tree at `Vendor/Whole/Dec19/MordellWeil/` (sections "Third pass" and "Fourth pass" below); `prepare.py`
and `prepare_stoll.py` write it from `upstream/`; `Axioms.lean`, `axioms.out`, `AxiomsStoll.lean`, `axioms_stoll.out` and
`PORT_LOG.md` are here. Nothing here is a receipt.

## What BSD needs and what the tree has (read off the Lean)

| Piece | In the tree or the pin | Missing |
|---|---|---|
| `L(E, s)` at `s = 1` | Mathlib `WeierstrassCurve.LSeries` (`Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean`), the Dirichlet series of the Euler product; no use of it anywhere in the tree | continuation to `s = 1`, i.e. modularity of every `E/ℚ` |
| Modularity | `WeierstrassCurve.IsModular` is a definition (`Vendor/FLT/Definitions/Def_FLTPrelim_Modularity.lean:101`); `SemistableModularity` is a `Prop` marked "Stated, not proved" and a hypothesis of `no_freyPackage` (`Vendor/Whole/Dec14/FreyStitch/FreyModularity.lean:172`) | a theorem proving `IsModular` for any curve |
| Rank of `E(ℚ)` | Mathlib `AddCommGroup.fg_of_descent'` (`Mathlib/GroupTheory/Descent.lean`); `Mathlib/NumberTheory/Height/EllipticCurve.lean` at our pin is 56 lines and ends in a TODO | Mordell–Weil: no naive height on `E`, no weak Mordell–Weil |
| Rank equals order of vanishing | `Ports/GrhCompact/Lib/Cyclotomic/Kolyvagin`, `…/OddSha` bound class groups of abelian CM fields (Mazur–Wiles, Greither); `Ports/GrhCompact/New/Selmer/*` are Selmer modules of Galois representations over CM fields; `…/PadicHodge/BlochKato/BlochKato.lean` is the local rank formula | Selmer group of an elliptic curve, Heegner points, Gross–Zagier for `L'(E,1)`; and for rank at least 2, a method |

`RiemannHypothesis` and the Dirichlet GRH root say where zeros lie; neither says anything about the order of vanishing of
`L(E, s)` at `s = 1`.

## Outside, as found on 2026-12-19

1. **Michael Stoll, `MichaelStollBayreuth/EllipticCurves`** (GitHub, Apache-2.0, commit `3e6f7182`, pushed 2026-12-07,
   Lean `v4.37.0-rc2`, Mathlib `b9f57494`). Mordell–Weil over every number field, no `sorry`:
   `WeierstrassCurve.Affine.fg_point_of_numberField : IsAddFG W.Point` in `EllipticCurves/MordellWeil.lean` (read end to
   end). It is the descent theorem applied to the weak Mordell–Weil theorem
   (`finiteIndex_range_nsmulAddMonoidHom_two`, `WeakMordellWeil.lean`) and the approximate parallelogram law for the naive
   height. The same repository has the 2-Selmer group of `E`, the rank bound `pow_rank_le_card_of_range_μ_le`, and
   `E(ℚ) ≅ ℤ` for `y² = x³ − x + 1` (`RankExample.lean`); those are outside the closure below.
2. **Andrew Sutherland, `AndrewVSutherland/alpoge-anon-claude`** (GitHub, Apache-2.0, commit `91ea0fd9`, 2026-12-16; Lean
   `v4.34.1`, Mathlib `d13f23b7`): the proofs of Levent Alpöge's 41 statements in a readable edition, 35,420 modules. No
   Mordell–Weil theorem was found in it. Searched: `names/final-modules.tsv` (every module path), `names/directories.tsv`
   (every directory's description), `names/renames.tsv` (the 2,193 chosen names with descriptions), `further/theorems.tsv`
   (the 60 further theorems). What it does have on the same ground:
   - `CanonicalHeights.canonicalHeightLawsAndExistence`: for every abelian variety over a number field the canonical
     height exists as the limit of `h(nP)/n²` and satisfies the exact parallelogram law;
   - `CanonicalHeights.HeightGap`, `LangSilverman`; `ProjectiveLineBounds.ellipticTorsionPolyBound` (uniform torsion bound
     for elliptic curves over number fields);
   - `P/EffectiveFaltingsCosets/FiniteRankCosets/` (Mordell–Lang for groups of finite rank, which takes a finitely
     generated group as given);
   - `ArtinLSeries.Unconditional.regularizedArtinGRH`, `regularizedArtinHolomorphy` (Artin `L`-functions).
   Nothing found there on `L(E, s)`, modularity, Selmer groups of elliptic curves or BSD.
3. **Levent Alpöge's 41 statements** (`Vendor/Whole/Dec13/AlpogeStatements/`, from `alpo.ge/statements_only.tar.gz`): none
   is Mordell–Weil; "Mordell" there is the Mordell conjecture (Faltings). `.lake/alpo` is no longer on disk.
4. **OpenAI's October 2026 release**, as listed in `intake/raw/openai_bridge/CONTENTS.md:32–59` and `:141–159`: item 002
   claims the full BSD formula for every `E/ℚ` whose `q`-power Selmer group has corank 0 or 1 at some prime, with finite
   Sha; item 006 claims Goldfeld's conjecture, and with 002 full BSD for a density-one set of quadratic twists of every
   curve; item 030 claims modularity over imaginary quadratic fields. These entries carry no Lean link in `CONTENTS.md`
   (items 005, 008 and others do) and `intake/raw/openai_bridge/lean/docs/` is not on disk. Selmer corank at least 2 is
   outside all of them.
5. One web search on a BSD proof: no accepted proof of the full conjecture; David Ang's January 2026 talk is a blueprint
   for BSD in Lean.

## The closure of `fg_point_of_numberField` in Stoll's repository

Walked from the import lines, file by file (`gh api`, nothing saved):

| Bytes | Lines | Module |
|---|---|---|
| 6,303 | 133 | `EllipticCurves.MordellWeil` |
| 42,229 | 784 | `EllipticCurves.WeakMordellWeil` |
| 32,096 | 695 | `EllipticCurves.DescentMap` |
| 11,097 | 222 | `EllipticCurves.VariableChange` |
| 27,856 | 562 | `EllipticCurves.Mathlib.Basic` |
| 20,782 | 420 | `EllipticCurves.Mathlib.FractionalIdeal` |
| 9,259 | 181 | `EllipticCurves.Mathlib.NumberField` |
| 34,480 | 690 | `EllipticCurves.Mathlib.Polynomial` |
| 24,939 | 460 | `EllipticCurves.Mathlib.SIntegers` |
| 34,604 | 670 | `EllipticCurves.Mathlib.SelmerGroup` |

10 files, 243,645 bytes, 4,817 lines, no `sorry`. Only `MordellWeil.lean` has been read end to end.

Of the closure's 31 Mathlib imports, 4 are not at our pin (`0df444a`):

| Bytes at `b9f57494` | Module |
|---|---|
| 7,611 | `Mathlib.GroupTheory.QuotientGroup.UnitsModPow` |
| 33,966 | `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation` |
| 21,635 | `Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion` |
| 5,675 | `Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification` |

The last three are our single `Mathlib/RingTheory/DedekindDomain/AdicValuation.lean` split into a folder. Files that exist
at both pins and differ in size: `Mathlib/NumberTheory/Height/EllipticCurve.lean` (5,064 against our 1,997),
`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean` (11,646 against 7,965),
`Mathlib/RingTheory/DedekindDomain/SelmerGroup.lean` (10,011 against 10,343), `Mathlib/GroupTheory/Descent.lean` (11,011
against 11,140). Names the closure uses that no file at our pin contains: `naiveHeight`, `approx_parallelogram_law`,
`IsAddFG`, `IsMulFG`, `Units.ModPow`, `finite_selmerGroup`, `finite_classGroup_integralClosure`,
`fg_units_integralClosure`, `equivVariableChange`. Where each of these is defined upstream has not been traced.

## Not read

- The other nine files of Stoll's closure, and the Mathlib files at `b9f57494`.
- In Levent's project 10: the 32 other files of `CanonicalHeightBounds/`, and everything his Lang bound and torsion bound
  rest on. `Corollaries4.lean` and `MaxCondition.lean` were read in part (fetched, in `upstream/`).
- Sutherland's repository beyond its README and the four tables named above; its file tree is too large for one listing
  (cut off at 61,691 entries) and GitHub code search returned nothing for it.
- `alpo.ge` itself for anything released after 2026-12-12.
- OpenAI's BSD papers (items 002, 006, 030) and whether Lean for them exists anywhere.
- `intake/raw/thesis_*` notes that mention BSD; the 285 elliptic-curve files in `intake/raw/prove2me_fetch`; the six tree
  files that mention Gross–Zagier; `dag/viewer/index.html`.

## Second pass on Levent's Lean (Tom: "find it in levent and think and plan about this")

GitHub code search does index the Sutherland repository (a known name returns its files). In it:

- `AddGroup.FG` occurs in 2 files, both under `P/SzpiroConjecture/`; `fg_of_descent` and `AddSubgroup.FG` in none. There is
  no finite generation of `A(K)` by descent.
- `Module.rank ℤ` with `RationalPoint` occurs only in the Lang–Silverman statement and its internal counterpart
  (`P/EffectiveAbelianVarieties/AbelianVarietyFoundations/Embedding.lean`, `ForAllData.lean`).
- `P/FaltingsHeightBounds/SmoothModels/WeierstrassCurveProjective.lean` (projects 01 and 03), read end to end
  (`upstream/sutherland/…`): it is not a bridge. It builds one curve, `⟨∛28, 0, 1, 0, 0⟩` over `ℚ(∛28)` with `Δ = 1`, as
  an abelian variety with a proper smooth model in every dimension by products. The passage from a Weierstrass curve to
  his `AbelianVariety` enters it as a hypothesis (`hIdeal_12`); where that is proved has not been found.

What his published Lang–Silverman statement, already in the tree, defines
(`Vendor/Whole/Dec13/AlpogeStatements/LangSilvermanConjecture.lean`):

- `AbelianVariety F` (`:107`): a proper, geometrically integral group object over `Spec F`; `RationalPoint A` (`:319`) with
  its `AddCommGroup`.
- `Embedding.canon` (`:332`): the canonical height, the limit of `h(nP)/n²`.
- `Embedding.reg` (`:334`): the determinant of `(ĥ(Pᵢ + Pⱼ) − ĥ(Pᵢ) − ĥ(Pⱼ))/2`, the regulator.
- `HeightGap` (`:359`): `ĥ(P) ≥ 1/B` off torsion, and at most `B(√(BT) + 1)^r` points of height at most `T` in any
  subgroup `Γ` with `Module.rank ℤ Γ ≤ r`.
- `SmoothModel`, `IsNeron` (`:223`, `:236`), `TopFormModel.archSqNorm` (`:32`): Néron models and the archimedean norm of a
  top form, the Tamagawa and period terms.

`HeightGap` does not give Mordell–Weil: it bounds points inside a subgroup of given rank and is consistent with infinite
rank. Finite rank is the weak Mordell–Weil theorem, which his tree does not state. So on the arithmetic side of the BSD
formula his statements supply the regulator, the torsion bound, the Néron model and the period, and Stoll supplies the
finite rank and the 2-Selmer group. Neither supplies `L(E, s)`.

## Third pass: Levent's heights path, read and brought to our pin

His path with heights for elliptic curves is not on his `AbelianVariety`. It is in project 10
(`projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/CanonicalHeightBounds/`, 39 files), on Mathlib's own
`(shortWeierstrass A B).toAffine.Point`, `y² = x³ + Ax + B` over `ℚ`, with the canonical height
`filterLimUnder P = lim h(2ᵐP)/4ᵐ` of Mathlib's naive height. Statements are chained as named conditions; read from
`NegCubicDiscr.lean` (every line):

| His name | What it says | Where proved |
|---|---|---|
| `CorollariesCondition_24` | the limit exists; `ĥ(nP) = n²ĥ(P)`; the parallelogram law; `ĥ(P) = 0 ⇔` torsion | `powIdentityAddIdentity`, closure 7 files, **in the tree** |
| `NaiveHeightLogMaxCondition` | `\|ĥ − h\| ≤ C·log H(E)`, one `C` for all curves | not traced |
| `PrimeConditionIsOfFinAddOrder` | Lang's lower bound `ĥ(P) ≥ c·log H(E)` off torsion, on scaling-minimal curves | from `PrimeConditionMaxCondition_2` (his Szpiro); closure not walked |
| `IsOfFinAddOrderAddOrderOfCondition_2` | one bound for the order of every torsion point of every curve | same |
| `LogMaxCondition_2` | integral points have `log\|x\| ≤ c·log H` (Hall–Lang) | from his abc; not walked |
| `PrimeConditionAddSubgroupCondition_2` | at most `C^(1 + rank G)` integral points in a finitely generated subgroup `G` | `Corollaries4.corollariesInProof_330` from the five above |

Every one of his statements that mentions a rank takes a finitely generated subgroup as given
(`G.FG`, `Corollaries4.lean:98`). He does not prove Mordell–Weil; he does not need it.

`powIdentityAddIdentity` is Tate's telescoping limit, written for any abelian group with a function satisfying the
approximate parallelogram law and vanishing at `0`, then applied to Mathlib's `Affine.approx_parallelogram_law` and
`Affine.finite_naiveHeight_le`. Those two are Michael Stoll's, in Mathlib at his pin (`d13f23b`) and not at ours.

In the tree, 12 modules, all built on Lean v4.33.1 / Mathlib `0df444a`, standard axioms (`axioms.out`):

- `MathlibFormula`, `MathlibPoint`, `MathlibAddSubMap`, `MathlibNaiveHeight`: the declarations of four Mathlib files at
  `d13f23b` that our pin lacks, verbatim, cut by anchor lines (`upstream/mathlib_d13f23b/`). One line added
  (`import all` of Mathlib's `AddSubMap`, whose `sym2x` is not exposed) and one left out (a deprecated alias whose name is
  a theorem at our pin). They give `Point.naiveHeight`, `approx_parallelogram_law`, the Northcott instance,
  `finite_torsion`. The other Mathlib differences between the pins in these files are renames.
- `CoprimeRadicalCondition`, `NaturalAndRelativeAbc`, `SharpInequalityAt`, `Superelliptic`,
  `WeierstrassCurveHeightOneSpectrum`, `NegCubicDiscr`, `PowIdentityAddIdentity`: his seven files, each read end to end,
  under `namespace Alpoge`, imports renamed, no repair of the mathematics.
- `HeightDoor` (`RH.MordellWeil`, written here): `fg_point_of_weak` (over any number field, `E(K)/2E(K)` finite gives
  `E(K)` finitely generated); `canon_nonneg`, `canon_pos`, `canon_zsmul`, `canon_parallelogram`, `canon_eq_zero_iff`; the
  polarisation of any function with the parallelogram law is symmetric and biadditive (`polar_add_left`, from the cube
  identity `par_three`); the height pairing `pair` with `pair_self`, `pair_add_left`, `pair_add_right`;
  `fg_and_canon_pos`.

What this is and is not: the height half of Mordell–Weil and the quadratic form whose Gram determinant is the regulator.
The weak theorem is still the hypothesis `hweak`; it is Stoll's 10 files, not fetched.

## Fourth pass: Stoll's Mordell–Weil theorem on our pin

`WeierstrassCurve.Affine.fg_point_of_numberField : AddGroup.FG W.Point`, for every elliptic curve over a number field, builds
on Lean v4.33.1 / Mathlib `0df444a` with standard axioms (`axioms_stoll.out`). The weak theorem is
`finiteIndex_range_nsmulAddMonoidHom_two` (`Stoll/WeakMordellWeil.lean`): `E(K)/2E(K)` embeds by the `x − T` map into the
square classes of the étale algebra `K[X]/(f)`, with image in a 2-Selmer group that is finite by the class number theorem
and Dirichlet's unit theorem.

- `Stoll/{Mathlib/Basic, Mathlib/Polynomial, Mathlib/FractionalIdeal, Mathlib/SIntegers, Mathlib/SelmerGroup,
  Mathlib/NumberField, VariableChange, DescentMap, WeakMordellWeil, MordellWeil}.lean`: his ten files, written by
  `prepare_stoll.py` from `upstream/stoll/`. Against upstream, 57 of 4,817 lines differ outside the imports. Every change
  is in `stoll_edits.py` and marked `-- PORT:` in the tree: names our pin spells otherwise (`count_coeIdeal` is our
  `count_coe`, `AlgEquiv.ofCommutes` our `ofRingEquiv`, `dite_eq_left` our `dif_pos`), and tactics (our `lia` takes no term
  list, `algebra` does not exist at our Lean, one `grind` and one `convert`). No declaration is dropped.
- Statements changed only by three class names: their `IsMulFG`, `IsAddFG`, `HasUniqueDiv` are our `Group.FG`,
  `AddGroup.FG`, `IsAddTorsionFree`. The last was checked against Mathlib's definition at `b9f57494`
  (`Mathlib/Algebra/Group/Monoid.lean:571`, injectivity of `n • ·` for `n ≠ 0`).
- Thirteen `Mathlib*` modules carry declarations of Mathlib `b9f57494` that our pin lacks (`MathlibUnits`,
  `MathlibUnitsModPow`, `MathlibQuotientGroup`, `MathlibPolynomialDiv`, `MathlibToLin`, `MathlibClassGroup`,
  `MathlibSelmerGroup`, `MathlibIndex`, `MathlibFiniteness`, `MathlibFiniteAbelian`, `MathlibDirichletUnits`,
  `MathlibFiniteDimensional`, `MathlibSubgroupComap`). In four of them the statement is theirs with `IsMulFG`/`IsAddFG`
  read as `Group.FG`/`AddGroup.FG` and the proof rewritten on our API, the original quoted beside it
  (`Group.FG.of_ker_le`, the two subgroup instances, `Group.FG (𝓞 K)ˣ`). One additive twin
  (`AddUnits.ModNSMul.mk_eq_zero_iff_even`) is written out by hand because our `to_additive` mistranslates the literal `2`.
- The compile-and-map loop was run by an Opus agent under the port rules; `PORT_LOG.md` is its record (every edit with its
  reason, every Mathlib declaration brought in, what was read end to end). Checked here afterwards: the final module
  rebuilt, the scan clean, every changed line read against upstream, the class mapping checked at the source, and the 707
  declarations of this folder compared with `dag/graph.jsonl` and `dag/intake_graph.jsonl` (no name in common;
  `scratch/names.lean`).
- `RankDoor.lean` (`RH.MordellWeil`, written here): `weak` (the hypothesis of `fg_point_of_weak`, over every number
  field), `fg_shortWeierstrass`, `rank A B`, `mordellWeil_canon` (finitely generated, finite torsion, `canon` positive
  off torsion).

Not brought: Stoll's 2-Selmer group of `E`, his rank bound and `E(ℚ) ≅ ℤ` for `y² = x³ − x + 1` (`SelmerGroup.lean`,
`SelmerGroupNumberField.lean`, `RankExample.lean`, the formal-group files).

### Lee–Yang and the heights: where they meet

`RH.LeeYangHurwitz.stage a N s = ∏_{p < N} (1 − a_p p^{−s} + p^{1−2s})^{−1}` with `a_p² ≤ 4p`
(`Definitions/Def_RH_LeeYangHurwitz_Stage.lean`, `Theorems/Thm_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages.lean`).
For `a_p` the traces of `E`, the stage at the centre `s = 1` is the inverse of `∏_{p < N} N_p/p`, the product of Birch
and Swinnerton-Dyer's first conjecture, `∏_{p ≤ x} N_p/p ∼ C (log x)^r`. In the fugacity `z_p = p^{1/2 − s}` of
`RH.LeeYangPrimes.fugacity` (analytic normalisation) the centre is `z_p = 1` at every prime: zero field. Goldfeld (1982)
proved that this asymptotic implies the Riemann hypothesis for `L(E, s)` and `r = ord_{s=1} L(E, s)`, with
`C = √2 · e^{rγ} · r!/L^{(r)}(E, 1)` up to normalisation; Kuo–Murty and K. Conrad (2005) proved it equivalent to
`Σ_{p^k ≤ x} (α_p^k + β_p^k) log p = o(x log x)`. That prime sum is of the kind grh-compact's endgame bounds for Dirichlet
characters (`New/Endgame/PrimeError.lean`, `OneSidedCriterion.lean`). So on the analytic side the tree's two instruments,
the stages and the prime-error bound, meet exactly at the order of vanishing. None of this is in Lean for `L(E, s)`, and
none of it reaches the rank: the exponent `r` there is the analytic one.

The same exponent on the arithmetic side: with `canon` positive definite on `E(ℚ)/tors` and the group finitely generated,
the number of points with `canon P ≤ T` grows like `T^{rank/2}` (lattice points in a ball), with the regulator in the
constant. So the conjecture is that two growth exponents agree: points of bounded height over `ℚ`, and points modulo `p`
along the primes. That is the statement in the tree's own terms. Nothing found joins them.

Quick test (`scratch/stage_centre.sage`, output `scratch/stage_centre.out`, not a receipt): slopes of
`log ∏_{p ≤ x} N_p/p` against `log log x` between `x = 10³, 10⁴, 10⁵, 10⁶`:

| Curve | Rank | Slopes |
|---|---|---|
| 11a1 | 0 | 0.29, −0.08, 0.13 |
| 37a1 | 1 | 1.71, 0.95, 0.81 |
| 389a1 | 2 | 2.31, 1.17, 1.80 |
| 5077a1 | 3 | 1.83, 3.53, 2.93 |
| 234446a1 | 4 | 5.00, 4.20, 3.38 |

Ordered by rank, noisy, as the oscillation from the zeros makes it; five curves, one range.

## How BSD would work, from these pieces

Write `r = rank E(ℚ)`, `s_p` for the corank of the `p^∞`-Selmer group, `a = ord_{s=1} L(E, s)`.

1. `r ≤ s_p` always, by the Kummer map; equality is finiteness of `Ш[p^∞]`. Stoll's `card_range_μ` and
   `pow_rank_le_card_of_range_μ_le` are this at `p = 2`.
2. So the rank statement is two inequalities, `(A) s_p ≤ a` and `(B) a ≤ r`; together they give `r = s_p = a` and
   `Ш[p^∞]` finite.
3. `(A)`, Selmer bounded by the analytic order, is the Euler-system direction. It is a theorem for `a ≤ 1` (Kolyvagin,
   Kato). The tree's nearest machinery is grh-compact's: `selmerModule ρ S L B`
   (`Ports/GrhCompact/Lib/ClassField/Places/SelmerDefs.lean:76`) for any Galois representation, Bloch–Kato's local
   condition (`Lib/PadicHodge/BlochKato/BlochKato.lean`), tied primes that shrink Selmer groups
   (`New/Selmer/TwistTheorem.lean`), Ribet's method (`New/Selmer/RibetElement.lean`), group-ring elements interpolating
   twisted Hecke values (`New/Selmer/ValueFamilies.lean`). There the blocks are Hecke characters of a CM field and the use
   is "short Selmer groups give few congruences". For `E` the block is the 2-dimensional Tate module
   (`Vendor/FLT/Definitions/Def_EllipticCurve_TateModule.lean` has `TateModule` and its `rep`); the order in those
   group rings is an order in the twist variable, and nothing in the tree relates it to the order in `s`.
4. `(B)`, points from vanishing, is a theorem only for `a ≤ 1` (Gross–Zagier, Heegner points). OpenAI's item 002 claims
   all of BSD when `s_p ≤ 1` for some `p`. What is left is `s_p ≥ 2` for every `p`.
5. The function-field model, which is where shtukas live: `L(E, s)` is the characteristic polynomial of Frobenius on
   cohomology, `(A)` is Tate's inequality (cycle classes are Frobenius-fixed), and Yun–Zhang express the `r`-th derivative
   as a self-intersection on shtukas with `r` legs. `(B)` there is the Tate conjecture, equivalently `Ш` finite, and it is
   open there too. So a full shtuka theory over `ℚ` would give `(A)` and a derivative formula, not `(B)`.
6. The tree's candidate, `AbsShtuka` (`Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean`), has one leg; its
   Čerednik–Drinfeld instance is a quaternion class set with the one-leg Hecke shift, which is where Gross's formula
   (`a = 0`) and Gross–Zagier (`a = 1`) live. `Definitions/Def_RH_E8Hodge.lean` has the Hodge-index form on the
   complement of the trivial lattice (the Mordell–Weil space of an elliptic surface). No object with two legs is in
   the tree.

The real content is `(B)` at `s_p ≥ 2`, then `(A)` at `a ≥ 2`. Everything else is known mathematics that exists in some
Lean or can be stated on objects that do.

## Plan

Each step with what finishing it gives. Steps 1 to 4 put real objects under the statement; they prove nothing new. Step 5
is the only place something new can show up.

1. **Rank.** Bring Stoll's closure (the table above) to our pin at `Vendor/Whole/Dec19/MordellWeil/`. Gives
   `rank E(ℚ)` as a number. Then his `SelmerGroup.lean` and `SelmerGroupNumberField.lean` (closure not yet walked) for
   `r ≤ s_2`. Needs Tom's yes to fetch.
2. **Regulator.** Walk the closure of Levent's `WeierstrassCurveProjective.lean` and `canonicalHeightLawsAndExistence`
   in the Sutherland repository, and say its size before fetching anything. Gives `Reg(E)` and `ĥ` positive on
   `E(ℚ)/tors` as his theorem applied to `E`.
3. **Analytic rank.** From `IsModular E` and Mathlib's entire `L`-function of a cusp form
   (`Mathlib/NumberTheory/ModularForms/LFunction.lean`, `differentiable_L`; which levels it covers is not yet checked),
   define the order of vanishing at the centre. `IsModular E` stays a named hypothesis.
4. **The statement and the sandwich.** `BSDRank E`, and a theorem that `(A)` and `(B)` for one `p` give it together with
   `Ш[p^∞]` finite. This trades the conjecture for two named inputs; it is bookkeeping, and it fixes on real objects what
   has to be proved.
5. **Quick tests, on the tree's own one-leg moduli, no fetch.** For curves of rank 2 and 3 from LMFDB at several
   conductors (389, 433, 571, 5077 and others), on the definite quaternion class set of that level: the Gross points and
   the theta element in the group ring of a ring class group, and its order of vanishing in the augmentation ideal
   against the rank (Mazur–Tate, Bertolini–Darmon). Sage is at `/usr/local/bin/sage`. This measures whether the one-leg
   object sees rank 2 at all, and at what order.
6. **Read for mechanism, no port.** Levent's project 14 (how the zeros are controlled, and whether a central value or a
   multiplicity enters anywhere) and OpenAI's item 002 paper (what the converse uses), each read against `(A)` and `(B)`
   at `s_p ≥ 2`, written into this folder.

Done since this plan was written: the height half of step 1 and the canonical height of step 2, on `y² = x³ + Ax + B`
over `ℚ` (Third pass). Step 5 was run in a different form (the stage at the centre, above), not on the quaternion class
sets.

## Resume here

1. Done (Fourth pass): the weak theorem and Mordell–Weil are in the tree; `rank A B` is a number.
2. In `HeightDoor`: `pair` positive definite on a finitely generated group modulo torsion, the regulator as its Gram
   determinant, and the count of points with `canon P ≤ T`.
3. Trace where his `NaiveHeightLogMaxCondition` and Lang's bound are proved and walk those closures.
4. The stage at the centre for a modular `E`: state Goldfeld's implication on `RH.LeeYangHurwitz.stage`.

Another session's file, `Vendor/Whole/Dec18/TurokCmHartnollMp/UnitaryBridge.lean:172`, held a `sorry` while this was
written (reported by the post-command hook); not touched here.

## Fifth pass: scope of Alpöge's four implications, nothing ported (2026-12-25)

Tom: "Scope the port", "List the Sutherland project-10 files the four implications need; port nothing yet". The four are
the hypotheses that keep `RH.FourRows`' Szpiro, Hall, Lang and integral-point rows conditional
(`Vendor/Whole/Dec24/FourRows/FourRows.lean`): `QualitativeNaturalAbcCondition_31` (abc ⇒ Szpiro),
`QualitativeNaturalAbcCondition_17` (abc ⇒ Hall), `CorollariesCondition_98` (Szpiro ⇒ Lang's `ĥ(P) ≥ c log H(E)`) and
`CorollariesCondition_386` (Szpiro and Hall–Lang ⇒ at most `C^(1 + rank G)` integral points in `G`).

Where they are proved (readable edition, `AndrewVSutherland/alpoge-anon-claude` @91ea0fd9,
`projects/10-szpiro-over-rationals/src/`, read through the GitHub API, nothing saved):
- `P/SzpiroConjecture/MinimalDiscriminants/AbcStatementQualitativeNaturalAbc.lean` (release module `P.M97005`):
  `oneBound_152 : QualitativeNaturalAbcCondition_31`, `oneBoundAddPos : QualitativeNaturalAbcCondition_17`, and also
  `oneBound_96 : QualitativeNaturalAbcCondition` (the hypothesis of `FourRows.szpiro_minimal_of_abc`). No hypotheses.
- `P/SzpiroConjecture/CanonicalHeightBounds/HaffineLogLogHdisc.lean` (`P.M22159`):
  `hpropHdetHsubDepth : PrimeConditionMaxCondition_2 → PrimeConditionIsOfFinAddOrder`, which is `CorollariesCondition_98`;
  `rangeFilter_36 : PrimeConditionMaxCondition_2 → LogMaxCondition_2 → PrimeConditionAddSubgroupCondition_2`, which is
  `CorollariesCondition_386`. In the same file, closed in the same way: `hpropHdetHsubDepth_2` (one bound for the order of
  every torsion point, `CorollariesCondition_398`), `rangeFilter_35` (`_439`), `corollariesInProof_527` (Lang with
  `log |Δ|`, `_463`), `haffineLogLogHdisc`. The hypothesis-heavy forms (`hEInProof_3`, `hEInProof_6` in `HEHaffine.lean`,
  19 and 25 named conditions) are discharged inside this file's closure.

The closure, walked from import lines in the release's own text (`.lake/alpoge_dl/tar/Arithmetic_part10of14.tar.gz`,
project-10, read in memory; module paths through `names/final-modules.tsv`): **55 modules, 7,803 lines, 326 KB**; 17 for
the abc pair, 42 for the corollary pair, 4 shared. Lean `v4.34.1`, Mathlib `d13f23b7` (as the seven files already ported).
Mathlib imports: `Mathlib`, `NumberTheory.Height.Northcott`, `NumberTheory.Height.NumberField`, `NumberTheory.Padics.PadicNumbers`;
all three named modules exist at our pin. All 55 are `module` files; no `sorry`, `axiom`, `native_decide`, `unsafe`,
`implemented_by`, `elab` or `macro` in their code. None of the 55 is in `Ports/AlpogeZeros` (the release module numbers
differ from project-zeros').

Already in the tree (Third pass, `Vendor/Whole/Dec19/MordellWeil/`), 7 files, 963 lines: `NaturalAndRelativeAbc`,
`SharpInequalityAt`, `CoprimeRadicalCondition`, `Superelliptic`, `NegCubicDiscr`, `PowIdentityAddIdentity`,
`WeierstrassCurveHeightOneSpectrum`.

To port, 48 files, 6,840 lines (readable paths under `P/SzpiroConjecture/`, lines in parentheses):
- `MinimalDiscriminants/` (13): `AbcStatementQualitativeNaturalAbc` (35), `AddPos` (67), `CRelationKey` (63), `DivLtIffMax`
  (48), `DivPosDivLtIff` (45), `GcdGcdPosOfNeZeroLeft` (57), `LeTransMax` (15), `OnePosFindGreatest` (110),
  `OnePosFiniteIcc` (39), `OnePosFinrank` (49), `QualitativeNaturalAbc` (49), `SubNeZeroMax` (139),
  `SubNeZeroOneLeIffNeZero` (270).
- `CanonicalHeightBounds/` (35): `AddEquivOfBijective` (219), `CastRingHomMvPolynomial` (230), `Corollaries` (124),
  `Corollaries3` (213), `Corollaries4` (216), `CorollariesCondition` (49), `CorollariesCondition2` (15),
  `GcdDvdLeftGcdDvdRight` (99), `GcdGcdDvdLeft` (47), `HDPowIdentity` (27), `HEHaffine` (95), `HaffineLog` (109),
  `HaffineLogLogHdisc` (76), `HpropHdet` (233), `HsubDepth` (537), `HzeroWeierstrassCurve` (331), `LogHdisc` (154),
  `LogLogMax` (50), `LogMaxHstep` (198), `LogMaxSubset` (87), `MaxLogMax` (252), `NormPosIffEqOrNe` (433),
  `NotIsCoprimeZeroZero` (355), `OneNeZeroXRep` (82), `OnePosLog` (277), `PowDivisibilityPowLePowRight` (357),
  `PrimeConditionCondition` (41), `PrimePadicValInt` (182), `PrimePadicValuation` (123), `PushNot` (58), `RangeFilter`
  (249), `SubEqAddNeg` (129), `SubmoduleExtSublatticeSub` (132), `TotalWeightLog` (34), `XRepConditionCondition` (41).

Not checked yet: which Mathlib declarations at `d13f23b7` these 48 use that our pin lacks beyond those the four
`Mathlib*` shims of the Third pass already give (`naiveHeight`, `approx_parallelogram_law`, Northcott, `finite_torsion`);
that shows only in a build. The port would follow the Third pass: the readable edition's text, `namespace Alpoge`, imports
renamed to `Vendor.Whole.Dec19.MordellWeil.*`, `-- PORT:` lines only. With it, every row of `FourRows` §4 loses its
Alpöge hypotheses, on OpenAI's abc.

### Fifth pass, done: the 48 files ported and FourRows' Alpöge hypotheses dropped (2026-12-25)

Tom: "Port all 48", "Port both pairs, one build at a time, then drop FourRows' Alpöge hypotheses", "fix it and keep going".
- `upstream/sutherland/…/src/`: the 47 files fetched as they are at @91ea0fd9 (GitHub API, raw); `Corollaries4.lean` was
  fetched in the Third pass. `prepare.py` writes all 55 into `Vendor/Whole/Dec19/MordellWeil/` in import order, and now
  leaves a file alone when its text is unchanged (the seven of the Third pass are byte-identical).
- Built one module at a time (`lake build` per module, memguard floor 8000, the next build waiting for 12 GB free; after
  the OOM of 2026-12-25). Repairs, each marked `-- PORT:` in the file and listed in `prepare.py` (`EDITS`, `RENAMES`):
  - `ℤ • 0` and `ℕ • 0` on points: their `smul_zero` is our `zsmul_zero` (Corollaries4) and `nsmul_zero` (OneNeZeroXRep);
  - their `Finset.prod_le_prod₀`, `Finset.prod_le_prod`, `Finset.prod_le_prod_of_subset_of_one_le` are our
    `Finset.prod_le_prod`, `Finset.prod_le_prod'`, `Finset.prod_le_prod_of_subset_of_one_le'` (renamed in one pass);
  - their core `ite_eq_left`, `ite_eq_right` are our `if_pos`, `if_neg` (the shims of `OAI.PortShim` and
    `Lib.PortShimIte` are root names and are not imported, so that the two copies never meet);
  - the `namespace Alpoge` wrapper: six files have no section line (it goes before their first `namespace`), two close
    their section with a bare `end`, three leave a section open (closed before `end Alpoge`).
  No statement and no proof step changed.
- `RH.FourRows` (29 theorems, standard axioms, `Vendor/Whole/Dec24/FourRows/Axioms/FourRows.lean`): `szpiro_of_abc`,
  `hall_of_abc`, `szpiro_minimal_of_abc`, `lang_of_abc`, `order_pos_iff_canon_ge` with no hypothesis; new
  `lang_discr_of_abc`, `torsion_order_bounded`, `torsion_card_bounded`; `integralPoints_le_of_abc`,
  `integralPoints_le_order` keep `LogMaxCondition_2` (his Hall–Lang bound, not proved in project 10:
  `UniformCondition_11 : UniformImpl → LogMaxCondition_2`, with `UniformImpl` in project 05, `Range3.lean`).

## Sixth pass: scope of `LogMaxCondition_2` in project 05, nothing ported (2026-12-25)

Tom: "Scope UniformImpl", "List the project-05 files LogMaxCondition_2 needs; port nothing". `LogMaxCondition_2` (integral
points of `y² = x³ + Ax + B` have `log max(|x|, 1) ≤ c log max(H, 2)`) is the last hypothesis of `RH.FourRows`'
integral-point bounds. Project 10 does not prove it; project 05 (`projects/05-szpiro-fueter-polya-faltings-cosets`) does:
- `P/DiophantineApplications/SuperellipticHeights/Range3.lean` (`P.M19069`): `uniformCondition_12 : UniformCondition_11`,
  that is `UniformImpl → LogMaxCondition_2`, no hypotheses.
- `P/EffectiveVojtaInequality/RestrictionOfScalars/IocLeB.lean` (`P.M69823`): `iocLeB : AbcStatement.UniformImpl`, no
  hypotheses. `UniformImpl` (in the tree: `NaturalAndRelativeAbc.lean:38`) is abc over number fields of every degree with
  the discriminant: `ht x ≤ (1 + ε) · logarithmicRadical x + A (1 + log |disc F|)` for `[F : ℚ] = d`. OpenAI's abc
  (`OAI.NumberTheory.ABC.abc`) is over `ℕ` only, so it does not give it; the tree proves no `RelativeInequalityAt`.
So `LogMaxCondition_2 = uniformCondition_12 iocLeB`.

The closure, walked from the release's import lines (`.lake/alpoge_dl/tar/Arithmetic_part{6,7}of14.tar.gz`, project-05,
read in memory; paths through `names/final-modules.tsv`), every file listed in
`upstream/sutherland/project05_logmax_closure.tsv` (release module, path, lines, which target needs it, in the tree,
in `Ports/AlpogeZeros`):
- `iocLeB`: **2,220 modules, 286,595 lines**; `uniformCondition_12`: 36 modules, 7,101 lines; union **2,254 modules,
  293,642 lines, 15 MB** (2,192 `P`, 62 `Q`). Lean `v4.34.1`, Mathlib `d13f23b7`; 68 distinct Mathlib imports, all present
  at our pin. No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`; 9 files define macros, 1 syntax.
- By directory: `P/Framework` 1,581, `P/AbcPolynomialMethod` 168, `P/ResidueGeometry` 153, `P/GaussianGeometryEstimates` 78,
  `Q/WittVectorsAndTensors` 62, `P/GaussianGeometryMethod` 41, `P/DiophantineApplications` 34, `P/NumberFieldHouses` 28,
  `P/LocalDegreesAtPrimes` 27, `P/EffectiveVojtaInequality` 23, and 16 smaller directories.
- Already in the tree: 3 (the project-10 port's, identical release text). In `Ports/AlpogeZeros` with identical release text:
  69; with the same release number but different text (the projects' editions differ): 1,775; absent: 410. So about
  2,180 files are new.
- The `uniformCondition_12` side alone (given `UniformImpl`): 33 new files, all in
  `P/DiophantineApplications/SuperellipticHeights/` (`Range`, `Range2`–`Range5`, `LogBound`, `LogBound2`, `AdjoinSimple`, …).

What it is: Alpöge's uniform abc over number fields, the polynomial method (`AbcPolynomialMethod`) on his framework, about
40 times the size of the Fifth pass. A port of this size is the 6,500-file project-zeros port's kind (`Ports/AlpogeZeros`),
not the Third/Fifth pass's.
