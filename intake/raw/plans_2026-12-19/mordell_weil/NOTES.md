# mordell_weil: where Mordell–Weil for E(ℚ) is, and what bringing it to our pin takes (2026-12-19)

Tom, 2026-12-19: "in RH lean with all the vendored stuff we should easily have BSD solved"; "Start Mordell–Weil";
"levent should have published it or stevenson links"; "did you check levents new stuff sutherland repo".

No Lean has been written or fetched. This file is the lookup. Nothing here is a receipt.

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

- The other nine closure files, and the Mathlib files at `b9f57494`.
- Sutherland's repository beyond its README and the four tables named above; its file tree is too large for one listing
  (cut off at 61,691 entries) and GitHub code search returned nothing for it.
- `alpo.ge` itself for anything released after 2026-12-12.
- OpenAI's BSD papers (items 002, 006, 030) and whether Lean for them exists anywhere.
- `intake/raw/thesis_*` notes that mention BSD; the 285 elliptic-curve files in `intake/raw/prove2me_fetch`; the six tree
  files that mention Gross–Zagier; `dag/viewer/index.html`.

## Resume here

Waiting on Tom's yes to fetch the ten files above and the Mathlib files they need. Then: each file read end to end, placed
at `Vendor/Whole/Dec19/MordellWeil/`, brought to our pin by mapping names (no lines dropped), built one target at a time,
`#print axioms` on `fg_point_of_numberField`.
