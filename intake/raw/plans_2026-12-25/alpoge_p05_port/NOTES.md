# alpoge_p05_port: project-05's closure of `LogMaxCondition_2` ported into the tree (2026-12-25)

Tom: prove `Alpoge.Corollaries.LogMaxCondition_2`, the last hypothesis of `RH.FourRows.integralPoints_le_of_abc` and
`integralPoints_le_order` (`Vendor/Whole/Dec24/FourRows/FourRows.lean`). Scope: `../../plans_2026-12-19/mordell_weil/NOTES.md`,
"Fifth pass" and "Sixth pass"; the module table `../../plans_2026-12-19/mordell_weil/upstream/sutherland/project05_logmax_closure.tsv`.
Model: the project-zeros port, `../../plans_2026-12-23/alpoge_zeros_port/`.

## What it is

- Alpöge–Anonymous–Claude project-05 (`projects/05-szpiro-fueter-polya-faltings-cosets` in the readable edition), the
  anonymised edition of Sutherland's release, in `.lake/alpoge_dl/tar/Arithmetic_part6of14.tar.gz` and `…part7of14.tar.gz`
  (read in memory by `tools/release.py`; nothing unpacked). Lean v4.34.1, Mathlib d13f23b7 (`upstream_*`). Apache-2.0;
  Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude.
- Targets: `P.M69823` (readable `P/EffectiveVojtaInequality/RestrictionOfScalars/IocLeB.lean`), `iocLeB : UniformImpl`,
  coded `w439130.v656763 : w351061.v419420`; `P.M19069` (readable `P/DiophantineApplications/SuperellipticHeights/Range3.lean`),
  `uniformCondition_12 : UniformCondition_11`.
- `cone.txt`: their import cone, 2,254 modules in build order (2,192 `P`, 62 `Q`), by `tools/cone.py` from the import lines;
  the same set as the scope table.

## The stage (`tools/stage.py`)

Copied to `Ports/AlpogeP05/AlpogeP05/<release path>` (e.g. `P/M69823.lean`). `MANIFEST.sha256`: sha256 of every source
text as in the archive. The script checks that undoing its transforms gives back every source text (2,254 of 2,254). Each
file has a four-line `-- PORT:` header (source, readable path, licence). The transforms, each marked `-- PORT:`:
- (a) `import P.*` / `import Q.*` (and `public`, `all` forms) read `AlpogeP05.P.*` / `AlpogeP05.Q.*`, the line marked with
  their module name.
- (b) every file's declarations in `namespace AlpogeP05 … end AlpogeP05`: the release's codes are project-zeros' codes
  too (`Ports/AlpogeZeros`, at the root, with other text for 1,775 of these modules), and `Vendor.lean` imports
  everything. The namespace line goes after the imports, after the file's first command when that is an anonymous section
  line (2,151 `@[expose] public section`, some `noncomputable section`). The file's scopes are tracked from there (comment-
  and string-aware), as `../../plans_2026-12-19/mordell_weil/prepare.py`'s `close_open_sections` did for project 10: 1,685
  sections and 4 namespaces their files leave open are closed before `end AlpogeP05`. No `end` of theirs closes a scope
  opened before the namespace line. 16 files have imports only and are not wrapped. 2,238 wrapped.
- (c) `_root_.w357961.` (44 declarations, in 25 files) reads `_root_.AlpogeP05.w357961.` (the top-level framework
  namespace they meant). The other `_root_.` occurrences stay: 23 name Mathlib lemmas (`_root_.map_smul`, `_root_.dist_smul`,
  …), and `private theorem _root_.Filter.Tendsto.w029257` (P.M96634) extends Mathlib's `Filter.Tendsto` for dot notation
  (used as `(…).w029257 x`); being private, its name carries the module, so it cannot clash. `Real.w677320` (P.M17746) is
  declared inside `namespace w357961.w791443`, on the structure `w791443.Real`, so it moves with the rest.
- No top-level declaration extends a Mathlib namespace: the only top-level namespaces that are not codes are `Comp`
  (Q.M17382) and `W` (Q.M04127), their own.

## Libraries (`lakefile.lean`)

`AlpogeP05Port` (`srcDir := "Ports/AlpogeP05"`, `AlpogeP05.P.*`; `autoImplicit`, `relaxedAutoImplicit` off,
`maxSynthPendingDepth` 3) and `AlpogeP05Q` (`AlpogeP05.Q.*`; `autoImplicit`, `relaxedAutoImplicit` on), project-05's
options, built only when targeted.

## Repairs (`tools/repair.py`)

Each is a `-- PORT:` line in the file; no statement changes.
- `AlpogeZeros.PortShim` imported (not copied: its names are root names) by every file using one of its names
  (`ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right`, `prod_le_prod₀`, `prod_le_one₀`, `one_le_prod₀`,
  `monomial_mul_monomial`, `mapDomain_apply_of_injective`, `finprod_le_finprod₀`, …): 439 files.
- Renames: `TensorProduct.inductionOn` → `induction_on` (P.M39168), `EventuallyEqSet.countable_iUnion` →
  `EventuallyEq.countable_iUnion` (P.M52006), `prod_le_prod_of_subset_of_one_le` → primed (P.M23878),
  `Measurable.of_eval` → `measurable_pi_lambda _` (P.M17319, M60024, M17797, M66599, M01722, M86611).
- `AlpogeP05/Backport/Convert.lean`: their pin's `convert` (`preTransparency := .instances`, closing instance equalities),
  a copy of the project-zeros port's `AlpogeZeros/Backport/Convert.lean` with its one definition under
  `AlpogeP05.Backport` (this port imports no AlpogeZeros module but `PortShim`); imported by every file using `convert`
  that was not yet built when it was added (192 files).
- `AlpogeP05/Backport/LevyConvergence.lean`: `TendstoInDistribution.of_tendsto_charFun`, `.tendsto_charFun`,
  `tendstoInDistribution_iff_tendsto_charFun`, verbatim from Mathlib d13f23b7 (their lines 224–261), on our pin's
  `ProbabilityMeasure.tendsto_of_tendsto_charFun`; imported by P.M10944.
- `.lipschitzWith` → `.lipschitz` (their `Isometry.lipschitzWith`; P.M28661, M20071, M08623, M85574, M65106, M84128);
  `Measure.map_smul _ (by fun_prop)` → `Measure.map_smul` (P.M04798).
- Error-driven, in `repair.py` (as the project-zeros port's): `| zero => simp` in `TensorProduct` inductions; `Set.mem_I*.mp`
  / `.mpr` around a term where our unifier (Lean v4.33.1) does not read interval membership as the inequality against a
  lemma with open arguments (theirs, v4.34.1, does; no option of ours changes it, tested); `noncomputable`; `_root_` for
  ambiguous names; instance goals after `convert`.
- Hand repairs: `EDITS` in `repair.py`, each with its file and reason.
- The global passes skip modules already built, so that Lake never finds a built module changed.

## Build (`tools/build.py`)

Lake at our pin has no jobs option, so the driver builds one module per `lake build`, in cone order, each only when its
imports are built (so Lake runs one Lean process), waiting for 12 GB available before each, under
`scripts/memguard.sh 8000 14000 1800`. Log: `build_log.tsv`, `build_run.out`, errors in `build_errors/`.
Resume: `/usr/bin/python3 -I intake/raw/plans_2026-12-25/alpoge_p05_port/tools/build.py >> intake/raw/plans_2026-12-25/alpoge_p05_port/build_run.out 2>&1`
(skips built modules). A `STOP` file in this folder stops it after the current round.

## State

**2026-12-25 18:11: the whole cone compiles, 2,254 of 2,254 modules (2,192 `P`, 62 `Q`), none set aside, none blocked**
(`build_run.out`: `done: 2254 built, 0 set aside, 0 blocked, 6927 s`, the run started 16:16 with about 600 left). Both
targets have oleans: `.lake/build/lib/lean/AlpogeP05/P/M69823.olean` (`iocLeB`) and `…/P/M19069.olean`
(`uniformCondition_12`). No `sorry`, `axiom` or `native_decide` in any repair. Every repair is in `tools/repair.py`
(`SHIMS`, `REGEX_EDITS`, `EDITS`, each with its reason, written into the file as a `-- PORT:` line above the change).

The repairs of the 16:16 run, by pattern (the modules named are the ones that failed; the global passes also changed
the unbuilt files with the same text before they were reached):

- **`IsProbabilityMeasure (μ.map f)`** (the largest family). Their pin finds it for every `f`; ours only from
  `Measure.isProbabilityMeasure_map` and a measurability proof, which is no instance, and our `Measure.map` of a
  non-measurable `f` is `0`, so no sound global instance or backport exists. Repaired at each site, as the project-zeros
  port did: `haveI : IsProbabilityMeasure (w682678.map f) := Measure.isProbabilityMeasure_map (w208564 h).aemeasurable`
  from the file's own `Loc` lemmas (`w208564 : Loc f → Measurable f`, `w628370 : (∀ α, Loc (Z α)) → Measurable fun ω α
  => Z α ω`, `.prodMk` for pairs), and from a discrete source by `Measurable.of_discrete` (P.M60024 ten sites, M01807,
  M43777, M61676, M48730, M27840, M07581, M61727, M04441, M27372, M64699). Where every map of a file starts from a
  discrete space, one private local instance (`w_port_isProbabilityMeasure_map`, the zeros port's P/M74467): P.M74467,
  M91480. P.M19073: the zeros port's repair of the same file (`w_port_map_discrete`, `w_port_map`, the instances at
  each use, and in `w572891`, which has no `Loc` of `V`, the case split on `AEMeasurable V`: a non-measurable `V` maps
  to `0`, where the bound is `0 ≤ _`).
- **`gcongr` side goals `1 ≤ 2`.** Their `Mathlib/Tactic/GCongr.lean` sets `attribute [gcongr high] Nat.pow_le_pow_right`
  (side goal `0 < a`, closed by `positivity`); ours does not, so `2 ^ m ≤ 2 ^ n` in `ℕ` goes through `pow_le_pow_right₀`
  and leaves `1 ≤ 2`. `AlpogeP05/Backport/GCongr.lean` holds their three lines verbatim (read from
  `.lake/alpoge_dl/mathlib_ref/Tactic_GCongr.lean`), imported by every unbuilt file using `gcongr` (96 files; tested on
  P.M60497, whose two sites it closed with no other change). Before it: `gcongr; norm_num` / `gcongr; omega` →
  `<;>` (the zeros port's regex, and its `omega` twin; P.M60069, M92213, M92676), and by hand P.M76094, M44042, M29154,
  M44782.
- **`MvPolynomial.coeff` vs `AddMonoidAlgebra.coeff`.** At their pin `MvPolynomial.coeff m p` is the term
  `AddMonoidAlgebra.coeff p m`; at ours a definition over it, with the `MvPolynomial` lemmas stated for the definition.
  Proofs only, statements kept: `← MvPolynomial.coeff.eq_1` (or `.eq_1` forward, or `rfl`) where a statement uses
  `AddMonoidAlgebra.coeff`; Q.M96161's notation `cf%` stays in the statements (`v071449`, `w684421`), its proofs work
  with `MvPolynomial.coeff`. P.M01690, Q.M96161, Q.M85062, Q.M56470.
- **Our unifier and set membership** (Lean v4.33.1 does not read `x ∈ {x | p x}` / `x ∈ f ⁻¹' s` as `p x` against a
  lemma with open arguments; theirs does): `rw [Set.mem_ofPred_eq]` first (P.M06566, M59858), explicit sets in
  `Set.ext` (P.M39365, four sites), the type in `change`/`show (_ : ℝ) ≤ _` (P.M16865, M92652), `Set.mem_Iio.mp`
  inside the automatic membership repair (P.M94311).
- **Elaboration of `(p.coeff e : ℝ)` for `p` over `ℤ`**: their elaborator casts, ours takes `ℝ` for the coefficient
  ring and fails; the cast written out, `((p.coeff e : ℤ) : ℝ)` (P.M35059; P.M40973, where one site is the statement of
  `w117455`: the written cast is the term their elaborator produces, `Int.cast (coeff e p)`, so the statement is theirs).
- **Instances our pin does not find through a `let` or an instance diamond**: `Normal ℚ (normalClosure ℚ L _)` (P.M50559,
  as the zeros port's P/M19830); `Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ)`, because our synthesis takes
  `Algebra ℚ (AlgebraicClosure ℚ)` from `DivisionRing.toRatAlgebra`: a private local instance restated at it (the zeros
  port's DedekindConjectureProvedE), and `erw` where a lemma and a goal carry the two algebras (P.M42965, M80375, M77891,
  M30142).
- **Mathlib newer than our pin.** New backports, verbatim from Mathlib d13f23b7 with the source named in each:
  `Backport/WithZeroExp.lean` (`WithZero.exp_le_one_iff`, `exp_lt_one_iff`, `one_le_exp_iff`, `one_lt_exp_iff`; P.M99787,
  M00175, M39433), `Backport/RootSetMap.lean` (`Polynomial.rootSet_map`; P.M42965, M80375, M77891, M30142), both read
  from `raw.githubusercontent.com/leanprover-community/mathlib4/d13f23b7…`. The zeros port's backports imported, not
  copied (root names): `FinsetProdLeOne` (P.M91265), `NumberFieldHouse` (P.M17388), and as shims for the names they state
  `InvariantBasic`, `IdealPointwise`, `PolynomialDivByMonic`, `AdjoinSimpleAdd`, `SetCardIco`, `FloorBigOperators`.
- **Renames and changed signatures**: one-argument `Finset.prod_le_prod` → `prod_le_prod'` (regex; P.M23878, Q.M15210,
  Q.M56457); `Measure.map_smul` without measurability (P.M60447); `rintro` one binder fewer for
  `Algebra.isMulCommutative_adjoin` (P.M62172, M42264); `LE.le.eventuallySubset` → `LE.le.eventuallyLE` (regex);
  `@Measurable.of_eval` → `@measurable_pi_lambda` (P.M38440); `TopologicalSpace.NonemptyCompacts.dist_eq` →
  `Metric.…`, `finiteDimensional_iff_setFinite` → `finite_set_of_fin_dim_affineIndependent` (P.M41162);
  `IsChain.linearOrder` on the `≤` chain (P.M70938); `IsCompact.elim_directed_family_closed` with `∩ = ∅` for `Disjoint`
  (P.M51174); `TopologicalSpace.exists_countable_dense_subset` → `IsSeparable.exists_countable_dense_subset` of
  `IsSeparable.of_separableSpace` (P.M01460); `Ideal.IsIntegral.under_ne_bot` → `Ideal.under_ne_bot` (P.M45196).
- **`simp` differences**: `Fintype.card (Fin _)` left where `simp` rewrote the type but not its instance (P.M09361,
  M89301: take the cardinalities first); `decide P = decide P` with two `Decidable` instances (P.M08845, `congr`).

Fixes to the tools: the automatic interval-membership pass (9) brackets an application before wrapping it
(`Set.mem_Iio.mpr (lt_sub_iff_add_lt.1 hb)`, not `… lt_sub_iff_add_lt.1 hb`), and no longer wraps tactic text (it had
turned `by ext b; exact neg_le` into `(Set.mem_Ici.mpr (exact neg_le))` in P.M39365, restored from git).

A driver race to know: a file edited while Lake compiles it fails with the old text, and `build.py` records the stamp
taken after the build (the new mtime), so the module is never retried; `touch` the file to retry it (needed for
P.M60497, M41162, M99787). Taking the stamp before the build would close it.
