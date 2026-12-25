#!/usr/bin/python3
"""repair.py: the port's repairs, applied to Ports/AlpogeP05/AlpogeP05 in place. Run from the repository root; running it
twice changes nothing. Adapted from ../../plans_2026-12-23/alpoge_zeros_port/tools/repair.py (project-zeros, the same
release on the same pins), whose repairs these are.

1. SHIMS: every file that uses, as a whole word, a name of their pin that ours lacks and that `AlpogeZeros.PortShim` states
   (with the names it re-exports from `OAI.PortShim`) gets that module's import after its last import line, marked
   `-- PORT:`. The module is imported, not copied: its names are root names, and a second copy would stop any module
   importing both ports.
2. REGEX_EDITS: renames applied in every file; a `-- PORT:` line goes above each line changed.
3. EDITS: call-site repairs, each one exact text in one file, with a `-- PORT:` line above it.
4.–8. Repairs read off the last build errors of a module (build_errors/<module>.txt, when newer than the file), as in the
   project-zeros port: instance goals left by `convert`, `∈ Iio` read as `<`, ambiguous names, `noncomputable`, the `zero`
   case of `TensorProduct` inductions.
"""
import os, re, sys

ROOT = 'Ports/AlpogeP05/AlpogeP05'
HERE = 'intake/raw/plans_2026-12-25/alpoge_p05_port'
ERRDIR = os.path.join(HERE, 'build_errors')
LOG = os.path.join(HERE, 'build_log.tsv')

SHIM_NAMES = [
    # from OAI.PortShim (re-exported by AlpogeZeros.PortShim)
    'ite_eq_left', 'ite_eq_right', 'dite_eq_left', 'dite_eq_right', 'prod_le_prod₀', 'prod_le_one₀', 'one_le_prod₀',
    'monomial_mul_monomial', 'isIntegral_I', 'isClosed_of_discreteTopology', 'mapDomain_apply_of_injective',
    'finprod_le_finprod₀', 'logDeriv_fun_mul', 'logDeriv_fun_prod',
    # from AlpogeZeros.PortShim
    'dite_eq_left_of_eq_true', 'dite_eq_right_of_eq_false', 'ite_eq_left_of_eq_true', 'ite_eq_right_of_eq_false',
    'mem_inertia', 'isMaximal_of_isIntegral_of_isMaximal_under', 'eq_bot_of_under_eq_bot', 'logDeriv_prod_pi',
    'zorn_ge_nonempty₀',
]
SHIMS = [
    (SHIM_NAMES, 'AlpogeZeros.PortShim',
     '-- PORT: names of their pin missing at ours (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean, imported, not copied)'),
    # their `convert` closes instance equalities at its pre-step (`preTransparency := .instances`); every file using the
    # tactic gets it (AlpogeP05/Backport/Convert.lean, a copy of the project-zeros port's, which 385 of its files import)
    (['convert', 'convert_to'], 'AlpogeP05.Backport.Convert',
     "-- PORT: their pin's `convert`, which closes instance equalities (AlpogeP05/Backport/Convert.lean)"),
    (['of_tendsto_charFun', 'tendstoInDistribution_iff_tendsto_charFun', 'tendsto_charFun'],
     'AlpogeP05.Backport.LevyConvergence',
     '-- PORT: lemmas of Mathlib newer than our pin (AlpogeP05/Backport/LevyConvergence.lean)'),
    # their pin's `attribute [gcongr high] Nat.pow_le_pow_right` (Mathlib/Tactic/GCongr.lean at d13f23b7): without it our
    # `gcongr` leaves `1 ≤ 2` beside `2 ^ m ≤ 2 ^ n` in `ℕ` (P.M76094, M44042, M29154, M60497, M92213, M92676, M44782;
    # tested on P.M60497, whose two such sites it closes with no other change)
    (['gcongr'], 'AlpogeP05.Backport.GCongr',
     "-- PORT: their pin's `gcongr` attribute on `Nat.pow_le_pow_right` (AlpogeP05/Backport/GCongr.lean)"),
    # the project-zeros port's backport (Mathlib d13f23b7 lines, root names `Finset.…`): imported, not copied (P.M91265)
    (['prod_mono_of_subset_of_le_one₀', 'prod_le_prod_of_subset_of_le_one₀'], 'AlpogeZeros.Backport.FinsetProdLeOne',
     '-- PORT: lemmas of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/FinsetProdLeOne.lean, imported, not copied)'),
    # the project-zeros port's other backports of Mathlib d13f23b7 (its SHIMS, the same names), imported, not copied
    # (P.M17388: `house_pow`)
    (['house_pow'], 'AlpogeZeros.Backport.NumberFieldHouse',
     '-- PORT: a lemma of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/NumberFieldHouse.lean, imported, not copied)'),
    (['map_inertia_of_surjective', 'map_stabilizer_of_surjective', 'stabilizer_quotient', 'inertia_quotient'],
     'AlpogeZeros.Backport.InvariantBasic',
     '-- PORT: a section of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/InvariantBasic.lean, imported, not copied)'),
    (['inertia_smul'], 'AlpogeZeros.Backport.IdealPointwise',
     '-- PORT: a lemma of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/IdealPointwise.lean, imported, not copied)'),
    (['add_divByMonic', 'smul_divByMonic', 'divByMonicHom', 'divByMonicHom_apply'], 'AlpogeZeros.Backport.PolynomialDivByMonic',
     '-- PORT: lemmas of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/PolynomialDivByMonic.lean, imported, not copied)'),
    (['adjoin_simple_add_algebraMap'], 'AlpogeZeros.Backport.AdjoinSimpleAdd',
     '-- PORT: a lemma of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/AdjoinSimpleAdd.lean, imported, not copied)'),
    (['ncard_Ico'], 'AlpogeZeros.Backport.SetCardIco',
     '-- PORT: a lemma of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/SetCardIco.lean, imported, not copied)'),
    # Mathlib d13f23b7's `Polynomial.rootSet_map` (P.M42965, M80375, M77891, M30142)
    (['rootSet_map'], 'AlpogeP05.Backport.RootSetMap',
     '-- PORT: a lemma of Mathlib newer than our pin (AlpogeP05/Backport/RootSetMap.lean)'),
    # Mathlib d13f23b7's `WithZero.exp_le_one_iff` & co. (P.M99787, M00175, M39433)
    (['exp_le_one_iff', 'exp_lt_one_iff', 'one_le_exp_iff', 'one_lt_exp_iff'], 'AlpogeP05.Backport.WithZeroExp',
     '-- PORT: lemmas of Mathlib newer than our pin (AlpogeP05/Backport/WithZeroExp.lean)'),
    (['sum_range_add_ediv', 'sum_floor_add_div'], 'AlpogeZeros.Backport.FloorBigOperators',
     '-- PORT: a file of Mathlib newer than our pin (Ports/AlpogeZeros/AlpogeZeros/Backport/FloorBigOperators.lean, imported, not copied)'),
]

# (pattern, replacement, why): applied in every file; a `-- PORT:` line goes above each line it changes
REGEX_EDITS = [
    (r'(?<![\w.])TensorProduct\.inductionOn\b', 'TensorProduct.induction_on',
     'their `TensorProduct.inductionOn` is our `TensorProduct.induction_on`'),
    (r'(?<![\w.])EventuallyEqSet\.countable_iUnion\b', 'Filter.EventuallyEq.countable_iUnion',
     'their `EventuallyEqSet.countable_iUnion` is our `Filter.EventuallyEq.countable_iUnion`'),
    (r'(?<![\w.])Measure\.map_smul _ \(by fun_prop\)', 'Measure.map_smul',
     'our `Measure.map_smul` takes `c μ f` and no measurability'),
    (r'(?<![\w.])((?:Finset\.)?)prod_le_prod_of_subset_of_one_le(?![\w\'₀])', "\\1prod_le_prod_of_subset_of_one_le'",
     "their `prod_le_prod_of_subset_of_one_le` is our primed one"),
    (r'(?<![\w.@])Measurable\.of_eval\b', 'measurable_pi_lambda _',
     'their `Measurable.of_eval` is our `measurable_pi_lambda` (the function explicit)'),
    (r'\.lipschitzWith(?![\w\'₀-₉])', '.lipschitz',
     'their `Isometry.lipschitzWith` is our `Isometry.lipschitz` (every `.lipschitzWith` here is on an isometry)'),
    # as the project-zeros port's REGEX_EDITS (there for `Finset.` only; here also the unqualified name under `open Finset`);
    # every use in the release takes the one argument `∀ i ∈ s, f i ≤ g i` (P.M23878, Q.M15210, Q.M56457)
    # the project-zeros port's REGEX_EDITS, verbatim (P.M60069)
    (r'(?<=\bgcongr); norm_num$', ' <;> norm_num', 'our `gcongr` leaves numeral side goals (`1 ≤ 4`) after the one `norm_num` closed'),
    # their elaborator casts `(p.coeff e : ℝ)` from `ℤ`; ours takes `ℝ` for the coefficient ring and fails. The cast written
    # out elaborates to the term theirs does (`Int.cast (coeff e p)`), statement and proof alike (P.M40973)
    (r'\(\(w150869 f d\)\.coeff e : ℝ\)', '(((w150869 f d).coeff e : ℤ) : ℝ)',
     'our elaborator takes `ℝ` for the coefficient ring of `(p.coeff e : ℝ)` (`p` has `ℤ` coefficients); the cast their '
     'elaborator inserts, written out (the same term)'),
    # the two `Algebra ℚ (AlgebraicClosure ℚ)` (ours `DivisionRing.toRatAlgebra` in the lemma, `AlgebraicClosure.instAlgebra`
    # in the goal) are not equal at `rw`'s instance transparency; `erw` matches them (P.M42965, M80375, M77891, M30142)
    (r'\(by rw \[(w422486|w134291)\]; exact', r'(by erw [\1]; exact',
     'the lemma and the goal carry two `Algebra ℚ (AlgebraicClosure ℚ)` instances our `rw` does not identify; `erw`'),
    (r'(?<![\w.])LE\.le\.eventuallySubset\b', 'LE.le.eventuallyLE',
     'their `LE.le.eventuallySubset` (`s ⊆ t → s ≤ᶠ[l] t`) is our `LE.le.eventuallyLE`'),
    # the same with `omega` (P.M92213, P.M92676: `1 ≤ 2` left beside the main goal)
    (r'(?<=\bgcongr); omega(?=\)|$)', ' <;> omega', 'our `gcongr` leaves numeral side goals (`1 ≤ 2`) beside the one `omega` closed'),
    (r'(?<![\w.\'@])((?:Finset\.)?)prod_le_prod(?![\w\'₀-₉])', "\\1prod_le_prod'",
     "their `Finset.prod_le_prod` (ordered monoids, one argument) is our `Finset.prod_le_prod'`; our unprimed one is their `prod_le_prod₀`"),
]

# (file under ROOT, old text, new text, why)
IIO = 'our unifier does not read `x ∈ Set.{}` as the inequality against a lemma with open arguments; go through `Set.mem_{}`'
EDITS = [
    ('P/M39137.lean', 'iInf₂_le_of_le (max b.1 c.1) (max_lt b.2 c.2) ?_',
     'iInf₂_le_of_le (max b.1 c.1) (Set.mem_Iio.mpr (max_lt b.2 c.2)) ?_', IIO.format('Iio', 'Iio')),
    ('P/M54542.lean', '(neg_le_neg (not_le.1 hb).le)', '(neg_le_neg (not_le.1 (Set.mem_Ici.not.1 ((Set.mem_compl_iff _ _).1 hb))).le)',
     IIO.format('(Ici _)ᶜ', 'compl_iff`, `Set.mem_Ici')),
    ('P/M54542.lean', 'biInf_mono fun c hc => lt_trans hc hb)',
     'biInf_mono fun c hc => Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 hc) (Set.mem_Iio.1 hb)))', IIO.format('Iio', 'Iio')),
    ('P/M96915.lean', 'continuous_neg.continuousWithinAt fun s hs => neg_le_neg hs }',
     'continuous_neg.continuousWithinAt fun s hs => Set.mem_Iic.2 (neg_le_neg hs) }', IIO.format('Iic', 'Iic')),
    ('P/M96915.lean', '(hp.symm ▸ mem_univ p : p ∈ ⋃ q, E q)', '(show (⋃ q, E q) p from hp.symm ▸ mem_univ p : p ∈ ⋃ q, E q)',
     'our `▸` does not read `p ∈ ⋃ q, E q` as `(⋃ q, E q) p`; state the latter'),
    ('P/M87619.lean', '⟨a + b, lt_sub_iff_add_lt.1 ha⟩', '⟨a + b, Set.mem_Iio.mpr (lt_sub_iff_add_lt.1 (Set.mem_Iio.mp ha))⟩',
     IIO.format('Iio', 'Iio')),
    ('P/M52006.lean', '| empty => exact ⟨⊥, by rw [w792494]⟩', '| empty => exact ⟨⊥, by rw [w792494]; exact Filter.EventuallyEq.rfl⟩',
     'our `rw` does not close `∅ =ᵐ[ν] ∅` with `rfl`'),
    ('P/M41338.lean', 'Int.ceil_mono (by linarith [hb.le])', 'Int.ceil_mono (by linarith [(Set.mem_Iio.mp hb).le])',
     IIO.format('Iio', 'Iio')),
    ('P/M53546.lean', '''secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h''', '''secant_mono Set.self_mem_Ici
    (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hφ))) (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hφ')))
    (ne_of_gt (Set.mem_Ioi.mp hφ)) (ne_of_gt (Set.mem_Ioi.mp hφ')) h''', IIO.format('Ioi`/`Ici', 'Ioi`, `Set.mem_Ici')),
    ('P/M78890.lean', 'unfold w010032; infer_instance', 'unfold w010032; exact Measure.isProbabilityMeasure_map (by fun_prop)',
     'the image of a probability measure is not found by instance search at our pin (as in AlpogeZeros P/M78890)'),
    ('P/M98918.lean', 'h.w049265 n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos)',
     'h.w049265 n (Set.mem_Ioi.mpr (lt_max_of_lt_right one_pos)) (Set.mem_Ioi.mpr (lt_max_of_lt_right one_pos))',
     IIO.format('Ioi', 'Ioi')),
    ('P/M13674.lean', 'integral_nonneg (μ := μ) fun ω => sq_nonneg (|X ω| - m)',
     'integral_nonneg (μ := μ) (f := fun ω => (|X ω| - m) ^ 2) fun ω => sq_nonneg (|X ω| - m)',
     'our `integral_nonneg` is for any ordered codomain; name the function'),
    ('P/M15178.lean', 'have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm',
     'have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := funext fun x => by cases x <;> rfl',
     'our `Sum.elim_zero_zero` states `Sum.elim 0 0 = 0`, which does not unify with `fun _ => 0` here'),
    ('P/M15178.lean', 'have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm',
     'have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := funext fun x => by cases x <;> rfl',
     'our `Sum.elim_zero_zero` states `Sum.elim 0 0 = 0`, which does not unify with `fun _ => 0` here'),
    ('P/M45230.lean', '  infer_instance', '  exact Measure.isProbabilityMeasure_map (w343426 W).aemeasurable',
     'the image of a probability measure is not found by instance search at our pin (as in P/M78890)'),
    ('P/M45230.lean', '  have ho := w717598 (μ.map L) hL2 w262360',
     '  haveI : IsProbabilityMeasure (μ.map L) := Measure.isProbabilityMeasure_map hL\n  have ho := w717598 (μ.map L) hL2 w262360',
     'the image of a probability measure is not found by instance search at our pin (as in P/M78890)'),
    ('P/M23878.lean', 'refine (prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_',
     'refine (prod_le_prod\' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_', 'their one-argument `Finset.prod_le_prod` (canonically ordered) is our `Finset.prod_le_prod\'`'),
    ('P/M23878.lean', 'refine (prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_',
     'refine (prod_le_prod\' fun p hp => (?_ : f p ≤ p)).trans ?_', 'their one-argument `Finset.prod_le_prod` (canonically ordered) is our `Finset.prod_le_prod\'`'),
    ('P/M26744.lean', 'rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha', 'rw [MvPolynomial.coeff_add] at ha',
     'at our pin `MvPolynomial.coeff` is not `AddMonoidAlgebra`\'s, so the sum is split by `MvPolynomial.coeff_add`'),
    ('P/M01690.lean', 'AddMonoidAlgebra.coeff_add, Finsupp.add_apply,', 'MvPolynomial.coeff_add,',
     'at our pin `MvPolynomial.coeff` is not `AddMonoidAlgebra`\'s, so the sum is split by `MvPolynomial.coeff_add` (as P/M26744)'),
    ('P/M01690.lean', 'AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply', 'MvPolynomial.coeff_zero',
     'at our pin `MvPolynomial.coeff` is not `AddMonoidAlgebra`\'s, so the zero coefficient is `MvPolynomial.coeff_zero`'),
    ('P/M60447.lean', 'Measure.map_smul _ (w119225 _).aemeasurable', 'Measure.map_smul',
     'our `Measure.map_smul` takes `c μ f` and no measurability'),
    ('P/M01807.lean', '  refine (w821310 (μ.map pair) cone 1 (-1)).imp fun v w573381 => ?_',
     '  haveI : IsProbabilityMeasure (μ.map pair) := Measure.isProbabilityMeasure_map w766448.aemeasurable\n'
     '  refine (w821310 (μ.map pair) cone 1 (-1)).imp fun v w573381 => ?_',
     'the image of a probability measure is not found by instance search at our pin (as in P/M78890)'),
    ('P/M76094.lean', 'fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)',
     'fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr <;> norm_num)',
     'our `gcongr` leaves the numeral side goal `1 ≤ 2` (as the project-zeros port\'s `gcongr <;> norm_num`)'),
    ('P/M62172.lean', '    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _\n', '    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩\n',
     'our `Algebra.isMulCommutative_adjoin` asks `∀ x ∈ s, ∀ y ∈ s, x * y = y * x`, one binder fewer than theirs'),
]

# P.M60024: `IsProbabilityMeasure (μ.map f)` is found by instance search at their pin for every `f` (as the project-zeros
# port found, AlpogeZeros P/M59794: their `Measure.map` of a non-measurable map is not `0`), at ours only from
# `Measure.isProbabilityMeasure_map` and the measurability of `f`, which is no instance. No sound instance gives it here
# (our `Measure.map` of a non-measurable `f` is `0`), so each site gets the instance from the file's own `Loc` lemmas
# (`w208564 : Loc f → Measurable f`, `w628370 : (∀ α, Loc (Z α)) → Measurable fun ω α => Z α ω`) or, from a discrete
# source, from `Measurable.of_discrete`.
PM = ('our instance search does not find `IsProbabilityMeasure (μ.map f)`; give it by `Measure.isProbabilityMeasure_map` '
      'from the measurability of `f` (`w208564`, `w628370`, `Measurable.of_discrete`)')
IPM = 'Measure.isProbabilityMeasure_map'
EDITS += [
    ('P/M60024.lean', "  obtain ⟨g, -, hg⟩ := w080701.w872715 d d'",
     f"  haveI : IsProbabilityMeasure (w682678.map f) := {IPM} (w208564 h).aemeasurable\n"
     f"  haveI : IsProbabilityMeasure (w682678.map f') := {IPM} (w208564 h').aemeasurable\n"
     "  obtain ⟨g, -, hg⟩ := w080701.w872715 d d'", PM),
    ('P/M60024.lean', 'mono (fun _ => w859181 _ _) fun _ => w460993 _ _ _⟩',
     'mono (fun _ => w859181 _ _) fun i => by\n'
     f"    haveI : IsProbabilityMeasure (w682678.map fun ω α => Z' α i ω) := {IPM} (w628370 (l' · i)).aemeasurable\n"
     f"    haveI : IsProbabilityMeasure (w682678.map fun ω α => Z α i ω) := {IPM} (w628370 (h.1 · i)).aemeasurable\n"
     '    exact w460993 _ _ _⟩', PM),
    ('P/M60024.lean', 'fun _ =>\n    (w460993 _ _ _).trans_eq (congrArg _ (w215416 _ _))',
     'fun i => by\n'
     f"    haveI : IsProbabilityMeasure (w682678.map fun ω α => Z α i ω) := {IPM} (w628370 (h.1 · i)).aemeasurable\n"
     f"    haveI : IsProbabilityMeasure (w682678.map fun ω α => Z' α i ω) := {IPM} (w628370 (h'.1 · i)).aemeasurable\n"
     '    exact (w460993 _ _ _).trans_eq (congrArg _ (w215416 _ _))', PM),
    ('P/M60024.lean', '  have := w095889 (w682678.map fun ω α => Z α i ω) (Measure.pi fun α => w631431 (z α i)) (F i)',
     f"  haveI : IsProbabilityMeasure (w682678.map fun ω α => Z α i ω) := {IPM} (w628370 (h.1 · i)).aemeasurable\n"
     '  have := w095889 (w682678.map fun ω α => Z α i ω) (Measure.pi fun α => w631431 (z α i)) (F i)', PM),
    ('P/M60024.lean', '  have := w095889 (w682678.map (Z i)) (w631431 (z i)) fun x (_ : Unit) => x',
     f"  haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (l i)).aemeasurable\n"
     '  have := w095889 (w682678.map (Z i)) (w631431 (z i)) fun x (_ : Unit) => x', PM),
    ('P/M60024.lean', '  have := w432948 (w682678.map (Z i)) (w631431 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}',
     f"  haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (h.1 () i)).aemeasurable\n"
     '  have := w432948 (w682678.map (Z i)) (w631431 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}', PM),
    ('P/M60024.lean', 'fun i => (w460993 _ _ _).trans (add_le_add le_rfl ?_)',
     'fun i => ?_\n'
     f"  haveI : IsProbabilityMeasure (w682678.map (Z α i)) := {IPM} (w208564 (h.1 α i)).aemeasurable\n"
     '  haveI : IsProbabilityMeasure (w682678.map fun ω β => (Z ∘ e) β i ω) :=\n'
     f'    {IPM} (w628370 fun β => h.1 (e β) i).aemeasurable\n'
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z α i ω, fun β => (Z ∘ e) β i ω)) :=\n'
     f'    {IPM} ((w208564 (h.1 α i)).prodMk (w628370 fun β => h.1 (e β) i)).aemeasurable\n'
     '  haveI : IsProbabilityMeasure ((Measure.pi fun α => w631431 (z α i)).map fun x => (x α, fun β => x (e β))) :=\n'
     f'    {IPM} Measurable.of_discrete.aemeasurable\n'
     '  haveI : IsProbabilityMeasure ((Measure.pi fun α => w631431 (z α i)).map fun x => x α) :=\n'
     f'    {IPM} Measurable.of_discrete.aemeasurable\n'
     '  haveI : IsProbabilityMeasure ((Measure.pi fun α => w631431 (z α i)).map fun x β => x (e β)) :=\n'
     f'    {IPM} Measurable.of_discrete.aemeasurable\n'
     '  refine (w460993 _ _ _).trans (add_le_add le_rfl ?_)', PM),
    ('P/M60024.lean', '  have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω)) ((w682678.map (Z i)).prod',
     f"  haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (l i)).aemeasurable\n"
     f"  haveI : IsProbabilityMeasure (w682678.map fun ω α => V α i ω) := {IPM} (w628370 (l' · i)).aemeasurable\n"
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, fun α => V α i ω)) :=\n'
     f"    {IPM} ((w208564 (l i)).prodMk (w628370 (l' · i))).aemeasurable\n"
     '  have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω)) ((w682678.map (Z i)).prod', PM),
    ('P/M60024.lean', '  have h₁ := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω))',
     f"  haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (w512847.1 () i)).aemeasurable\n"
     f"  haveI : IsProbabilityMeasure (w682678.map fun ω β => V β i ω) := {IPM} (w628370 (h.1 · i)).aemeasurable\n"
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, fun α => V α i ω)) :=\n'
     f"    {IPM} ((w208564 (w512847.1 () i)).prodMk (w628370 (h.1 · i))).aemeasurable\n"
     '  have h₁ := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω))', PM),
    ('P/M60024.lean', '  have hind : ProbabilityTheory.IndepFun (fun ω γ',
     f'  haveI := {IPM} (μ := w682678) w117776.aemeasurable\n'
     f'  haveI := {IPM} (μ := w682678) w487940.aemeasurable\n'
     f'  haveI := {IPM} (μ := w682678) (w117776.prodMk w487940).aemeasurable\n'
     '  have hind : ProbabilityTheory.IndepFun (fun ω γ', PM),
]

# Q.M96161: the file's notation `cf% m p` is `AddMonoidAlgebra.coeff p m`, which at their pin is the same term as
# `MvPolynomial.coeff m p` (their MvPolynomial lemmas match it). At ours `MvPolynomial.coeff m p` is a definition whose
# body is `AddMonoidAlgebra.coeff p m`, and our lemmas (`coeff_one`, `coeff_mul`, `coeff_sum`, `coeff_monomial`, …) are
# stated with it. The statements keep `cf%`; inside proofs the terms are written, or turned by `← MvPolynomial.coeff.eq_1`,
# as `MvPolynomial.coeff`.
CF = ('at our pin `MvPolynomial.coeff m p` is a definition over `AddMonoidAlgebra.coeff p m` (`cf%`; one term at theirs) '
      'and our lemmas are stated with it; the proof works with `MvPolynomial.coeff` (`← MvPolynomial.coeff.eq_1`)')
EDITS += [
    ('Q/M96161.lean', "(cf% J F) (cf% J F')", "(MvPolynomial.coeff J F) (MvPolynomial.coeff J F')", CF),
    ('Q/M96161.lean', 'rw [v071449, ← coeff_rename_mapDomain e e.injective, v071449,',
     'rw [v071449, ← MvPolynomial.coeff.eq_1, ← coeff_rename_mapDomain e e.injective, v071449,', CF),
    ('Q/M96161.lean', 'simp only [v071449, v957874, apply_ite (monomial _)',
     'simp only [v071449, ← MvPolynomial.coeff.eq_1, v957874, apply_ite (monomial _)', CF),
    ('Q/M96161.lean', "  induction p using MvPolynomial.induction_on' with",
     "  simp only [← MvPolynomial.coeff.eq_1]\n  induction p using MvPolynomial.induction_on' with", CF),
    ('Q/M96161.lean', "let Φ := fun I J S S' => cf% (v208596 J) (cf% (v208596 S) (F I) * u S')",
     "let Φ := fun I J S S' => MvPolynomial.coeff (v208596 J) (MvPolynomial.coeff (v208596 S) (F I) * u S')", CF),
    ('Q/M96161.lean', 'rename (s, ·) (cf% (v208596 S) (F fun c => I (s, c)))',
     'rename (s, ·) (MvPolynomial.coeff (v208596 S) (F fun c => I (s, c)))', CF),
    ('Q/M96161.lean', 'rw [v071449, Fintype.prod_prod_type,', 'rw [v071449, ← MvPolynomial.coeff.eq_1, Fintype.prod_prod_type,', CF),
    ('Q/M96161.lean', 'rw [mul_assoc (_ ^ _), ← w684421, ← coeff_C_mul]',
     'rw [mul_assoc (_ ^ _), ← (show ∀ (J : Bool × C → ℕ) (p q : MvPolynomial C K[X]),\n'
     '      MvPolynomial.coeff (v208596 J) (rename (false, ·) p * rename (true, ·) q) =\n'
     '        MvPolynomial.coeff (v208596 fun c => J (false, c)) p * MvPolynomial.coeff (v208596 fun c => J (true, c)) q\n'
     '      from w684421), ← coeff_C_mul]', CF),
    ('Q/M96161.lean', 'Polynomial.coeff (cf% (v208596 J) t) j', 'Polynomial.coeff (MvPolynomial.coeff (v208596 J) t) j', CF),
    # Q.M85062: the same; `w241109`, `w580403` and `v152324` are stated with `AddMonoidAlgebra.coeff`
    ('Q/M85062.lean', '  rw [v185148, coeff_sum, Finset.sum_eq_single a]',
     '  simp only [← MvPolynomial.coeff.eq_1]\n  rw [v185148, coeff_sum, Finset.sum_eq_single a]', CF),
    ('Q/M85062.lean', '  rw [v185148, map_sum, coeff_sum, Finsupp.sum]',
     '  simp only [← MvPolynomial.coeff.eq_1]\n  rw [v185148, map_sum, coeff_sum, Finsupp.sum]', CF),
] + [('Q/M85062.lean', f'  rw [w580403]\n  exact hu {cc}', f'  rw [MvPolynomial.coeff.eq_1, w580403]\n  exact hu {cc}',
      'at our pin `MvPolynomial.coeff m p` is a definition over `AddMonoidAlgebra.coeff p m` (one term at theirs); '
      '`w580403` is stated with the latter, so the goal is unfolded to it (`MvPolynomial.coeff.eq_1`)')
     for cc in ('(.inr (.inl ⟨i, a, h⟩))', '(.inl ⟨i, a, h⟩)', '(.inr (.inr ⟨e, i0, a, hlo, h⟩))')]

# P.M74467: every map whose image measure the file needs starts from a discrete space, so a local instance, sound at our
# pin, gives them all: the project-zeros port's repair of the same file (AlpogeZeros P/M74467, its lines 12–17), copied
EDITS += [
    ('P/M74467.lean', 'section w206673\nvariable {α β : Type}',
     'private theorem w_port_isProbabilityMeasure_map {γ δ : Type*} [MeasurableSpace γ] [DiscreteMeasurableSpace γ]\n'
     '    [MeasurableSpace δ] {μ : Measure γ} [IsProbabilityMeasure μ] {f : γ → δ} : IsProbabilityMeasure (μ.map f) :=\n'
     '  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable\n'
     'attribute [local instance] w_port_isProbabilityMeasure_map\n\n'
     'section w206673\nvariable {α β : Type}',
     'our instance search does not find `IsProbabilityMeasure (μ.map f)` (theirs does for every `f`); every map here starts '
     'from a discrete space, where it is sound: a local instance, as the project-zeros port\'s P/M74467'),
]

# P.M19073: as the project-zeros port's repair of the same file (AlpogeZeros P/M19073: `w_port_map_discrete`, `w_port_map`
# and the instances at each use, copied; its case split on `AEMeasurable V` in `w572891`, which has no `Loc` of `V`)
M19 = ('our instance search does not find `IsProbabilityMeasure (μ.map f)` (theirs does for every `f`); maps out of a '
       'discrete space get it from a local instance, maps out of `w131897` from their `Loc` (`w_port_map`), as the '
       'project-zeros port\'s P/M19073')
WPM = ("    haveI : IsProbabilityMeasure (w682678.map fun ω β => V β i ω) := w_port_map (w080701.Loc.v361912 fun β => l' β i)\n")
EDITS += [
    ('P/M19073.lean', 'theorem w945152 {ι : Type} {l : Filter ι}',
     'private theorem w_port_map_discrete {γ δ : Type*} [MeasurableSpace γ] [DiscreteMeasurableSpace γ]\n'
     '    [MeasurableSpace δ] {μ : Measure γ} [IsProbabilityMeasure μ] {f : γ → δ} : IsProbabilityMeasure (μ.map f) :=\n'
     '  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable\n'
     'attribute [local instance] w_port_map_discrete\n'
     'private theorem w_port_map {γ : Type} [MeasurableSpace γ] {Z : w131897 → γ} (h : Loc Z) :\n'
     '    IsProbabilityMeasure (w682678.map Z) :=\n'
     '  Measure.isProbabilityMeasure_map (w208564 h).aemeasurable\n\n'
     'theorem w945152 {ι : Type} {l : Filter ι}', M19),
    ('P/M19073.lean', '  rw [← v891182 l]\n  exact w095889 _ _ _', '  haveI := w_port_map l\n  rw [← v891182 l]\n  exact w095889 _ _ _', M19),
    ('P/M19073.lean', '  refine (w460993 _ ((w682678.map (Z i)).prod (w682678.map fun ω β => V β i ω)) _).trans',
     '  haveI := w_port_map ((w957314.1 h).1 i)\n'
     '  by_cases hV : AEMeasurable (fun ω β => V β i ω) w682678\n'
     '  swap\n'
     '  · -- PORT: no `Loc` of `V` here; at our pin a non-measurable `V` maps `w682678` to `0`, where the bound is `0 ≤ _`\n'
     '    have h0 : (w682678.map fun ω β => V β i ω) = 0 := Measure.map_of_not_aemeasurable hV\n'
     '    have h1 : (w682678.map fun ω => (Z i ω, fun β => V β i ω)) = 0 :=\n'
     '      Measure.map_of_not_aemeasurable fun hp => hV hp.snd\n'
     '    calc _ = (0 : ℝ) := by simp only [h0, h1, Measure.prod_zero, w883264]\n'
     '      _ ≤ _ := add_nonneg (w859181 _ _) (w859181 _ _)\n'
     '  haveI : IsProbabilityMeasure (w682678.map fun ω β => V β i ω) := Measure.isProbabilityMeasure_map hV\n'
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, fun β => V β i ω)) :=\n'
     '    Measure.isProbabilityMeasure_map ((w208564 ((w957314.1 h).1 i)).aemeasurable.prodMk hV)\n'
     '  refine (w460993 _ ((w682678.map (Z i)).prod (w682678.map fun ω β => V β i ω)) _).trans', M19),
    ('P/M19073.lean', "    have := w512642 ((l i).v908891 (w080701.Loc.v361912 fun β => l' β i)) Prod.fst",
     WPM + "    have := w512642 ((l i).v908891 (w080701.Loc.v361912 fun β => l' β i)) Prod.fst", M19),
    ('P/M19073.lean', '  refine (w460993 _ ((w631431 (z i)).prod (w682678.map fun ω β => V β i ω)) _).trans',
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, fun β => V β i ω)) :=\n'
     "    w_port_map ((l i).v908891 (w080701.Loc.v361912 fun β => l' β i))\n"
     '  haveI : IsProbabilityMeasure (w682678.map (Z i)) := w_port_map (l i)\n'
     + WPM[2:] +
     '  refine (w460993 _ ((w631431 (z i)).prod (w682678.map fun ω β => V β i ω)) _).trans', M19),
    ('P/M19073.lean', "  refine (w460993 _ _ _).trans (add_le_add\n    (w512642 (l.v908891 l') (fun c",
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z ω + f (V ω), V ω)) :=\n'
     "    w_port_map ((l.v908891 l').comp fun c => (c.1 + f c.2, c.2))\n"
     "  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z ω, V ω)) := w_port_map (l.v908891 l')\n"
     "  haveI : IsProbabilityMeasure (w682678.map V) := w_port_map l'\n"
     "  refine (w460993 _ _ _).trans (add_le_add\n    (w512642 (l.v908891 l') (fun c", M19),
    ('P/M19073.lean', "  refine (w460993 _ _ _).trans (add_le_add (w512642 (l.v908891 l') (Prod.map f id)",
     "  haveI : IsProbabilityMeasure (w682678.map fun ω => (f (Z ω), V ω)) := w_port_map ((l.v908891 l').comp (Prod.map f id))\n"
     "  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z ω, V ω)) := w_port_map (l.v908891 l')\n"
     "  haveI : IsProbabilityMeasure (w682678.map V) := w_port_map l'\n"
     "  refine (w460993 _ _ _).trans (add_le_add (w512642 (l.v908891 l') (Prod.map f id)", M19),
    ('P/M19073.lean', "  have hi' : IndepFun (fun ω => W ω / (Q : ℤ))",
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) :=\n'
     '    w_port_map ((w009588.v908891 w240906).comp fun c => ((c.1, c.2.1), c.2.2))\n'
     '  haveI : IsProbabilityMeasure (w682678.map W) := w_port_map w271016\n'
     "  haveI : IsProbabilityMeasure (w682678.map fun ω => (X ω, V ω)) := w_port_map (l.v908891 l')\n"
     "  haveI : IsProbabilityMeasure (w682678.map V) := w_port_map l'\n"
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => W ω / (Q : ℤ)) := w_port_map w009588\n'
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (X ω % (Q : ℤ), V ω)) := w_port_map w240906\n'
     "  have hi' : IndepFun (fun ω => W ω / (Q : ℤ))", M19),
    ('P/M16865.lean', '    change _ ≤ _\n', '    change (_ : ℝ) ≤ _\n',
     'our elaborator does not postpone `LE ?_` in `change _ ≤ _` against `a ∈ {a | … ≤ …}`; name the type'),
    ('P/M43777.lean', '  exact (w460993 _ _ _).trans (add_le_add (w512642 (w080701.Loc.v361912 l)',
     '  haveI : IsProbabilityMeasure (w682678.map fun ω α => Z α ω % Q α) :=\n'
     f'    {IPM} (w208564 ((w080701.Loc.v361912 l).comp fun x α => x α % Q α)).aemeasurable\n'
     f'  haveI : IsProbabilityMeasure (p.map fun x α => x α % Q α) := {IPM} Measurable.of_discrete.aemeasurable\n'
     '  exact (w460993 _ _ _).trans (add_le_add (w512642 (w080701.Loc.v361912 l)', PM),
    ('P/M43777.lean', "  obtain ⟨g, -, hg⟩ := w080701.w872715 (I := I ∪ I')",
     f'  haveI : IsProbabilityMeasure (w682678.map fun ω α => ((E₀ ω α).val : ℤ)) := {IPM} (w208564 lv).aemeasurable\n'
     f'  haveI : IsProbabilityMeasure (w682678.map fun ω α => Z α ω % (q : ℤ)) := {IPM} (w208564 w797567).aemeasurable\n'
     "  obtain ⟨g, -, hg⟩ := w080701.w872715 (I := I ∪ I')", PM),
    ('P/M61676.lean', "  have := w537913 (fun α => l' α p.1)",
     f"  haveI : IsProbabilityMeasure (w682678.map fun ω α => Z α p.1 ω) := {IPM} (w628370 (l · p.1)).aemeasurable\n"
     "  have := w537913 (fun α => l' α p.1)", PM),
    ('P/M48730.lean', '  refine (w460993 _ ((w631431 z).map (· % (q : ℤ))) _).trans ?_',
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => w080701.v339805 z 0 ω % (q : ℤ)) :=\n'
     f'    {IPM} (w208564 ((w373917 z).comp (· % (q : ℤ)))).aemeasurable\n'
     f'  haveI : IsProbabilityMeasure ((w631431 z).map (· % (q : ℤ))) := {IPM} Measurable.of_discrete.aemeasurable\n'
     '  refine (w460993 _ ((w631431 z).map (· % (q : ℤ))) _).trans ?_', PM),
    ('P/M44042.lean', '(le_trans (by rw [← pow_add]; gcongr) hW)', '(le_trans (by rw [← pow_add]; gcongr <;> omega) hW)',
     'our `gcongr` leaves the side goal `1 ≤ 2` its discharger does not close'),
    ('P/M44042.lean', 'fun i hi z => by gcongr', 'fun i hi z => by gcongr <;> omega',
     'our `gcongr` leaves the side goal `1 ≤ j + 1` its discharger does not close'),
    ('P/M09361.lean', '(w230929.v394241 (hG b) (by simp [w307730]))',
     '(w230929.v394241 (hG b) (by simp [w307730]; exact Fintype.card_fin _))',
     'our `simp` leaves `Fintype.card (Fin 8) = 8` here'),
    ('P/M08845.lean', 'fun p => by\n      simp [v632250, e, w292559]\n', 'fun p => by\n      simp [v632250, e, w292559]; congr\n',
     'our `simp` leaves `decide P = decide P` with two `Decidable` instances; `congr` closes it'),
    ('P/M29154.lean', '(w223984.trans (by gcongr))', '(w223984.trans (by gcongr <;> norm_num))',
     'our `gcongr` leaves the side goal `1 ≤ 2` its discharger does not close'),
    ('P/M51174.lean', 'w005232 (Set.disjoint_left.2 fun G hG w112793 => by',
     'w005232 (Set.disjoint_iff_inter_eq_empty.1 <| Set.disjoint_left.2 fun G hG w112793 => by',
     'our `IsCompact.elim_directed_family_closed` takes and gives `s ∩ ⋂ i, t i = ∅`, theirs `Disjoint`'),
    ('P/M51174.lean', 'Set.disjoint_left.1 hi ⟨hG, hx⟩ h', 'Set.disjoint_left.1 (Set.disjoint_iff_inter_eq_empty.2 hi) ⟨hG, hx⟩ h',
     'our `IsCompact.elim_directed_family_closed` takes and gives `s ∩ ⋂ i, t i = ∅`, theirs `Disjoint`'),
    ('P/M42264.lean', '    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _\n', '    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩\n',
     'our `Algebra.isMulCommutative_adjoin` asks `∀ x ∈ s, ∀ y ∈ s, x * y = y * x`, one binder fewer than theirs (as P/M62172)'),
    ('P/M27840.lean', '  · rw [w322504.w948958, w890710 h hc hr W j, probReal_univ]',
     '  · haveI : IsProbabilityMeasure ((gaussianReal 0 1).map fun z => √(G j j) * z) :=\n'
     f'      {IPM} (by fun_prop)\n'
     '    rw [w322504.w948958, w890710 h hc hr W j, probReal_univ]',
     'the image of a probability measure is not found by instance search at our pin (as in P/M78890)'),
    ('P/M44782.lean', '(by gcongr; exact hκ κ)', '(by gcongr <;> first | exact hκ κ | norm_num)',
     'our `gcongr` leaves the side goal `1 ≤ 2` (first) beside the main goal'),
    ('P/M41162.lean', 'rw [NonemptyCompacts.dist_eq] at hi', 'rw [Metric.NonemptyCompacts.dist_eq] at hi',
     'their `TopologicalSpace.NonemptyCompacts.dist_eq` is our `Metric.NonemptyCompacts.dist_eq`'),
    ('P/M41162.lean', '(finiteDimensional_iff_setFinite ℝ hind).1 inferInstance', 'finite_set_of_fin_dim_affineIndependent ℝ hind',
     'their `finiteDimensional_iff_setFinite` (2026-09) is newer than our pin; ours is `finite_set_of_fin_dim_affineIndependent`'),
    ('P/M70938.lean', 'hT.lt_of_le.linearOrder', 'hT.linearOrder',
     'our `IsChain.linearOrder` takes the chain for `≤` (theirs for `<`)'),
    ('P/M06566.lean', '  exact sub_le_iff_le_add.2 (by linarith)', '  rw [Set.mem_ofPred_eq]; exact sub_le_iff_le_add.2 (by linarith)',
     'our unifier does not read `d ∈ {d | a - b ≤ c}` as the inequality against `sub_le_iff_le_add` with open arguments'),
    ('P/M89301.lean', '= P.w072758 := by simp [v037641.w072758, v037641.w730013]',
     '= P.w072758 := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; simp [v037641.w072758, v037641.w730013]',
     'our `simp` unfolds `P.w730013 b` inside `Fin _` but not in its `Fintype` instance, so `Fintype.card_fin` no longer '
     'matches; take the cardinalities first'),
    ('P/M38440.lean', '@Measurable.of_eval _ _ _ (h.w454229 C) _ g fun i =>', '@measurable_pi_lambda _ _ _ (h.w454229 C) _ g fun i =>',
     'their `Measurable.of_eval` is our `measurable_pi_lambda` (the same implicit arguments, then the function)'),
    ('P/M94311.lean', '(Set.mem_Iio.mpr lt_sub_iff_add_lt.1 hb)', '(Set.mem_Iio.mpr (lt_sub_iff_add_lt.1 (Set.mem_Iio.mp hb)))',
     IIO.format('Iio', 'Iio') + ' (the automatic repair above wrapped the application without brackets)'),
    ('P/M59858.lean',
     '      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_',
     '      refine measureReal_mono fun ω hω => ?_\n'
     '      rw [Set.mem_ofPred_eq] at hω ⊢\n'
     '      refine lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_',
     'our unifier does not read `ω ∈ {ω | a < b}` as `_ < _` (binder and result); unfold the membership first'),
    ('P/M92652.lean', '  show _ ≤ _\n  linarith\n', '  show (_ : ℝ) ≤ _\n  linarith\n',
     'our elaborator does not postpone `LE ?_` in `show _ ≤ _`; name the type (as P/M16865)'),
    ('P/M92652.lean', '  show _ ≤ _\n  simp only [w719327', '  show (_ : ℝ) ≤ _\n  simp only [w719327',
     'our elaborator does not postpone `LE ?_` in `show _ ≤ _`; name the type (as P/M16865)'),
    ('P/M07581.lean', '  have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))',
     f'  haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (w512847 i)).aemeasurable\n'
     f'  haveI : IsProbabilityMeasure (w682678.map (Y i)) := {IPM} (w208564 (hY i)).aemeasurable\n'
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, Y i ω)) :=\n'
     f'    {IPM} ((w208564 (w512847 i)).prodMk (w208564 (hY i))).aemeasurable\n'
     '  have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))', PM),
    ('P/M61727.lean',
     '  have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω)) ((w682678.map (Z i)).prod (w682678.map fun ω α => V α i ω))',
     f'  haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (l i)).aemeasurable\n'
     f"  haveI : IsProbabilityMeasure (w682678.map fun ω α => V α i ω) := {IPM} (w628370 (l' · i)).aemeasurable\n"
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, fun α => V α i ω)) :=\n'
     f"    {IPM} ((w208564 (l i)).prodMk (w628370 (l' · i))).aemeasurable\n"
     '  have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω)) ((w682678.map (Z i)).prod (w682678.map fun ω α => V α i ω))',
     PM),
    ('P/M91480.lean', 'section w206673\nvariable {α β γ : Type} [MeasurableSpace α]',
     'private theorem w_port_isProbabilityMeasure_map {γ δ : Type*} [MeasurableSpace γ] [DiscreteMeasurableSpace γ]\n'
     '    [MeasurableSpace δ] {μ : Measure γ} [IsProbabilityMeasure μ] {f : γ → δ} : IsProbabilityMeasure (μ.map f) :=\n'
     '  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable\n'
     'attribute [local instance] w_port_isProbabilityMeasure_map\n\n'
     'section w206673\nvariable {α β γ : Type} [MeasurableSpace α]',
     'our instance search does not find `IsProbabilityMeasure (μ.map f)` (theirs does for every `f`); every map here starts '
     'from a discrete space, where it is sound: a local instance, as P/M74467 (the project-zeros port\'s P/M74467)'),
    ('P/M04441.lean', '  have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))',
     f'  haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (w512847 i)).aemeasurable\n'
     f'  haveI : IsProbabilityMeasure (w682678.map (Y i)) := {IPM} (w208564 (hY i)).aemeasurable\n'
     '  haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, Y i ω)) :=\n'
     f'    {IPM} ((w208564 (w512847 i)).prodMk (w208564 (hY i))).aemeasurable\n'
     '  have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))', PM),
    ('P/M64699.lean', '  refine (w460993 _ _ _).trans (add_le_add le_rfl ?_)\n  have := w564441',
     '  haveI : IsProbabilityMeasure (w682678.map ((w220534 c • Z α + w220534 a • Z γ) i)) :=\n'
     f'    {IPM} (w208564 (show Loc ((w220534 c • Z α + w220534 a • Z γ) i) from\n'
     '      ((h.1 α i).v908891 (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2)).aemeasurable\n'
     '  haveI : IsProbabilityMeasure ((Measure.pi fun α => w631431 (z α i)).map fun v : σ → ℤ => (c i : ℤ) * v α + a i * v γ) :=\n'
     f'    {IPM} Measurable.of_discrete.aemeasurable\n'
     '  refine (w460993 _ _ _).trans (add_le_add le_rfl ?_)\n  have := w564441', PM),
] + [(f, opn, opn +
      'private theorem w_port_isAlg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ\n'
      'attribute [local instance] w_port_isAlg\n',
      'our synthesis takes `Algebra ℚ (AlgebraicClosure ℚ)` from `DivisionRing.toRatAlgebra`, where Mathlib\'s '
      '`AlgebraicClosure.isAlgebraic` is not found; restated at it (as the project-zeros port\'s DedekindConjectureProvedE)')
     for f, opn in (('P/M42965.lean', 'open NumberField IsDedekindDomain Module Polynomial w351061\n'),
                    ('P/M80375.lean', 'open NumberField IsDedekindDomain Module Polynomial w351061\n'),
                    ('P/M77891.lean', 'open w351061 w387988 Polynomial NumberField IsDedekindDomain Module\n'),
                    ('P/M30142.lean', 'open NumberField IsDedekindDomain Module w351061 w387988 Polynomial\n'))] + [
    ('P/M45196.lean', 'Ideal.IsIntegral.under_ne_bot (𝓞 F) w.ne_bot', 'Ideal.under_ne_bot (𝓞 F) w.ne_bot',
     'their `Ideal.IsIntegral.under_ne_bot` is our `Ideal.under_ne_bot`'),
    ('P/M50559.lean', '  have : NumberField K := ⟨⟩\n',
     '  have : NumberField K := ⟨⟩\n'
     '  haveI : Normal ℚ (AlgebraicClosure L) := IsAlgClosure.normal ℚ (AlgebraicClosure L)\n'
     '  haveI : Normal ℚ K := normalClosure.normal ℚ L (AlgebraicClosure L)\n',
     'instance search at our pin does not see through `let K := normalClosure ℚ L _` (as the project-zeros port\'s P/M19830)'),
    ('P/M27372.lean', '    have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))',
     f'    haveI : IsProbabilityMeasure (w682678.map (Z i)) := {IPM} (w208564 (w512847.1 () i)).aemeasurable\n'
     f'    haveI : IsProbabilityMeasure (w682678.map (Y i)) := {IPM} (w208564 (hY i)).aemeasurable\n'
     '    haveI : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, Y i ω)) :=\n'
     f'      {IPM} ((w208564 (w512847.1 () i)).prodMk (w208564 (hY i))).aemeasurable\n'
     '    have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))', PM),
    ('P/M64699.lean', '  refine (w460993 _ _ _).trans (add_le_add (le_of_eq ?_) w066773)',
     '  haveI : IsProbabilityMeasure (w682678.map fun ω α =>\n'
     '      Sum.elim (fun k => w220534 u • X k + Y k) (Sum.elim X W) α i ω % (Q α i : ℤ)) := by\n'
     f'    convert {IPM} (μ := w682678) ((Measurable.of_discrete (f := fun v : κ ⊕ κ ⊕ τ → ℤ =>\n'
     '      v569708 (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β)))))).comp\n'
     '      (w628370 (h.1 · i))).aemeasurable using 2\n'
     '    funext ω s\n'
     '    rcases s with k | k | β <;> rfl\n'
     f'  haveI := {IPM} (μ := Measure.pi fun s => w631431 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))\n'
     '    (f := fun v => v569708 (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β)))))\n'
     '    Measurable.of_discrete.aemeasurable\n'
     '  refine (w460993 _ _ _).trans (add_le_add (le_of_eq ?_) w066773)', PM),
    ('P/M01460.lean',
     '  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset\n'
     '    {w : σ × Fin R.n → ℝ≥0 | w004246 (fun j => w (α, j)) fun j => w (γ, j)}',
     '  obtain ⟨T, sub, count, dense⟩ := (TopologicalSpace.IsSeparable.of_separableSpace\n'
     '    {w : σ × Fin R.n → ℝ≥0 | w004246 (fun j => w (α, j)) fun j => w (γ, j)}).exists_countable_dense_subset',
     'their `TopologicalSpace.exists_countable_dense_subset s` (`∃ t, t.Countable ∧ t ⊆ s ∧ s ⊆ closure t`) is ours '
     '`IsSeparable.exists_countable_dense_subset` of `IsSeparable.of_separableSpace s` (`∃ t, t ⊆ s ∧ t.Countable ∧ …`)'),
    ('P/M35059.lean',
     '    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|\n'
     '        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|',
     '    calc |∑ d ∈ F.support, ((F.coeff d : ℤ) : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|\n'
     '        ≤ ∑ d ∈ F.support, |((F.coeff d : ℤ) : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|',
     'our elaborator takes `ℝ` for the coefficient ring of `(F.coeff d : ℝ)` (`F` has `ℤ` coefficients) instead of casting'),
    ('Q/M56470.lean', '    rw [monomial_pow, hmm, hfr]\n', '    rw [monomial_pow, hmm, hfr]; rfl\n',
     'at our pin `MvPolynomial.coeff m F` is a definition over `AddMonoidAlgebra.coeff F m`, which `rw`\'s `rfl` does not unfold'),
] + [('P/M39365.lean', old, new,
      'our unifier does not read `x ∈ s` as the inequality in `Set.ext fun x => …`, nor find the sets from `.trans`; '
      'state the sets, unfold the memberships')
     for MEMS in ['Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, Set.mem_ofPred_eq']
     for old, new in (
         ('(Set.ext fun q => le_neg)', f'(show (fun q : Unit → ℝ => q ()) ⁻¹\' Set.Iic (-a) = {{p | a ≤ -p ()}} by '
          f'ext q; simp only [{MEMS}]; exact le_neg)'),
         ('(Set.ext fun b => le_neg)', f'(show Neg.neg ⁻¹\' Set.Ici a = Set.Iic (-a) by '
          f'ext b; simp only [{MEMS}]; exact le_neg)'),
         ('(Set.ext fun b => neg_le)', f'(show Neg.neg ⁻¹\' Set.Iic a = Set.Ici (-a) by '
          f'ext b; simp only [{MEMS}]; exact neg_le)'),
         ('(Set.ext fun _ => neg_le_neg_iff.symm)', f'(show h ⁻¹\' Set.Iic a = {{x | -a ≤ -h x}} by '
          f'ext; simp only [{MEMS}]; exact neg_le_neg_iff.symm)'))]


def rel_of(mod):
    return os.path.join(*mod.split('.')[1:]) + '.lean'


# modules whose last build succeeded: the global passes leave them alone, so that Lake never finds a built module
# changed (it would rebuild it inside another module's build, beside it)
BUILT = set()
if os.path.exists(LOG):
    _st = {}
    for line in open(LOG):
        _m, _s = line.split('\t')[:2]
        _st[_m] = _s
    BUILT = {m for m, s in _st.items() if s == 'built'}


def all_files():
    for dirpath, _, files in os.walk(ROOT):
        if os.path.relpath(dirpath, ROOT).startswith('Backport'):
            continue
        for fn in files:
            if fn.endswith('.lean') and not (fn == 'PortShim.lean' and dirpath == ROOT):
                p = os.path.join(dirpath, fn)
                if 'AlpogeP05.' + os.path.relpath(p, ROOT)[:-5].replace('/', '.') in BUILT:
                    continue
                yield p


def is_comment(line):
    return line.lstrip().startswith('--')


top_import = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s')
for names, module, mark in SHIMS:
    word = re.compile(r'(?<![\w.₀-₉\'])(?:[\w.]*\.)?(' + '|'.join(map(re.escape, names)) + r')(?![\w\'₀-₉])')
    changed = 0
    for p in all_files():
        lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
        if any(mark in l for l in lines):
            continue
        body = ''.join(l for l in lines if not top_import.match(l) and not is_comment(l))
        if not word.search(body):
            continue
        is_module = lines and lines[0].strip() == 'module'
        last = max((i for i, l in enumerate(lines) if top_import.match(l)), default=-1)
        if last < 0:  # no import line: after the `module` line and the header comment
            last = max(i for i, l in enumerate(lines[:8]) if l.startswith('-- PORT:') or l.strip() == 'module')
        kw = 'public import' if is_module else 'import'
        lines.insert(last + 1, f'{kw} {module}  {mark}\n')
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        changed += 1
    if changed:
        print(changed, 'files given', module)

for pat, new, why in REGEX_EDITS:
    rx = re.compile(pat)
    for p in all_files():
        lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
        out, hit = [], False
        for line in lines:
            if rx.search(line) and not is_comment(line):
                indent = re.match(r'\s*', line).group(0)
                out.append(f'{indent}-- PORT: {why}\n')
                line = rx.sub(new, line)
                hit = True
            out.append(line)
        if hit:
            open(p, 'w', encoding='utf-8').write(''.join(out))
            print('pattern edit', os.path.relpath(p, ROOT))

for rel, old, new, why in EDITS:
    p = os.path.join(ROOT, rel)
    s = open(p, encoding='utf-8').read()
    if old in new:
        done_already = new in s and s.count(new) >= s.count(old)
    elif new in old:
        done_already = old not in s
    else:
        done_already = old not in s and new in s
    if done_already:
        continue
    assert s.count(old) == 1, (rel, old, s.count(old))
    i = s.index(old)
    j = s.rindex('\n', 0, i) + 1
    indent = re.match(r'\s*', s[j:]).group(0)
    s = s[:j] + f'{indent}-- PORT: {why}\n' + s[j:i] + new + s[i + len(old):]
    open(p, 'w', encoding='utf-8').write(s)
    print('edited', rel)


# --- repairs read off the last build errors --------------------------------------------------------------------------
last = {}
if os.path.exists(LOG):
    for line in open(LOG):
        mod, st = line.split('\t')[:2]
        last[mod] = st
SKIP = set(os.environ.get('REPAIR_SKIP', '').split())


def failures():
    """(module, path, error text normalised to `error: <file>:L:C: msg` blocks) for each module whose last build failed
    and whose error file is newer than its source."""
    for mod, st in sorted(last.items()):
        if st != 'failed' or mod.split('.')[-1] in SKIP:
            continue
        rel = rel_of(mod)
        p, e = os.path.join(ROOT, rel), os.path.join(ERRDIR, mod + '.txt')
        if not os.path.exists(e) or os.path.getmtime(e) < os.path.getmtime(p):
            continue
        me = os.path.join(ROOT, rel) + ':'
        text = re.sub(re.escape(me) + r'(\d+):(\d+): error: ', lambda g: 'error: ' + me + g.group(1) + ':' + g.group(2) + ': ',
                      open(e, encoding='utf-8').read())
        yield mod, p, me, text


# 4. instance goals left by `convert`
INSTANCE_GOALS = ['Complex.instAddCommMonoid = Complex.addCommGroup.toAddCommMonoid',
                  'Real.normedAddCommGroup = NonUnitalNormedRing.toNormedAddCommGroup']
CONVERT_FIX = 'all_goals try with_reducible_and_instances rfl'
CONVERT_WHY = "-- PORT: our `convert` leaves an instance goal theirs closes (a shortcut instance of our Mathlib)"
for mod, p, me, text in failures():
    hits = sorted({int(b.split(':')[1]) for b in ('\n' + text).split('\nerror: ')[1:]
                   if b.startswith(me) and (any(g in b for g in INSTANCE_GOALS) or re.search(r"\ncase e'_\d+", b))},
                  reverse=True)
    if not hits:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = set()
    for ln in hits:
        i = ln - 1
        while i >= 0 and not re.match(r'\s*(?:·\s*)?convert\b', lines[i]):
            i -= 1
        if i < 0 or i in done:
            continue
        ind = len(re.match(r'\s*(?:·\s*)?', lines[i]).group(0))
        j = i + 1
        while j < len(lines) and lines[j].strip() and len(lines[j]) - len(lines[j].lstrip()) > ind:
            j += 1
        if any(CONVERT_FIX in l for l in lines[j:j + 2]):
            continue
        pad = ' ' * ind
        lines[j:j] = [f'{pad}{CONVERT_WHY}\n', f'{pad}{CONVERT_FIX}\n']
        done.add(i)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('convert fix', os.path.relpath(p, ROOT), sorted(done))

# 5. `x ∈ Set.Iio c` where `x < c` is expected
MEM = {'Iio': 'Set.mem_Iio.mp', 'Ioi': 'Set.mem_Ioi.mp', 'Iic': 'Set.mem_Iic.mp', 'Ici': 'Set.mem_Ici.mp'}
mism = re.compile(r'(\d+):(\d+): Application type mismatch: The argument\n\s+(\S+)\nhas type\n\s+.* ∈ (?:Set\.)?(Iio|Ioi|Iic|Ici) .*\n'
                  r'but is expected to have type\n\s+\S+ [<≤] \S+')
for mod, p, me, text in failures():
    sites = []
    for chunk in text.split('error: ' + me)[1:]:
        g = mism.match(chunk)
        if g:
            sites.append((int(g.group(1)), int(g.group(2)), g.group(3), g.group(4)))
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln, col, arg, kind in sorted(sites, reverse=True):
        line = lines[ln - 1]
        if ln >= 3 and '-- PORT:' in lines[ln - 2] and '-- PORT:' in lines[ln - 3]:
            continue                # repaired twice already: left for a hand repair
        if line[col:col + 1] == '(':
            depth, k = 0, col
            while k < len(line):
                depth += {'(': 1, ')': -1}.get(line[k], 0)
                k += 1
                if depth == 0:
                    break
            arg = line[col:k]
        else:
            g = re.match(r"[\w.'₀-₉!?]+", line[col:])
            if not g:
                continue
            # `hb.le` where Lean names the argument `hb`: the membership is `hb`'s, wrap `hb` alone
            arg = arg if g.group(0).startswith(arg + '.') else g.group(0)
        lines[ln - 1] = line[:col] + f'({MEM[kind]} {arg})' + line[col + len(arg):]
        ind = re.match(r'\s*', line).group(0)
        lines[ln - 1:ln - 1] = [f'{ind}-- PORT: our pin does not read `∈ {kind}` as the inequality here\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('interval fix', os.path.relpath(p, ROOT), done)

# 6. an ambiguous name takes the `_root_` reading
amb = re.compile(r'(\d+):(\d+): Ambiguous term\n\s+([\w.\'₀-₉]+)\nPossible interpretations:(?:\n.*)*?\n\s+_root_\.\3 :')
for mod, p, me, text in failures():
    sites = []
    for chunk in text.split('error: ' + me)[1:]:
        g = amb.match(chunk)
        if g:
            sites.append((int(g.group(1)), int(g.group(2)), g.group(3)))
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln, col, name in sorted(set(sites), reverse=True):
        line = lines[ln - 1]
        if line[col:col + len(name)] != name:
            continue
        lines[ln - 1] = line[:col] + '_root_.' + name + line[col + len(name):]
        ind = re.match(r'\s*', line).group(0)
        lines[ln - 1:ln - 1] = [f'{ind}-- PORT: `{name}` is ambiguous at our pin (another namespace opened here has it too)\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('ambiguity fix', os.path.relpath(p, ROOT), done)

# 7. `noncomputable` where Lean says so
nonc = re.compile(r"(\d+):(\d+): failed to compile definition, consider marking it as 'noncomputable' because it depends on '([^']+)'")
for mod, p, me, text in failures():
    sites = sorted({(int(g.group(1)), g.group(3)) for chunk in text.split('error: ' + me)[1:]
                    for g in [nonc.match(chunk)] if g}, reverse=True)
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln, dep in sites:
        i = ln - 1
        while i >= 0 and not re.match(r'\s*(?:@\[[^]]*\]\s*)?(?:private\s+|protected\s+)?(?:def|instance|abbrev)\b', lines[i]):
            i -= 1
        if i < 0 or 'noncomputable' in lines[i]:
            continue
        g = re.match(r'(\s*(?:@\[[^]]*\]\s*)?)', lines[i])
        lines[i] = g.group(1) + 'noncomputable ' + lines[i][g.end():]
        ind = re.match(r'\s*', lines[i]).group(0)
        lines[i:i] = [ind + f'-- PORT: our `{dep}` is noncomputable\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('noncomputable fix', os.path.relpath(p, ROOT), done)

# 8. the `zero` case of a `TensorProduct` induction
zalt = re.compile(r'(\d+):(\d+): Alternative `zero` has not been provided')
for mod, p, me, text in failures():
    sites = sorted({int(g.group(1)) for chunk in text.split('error: ' + me)[1:] for g in [zalt.match(chunk)] if g},
                   reverse=True)
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    for ln in sites:
        i = ln - 1
        if not re.search(r'\binduction\b.*\bwith\s*$', lines[i]):
            continue
        j = i + 1
        if j >= len(lines) or not lines[j].lstrip().startswith('|') or '| zero' in lines[j]:
            continue
        ind = re.match(r'\s*', lines[j]).group(0)
        lines[j:j] = [ind + '-- PORT: our `TensorProduct` induction has a `zero` case\n', ind + '| zero => simp\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('zero-case fix', os.path.relpath(p, ROOT), done)

# 9. Interval membership against an inequality, both ways, where our unifier (Lean v4.33.1) does not see through
# `x ∈ Set.Iio a` with open arguments and theirs (v4.34.1) does: an argument or a term whose type is the inequality where
# the membership is expected is wrapped in `Set.mem_<I>.mpr (…)`, and one whose type is the membership where the
# inequality is expected in `Set.mem_<I>.mp (…)`. The term is the one at the error's position: a bracketed term, a name
# with projections, or (for a whole-term mismatch) everything up to the closing bracket, comma or end of line.
INTERVALS = r'(Iio|Ioi|Iic|Ici|Icc|Ico|Ioc|Ioo)'
memty = re.compile(r'∈ (?:Set\.)?' + INTERVALS + r'\b')
blk = re.compile(r'(\d+):(\d+): (Application type mismatch: The argument|Type mismatch)\n\s+(.*?)\nhas type\n\s+(.*?)\n'
                 r'but is expected to have type\n\s+(.*?)(?:\n|$)', re.S)
ctor = re.compile(r'(\d+):(\d+): Invalid ⟨...⟩ notation: The expected type\n\s+(.*?)\nis not an inductive type', re.S)


TACTIC_WORD = (r'(?:exact|exacts|refine|apply|simp|simpa|rw|rwa|erw|linarith|nlinarith|omega|positivity|norm_num|by|show|'
               r'have|calc|intro|intros|rintro|obtain|constructor|use|convert|gcongr|ext|congr|first|try|all_goals)\b')


def bracket(tok):
    """`tok` as one argument: bracketed unless it is a name or a single bracketed group."""
    if ' ' not in tok.strip():
        return tok
    opens, closes = '([⟨{', ')]⟩}'
    if tok[:1] in opens:
        depth = 0
        for k, c in enumerate(tok):
            if c in opens:
                depth += 1
            elif c in closes:
                depth -= 1
                if depth == 0:
                    if k == len(tok) - 1:
                        return tok
                    break
    return f'({tok})'


def term_end(line, col, whole):
    """End column of the term starting at `col`, or None when it runs past the line."""
    opens, closes = '([⟨{', ')]⟩}'
    if line[col:col + 1] in opens:
        depth, k = 0, col
        while k < len(line):
            if line[k] in opens:
                depth += 1
            elif line[k] in closes:
                depth -= 1
                if depth == 0:
                    return k + 1
            k += 1
        return None
    if not whole:
        g = re.match(r"[\w.'₀-₉!?]+", line[col:])
        return col + len(g.group(0)) if g else None
    depth, k = 0, col
    while k < len(line):
        c = line[k]
        if line.startswith('--', k):
            break
        if c in opens:
            depth += 1
        elif c in closes:
            if depth == 0:
                return k
            depth -= 1
        elif depth == 0 and (c == ',' or line.startswith(' :=', k) or line.startswith(' with', k) or line.startswith(' <;>', k)):
            return k
        k += 1
    if depth == 0:
        end = len(line.rstrip('\n'))
        while end > col and line[end - 1] == ' ':
            end -= 1
        return end
    return None


for mod, p, me, text in failures():
    sites = []
    for chunk in text.split('error: ' + me)[1:]:
        g = blk.match(chunk)
        if g:
            ln, col, kind, _, have, want = int(g.group(1)), int(g.group(2)), g.group(3), g.group(4), g.group(5), g.group(6)
            gw, gh = memty.search(want), memty.search(have)
            # the whole term when Lean reports one, or an argument that is an application (printed with a space)
            whole = kind.startswith('Type') or ' ' in re.sub(r'\([^()]*\)|⟨[^⟨⟩]*⟩', '', g.group(4).strip())
            if gw and not gh:
                sites.append((ln, col, whole, f'Set.mem_{gw.group(1)}.mpr', gw.group(1), g.group(4).strip()))
            elif gh and not gw and re.search(r'[<≤]|∧', want):
                sites.append((ln, col, whole, f'Set.mem_{gh.group(1)}.mp', gh.group(1), g.group(4).strip()))
            continue
        g = ctor.match(chunk)
        if g:
            gw = memty.search(g.group(3))
            if gw:
                sites.append((int(g.group(1)), int(g.group(2)), False, f'Set.mem_{gw.group(1)}.mpr', gw.group(1), ''))
    if not sites:
        continue
    lines = open(p, encoding='utf-8').read().splitlines(keepends=True)
    done = []
    byline = {}
    for ln, col, whole, fn, iv, printed in sorted(set(sites)):
        byline.setdefault(ln, []).append((col, whole, fn, iv, printed))
    for ln in sorted(byline, reverse=True):
        line = lines[ln - 1]
        if ln >= 3 and '-- PORT:' in lines[ln - 2] and '-- PORT:' in lines[ln - 3]:
            continue                # repaired twice already: left for a hand repair
        ivs = []
        for col, whole, fn, iv, printed in sorted(byline[ln], reverse=True):
            end = term_end(line, col, whole)
            # a tactic is no term to wrap (P.M39365: `exact neg_le` inside `by` was wrapped into `(Set.mem_Ici.mpr (exact …))`)
            if end is None or end <= col or line[col:end].startswith(fn) or re.match(TACTIC_WORD, line[col:end]):
                continue
            tok = line[col:end]
            if printed and not whole and tok.startswith(printed + '.') and re.fullmatch(r"[\w'₀-₉!?]+", printed):
                end = col + len(printed)
            # an application is bracketed before it is wrapped (P.M94311: `Set.mem_Iio.mpr lt_sub_iff_add_lt.1 hb`)
            line = line[:col] + f'({fn} {bracket(line[col:end])})' + line[end:]
            ivs.append(fn)
        if not ivs:
            continue
        lines[ln - 1] = line
        ind = re.match(r'\s*', line).group(0)
        fns = ', '.join(f'`{f}`' for f in dict.fromkeys(ivs))
        lines[ln - 1:ln - 1] = [f'{ind}-- PORT: our unifier does not read interval membership as the inequality here; go through {fns}\n']
        done.append(ln)
    if done:
        open(p, 'w', encoding='utf-8').write(''.join(lines))
        print('membership fix', os.path.relpath(p, ROOT), done)
