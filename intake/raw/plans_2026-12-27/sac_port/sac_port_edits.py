"""Repairs for the SAC cone copied into Ports/OpenaiErh (openai/math @0364b3e0, Mathlib d13f23b7) at this pin
(Lean v4.33.1, Mathlib 0df444a), on top of ../../plans_2026-12-12/openai_erh/port/port_edits.py and
../../plans_2026-12-20/bsd_rank/bsd_port_edits.py (run those first). Each change carries `-- PORT:`. Idempotent.
1. IMPORTS: a Mathlib module absent at this pin, replaced by the module that holds the same declarations here (each
   checked by name in our Mathlib's source).
2. EDITS: (file under Ports/OpenaiErh, their text, ours), added as build failures are repaired.
Usage (repository root): python3 -I intake/raw/plans_2026-12-27/sac_port/sac_port_edits.py
"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'Ports', 'OpenaiErh'))
IMPORTS = {
    'Mathlib.Algebra.Group.Pi.Torsion': ('Mathlib.Algebra.Group.Pi.Lemmas', '`Pi.instIsMulTorsionFree` is there here'),
    'Mathlib.Basic.ExistsUnique': ('Mathlib.Logic.ExistsUnique', 'the same file here'),
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison':
        ('Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts', '`prodComparison` and its lemmas are there here'),
    'Mathlib.Topology.Algebra.Group.ZPow': ('Mathlib.Topology.Algebra.Group.Basic', '`continuous_zpow` and the rest are there here'),
}
EDITS = [
    # their pin finds `IsGalois ℚ Qbar` through imports that ours does not pull in; the instance chain
    # (`IsSepClosure.of_isAlgClosure_of_perfectField`, `IsSepClosure.isGalois`) is in this file at both pins.
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/PolesLevel.lean',
     "import Mathlib.Algebra.AlgebraicCard\n",
     "import Mathlib.Algebra.AlgebraicCard\nimport Mathlib.FieldTheory.IsSepClosed  -- PORT: brings `IsGalois ℚ Qbar` into scope at our pin\n"),
    # `CompleteSpace Xᵒᵈ`: their `bsd_completeSpaceOrderDual` (Lattice.lean) unifies with the dual metric's uniformity on
    # their pin; ours checks it at instance transparency. The kernel still checks every proof.
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/SharedCat/LatticeComplete.lean',
     "@[expose] public section\n\nnoncomputable section\n",
     "@[expose] public section\n\nnoncomputable section\n\n-- PORT: `CompleteSpace Xᵒᵈ` unifies on their pin, not at instance transparency on ours.\nset_option backward.isDefEq.respectTransparency false\n"),
    # `IsNonarchimedean.apply_natCast_le_one`/`_intCast_` take the `map_zero`/`map_one`/`map_neg` facts on their pin; ours
    # takes them from the hom classes.
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/AbsoluteValues.lean',
     "  (nonarch hx).apply_natCast_le_one (by simp) (map_one _)\n",
     "  (nonarch hx).apply_natCast_le_one  -- PORT: their `.apply_natCast_le_one (by simp) (map_one _)`\n"),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/AbsoluteValues.lean',
     "  (nonarch hx).apply_intCast_le_one (by simp) (map_one _) x.abs.map_neg\n",
     "  (nonarch hx).apply_intCast_le_one  -- PORT: their `.apply_intCast_le_one (by simp) (map_one _) x.abs.map_neg`\n"),
    # `isIntegral_algebraMap_iff` takes the injectivity on our pin.
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/AbsoluteValues.lean',
     "    (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mp ha\n",
     "    (isIntegral_algebraMap_iff (A := F) (B := Qbar) (algebraMap F Qbar).injective).mp ha  -- PORT: ours takes the injectivity\n"),
    # `multiplicity_eq_zero_of_not_dvd` is not on our pin; our `multiplicity_eq_zero` is the iff with no finiteness hypothesis.
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/ArtinGlobal.lean',
     "  exact hv.mono fun _ => multiplicity_eq_zero_of_not_dvd\n",
     "  exact hv.mono fun _ h => multiplicity_eq_zero.mpr h  -- PORT: their `multiplicity_eq_zero_of_not_dvd`\n"),
    # their `Finset.prod_lt_prod₀` is our `Finset.prod_lt_prod` (same hypotheses, same order).
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/CFT/Basic.lean',
     "  have := Finset.prod_lt_prod₀ (s:=h.toFinset) (fun w _ => p w)\n",
     "  have := Finset.prod_lt_prod (s:=h.toFinset) (fun w _ => p w)  -- PORT: their `Finset.prod_lt_prod₀`\n"),
    # their `Finset.prod_lt_prod_of_nonempty₀` is our `Finset.prod_lt_prod_of_nonempty` (same hypotheses).
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Depot/Single.lean',
     "          (Finset.prod_lt_prod_of_nonempty₀ (by simp) hh ne))\n",
     "          (Finset.prod_lt_prod_of_nonempty (by simp) hh ne))  -- PORT: their `Finset.prod_lt_prod_of_nonempty₀`\n"),
    # their `Subgroup.isClosed_of_discreteTopology` is our `Subgroup.isClosed_of_discrete` (the additive one is in PortShim;
    # PortShim is not edited, since every module of the earlier cones imports it).
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/CFT/Basic.lean',
     "  _root_.Subgroup.isClosed_of_discreteTopology\n",
     "  _root_.Subgroup.isClosed_of_discrete  -- PORT: their `Subgroup.isClosed_of_discreteTopology`\n"),
    # known renames between the pins (the weakBSD port met each one; NOTES of ../../plans_2026-12-20/bsd_rank), applied ahead
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Needle.lean',
     '    filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp c.interior_ae_eq] with z hz\n',
     '    filter_upwards [_root_.Filter.eventuallyEq_set.mp c.interior_ae_eq] with z hz  -- PORT: their `Filter.eventuallyEqSet_iff`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/TimeCell/Cell.lean',
     '  rw [_root_.Filter.eventuallyEqSet_iff]\n',
     '  rw [_root_.Filter.eventuallyEq_set]  -- PORT: their `Filter.eventuallyEqSet_iff`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/TimeCell/Cell.lean',
     '  filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp c.interior_ae_eq, _root_.Filter.eventuallyEqSet_iff.mp c.closure_ae_eq]',
     '  filter_upwards [_root_.Filter.eventuallyEq_set.mp c.interior_ae_eq, _root_.Filter.eventuallyEq_set.mp c.closure_ae_eq]'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/TimeCell/Cell.lean',
     '  filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp (c.window_ae_eq e)] with z hz\n',
     '  filter_upwards [_root_.Filter.eventuallyEq_set.mp (c.window_ae_eq e)] with z hz  -- PORT: their `Filter.eventuallyEqSet_iff`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Score/Grid.lean',
     '  refine (hx a).congr (_root_.Filter.eventuallyEqSet_iff.mpr ?_)\n',
     '  refine (hx a).congr (_root_.Filter.eventuallyEq_set.mpr ?_)  -- PORT: their `Filter.eventuallyEqSet_iff`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Score/Grid.lean',
     'inter_mem ht (_root_.Filter.eventuallyEqSet_iff.mp he),',
     'inter_mem ht (_root_.Filter.eventuallyEq_set.mp he),'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Score/Grid.lean',
     '    apply _root_.Filter.eventuallyEqSet_iff.mpr\n',
     '    apply _root_.Filter.eventuallyEq_set.mpr  -- PORT: their `Filter.eventuallyEqSet_iff`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Score/Grid.lean',
     '(Event.iUnion (fun q : {q : ℚ // a < q} => hx q)).congr (_root_.Filter.eventuallyEqSet_iff.mpr ?_)\n',
     '(Event.iUnion (fun q : {q : ℚ // a < q} => hx q)).congr (_root_.Filter.eventuallyEq_set.mpr ?_)  -- PORT: their `Filter.eventuallyEqSet_iff`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Pulse.lean',
     '  filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp (B.cell F g).interior_ae_eq] with z hz\n',
     '  filter_upwards [_root_.Filter.eventuallyEq_set.mp (B.cell F g).interior_ae_eq] with z hz  -- PORT: their `Filter.eventuallyEqSet_iff`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Score/Event.lean',
     '  | congr _ h ih => exact ih.congr (EventuallyEqSet.rfl.union h)\n',
     '  | congr _ h ih => exact ih.congr (Filter.EventuallyEq.rfl.union h)  -- PORT: their `EventuallyEqSet.`, our `EventuallyEq.`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Score/Event.lean',
     '  | congr _ h ih => exact ih.congr (EventuallyEqSet.rfl.inter h)\n',
     '  | congr _ h ih => exact ih.congr (Filter.EventuallyEq.rfl.inter h)  -- PORT: their `EventuallyEqSet.`, our `EventuallyEq.`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Score/Event.lean',
     '  refine ⟨_, hh.congr (EventuallyEqSet.of_eq ?_)⟩\n',
     '  refine ⟨_, hh.congr (Filter.EventuallyEq.of_eq ?_)⟩  -- PORT: their `EventuallyEqSet.`, our `EventuallyEq.`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Capacity/Motion.lean',
     '(LipschitzWith.dist_left y).comp hw.lipschitzWith\n',
     '(LipschitzWith.dist_left y).comp hw.lipschitz  -- PORT: their `.lipschitzWith`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P1/Bands/Local.lean',
     '    (_root_.Measurable.of_eval (fun _ => r.measurable_hit v _))\n',
     '    (measurable_pi_lambda _ (fun _ => r.measurable_hit v _))  -- PORT: their `Measurable.of_eval`, our `measurable_pi_lambda` (function explicit)\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Wild/Test/Sample.lean',
     '  have hY : Measurable Y := _root_.Measurable.of_eval fun _ => (Lp.stronglyMeasurable _).measurable\n',
     '  have hY : Measurable Y := measurable_pi_lambda _ fun _ => (Lp.stronglyMeasurable _).measurable  -- PORT: their `Measurable.of_eval`, our `measurable_pi_lambda` (function explicit)\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Weigh.lean',
     '(_root_.Measurable.of_eval (f := fun x i => F.threshold i x) h)\n',
     '(measurable_pi_lambda (fun x i => F.threshold i x) h)  -- PORT: their `Measurable.of_eval`, our `measurable_pi_lambda` (function explicit)\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Weigh.lean',
     '    (_root_.AEMeasurable.of_eval (f := fun x i => F.threshold i x) h)',
     '    (aemeasurable_pi_lambda (fun x i => F.threshold i x) h)  -- PORT: their `AEMeasurable.of_eval`, our `aemeasurable_pi_lambda` (function explicit)'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Restrict/Prob/Fork.lean',
     '    refine _root_.Measurable.of_eval fun k => ?_\n',
     '    refine measurable_pi_lambda _ fun k => ?_  -- PORT: their `Measurable.of_eval`, our `measurable_pi_lambda` (function explicit)\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Arc.lean',
     '_root_.PowerSeries.order_zero_of_isUnit',
     '_root_.PowerSeries.order_zero_of_unit'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Sch/Coordinate.lean',
     '_root_.PowerSeries.order_zero_of_isUnit',
     '_root_.PowerSeries.order_zero_of_unit'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/WeilLocal.lean',
     '_root_.PowerSeries.order_zero_of_isUnit',
     '_root_.PowerSeries.order_zero_of_unit'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Minor.lean',
     '      (Set.equivOfEq (Finset.coe_union ..).symm)',
     '      (Equiv.setCongr (Finset.coe_union ..).symm)  -- PORT: their `Set.equivOfEq`'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Ops/Mixed/Height.lean',
     '    _ ≤ R := Finset.prod_le_prod_of_subset_of_one_le₀\n',
     '    _ ≤ R := Finset.prod_le_prod_of_subset_of_one_le  -- PORT: their `prod_le_prod_of_subset_of_one_le₀`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Floor.lean',
     '    apply tendstoInMeasure_of_tendsto_eLpNorm (g := 0) one_ne_zero\n',
     '    apply tendstoInMeasure_of_tendsto_eLpNorm (g := 0) one_ne_zero (fun n => (ig (u n)).aestronglyMeasurable)\n      aestronglyMeasurable_const  -- PORT: ours takes the measurability\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Floor.lean',
     'eLpNorm_one_eq_lintegral_enorm (ig _).aestronglyMeasurable,',
     'eLpNorm_one_eq_lintegral_enorm,  -- PORT: ours takes no argument\n     '),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P1/Interpolation/Rademacher.lean',
     '    ← eLpNorm_one_eq_lintegral_enorm hp.aestronglyMeasurable,\n',
     '    ← eLpNorm_one_eq_lintegral_enorm,  -- PORT: ours takes no argument\n'),
    # the coefficient of a constant multivariate polynomial: their `simp [coeff_C]` closes it; on our pin `coeff_C` does not
    # fire on this `.coeff` (checked with the LSP), so the constant is unfolded to its single term.
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Algebra.lean',
     "  · rintro l ⟨i,n⟩ h; simp [coeff_C] at h\n",
     "  · rintro l ⟨i,n⟩ h  -- PORT: their `simp [coeff_C] at h`\n    simp [MvPolynomial.C_apply, MvPolynomial.monomial, AddMonoidAlgebra.lsingle, Finsupp.single_apply] at h\n"),
    # `Measure.map_smul` takes `c μ f` on our pin and no measurability (the weakBSD port met it)
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Spectrum/Edge/Focus.lean',
     '        Measure.map_smul _ (by fun_prop), map_add_left_eq_self]',
     '        Measure.map_smul _ _ _, map_add_left_eq_self]  -- PORT: their `Measure.map_smul _ (by fun_prop)`; ours takes no measurability'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Frequency/Nu.lean',
     'Measure.map_smul _ (by fun_prop),',
     'Measure.map_smul _ _ _ /- PORT: their `Measure.map_smul _ (by fun_prop)`; ours takes no measurability -/,'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Frequency/Lam.lean',
     'Measure.map_smul _ (by fun_prop),',
     'Measure.map_smul _ _ _ /- PORT: their `Measure.map_smul _ (by fun_prop)`; ours takes no measurability -/,'),
    # `isIntegral_algebraMap_iff` takes the injectivity on our pin (the weakBSD port met it)
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Grid/Scene.lean',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar))',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar) (algebraMap F Qbar).injective) /- PORT: ours takes the injectivity -/'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Conjugate.lean',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar))',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar) (algebraMap F Qbar).injective) /- PORT: ours takes the injectivity -/'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Count/BalanceProof/Principal.lean',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar))',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar) (algebraMap F Qbar).injective) /- PORT: ours takes the injectivity -/'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Count/Proof/Room.lean',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar))',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar) (algebraMap F Qbar).injective) /- PORT: ours takes the injectivity -/'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Primary/Adapt/Measure.lean',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar))',
     '(isIntegral_algebraMap_iff (A := F) (B := Qbar) (algebraMap F Qbar).injective) /- PORT: ours takes the injectivity -/'),
    # `AddMonoidAlgebra.coeff p m` against our `MvPolynomial.coeff m p` (equal by definition): a bridge lemma `amc`
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Algebra.lean',
     'variable {P Q K R S Λ Γ I J : Type} [Field K]\n',
     'variable {P Q K R S Λ Γ I J : Type} [Field K]\n\n-- PORT: their pin writes a coefficient of a multivariate polynomial as `AddMonoidAlgebra.coeff p m`; ours as\n-- `MvPolynomial.coeff m p`, which is it by definition, and our coefficient lemmas are stated for that form.\nprivate theorem amc {σ A : Type*} [CommSemiring A] (p : MvPolynomial σ A) (m : σ →₀ ℕ) :\n    AddMonoidAlgebra.coeff p m = MvPolynomial.coeff m p := rfl\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Algebra.lean',
     '  · rintro _ _ rfl _; simp\n\nlemma pack_one',
     '  · rintro _ _ rfl _; simp [amc]  -- PORT: `amc` (their `simp`)\n\nlemma pack_one'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Algebra.lean',
     '  simp [pack_of,coeff_map]\n',
     '  simp [pack_of,amc,coeff_map]  -- PORT: `amc`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Algebra.lean',
     '    rw [coeff_mul] at h\n',
     '    rw [amc, coeff_mul] at h  -- PORT: `amc`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Algebra.lean',
     '  · rintro _ j ⟨rfl,x,y⟩ l\n    rw [coeff_mul]\n',
     '  · rintro _ j ⟨rfl,x,y⟩ l\n    rw [amc, coeff_mul]  -- PORT: `amc`\n'),
    # `Finset.prod_le_prod` for an ordered monoid is primed on our pin (the weakBSD port met it)
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/Cir/Products.lean',
     '    exact _root_.Finset.prod_le_prod fun i _ => (h i).1\n',
     "    exact _root_.Finset.prod_le_prod' fun i _ => (h i).1  -- PORT: their `Finset.prod_le_prod` (ordered monoid), our primed one\n"),
    # proof drift met in the build (each checked by the build or the LSP)
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/BN/Bitonic.lean',
     '  hi_mate := by intro i; simp only [half, ofLex_toLex]; split <;> simp\n',
     '  hi_mate := by  -- PORT: their `intro i; simp only [half, ofLex_toLex]; split <;> simp`\n    intro i; obtain ⟨⟨b, j⟩, rfl⟩ := toLex.surjective i\n    cases flip <;> cases b <;> simp [half]\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Lift/Extract.lean',
     '      _ ≤ _ := by rw [← pow_mul]; gcongr\n',
     '      _ ≤ _ := by rw [← pow_mul]; gcongr <;> norm_num  -- PORT: our `gcongr` leaves `1 ≤ 2`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/Growth/Scalar.lean',
     '  rw [_root_.Rat.ofScientific_def_eq_ite, _root_.ite_eq_left rfl, num,',
     '  rw [_root_.Rat.ofScientific_def_eq_if, _root_.ite_eq_left rfl, num,  -- PORT: their `Rat.ofScientific_def_eq_ite`\n   '),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/Growth/Scalar.lean',
     '  simp [_root_.Rat.ofScientific_def_eq_ite, num]',
     '  simp [_root_.Rat.ofScientific_def_eq_if, num]  -- PORT: their `Rat.ofScientific_def_eq_ite`'),
    # the same coefficient bridge in Bose/Free
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Free.lean',
     'variable {P Q K R S Λ Γ I J : Type} [Field K]\n',
     'variable {P Q K R S Λ Γ I J : Type} [Field K]\n\n-- PORT: their pin writes a coefficient of a multivariate polynomial as `AddMonoidAlgebra.coeff p m`; ours as\n-- `MvPolynomial.coeff m p`, which is it by definition, and our coefficient lemmas are stated for that form.\nprivate theorem amc {σ A : Type*} [CommSemiring A] (p : MvPolynomial σ A) (m : σ →₀ ℕ) :\n    AddMonoidAlgebra.coeff p m = MvPolynomial.coeff m p := rfl\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Free.lean',
     '    · simp only [e, Finset.sum_mul, coeff_sum]\n',
     '    · simp only [e, Finset.sum_mul, amc, coeff_sum]  -- PORT: `amc`\n'),
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Bose/Free.lean',
     "    simp [X_pow_eq_monomial,coeff_monomial_mul',Finsupp.single_le_iff]\n",
     "    simp [X_pow_eq_monomial,amc,coeff_monomial_mul',Finsupp.single_le_iff]  -- PORT: `amc`\n"),
    # tactic code: their `![a,b,c,d].any …` is `!([a,b,c,d].any …)` on their pin; ours reads `![` as vector notation
    ('OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/Growth/Ops.lean',
     '      if n == arg && ![a,b,c,d].any (·.hasLooseBVars) then\n',
     '      if n == arg && !([a,b,c,d].any (·.hasLooseBVars)) then  -- PORT: their `![a,b,c,d].any (·.hasLooseBVars)`, which their pin parses as `!` of the list's `any`; ours parses `![` as a vector, so the parentheses\n'),
]
IMP = re.compile(r'^(\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)([A-Za-z0-9_.]+)(.*)$')
def main():
    changed = 0
    for d, _, fs in os.walk(os.path.join(SRC, 'OAI', 'NumberTheory', 'BirchSwinnertonDyer')):
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(d, f); s = open(p, encoding='utf-8').read(); out = []
            for l in s.split('\n'):
                m = IMP.match(l)
                if m and m.group(2) in IMPORTS and '-- PORT:' not in l:
                    new, why = IMPORTS[m.group(2)]
                    l = f"{m.group(1)}{new}{m.group(3)}  -- PORT: was `{m.group(2)}`, {why}"
                out.append(l)
            t = '\n'.join(out)
            for rel, theirs, ours in EDITS:
                if os.path.join(SRC, rel) == p and theirs in t and ours not in t:
                    t = t.replace(theirs, ours)
            if t != s:
                open(p, 'w', encoding='utf-8').write(t); changed += 1
    print('files changed:', changed)
main()
