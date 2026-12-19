"""The repairs prepare_stoll.py applies: (file, upstream text, ours), and imports added per file.

Each entry is a difference between Mathlib b9f57494 / Lean v4.37.0-rc2 (theirs) and Mathlib 0df444a / Lean v4.33.1 (ours).
`ours` ends with or carries a `-- PORT:` note saying what the difference is. Nothing is dropped.
"""
EXTRA_IMPORTS = {
    'MathlibUnitsModPow': ['public import Vendor.Whole.Dec19.MordellWeil.MathlibUnits'],  # exists_unit_eq_pow_iff, AddUnits.mapEquiv
    # their `Mathlib.RingTheory.DedekindDomain.SelmerGroup` imports `UnitsModPow`; ours does not
    'Mathlib/Basic': ['public import Vendor.Whole.Dec19.MordellWeil.MathlibUnitsModPow',
                      'public import Vendor.Whole.Dec19.MordellWeil.MathlibQuotientGroup'],  # map_injective_iff
    'Mathlib/Polynomial': ['public import Vendor.Whole.Dec19.MordellWeil.MathlibPolynomialDiv',  # add_divByMonic
                           'public import Vendor.Whole.Dec19.MordellWeil.MathlibToLin'],  # toMatrix_prod_eq_fromBlocks
    # at their pin `DedekindDomain.Factorization` brings `ClassGroup` in; at ours it does not
    'Mathlib/SelmerGroup': ['public import Vendor.Whole.Dec19.MordellWeil.MathlibSelmerGroup',  # K⟮S, n⟯, mk_mem_selmerGroup_iff
                            'public import Vendor.Whole.Dec19.MordellWeil.MathlibIndex',  # relIndex_mul_card
                            'public import Vendor.Whole.Dec19.MordellWeil.MathlibFiniteness',  # Group.FG.of_ker_le
                            'public import Vendor.Whole.Dec19.MordellWeil.MathlibFiniteAbelian',  # subgroups of fg
                            'public import Vendor.Whole.Dec19.MordellWeil.MathlibDirichletUnits',  # Group.FG (𝓞 K)ˣ
                            'public import Vendor.Whole.Dec19.MordellWeil.MathlibFiniteDimensional'],  # rank-nullity
    'Mathlib/NumberField': ['public import Vendor.Whole.Dec19.MordellWeil.MathlibDirichletUnits'],  # Group.FG (𝓞 K)ˣ
    'WeakMordellWeil': ['import Vendor.Whole.Dec19.MordellWeil.MathlibSubgroupComap'],  # subgroupComap_injective
    'Mathlib/FractionalIdeal': ['public import Mathlib.RingTheory.ClassGroup.Basic',
                                'public import Vendor.Whole.Dec19.MordellWeil.MathlibClassGroup'],  # isPrincipal_pow_card
}
# (file, their token, ours, count, why): whole-file renames of a class that our pin calls otherwise (rule 4)
FG_NOTE = ('their class (finite generation as a semigroup; for a group the same as finite generation as a group, '
           'their `Group.isMulFG_iff`) does not exist at our pin')
REPLACE_ALL = [
    ('Mathlib/SelmerGroup', 'IsMulFG', 'Group.FG', 11, FG_NOTE),
    ('Mathlib/SelmerGroup', 'IsAddFG', 'AddGroup.FG', 2, FG_NOTE),
    ('Mathlib/SelmerGroup', 'HasUniqueDiv', 'IsAddTorsionFree', 2,
     'their `HasUniqueDiv` (unique division by nonzero `n`) is the class our pin calls `IsAddTorsionFree`; their '
     '`IsAddTorsionFree` is a different class added later'),
    ('WeakMordellWeil', 'IsMulFG', 'Group.FG', 1, FG_NOTE),
    ('MordellWeil', 'IsMulFG', 'Group.FG', 4, FG_NOTE),
    ('MordellWeil', 'IsAddFG', 'AddGroup.FG', 3, FG_NOTE),
]
EDITS = [
    ('MathlibUnitsModPow',
     '''/-- The class of a unit `u` is trivial in `Units.ModPow α 2` exactly when `u` is a square
in `α`. -/
@[to_additive /-- The class of an additive unit `u` is trivial in `AddUnits.ModNSMul α 2`
exactly when `u` is even in `α`. -/]
lemma mk_eq_one_iff_isSquare {u : αˣ} : (u : ModPow α 2) = 1 ↔ IsSquare (u : α) := by
  simp_rw [mk_eq_one_iff_exists_val_eq_pow, isSquare_iff_exists_sq]
''',
     '''-- PORT: at our Lean, `to_additive` does not translate the `CommGroup` instance on `αˣ ⧸ (αˣ)²` (the literal
-- `2 : ℕ` in the type makes its heuristic treat the type as fixed), so the additive twin that their `@[to_additive]`
-- generates is written here as its image (same statement, same proof translated). They are not linked by
-- `to_additive existing`: its check translates the statement with the same heuristic and expects `↑u = 1`.
/-- The class of an additive unit `u` is trivial in `AddUnits.ModNSMul α 2`
exactly when `u` is even in `α`. -/
lemma _root_.AddUnits.ModNSMul.mk_eq_zero_iff_even {α : Type*} [AddCommMonoid α] {u : AddUnits α} :
    (u : AddUnits.ModNSMul α 2) = 0 ↔ Even (u : α) := by
  simp_rw [AddUnits.ModNSMul.mk_eq_zero_iff_exists_val_eq_nsmul, even_iff_exists_two_nsmul]

/-- The class of a unit `u` is trivial in `Units.ModPow α 2` exactly when `u` is a square
in `α`. -/
lemma mk_eq_one_iff_isSquare {u : αˣ} : (u : ModPow α 2) = 1 ↔ IsSquare (u : α) := by
  simp_rw [mk_eq_one_iff_exists_val_eq_pow, isSquare_iff_exists_sq]
'''),
    ('Mathlib/Basic',
     '''  refine ⟨i, hi, by lia [Finset.single_le_sum hf hi, hf i hi], fun j hj hji ↦ ?_⟩
  lia [Finset.add_le_sum hf hi hj hji.symm, hf j hj, hf i hi]''',
     '''  -- PORT: our `lia` takes no term list; the same facts are put in context first
  refine ⟨i, hi, by have := Finset.single_le_sum hf hi; have := hf i hi; lia, fun j hj hji ↦ ?_⟩
  have := Finset.add_le_sum hf hi hj hji.symm; have := hf j hj; have := hf i hi; lia'''),
    ('Mathlib/Basic',
     '''  simp [map, QuotientGroup.map_injective_iff, IsMemLE.le_iff_mem_imp_mem, eq_comm (b := _ ^ n)]''',
     '''  -- PORT: their `IsMemLE.le_iff_mem_imp_mem` (class `IsMemLE`, later) is our `SetLike.le_def`, same statement
  simp [map, QuotientGroup.map_injective_iff, SetLike.le_def, eq_comm (b := _ ^ n)]'''),
    ('Mathlib/Polynomial',
     '''  AlgEquiv.ofCommutes
    ((Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦
        (Ideal.isCoprime_span_singleton_iff _ _).mpr (Factors.isCoprime hpq))
    fun _ ↦ rfl''',
     '''  -- PORT: their `AlgEquiv.ofCommutes e h` is our `AlgEquiv.ofRingEquiv (f := e) h` (renamed later, `f` made explicit)
  AlgEquiv.ofRingEquiv (f :=
    ((Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦
        (Ideal.isCoprime_span_singleton_iff _ _).mpr (Factors.isCoprime hpq)))
    fun _ ↦ rfl'''),
    ('Mathlib/FractionalIdeal',
     '''  rw [← map_one (spanSingleton (P := P) S), eq_comm, spanSingleton_eq_spanSingleton]''',
     '''  -- PORT: their `spanSingleton S` is a bundled `P →*₀ FractionalIdeal S P`; ours is a function with `spanSingleton_one`
  rw [← spanSingleton_one (P := P) (S := S), eq_comm, spanSingleton_eq_spanSingleton]'''),
    ('Mathlib/FractionalIdeal',
     '''      ← coeIdeal_span_singleton, count_coeIdeal K v (by simpa using hr)]''',
     '''      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]  -- PORT: their `count_coeIdeal` is our `count_coe`'''),
    ('Mathlib/FractionalIdeal',
     '''    fun h ↦ pow_left_injective hn ((nthRootHom_pow R K n I).trans h.symm)⟩''',
     '''    -- PORT: their Mathlib finds `pow_left_injective` on `(FractionalIdeal R⁰ K)ˣ` by instance; ours has no
    -- `IsMulTorsionFree` instance there, so it is given here from the valuations (`count`)
    fun h ↦ haveI : IsMulTorsionFree (FractionalIdeal R⁰ K)ˣ := ⟨fun m hm a b hab ↦ Units.ext <|
        eq_of_count_eq (Units.ne_zero _) (Units.ne_zero _) fun v ↦ by
          have hv := congrArg (fun J : (FractionalIdeal R⁰ K)ˣ ↦ count K v (J : FractionalIdeal R⁰ K)) hab
          simp only [Units.val_pow_eq_pow_val, count_pow] at hv
          exact mul_left_cancel₀ (by exact_mod_cast hm) hv⟩
      pow_left_injective hn ((nthRootHom_pow R K n I).trans h.symm)⟩'''),
    ('Mathlib/SIntegers',
     '''  rw [count_coeIdeal K _ hmJ, count_coeIdeal K v hJ, Nat.cast_inj]''',
     '''  rw [count_coe K _ hmJ, count_coe K v hJ, Nat.cast_inj]  -- PORT: their `count_coeIdeal` is our `count_coe`'''),
    ('Mathlib/SIntegers',
     '''    rw [← FractionalIdeal.coeToSubmodule_one, ← FractionalIdeal.coeIdeal_mul_inv I hI,
      FractionalIdeal.coeToSubmodule_mul]''',
     '''    -- PORT: their `FractionalIdeal.coeToSubmodule_one`, `coeIdeal_mul_inv`, `coeToSubmodule_mul` are our
    -- `FractionalIdeal.coe_one`, `coe_ideal_mul_inv`, `coe_mul`
    rw [← FractionalIdeal.coe_one, ← FractionalIdeal.coe_ideal_mul_inv I hI,
      FractionalIdeal.coe_mul]'''),
    ('Mathlib/SIntegers',
     '''  obtain ⟨a, ha, haw⟩ := not_le_iff_exists_mem_notMem.mp fun h ↦''',
     '''  -- PORT: their `not_le_iff_exists_mem_notMem` (for `IsMemLE`) is our `SetLike.not_le_iff_exists`, same statement
  obtain ⟨a, ha, haw⟩ := SetLike.not_le_iff_exists.mp fun h ↦'''),
    ('Mathlib/SIntegers',
     '''    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hne,''',
     '''    -- PORT: our `valuation_liesOver` has the exponent `v.asIdeal.ramificationIdx' w.asIdeal` (theirs
    -- `w.asIdeal.ramificationIdx R`); its multiplicity form is `Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity`
    Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hne (heightOneSpectrumEquiv K S v).isPrime,'''),
    ('Mathlib/SIntegers',
     '''    multiplicity_self (Ideal.finiteMultiplicity (map_asIdeal_ne_top K S v.property) hne),''',
     '''    -- PORT: their `multiplicity_self` takes the `FiniteMultiplicity` proof `Ideal.finiteMultiplicity
    -- (map_asIdeal_ne_top K S v.property) hne`; ours (`multiplicity a a = 1`) needs no hypothesis
    multiplicity_self,'''),
    ('Mathlib/SelmerGroup',
     '''  rw [hker, Nat.card_zpowers, orderOf_neg_one, ite_eq_right h2]''',
     '''  -- PORT: their `orderOf_neg_one` applies to `-1 : Rˣ` directly; ours is for a ring, reached through
  -- `orderOf_units`; their `ite_eq_right h2` is our `if_neg h2`
  rw [hker, Nat.card_zpowers, ← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, if_neg h2]'''),
    ('Mathlib/SelmerGroup',
     '''  rw [← (sUnitLog K S).finrank_range_add_finrank_ker, finrank_range_sUnitLog K S,''',
     '''  -- PORT: their `LinearMap.finrank_range_add_finrank_ker` (any ring with rank-nullity) is
  -- `finrank_range_add_finrank_ker_of_hasRankNullity` here; ours by that name is for division rings
  rw [← (sUnitLog K S).finrank_range_add_finrank_ker_of_hasRankNullity, finrank_range_sUnitLog K S,'''),
    ('Mathlib/NumberField',
     '''    IsMulFG (integralClosure (𝓞 K) L)ˣ :=
  have : NumberField L := .of_module_finite K L
  .of_surjective _ (Units.mapEquiv (RingOfIntegers.algEquiv K L _).toMulEquiv).surjective''',
     '''    Group.FG (integralClosure (𝓞 K) L)ˣ :=  -- PORT: their `IsMulFG` is our `Group.FG` (rule 4)
  have : NumberField L := .of_module_finite K L
  -- PORT: their `IsMulFG.of_surjective f hf` is our `Group.fg_of_surjective hf`
  Group.fg_of_surjective (Units.mapEquiv (RingOfIntegers.algEquiv K L _).toMulEquiv).surjective'''),
    ('Mathlib/NumberField',
     '''  lia [Fintype.card_pos (α := InfinitePlace K),
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K]''',
     '''  -- PORT: our `lia` takes no term list; the same facts are put in context first
  have := Fintype.card_pos (α := InfinitePlace K)
  have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  lia'''),
    ('Mathlib/NumberField',
     '''  lia [finrank_add_nrComplexPlaces_add_one K]''',
     '''  have := finrank_add_nrComplexPlaces_add_one K; lia  -- PORT: our `lia` takes no term list'''),
    ('Mathlib/NumberField',
     '''  lia [finrank_add_nrComplexPlaces_add_one K, InfinitePlace.card_add_two_mul_card_eq_rank K]''',
     '''  -- PORT: our `lia` takes no term list; the same facts are put in context first
  have := finrank_add_nrComplexPlaces_add_one K; have := InfinitePlace.card_add_two_mul_card_eq_rank K; lia'''),
    ('Mathlib/NumberField',
     '''  refine isPrincipalIdealRing_of_abs_discr_lt ?_''',
     '''  -- PORT: their `NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt` is our
  -- `RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt` (moved into `NumberField` later)
  refine _root_.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt ?_'''),
    ('VariableChange',
     '''  grind [addX, variableChange_a₁, variableChange_a₂, C.u.mul_inv]''',
     '''  -- PORT: our `grind` does not close it with the unfolding lemmas as hints; unfolded first, it does
  have := C.u.mul_inv
  simp only [addX, variableChange_a₁, variableChange_a₂]
  grind'''),
    ('DescentMap',
     '''    add_sub_add_right_eq_sub]
  algebra''',
     '''    add_sub_add_right_eq_sub]
  ring  -- PORT: their `algebra` tactic does not exist at our Lean; the goal is a ring identity in `K[X]`'''),
    ('DescentMap',
     '''    · convert H.symm.add_mul_left_left (-1) using 1
      ring
    · convert H.neg_left.add_mul_left_left 1 using 1
      ring''',
     '''    -- PORT: our `convert` also leaves the instance goal `Polynomial.commSemiring = CommRing.toCommSemiring`, closed by `rfl`
    · convert H.symm.add_mul_left_left (-1) using 1
      all_goals first | rfl | ring
    · convert H.neg_left.add_mul_left_left 1 using 1
      all_goals first | rfl | ring'''),
    ('DescentMap',
     '''  simp only [μX, dite_eq_left hx]''',
     '''  simp only [μX, dif_pos hx]  -- PORT: their `dite_eq_left hx` is our `dif_pos hx`'''),
    ('DescentMap',
     '''  simp only [μX, dite_eq_right hx]''',
     '''  simp only [μX, dif_neg hx]  -- PORT: their `dite_eq_right hx` is our `dif_neg hx`'''),
    ('DescentMap',
     '''      by algebra]''',
     '''      by ring]  -- PORT: their `algebra` tactic does not exist at our Lean'''),
    ('DescentMap',
     '''    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }''',
     '''    -- PORT: their `algebra` tactic does not exist at our Lean; `C` is pushed through and `ring` closes it
    convert H using 1 <;> first | rfl | (simp only [map_add, map_sub, map_mul, map_pow, map_neg, C_ofNat]; ring)'''),
    ('DescentMap',
     '''      (by rw [natDegree_f]; lia [natDegree_linear_le (a := s) (b := t)]) x hz.symm''',
     '''      -- PORT: our `lia` takes no term list
      (by rw [natDegree_f]; have := natDegree_linear_le (a := s) (b := t); lia) x hz.symm'''),
    ('WeakMordellWeil',
     '''  lia [exp_le_exp.mp h1, exp_le_exp.mp h2]''',
     '''  have := exp_le_exp.mp h1; have := exp_le_exp.mp h2; lia  -- PORT: our `lia` takes no term list'''),
    ('WeakMordellWeil',
     '''  simp only [Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    projFactor_mk_C_sub_X]''',
     '''  -- PORT: their `MonoidHom.coe_ofClass` is our `MonoidHom.coe_coe` (same statement)
  simp only [Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    projFactor_mk_C_sub_X]'''),
    ('WeakMordellWeil',
     '''  simp only [Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    projFactor_mk_C_sub_X_add_fCofactor, hval, log_one, dvd_zero]''',
     '''  -- PORT: their `MonoidHom.coe_ofClass` is our `MonoidHom.coe_coe` (same statement)
  simp only [Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    projFactor_mk_C_sub_X_add_fCofactor, hval, log_one, dvd_zero]'''),
    ('WeakMordellWeil',
     '''      (fun v hv ↦ (hSd v hv).ge.trans' (exp_le_one_iff.mpr (by lia))) hx p''',
     '''      -- PORT: their `WithZero.exp_le_one_iff` (added later) is unfolded as `exp_zero`, `exp_le_exp`
      (fun v hv ↦ (hSd v hv).ge.trans' (by rw [← exp_zero, exp_le_exp]; lia)) hx p'''),
]
