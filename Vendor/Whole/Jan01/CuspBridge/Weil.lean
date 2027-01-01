import Vendor.Whole.Jan01.CuspBridge.Cusp

/-!
# The cusp bridge, M1 (first part): invariant measures on `G ⧸ Γ` for a discrete subgroup, and Weil's unfolding

Tom, 2027-01-01: "keep going" (the measure input M1 found in part B4 of `dag/plans/2027-01-01_cusp_bridge_plan.md`).

Mathlib proves uniqueness of invariant measures on `G ⧸ Γ` only for a **normal** `Γ` (`Haar/Quotient.lean`). Here, for a locally
compact, Hausdorff, second countable group `G` and a countable **discrete** subgroup `Γ`, normal or not:
* `unfold Γ μ : Measure G`, the unfolding of a measure `μ` on `G ⧸ Γ`: `unfold Γ μ E = ∫⁻ x, #(E ∩ x) ∂μ`, the integral over the
  quotient of the number of points of each coset in `E` (Weil's unfolding, measure form; `unfold_apply`).
* If `μ` is finite and `G`-invariant, `unfold Γ μ` is left invariant and finite on compacts (`unfold_isMulLeftInvariant`,
  `unfold_finiteOnCompacts`), hence **a multiple of Haar measure** (`unfold_eq_smul_haar`).
* On a chart `g • W` (`W` a neighbourhood of `1` with `W⁻¹ W ∩ Γ = {1}`), it gives back `μ`:
  `unfold Γ μ (π⁻¹ A ∩ g • W) = μ (A ∩ π (g • W))` (`unfold_chart`).
* **Uniqueness** (`invariant_unique`): any two finite `G`-invariant measures on `G ⧸ Γ`, the second nonzero, are proportional:
  `μ₁ = c • μ₂` for some `c : ℝ≥0`.

No hypothesis beyond the type classes of the setting. Not here: the application to OpenAI's `A.Space = G ⧸ (rational points ·
split centre)`, whose centre is not discrete (see the report).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.Weil

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ]

/-! ## 1. Counting points of a coset -/

/-- The sum of the Dirac masses at the points `g γ` of a coset. -/
def orbitMeasure (g : G) : Measure G := Measure.sum fun γ : Γ => dirac (g * γ)

/-- The number of points of the coset `g Γ` in `E`. -/
def count (E : Set G) (g : G) : ℝ≥0∞ := ∑' γ : Γ, E.indicator 1 (g * γ)

lemma orbitMeasure_apply {E : Set G} (hE : MeasurableSet E) (g : G) :
    orbitMeasure Γ g E = count Γ E g := by
  simp only [orbitMeasure, count, Measure.sum_apply _ hE, dirac_apply' _ hE]

lemma count_mul (E : Set G) (g : G) (γ₀ : Γ) : count Γ E (g * γ₀) = count Γ E g := by
  have h := (Equiv.mulLeft γ₀).tsum_eq (fun γ : Γ => E.indicator (1 : G → ℝ≥0∞) (g * (γ : G)))
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, ← mul_assoc] at h
  exact h

lemma orbitMeasure_mul (g : G) (γ₀ : Γ) : orbitMeasure Γ (g * γ₀) = orbitMeasure Γ g :=
  Measure.ext fun E hE => by rw [orbitMeasure_apply _ hE, orbitMeasure_apply _ hE, count_mul]

lemma orbitMeasure_eq {a b : G} (h : QuotientGroup.leftRel Γ a b) :
    orbitMeasure Γ a = orbitMeasure Γ b := by
  have hb : b = a * ((⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 h⟩ : Γ) : G) := by simp
  rw [hb, orbitMeasure_mul]

/-- The counting measure of a coset, as a function on the quotient. -/
def orbitQ : G ⧸ Γ → Measure G :=
  Quotient.lift (s := QuotientGroup.leftRel Γ) (orbitMeasure Γ) fun _ _ h => orbitMeasure_eq Γ h

lemma orbitQ_mk (g : G) : orbitQ Γ (g : G ⧸ Γ) = orbitMeasure Γ g := rfl

lemma measurable_count {E : Set G} (hE : MeasurableSet E) : Measurable (count Γ E) :=
  Measurable.ennreal_tsum fun γ => (measurable_one.indicator hE).comp (measurable_mul_const _)

lemma measurable_orbitQ : Measurable (orbitQ Γ) :=
  Measure.measurable_of_measurable_coe _ fun E hE => by
    refine measurable_from_quotient.2 ?_
    have : (fun x => orbitQ Γ x E) ∘ Quotient.mk'' = count Γ E := by
      funext g; simp only [Function.comp]; exact orbitMeasure_apply Γ hE g
    rw [this]
    exact measurable_count Γ hE

/-! ## 2. The unfolding -/

/-- **Weil's unfolding** of a measure on `G ⧸ Γ`: `E ↦ ∫⁻ x, #(E ∩ x) ∂μ`. -/
def unfold (μ : Measure (G ⧸ Γ)) : Measure G := μ.bind (orbitQ Γ)

lemma unfold_apply (μ : Measure (G ⧸ Γ)) {E : Set G} (hE : MeasurableSet E) :
    unfold Γ μ E = ∫⁻ x, orbitQ Γ x E ∂μ :=
  Measure.bind_apply hE (measurable_orbitQ Γ).aemeasurable

lemma measurable_smul_quot (g : G) : Measurable fun x : G ⧸ Γ => g • x :=
  measurable_from_quotient.2 <| (measurable_quotient_mk'' (s := QuotientGroup.leftRel Γ)).comp
    (measurable_const_mul g)

lemma map_smul_quot (μ : Measure (G ⧸ Γ)) [SMulInvariantMeasure G (G ⧸ Γ) μ] (g : G) :
    μ.map (fun x : G ⧸ Γ => g • x) = μ :=
  Measure.ext fun A hA => by
    rw [Measure.map_apply (measurable_smul_quot Γ g) hA]
    exact measure_preimage_smul μ g A

lemma orbitQ_preimage_mul (g : G) (x : G ⧸ Γ) {E : Set G} (hE : MeasurableSet E) :
    orbitQ Γ x ((g * ·) ⁻¹' E) = orbitQ Γ (g • x) E := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    rw [MulAction.Quotient.smul_mk, orbitQ_mk, orbitQ_mk,
      orbitMeasure_apply _ (measurable_const_mul g hE), orbitMeasure_apply _ hE]
    refine tsum_congr fun γ => ?_
    simp only [smul_eq_mul, mul_assoc]
    rfl

instance unfold_isMulLeftInvariant (μ : Measure (G ⧸ Γ)) [SMulInvariantMeasure G (G ⧸ Γ) μ] :
    (unfold Γ μ).IsMulLeftInvariant where
  map_mul_left_eq_self g := Measure.ext fun E hE => by
    rw [Measure.map_apply (measurable_const_mul g) hE, unfold_apply _ _ hE,
      unfold_apply _ _ (measurable_const_mul g hE)]
    simp_rw [orbitQ_preimage_mul Γ g _ hE]
    conv_rhs => rw [← map_smul_quot Γ μ g]
    exact (lintegral_map (f := fun x => orbitQ Γ x E)
      ((Measure.measurable_coe hE).comp (measurable_orbitQ Γ)) (measurable_smul_quot Γ g)).symm

/-! ## 3. Finiteness on compacts (discreteness) -/

variable [T2Space G] [DiscreteTopology Γ]

lemma finite_inter_compact {L : Set G} (hL : IsCompact L) :
    (Subtype.val ⁻¹' L : Set Γ).Finite :=
  (Subgroup.isClosed_of_discrete (H := Γ)).isClosedEmbedding_subtypeVal.isCompact_preimage hL
    |>.finite_of_discrete

lemma count_le {K : Set G} (hK : IsCompact K) (g : G) :
    count Γ K g ≤ ∑' γ : Γ, (Subtype.val ⁻¹' (K⁻¹ * K) : Set Γ).indicator 1 γ := by
  by_cases h : ∃ γ₀ : Γ, g * γ₀ ∈ K
  · obtain ⟨γ₀, hγ₀⟩ := h
    rw [← count_mul Γ K g γ₀]
    refine ENNReal.tsum_le_tsum fun γ => ?_
    by_cases hγ : g * γ₀ * γ ∈ K
    · have hmem : (γ : G) ∈ K⁻¹ * K :=
        ⟨(g * γ₀)⁻¹, inv_mem_inv.2 hγ₀, g * γ₀ * γ, hγ, by group⟩
      rw [indicator_of_mem hγ, indicator_of_mem (show γ ∈ (Subtype.val ⁻¹' (K⁻¹ * K) : Set Γ) from hmem)]
      simp
    · rw [indicator_of_notMem hγ]; exact zero_le
  · push Not at h
    have : count Γ K g = 0 := by
      simp only [count]
      exact ENNReal.tsum_eq_zero.2 fun γ => indicator_of_notMem (h γ) _
    rw [this]; exact zero_le

lemma tsum_indicator_lt_top {T : Set Γ} (hT : T.Finite) : ∑' γ : Γ, T.indicator (1 : Γ → ℝ≥0∞) γ < ∞ := by
  have := hT.fintype
  rw [← tsum_subtype, tsum_fintype]
  simp

instance unfold_finiteOnCompacts (μ : Measure (G ⧸ Γ)) [IsFiniteMeasure μ] :
    IsFiniteMeasureOnCompacts (unfold Γ μ) where
  lt_top_of_isCompact {K} hK := by
    have _hK := hK
    rw [unfold_apply _ _ hK.measurableSet]
    set N := ∑' γ : Γ, (Subtype.val ⁻¹' (K⁻¹ * K) : Set Γ).indicator (1 : Γ → ℝ≥0∞) γ
    have hN : N < ∞ := tsum_indicator_lt_top Γ (finite_inter_compact Γ (hK.inv.mul hK))
    calc ∫⁻ x, orbitQ Γ x K ∂μ ≤ ∫⁻ _, N ∂μ := lintegral_mono fun x => by
          induction x using QuotientGroup.induction_on with
          | H g => rw [orbitQ_mk, orbitMeasure_apply _ hK.measurableSet]; exact count_le Γ hK g
      _ = N * μ univ := lintegral_const N
      _ < ∞ := ENNReal.mul_lt_top hN (measure_lt_top μ univ)

variable [LocallyCompactSpace G] [SecondCountableTopology G]

/-- **The unfolding of an invariant finite measure is a multiple of Haar measure.** -/
theorem unfold_eq_smul_haar (μ : Measure (G ⧸ Γ)) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G (G ⧸ Γ) μ] :
    unfold Γ μ = haarScalarFactor (unfold Γ μ) haar • haar :=
  isMulLeftInvariant_eq_smul (unfold Γ μ) haar

/-! ## 4. Charts and uniqueness -/

/-- A neighbourhood `W` of `1` that meets each coset at most once: `a⁻¹ b ∈ Γ` for `a, b ∈ W` forces `a⁻¹ b = 1`. -/
lemma exists_chart : ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧
    ∀ a ∈ W, ∀ b ∈ W, ∀ γ : Γ, a⁻¹ * b = γ → γ = 1 := by
  obtain ⟨U, hU, hU1⟩ : ∃ U : Set G, IsOpen U ∧ Subtype.val ⁻¹' U = ({1} : Set Γ) :=
    isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ))
  have h1U : (1 : G) ∈ U := by
    have : (1 : Γ) ∈ Subtype.val ⁻¹' U := by rw [hU1]; rfl
    exact this
  obtain ⟨V, hV, h1V, hVV⟩ := exists_open_nhds_one_split (hU.mem_nhds h1U)
  refine ⟨V ∩ V⁻¹, hV.inter hV.inv, Set.mem_inter h1V (by simpa using h1V), fun a ha b hb γ h => ?_⟩
  have : γ ∈ (Subtype.val ⁻¹' U : Set Γ) := by
    show (γ : G) ∈ U
    rw [← h]
    exact hVV _ (by simpa using ha.2) _ hb.1
  rw [hU1] at this
  exact this

variable {Γ}

lemma count_chart {W : Set G} (hW : ∀ a ∈ W, ∀ b ∈ W, ∀ γ : Γ, a⁻¹ * b = γ → γ = 1) (g : G)
    {E : Set G} (hE : E ⊆ g • W) (h : G) :
    count Γ E h = (QuotientGroup.mk '' E : Set (G ⧸ Γ)).indicator 1 (h : G ⧸ Γ) := by
  by_cases hx : (h : G ⧸ Γ) ∈ (QuotientGroup.mk '' E : Set (G ⧸ Γ))
  · obtain ⟨e, he, hee⟩ := hx
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Γ, h * γ₀ = e := by
      have := QuotientGroup.eq.1 hee.symm
      exact ⟨(⟨h⁻¹ * e, this⟩ : Γ), by simp⟩
    rw [indicator_of_mem (show (h : G ⧸ Γ) ∈ (QuotientGroup.mk '' E : Set (G ⧸ Γ)) from ⟨e, he, hee⟩),
      count, tsum_eq_single γ₀]
    · rw [hγ₀, indicator_of_mem he]; rfl
    · intro γ hγ
      refine indicator_of_notMem (fun hmem => hγ ?_) _
      obtain ⟨w₁, hw₁, h₁⟩ := hE (hγ₀ ▸ he)
      obtain ⟨w₂, hw₂, h₂⟩ := hE hmem
      have key := hW w₁ hw₁ w₂ hw₂ (γ₀⁻¹ * γ) (by
        simp only [smul_eq_mul] at h₁ h₂
        have : w₁⁻¹ * w₂ = (g * w₁)⁻¹ * (g * w₂) := by group
        rw [this, h₁, h₂]; simp [mul_assoc])
      rw [inv_mul_eq_one] at key
      exact key.symm
  · rw [indicator_of_notMem hx]
    refine ENNReal.tsum_eq_zero.2 fun γ => indicator_of_notMem (fun hmem => hx ⟨_, hmem, ?_⟩) _
    exact (QuotientGroup.eq.2 (by simp)).symm

variable (Γ)

/-- **Weil's unfolding on a chart.** -/
theorem unfold_chart (μ : Measure (G ⧸ Γ)) {W : Set G} (hWo : IsOpen W)
    (hW : ∀ a ∈ W, ∀ b ∈ W, ∀ γ : Γ, a⁻¹ * b = γ → γ = 1) (g : G) {A : Set (G ⧸ Γ)} (hA : MeasurableSet A) :
    unfold Γ μ (QuotientGroup.mk ⁻¹' A ∩ g • W) = μ (A ∩ QuotientGroup.mk '' (g • W)) := by
  have hgW : IsOpen (g • W) := hWo.smul g
  have hP : MeasurableSet (QuotientGroup.mk '' (g • W) : Set (G ⧸ Γ)) :=
    measurableSet_quotient.2 ((QuotientGroup.isOpenMap_coe _ hgW).preimage
      QuotientGroup.continuous_mk).measurableSet
  have hE : MeasurableSet (QuotientGroup.mk ⁻¹' A ∩ g • W) :=
    (measurableSet_quotient.1 hA).inter hgW.measurableSet
  rw [unfold_apply _ _ hE, ← lintegral_indicator_one (hA.inter hP)]
  refine lintegral_congr fun x => ?_
  induction x using QuotientGroup.induction_on with
  | H h =>
    rw [orbitQ_mk, orbitMeasure_apply _ hE, count_chart hW g inter_subset_right h]
    by_cases hh : (h : G ⧸ Γ) ∈ A
    · congr 1
      ext y
      constructor
      · rintro ⟨e, ⟨he1, he2⟩, rfl⟩; exact ⟨he1, e, he2, rfl⟩
      · rintro ⟨hy, e, he, rfl⟩; exact ⟨e, ⟨hy, he⟩, rfl⟩
    · rw [indicator_of_notMem (show (h : G ⧸ Γ) ∉
          (QuotientGroup.mk '' (QuotientGroup.mk ⁻¹' A ∩ g • W) : Set (G ⧸ Γ)) from
          fun ⟨e, ⟨he1, _⟩, hee⟩ => hh (hee ▸ he1)),
        indicator_of_notMem (show (h : G ⧸ Γ) ∉ A ∩ QuotientGroup.mk '' (g • W) from fun hm => hh hm.1)]

/-- The translates of a chart cover `G ⧸ Γ`, countably many suffice. -/
lemma exists_countable_cover {W : Set G} (hWo : IsOpen W) (h1 : (1 : G) ∈ W) :
    ∃ T : Set G, T.Countable ∧ ⋃ g ∈ T, (QuotientGroup.mk '' (g • W) : Set (G ⧸ Γ)) = univ := by
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun g : G => g • W)
    fun g => hWo.smul g
  refine ⟨T, hT, eq_univ_of_forall fun x => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H h =>
    have hh : h ∈ ⋃ g ∈ T, g • W := by
      rw [hTU]; exact mem_iUnion.2 ⟨h, Set.mem_smul_set.2 ⟨1, h1, by simp⟩⟩
    obtain ⟨g, hg, hgW⟩ := mem_iUnion₂.1 hh
    exact mem_iUnion₂.2 ⟨g, hg, h, hgW, rfl⟩

/-- **Uniqueness of invariant measures on `G ⧸ Γ`** for a countable discrete subgroup `Γ`, normal or not: two finite
`G`-invariant measures, the second nonzero, are proportional. -/
theorem invariant_unique (μ₁ μ₂ : Measure (G ⧸ Γ)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [SMulInvariantMeasure G (G ⧸ Γ) μ₁] [SMulInvariantMeasure G (G ⧸ Γ) μ₂] (h₂ : μ₂ ≠ 0) :
    ∃ c : ℝ≥0, μ₁ = c • μ₂ := by
  obtain ⟨W, hWo, h1W, hW⟩ := exists_chart Γ
  obtain ⟨T, hT, hcover⟩ := exists_countable_cover Γ hWo h1W
  set a₁ := haarScalarFactor (unfold Γ μ₁) haar
  set a₂ := haarScalarFactor (unfold Γ μ₂) haar
  have e₁ := unfold_eq_smul_haar Γ μ₁
  have e₂ := unfold_eq_smul_haar Γ μ₂
  have key : ∀ (i : ℕ) (_ : i = 0) (g : G) (A : Set (G ⧸ Γ)), MeasurableSet A →
      μ₁ (A ∩ QuotientGroup.mk '' (g • W)) = a₁ * haar (QuotientGroup.mk ⁻¹' A ∩ g • W) ∧
      μ₂ (A ∩ QuotientGroup.mk '' (g • W)) = a₂ * haar (QuotientGroup.mk ⁻¹' A ∩ g • W) :=
    fun _ _ g A hA => by
      rw [← unfold_chart Γ μ₁ hWo hW g hA, ← unfold_chart Γ μ₂ hWo hW g hA]
      constructor
      · conv_lhs => rw [e₁]
        rfl
      · conv_lhs => rw [e₂]
        rfl
  have ha₂ : a₂ ≠ 0 := by
    intro h0
    apply h₂
    refine measure_univ_eq_zero.1 ?_
    rw [← hcover]
    refine (measure_biUnion_null_iff hT).2 fun g _ => ?_
    have := (key 0 rfl g univ MeasurableSet.univ).2
    rw [univ_inter, h0] at this
    simpa using this
  refine ⟨a₁ / a₂, ?_⟩
  have hU : (⋃ g : T, (QuotientGroup.mk '' ((g : G) • W) : Set (G ⧸ Γ))) = univ := by
    rw [← hcover]; ext x; simp
  have : Countable T := hT.to_subtype
  rw [← Measure.restrict_univ (μ := μ₁), ← Measure.restrict_univ (μ := (a₁ / a₂) • μ₂), ← hU]
  refine Measure.restrict_iUnion_congr.2 fun g => Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.smul_apply,
    (key 0 rfl g A hA).1, (key 0 rfl g A hA).2, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.coe_mul, div_mul_cancel₀ _ ha₂]

end RH.CuspBridge.Weil

#print axioms RH.CuspBridge.Weil.unfold_eq_smul_haar
#print axioms RH.CuspBridge.Weil.unfold_chart
#print axioms RH.CuspBridge.Weil.invariant_unique
