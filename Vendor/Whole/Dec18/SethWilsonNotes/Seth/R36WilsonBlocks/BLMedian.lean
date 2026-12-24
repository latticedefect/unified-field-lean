import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BLCuts

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
noncomputable section
namespace R35.Twist.Binary

variable {α : Type*} [MeasurableSpace α]

variable [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]

/-- Strict cuts away from a median are small. Nothing about the mass of
the middle level is required. -/
theorem centre (μ : Measure α) [IsFiniteMeasure μ] {u : α → ℝ} (hu : Continuous u) :
    ∃ m : ℝ, (∀ a > m, 2 * μ.real {z | a < u z} ≤ μ.real Set.univ) ∧
      ∀ a > -m, 2 * μ.real {z | a < -u z} ≤ μ.real Set.univ := by
  by_cases hμ : 0 < μ.real Set.univ
  · let S := {a : ℝ | μ.real Set.univ < 2 * μ.real {z | a < u z}}
    obtain ⟨l,hl⟩ := (isCompact_range hu).bddBelow
    obtain ⟨r,hr⟩ := (isCompact_range hu).bddAbove
    have hne : S.Nonempty := by
      refine ⟨l-1,?_⟩
      have he : {z | l-1 < u z} = Set.univ := by
        exact Set.eq_univ_of_forall fun z =>
          lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (hl (Set.mem_range_self z))
      change μ.real Set.univ < 2 * μ.real {z | l-1 < u z}
      rw [he]
      linarith
    have hb : BddAbove S := by
      refine ⟨r,fun a ha => ?_⟩
      by_contra! h
      have he : {z | a < u z} = ∅ := by
        ext z
        exact iff_of_false (not_lt.mpr ((hr (Set.mem_range_self z)).trans h.le)) id
      change μ.real Set.univ < 2 * μ.real {z | a < u z} at ha
      rw [he,measureReal_empty] at ha
      linarith
    refine ⟨sSup S, fun a ha => le_of_not_gt fun hh => ha.not_ge (le_csSup hb hh), ?_⟩
    intro a ha
    obtain ⟨b,hb',hlb⟩ := exists_lt_of_lt_csSup hne (show -a < sSup S by linarith)
    change μ.real Set.univ < 2 * μ.real {z | b < u z} at hb'
    have hs : {z | a < -u z} ⊆ {z | b < u z}ᶜ := by
      intro z hz
      change a < -u z at hz
      change ¬b < u z
      linarith
    have ht := measureReal_mono (μ := μ) hs
    rw [measureReal_compl (measurableSet_lt measurable_const hu.measurable)] at ht
    linarith
  · have h (s : Set α) : 2 * μ.real s ≤ μ.real Set.univ := by
      linarith [measureReal_mono (μ := μ) (Set.subset_univ s)]
    exact ⟨0, fun _ _ => h _, fun _ _ => h _⟩

def wing (m x : ℝ) := (max (x-m) 0)^2

theorem wing_level {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (m x : ℝ) :
    s < a * wing m x ↔ m + Real.sqrt (s/a) < x := by
  rw [← div_lt_iff₀' ha, wing, ← Real.sqrt_lt (div_pos hs ha).le (le_max_right _ _),
    lt_max_iff, or_iff_left (not_lt.mpr (Real.sqrt_nonneg _))]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem wing_sweep (μ : Measure α) [IsFiniteMeasure μ] {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) {δ m q : ℝ}
    (hc : Upper μ u v δ) (hm : ∀ a > m, 2 * μ.real {z | a < u z} ≤ μ.real Set.univ)
    (hq : 0 < q) :
    δ * (∫ z, wing m (u z) ∂μ) ≤ ∫ z, |wing m (u z) - q * wing m (v z)| ∂μ := by
  refine sweep μ (f := fun z => wing m (u z)) (g := fun z => q * wing m (v z))
    (by unfold wing; fun_prop) (by unfold wing; fun_prop) (fun _ => sq_nonneg _)
    (fun _ => mul_nonneg hq.le (sq_nonneg _)) δ ?_
  intro s hs
  have ha : {z | s < wing m (u z)} = {z | m + Real.sqrt s < u z} := by
    ext z
    simpa only [one_mul, div_one, Set.mem_ofPred_eq] using wing_level zero_lt_one hs m (u z)
  have hb : {z | s < q * wing m (v z)} = {z | m + Real.sqrt (s/q) < v z} := by
    ext z
    exact wing_level hq hs m (v z)
  rw [ha,hb]
  exact hc _ _ (hm _ (lt_add_of_pos_right _ (Real.sqrt_pos.mpr hs)))

end R35.Twist.Binary
