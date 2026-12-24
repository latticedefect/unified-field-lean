import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
noncomputable section
namespace R35.Twist.Binary

variable {α : Type*} [MeasurableSpace α]

/-- Exact mismatch between two events, including ties on the same side. -/
def errorMass (μ : Measure α) (A B : Set α) := μ.real ((A ∪ B) \ (A ∩ B))

/-- The bound is relative to the smaller prior class. We test the positive
label only when it occupies at most half the space. -/
def Upper (μ : Measure α) (u v : α → ℝ) (δ : ℝ) : Prop :=
  ∀ a b : ℝ, 2 * μ.real {z | a < u z} ≤ μ.real Set.univ →
    δ * μ.real {z | a < u z} ≤ errorMass μ {z | a < u z} {z | b < v z}

def Cuts (μ : Measure α) (u v : α → ℝ) (δ : ℝ) : Prop :=
  Upper μ u v δ ∧ Upper μ (fun z => -u z) (fun z => -v z) δ

theorem tailInt {μ : Measure α} {f : α → ℝ} (hi : Integrable f μ) (hn : ∀ z, 0 ≤ f z) :
    IntegrableOn (fun t : ℝ => μ.real {z | t < f z}) (Set.Ioi 0) := by
  have hm : Antitone (fun t : ℝ => μ {z | t < f z}) :=
    fun _ _ h => measure_mono (fun _ hz => lt_of_le_of_lt h hz)
  refine integrable_toReal_of_lintegral_ne_top hm.measurable.aemeasurable ?_
  rw [← lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hn) hi.aemeasurable]
  exact hi.lintegral_lt_top.ne

variable [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]

theorem cInt (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (h : Continuous f) :
    Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrating the exact disagreement of nested thresholds. No assumption
about atoms in the distribution of either observable. -/
theorem sweep (μ : Measure α) [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ z, 0 ≤ f z) (hp : ∀ z, 0 ≤ g z)
    (δ : ℝ) (hcut : ∀ t : ℝ, 0 < t →
      δ * μ.real {z | t < f z} ≤ errorMass μ {z | t < f z} {z | t < g z}) :
    δ * (∫ z, f z ∂μ) ≤ ∫ z, |f z - g z| ∂μ := by
  have hi := cInt μ hf
  have hi₁ := cInt μ (hf.max hg)
  have hi₂ := cInt μ (hf.min hg)
  have h₁ (z : α) : 0 ≤ max (f z) (g z) := (hn z).trans (le_max_left _ _)
  have h₂ (z : α) : 0 ≤ min (f z) (g z) := le_min (hn z) (hp z)
  have he : (fun z => |f z - g z|) =
      (fun z => max (f z) (g z) - min (f z) (g z)) := by
    funext z
    rcases le_total (f z) (g z) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [he, integral_sub hi₁ hi₂, hi.integral_eq_integral_meas_lt (Eventually.of_forall hn),
    hi₁.integral_eq_integral_meas_lt (Eventually.of_forall h₁),
    hi₂.integral_eq_integral_meas_lt (Eventually.of_forall h₂), ← integral_const_mul,
    ← integral_sub (tailInt hi₁ h₁) (tailInt hi₂ h₂)]
  refine integral_mono_ae ((tailInt hi hn).const_mul δ)
    ((tailInt hi₁ h₁).sub (tailInt hi₂ h₂)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  have h := hcut t ht
  have mf : MeasurableSet {z | t < f z} := measurableSet_lt measurable_const hf.measurable
  have mg : MeasurableSet {z | t < g z} := measurableSet_lt measurable_const hg.measurable
  have he₁ : {z | t < max (f z) (g z)} = {z | t < f z} ∪ {z | t < g z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_max_iff]
  have he₂ : {z | t < min (f z) (g z)} = {z | t < f z} ∩ {z | t < g z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, lt_min_iff]
  unfold errorMass at h
  rw [measureReal_sdiff (Set.inter_subset_left.trans Set.subset_union_left) (mf.inter mg)] at h
  change δ * μ.real {z | t < f z} ≤
    μ.real {z | t < max (f z) (g z)} - μ.real {z | t < min (f z) (g z)}
  rwa [he₁, he₂]

end R35.Twist.Binary
