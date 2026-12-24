import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BLLoss
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCResidual

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
open R35.Twist.Binary

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- The actual unnormalized law on replacement fields. Observables and
events must be evaluated after pinning, including the full density. -/
def rowLaw (β : ℝ) (S : Finset (Link L)) (x : Ω) : Measure Ω :=
  Measure.withDensity H fun z => ENNReal.ofReal (pin S x (mass β) z)

instance rowLaw_finite (β : ℝ) (S : Finset (Link L)) (x : Ω) :
    IsFiniteMeasure (rowLaw β S x) :=
  isFiniteMeasure_withDensity_ofReal (cInt H (pin S x (mass β)).continuous).2

theorem rowLaw_integral (β : ℝ) (S : Finset (Link L)) (x : Ω) (U : C(Ω,ℝ)) :
    (∫ z, pin S x U z ∂rowLaw β S x) = total β S x U := by
  unfold rowLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (pin S x (mass β)).continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change _ = ∫ z, U (splice S x z) * mass β (splice S x z) ∂H
  apply integral_congr_ae
  filter_upwards with z
  change (ENNReal.ofReal (mass β (splice S x z))).toReal * U (splice S x z) =
    U (splice S x z) * mass β (splice S x z)
  rw [ENNReal.toReal_ofReal (show 0 ≤ mass β (splice S x z) from (Real.exp_pos _).le), mul_comm]

/-- Exact energy decrement from binary classification errors under the
same exterior, coupling and Wilson law. -/
theorem rowLaw_loss (β : ℝ) (S : Finset (Link L)) (x : Ω) (U V : C(Ω,ℝ))
    (hz : conditionalMean β S U x = 0) (hc : total β S x (U*V) = total β S x (V*V))
    {δ t r : ℝ} (hcut : Cuts (rowLaw β S x) (pin S x U) (pin S x V) δ)
    (ht : 0 ≤ t) (ht' : t < 1) (hr : 0 ≤ r) (hprice : r*(1-t^2) ≤ t*(δ-t)) :
    r * total β S x (U*U) ≤ total β S x (U*U) - total β S x (V*V) := by
  have hzero : ∫ z, pin S x U z ∂rowLaw β S x = 0 := by
    rw [rowLaw_integral,total_eq,hz,zero_mul]
  have hl := cuts_loss _ (pin S x U).continuous (pin S x V).continuous hzero
    hcut ht ht' hr hprice
  simp only [sq] at hl
  change r * (∫ z, pin S x (U*U) z ∂rowLaw β S x) ≤
    ∫ z, pin S x ((U-V)*(U-V)) z ∂rowLaw β S x at hl
  have he : (U - V)*(U - V) = U*U - V*V - (U*V - V*V) - (U*V - V*V) := by ring
  rw [rowLaw_integral,rowLaw_integral,he,map_sub,map_sub,map_sub,map_sub,hc,
    sub_self,sub_zero,sub_zero] at hl
  exact hl

/-- Just the two rows. Both tests may be required to be centered and
quiet, as are the conditional predictors produced by a bad rim interaction. -/
def RowCuts (β : ℝ) (S B : Finset (Link L)) (x : Ω) (s t : ZMod L) (δ : ℝ) : Prop :=
  ∀ U V : C(Ω,ℝ), Supports (spatialRow s) U → Quiet B U → conditionalMean β S U x = 0 →
    Supports (spatialRow t) V → Quiet B V → conditionalMean β S V x = 0 →
    Cuts (rowLaw β S x) (pin S x U) (pin S x V) δ


namespace Binary
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Only endpoint densities enter, regardless of how a move is composed. -/
def crossing (H₀ : Measure α) (w : α → ℝ≥0∞) (A : Set α) (g : α → α) : ℝ :=
  (H₀.withDensity (fun z => min (w z) (w (g z)))).real (A ∩ g ⁻¹' Aᶜ)

/-- Each crossing charges a mistaken endpoint. The move can depend on
the classifier and need only preserve its binary answer. -/
theorem crossing_le (H₀ : Measure α) (w : α → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure (H₀.withDensity w)] {A B : Set α} (ha : MeasurableSet A)
    (hb : MeasurableSet B) {g : α → α} (hg : MeasurePreserving g H₀ H₀)
    (fixB : ∀ z, g z ∈ B ↔ z ∈ B) :
    crossing H₀ w A g ≤ errorMass (H₀.withDensity w) A B := by
  let ν := H₀.withDensity (fun z => min (w z) (w (g z)))
  let μ := H₀.withDensity w
  have h₀ : ν ≤ μ := withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
  have h₁ : ν ≤ H₀.withDensity (fun z => w (g z)) :=
    withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
  have hpre : ν (g ⁻¹' (B \ A)) ≤ μ (B \ A) := by
    refine (h₁ _).trans_eq ?_
    unfold μ
    rw [withDensity_apply _ ((hb.diff ha).preimage hg.measurable), withDensity_apply _ (hb.diff ha)]
    exact hg.setLIntegral_comp_preimage (hb.diff ha) hw
  have hs : A ∩ g ⁻¹' Aᶜ ⊆ (A \ B) ∪ g ⁻¹' (B \ A) := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inr ⟨(fixB z).mpr h,hz.2⟩
    · exact Or.inl ⟨hz.1,h⟩
  have hd : Disjoint (A \ B) (B \ A) := Set.disjoint_left.mpr fun _ h k => h.2 k.1
  have he : (A ∪ B) \ (A ∩ B) = (A \ B) ∪ (B \ A) := by ext; simp; tauto
  unfold crossing errorMass
  rw [he]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [measure_union hd (hb.diff ha)]
  exact (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add (h₀ _) hpre))

/-- A failed classification test always has strictly positive minority
mass and bounds every compatible crossing at once. -/
theorem failed_upper (H₀ : Measure α) (w : α → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure (H₀.withDensity w)] {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    {δ : ℝ} (h : ¬ Upper (H₀.withDensity w) u v δ) :
    ∃ a b : ℝ, let A := {z | a < u z}
               let B := {z | b < v z}
               let μ := H₀.withDensity w
               0 < μ.real A ∧ 2 * μ.real A ≤ μ.real Set.univ ∧
               errorMass μ A B < δ * μ.real A ∧
               ∀ g : α → α, MeasurePreserving g H₀ H₀ →
                 (∀ z, g z ∈ B ↔ z ∈ B) → crossing H₀ w A g < δ * μ.real A := by
  unfold Upper at h
  push Not at h
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨a,b,?_,ha,hb,fun g hg hf => ?_⟩
  · by_contra! hz
    rw [le_antisymm hz measureReal_nonneg, mul_zero] at hb
    exact (not_lt_of_ge (show 0 ≤ errorMass _ _ _ from measureReal_nonneg)) hb
  · exact lt_of_le_of_lt (crossing_le H₀ w hw (measurableSet_lt measurable_const hu)
      (measurableSet_lt measurable_const hv) hg hf) hb

end Binary

end R35.Twist
