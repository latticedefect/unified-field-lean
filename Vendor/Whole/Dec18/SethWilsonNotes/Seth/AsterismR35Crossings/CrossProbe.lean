import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCoarse

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {Ω : Type} [TopologicalSpace Ω]

/-- A single continuous joint map places every external coordinate,
including the two boundaries. The same placement is used across all masks. -/
def slice (β α : ℝ) (P : Pattern) (S : Finset E) (Z : C(Ω × X × Y, E → G)) :
    C(Ω, C(X × Y, ℝ)) :=
  (⟨fun u => kernel β α P S (Z u), (continuous_kernel β α P S).comp Z.continuous⟩ :
    C(Ω × X × Y, ℝ)).curry

def T (β α : ℝ) (P : Pattern) (S : Finset E) (Z : C(Ω × X × Y, E → G))
    (U : Ω) := operator μ ν (slice β α P S Z U)

theorem T_ae (β α : ℝ) (P : Pattern) (S : Finset E) (Z : C(Ω × X × Y, E → G))
    (U : Ω) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, T μ ν β α P S Z U f x = ∫ y, kernel β α P S (Z (U,x,y)) * f y ∂ν :=
  operator_ae μ ν (slice β α P S Z U) f

theorem T_continuous (β α : ℝ) (P : Pattern) (S : Finset E) (Z : C(Ω × X × Y, E → G)) :
    Continuous (T μ ν β α P S Z) :=
  (operator μ ν).continuous.comp (slice β α P S Z).continuous

/-- The pth power of the combined norm, with one factor 1/√2 per selected edge. -/
def mass (β α p : ℝ) (P : Pattern) (Z : C(Ω × X × Y, E → G)) (U : Ω) : ℝ :=
  ∑ S ∈ P.masks, (fac S.card * ‖T μ ν β α P S Z U‖) ^ p

theorem fac_nonneg (n : ℕ) : 0 ≤ fac n := by unfold fac; positivity

variable {β α p : ℝ} {P : Pattern} {S : Finset E} {b : ℕ → ℝ}

theorem T_le (Z : C(Ω × X × Y, E → G)) (h : Bounded β α P b)
    (hS : S ∈ P.masks) (U : Ω) : ‖T μ ν β α P S Z U‖ ≤ b S.card := by
  have hn := (abs_nonneg _).trans (h S hS 1)
  exact (act_le μ ν (slice β α P S Z U)).trans
    ((ContinuousMap.norm_le _ hn).mpr fun v => h S hS (Z (U,v)))

theorem continuous_mass (β α : ℝ) (P : Pattern) (Z : C(Ω × X × Y, E → G)) (hp : 0 ≤ p) :
    Continuous (mass μ ν β α p P Z) :=
  continuous_finsetSum _ fun S _ =>
    (continuous_const.mul (T_continuous μ ν β α P S Z).norm).rpow_const (fun _ => Or.inr hp)

theorem mass_nonneg (β α p : ℝ) (P : Pattern) (Z : C(Ω × X × Y, E → G)) (U : Ω) :
    0 ≤ mass μ ν β α p P Z U :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg (fac_nonneg _) (norm_nonneg _)) _

theorem mass_le (Z : C(Ω × X × Y, E → G)) (hp : 0 ≤ p) (h : Bounded β α P b) (U : Ω) :
    mass μ ν β α p P Z U ≤ budget P p b := by
  refine Finset.sum_le_sum fun S hS => Real.rpow_le_rpow
    (mul_nonneg (fac_nonneg _) (norm_nonneg _)) ?_ hp
  exact mul_le_mul_of_nonneg_left (T_le μ ν Z h hS U) (fac_nonneg _)

end R35.Cross
