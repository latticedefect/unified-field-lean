import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPathWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJointTransfer

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

private theorem ordered_prod_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (A : Fin n → Y →L[ℝ] Y) :
    ‖(List.ofFn A).prod‖ ≤ ∏ i, ‖A i‖ := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact le_rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (ih (fun i => A i.succ)) (norm_nonneg _))

variable {X Ω : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [TopologicalSpace Ω]
  {n : ℕ} (P : Fin n → Pattern) (j : Fin n → Fin 4)
  (Z : Fin n → C(Ω × X × X, E → G))

def pathTotal (β α : ℝ) (U : Ω) : ℝ :=
  ∑ s ∈ choices P, ‖path μ P (depths P j) Z β α s U‖

/-- The sum over all paths of the operator norms, before any signs or
cancellations between paths. The stepwise majorant factors exactly. -/
theorem pathTotal_le {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (U : Ω) :
    pathTotal μ P j Z β (41/50) U ≤ ((2:ℝ)/5)^n := by
  let A := fun (i : Fin n) (S : Finset E) =>
    (fac S.card / dst (depths P j i)) • T μ μ β (41/50) (P i) S (Z i) U
  calc
    _ ≤ ∑ s ∈ choices P, ∏ i, ‖A i (s i)‖ :=
      Finset.sum_le_sum fun s _ => ordered_prod_le (fun i => A i (s i))
    _ = ∏ i, ∑ S ∈ (P i).masks, ‖A i S‖ :=
      (Finset.prod_univ_sum (fun i => (P i).masks) (fun i S => ‖A i S‖)).symm
    _ ≤ ∏ _ : Fin n, (2:ℝ)/5 := by
      apply Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      intro i _
      exact normalized_sum_le μ μ (P i) (Z i) hβ h (d := depths P j i)
        (profile (P i).m (j i)).2.2.1 U
    _ = _ := by simp [div_pow]

/-- One coefficient per entire mask path. The coefficients need not factor
across steps and may continuously depend on the shared configuration. -/
def coherent (β α : ℝ) (w : (Fin n → Finset E) → C(Ω, ℝ)) (U : Ω) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ s ∈ choices P, w s U • path μ P (depths P j) Z β α s U

theorem coherent_le {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (w : (Fin n → Finset E) → C(Ω, ℝ)) (U : Ω) (hw : ∀ s ∈ choices P, |w s U| ≤ 1) :
    ‖coherent μ P j Z β (41/50) w U‖ ≤ ((2:ℝ)/5)^n :=
  (signed_le _ _ (w := fun s => w s U) hw).trans (pathTotal_le μ P j Z hβ h U)

theorem continuous_coherent (β α : ℝ) (w : (Fin n → Finset E) → C(Ω, ℝ)) :
    Continuous (coherent μ P j Z β α w) :=
  continuous_finsetSum _ fun s _ =>
    (w s).continuous.smul (continuous_path μ P (depths P j) Z β α s)

end R35.Cross
