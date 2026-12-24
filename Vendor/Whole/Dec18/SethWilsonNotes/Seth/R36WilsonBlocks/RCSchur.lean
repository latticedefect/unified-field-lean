import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cross R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

private theorem schur_compare (d : Fin 4) (β : ℝ) (F G J K : C(Ω, ℝ))
    (h : ∀ x, F x * G x ≤ J x * K x) :
    ⟪physical d β F, physical d β G⟫ ≤ ⟪physical d β J, physical d β K⟫ := by
  have hi (U V : C(Ω, ℝ)) :
      Integrable (fun x => U x * V x * Real.exp (-wilsonAction 2 L β x)) (latticeHaar 2 L) :=
    ((U.continuous.mul V.continuous).mul (mass β).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [physical_entry, physical_entry, wilsonExpectation, wilsonExpectation]
  apply div_le_div_of_nonneg_right _ (wilsonPartitionFunction_pos 2 L β).le
  exact integral_mono (hi F G) (hi J K) fun x =>
    mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le

private theorem schur_square (u m p r c l : ℝ) (hp : 0 < c+l-p) (hr : (c+l-p)*r = l) :
    u * (p*u - (c+l)*u - (-2*l)*m) ≤ m*m*(l*r) := by
  refine le_of_mul_le_mul_left ?_ hp
  calc
    _ ≤ m*m*(l*l) := by linear_combination sq_nonneg ((c+l-p)*u - l*m)
    _ = m*m*(l*((c+l-p)*r)) := by rw [hr]
    _ = _ := by ring

/-- A conditional bound on the reciprocal weight controls multiplication
by P, with the cost of fluctuations charged to the A update. -/
theorem schur_energy (d : Fin 4) (β : ℝ) (A : Finset (Link L)) (U P R : C(Ω, ℝ))
    {c l : ℝ} (hl : 0 ≤ l) (hp : ∀ x, 0 < c+l-P x)
    (hr : ∀ x, (c+l-P x) * R x = l) (hm : ∀ x, conditionalMean β A R x ≤ 1) :
    ⟪physical d β U, physical d β (P*U)⟫ ≤ c * ‖physical d β U‖ ^ 2 +
      l * ‖physical d β (U - conditionalMean β A U)‖ ^ 2 := by
  let M := conditionalMean β A U
  have hs : Supports Aᶜ M := mean_outside β A U
  have hs₂ : Supports Aᶜ (M*M) :=
    fun x y h => congrArg₂ (fun a b : ℝ => a*b) (hs x y h) (hs x y h)
  have hR : ⟪physical d β (M*M), physical d β R⟫ ≤ ‖physical d β M‖ ^ 2 := by
    rw [mean_pair d β A _ R hs₂, ← real_inner_self_eq_norm_sq]
    apply schur_compare
    intro x
    rw [ContinuousMap.mul_apply]
    exact mul_le_of_le_one_right (mul_self_nonneg _) (hm x)
  have hsm (a : ℝ) (F : C(Ω, ℝ)) : physical d β (a • F) = a • physical d β F := by
    unfold physical state
    rw [← map_smul]
    apply congrArg (embed (latticeHaar 2 L))
    ext x
    simp [amplitude, orient, mul_left_comm]
  have he := schur_compare d β U (P*U - (c+l) • U - (-2*l) • M) (M*M) (l • R)
    (fun x => schur_square (U x) (M x) (P x) (R x) c l (hp x) (hr x))
  simp only [physical_sub, hsm, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at he
  rw [physical_sub, norm_sub_sq_real]
  unfold M at he hR
  linear_combination he + mul_le_mul_of_nonneg_left hR hl

end R35.Block
