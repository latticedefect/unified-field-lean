import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAbsolute
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPowers

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
  (P : Fin n → Pattern) (j : Fin n → Fin 4) {β p : ℝ} {L : ℕ} [NeZero L]
  (Z : Fin n → C(LatticeConfig 2 L × X × X, E → G))

private theorem integrate_cap {r : ℝ} (hr : 0 ≤ r) (hp : 0 < p)
    {F : LatticeConfig 2 L → ℝ} (hf : Continuous F) (hn : ∀ U, 0 ≤ F U)
    (hc : ∀ U, F U ≤ r^p) :
    Integrable (fun U => F U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (wilsonExpectation 2 L β F) ^ (1/p) ≤ r := by
  let w := fun U => Real.exp (-wilsonAction 2 L β U)
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi := integrable_config_of_continuous (hf.mul hw)
  have hz := wilsonPartitionFunction_pos 2 L β
  have hu : 0 ≤ wilsonExpectation 2 L β F :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (hn U) (Real.exp_pos _).le) hz.le
  have ht : wilsonExpectation 2 L β F ≤ r^p := by
    apply (div_le_iff₀ hz).mpr
    change (∫ U, F U * w U ∂(latticeHaar 2 L)) ≤ r^p * ∫ U, w U ∂(latticeHaar 2 L)
    rw [← integral_const_mul]
    exact integral_mono hi ((integrable_config_of_continuous hw).const_mul _)
      (fun U => mul_le_mul_of_nonneg_right (hc U) (Real.exp_pos _).le)
  refine ⟨hi, (Real.rpow_le_rpow hu ht (by positivity : 0 ≤ 1/p)).trans_eq ?_⟩
  rw [one_div, Real.rpow_rpow_inv hr hp.ne']

/-- Under the same Wilson measure for every step, the p-sum over all
mask paths contracts for every real p ≥ 1. -/
theorem wilson_paths (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p) :
    let F := pathMass μ P (depths P j) Z β (41/50) p
    Integrable (fun U => F U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (wilsonExpectation 2 L β F) ^ (1/p) ≤ ((2:ℝ)/5)^n := by
  intro F
  have hp0 := zero_lt_one.trans_le hp
  have hf : Continuous F :=
    continuous_finsetSum _ fun s _ =>
      (continuous_path μ P (depths P j) Z β (41/50) s).norm.rpow_const (fun _ => Or.inr hp0.le)
  exact integrate_cap (by positivity) hp0 hf
    (fun _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun U => sum_powers_le _ _ hp (fun _ _ => norm_nonneg _) (pathTotal_le μ P j Z hβ h U))

/-- Arbitrary continuous signed path weights of magnitude at most one.
The sum is formed at the operator level before taking the norm. -/
theorem wilson_coherent (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 0 < p)
    (w : (Fin n → Finset E) → C(LatticeConfig 2 L, ℝ))
    (hw : ∀ U, ∀ s ∈ choices P, |w s U| ≤ 1) :
    let F := fun U => ‖coherent μ P j Z β (41/50) w U‖ ^ p
    Integrable (fun U => F U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (wilsonExpectation 2 L β F) ^ (1/p) ≤ ((2:ℝ)/5)^n := by
  intro F
  have hf : Continuous F :=
    (continuous_coherent μ P j Z β (41/50) w).norm.rpow_const (fun _ => Or.inr hp.le)
  exact integrate_cap (by positivity) hp hf
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun U => Real.rpow_le_rpow (norm_nonneg _) (coherent_le μ P j Z hβ h w U (hw U)) hp.le)

end R35.Cross
