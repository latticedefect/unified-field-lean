import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeLaw
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAction

set_option autoImplicit false
set_option maxHeartbeats 220000

open MeasureTheory StatementsV3 R35.Cross
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "μ" => latticeHaar 2 L

abbrev Space (L : ℕ) [NeZero L] := Lp ℝ 2 (latticeHaar 2 L)

def amplitude (β : ℝ) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun U => Real.sqrt (Real.exp (-wilsonAction 2 L β U) / wilsonPartitionFunction 2 L β) * F U,
    (((Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg).div_const _).sqrt).mul
      F.continuous⟩

/-- The square root of the normalized Wilson density realizes the physical
weighted norm in the fixed product-Haar L² space. -/
def state (β : ℝ) (F : C(Ω, ℝ)) : Space L := embed μ (amplitude β F)

theorem state_ae (β : ℝ) (F : C(Ω, ℝ)) :
    ∀ᵐ U ∂μ, state β F U = amplitude β F U :=
  (amplitude β F).coeFn_toLp (p := 2) (𝕜 := ℝ) μ

private theorem amplitude_mul (β : ℝ) (F J : C(Ω, ℝ)) (U : Ω) :
    amplitude β F U * amplitude β J U =
      F U * J U * Real.exp (-wilsonAction 2 L β U) / wilsonPartitionFunction 2 L β := by
  have hp := wilsonPartitionFunction_pos 2 L β
  simp only [amplitude, ContinuousMap.coe_mk]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (div_nonneg (Real.exp_pos _).le hp.le)]
  ring

theorem state_inner (β : ℝ) (F J : C(Ω, ℝ)) :
    ⟪state β F, state β J⟫ = wilsonExpectation 2 L β (fun U => F U * J U) := by
  rw [L2.inner_def, wilsonExpectation, ← integral_div]
  apply integral_congr_ae
  filter_upwards [state_ae β F, state_ae β J] with U hF hJ
  rw [hF, hJ, Real.inner_apply, amplitude_mul]

theorem state_norm (β : ℝ) (F : C(Ω, ℝ)) :
    ‖state β F‖ = Real.sqrt (wilsonExpectation 2 L β (fun U => F U ^ 2)) := by
  simp only [sq, ← state_inner]
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem mul_ae (a : C(Ω, ℝ)) (f : Space L) :
    ∀ᵐ U ∂μ, ‖a U * f U‖ ≤ ‖a‖ * ‖f U‖ := by
  refine ae_of_all _ fun U => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm U) (norm_nonneg _)

private theorem mul_mem (a : C(Ω, ℝ)) (f : Space L) :
    MemLp (fun U => a U * f U) 2 μ :=
  (Lp.memLp f).of_le_mul (a.continuous.aestronglyMeasurable.mul
    (Lp.memLp f).aestronglyMeasurable) (mul_ae a f)

private def times (a : C(Ω, ℝ)) (f : Space L) : Space L :=
  (mul_mem a f).toLp _

private theorem times_ae (a : C(Ω, ℝ)) (f : Space L) :
    ∀ᵐ U ∂μ, times a f U = a U * f U :=
  (mul_mem a f).coeFn_toLp

private theorem times_le (a : C(Ω, ℝ)) (f : Space L) : ‖times a f‖ ≤ ‖a‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [times_ae a f, mul_ae a f] with U h h'
  rwa [h]

/-- Action on the full L² space, including vectors without chosen
continuous representatives. -/
def multiplier (a : C(Ω, ℝ)) : Space L →L[ℝ] Space L :=
  LinearMap.mkContinuous ({
    toFun := times a
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [times_ae a (f + g), times_ae a f, times_ae a g,
        Lp.coeFn_add f g, Lp.coeFn_add (times a f) (times a g)] with U h hf hg h₁ h₂
      simp only [h, h₁, h₂, Pi.add_apply, hf, hg, mul_add]
    map_smul' := by
      intro c f
      change times a (c • f) = c • times a f
      apply Lp.ext
      filter_upwards [times_ae a (c • f), times_ae a f, Lp.coeFn_smul c f,
        Lp.coeFn_smul c (times a f)] with U h hf h₁ h₂
      simp only [h, h₁, h₂, Pi.smul_apply, hf, smul_eq_mul, mul_left_comm]
  } : Space L →ₗ[ℝ] Space L) ‖a‖ (times_le a)

theorem multiplier_le (a : C(Ω, ℝ)) : ‖multiplier a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (times_le a)

theorem multiplier_ae (a : C(Ω, ℝ)) (f : Space L) :
    ∀ᵐ U ∂μ, multiplier a f U = a U * f U := times_ae a f

theorem multiplier_entry (β : ℝ) (a F J : C(Ω, ℝ)) :
    ⟪state β F, multiplier a (state β J)⟫ =
      wilsonExpectation 2 L β (fun U => F U * J U * a U) := by
  rw [L2.inner_def, wilsonExpectation, ← integral_div]
  apply integral_congr_ae
  filter_upwards [state_ae β F, state_ae β J, multiplier_ae a (state β J)] with U hF hJ h
  rw [hF, h, hJ, Real.inner_apply, mul_left_comm, amplitude_mul]
  ring

end R35.Spokes
