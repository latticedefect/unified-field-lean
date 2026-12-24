import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCovariance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAction

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Cut

variable {L n : ℕ} [NeZero L]

local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

private def pairState (β : ℝ) (f : Pair L → ℝ) (hf : Continuous f) : C(Pair L, ℝ) :=
  ⟨fun p => Real.sqrt (Real.exp (exponent β p) / (2 * wilsonPartitionFunction 2 L β ^ 2)) * f p,
    (((Real.continuous_exp.comp (continuous_exponent β)).div_const _).sqrt).mul hf⟩

private def vector (β : ℝ) (f : Pair L → ℝ) (hf : Continuous f) : Lp ℝ 2 (pairHaar L) :=
  Cross.embed (pairHaar L) (pairState β f hf)

private theorem vector_inner (β : ℝ) {f g : Pair L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ⟪vector β f hf, vector β g hg⟫ = average β (fun p => f p * g p) := by
  rw [L2.inner_def, average, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [(pairState β f hf).coeFn_toLp (p := 2) (𝕜 := ℝ) (pairHaar L),
    (pairState β g hg).coeFn_toLp (p := 2) (𝕜 := ℝ) (pairHaar L)] with p h₁ h₂
  change vector β f hf p = pairState β f hf p at h₁
  change vector β g hg p = pairState β g hg p at h₂
  rw [h₁, h₂, Real.inner_apply]
  simp only [pairState, ContinuousMap.coe_mk]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  ring

private theorem vector_norm (β : ℝ) {f : Pair L → ℝ} (hf : Continuous f) :
    ‖vector β f hf‖ = Real.sqrt (average β (fun p => f p ^ 2)) := by
  simp only [sq, ← vector_inner β hf hf]
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem average_cs (β : ℝ) {f g : Pair L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |average β (fun p => f p * g p)| ≤
      Real.sqrt (average β (fun p => f p ^ 2)) * Real.sqrt (average β (fun p => g p ^ 2)) := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (vector β f hf) (vector β g hg)
  rwa [vector_inner, vector_norm, vector_norm, Real.norm_eq_abs] at h

theorem retained_nonneg (β : ℝ) (A : Fin n → Finset (Link L)) (F : Ω → ℝ) :
    0 ≤ retained β A F := by
  unfold retained average
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (by positivity)

/-- The retained factor is measured in the true two-copy Wilson law
against the squared difference of the chosen mark. -/
theorem weighted_centered (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hF : ∀ i, Supports (A i) F) (hJ : ∀ i, Supports (A i)ᶜ J)
    (hzF : E β F = 0) (hzJ : E β J = 0) :
    |E β (fun U => F U * J U)| ≤ Real.sqrt (retained β A F) *
      Real.sqrt (E β (fun U => J U ^ 2)) := by
  have he := signed_product β A hd hf hj hF hJ
  rw [hzF, zero_mul, sub_zero] at he
  rw [he, ← diff_square β hj hzJ]
  exact average_cs β (f := fun p => product β A p * diff F p)
    ((continuous_product β A).mul (diff_cont hf)) (diff_cont hj)

end R35.Cut
