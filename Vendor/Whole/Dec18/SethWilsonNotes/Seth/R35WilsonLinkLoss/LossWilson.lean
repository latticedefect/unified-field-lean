import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossNormalized

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)

namespace R35.Loss

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- Apply a pointwise comparison of reweighted link integrals to the
full periodic Wilson measure. -/
private theorem compare (β : ℝ) (x : LatticeSite L) (ρ : Fin 4) (a b : ℝ)
    {X Y : Ω → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (h : ∀ U, a * (∫ g, X (updateLink U x ρ g) *
        Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) ∂sunHaar 2) ≤
      b * (∫ g, Y (updateLink U x ρ g) *
        Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) ∂sunHaar 2)) :
    a * E β X ≤ b * E β Y := by
  let f (U : Ω) := a * (X U * Real.exp (-wilsonAction 2 L β U))
  let k (U : Ω) := b * (Y U * Real.exp (-wilsonAction 2 L β U))
  have hw := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hf : Continuous f := continuous_const.mul (hx.mul hw)
  have hk : Continuous k := continuous_const.mul (hy.mul hw)
  have hs : Continuous (fun U => k U - f U) := hk.sub hf
  have h0 : 0 ≤ ∫ U, k U - f U ∂latticeHaar 2 L := by
    rw [integral_linkUpdate _ (integrable_config_of_continuous hs) x ρ]
    refine integral_nonneg fun U => ?_
    have hc : Continuous (fun g : SUN 2 => linkUpdate U x ρ g) :=
      continuous_const.update x (continuous_const.update ρ continuous_id)
    have hi : Integrable (fun g => k (linkUpdate U x ρ g)) (sunHaar 2) :=
      integrable_sunHaar (hk.comp hc)
    have hj : Integrable (fun g => f (linkUpdate U x ρ g)) (sunHaar 2) :=
      integrable_sunHaar (hf.comp hc)
    rw [integral_sub hi hj]
    unfold k f
    rw [integral_const_mul, integral_const_mul]
    exact sub_nonneg.mpr (h U)
  rw [integral_sub (integrable_config_of_continuous hk)
    (integrable_config_of_continuous hf)] at h0
  unfold k f at h0
  rw [integral_const_mul, integral_const_mul] at h0
  unfold wilsonExpectation
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sub_nonneg.mp h0) (wilsonPartitionFunction_pos 2 L β).le

/-- The amplitude and direction may depend on the exterior. Only the
actual functions F and P must be continuous. No global choice of frames
or restriction on the sign of the predictor is needed. -/
theorem wilson_linear_loss (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4)
    {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hF : ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ g : SUN 2,
      F (updateLink U x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    let κ := 6 * |β|
    3 * E β (fun U => F U ^ 2) ≤
      (1 + κ) * (3 + 2 * κ) * E β (fun U => (F U - P U) ^ 2) := by
  intro κ
  refine compare β x ρ _ _ (hf.pow 2) ((hf.sub hp).pow 2) ?_
  intro U
  obtain ⟨a,V,he⟩ := hF U
  simp only [he, hP]
  exact (one_link_linear hL β a (P U) U x ρ V).2

theorem wilson_unit_loss (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4)
    {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hF : ∀ U : Ω, ∃ V : SUN 2, ∀ g : SUN 2, F (updateLink U x ρ g) = halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    let κ := 6 * |β|
    3 / ((4 + κ) * (3 + 2 * κ)) ≤ E β (fun U => (F U - P U) ^ 2) := by
  intro κ
  have hk : 0 ≤ κ := mul_nonneg (by norm_num) (abs_nonneg _)
  rw [div_le_iff₀ (by positivity), mul_comm _ ((4 + κ) * (3 + 2 * κ))]
  have hc : Continuous (fun _ : Ω => (1 : ℝ)) := continuous_const
  have h : 3 * E β (fun _ => 1) ≤
      (4 + κ) * (3 + 2 * κ) * E β (fun U => (F U - P U) ^ 2) := by
    refine compare β x ρ _ _ hc ((hf.sub hp).pow 2) ?_
    intro U
    obtain ⟨V,he⟩ := hF U
    simp only [he, hP, one_mul]
    simpa only [one_pow, mul_one, one_mul] using (one_link_linear hL β 1 (P U) U x ρ V).1
  simpa only [wilsonExpectation_const, mul_one] using h

end R35.Loss
