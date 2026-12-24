import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextGlobal

/-! The two prediction errors add in the original Wilson law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling YMIRBasin.ConcreteLink

namespace R35.Next

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

theorem project_update (β : ℝ) (x : LatticeSite L) (ρ : Fin 4) (F : Ω → ℝ)
    (U : Ω) (g : SUN 2) : project β x ρ F (updateLink U x ρ g) = project β x ρ F U := by
  have he (h : SUN 2) : updateLink (updateLink U x ρ g) x ρ h = updateLink U x ρ h := by
    simp [updateLink, linkUpdate, Function.update_idem]
  simp only [project, he]

/-- The predictor must be independent of the original link. No centering is required. -/
theorem project_split (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4)
    {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    E β (fun U => (F U - P U)^2) =
      E β (fun U => (F U - project β x ρ F U)^2) +
      E β (fun U => (project β x ρ F U - P U)^2) := by
  let m := project β x ρ F
  let w := fun U : Ω => Real.exp (-wilsonAction 2 L β U)
  let X := fun U => (F U - P U)^2 * w U
  let Y := fun U => (F U - m U)^2 * w U
  let Z := fun U => (m U - P U)^2 * w U
  let K := fun U => X U - (Y U + Z U)
  have hm : Continuous m := project_continuous hL β x ρ hf
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hx : Continuous X := ((hf.sub hp).pow 2).mul hw
  have hy : Continuous Y := ((hf.sub hm).pow 2).mul hw
  have hz : Continuous Z := ((hm.sub hp).pow 2).mul hw
  have hk : Continuous K := hx.sub (hy.add hz)
  have h0 : (∫ U, K U ∂latticeHaar 2 L) = 0 := by
    rw [integral_linkUpdate K (integrable_config_of_continuous hk) x ρ]
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun U => ?_
    let u := updateLink U x ρ
    have hu : Continuous u := continuous_const.update x (continuous_const.update ρ continuous_id)
    have hmU (g : SUN 2) : m (u g) = m U := project_update β x ρ F U g
    have he (g : SUN 2) : K (linkUpdate U x ρ g) =
        (2 * (m U - P U)) * (F (u g) * w (u g) - m U * w (u g)) := by
      change (F (u g) - P (u g))^2 * w (u g) -
        ((F (u g) - m (u g))^2 * w (u g) + (m (u g) - P (u g))^2 * w (u g)) = _
      rw [hmU, show P (u g) = P U from hP U g]
      ring
    have hi : Integrable (fun g => F (u g) * w (u g)) (sunHaar 2) :=
      integrable_sunHaar ((hf.comp hu).mul (hw.comp hu))
    have hj : Integrable (fun g => w (u g)) (sunHaar 2) := integrable_sunHaar (hw.comp hu)
    have hm' : m U * (∫ g, w (u g) ∂sunHaar 2) = ∫ g, F (u g) * w (u g) ∂sunHaar 2 :=
      div_mul_cancel₀ _ (R35.Loss.normalizer_pos hL β U x ρ).ne'
    simp_rw [he]
    rw [integral_const_mul, integral_sub hi (hj.const_mul (m U)), integral_const_mul,
      hm', sub_self, mul_zero]
    rfl
  have ha : Integrable (fun U => Y U + Z U) (latticeHaar 2 L) :=
    integrable_config_of_continuous (hy.add hz)
  unfold K at h0
  rw [integral_sub (integrable_config_of_continuous hx) ha,
    integral_add (integrable_config_of_continuous hy) (integrable_config_of_continuous hz)] at h0
  unfold wilsonExpectation
  rw [← add_div]
  exact congrArg (· / wilsonPartitionFunction 2 L β) (sub_eq_zero.mp h0)

end R35.Next
