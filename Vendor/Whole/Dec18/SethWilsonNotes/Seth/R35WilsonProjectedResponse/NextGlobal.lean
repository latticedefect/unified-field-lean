import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextCollar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossSigned

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Next

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- Apply a pointwise comparison of reweighted link integrals to the
full periodic Wilson measure. -/
private theorem collar_compare (β : ℝ) (x : LatticeSite L) (ρ : Fin 4) (a b : ℝ)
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

/-- A continuous direction and signed amplitude can depend on all links
except the one carrying the outer prediction error. -/
theorem wilson_projected_loss (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) (i : Fin 3) {a P : Ω → ℝ} {V : Ω → SUN 2}
    (ha : Continuous a) (hp : Continuous P) (hv : Continuous V)
    (he : ∀ (U : Ω) (g : SUN 2),
      let W := updateLink U x (otherDir ρ i) g
      a W = a U ∧ P W = P U ∧ V W = V U) :
    9 * β^2 * Real.exp (-12 * |β|) * E β (fun U => a U ^ 2) ≤
      4 * (factor β)^2 * E β (fun U => (a U * physicalMean β U x ρ (V U) - P U)^2) := by
  refine collar_compare β x (otherDir ρ i) _ _ (ha.pow 2)
    (((ha.mul (physicalMean_continuous_dir hL β x ρ hv)).sub hp).pow 2) ?_
  intro U
  simp only [fun g => (he U g).1, fun g => (he U g).2.1, fun g => (he U g).2.2]
  rw [integral_const_mul, ← mul_assoc]
  exact collar_scaled hL β (a U) (P U) U x ρ i (V U)

/-- Conditional expectation using the full Wilson weight at the original link. -/
def project (β : ℝ) (x : LatticeSite L) (ρ : Fin 4) (F : Ω → ℝ) (U : Ω) : ℝ :=
  let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
  (∫ g, F (updateLink U x ρ g) * w g ∂sunHaar 2) / mass w

theorem project_continuous (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) {F : Ω → ℝ} (hf : Continuous F) :
    Continuous (project β x ρ F) := by
  let w := fun (U : Ω) (g : SUN 2) => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
  let f := fun (U : Ω) (g : SUN 2) => F (updateLink U x ρ g) * w U g
  have hu : Continuous (fun p : Ω × SUN 2 => updateLink p.1 x ρ p.2) :=
    continuous_fst.update x (((continuous_apply x).comp continuous_fst).update ρ continuous_snd)
  have hw : Continuous (Function.uncurry w) :=
    Real.continuous_exp.comp ((wilsonAction_continuous 2 L β).comp hu).neg
  have he : Continuous (Function.uncurry f) := (hf.comp hu).mul hw
  have hZ : Continuous (fun U => ∫ g, w U g ∂sunHaar 2) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := sunHaar 2) hw isCompact_univ)
  have hM : Continuous (fun U => ∫ g, f U g ∂sunHaar 2) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := sunHaar 2) he isCompact_univ)
  exact hM.div hZ fun U => (R35.Loss.normalizer_pos hL β U x ρ).ne'

theorem project_linear (β : ℝ) (U : Ω) (x : LatticeSite L) (ρ : Fin 4)
    {F : Ω → ℝ} {a : ℝ} {V : SUN 2}
    (h : ∀ g : SUN 2, F (updateLink U x ρ g) = a * halfReTr (g * V)) :
    project β x ρ F U = a * physicalMean β U x ρ V := by
  simp only [project, h, mul_assoc, integral_const_mul, physicalMean, mean, moment,
    mul_div_assoc]

/-- No global choice of direction or amplitude is required. Each exterior
admits a single linear presentation valid for every value of both links. -/
theorem wilson_projected_ratio (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) (i : Fin 3) {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hF : ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ h g : SUN 2,
      F (updateLink (updateLink U x (otherDir ρ i) h) x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (h : SUN 2), P (updateLink U x (otherDir ρ i) h) = P U) :
    9 * β^2 * Real.exp (-12 * |β|) * E β (fun U => F U ^ 2) ≤
      4 * (factor β)^2 * E β (fun U => (project β x ρ F U - P U)^2) := by
  refine collar_compare β x (otherDir ρ i) _ _ (hf.pow 2)
    (((project_continuous hL β x ρ hf).sub hp).pow 2) ?_
  intro U
  obtain ⟨a,V,he⟩ := hF U
  let σ := otherDir ρ i
  let W := fun h => updateLink U x σ h
  let w := fun h => Real.exp (-wilsonAction 2 L β (W h))
  have hc : Continuous W := continuous_const.update x (continuous_const.update σ continuous_id)
  have hw : Continuous w := Real.continuous_exp.comp ((wilsonAction_continuous 2 L β).comp hc).neg
  have hA (h : SUN 2) : F (W h) ^ 2 ≤ a^2 := by
    have hu : updateLink (W h) x ρ (W h x ρ) = W h := by simp [updateLink, linkUpdate]
    have hb := he h (W h x ρ)
    change F (updateLink (W h) x ρ (W h x ρ)) = _ at hb
    rw [hu] at hb
    rw [hb, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [one_pow] using sq_le_sq.mpr (show |halfReTr (W h x ρ * V)| ≤ |(1 : ℝ)| by
        rw [abs_one]; exact abs_halfReTr_le _))
  have hi : Integrable (fun h => F (W h) ^ 2 * w h) (sunHaar 2) :=
    integrable_sunHaar (((hf.comp hc).pow 2).mul hw)
  have hm := integral_mono hi ((integrable_sunHaar hw).const_mul (a^2))
    (fun h => mul_le_mul_of_nonneg_right (hA h) (Real.exp_pos _).le)
  rw [integral_const_mul] at hm
  have hb (h : SUN 2) : project β x ρ F (updateLink U x (otherDir ρ i) h) =
      a * physicalMean β (updateLink U x (otherDir ρ i) h) x ρ V :=
    project_linear β _ x ρ (he h)
  simp only [hb, hP]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [← mul_assoc]
  exact collar_scaled hL β a (P U) U x ρ i V

/-- The loss estimate applies to the entire signed sum before squaring. -/
theorem wilson_projected_signed {ι : Type*} (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) (i : Fin 3) (s : Finset ι) (w : ι → ℝ) (F : ι → Ω → ℝ) {P : Ω → ℝ}
    (hf : ∀ j ∈ s, Continuous (F j)) (hp : Continuous P)
    (hF : ∀ j ∈ s, ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ h g : SUN 2,
      F j (updateLink (updateLink U x (otherDir ρ i) h) x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (h : SUN 2), P (updateLink U x (otherDir ρ i) h) = P U) :
    let S := fun U => ∑ j ∈ s, w j * F j U
    9 * β^2 * Real.exp (-12 * |β|) * E β (fun U => S U ^ 2) ≤
      4 * (factor β)^2 * E β (fun U => (project β x ρ S U - P U)^2) := by
  classical
  intro S
  have hc : Continuous S :=
    continuous_finsetSum _ fun j hj => continuous_const.mul (hf j hj)
  refine wilson_projected_ratio hL β x ρ i hc hp ?_ hP
  intro U
  have hrep (j : ι) : ∃ (a : ℝ) (V : SUN 2), ∀ h g : SUN 2, j ∈ s →
      F j (updateLink (updateLink U x (otherDir ρ i) h) x ρ g) = a * halfReTr (g * V) := by
    by_cases hj : j ∈ s
    · obtain ⟨b,W,r⟩ := hF j hj U
      exact ⟨b,W,fun h g _ => r h g⟩
    exact ⟨0,1,fun _ _ r => (hj r).elim⟩
  choose a W hw using hrep
  obtain ⟨r,V,_,hr⟩ := R35.Loss.signed_trace s (fun j => w j * a j) W
  refine ⟨r,V,fun h g => ?_⟩
  rw [← hr]
  exact Finset.sum_congr rfl fun j hj => by rw [hw j h g hj, mul_assoc]

end R35.Next
