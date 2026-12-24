import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Levy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The invariant measure on pairs of endpoints

`pm = da db/(b − a)²` on pairs `(a, b)` of real numbers, the endpoints of an oriented geodesic of the half-plane. It is
invariant under `(a, b) ↦ (a + c, b + c)`, `(−a, −b)` and `(1/a, 1/b)`.

On the path: Liouville measure of the billiard is `pm` times the arc length, and the two-sided extension of the epoch map
acts on pairs by these maps.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- A measurable map that preserves all integrals of nonnegative functions preserves the measure. -/
theorem mp_of_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : Measurable f) (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, F (f x) ∂μ = ∫⁻ y, F y ∂ν) :
    MeasurePreserving f μ ν := by
  refine ⟨hf, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hf hS, ← lintegral_indicator_one hS, ← h _ (measurable_one.indicator hS),
    ← lintegral_indicator_one (hf hS)]
  rfl

theorem lwd {α : Type*} [MeasurableSpace α] {μ : Measure α} {ρ F : α → ℝ≥0∞} (hρ : Measurable ρ)
    (hF : Measurable F) : ∫⁻ x, F x ∂μ.withDensity ρ = ∫⁻ x, ρ x * F x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul _ hρ hF

/-- If `f` preserves `μ` and the density `ρ` is `f`-invariant almost everywhere, `f` preserves `ρ μ`. -/
theorem mp_withDensity {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} (hf : MeasurePreserving f μ μ)
    {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) (h : ∀ᵐ x ∂μ, ρ (f x) = ρ x) :
    MeasurePreserving f (μ.withDensity ρ) (μ.withDensity ρ) := by
  refine mp_of_lintegral hf.measurable fun F hF => ?_
  have e := hf.lintegral_comp (hρ.mul hF)
  simp only [Pi.mul_apply] at e
  rw [lwd hρ (F := fun x => F (f x)) (hF.comp hf.measurable), lwd hρ hF, ← e]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The substitution `t = 1/a`: `∫ g = ∫ a⁻² g(1/a) da`. -/
theorem lintegral_inv_sub (g : ℝ → ℝ≥0∞) : ∫⁻ t, g t = ∫⁻ a : ℝ, ENNReal.ofReal ((a ^ 2)⁻¹) * g a⁻¹ := by
  have hd : ∀ x ∈ ({0}ᶜ : Set ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(x ^ 2)⁻¹) {0}ᶜ x :=
    fun x hx => (hasDerivAt_inv hx).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_singleton (0 : ℝ)).compl hd
    inv_injective.injOn g
  have him : (fun x : ℝ => x⁻¹) '' {0}ᶜ = {0}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact inv_ne_zero hx
    · intro hy; exact ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩
  have hr : (volume : Measure ℝ).restrict {0}ᶜ = volume := Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume 0)
  rw [him, hr] at h
  rw [h]
  refine lintegral_congr fun a => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]

/-- Null sets pull back to null sets under `x ↦ 1/x`. -/
theorem qmp_inv : Measure.QuasiMeasurePreserving (fun x : ℝ => x⁻¹) volume volume := by
  refine ⟨measurable_inv, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply measurable_inv hS]
  have h := lintegral_inv_sub (S.indicator 1)
  rw [lintegral_indicator_one hS, h0] at h
  have hm : Measurable fun a : ℝ => ENNReal.ofReal ((a ^ 2)⁻¹) * S.indicator (1 : ℝ → ℝ≥0∞) a⁻¹ :=
    (by fun_prop : Measurable fun a : ℝ => ENNReal.ofReal ((a ^ 2)⁻¹)).mul
      ((measurable_one.indicator hS).comp measurable_inv)
  have h2 := (lintegral_eq_zero_iff hm).1 h.symm
  have h3 : ∀ᵐ a : ℝ, a ∉ (fun x : ℝ => x⁻¹) ⁻¹' S := by
    filter_upwards [h2, Measure.ae_ne volume (0 : ℝ)] with a ha h0 hmem
    have : (0 : ℝ) < (a ^ 2)⁻¹ := by positivity
    simp only [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero, not_le.2 this, false_or] at ha
    rw [indicator_of_mem (show a⁻¹ ∈ S from hmem)] at ha
    exact one_ne_zero ha
  rw [ae_iff] at h3
  simp only [not_not] at h3
  exact h3

/-- The density `1/(b − a)²`. -/
def pd (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (z.2 - z.1) ^ 2)

theorem measurable_pd : Measurable pd := by unfold pd; fun_prop

/-- **The invariant measure `da db/(b − a)²` on pairs of endpoints.** -/
def pm : Measure (ℝ × ℝ) := volume.withDensity pd

instance : SFinite pm := by unfold pm; infer_instance

theorem pm_ac : pm ≪ volume := withDensity_absolutelyContinuous _ _

/-- Almost every pair has irrational entries. -/
theorem ae_irr2 : ∀ᵐ z : ℝ × ℝ, Irrational z.1 ∧ Irrational z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_irrational).and (Measure.quasiMeasurePreserving_snd.ae ae_irrational)

/-- Almost every pair has distinct entries. -/
theorem ae_ne2 : ∀ᵐ z : ℝ × ℝ, z.1 ≠ z.2 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  exact (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun a => by
    filter_upwards [Measure.ae_ne volume a] with b hb using hb.symm)

theorem volume_ac_pm : volume ≪ pm := by
  refine withDensity_absolutelyContinuous' measurable_pd.aemeasurable ?_
  filter_upwards [ae_ne2] with z hz
  have : 0 < (z.2 - z.1) ^ 2 := by
    have := sub_ne_zero.2 hz.symm
    positivity
  exact (ENNReal.ofReal_pos.2 (one_div_pos.2 this)).ne'

/-- `pm` is invariant under a common translation. -/
theorem pm_add (c : ℝ) : MeasurePreserving (fun z : ℝ × ℝ => (z.1 + c, z.2 + c)) pm pm := by
  refine mp_withDensity ?_ measurable_pd (ae_of_all _ fun z => ?_)
  · exact measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (c, c)
  · simp [pd]

/-- `pm` is invariant under a common change of sign. -/
theorem pm_neg : MeasurePreserving (fun z : ℝ × ℝ => (-z.1, -z.2)) pm pm := by
  refine mp_withDensity ?_ measurable_pd (ae_of_all _ fun z => ?_)
  · exact Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  · simp only [pd]
    congr 2
    ring

/-- `pm` is invariant under a common inversion. -/
theorem pm_inv : MeasurePreserving (fun z : ℝ × ℝ => (z.1⁻¹, z.2⁻¹)) pm pm := by
  refine mp_of_lintegral (by fun_prop) fun F hF => ?_
  have hG : Measurable fun z => pd z * F z := measurable_pd.mul hF
  have hH : Measurable fun z : ℝ × ℝ => pd z * F (z.1⁻¹, z.2⁻¹) := measurable_pd.mul (hF.comp (by fun_prop))
  rw [pm, lwd measurable_pd hF,
    lwd measurable_pd (F := fun z : ℝ × ℝ => F (z.1⁻¹, z.2⁻¹)) (hF.comp (by fun_prop))]
  rw [Measure.volume_eq_prod, lintegral_prod _ hH.aemeasurable, lintegral_prod _ hG.aemeasurable,
    lintegral_inv_sub fun a => ∫⁻ b, pd (a, b) * F (a, b)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with a ha
  rw [lintegral_inv_sub fun b => pd (a⁻¹, b) * F (a⁻¹, b), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume a] with b hb hab
  simp only [pd]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h1 : b - a ≠ 0 := sub_ne_zero.2 hab
  have h2 : b⁻¹ - a⁻¹ = -(b - a) / (a * b) := by field_simp; ring
  rw [h2]
  field_simp

end RH.GravityLaw.GaussErgodic
