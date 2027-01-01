import Vendor.Whole.Jan01.QuarkFirst.Steps
import Mathlib.Analysis.Complex.MeanValue

/-!
# A class function multiplies each colour by a number

**`conv_Fn`**: for a continuous class function `c` on `SU(3)`, `∫ c(h) Fn p q (h g) dh = L c p q · Fn p q g`. The diagonal turn `(s, 1, s⁻¹)` leaves the average alone
and makes the integrand a polynomial in `s`; its mean over the circle is its value at `0`, where only the corner entries are left.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.QuarkFirst

open MeasureTheory StatementsV3 RH.TransferOperator
open scoped ComplexConjugate Matrix Real

/-- The diagonal turn. -/
def dt (s : ℂ) (hs : s * conj s = 1) : Su := ⟨Matrix.diagonal ![s, 1, conj s], by
  have hs' : conj s * s = 1 := by rw [mul_comm]; exact hs
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp [hs, hs']
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [hs]⟩

/-- The integrand as a polynomial in `s`. -/
def Ph (p q : ℕ) (g h : Su) (s : ℂ) : ℂ :=
  (en h 0 0 * en g 0 0 + s * (en h 0 1 * en g 1 0) + s ^ 2 * (en h 0 2 * en g 2 0)) ^ p *
    (conj (en h 2 2) * conj (en g 2 2) + s * (conj (en h 2 1) * conj (en g 1 2)) + s ^ 2 * (conj (en h 2 0) * conj (en g 0 2))) ^ q

theorem Fn_turned (p q : ℕ) (g h : Su) {s : ℂ} (hs : s * conj s = 1) : Fn p q (dt s hs * h * (dt s hs)⁻¹ * g) = Ph p q g h s := by
  have e : ∀ i j, en (dt s hs * h * (dt s hs)⁻¹ * g) i j = ∑ k, (![s, 1, conj s] i * en h i k * conj (![s, 1, conj s] k)) * en g k j := fun i j => by
    rw [en_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    show ((Matrix.diagonal ![s, 1, conj s] * (h : Matrix (Fin 3) (Fin 3) ℂ)) * star (Matrix.diagonal ![s, 1, conj s])) i k = _
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have h1 : en (dt s hs * h * (dt s hs)⁻¹ * g) 0 0 = en h 0 0 * en g 0 0 + s * (en h 0 1 * en g 1 0) + s ^ 2 * (en h 0 2 * en g 2 0) := by
    rw [e, Fin.sum_univ_three]; simp; linear_combination (en h 0 0 * en g 0 0) * hs
  have h2 : conj (en (dt s hs * h * (dt s hs)⁻¹ * g) 2 2) =
      conj (en h 2 2) * conj (en g 2 2) + s * (conj (en h 2 1) * conj (en g 1 2)) + s ^ 2 * (conj (en h 2 0) * conj (en g 0 2)) := by
    rw [e, Fin.sum_univ_three]; simp; linear_combination (conj (en h 2 2) * conj (en g 2 2)) * hs
  rw [Fn_eq, h1, h2]; rfl

theorem continuous_Ph (p q : ℕ) (g : Su) : Continuous fun x : Su × ℂ => Ph p q g x.1 x.2 := by
  have a : ∀ i j, Continuous fun x : Su × ℂ => en x.1 i j := fun i j => (continuous_en i j).comp continuous_fst
  have b : ∀ i j, Continuous fun x : Su × ℂ => conj (en x.1 i j) := fun i j => Complex.continuous_conj.comp (a i j)
  have s : Continuous fun x : Su × ℂ => x.2 := continuous_snd
  unfold Ph
  exact ((((a 0 0).mul continuous_const).add (s.mul ((a 0 1).mul continuous_const))).add ((s.pow 2).mul ((a 0 2).mul continuous_const))).pow p |>.mul
    (((((b 2 2).mul continuous_const).add (s.mul ((b 2 1).mul continuous_const))).add ((s.pow 2).mul ((b 2 0).mul continuous_const))).pow q)

theorem circle_Ph (p q : ℕ) (g h : Su) : ∫ θ in (0 : ℝ)..2 * π, Ph p q g h (circleMap 0 1 θ) = 2 * π * Ph p q g h 0 := by
  have hd : Differentiable ℂ (Ph p q g h) := by unfold Ph; fun_prop
  have h1 : Real.circleAverage (Ph p q g h) 0 1 = Ph p q g h 0 := hd.diffContOnCl.circleAverage
  unfold Real.circleAverage at h1
  rw [← h1, Complex.real_smul]
  push_cast
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

attribute [irreducible] Ph

/-- The two integrals change places. -/
theorem swap_circle {F : ℝ × Su → ℂ} (hF : Continuous F) :
    ∫ θ in (0 : ℝ)..2 * π, ∫ h, F (θ, h) ∂sunHaar 3 = ∫ h, (∫ θ in (0 : ℝ)..2 * π, F (θ, h)) ∂sunHaar 3 := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hint : Integrable F ((volume.restrict (Set.Ioc 0 (2 * π))).prod (sunHaar 3)) := by
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod (isCompact_univ (X := Su))).exists_bound_of_continuousOn hF.continuousOn
    refine Integrable.of_bound hF.aestronglyMeasurable B ?_
    have h2 : ∀ᵐ x ∂((volume.restrict (Set.Ioc 0 (2 * π))).prod (sunHaar 3)), x ∈ Set.Ioc 0 (2 * π) ×ˢ (Set.univ : Set Su) := by
      have e : (volume.restrict (Set.Ioc 0 (2 * π))).prod (sunHaar 3) = (volume.prod (sunHaar 3)).restrict (Set.Ioc 0 (2 * π) ×ˢ (Set.univ : Set Su)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [e]
      exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
    filter_upwards [h2] with x hx
    exact hB x ⟨Set.Ioc_subset_Icc_self hx.1, Set.mem_univ _⟩
  rw [intervalIntegral.integral_of_le hpi]
  refine (integral_integral_swap (f := fun θ h => F (θ, h)) hint).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun h => (intervalIntegral.integral_of_le hpi).symm)

theorem circle_unit (θ : ℝ) : circleMap 0 1 θ * conj (circleMap 0 1 θ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp

/-- The turn leaves the average alone. -/
theorem turned_average {c : Su → ℂ} (hc : Cl c) (p q : ℕ) (g : Su) (θ : ℝ) :
    ∫ h, c h * Ph p q g h (circleMap 0 1 θ) ∂sunHaar 3 = ∫ h, c h * Fn p q (h * g) ∂sunHaar 3 := by
  rw [← integral_conj_eq (dt _ (circle_unit θ)) fun h => c h * Fn p q (h * g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  show c h * Ph p q g h (circleMap 0 1 θ) = c (dt _ (circle_unit θ) * h * (dt _ (circle_unit θ))⁻¹) * Fn p q (dt _ (circle_unit θ) * h * (dt _ (circle_unit θ))⁻¹ * g)
  rw [hc.cls, Fn_turned]

theorem continuous_turned (p q : ℕ) (g : Su) : Continuous fun x : ℝ × Su => Ph p q g x.2 (circleMap 0 1 x.1) := by
  have c0 : Continuous fun x : ℝ × Su => circleMap 0 1 x.1 := (continuous_circleMap 0 1).comp continuous_fst
  have c1 : Continuous fun x : ℝ × Su => ((x.2, circleMap 0 1 x.1) : Su × ℂ) := continuous_snd.prodMk c0
  exact Continuous.comp (g := fun x : Su × ℂ => Ph p q g x.1 x.2) (f := fun x : ℝ × Su => ((x.2, circleMap 0 1 x.1) : Su × ℂ)) (continuous_Ph p q g) c1

theorem Ph_zero (p q : ℕ) (g h : Su) : Ph p q g h 0 = Fn p q h * Fn p q g := by
  rw [Fn_eq, Fn_eq]
  unfold Ph; simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_pow]; ring

/-- **A class function multiplies each colour by a number.** -/
theorem conv_Fn {c : Su → ℂ} (hc : Cl c) (p q : ℕ) (g : Su) : ∫ h, c h * Fn p q (h * g) ∂sunHaar 3 = L c p q * Fn p q g := by
  have c2 : Continuous fun x : ℝ × Su => c x.2 := hc.cont.comp continuous_snd
  have hcont : Continuous fun x : ℝ × Su => c x.2 * Ph p q g x.2 (circleMap 0 1 x.1) := c2.mul (continuous_turned p q g)
  have h3 := swap_circle hcont
  simp only [turned_average hc p q g] at h3
  have e1 : ∀ h : Su, ∫ θ in (0 : ℝ)..2 * π, c h * Ph p q g h (circleMap 0 1 θ) = (2 * π * Fn p q g) * (c h * Fn p q h) := fun h => by
    rw [intervalIntegral.integral_const_mul, circle_Ph, Ph_zero]; ring
  simp only [e1] at h3
  rw [intervalIntegral.integral_const, sub_zero, integral_const_mul, Complex.real_smul] at h3
  have h5 : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  refine mul_left_cancel₀ h5 (h3.trans ?_)
  unfold L; push_cast; ring

end RH.QuarkFirst
