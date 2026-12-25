import Vendor.Whole.Dec25.SpectralWeight.CoefInfluence
import Vendor.Whole.Dec24.HeckeCoupling.MatchedGap
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMoment
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCharacters

/-!
# Wilson's weight on `SU(2)`: the influence of a plaquette from the second and fourth moments, and the gap for `β ≤ 1/8`

* `tilt_l2`: two tilts `σ e^{h}`, `σ e^{-h}`, `|h| ≤ B`, move a mean by at most `d cosh(2B) √(∫ h² σ/∫ σ)`.
* `moment_le`: under a tilt by at most six plaquettes at coupling `β`, `∫ x² ≤ (1/4 + (9/4) β² cosh 6β)`, `x = ½ tr`.
* **`wilson_infl`**: the influence of Wilson's plaquette is at most `β cosh(2β) √(1/4 + (9/4) β² cosh 6β)`, about `β/2`, where the
  floor of the weight gives `tanh β` (`infl_floor`).
* **`uniformGap_two_eighth`**: `UniformGap 2 β` for `0 ≤ β ≤ 1/8`.

Used by name: `R35.Cross.Patch.trace_sq` (`∫ x² = 1/4`), `R35.chiK_fourth_low` (`∫ χ₁⁴ = 2`), `negOne`, `coe_negOne_mul`, `plaq_two`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)
open YMIRBasin.ConcreteHaar (negOne coe_negOne_mul)

theorem abs_sinh_le {y C : ℝ} (h : |y| ≤ C) : |Real.sinh y| ≤ |y| * Real.cosh C := by
  have hC : 0 ≤ C := (abs_nonneg y).trans h
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.sinh) (s := Set.Icc (-C) C) (C := Real.cosh C)
    (x := 0) (y := y) (fun x _ => Real.differentiable_sinh x) (fun x hx => by
      rw [Real.deriv_sinh, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x), Real.cosh_le_cosh, abs_of_nonneg hC]
      exact abs_le.2 hx) (convex_Icc _ _) ⟨by linarith, hC⟩ (abs_le.1 h)
  rw [Real.sinh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at h1
  exact h1

section tilt

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- `∬ (f x - f y)² σσ ≤ 2 (∫ f² σ)(∫ σ)`, with equality up to the square of the mean. -/
theorem double_sq {σ f : X → ℝ} (hσ : Continuous σ) (hf : Continuous f) :
    ∫ q : X × X, (f q.1 - f q.2) ^ 2 * (σ q.1 * σ q.2) ∂(μ.prod μ) =
      2 * ((∫ x, f x ^ 2 * σ x ∂μ) * ∫ x, σ x ∂μ) - 2 * (∫ x, f x * σ x ∂μ) ^ 2 := by
  have e : ∀ q : X × X, (f q.1 - f q.2) ^ 2 * (σ q.1 * σ q.2) =
      ((f q.1 ^ 2 * σ q.1) * σ q.2 + σ q.1 * (f q.2 ^ 2 * σ q.2)) - 2 * ((f q.1 * σ q.1) * (f q.2 * σ q.2)) := fun q => by ring
  have hI : ∀ F : X × X → ℝ, Continuous F → Integrable F (μ.prod μ) := fun F hF => integrable_cont _ hF
  simp only [e]
  rw [integral_sub (hI _ (by fun_prop)) (hI _ (by fun_prop)), integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)),
    integral_const_mul, integral_prod_mul (fun x => f x ^ 2 * σ x) σ, integral_prod_mul σ fun x => f x ^ 2 * σ x,
    integral_prod_mul (fun x => f x * σ x) fun x => f x * σ x]
  ring

/-- **The influence of a symmetric pair of tilts.** -/
theorem tilt_l2 {σ h φ : X → ℝ} (hσ : Continuous σ) (hσ0 : ∀ x, 0 < σ x) (hh : Continuous h) (hφ : Continuous φ) {B c d v : ℝ}
    (hB : ∀ x, |h x| ≤ B) (hd : 0 ≤ d) (hc : ∀ x, c ≤ φ x ∧ φ x ≤ c + d) (hv0 : 0 ≤ v)
    (hv : ∫ x, h x ^ 2 * σ x ∂μ ≤ v * ∫ x, σ x ∂μ) :
    |mean μ (fun x => σ x * Real.exp (h x)) φ - mean μ (fun x => σ x * Real.exp (-h x)) φ| ≤
      Real.cosh (2 * B) * Real.sqrt v * d := by
  have hI : ∀ F : X × X → ℝ, Continuous F → Integrable F (μ.prod μ) := fun F hF => integrable_cont _ hF
  have cp : Continuous fun x => σ x * Real.exp (h x) := hσ.mul (Real.continuous_exp.comp hh)
  have cm : Continuous fun x => σ x * Real.exp (-h x) := hσ.mul (Real.continuous_exp.comp hh.neg)
  have hP := int_pos μ cp fun x => mul_pos (hσ0 x) (Real.exp_pos _)
  have hM := int_pos μ cm fun x => mul_pos (hσ0 x) (Real.exp_pos _)
  have hZ := int_pos μ hσ hσ0
  set P := ∫ x, σ x * Real.exp (h x) ∂μ with hPd
  set M := ∫ x, σ x * Real.exp (-h x) ∂μ with hMd
  set Z := ∫ x, σ x ∂μ with hZd
  set Ap := ∫ x, φ x * (σ x * Real.exp (h x)) ∂μ with hAp
  set Am := ∫ x, φ x * (σ x * Real.exp (-h x)) ∂μ with hAm
  -- `Z² ≤ P M`
  have hPM : Z ^ 2 ≤ P * M := by
    have h1 := cs μ (f := fun x => Real.sqrt (σ x * Real.exp (h x))) (g := fun x => Real.sqrt (σ x * Real.exp (-h x)))
      (Real.continuous_sqrt.comp cp) (Real.continuous_sqrt.comp cm)
    have e1 : ∀ x, Real.sqrt (σ x * Real.exp (h x)) * Real.sqrt (σ x * Real.exp (-h x)) = σ x := fun x => by
      rw [← Real.sqrt_mul (mul_pos (hσ0 x) (Real.exp_pos _)).le,
        show σ x * Real.exp (h x) * (σ x * Real.exp (-h x)) = σ x ^ 2 * (Real.exp (h x) * Real.exp (-h x)) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.sqrt_sq (hσ0 x).le]
    have e2 : ∀ x, Real.sqrt (σ x * Real.exp (h x)) * Real.sqrt (σ x * Real.exp (h x)) = σ x * Real.exp (h x) := fun x =>
      Real.mul_self_sqrt (mul_pos (hσ0 x) (Real.exp_pos _)).le
    have e3 : ∀ x, Real.sqrt (σ x * Real.exp (-h x)) * Real.sqrt (σ x * Real.exp (-h x)) = σ x * Real.exp (-h x) := fun x =>
      Real.mul_self_sqrt (mul_pos (hσ0 x) (Real.exp_pos _)).le
    simp only [e1, e2, e3] at h1
    exact h1
  -- the difference as a double integral
  have hN : ∫ q : X × X, (φ q.1 - φ q.2) * Real.sqrt (σ q.1 * σ q.2) *
      (Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2)) ∂(μ.prod μ) = Ap * M - Am * P := by
    have e : ∀ q : X × X, (φ q.1 - φ q.2) * Real.sqrt (σ q.1 * σ q.2) *
        (Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2)) =
        1 / 2 * ((((φ q.1 * (σ q.1 * Real.exp (h q.1))) * (σ q.2 * Real.exp (-h q.2)) -
            (φ q.1 * (σ q.1 * Real.exp (-h q.1))) * (σ q.2 * Real.exp (h q.2))) -
          (σ q.1 * Real.exp (h q.1)) * (φ q.2 * (σ q.2 * Real.exp (-h q.2)))) +
          (σ q.1 * Real.exp (-h q.1)) * (φ q.2 * (σ q.2 * Real.exp (h q.2)))) := fun q => by
      have h1 := Real.mul_self_sqrt (mul_pos (hσ0 q.1) (hσ0 q.2)).le
      have h2 : Real.sinh (h q.1 - h q.2) =
          (Real.exp (h q.1) * Real.exp (-h q.2) - Real.exp (-h q.1) * Real.exp (h q.2)) / 2 := by
        rw [Real.sinh_eq, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> congr 1 <;> ring
      calc _ = (φ q.1 - φ q.2) * Real.sinh (h q.1 - h q.2) * (Real.sqrt (σ q.1 * σ q.2) * Real.sqrt (σ q.1 * σ q.2)) := by ring
        _ = _ := by rw [h1, h2]; ring
    simp only [e]
    have ca : Continuous fun x => φ x * (σ x * Real.exp (h x)) := hφ.mul cp
    have cb : Continuous fun x => φ x * (σ x * Real.exp (-h x)) := hφ.mul cm
    have c1 : Continuous fun q : X × X => (φ q.1 * (σ q.1 * Real.exp (h q.1))) * (σ q.2 * Real.exp (-h q.2)) :=
      (ca.comp continuous_fst).mul (cm.comp continuous_snd)
    have c2 : Continuous fun q : X × X => (φ q.1 * (σ q.1 * Real.exp (-h q.1))) * (σ q.2 * Real.exp (h q.2)) :=
      (cb.comp continuous_fst).mul (cp.comp continuous_snd)
    have c3 : Continuous fun q : X × X => (σ q.1 * Real.exp (h q.1)) * (φ q.2 * (σ q.2 * Real.exp (-h q.2))) :=
      (cp.comp continuous_fst).mul (cb.comp continuous_snd)
    have c4 : Continuous fun q : X × X => (σ q.1 * Real.exp (-h q.1)) * (φ q.2 * (σ q.2 * Real.exp (h q.2))) :=
      (cm.comp continuous_fst).mul (ca.comp continuous_snd)
    have c12 : Continuous fun q : X × X => (φ q.1 * (σ q.1 * Real.exp (h q.1))) * (σ q.2 * Real.exp (-h q.2)) -
        (φ q.1 * (σ q.1 * Real.exp (-h q.1))) * (σ q.2 * Real.exp (h q.2)) := c1.sub c2
    have c123 : Continuous fun q : X × X => (φ q.1 * (σ q.1 * Real.exp (h q.1))) * (σ q.2 * Real.exp (-h q.2)) -
        (φ q.1 * (σ q.1 * Real.exp (-h q.1))) * (σ q.2 * Real.exp (h q.2)) -
        (σ q.1 * Real.exp (h q.1)) * (φ q.2 * (σ q.2 * Real.exp (-h q.2))) := c12.sub c3
    rw [integral_const_mul, integral_add (hI _ c123) (hI _ c4), integral_sub (hI _ c12) (hI _ c3),
      integral_sub (hI _ c1) (hI _ c2),
      integral_prod_mul (fun x => φ x * (σ x * Real.exp (h x))) fun x => σ x * Real.exp (-h x),
      integral_prod_mul (fun x => φ x * (σ x * Real.exp (-h x))) fun x => σ x * Real.exp (h x),
      integral_prod_mul (fun x => σ x * Real.exp (h x)) fun x => φ x * (σ x * Real.exp (-h x)),
      integral_prod_mul (fun x => σ x * Real.exp (-h x)) fun x => φ x * (σ x * Real.exp (h x))]
    ring
  have hσ2 : Continuous fun q : X × X => Real.sqrt (σ q.1 * σ q.2) :=
    Real.continuous_sqrt.comp ((hσ.comp continuous_fst).mul (hσ.comp continuous_snd))
  have hcs := cs (μ.prod μ) (f := fun q : X × X => (φ q.1 - φ q.2) * Real.sqrt (σ q.1 * σ q.2))
    (g := fun q : X × X => Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2))
    (((hφ.comp continuous_fst).sub (hφ.comp continuous_snd)).mul hσ2)
    ((Real.continuous_sinh.comp ((hh.comp continuous_fst).sub (hh.comp continuous_snd))).mul hσ2)
  rw [hN] at hcs
  -- the first factor
  have h1 : ∫ q : X × X, (φ q.1 - φ q.2) * Real.sqrt (σ q.1 * σ q.2) * ((φ q.1 - φ q.2) * Real.sqrt (σ q.1 * σ q.2))
      ∂(μ.prod μ) ≤ d ^ 2 / 2 * Z ^ 2 := by
    have e : ∀ q : X × X, (φ q.1 - φ q.2) * Real.sqrt (σ q.1 * σ q.2) * ((φ q.1 - φ q.2) * Real.sqrt (σ q.1 * σ q.2)) =
        ((φ q.1 - mean μ σ φ) - (φ q.2 - mean μ σ φ)) ^ 2 * (σ q.1 * σ q.2) := fun q => by
      have h1 := Real.mul_self_sqrt (mul_pos (hσ0 q.1) (hσ0 q.2)).le
      calc _ = (φ q.1 - φ q.2) ^ 2 * (Real.sqrt (σ q.1 * σ q.2) * Real.sqrt (σ q.1 * σ q.2)) := by ring
        _ = _ := by rw [h1]; ring
    simp only [e]
    rw [double_sq μ hσ (f := fun x => φ x - mean μ σ φ) (hφ.sub continuous_const)]
    have h2 := mul_le_mul_of_nonneg_right (popoviciu μ hσ hσ0 hφ hc) hZ.le
    nlinarith [sq_nonneg (∫ x, (φ x - mean μ σ φ) * σ x ∂μ)]
  -- the second factor
  have h2 : ∫ q : X × X, Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2) *
      (Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2)) ∂(μ.prod μ) ≤ Real.cosh (2 * B) ^ 2 * (2 * (v * Z ^ 2)) := by
    have h3 : ∫ q : X × X, Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2) *
        (Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2)) ∂(μ.prod μ) ≤
        ∫ q : X × X, Real.cosh (2 * B) ^ 2 * ((h q.1 - h q.2) ^ 2 * (σ q.1 * σ q.2)) ∂(μ.prod μ) := by
      refine integral_mono (hI _ ?_) (hI _ (by fun_prop)) fun q => ?_
      · exact ((Real.continuous_sinh.comp ((hh.comp continuous_fst).sub (hh.comp continuous_snd))).mul hσ2).mul
          ((Real.continuous_sinh.comp ((hh.comp continuous_fst).sub (hh.comp continuous_snd))).mul hσ2)
      show Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2) * (Real.sinh (h q.1 - h q.2) * Real.sqrt (σ q.1 * σ q.2)) ≤
        Real.cosh (2 * B) ^ 2 * ((h q.1 - h q.2) ^ 2 * (σ q.1 * σ q.2))
      have h4 := Real.mul_self_sqrt (mul_pos (hσ0 q.1) (hσ0 q.2)).le
      have h5 := abs_sinh_le (y := h q.1 - h q.2) (C := 2 * B) ((abs_sub _ _).trans (by linarith [hB q.1, hB q.2]))
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rw [sq_abs, mul_pow, sq_abs] at h6
      calc _ = Real.sinh (h q.1 - h q.2) ^ 2 * (Real.sqrt (σ q.1 * σ q.2) * Real.sqrt (σ q.1 * σ q.2)) := by ring
        _ ≤ (h q.1 - h q.2) ^ 2 * Real.cosh (2 * B) ^ 2 * (σ q.1 * σ q.2) := by
            rw [h4]; exact mul_le_mul_of_nonneg_right h6 (mul_pos (hσ0 _) (hσ0 _)).le
        _ = _ := by ring
    rw [integral_const_mul, double_sq μ hσ hh] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have h4 := mul_le_mul_of_nonneg_right hv hZ.le
    nlinarith [sq_nonneg (∫ x, h x * σ x ∂μ)]
  have h3 : (Ap * M - Am * P) ^ 2 ≤ (Real.cosh (2 * B) * Real.sqrt v * d * Z ^ 2) ^ 2 := by
    have e : (Real.cosh (2 * B) * Real.sqrt v * d * Z ^ 2) ^ 2 =
        d ^ 2 / 2 * Z ^ 2 * (Real.cosh (2 * B) ^ 2 * (2 * (v * Z ^ 2))) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hv0]; ring
    rw [e]
    exact hcs.trans (mul_le_mul h1 h2 (integral_nonneg fun q => mul_self_nonneg _) (by positivity))
  have hcp := Real.cosh_pos (2 * B)
  have h4 := abs_le_of_sq_le_sq h3 (by positivity)
  have e : mean μ (fun x => σ x * Real.exp (h x)) φ - mean μ (fun x => σ x * Real.exp (-h x)) φ = (Ap * M - Am * P) / (P * M) := by
    show Ap / P - Am / M = _
    rw [div_sub_div _ _ hP.ne' hM.ne']; congr 1; ring
  rw [e, abs_div, abs_of_pos (mul_pos hP hM), div_le_iff₀ (mul_pos hP hM)]
  exact h4.trans (mul_le_mul_of_nonneg_left hPM (by positivity))

end tilt

/-! ## Moments of the plaquette under a tilt -/

theorem halfReTr_negOne_mul (U : SUN 2) : halfReTr (negOne * U) = -halfReTr U := by
  unfold halfReTr
  rw [coe_negOne_mul, Matrix.trace_neg, Complex.neg_re, neg_div]

theorem fourth_moment : ∫ U, halfReTr U ^ 4 ∂(sunHaar 2) = 1 / 8 := by
  have h := R35.chiK_fourth_low.1
  have e : ∀ U : SUN 2, chiK 1 U ^ 4 = 16 * halfReTr U ^ 4 := fun U => by
    rw [← two_halfReTr_mul_chiK_zero, chiK_zero]; ring
  simp only [e] at h
  rw [integral_const_mul] at h
  linarith

theorem second_moment : ∫ U, halfReTr U ^ 2 ∂(sunHaar 2) = 1 / 4 := R35.Cross.Patch.trace_sq

theorem cont_x (z : SUN 2) : Continuous fun g : SUN 2 => halfReTr (g * z) := continuous_halfReTr.comp (by fun_prop)

/-- `∫ x_a² x_b² ≤ 1/8`. -/
theorem mixed_moment (a b : SUN 2) : ∫ g, halfReTr (g * a) ^ 2 * halfReTr (g * b) ^ 2 ∂(sunHaar 2) ≤ 1 / 8 := by
  have h1 : ∫ g, halfReTr (g * a) ^ 2 * halfReTr (g * b) ^ 2 ∂(sunHaar 2) ≤
      ∫ g, (1 / 2 * halfReTr (g * a) ^ 4 + 1 / 2 * halfReTr (g * b) ^ 4) ∂(sunHaar 2) := by
    refine integral_mono (integrable_sunHaar (((cont_x a).pow 2).mul ((cont_x b).pow 2)))
      (integrable_sunHaar ((continuous_const.mul ((cont_x a).pow 4)).add (continuous_const.mul ((cont_x b).pow 4)))) fun g => ?_
    show halfReTr (g * a) ^ 2 * halfReTr (g * b) ^ 2 ≤ 1 / 2 * halfReTr (g * a) ^ 4 + 1 / 2 * halfReTr (g * b) ^ 4
    nlinarith [sq_nonneg (halfReTr (g * a) ^ 2 - halfReTr (g * b) ^ 2)]
  have c4 : ∀ z : SUN 2, Continuous fun g => 1 / 2 * halfReTr (g * z) ^ 4 := fun z => continuous_const.mul ((cont_x z).pow 4)
  rw [integral_add (integrable_sunHaar (c4 a)) (integrable_sunHaar (c4 b)), integral_const_mul, integral_const_mul,
    integral_mul_right_eq_self (fun g => halfReTr g ^ 4) a, integral_mul_right_eq_self (fun g => halfReTr g ^ 4) b,
    fourth_moment] at h1
  linarith

/-- The sum of the plaquette variables of a list of staples and of the middle of two more. -/
def stapleSum (l : List (SUN 2)) (a b g : SUN 2) : ℝ := (l.map fun s => halfReTr (g * s)).sum + (halfReTr (g * a) + halfReTr (g * b)) / 2

/-- The sum of the squares. -/
def stapleSq (l : List (SUN 2)) (a b g : SUN 2) : ℝ :=
  (l.map fun s => halfReTr (g * s) ^ 2).sum + (halfReTr (g * a) ^ 2 + halfReTr (g * b) ^ 2) / 2

theorem continuous_stapleSum (l : List (SUN 2)) (a b : SUN 2) : Continuous (stapleSum l a b) :=
  (continuous_list_sum _ fun s _ => cont_x s).add (((cont_x a).add (cont_x b)).div_const _)

theorem continuous_stapleSq (l : List (SUN 2)) (a b : SUN 2) : Continuous (stapleSq l a b) :=
  (continuous_list_sum _ fun s _ => (cont_x s).pow 2).add ((((cont_x a).pow 2).add ((cont_x b).pow 2)).div_const _)

theorem stapleSum_neg (l : List (SUN 2)) (a b g : SUN 2) : stapleSum l a b (negOne * g) = -stapleSum l a b g := by
  have h : ∀ l : List (SUN 2), (l.map fun s => halfReTr (negOne * g * s)).sum = -(l.map fun s => halfReTr (g * s)).sum := fun l => by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, mul_assoc, halfReTr_negOne_mul]; ring
  unfold stapleSum
  rw [h, mul_assoc, mul_assoc, halfReTr_negOne_mul, halfReTr_negOne_mul]; ring

theorem abs_stapleSum_le (l : List (SUN 2)) (hl : l.length ≤ 5) (a b g : SUN 2) : |stapleSum l a b g| ≤ 6 := by
  have h : ∀ l : List (SUN 2), |(l.map fun s => halfReTr (g * s)).sum| ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      exact (abs_add_le _ _).trans (by linarith [abs_halfReTr_le (g * s)])
  have h1 := h l
  have h2 : (l.length : ℝ) ≤ 5 := by exact_mod_cast hl
  have h3 := abs_le.1 (abs_halfReTr_le (g * a))
  have h4 := abs_le.1 (abs_halfReTr_le (g * b))
  have h5 := abs_le.1 (h1.trans h2)
  unfold stapleSum
  rw [abs_le]; constructor <;> linarith

theorem sq_step {n s q x : ℝ} (hn : 0 ≤ n) (h : s ^ 2 ≤ n * q) (hq : 0 ≤ q) : (x + s) ^ 2 ≤ (n + 1) * (x ^ 2 + q) := by
  rcases hn.eq_or_lt with h0 | h0
  · subst h0
    have : s = 0 := by nlinarith [sq_nonneg s]
    subst this; nlinarith
  · have h1 : 0 ≤ n * (n * x ^ 2 - 2 * x * s + q) := by nlinarith [sq_nonneg (n * x - s)]
    have h2 := nonneg_of_mul_nonneg_right h1 h0
    nlinarith

theorem stapleSum_sq_le (l : List (SUN 2)) (hl : l.length ≤ 5) (a b g : SUN 2) :
    stapleSum l a b g ^ 2 ≤ 6 * stapleSq l a b g := by
  have hq0 : ∀ l : List (SUN 2), 0 ≤ (l.map fun s => halfReTr (g * s) ^ 2).sum := fun l =>
    List.sum_nonneg fun x hx => by obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; positivity
  have h : ∀ l : List (SUN 2), (l.map fun s => halfReTr (g * s)).sum ^ 2 ≤
      l.length * (l.map fun s => halfReTr (g * s) ^ 2).sum := fun l => by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      exact sq_step (Nat.cast_nonneg _) ih (hq0 l)
  have h1 := sq_step (x := (halfReTr (g * a) + halfReTr (g * b)) / 2) (Nat.cast_nonneg _) (h l) (hq0 l)
  have h2 : (l.length : ℝ) + 1 ≤ 6 := by
    have : (l.length : ℝ) ≤ 5 := by exact_mod_cast hl
    linarith
  have h3 : ((halfReTr (g * a) + halfReTr (g * b)) / 2) ^ 2 ≤ (halfReTr (g * a) ^ 2 + halfReTr (g * b) ^ 2) / 2 := by
    nlinarith [sq_nonneg (halfReTr (g * a) - halfReTr (g * b))]
  have h4 : 0 ≤ (halfReTr (g * a) ^ 2 + halfReTr (g * b) ^ 2) / 2 + (l.map fun s => halfReTr (g * s) ^ 2).sum :=
    add_nonneg (by positivity) (hq0 l)
  unfold stapleSum stapleSq
  rw [add_comm]
  refine h1.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans ((mul_le_mul_of_nonneg_right h2 h4).trans
    (le_of_eq (by ring))))

theorem integral_stapleSq_le (l : List (SUN 2)) (hl : l.length ≤ 5) (a b c : SUN 2) :
    ∫ g, halfReTr (g * c) ^ 2 * stapleSq l a b g ∂(sunHaar 2) ≤ 3 / 4 := by
  have hx : Continuous fun g : SUN 2 => halfReTr (g * c) ^ 2 := (cont_x c).pow 2
  have h : ∀ l : List (SUN 2), ∫ g, halfReTr (g * c) ^ 2 * (l.map fun s => halfReTr (g * s) ^ 2).sum ∂(sunHaar 2) ≤
      l.length * (1 / 8) := fun l => by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, mul_add]
      have c1 : Continuous fun g : SUN 2 => halfReTr (g * c) ^ 2 * halfReTr (g * s) ^ 2 := hx.mul ((cont_x s).pow 2)
      have c2 : Continuous fun g : SUN 2 => halfReTr (g * c) ^ 2 * (l.map fun s => halfReTr (g * s) ^ 2).sum :=
        hx.mul (continuous_list_sum _ fun s _ => (cont_x s).pow 2)
      rw [integral_add (integrable_sunHaar c1) (integrable_sunHaar c2)]
      push_cast
      linarith [mixed_moment c s]
  have e : ∀ g, halfReTr (g * c) ^ 2 * stapleSq l a b g = halfReTr (g * c) ^ 2 * (l.map fun s => halfReTr (g * s) ^ 2).sum +
      (1 / 2 * (halfReTr (g * c) ^ 2 * halfReTr (g * a) ^ 2) + 1 / 2 * (halfReTr (g * c) ^ 2 * halfReTr (g * b) ^ 2)) := fun g => by
    unfold stapleSq; ring
  have c1 : Continuous fun g : SUN 2 => halfReTr (g * c) ^ 2 * halfReTr (g * a) ^ 2 := hx.mul ((cont_x a).pow 2)
  have c2 : Continuous fun g : SUN 2 => halfReTr (g * c) ^ 2 * halfReTr (g * b) ^ 2 := hx.mul ((cont_x b).pow 2)
  have c0 : Continuous fun g : SUN 2 => halfReTr (g * c) ^ 2 * (l.map fun s => halfReTr (g * s) ^ 2).sum :=
    hx.mul (continuous_list_sum _ fun s _ => (cont_x s).pow 2)
  have c1' : Continuous fun g : SUN 2 => 1 / 2 * (halfReTr (g * c) ^ 2 * halfReTr (g * a) ^ 2) := continuous_const.mul c1
  have c2' : Continuous fun g : SUN 2 => 1 / 2 * (halfReTr (g * c) ^ 2 * halfReTr (g * b) ^ 2) := continuous_const.mul c2
  have c12 : Continuous fun g : SUN 2 => 1 / 2 * (halfReTr (g * c) ^ 2 * halfReTr (g * a) ^ 2) +
      1 / 2 * (halfReTr (g * c) ^ 2 * halfReTr (g * b) ^ 2) := c1'.add c2'
  simp only [e]
  rw [integral_add (integrable_sunHaar c0) (integrable_sunHaar c12),
    integral_add (integrable_sunHaar c1') (integrable_sunHaar c2'), integral_const_mul, integral_const_mul]
  have h2 : (l.length : ℝ) ≤ 5 := by exact_mod_cast hl
  linarith [h l, mixed_moment c a, mixed_moment c b]

theorem cosh_le (y : ℝ) : Real.cosh y ≤ 1 + y ^ 2 / 2 * Real.cosh y := by
  have h1 := abs_sinh_le (le_refl |y / 2|)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs, Real.cosh_abs] at h2
  have h3 := Real.cosh_two_mul (y / 2)
  have h4 := Real.cosh_sq (y / 2)
  rw [show 2 * (y / 2) = y by ring] at h3
  have h5 := Real.one_le_cosh y
  have h6 : Real.cosh (y / 2) ^ 2 ≤ Real.cosh y := by linarith [sq_nonneg (Real.sinh (y / 2))]
  nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (y / 2))]

/-- The bound of the second moment under the tilt. -/
def vB (β : ℝ) : ℝ := 1 / 4 + 9 / 4 * β ^ 2 * Real.cosh (6 * β)

theorem vB_nonneg (β : ℝ) : 0 ≤ vB β := by
  have := Real.cosh_pos (6 * β)
  unfold vB; positivity

/-- **The second moment of a plaquette under a tilt by six.** -/
theorem moment_le {β : ℝ} (hβ : 0 ≤ β) (l : List (SUN 2)) (hl : l.length ≤ 5) (a b c : SUN 2) :
    ∫ g, halfReTr (g * c) ^ 2 * Real.exp (β * stapleSum l a b g) ∂(sunHaar 2) ≤
      vB β * ∫ g, Real.exp (β * stapleSum l a b g) ∂(sunHaar 2) := by
  have cT := continuous_stapleSum l a b
  have cE : Continuous fun g => Real.exp (β * stapleSum l a b g) := Real.continuous_exp.comp (continuous_const.mul cT)
  have cE' : Continuous fun g => Real.exp (-(β * stapleSum l a b g)) := Real.continuous_exp.comp (continuous_const.mul cT).neg
  have hx : Continuous fun g : SUN 2 => halfReTr (g * c) ^ 2 := (cont_x c).pow 2
  -- symmetrisation by `-1`
  have hsym : ∀ F : SUN 2 → ℝ, Continuous F → (∀ g, F (negOne * g) = F g) →
      ∫ g, F g * Real.exp (β * stapleSum l a b g) ∂(sunHaar 2) = ∫ g, F g * Real.cosh (β * stapleSum l a b g) ∂(sunHaar 2) := by
    intro F hF hneg
    have h1 : ∫ g, F g * Real.exp (-(β * stapleSum l a b g)) ∂(sunHaar 2) =
        ∫ g, F g * Real.exp (β * stapleSum l a b g) ∂(sunHaar 2) := by
      rw [← integral_mul_left_eq_self (fun g => F g * Real.exp (β * stapleSum l a b g)) negOne]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [hneg, stapleSum_neg]
      rw [mul_neg]
    have e : ∀ g, F g * Real.cosh (β * stapleSum l a b g) =
        1 / 2 * (F g * Real.exp (β * stapleSum l a b g)) + 1 / 2 * (F g * Real.exp (-(β * stapleSum l a b g))) := fun g => by
      rw [Real.cosh_eq]; ring
    have c1 : Continuous fun g => 1 / 2 * (F g * Real.exp (β * stapleSum l a b g)) := continuous_const.mul (hF.mul cE)
    have c2 : Continuous fun g => 1 / 2 * (F g * Real.exp (-(β * stapleSum l a b g))) := continuous_const.mul (hF.mul cE')
    simp only [e]
    rw [integral_add (integrable_sunHaar c1) (integrable_sunHaar c2), integral_const_mul, integral_const_mul, h1]
    ring
  have hZ : 1 ≤ ∫ g, Real.exp (β * stapleSum l a b g) ∂(sunHaar 2) := by
    have h1 := hsym (fun _ => 1) continuous_const fun _ => rfl
    simp only [one_mul] at h1
    rw [h1]
    have h2 : ∫ _g : SUN 2, (1 : ℝ) ∂(sunHaar 2) ≤ ∫ g, Real.cosh (β * stapleSum l a b g) ∂(sunHaar 2) :=
      integral_mono (integrable_const _) (integrable_sunHaar (Real.continuous_cosh.comp (continuous_const.mul cT)))
        fun g => Real.one_le_cosh _
    simpa using h2
  rw [hsym (fun g => halfReTr (g * c) ^ 2) hx fun g => by rw [mul_assoc, halfReTr_negOne_mul]; ring]
  have h1 : ∫ g, halfReTr (g * c) ^ 2 * Real.cosh (β * stapleSum l a b g) ∂(sunHaar 2) ≤
      ∫ g, (halfReTr (g * c) ^ 2 + 3 * β ^ 2 * Real.cosh (6 * β) * (halfReTr (g * c) ^ 2 * stapleSq l a b g)) ∂(sunHaar 2) := by
    refine integral_mono (integrable_sunHaar (hx.mul (Real.continuous_cosh.comp (continuous_const.mul cT))))
      (integrable_sunHaar (hx.add (continuous_const.mul (hx.mul (continuous_stapleSq l a b))))) fun g => ?_
    show halfReTr (g * c) ^ 2 * Real.cosh (β * stapleSum l a b g) ≤
      halfReTr (g * c) ^ 2 + 3 * β ^ 2 * Real.cosh (6 * β) * (halfReTr (g * c) ^ 2 * stapleSq l a b g)
    have h2 := cosh_le (β * stapleSum l a b g)
    have h3 : Real.cosh (β * stapleSum l a b g) ≤ Real.cosh (6 * β) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (by positivity : 0 ≤ 6 * β), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_stapleSum_le l hl a b g) hβ
    have h4 : (β * stapleSum l a b g) ^ 2 / 2 ≤ 3 * β ^ 2 * stapleSq l a b g := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left (stapleSum_sq_le l hl a b g) (sq_nonneg β)]
    have h5 : Real.cosh (β * stapleSum l a b g) ≤ 1 + 3 * β ^ 2 * stapleSq l a b g * Real.cosh (6 * β) :=
      h2.trans (by
        have := mul_le_mul h4 h3 (Real.cosh_pos _).le ((by positivity : 0 ≤ (β * stapleSum l a b g) ^ 2 / 2).trans h4)
        linarith)
    calc _ ≤ halfReTr (g * c) ^ 2 * (1 + 3 * β ^ 2 * stapleSq l a b g * Real.cosh (6 * β)) :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = _ := by ring
  have cq : Continuous fun g => 3 * β ^ 2 * Real.cosh (6 * β) * (halfReTr (g * c) ^ 2 * stapleSq l a b g) :=
    continuous_const.mul (hx.mul (continuous_stapleSq l a b))
  rw [integral_add (integrable_sunHaar hx) (integrable_sunHaar cq),
    integral_const_mul, integral_mul_right_eq_self (fun g => halfReTr g ^ 2) c, second_moment] at h1
  have hch := Real.cosh_pos (6 * β)
  have h2 := mul_le_mul_of_nonneg_left (integral_stapleSq_le l hl a b c) (by positivity : 0 ≤ 3 * β ^ 2 * Real.cosh (6 * β))
  have h3 : ∫ g, halfReTr (g * c) ^ 2 * Real.cosh (β * stapleSum l a b g) ∂(sunHaar 2) ≤ vB β := by
    unfold vB; linarith
  exact h3.trans (le_mul_of_one_le_right (vB_nonneg β) hZ)

/-! ## The influence of Wilson's plaquette -/

theorem wilson_w {β : ℝ} (hβ : 0 ≤ β) (g : SUN 2) : (wilson 2 hβ).w g = Real.exp (-β) * Real.exp (β * halfReTr g) := by
  show Real.exp (-(β * plaq 2 g)) = _
  rw [RH.HeckeCoupling.plaq_two, ← Real.exp_add]; congr 1; ring

theorem wilson_prod {β : ℝ} (hβ : 0 ≤ β) (l : List (SUN 2)) (a g : SUN 2) :
    (wilson 2 hβ).w (g * a) * (l.map fun s => (wilson 2 hβ).w (g * s)).prod =
      Real.exp (-β) ^ (l.length + 1) * Real.exp (β * ((l.map fun s => halfReTr (g * s)).sum + halfReTr (g * a))) := by
  have h : (l.map fun s => (wilson 2 hβ).w (g * s)).prod =
      Real.exp (-β) ^ l.length * Real.exp (β * (l.map fun s => halfReTr (g * s)).sum) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
      rw [ih, wilson_w, mul_add β, Real.exp_add]; ring
  rw [h, wilson_w, mul_add β, Real.exp_add]; ring

/-- **The influence of Wilson's plaquette on `SU(2)`**: about `β/2` at small `β`. -/
theorem wilson_infl {β : ℝ} (hβ : 0 ≤ β) : Infl (wilson 2 hβ) (β * Real.cosh (2 * β) * Real.sqrt (vB β)) := by
  intro l hl a b φ d hφ hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  obtain ⟨c₀, hc₀⟩ := exists_range hφ hd
  have cT := continuous_stapleSum l a b
  set σ : SUN 2 → ℝ := fun g => Real.exp (β * stapleSum l a b g) with hσ
  have cσ : Continuous σ := Real.continuous_exp.comp (continuous_const.mul cT)
  set h : SUN 2 → ℝ := fun g => β / 2 * (halfReTr (g * a) - halfReTr (g * b)) with hh
  have ch : Continuous h := continuous_const.mul ((cont_x a).sub (cont_x b))
  have hk : Real.exp (-β) ^ (l.length + 1) ≠ 0 := (pow_pos (Real.exp_pos _) _).ne'
  have e1 : (fun g => (wilson 2 hβ).w (g * a) * (l.map fun s => (wilson 2 hβ).w (g * s)).prod) =
      fun g => Real.exp (-β) ^ (l.length + 1) * (σ g * Real.exp (h g)) := funext fun g => by
    rw [wilson_prod]
    simp only [hσ, hh]
    rw [← Real.exp_add]; congr 2; unfold stapleSum; ring
  have e2 : (fun g => (wilson 2 hβ).w (g * b) * (l.map fun s => (wilson 2 hβ).w (g * s)).prod) =
      fun g => Real.exp (-β) ^ (l.length + 1) * (σ g * Real.exp (-h g)) := funext fun g => by
    rw [wilson_prod]
    simp only [hσ, hh]
    rw [← Real.exp_add]; congr 2; unfold stapleSum; ring
  rw [e1, e2, mean_const_mul _ _ _ hk, mean_const_mul _ _ _ hk]
  have hB : ∀ g, |h g| ≤ β := fun g => by
    have h1 := abs_le.1 (abs_halfReTr_le (g * a))
    have h2 := abs_le.1 (abs_halfReTr_le (g * b))
    simp only [hh]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / 2)]
    have h3 : |halfReTr (g * a) - halfReTr (g * b)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have hv : ∫ g, h g ^ 2 * σ g ∂(sunHaar 2) ≤ β ^ 2 * vB β * ∫ g, σ g ∂(sunHaar 2) := by
    have h1 : ∫ g, h g ^ 2 * σ g ∂(sunHaar 2) ≤
        ∫ g, (β ^ 2 / 2 * (halfReTr (g * a) ^ 2 * σ g) + β ^ 2 / 2 * (halfReTr (g * b) ^ 2 * σ g)) ∂(sunHaar 2) := by
      refine integral_mono (integrable_sunHaar ((ch.pow 2).mul cσ))
        (integrable_sunHaar ((continuous_const.mul (((cont_x a).pow 2).mul cσ)).add
          (continuous_const.mul (((cont_x b).pow 2).mul cσ)))) fun g => ?_
      show h g ^ 2 * σ g ≤ β ^ 2 / 2 * (halfReTr (g * a) ^ 2 * σ g) + β ^ 2 / 2 * (halfReTr (g * b) ^ 2 * σ g)
      have h2 : h g ^ 2 ≤ β ^ 2 / 2 * halfReTr (g * a) ^ 2 + β ^ 2 / 2 * halfReTr (g * b) ^ 2 := by
        simp only [hh]
        nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg (halfReTr (g * a) + halfReTr (g * b)))]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (β * stapleSum l a b g)).le
      calc _ ≤ _ := h3
        _ = _ := by simp only [hσ]; ring
    have cs' : ∀ z : SUN 2, Continuous fun g => β ^ 2 / 2 * (halfReTr (g * z) ^ 2 * σ g) := fun z =>
      continuous_const.mul (((cont_x z).pow 2).mul cσ)
    rw [integral_add (integrable_sunHaar (cs' a)) (integrable_sunHaar (cs' b)), integral_const_mul, integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (moment_le hβ l hl a b a) (by positivity : 0 ≤ β ^ 2 / 2)
    have h3 := mul_le_mul_of_nonneg_left (moment_le hβ l hl a b b) (by positivity : 0 ≤ β ^ 2 / 2)
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add h2 h3
      _ = _ := by simp only [hσ]; ring
  have ht := tilt_l2 (sunHaar 2) cσ (fun g => Real.exp_pos _) ch hφ hB hd0 hc₀ (mul_nonneg (sq_nonneg β) (vB_nonneg β)) hv
  refine ht.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]; ring

/-- **`14` times the influence is below one at `β ≤ 1/8`.** -/
theorem wilson_infl_eighth {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : 14 * (β * Real.cosh (2 * β) * Real.sqrt (vB β)) < 1 := by
  have hexp : ∀ {y : ℝ}, 0 ≤ y → y < 1 → Real.exp y ≤ 1 / (1 - y) := fun h0 h1 => Real.exp_bound_div_one_sub_of_interval h0 h1
  have h1 : Real.cosh (2 * β) ≤ 32 / 31 := by
    refine (Real.cosh_le_cosh.2 (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]; linarith :
      |2 * β| ≤ |(1 / 4 : ℝ)|)).trans ((Real.cosh_le_exp_half_sq _).trans ((hexp (by norm_num) (by norm_num)).trans ?_))
    norm_num
  have h2 : Real.cosh (6 * β) ≤ 32 / 23 := by
    refine (Real.cosh_le_cosh.2 (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]; linarith :
      |6 * β| ≤ |(3 / 4 : ℝ)|)).trans ((Real.cosh_le_exp_half_sq _).trans ((hexp (by norm_num) (by norm_num)).trans ?_))
    norm_num
  have hb2 : β ^ 2 ≤ 1 / 64 := by nlinarith
  have h3 : vB β ≤ 0.299 := by
    unfold vB
    have := mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℝ) ≤ 9 / 4)) h2 (Real.cosh_pos _).le (by norm_num)
    norm_num at this ⊢
    linarith
  have h4 : Real.sqrt (vB β) < 0.547 := (Real.sqrt_lt' (by norm_num)).2 (h3.trans_lt (by norm_num))
  have h5 : β * Real.cosh (2 * β) ≤ 1 / 8 * (32 / 31) := mul_le_mul h h1 (Real.cosh_pos _).le (by norm_num)
  calc 14 * (β * Real.cosh (2 * β) * Real.sqrt (vB β)) ≤ 14 * (1 / 8 * (32 / 31) * 0.547) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h5 h4.le (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
    _ < 1 := by norm_num

/-- **The lattice mass gap of 4D `SU(2)` Wilson theory for `0 ≤ β ≤ 1/8`, uniform in the volume.** -/
theorem uniformGap_two_eighth {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : UniformGap 2 β := by
  rw [← uniformGapW_wilson_iff hβ]
  exact uniformGapW_of_infl _ (wilson_infl hβ) (wilson_infl_eighth hβ h)

/-- The rate: at every side `L ≥ 2` the ratio is at most `1/(2 - 14 τ(β))`. -/
theorem wilson_two_hasRatio {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    HasRatio (transferW (wilson 2 hβ) L) (2 - 14 * (β * Real.cosh (2 * β) * Real.sqrt (vB β)))⁻¹ :=
  infl_hasRatio_explicit _ hL (wilson_infl hβ) (wilson_infl_eighth hβ h)

end RH.SpectralWeight

#print axioms RH.SpectralWeight.tilt_l2
#print axioms RH.SpectralWeight.wilson_infl
#print axioms RH.SpectralWeight.uniformGap_two_eighth
#print axioms RH.SpectralWeight.wilson_two_hasRatio
