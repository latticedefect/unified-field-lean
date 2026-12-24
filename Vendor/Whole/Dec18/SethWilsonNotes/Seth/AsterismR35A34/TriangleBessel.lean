import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGram

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- Character projection divided by its dimension. -/
def schurPart (k : ℕ) (r : G → ℝ) (x : G) : ℝ :=
  ∫ z, r z * chiK k (z⁻¹ * x) ∂H

def corrEnergy (k : ℕ) (r : G → ℝ) : ℝ := ∫ x, r x * schurPart k r x ∂H

theorem schurPart_cont (k : ℕ) {r : G → ℝ} (hr : Continuous r) :
    Continuous (schurPart k r) := by
  unfold schurPart
  apply continuous_H
  exact (hr.comp continuous_snd).mul
    ((continuous_chiK k).comp (continuous_snd.inv.mul continuous_fst))

theorem schurPart_inner (j k : ℕ) {r : G → ℝ} (hr : Continuous r) :
    (∫ x, schurPart j r x * schurPart k r x ∂H) =
      if j = k then corrEnergy k r / ((k : ℝ)+1) else 0 := by
  let f := fun i z x => r z * chiK i (z⁻¹ * x)
  have hc (i : ℕ) : Continuous (Function.uncurry (f i)) :=
    (hr.comp continuous_fst).mul
      ((continuous_chiK i).comp (continuous_fst.inv.mul continuous_snd))
  have he (z w : G) : (∫ x, f j z x * f k w x ∂H) =
      r z * r w * ∫ x, chiK j (z⁻¹ * x) * chiK k (w⁻¹ * x) ∂H := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [f]; ring)
  have h := gram_integral H (f j) (f k) (hc j) (hc k)
  simp_rw [he] at h
  unfold schurPart
  refine h.trans ?_
  split
  next hj =>
    subst j
    have hd (z w : G) : r z * r w * (chiK k (w⁻¹ * z) / ((k : ℝ)+1)) =
        (r z * (r w * chiK k (w⁻¹ * z))) / ((k : ℝ)+1) := by ring
    simp_rw [schur_diag, hd, integral_div, integral_const_mul]
    rfl
  next hj => simp [schur_off j k hj]

private theorem algebra (R A B : ℝ) (hb : 0 ≤ B)
    (h : 0 ≤ R-6*A-10*B+9*(A/3)+25*(B/5)) : A+B ≤ R/3 := by
  linarith

/-- Orthogonal projection onto both the three-dimensional and the
five-dimensional character sectors. -/
theorem schur_bessel {r : G → ℝ} (hr : Continuous r) :
    corrEnergy 2 r ≤ (∫ x, r x ^ 2 ∂H) / 3 ∧
    corrEnergy 2 r + corrEnergy 4 r ≤ (∫ x, r x ^ 2 ∂H) / 3 := by
  let p := schurPart 2 r
  let q := schurPart 4 r
  have hp : Continuous p := schurPart_cont _ hr
  have hq : Continuous q := schurPart_cont _ hr
  have he₂ : (∫ x, p x ^ 2 ∂H) = corrEnergy 2 r / 3 := by
    simpa [p, sq, show (2:ℝ)+1 = 3 by norm_num] using schurPart_inner 2 2 hr
  have he₄ : (∫ x, q x ^ 2 ∂H) = corrEnergy 4 r / 5 := by
    simpa [q, sq, show (4:ℝ)+1 = 5 by norm_num] using schurPart_inner 4 4 hr
  have he₀ : (∫ x, p x * q x ∂H) = 0 := by
    simpa [p, q] using schurPart_inner 2 4 hr
  have hn : 0 ≤ corrEnergy 4 r := by
    have h : 0 ≤ ∫ x, q x ^ 2 ∂H := integral_nonneg fun _ => sq_nonneg _
    linarith only [he₄, h]
  have h : 0 ≤ ∫ x, (r x - 3*p x - 5*q x)^2 ∂H := integral_nonneg fun _ => sq_nonneg _
  have he (x : G) : (r x - 3*p x - 5*q x)^2 =
      r x ^ 2 - 6 * (r x * p x) - 10 * (r x * q x) + 9 * p x ^ 2 +
      25 * q x ^ 2 + 30 * (p x * q x) := by ring
  simp_rw [he] at h
  simp (disch := apply integrable_sunHaar; fun_prop) only
    [integral_add, integral_sub, integral_const_mul, he₂, he₄, he₀, mul_zero, add_zero] at h
  have hh := algebra (∫ x, r x ^ 2 ∂H) (corrEnergy 2 r) (corrEnergy 4 r) hn h
  exact ⟨(le_add_of_nonneg_right hn).trans hh, hh⟩

end

end R35.Triangle
