import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextReflection

/-! Signed response of the projected trace when one staple is reflected. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

namespace R35.Next

def reflected (V : SUN 2) (T : Fin 6 → SUN 2) (i : Fin 6) : Fin 6 → SUN 2 :=
  Function.update T i (reflect V (T i))

theorem reflected_twice (V : SUN 2) (T : Fin 6 → SUN 2) (i : Fin 6) :
    reflected V (reflected V T i) i = T := by
  funext j
  by_cases he : j = i
  · subst j
    simp only [reflected, Function.update_self]
    exact reflect_involutive V _
  · simp only [reflected, Function.update_of_ne he]

theorem tilt_reflected (β : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) (i : Fin 6) (g : SUN 2) :
    tilt β T g = tilt β (reflected V T i) g *
      Real.exp (2 * β * halfReTr (T i * V⁻¹) * halfReTr (g * V)) := by
  have hs : (∑ j, halfReTr (g * T j)) - (∑ j, halfReTr (g * reflected V T i j)) =
      2 * halfReTr (T i * V⁻¹) * halfReTr (g * V) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [reflected, Function.update_self, trace_reflect]
    · intro j _ hj
      simp only [reflected, Function.update_of_ne hj, sub_self]
    · simp
  unfold tilt
  rw [← Real.exp_add]
  congr 1
  linear_combination β * hs

def factor (β : ℝ) : ℝ := (1 + 4*|β|) * (4 + 6*|β|) * (3 + 12*|β|)

/-- The sign of the tilt change matters. In this orientation the original
staple has the larger coefficient in the direction being measured. -/
theorem reflected_pos (β : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) (i : Fin 6)
    (hs : 0 ≤ 2 * β * halfReTr (T i * V⁻¹)) :
    6 * β * halfReTr (T i * V⁻¹) ≤
      factor β * (mean V (tilt β T) - mean V (tilt β (reflected V T i))) := by
  let d := 2 * β * halfReTr (T i * V⁻¹)
  let D := (4 + 6*|β|) * (3 + 2*(6*|β|))
  let Δ := mean V (tilt β T) - mean V (tilt β (reflected V T i))
  have hd : 0 ≤ d := hs
  have hd' : d ≤ 2*|β| := calc
    d ≤ |d| := le_abs_self d
    _ = 2 * |β| * |halfReTr (T i * V⁻¹)| := by
      unfold d
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ 2 * |β| * 1 :=
      mul_le_mul_of_nonneg_left (abs_halfReTr_le _) (by positivity)
    _ = _ := mul_one _
  have hD : 0 < D := by unfold D; positivity
  have h : 3 * d / ((1 + 2*d) * D) ≤ Δ :=
    tilt_response β (reflected V T i) T V hd (tilt_reflected β T V i)
  have hn : 0 ≤ Δ := le_trans (by positivity) h
  have hm : (1 + 2*d) * D ≤ (1 + 4*|β|) * D :=
    mul_le_mul_of_nonneg_right (by linarith only [hd']) hD.le
  calc
    6 * β * halfReTr (T i * V⁻¹) = 3 * d := by unfold d; ring
    _ ≤ Δ * ((1 + 2*d) * D) := (div_le_iff₀ (by positivity)).mp h
    _ ≤ Δ * ((1 + 4*|β|) * D) := mul_le_mul_of_nonneg_left hm hn
    _ = factor β * Δ := by unfold D factor; ring

/-- Both signs of the coupling and of the staple coordinate are included. -/
theorem reflected_square (β : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) (i : Fin 6) :
    (6 * β)^2 * halfReTr (T i * V⁻¹)^2 ≤
      (factor β)^2 * (mean V (tilt β T) - mean V (tilt β (reflected V T i)))^2 := by
  rw [← mul_pow, ← mul_pow]
  rcases le_total 0 (2 * β * halfReTr (T i * V⁻¹)) with hp | hn
  · exact pow_le_pow_left₀ (by linarith only [hp]) (reflected_pos β T V i hp) 2
  · have hflip : halfReTr (reflected V T i i * V⁻¹) = -halfReTr (T i * V⁻¹) := by
      rw [reflected, Function.update_self, reflect_sign]
    have hr : 0 ≤ 2 * β * halfReTr (reflected V T i i * V⁻¹) := by
      rw [hflip, mul_neg]
      exact neg_nonneg.mpr hn
    have hh := reflected_pos β (reflected V T i) V i hr
    rw [reflected_twice, hflip, mul_neg, ← neg_sub (mean V (tilt β T)), mul_neg] at hh
    simpa only [neg_sq] using pow_le_pow_left₀ (by linarith only [hn]) hh 2

end R35.Next
