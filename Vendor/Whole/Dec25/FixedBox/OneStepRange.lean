import Vendor.Whole.Dec25.FixedBox.BestRate
import Vendor.Whole.Dec25.FixedBox.OneStepCheck
import Vendor.Whole.Dec25.PatchGap.LastDoubling

/-!
# The one-step statement on `0 ≤ β ≤ 2/5`

* `two_modes`: the mean square of `convW ω` about its mean from the first two coefficients of `ω` and what they leave of `∫ ω²`.
* **`entered_one'`**: one blocking step from Wilson's weight at any `β ≤ 2/5` is in the region of the gap; `blockSteps_le_one'`, and
  `blockSteps_eq_one'` for `1/9 ≤ β ≤ 2/5`.
* **`oneStep_upto_two_fifths`**, **`moveRate_upto_two_fifths`**: the statements of `OneStepAbove` and of `MoveRateAbove` hold on the couplings
  `0 ≤ β ≤ 2/5`, every step included, with one `κ`. So the factor shared by the couplings with one step left is no obstruction there.

**What this is not.** The gap of Wilson's theory for `β ≤ 2/5` (`uniformGap_two_fifths`) is the input; the doubling is read off it. Up to `2/5`
there is one step, so no intermediate weight occurs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling YMCentre.Toy2D RH.PatchGap
open YMCentre.Compactified (halfReTr)
open scoped InnerProductSpace Quaternion

/-! ## Two modes and a remainder -/

theorem lin4 {f g h k : SUN 2 → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) (a b c d : ℝ) :
    ∫ Z, (a * f Z + b * g Z + c * h Z + d * k Z) ∂sunHaar 2 =
      a * ∫ Z, f Z ∂sunHaar 2 + b * ∫ Z, g Z ∂sunHaar 2 + c * ∫ Z, h Z ∂sunHaar 2 + d * ∫ Z, k Z ∂sunHaar 2 := by
  have i1 : Integrable (fun Z => a * f Z) (sunHaar 2) := int_c (continuous_const.mul hf)
  have i2 : Integrable (fun Z => b * g Z) (sunHaar 2) := int_c (continuous_const.mul hg)
  have i3 : Integrable (fun Z => c * h Z) (sunHaar 2) := int_c (continuous_const.mul hh)
  have i4 : Integrable (fun Z => d * k Z) (sunHaar 2) := int_c (continuous_const.mul hk)
  have i12 : Integrable (fun Z => a * f Z + b * g Z) (sunHaar 2) := i1.add i2
  have i123 : Integrable (fun Z => a * f Z + b * g Z + c * h Z) (sunHaar 2) := i12.add i3
  rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]

theorem conv_left {f : SUN 2 → ℝ} (hf : Continuous f) (hc : ∀ g U, f (g * U * g⁻¹) = f U) (n : ℕ) (x : SUN 2) :
    ∫ g, f g * chiK n (g⁻¹ * x) ∂sunHaar 2 = (∫ g, f g * chiK n g ∂sunHaar 2) / ((n : ℝ) + 1) * chiK n x := by
  have e : ∀ g, f g * chiK n (g⁻¹ * x) = f g * chiK n (g * x⁻¹) := fun g => by
    rw [← chiK_inv n (g⁻¹ * x), mul_inv_rev, inv_inv, chiK_mul_comm]
  simp only [e]
  rw [conv_chiK hf hc, chiK_inv]

theorem conv_swap {f k : SUN 2 → ℝ} (hc : ∀ g U, f (g * U * g⁻¹) = f U) (x : SUN 2) :
    ∫ g, f g * k (g⁻¹ * x) ∂sunHaar 2 = ∫ g, k g * f (g⁻¹ * x) ∂sunHaar 2 := by
  rw [← integral_mul_left_eq_self (fun g => f g * k (g⁻¹ * x)) x, ← integral_inv_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show f (x * g⁻¹) * k ((x * g⁻¹)⁻¹ * x) = _
  rw [show (x * g⁻¹)⁻¹ * x = g by group, show x * g⁻¹ = g * (g⁻¹ * x) * g⁻¹ by group, hc, mul_comm]

/-- **Two modes and a remainder**: `∫ (ω * ω - m²)² ≤ A₁⁴/4 + A₂⁴/9 + E²`, with `A_n = ∫ ω χ_n` and `E ≥ ∫ ω² - m² - A₁² - A₂²`. -/
theorem two_modes (ω : PlaqWeight 2) {m A₁ A₂ E : ℝ} (hm : ∫ g, ω.w g ∂sunHaar 2 = m) (h1 : ∫ g, ω.w g * chiK 1 g ∂sunHaar 2 = A₁)
    (h2 : ∫ g, ω.w g * chiK 2 g ∂sunHaar 2 = A₂) (hE : ∫ g, ω.w g ^ 2 ∂sunHaar 2 - m ^ 2 - A₁ ^ 2 - A₂ ^ 2 ≤ E) :
    ∫ x, ((convW ω).w x - m ^ 2) ^ 2 ∂sunHaar 2 ≤ A₁ ^ 4 / 4 + A₂ ^ 4 / 9 + E ^ 2 := by
  have o := char_orthonormal openSU2CharacterStatements
  have c0 := ω.cont
  have x1 := continuous_chiK 1
  have x2 := continuous_chiK 2
  have o1 : ∫ g, chiK 1 g ∂sunHaar 2 = 0 := by simpa [chiK_zero] using o 1 0
  have o2 : ∫ g, chiK 2 g ∂sunHaar 2 = 0 := by simpa [chiK_zero] using o 2 0
  have o11 : ∫ g, chiK 1 g * chiK 1 g ∂sunHaar 2 = 1 := by simpa using o 1 1
  have o22 : ∫ g, chiK 2 g * chiK 2 g ∂sunHaar 2 = 1 := by simpa using o 2 2
  have o12 : ∫ g, chiK 1 g * chiK 2 g ∂sunHaar 2 = 0 := by simpa using o 1 2
  have o21 : ∫ g, chiK 2 g * chiK 1 g ∂sunHaar 2 = 0 := by simpa using o 2 1
  have one : ∫ _g : SUN 2, (1 : ℝ) ∂sunHaar 2 = 1 := by simp
  -- the remainder
  set v : SUN 2 → ℝ := fun g => ω.w g - m - A₁ * chiK 1 g - A₂ * chiK 2 g with hv
  have cv : Continuous v := ((c0.sub continuous_const).sub (continuous_const.mul x1)).sub (continuous_const.mul x2)
  have vc : ∀ g U, v (g * U * g⁻¹) = v U := fun g U => by simp only [hv, ω.conj, chiK_conj]
  have v0 : ∫ g, v g ∂sunHaar 2 = 0 := by
    have e : ∀ g, v g = 1 * ω.w g + (-m) * 1 + (-A₁) * chiK 1 g + (-A₂) * chiK 2 g := fun g => by simp only [hv]; ring
    simp only [e]
    rw [lin4 c0 continuous_const x1 x2, hm, one, o1, o2]; ring
  have v1 : ∫ g, v g * chiK 1 g ∂sunHaar 2 = 0 := by
    have e : ∀ g, v g * chiK 1 g = 1 * (ω.w g * chiK 1 g) + (-m) * chiK 1 g + (-A₁) * (chiK 1 g * chiK 1 g) + (-A₂) * (chiK 2 g * chiK 1 g) :=
      fun g => by simp only [hv]; ring
    simp only [e]
    rw [lin4, h1, o1, o11, o21]
    · ring
    all_goals fun_prop
  have v2 : ∫ g, v g * chiK 2 g ∂sunHaar 2 = 0 := by
    have e : ∀ g, v g * chiK 2 g = 1 * (ω.w g * chiK 2 g) + (-m) * chiK 2 g + (-A₁) * (chiK 1 g * chiK 2 g) + (-A₂) * (chiK 2 g * chiK 2 g) :=
      fun g => by simp only [hv]; ring
    simp only [e]
    rw [lin4, h2, o2, o12, o22]
    · ring
    all_goals fun_prop
  have vω : ∫ g, v g * ω.w g ∂sunHaar 2 = ∫ g, ω.w g ^ 2 ∂sunHaar 2 - m ^ 2 - A₁ ^ 2 - A₂ ^ 2 := by
    have e : ∀ g, v g * ω.w g = 1 * ω.w g ^ 2 + (-m) * ω.w g + (-A₁) * (ω.w g * chiK 1 g) + (-A₂) * (ω.w g * chiK 2 g) := fun g => by
      simp only [hv]; ring
    simp only [e]
    rw [lin4, hm, h1, h2]
    · ring
    all_goals fun_prop
  have vv : ∫ g, v g ^ 2 ∂sunHaar 2 ≤ E := by
    have e : ∀ g, v g ^ 2 = 1 * (v g * ω.w g) + (-m) * v g + (-A₁) * (v g * chiK 1 g) + (-A₂) * (v g * chiK 2 g) := fun g => by
      simp only [hv]; ring
    simp only [e]
    rw [lin4, v0, v1, v2, vω]
    · linarith
    all_goals fun_prop
  have vv0 : 0 ≤ ∫ g, v g ^ 2 ∂sunHaar 2 := integral_nonneg fun g => sq_nonneg _
  -- a class function against `ω`
  have key : ∀ f : SUN 2 → ℝ, Continuous f → (∀ g U, f (g * U * g⁻¹) = f U) → ∀ x, ∫ g, f g * ω.w (g⁻¹ * x) ∂sunHaar 2 =
      ∫ g, f g * v (g⁻¹ * x) ∂sunHaar 2 + m * ∫ g, f g ∂sunHaar 2 + A₁ * ((∫ g, f g * chiK 1 g ∂sunHaar 2) / 2 * chiK 1 x) +
        A₂ * ((∫ g, f g * chiK 2 g ∂sunHaar 2) / 3 * chiK 2 x) := fun f hf hc x => by
    have ci : Continuous fun g : SUN 2 => g⁻¹ * x := by fun_prop
    have e : ∀ g, f g * ω.w (g⁻¹ * x) = 1 * (f g * v (g⁻¹ * x)) + m * f g + A₁ * (f g * chiK 1 (g⁻¹ * x)) + A₂ * (f g * chiK 2 (g⁻¹ * x)) :=
      fun g => by simp only [hv]; ring
    simp only [e]
    rw [lin4, conv_left hf hc, conv_left hf hc]
    · norm_num
    all_goals fun_prop
  set ρ : SUN 2 → ℝ := fun x => ∫ g, v g * v (g⁻¹ * x) ∂sunHaar 2 with hρ
  have hτ : ∀ x, (convW ω).w x = m ^ 2 + A₁ ^ 2 / 2 * chiK 1 x + A₂ ^ 2 / 3 * chiK 2 x + ρ x := fun x => by
    rw [convW_w, key _ c0 ω.conj, conv_swap ω.conj, key _ cv vc, v0, v1, v2, hm, h1, h2]
    simp only [hρ]; ring
  have cρ : Continuous ρ := by
    have e : ρ = fun x => (convW ω).w x - (m ^ 2 + A₁ ^ 2 / 2 * chiK 1 x + A₂ ^ 2 / 3 * chiK 2 x) := funext fun x => by rw [hτ x]; ring
    rw [e]
    exact (convW ω).cont.sub ((continuous_const.add (continuous_const.mul x1)).add (continuous_const.mul x2))
  have hρE : ∀ x, |ρ x| ≤ E := fun x => by
    have cx : Continuous fun g : SUN 2 => v (g⁻¹ * x) := cv.comp (by fun_prop)
    have hinv : ∫ g, v (g⁻¹ * x) ^ 2 ∂sunHaar 2 = ∫ g, v g ^ 2 ∂sunHaar 2 := by
      rw [integral_inv_eq_self (fun g => v (g * x) ^ 2), integral_mul_right_eq_self (fun g => v g ^ 2)]
    calc |ρ x| ≤ ∫ g, |v g * v (g⁻¹ * x)| ∂sunHaar 2 := abs_integral_le_integral_abs
      _ ≤ ∫ g, (1 / 2 * v g ^ 2 + 1 / 2 * v (g⁻¹ * x) ^ 2 + 0 * 1 + 0 * 1) ∂sunHaar 2 := by
          refine integral_mono (int_c (cv.mul cx).abs) (int_c ?_) fun g => ?_
          · exact (((continuous_const.mul (cv.pow 2)).add (continuous_const.mul (cx.pow 2))).add continuous_const).add continuous_const
          · simp only
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (v g + v (g⁻¹ * x)), sq_nonneg (v g - v (g⁻¹ * x))]
      _ = ∫ g, v g ^ 2 ∂sunHaar 2 := by
          rw [lin4, hinv]
          · ring
          all_goals fun_prop
      _ ≤ E := vv
  have cτ := (convW ω).cont
  have τ1 : ∫ x, (convW ω).w x * chiK 1 x ∂sunHaar 2 = A₁ ^ 2 / 2 := by
    have h := cf_convW ω 1
    unfold cf at h
    rw [h1] at h
    push_cast at h
    linarith
  have τ2 : ∫ x, (convW ω).w x * chiK 2 x ∂sunHaar 2 = A₂ ^ 2 / 3 := by
    have h := cf_convW ω 2
    unfold cf at h
    rw [h2] at h
    push_cast at h
    linarith
  have r1 : ∫ x, ρ x * chiK 1 x ∂sunHaar 2 = 0 := by
    have e : ∀ x, ρ x * chiK 1 x = 1 * ((convW ω).w x * chiK 1 x) + (-m ^ 2) * chiK 1 x + (-(A₁ ^ 2 / 2)) * (chiK 1 x * chiK 1 x) +
        (-(A₂ ^ 2 / 3)) * (chiK 2 x * chiK 1 x) := fun x => by rw [hτ x]; ring
    simp only [e]
    rw [lin4, τ1, o1, o11, o21]
    · ring
    all_goals fun_prop
  have r2 : ∫ x, ρ x * chiK 2 x ∂sunHaar 2 = 0 := by
    have e : ∀ x, ρ x * chiK 2 x = 1 * ((convW ω).w x * chiK 2 x) + (-m ^ 2) * chiK 2 x + (-(A₁ ^ 2 / 2)) * (chiK 1 x * chiK 2 x) +
        (-(A₂ ^ 2 / 3)) * (chiK 2 x * chiK 2 x) := fun x => by rw [hτ x]; ring
    simp only [e]
    rw [lin4, τ2, o2, o12, o22]
    · ring
    all_goals fun_prop
  have hρ2 : ∫ x, ρ x ^ 2 ∂sunHaar 2 ≤ E ^ 2 := by
    have h := integral_mono (μ := sunHaar 2) (int_c (cρ.pow 2)) (integrable_const (E ^ 2)) fun x => by
      show ρ x ^ 2 ≤ E ^ 2
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hρE x) 2
    simpa using h
  -- the square of the sum, in two steps
  set q : SUN 2 → ℝ := fun x => A₁ ^ 2 / 2 * chiK 1 x + A₂ ^ 2 / 3 * chiK 2 x with hq
  have cq : Continuous q := (continuous_const.mul x1).add (continuous_const.mul x2)
  have q2 : ∫ x, q x ^ 2 ∂sunHaar 2 = A₁ ^ 4 / 4 + A₂ ^ 4 / 9 := by
    have e : ∀ x, q x ^ 2 = A₁ ^ 4 / 4 * (chiK 1 x * chiK 1 x) + A₂ ^ 4 / 9 * (chiK 2 x * chiK 2 x) +
        A₁ ^ 2 * A₂ ^ 2 / 3 * (chiK 1 x * chiK 2 x) + 0 * 1 := fun x => by simp only [hq]; ring
    simp only [e]
    rw [lin4, o11, o22, o12]
    · ring
    all_goals fun_prop
  have e : ∀ x, ((convW ω).w x - m ^ 2) ^ 2 = 1 * q x ^ 2 + 1 * ρ x ^ 2 + A₁ ^ 2 * (ρ x * chiK 1 x) + 2 * A₂ ^ 2 / 3 * (ρ x * chiK 2 x) := fun x => by
    rw [hτ x]; simp only [hq]; ring
  simp only [e]
  rw [lin4, q2, r1, r2]
  · linarith
  all_goals fun_prop

/-! ## The numbers for Wilson's weight -/

theorem J_one_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 64 / 25) :
    PatchGap.J 1 x ≤ 1 + x / 2 + x ^ 2 / 12 + x ^ 3 / 144 + x ^ 4 / 2880 + 11 / 864000 * x ^ 5 := by
  have hs := hasSum_J 1 x
  have hsum := hs.summable.sum_add_tsum_nat_add 5
  rw [hs.tsum_eq] at hsum
  rw [← hsum]
  have ht : ∀ k : ℕ, jt 1 (k + 5) x ≤ x ^ 5 / 86400 * (1 / 16) ^ k := by
    intro k
    induction k with
    | zero => unfold jt; norm_num [Nat.factorial]
    | succ k ih =>
      have e : jt 1 (k + 1 + 5) x = jt 1 (k + 5) x * (x / (((k : ℝ) + 6) * ((k : ℝ) + 7))) := by
        unfold jt
        rw [show k + 1 + 5 = (k + 5) + 1 by ring, show (k + 5) + 1 + 1 = (k + 5 + 1) + 1 by ring, Nat.factorial_succ (k + 5 + 1),
          Nat.factorial_succ (k + 5)]
        push_cast
        have : ((k + 5).factorial : ℝ) ≠ 0 := by positivity
        have : (k : ℝ) + 6 ≠ 0 := by positivity
        have : (k : ℝ) + 7 ≠ 0 := by positivity
        field_simp
        ring
      have h2 : x / (((k : ℝ) + 6) * ((k : ℝ) + 7)) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [e, show (1 / 16 : ℝ) ^ (k + 1) = (1 / 16) ^ k * (1 / 16) from pow_succ _ _, ← mul_assoc]
      exact mul_le_mul ih h2 (by positivity) (by positivity)
  have hg : Summable fun k : ℕ => x ^ 5 / 86400 * (1 / 16 : ℝ) ^ k := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h2 := ((summable_nat_add_iff 5).2 hs.summable).tsum_le_tsum ht hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h2
  have h3 : ∑ i ∈ Finset.range 5, jt 1 i x = 1 + x / 2 + x ^ 2 / 12 + x ^ 3 / 144 + x ^ 4 / 2880 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, jt]
    norm_num [Nat.factorial]
  have h4 : 0 ≤ x ^ 5 := by positivity
  rw [h3]
  norm_num at h2
  linarith

theorem J_one_lower {x : ℝ} (h0 : 0 ≤ x) : 1 + x / 2 + x ^ 2 / 12 ≤ PatchGap.J 1 x := by
  have hs := hasSum_J 1 x
  have h := hs.summable.sum_le_tsum (Finset.range 3) fun k _ => by unfold jt; positivity
  rw [hs.tsum_eq] at h
  refine le_trans (le_of_eq ?_) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, jt]
  norm_num [Nat.factorial]

/-- The remainder of the first two modes, for `s = (2β)² ≤ 16/25`. -/
theorem rest_small {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 16 / 25) :
    PatchGap.J 1 (4 * s) ≤ (103 / 100 + 4 * s * rA s ^ 2 + 9 * (s * rB s) ^ 2) * PatchGap.J 1 s ^ 2 := by
  have hr := ratios h0
  have ha := hr.a_ge
  have hb := hr.b_ge
  have a1 : (1 - s / 6 + s ^ 2 / 36 - s ^ 3 / 216) / 2 ≤ rA s := by
    have e : (1 - s / 6 + s ^ 2 / 36 - s ^ 3 / 216) / 2 * (6 + s) = 3 - s ^ 4 / 432 := by ring
    have h2 : 0 ≤ s ^ 4 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon (by linarith : 0 < 6 + s)]
  have b1 : (1 - s / 4) / 6 ≤ rB s := by
    have e : (1 - s / 4) / 6 * (6 + 3 / 2 * s) = 1 - s ^ 2 / 16 := by ring
    have h2 : 0 ≤ s ^ 2 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon (by linarith : 0 < 6 + 3 / 2 * s)]
  have p2 : s ^ 2 ≤ 16 / 25 * s := by rw [sq]; exact mul_le_mul_of_nonneg_right h1 h0
  have s2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hk : ∀ k : ℕ, s ^ (k + 2) ≤ (16 / 25) ^ k * s ^ 2 := fun k => by
    rw [pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) s2
  have p3 : s ^ 3 ≤ (16 / 25) ^ 1 * s ^ 2 := hk 1
  have p4 : s ^ 4 ≤ (16 / 25) ^ 2 * s ^ 2 := hk 2
  have p5 : s ^ 5 ≤ (16 / 25) ^ 3 * s ^ 2 := hk 3
  have p6 : s ^ 6 ≤ (16 / 25) ^ 4 * s ^ 2 := hk 4
  have p7 : s ^ 7 ≤ (16 / 25) ^ 5 * s ^ 2 := hk 5
  norm_num at p3 p4 p5 p6 p7
  have a0 : 0 ≤ (1 - s / 6 + s ^ 2 / 36 - s ^ 3 / 216) / 2 := by linarith
  have a2 : 1 - s / 3 + s ^ 2 / 12 - s ^ 3 / 54 ≤ 4 * rA s ^ 2 := by
    have h2 := pow_le_pow_left₀ a0 a1 2
    have h3 : 0 ≤ s ^ 4 := by positivity
    have h4 : s ^ 5 ≤ 16 / 25 * s ^ 4 := by rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right h1 h3
    have h5 : 0 ≤ s ^ 6 := by positivity
    have e : 4 * ((1 - s / 6 + s ^ 2 / 36 - s ^ 3 / 216) / 2) ^ 2 =
        1 - s / 3 + s ^ 2 / 12 - s ^ 3 / 54 + (3 * s ^ 4 / 1296 - 2 * s ^ 5 / 7776 + s ^ 6 / 46656) := by ring
    linarith
  have b2 : (1 - s / 2) / 4 ≤ 9 * rB s ^ 2 := by
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ (1 - s / 4) / 6) b1 2
    nlinarith [sq_nonneg s]
  set P : ℝ := 103 / 100 + s - s ^ 2 / 12 - s ^ 3 / 24 - s ^ 4 / 54 with hP
  set Q : ℝ := 1 + s + 5 / 12 * s ^ 2 + s ^ 3 / 12 with hQ
  have hPle : P ≤ 103 / 100 + 4 * s * rA s ^ 2 + 9 * (s * rB s) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left a2 h0
    have h3 := mul_le_mul_of_nonneg_left b2 (sq_nonneg s)
    rw [hP]
    linarith [show s * (1 - s / 3 + s ^ 2 / 12 - s ^ 3 / 54) = s - s ^ 2 / 3 + s ^ 3 / 12 - s ^ 4 / 54 by ring,
      show s ^ 2 * ((1 - s / 2) / 4) = s ^ 2 / 4 - s ^ 3 / 8 by ring, show s * (4 * rA s ^ 2) = 4 * s * rA s ^ 2 by ring,
      show s ^ 2 * (9 * rB s ^ 2) = 9 * (s * rB s) ^ 2 by ring]
  have hQle : Q ≤ PatchGap.J 1 s ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) (J_one_lower h0) 2
    have h3 : 0 ≤ s ^ 4 := by positivity
    rw [hQ]
    linarith [show (1 + s / 2 + s ^ 2 / 12) ^ 2 = 1 + s + 5 / 12 * s ^ 2 + s ^ 3 / 12 + s ^ 4 / 144 by ring]
  have hP0 : 0 ≤ P := by rw [hP]; linarith
  refine (J_one_upper (by linarith) (by linarith)).trans (le_trans ?_ (mul_le_mul hPle hQle (by rw [hQ]; positivity) (hP0.trans hPle)))
  have e : P * Q = 103 / 100 + (203 / 100) * s + (103 / 100 * (5 / 12) + 1 - 1 / 12) * s ^ 2 +
      (103 / 1200 + 5 / 12 - 1 / 12 - 1 / 24) * s ^ 3 + (1 / 12 - 5 / 144 - 1 / 24 - 1 / 54) * s ^ 4 -
      (1 / 144 + 5 / 288 + 1 / 54) * s ^ 5 - (1 / 288 + 5 / 648) * s ^ 6 - 1 / 648 * s ^ 7 := by rw [hP, hQ]; ring
  rw [e]
  have q : 1 + 4 * s / 2 + (4 * s) ^ 2 / 12 + (4 * s) ^ 3 / 144 + (4 * s) ^ 4 / 2880 + 11 / 864000 * (4 * s) ^ 5 =
      1 + 2 * s + 4 / 3 * s ^ 2 + 4 / 9 * s ^ 3 + 4 / 45 * s ^ 4 + 176 / 13500 * s ^ 5 := by ring
  rw [q]
  linarith

/-- The number that decides the entry: below `1/14`. -/
theorem entry_number {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 16 / 25) :
    4 * (s * rA s ^ 2) ^ 2 + 9 * (s * rB s) ^ 4 + (3 / 100) ^ 2 < 1 / 14 := by
  have hr := ratios h0
  have ha := hr.a_le'
  have ha0 := hr.a0
  have hb0 := hr.b0
  have h2 : s * rA s ^ 2 ≤ 132 / 1000 := by
    have h3 : 0 ≤ rA s * (12 + 3 * s) := by positivity
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 ha 2) h0
    have h5 : s * (6 + s / 2) ^ 2 ≤ 132 / 1000 * (12 + 3 * s) ^ 2 := by nlinarith [sq_nonneg s, mul_nonneg h0 (sq_nonneg s)]
    have h6 : 0 < (12 + 3 * s) ^ 2 := by positivity
    have h7 : s * rA s ^ 2 * (12 + 3 * s) ^ 2 ≤ 132 / 1000 * (12 + 3 * s) ^ 2 := by
      calc _ = s * (rA s * (12 + 3 * s)) ^ 2 := by ring
        _ ≤ _ := h4.trans h5
    exact le_of_mul_le_mul_right h7 h6
  have h3 : s * rB s ≤ 964 / 10000 := by nlinarith [hr.e1, hr.a_ge]
  have h4 : 0 ≤ s * rA s ^ 2 := by positivity
  have h5 : 0 ≤ s * rB s := by positivity
  have h6 := pow_le_pow_left₀ h4 h2 2
  have h7 := pow_le_pow_left₀ h5 h3 4
  norm_num at h6 h7 ⊢
  linarith

/-! ## The entry -/

theorem wilson_moments (K : ℝ) : ∫ g, Real.exp (K * halfReTr g) ∂sunHaar 2 = PatchGap.J 1 (K ^ 2 / 4) ∧
    ∫ g, Real.exp (K * halfReTr g) * chiK 1 g ∂sunHaar 2 = K * PatchGap.J 2 (K ^ 2 / 4) ∧
    ∫ g, Real.exp (K * halfReTr g) * chiK 2 g ∂sunHaar 2 = 3 * (K ^ 2 / 4) * PatchGap.J 3 (K ^ 2 / 4) := by
  have he : ‖(1 : ℍ[ℝ])‖ = 1 := norm_one
  have hq : ∀ g, ⟪(1 : ℍ[ℝ]), qu g⟫_ℝ = halfReTr g := fun g => by rw [← qu_re, Quaternion.inner_def]; simp
  have hf : ∀ g, ⟪K • (1 : ℍ[ℝ]), qu g⟫_ℝ = K * halfReTr g := fun g => by rw [real_inner_smul_left, hq]
  have hn : ‖K • (1 : ℍ[ℝ])‖ ^ 2 = K ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hi : ⟪K • (1 : ℍ[ℝ]), (1 : ℍ[ℝ])⟫_ℝ = K := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  obtain ⟨M0, M1, M2, -, -⟩ := RH.PatchGap.moments spin_qu he (K • (1 : ℍ[ℝ]))
  simp only [Mo, hq, hf, hn, hi, pow_zero, one_mul, pow_one] at M0 M1 M2
  have ce : Continuous fun g : SUN 2 => Real.exp (K * halfReTr g) := Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr)
  have ch : Continuous (halfReTr : SUN 2 → ℝ) := continuous_halfReTr
  refine ⟨M0, ?_, ?_⟩
  · have e : ∀ g, Real.exp (K * halfReTr g) * chiK 1 g = 2 * (halfReTr g * Real.exp (K * halfReTr g)) := fun g => by rw [halfReTr_eq_chi]; ring
    simp only [e]
    rw [integral_const_mul, M1]; ring
  · have e : ∀ g, Real.exp (K * halfReTr g) * chiK 2 g = 4 * (halfReTr g ^ 2 * Real.exp (K * halfReTr g)) + (-1) * Real.exp (K * halfReTr g) + 0 * 1 + 0 * 1 := fun g => by
      have h1 := two_halfReTr_mul_chiK 0 g
      rw [chiK_zero, zero_add, zero_add, halfReTr_eq_chi] at h1
      linear_combination (-Real.exp (K * halfReTr g)) * h1
    simp only [e]
    rw [lin4, M2, M0]
    · have h2 := J_rec 1 (K ^ 2 / 4)
      push_cast at h2
      linarith
    all_goals fun_prop

/-- **For `β ≤ 2/5` the first blocking step enters the region of the gap.** -/
theorem entered_one' {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / 5) : Entered (mkStep (wilson 2 hβ)) := by
  set ω := powW (wilson 2 hβ) with hω
  set K := 4 * β with hK
  set s := K ^ 2 / 4 with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 16 / 25 := by rw [hs, hK]; nlinarith
  set c := Real.exp (-K) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hw : ∀ g, ω.w g = c * Real.exp (K * halfReTr g) := fun g => by rw [hω, powW_wilson, wilson_w]; rfl
  obtain ⟨m0, m1, m2⟩ := wilson_moments K
  have hJ : 0 < PatchGap.J 1 s := J_pos 1 hs0
  have e2 : PatchGap.J 2 s = rA s * PatchGap.J 1 s := (div_mul_cancel₀ _ hJ.ne').symm
  have e3 : PatchGap.J 3 s = rB s * PatchGap.J 1 s := (div_mul_cancel₀ _ hJ.ne').symm
  have w0 : ∫ g, ω.w g ∂sunHaar 2 = c * PatchGap.J 1 s := by simp only [hw]; rw [integral_const_mul, m0]
  have w1 : ∫ g, ω.w g * chiK 1 g ∂sunHaar 2 = c * PatchGap.J 1 s * (K * rA s) := by
    simp only [hw, mul_assoc]; rw [integral_const_mul, m1, e2]; ring
  have w2 : ∫ g, ω.w g * chiK 2 g ∂sunHaar 2 = c * PatchGap.J 1 s * (3 * (s * rB s)) := by
    simp only [hw, mul_assoc]; rw [integral_const_mul, m2, e3]; ring
  have w3 : ∫ g, ω.w g ^ 2 ∂sunHaar 2 = c ^ 2 * PatchGap.J 1 (4 * s) := by
    have e : ∀ g, ω.w g ^ 2 = c ^ 2 * Real.exp ((2 * K) * halfReTr g) := fun g => by
      rw [hw, mul_pow, ← Real.exp_nat_mul (K * halfReTr g) 2, show ((2 : ℕ) : ℝ) * (K * halfReTr g) = 2 * K * halfReTr g by push_cast; ring]
    simp only [e]
    rw [integral_const_mul, (wilson_moments (2 * K)).1, show (2 * K) ^ 2 / 4 = 4 * s by rw [hs]; ring]
  have hE : ∫ g, ω.w g ^ 2 ∂sunHaar 2 - (c * PatchGap.J 1 s) ^ 2 - (c * PatchGap.J 1 s * (K * rA s)) ^ 2 - (c * PatchGap.J 1 s * (3 * (s * rB s))) ^ 2 ≤
      3 / 100 * (c * PatchGap.J 1 s) ^ 2 := by
    rw [w3]
    have h1 := mul_le_mul_of_nonneg_left (rest_small hs0 hs1) (sq_nonneg c)
    have h2 : K ^ 2 = 4 * s := by rw [hs]; ring
    have e : c ^ 2 * ((103 / 100 + 4 * s * rA s ^ 2 + 9 * (s * rB s) ^ 2) * PatchGap.J 1 s ^ 2) = 3 / 100 * (c * PatchGap.J 1 s) ^ 2 + (c * PatchGap.J 1 s) ^ 2 +
        (c * PatchGap.J 1 s * (K * rA s)) ^ 2 + (c * PatchGap.J 1 s * (3 * (s * rB s))) ^ 2 := by
      rw [show (c * PatchGap.J 1 s * (K * rA s)) ^ 2 = (c * PatchGap.J 1 s) ^ 2 * K ^ 2 * rA s ^ 2 by ring, h2]; ring
    linarith
  have hD := two_modes ω w0 w1 w2 hE
  set M := c * PatchGap.J 1 s with hM
  have hM0 : 0 < M := by positivity
  have hD' : (M * (K * rA s)) ^ 4 / 4 + (M * (3 * (s * rB s))) ^ 4 / 9 + (3 / 100 * M ^ 2) ^ 2 =
      M ^ 4 * (4 * (s * rA s ^ 2) ^ 2 + 9 * (s * rB s) ^ 4 + (3 / 100) ^ 2) := by
    have h2 : K ^ 4 = 16 * s ^ 2 := by rw [hs]; ring
    rw [show (M * (K * rA s)) ^ 4 = M ^ 4 * K ^ 4 * rA s ^ 4 by ring, h2]; ring
  rw [hD'] at hD
  have hnum := mul_lt_mul_of_pos_left (entry_number hs0 hs1) (by positivity : 0 < M ^ 4)
  have d2 : ∀ x, |(convW (convW ω)).w x - (M ^ 2) ^ 2| ≤ M ^ 4 * (4 * (s * rA s ^ 2) ^ 2 + 9 * (s * rB s) ^ 4 + (3 / 100) ^ 2) := fun x => by
    have h3 := conv_dev (convW ω) hD x
    rwa [integral_convW, w0] at h3
  refine entered_of_floor ((lt_div_iff₀ (PlaqWeight.w_pos _ _)).2 ?_)
  have b1 := (abs_le.1 (d2 (exists_min (mkStep (wilson 2 hβ))).choose)).1
  have b2 := (abs_le.1 (d2 (exists_max (mkStep (wilson 2 hβ))).choose)).2
  show 13 / 15 * (convW (convW ω)).w _ < (convW (convW ω)).w _
  have e4 : (M ^ 2) ^ 2 = M ^ 4 := by ring
  rw [e4] at b1 b2
  linarith

open Classical in
/-- **At most one step before the entry for `β ≤ 2/5`.** -/
theorem blockSteps_le_one' {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / 5) : blockSteps hβ ≤ 1 := Nat.find_min' _ (entered_one' hβ h)

/-- Exactly one for `1/9 ≤ β ≤ 2/5`: the statements below are not empty there. -/
theorem blockSteps_eq_one' {β : ℝ} (hβ : 0 ≤ β) (h : 1 / 9 ≤ β) (h' : β ≤ 2 / 5) : blockSteps hβ = 1 := by
  refine le_antisymm (blockSteps_le_one' hβ h') (Nat.one_le_iff_ne_zero.2 fun h0 => not_entered_wilson hβ h ?_)
  have := entered_blockSteps hβ
  rwa [h0] at this

/-- **The statement of `OneStepAbove` on the couplings `0 ≤ β ≤ 2/5`**, with one `κ`. -/
theorem oneStep_upto_two_fifths :
    ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
      ∀ (β : ℝ) (hβ : 0 ≤ β), β ≤ 2 / 5 → ∀ i, i < blockSteps hβ →
        ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ)) (mkIter (i + 1) (wilson 2 hβ)) (1 - η (blockSteps hβ - 1 - i)) N := by
  obtain ⟨f, hf, h⟩ := last_doubling
  refine ⟨fun j => if j = 0 then 1 - f else 0, min f 1, lt_min hf one_pos, fun j => by dsimp only; split_ifs <;> linarith, fun k => ?_,
    fun β hβ hβ2 i hi => ?_⟩
  · cases k with
    | zero => simp
    | succ k => rw [Finset.prod_range_succ']; simp
  · have h1 := blockSteps_le_one' hβ hβ2
    obtain rfl : i = 0 := by omega
    have hβ14 : 1 / 14 < β := by
      by_contra hcon
      exact oneStep_vacuous hβ (not_lt.1 hcon) 0 hi
    refine ⟨4, ?_⟩
    rw [show blockSteps hβ - 1 - 0 = 0 by omega, mkIter_succ, mkIter_zero]
    simp only [if_true, sub_sub_cancel]
    exact h β hβ hβ14.le hβ2

/-- **The statement of `MoveRateAbove` on the couplings `0 ≤ β ≤ 2/5`**, every step included, with one `κ`. -/
theorem moveRate_upto_two_fifths :
    ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
      ∀ (β : ℝ) (hβ : 0 ≤ β), β ≤ 2 / 5 → ∀ i, i < blockSteps hβ →
        ∃ N : ℕ, MoveRateAt (mkIter i (wilson 2 hβ)) (1 - η (blockSteps hβ - 1 - i)) N := by
  obtain ⟨η, κ, hκ, hη, hp, h⟩ := oneStep_upto_two_fifths
  refine ⟨η, κ, hκ, hη, hp, fun β hβ hβ2 i hi => ?_⟩
  obtain ⟨N, hN⟩ := h β hβ hβ2 i hi
  refine ⟨N, (moveRateAt_iff _ _ _).2 fun m _ _ hm δ hδ hr => ?_⟩
  have e : 2 * m / 2 = m := by omega
  have : NeZero (2 * m / 2) := ⟨by rw [e]; exact NeZero.ne m⟩
  refine hN (2 * m) (by omega) δ hδ ?_
  have hr' : RatioAt (mkIter (i + 1) (wilson 2 hβ)) (2 * m / 2) (Real.exp (-δ)) := by
    rw [e, mkIter_succ]; exact fun _ => hr
  exact hr' this

end RH.FixedBox

#print axioms RH.FixedBox.two_modes
#print axioms RH.FixedBox.entered_one'
#print axioms RH.FixedBox.blockSteps_eq_one'
#print axioms RH.FixedBox.oneStep_upto_two_fifths
#print axioms RH.FixedBox.moveRate_upto_two_fifths
