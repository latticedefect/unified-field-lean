import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.WeylClass
import Vendor.Whole.Dec25.SpectralWeight.WilsonInfluence

/-!
# The one-link weight of `SU(2)` in a field, and its ratios

`J j s = ∑ s^k/(k! (k + j)!)`, so `J 1 (r²/4) = 2 I₁(r)/r`. `a, b, c, d` are the ratios of `J 2, J 3, J 4, J 5` to `J 1`.

* `hasDerivAt_J`: the derivative of `J j` is `J (j + 1)`; `J_rec`: `J j = (j + 1) J (j+1) + s J (j+2)`.
* `ratio_facts`: `b ≤ a²` (log-concavity in `s`), `a² - b ≤ 1/12`, `√s a ≤ 1/2`, and the bound of the fourth moment.
* **`J_le_exp`, `J_ge_exp`**: `J 1 (s + w) = J 1 s · e^{a w}` up to a factor between `1 - w²/24` and `1`.
* **`haar_exp`**: `∫ e^{r ½ Re tr U} dU = J 1 (r²/4)`, by `weyl_class_native` (Seth) and one integration by parts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory StatementsV3 Filter Topology Nat
open YMCentre.Compactified (halfReTr)
open YMCentre.Toy2D

/-! ## The series -/

def jt (j k : ℕ) (s : ℝ) : ℝ := s ^ k / ((k ! : ℝ) * ((k + j)! : ℝ))

def J (j : ℕ) (s : ℝ) : ℝ := ∑' k, jt j k s

theorem fact_ge_one (n : ℕ) : (1 : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)

theorem jt_abs_le (j k : ℕ) (s : ℝ) : ‖jt j k s‖ ≤ |s| ^ k / (k ! : ℝ) := by
  have h1 := fact_ge_one (k + j)
  have h2 := fact_ge_one k
  unfold jt
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k ! : ℝ) * ((k + j)! : ℝ))]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_right (by positivity) h1)

theorem summable_jt (j : ℕ) (s : ℝ) : Summable fun k => jt j k s :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |s|) fun k => jt_abs_le j k s

theorem hasSum_J (j : ℕ) (s : ℝ) : HasSum (fun k => jt j k s) (J j s) := (summable_jt j s).hasSum

def jt' (j k : ℕ) (s : ℝ) : ℝ := (k : ℝ) * s ^ (k - 1) / ((k ! : ℝ) * ((k + j)! : ℝ))

theorem jt'_succ (j k : ℕ) (s : ℝ) : jt' j (k + 1) s = jt (j + 1) k s := by
  unfold jt' jt
  rw [Nat.add_sub_cancel, Nat.factorial_succ, show k + 1 + j = k + (j + 1) by ring]
  push_cast
  have h2 := fact_ge_one k
  have h1 := fact_ge_one (k + (j + 1))
  field_simp

theorem hasDerivAt_J (j : ℕ) (s : ℝ) : HasDerivAt (J j) (J (j + 1) s) s := by
  set R := |s| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hs : s ∈ Metric.ball (0 : ℝ) R := by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
  have hu : Summable fun k : ℕ => (k : ℝ) * R ^ (k - 1) / (k ! : ℝ) := by
    refine (summable_nat_add_iff 1).1 ((Real.summable_pow_div_factorial R).congr fun k => ?_)
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have h2 := fact_ge_one k
    field_simp
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k => jt j k) (g' := fun k => jt' j k) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun k y _ => ?_) (fun k y hy => ?_) hs (summable_jt j s) hs
  · have e : ∑' k, jt' j k s = J (j + 1) s := by
      have hsum : Summable fun k => jt' j k s := (summable_nat_add_iff 1).1
        ((summable_jt (j + 1) s).congr fun k => (jt'_succ j k s).symm)
      rw [hsum.tsum_eq_zero_add]
      have h0 : jt' j 0 s = 0 := by simp [jt']
      rw [h0, zero_add]
      exact tsum_congr fun k => jt'_succ j k s
    rw [e] at h
    exact h
  · unfold jt jt'
    exact (hasDerivAt_pow k y).div_const _
  · have hy' : |y| ≤ R := by rw [← Real.norm_eq_abs]; exact (mem_ball_zero_iff.1 hy).le
    have h1 := fact_ge_one (k + j)
    have h2 := fact_ge_one k
    unfold jt'
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < (k ! : ℝ) * ((k + j)! : ℝ))]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (le_mul_of_one_le_right (by positivity) h1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' _) (by positivity)

theorem continuous_J (j : ℕ) : Continuous (J j) := continuous_iff_continuousAt.2 fun s => (hasDerivAt_J j s).continuousAt

theorem J_rec (j : ℕ) (s : ℝ) : J j s = ((j : ℝ) + 1) * J (j + 1) s + s * J (j + 2) s := by
  have h1 := (hasSum_J (j + 1) s).mul_left ((j : ℝ) + 1)
  have h2 : HasSum (fun k : ℕ => (k : ℝ) * jt (j + 1) k s) (s * J (j + 2) s) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine ((hasSum_J (j + 2) s).mul_left s).congr_fun fun k => ?_
    unfold jt
    rw [Nat.factorial_succ, show k + 1 + (j + 1) = k + (j + 2) by ring]
    push_cast
    have e2 := fact_ge_one k
    have e1 := fact_ge_one (k + (j + 2))
    field_simp
    ring
  refine ((h1.add h2).congr_fun fun k => ?_).unique (hasSum_J j s) |>.symm
  unfold jt
  rw [show k + (j + 1) = (k + j) + 1 by ring, Nat.factorial_succ]
  push_cast
  have e2 := fact_ge_one k
  have e1 := fact_ge_one (k + j)
  field_simp
  ring

theorem J_pos (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < J j s := by
  have h0 : 0 < jt j 0 s := by unfold jt; positivity
  exact h0.trans_le ((summable_jt j s).le_tsum 0 fun k _ => by unfold jt; positivity)

theorem J_succ_le (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : ((j : ℝ) + 1) * J (j + 1) s ≤ J j s := by
  rw [J_rec j s]
  exact le_add_of_nonneg_right (mul_nonneg hs (J_pos (j + 2) hs).le)

theorem J_one_zero : J 1 0 = 1 := by
  have h := hasSum_single (f := fun k => jt 1 k 0) 0 fun k hk => by unfold jt; rw [zero_pow hk, zero_div]
  have e : jt 1 0 0 = 1 := by unfold jt; norm_num
  rw [e] at h
  exact h.tsum_eq

/-! ## The ratios -/

def rA (s : ℝ) : ℝ := J 2 s / J 1 s
def rB (s : ℝ) : ℝ := J 3 s / J 1 s
def rC (s : ℝ) : ℝ := J 4 s / J 1 s
def rD (s : ℝ) : ℝ := J 5 s / J 1 s

structure Ratios (s a b c d : ℝ) : Prop where
  s0 : 0 ≤ s
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  e1 : 1 = 2 * a + s * b
  e2 : a = 3 * b + s * c
  e3 : b = 4 * c + s * d
  cb : 4 * c ≤ b
  dc : 5 * d ≤ c

theorem ratios {s : ℝ} (hs : 0 ≤ s) : Ratios s (rA s) (rB s) (rC s) (rD s) := by
  have h1 := J_pos 1 hs
  have p := fun j => (J_pos j hs).le
  have r1 := J_rec 1 s
  have r2 := J_rec 2 s
  have r3 := J_rec 3 s
  have r4 := J_succ_le 3 hs
  have r5 := J_succ_le 4 hs
  norm_num at r1 r2 r3 r4 r5
  refine ⟨hs, div_nonneg (p 2) h1.le, div_nonneg (p 3) h1.le, div_nonneg (p 4) h1.le, div_nonneg (p 5) h1.le, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rA rB; field_simp; linarith
  · unfold rA rB rC; field_simp; linarith
  · unfold rB rC rD; field_simp; linarith
  · unfold rB rC; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right r4 h1.le
  · unfold rC rD; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right r5 h1.le

namespace Ratios

variable {s a b c d : ℝ} (h : Ratios s a b c d)

include h

theorem a_le : a ≤ 1 / 2 := by nlinarith [h.e1, mul_nonneg h.s0 h.b0]

theorem b_le : 3 * b ≤ a := by nlinarith [h.e2, mul_nonneg h.s0 h.c0]

/-- `b ≥ 1/(6 + 3 s/2)`. -/
theorem b_ge : 1 ≤ b * (6 + 3 / 2 * s) := by nlinarith [h.e1, h.e2, mul_le_mul_of_nonneg_left h.cb h.s0]

theorem a_ge : 3 ≤ a * (6 + s) := by nlinarith [h.e1, mul_le_mul_of_nonneg_left h.b_le h.s0]

/-- `a ≤ (6 + s/2)/(12 + 3 s)`. -/
theorem a_le' : a * (12 + 3 * s) ≤ 6 + s / 2 := by
  have h1 := mul_le_mul_of_nonneg_left h.b_ge h.s0
  have h2 := h.s0
  nlinarith [h.e1]

/-- **Log-concavity**: `b ≤ a²` for `s ≤ 3`. -/
theorem b_le_sq (hs : s ≤ 3) : b ≤ a ^ 2 := by
  have h1 : 1 / 3 ≤ a := by nlinarith [h.a_ge, h.s0, h.a0]
  nlinarith [h.b_le, h.a0]

theorem sq_sub_le : a ^ 2 - b ≤ 1 / 12 := by
  have hs := h.s0
  have hb := h.b_ge
  have ea : a = (1 - s * b) / 2 := by linarith [h.e1]
  have hD : 0 < 6 + 3 / 2 * s := by positivity
  have h1 := h.a_le'
  have h2 := h.a0
  -- `a ≤ A := (6 + s/2)/(12 + 3 s)`, `b ≥ B := 1/(6 + 3 s/2)`, `A² - B ≤ 1/12`
  have h3 : a ≤ (6 + s / 2) / (12 + 3 * s) := by rw [le_div_iff₀ (by positivity)]; exact h1
  have h4 : 1 / (6 + 3 / 2 * s) ≤ b := by rw [div_le_iff₀ hD]; exact hb
  have h5 : a ^ 2 ≤ ((6 + s / 2) / (12 + 3 * s)) ^ 2 := pow_le_pow_left₀ h2 h3 2
  have h6 : ((6 + s / 2) / (12 + 3 * s)) ^ 2 - 1 / (6 + 3 / 2 * s) ≤ 1 / 12 := by
    rw [div_pow, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg hs 2, pow_nonneg hs 3, hs]
  linarith

/-- The mean in a field `2 r`: `r a ≤ 1/2` for `r ≤ 11/10`. -/
theorem mean_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 11 / 10) (hs : s = r ^ 2) : r * a ≤ 1 / 2 := by
  have h1 := mul_le_mul_of_nonneg_left h.a_le' hr0
  rw [hs] at h1
  have h2 : r * (6 + r ^ 2 / 2) ≤ 1 / 2 * (12 + 3 * r ^ 2) := by nlinarith [mul_nonneg hr0 hr0, sq_nonneg (r - 1)]
  have h3 : 0 < 12 + 3 * r ^ 2 := by positivity
  exact le_of_mul_le_mul_right (by nlinarith) h3

/-- The mean in a field `2 r ≤ 2` is at most `9/20`. -/
theorem mean_le' {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) (hs : s = r ^ 2) : r * a ≤ 9 / 20 := by
  have h1 := mul_le_mul_of_nonneg_left h.a_le' hr0
  rw [hs] at h1
  have h2 : r * (6 + r ^ 2 / 2) ≤ 9 / 20 * (12 + 3 * r ^ 2) := by
    nlinarith [mul_nonneg hr0 hr0, sq_nonneg (r - 1), mul_nonneg (sub_nonneg.2 hr) (sq_nonneg r), mul_nonneg (sub_nonneg.2 hr) hr0]
  have h3 : 0 < 12 + 3 * r ^ 2 := by positivity
  exact le_of_mul_le_mul_right (by nlinarith) h3

/-- **The bound of the variance.** -/
theorem var_le (hs : s ≤ 3) {X : ℝ} (hX : 0 ≤ X) : a / 2 + X / 4 * (b - a ^ 2) ≤ 1 / 4 := by
  nlinarith [h.a_le, mul_nonneg hX (sub_nonneg.2 (h.b_le_sq hs))]

theorem third_le (hs : s ≤ 5 / 4) : c - 2 * a * b + a ^ 3 ≤ 0 := by
  have hs0 := h.s0
  have hD : 0 < 6 + 3 / 2 * s := by positivity
  have h1 : 1 / (6 + 3 / 2 * s) ≤ b := by rw [div_le_iff₀ hD]; exact h.b_ge
  set B := 1 / (6 + 3 / 2 * s) with hB
  have hB0 : 0 < B := by positivity
  have hBe : B * (6 + 3 / 2 * s) = 1 := by rw [hB]; field_simp
  have ea : a = (1 - s * b) / 2 := by linarith [h.e1]
  have hsb : s * b ≤ 1 := by nlinarith [h.e1, h.a0]
  -- `g x = x/4 - x (1 - s x) + (1 - s x)³/8` decreases from `B` to `b`
  have h2 : c - 2 * a * b + a ^ 3 ≤ b / 4 - b * (1 - s * b) + (1 - s * b) ^ 3 / 8 := by
    rw [ea]; nlinarith [h.cb]
  have hb6 : b ≤ 1 / 6 := by nlinarith [h.b_le, h.a_le]
  have h3 : b / 4 - b * (1 - s * b) + (1 - s * b) ^ 3 / 8 ≤ B / 4 - B * (1 - s * B) + (1 - s * B) ^ 3 / 8 := by
    have h4 : (1 - s * b) ^ 3 ≤ (1 - s * B) ^ 3 := pow_le_pow_left₀ (by linarith) (by nlinarith) 3
    have h5 : b / 4 - b * (1 - s * b) ≤ B / 4 - B * (1 - s * B) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (by nlinarith : 0 ≤ 3 / 4 - s * (b + B))]
    linarith
  have h6 : B / 4 - B * (1 - s * B) + (1 - s * B) ^ 3 / 8 ≤ 0 := by
    have e : 1 - s * B = B * (6 + s / 2) := by linear_combination -hBe
    rw [e]
    have e2 : B / 4 - B * (B * (6 + s / 2)) + (B * (6 + s / 2)) ^ 3 / 8 =
        B ^ 3 * ((6 + 3 / 2 * s) ^ 2 / 4 - (6 + s / 2) * (6 + 3 / 2 * s) + (6 + s / 2) ^ 3 / 8) := by
      have : B / 4 = B ^ 3 * ((6 + 3 / 2 * s) ^ 2 / 4) := by
        linear_combination (-(B / 4) * (B * (6 + 3 / 2 * s) + 1)) * hBe
      have h' : B * (B * (6 + s / 2)) = B ^ 3 * ((6 + s / 2) * (6 + 3 / 2 * s)) := by
        linear_combination (-(B * (B * (6 + s / 2)))) * hBe
      rw [this, h']; ring
    rw [e2]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    nlinarith [mul_nonneg hs0 hs0, mul_nonneg (mul_nonneg hs0 hs0) hs0]
  linarith

theorem fourth_le (hs : s ≤ 5 / 4) : d - 4 * a * c + 6 * a ^ 2 * b - 3 * a ^ 4 ≤ 1 / 100 := by
  have hs0 := h.s0
  have ha1 : 2 / 5 ≤ a := by nlinarith [h.a_ge, h.a0]
  have ha2 := h.a_le
  have hc : b ≤ 17 / 4 * c := by nlinarith [h.e3, h.dc, h.d0, h.c0]
  have hb := h.b_le
  have h1 : d - 4 * a * c ≤ b * (4 / 17) * (1 / 5 - 4 * a) := by
    have : d ≤ c / 5 := by linarith [h.dc]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 17 / 4 * c - b) (by linarith : 0 ≤ 4 * a - 1 / 5)]
  have h2 : b * (4 / 17 * (1 / 5 - 4 * a) + 6 * a ^ 2) ≤ a / 3 * (4 / 17 * (1 / 5 - 4 * a) + 6 * a ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have h3 : a / 3 * (4 / 17 * (1 / 5 - 4 * a) + 6 * a ^ 2) - 3 * a ^ 4 ≤ 1 / 100 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2), sq_nonneg (a ^ 2), sq_nonneg (a - 1 / 2), sq_nonneg (a ^ 2 - 1 / 5),
      sq_nonneg (a ^ 2 - a / 3), mul_nonneg h.a0 (mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2))]
  nlinarith

/-- **The bound of the fourth central moment**, `X ≤ 4 s` the square of the component of the field. -/
theorem fourth (hs : s ≤ 5 / 4) {X : ℝ} (hX : 0 ≤ X) (hX' : X ≤ 4 * s) :
    3 / 4 * b + 3 / 4 * X * (c - 2 * a * b + a ^ 3) + X ^ 2 / 16 * (d - 4 * a * c + 6 * a ^ 2 * b - 3 * a ^ 4) ≤ 1 / 8 := by
  have hs0 := h.s0
  have h1 : 3 / 4 * X * (c - 2 * a * b + a ^ 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.third_le hs)
  have h2 : X ^ 2 / 16 * (d - 4 * a * c + 6 * a ^ 2 * b - 3 * a ^ 4) ≤ s ^ 2 / 100 := by
    have h3 : X ^ 2 / 16 ≤ s ^ 2 := by nlinarith
    have h4 := h.fourth_le hs
    calc _ ≤ X ^ 2 / 16 * (1 / 100) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := by linarith
  have h5 : b * (6 + s) ≤ 1 := by nlinarith [h.e1, h.b_le]
  have h6 : b ≤ 1 / 6 - s / 44 := by
    have : b ≤ 1 / (6 + s) := by rw [le_div_iff₀ (by positivity)]; exact h5
    refine this.trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

end Ratios

/-! ## The exponential form -/

theorem hasDerivAt_rA {s : ℝ} (hs : 0 ≤ s) : HasDerivAt rA (rB s - rA s ^ 2) s := by
  have h1 := (J_pos 1 hs).ne'
  refine ((hasDerivAt_J 2 s).div (hasDerivAt_J 1 s) h1).congr_deriv ?_
  unfold rA rB; field_simp

theorem hasDerivAt_logJ {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (fun t => Real.log (J 1 t)) (rA s) s :=
  (hasDerivAt_J 1 s).log (J_pos 1 hs).ne'

theorem rA_antitone : AntitoneOn rA (Set.Icc 0 3) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 3) (fun s hs => (hasDerivAt_rA hs.1).continuousAt.continuousWithinAt)
    (fun s hs => ?_) fun s hs => ?_
  · rw [interior_Icc] at hs; exact (hasDerivAt_rA hs.1.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hs
    rw [(hasDerivAt_rA hs.1.le).deriv]
    linarith [(ratios hs.1.le).b_le_sq hs.2.le]

theorem rA_mono' : MonotoneOn (fun s => rA s + s / 12) (Set.Ici 0) := by
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => rA s + s / 12) (rB s - rA s ^ 2 + 1 / 12) s := fun s hs =>
    (hasDerivAt_rA hs).add ((hasDerivAt_id s).div_const 12)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => ?_) fun s hs => ?_
  · rw [interior_Ici] at hs; exact (hd s (le_of_lt hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hs
    rw [(hd s (le_of_lt hs)).deriv]
    linarith [(ratios (le_of_lt hs)).sq_sub_le]

/-- A function whose derivative has the sign of `t - s` is at least its value at `s`. -/
theorem min_at {g g' : ℝ → ℝ} {lo hi s t : ℝ} (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) (hd : ∀ x ∈ Set.Icc lo hi, HasDerivAt g (g' x) x)
    (h1 : ∀ x ∈ Set.Icc lo hi, s ≤ x → 0 ≤ g' x) (h2 : ∀ x ∈ Set.Icc lo hi, x ≤ s → g' x ≤ 0) : g s ≤ g t := by
  rcases lt_trichotomy s t with h | h | h
  · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope g g' h (fun x hx => (hd x ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      fun x hx => hd x ⟨hs.1.trans hx.1.le, hx.2.le.trans ht.2⟩
    have := h1 x ⟨hs.1.trans hx.1.le, hx.2.le.trans ht.2⟩ hx.1.le
    rw [e, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · rw [h]
  · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope g g' h (fun x hx => (hd x ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩).continuousAt.continuousWithinAt)
      fun x hx => hd x ⟨ht.1.trans hx.1.le, hx.2.le.trans hs.2⟩
    have := h2 x ⟨ht.1.trans hx.1.le, hx.2.le.trans hs.2⟩ hx.2.le
    rw [e, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- **`J 1 (s + w) ≤ J 1 s · e^{a w}`.** -/
theorem J_le_exp {s w : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 3) (hw : s + w ∈ Set.Icc (0 : ℝ) 3) : J 1 (s + w) ≤ J 1 s * Real.exp (rA s * w) := by
  have h := min_at (g := fun t => rA s * t - Real.log (J 1 t)) (g' := fun t => rA s - rA t) hs hw
    (fun x hx => (((hasDerivAt_id x).const_mul (rA s)).sub (hasDerivAt_logJ hx.1)).congr_deriv (by simp))
    (fun x hx h => sub_nonneg.2 (rA_antitone hs hx h)) fun x hx h => sub_nonpos.2 (rA_antitone hx hs h)
  have p1 := J_pos 1 hs.1
  have p2 := J_pos 1 hw.1
  have h' : Real.log (J 1 (s + w)) ≤ Real.log (J 1 s) + rA s * w := by linarith
  calc J 1 (s + w) = Real.exp (Real.log (J 1 (s + w))) := (Real.exp_log p2).symm
    _ ≤ Real.exp (Real.log (J 1 s) + rA s * w) := Real.exp_le_exp.2 h'
    _ = _ := by rw [Real.exp_add, Real.exp_log p1]

/-- **`J 1 (s + w) ≥ J 1 s · e^{a w} (1 - w²/24)`.** -/
theorem J_ge_exp {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ s + w) : J 1 s * Real.exp (rA s * w) * (1 - w ^ 2 / 24) ≤ J 1 (s + w) := by
  set hi := max s (s + w) with hhi
  have hs' : s ∈ Set.Icc 0 hi := ⟨hs, le_max_left _ _⟩
  have hw' : s + w ∈ Set.Icc 0 hi := ⟨hw, le_max_right _ _⟩
  have h := min_at (g := fun t => Real.log (J 1 t) - rA s * t + (t - s) ^ 2 / 24) (g' := fun t => rA t - rA s + (t - s) / 12) hs' hw'
    (fun x hx => (((hasDerivAt_logJ hx.1).sub ((hasDerivAt_id x).const_mul (rA s))).add
      ((((hasDerivAt_id x).sub_const s).pow 2).div_const 24)).congr_deriv (by norm_num; ring))
    (fun x hx h => by have := rA_mono' (Set.mem_Ici.2 hs) (Set.mem_Ici.2 hx.1) h; simp only at this; linarith)
    fun x hx h => by have := rA_mono' (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hs) h; simp only at this; linarith
  have p1 := J_pos 1 hs
  have p2 := J_pos 1 hw
  simp only [add_sub_cancel_left, sub_self] at h
  have h' : Real.log (J 1 s) + rA s * w + -(w ^ 2 / 24) ≤ Real.log (J 1 (s + w)) := by nlinarith
  have h3 : 1 - w ^ 2 / 24 ≤ Real.exp (-(w ^ 2 / 24)) := by linarith [Real.add_one_le_exp (-(w ^ 2 / 24))]
  calc _ ≤ J 1 s * Real.exp (rA s * w) * Real.exp (-(w ^ 2 / 24)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.exp (Real.log (J 1 s) + rA s * w + -(w ^ 2 / 24)) := by rw [Real.exp_add, Real.exp_add, Real.exp_log p1]
    _ ≤ Real.exp (Real.log (J 1 (s + w))) := Real.exp_le_exp.2 h'
    _ = _ := Real.exp_log p2

/-! ## The integral over `SU(2)` -/

/-- The moments of `½ Re tr U`. -/
def mom (n : ℕ) : ℝ := ∫ U, halfReTr U ^ n ∂(sunHaar 2)

theorem mom_step (n : ℕ) : ((n : ℝ) + 4) * mom (n + 2) = ((n : ℝ) + 1) * mom n := by
  have e : ∀ m, mom m = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ m * Real.sin θ ^ 2 := fun m =>
    weyl_class_native (fun x => x ^ m) (by fun_prop)
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun t => Real.cos t ^ (n + 1) * Real.sin t ^ 3)
      (((n : ℝ) + 4) * (Real.cos θ ^ (n + 2) * Real.sin θ ^ 2) - ((n : ℝ) + 1) * (Real.cos θ ^ n * Real.sin θ ^ 2)) θ := fun θ _ => by
    refine (((Real.hasDerivAt_cos θ).pow (n + 1)).mul ((Real.hasDerivAt_sin θ).pow 3)).congr_deriv ?_
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    have e4 : Real.sin θ * Real.sin θ ^ 3 = Real.sin θ ^ 2 * (1 - Real.cos θ ^ 2) := by rw [← hs]; ring
    linear_combination (-(((n : ℝ) + 1) * Real.cos θ ^ n)) * e4
  have hc : ∀ m : ℕ, Continuous fun θ => Real.cos θ ^ m * Real.sin θ ^ 2 := fun m => by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((hc (n + 2)).const_mul _).sub ((hc n).const_mul _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (((hc (n + 2)).const_mul _).intervalIntegrable _ _) (((hc n).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [Real.sin_pi, Real.sin_zero] at h
  norm_num at h
  rw [e, e]
  linear_combination (2 / Real.pi) * h

theorem mom_zero : mom 0 = 1 := by simp [mom]

theorem mom_one : mom 1 = 0 := by
  unfold mom
  have h := integral_mul_left_eq_self (μ := sunHaar 2) (fun U => halfReTr U ^ 1) YMIRBasin.ConcreteHaar.negOne
  simp only [RH.SpectralWeight.halfReTr_negOne_mul, pow_one] at h ⊢
  rw [integral_neg] at h
  linarith

theorem mom_odd (k : ℕ) : mom (2 * k + 1) = 0 := by
  induction k with
  | zero => exact mom_one
  | succ k ih =>
    have h := mom_step (2 * k + 1)
    rw [ih, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)

theorem mom_even (k : ℕ) : mom (2 * k) / ((2 * k)! : ℝ) = jt 1 k (1 / 4) := by
  induction k with
  | zero => simp [mom_zero, jt]
  | succ k ih =>
    have h := mom_step (2 * k)
    unfold jt at ih ⊢
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ k, show k + 1 + 1 = (k + 1) + 1 from rfl, Nat.factorial_succ (k + 1)]
    push_cast at h ih ⊢
    have h2 := fact_ge_one (2 * k)
    have h3 := fact_ge_one k
    have h4 := fact_ge_one (k + 1)
    have h5 : mom (2 * k + 2) = (2 * (k : ℝ) + 1) / (2 * k + 4) * mom (2 * k) := by field_simp; linarith
    have h6 : mom (2 * k) = (1 / 4) ^ k / ((k ! : ℝ) * ((k + 1)! : ℝ)) * ((2 * k)! : ℝ) := by rw [← ih]; field_simp
    rw [h5, h6]
    field_simp
    ring

/-- **The one-link weight in a field.** -/
theorem haar_exp (r : ℝ) : ∫ U, Real.exp (r * halfReTr U) ∂(sunHaar 2) = J 1 (r ^ 2 / 4) := by
  have hF : HasSum (fun n : ℕ => ∫ U, (r * halfReTr U) ^ n / (n ! : ℝ) ∂(sunHaar 2)) (∫ U, Real.exp (r * halfReTr U) ∂(sunHaar 2)) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ => |r| ^ n / (n ! : ℝ)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact (((continuous_const.mul continuous_halfReTr).pow n).div_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun U => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_halfReTr_le U)
    · exact Eventually.of_forall fun U => Real.summable_pow_div_factorial |r|
    · exact integrable_const _
    · refine Eventually.of_forall fun U => ?_
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (r * halfReTr U)
  have e : ∀ n : ℕ, ∫ U, (r * halfReTr U) ^ n / (n ! : ℝ) ∂(sunHaar 2) = r ^ n * (mom n / (n ! : ℝ)) := fun n => by
    simp only [mul_pow, mul_div_assoc]
    rw [integral_const_mul, integral_div]; rfl
  simp only [e] at hF
  have hinj : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
  have h2 := (hinj.hasSum_iff (f := fun n : ℕ => r ^ n * (mom n / (n ! : ℝ))) fun n hn => ?_).2 hF
  · refine (h2.congr_fun fun k => ?_).unique (hasSum_J 1 (r ^ 2 / 4))
    show jt 1 k (r ^ 2 / 4) = r ^ (2 * k) * (mom (2 * k) / ((2 * k)! : ℝ))
    rw [mom_even]
    unfold jt
    rw [pow_mul, div_eq_mul_one_div (r ^ 2) 4, mul_pow]; ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · exact absurd ⟨k, hk.symm⟩ hn
      · exact ⟨k, hk⟩
    rw [hk, mom_odd, zero_div, mul_zero]

end RH.PatchGap

#print axioms RH.PatchGap.Ratios.fourth
#print axioms RH.PatchGap.J_ge_exp
#print axioms RH.PatchGap.J_le_exp
#print axioms RH.PatchGap.haar_exp
