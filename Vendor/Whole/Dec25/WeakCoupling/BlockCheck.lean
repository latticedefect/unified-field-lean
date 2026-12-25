import Vendor.Whole.Dec25.WeakCoupling.BlockGap

/-!
# Checks of the blocking flow: it is not degenerate, and an explicit bound on the number of steps

* `mkIter k ω`: `k` steps; `mkIter_zero`: at `k = 0` it is the weight itself. `mkStep_w`: the step written out, `(w⁴ * w⁴) * (w⁴ * w⁴)`.
* **`mkIter_not_const`**: from Wilson's weight at any `β > 0`, **no** number of steps gives a constant weight. A convolution `w * w` is
  constant only if `w` is (`const_of_convW`): `(w * w)(1) - (w * w)(x) = ½ ∫ (w(g) - w(g⁻¹ x))²`. `floor_lt_one`: the floor of the
  normalised weight is below `1` at every step.
* **`blockSteps_le_exp`**: the number of steps to the region of the gap is at most `⌈log(75β + 1) · 2(1 + βπ²/2) e^{8π²β}⌉`.

As in `BlockGap.lean`, all of this is about the 4D theory with the blocked weight, not about Wilson's theory at the coupling `β`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.TransferOperator RH.SpectralWeight YMIRBasin.ConcreteHaar

/-- `k` steps of the flow. -/
def mkIter (k : ℕ) (ω : PlaqWeight 2) : PlaqWeight 2 := mkStep^[k] ω

theorem mkIter_zero (ω : PlaqWeight 2) : mkIter 0 ω = ω := rfl

theorem mkIter_succ (k : ℕ) (ω : PlaqWeight 2) : mkIter (k + 1) ω = mkStep (mkIter k ω) := Function.iterate_succ_apply' _ _ _

/-- The step written out. -/
theorem mkStep_w (ω : PlaqWeight 2) (x : SUN 2) :
    (mkStep ω).w x = ∫ g, (∫ a, ω.w a ^ 4 * ω.w (a⁻¹ * g) ^ 4 ∂sunHaar 2) *
      (∫ a, ω.w a ^ 4 * ω.w (a⁻¹ * (g⁻¹ * x)) ^ 4 ∂sunHaar 2) ∂sunHaar 2 := rfl

/-- **A convolution is constant only if the weight is.** -/
theorem const_of_convW {ω : PlaqWeight 2} (h : ∀ x y, (convW ω).w x = (convW ω).w y) : ∀ x y, ω.w x = ω.w y := by
  have key : ∀ x g : SUN 2, ω.w g = ω.w (g⁻¹ * x) := fun x => by
    have c0 : Continuous fun g : SUN 2 => ω.w g := ω.cont
    have c2 : Continuous fun g : SUN 2 => ω.w (g⁻¹ * x) := ω.cont.comp (by fun_prop)
    have i1 : ∫ g, ω.w g * ω.w (g⁻¹ * 1) ∂sunHaar 2 = ∫ g, ω.w g * ω.w g ∂sunHaar 2 :=
      integral_congr_ae (Eventually.of_forall fun g => by simp only [mul_one, ω.inv])
    have i2 : ∫ g, ω.w (g⁻¹ * x) * ω.w (g⁻¹ * x) ∂sunHaar 2 = ∫ g, ω.w g * ω.w g ∂sunHaar 2 := by
      rw [integral_inv_eq_self (fun g => ω.w (g * x) * ω.w (g * x)),
        integral_mul_right_eq_self (fun g => ω.w g * ω.w g)]
    have i3 : ∫ g, ω.w g * ω.w (g⁻¹ * x) ∂sunHaar 2 = ∫ g, ω.w g * ω.w g ∂sunHaar 2 := by
      rw [← i1]; exact h x 1
    have j1 : Integrable (fun g => ω.w g * ω.w g) (sunHaar 2) := int_c (c0.mul c0)
    have j2 : Integrable (fun g => ω.w (g⁻¹ * x) * ω.w (g⁻¹ * x)) (sunHaar 2) := int_c (c2.mul c2)
    have j3 : Integrable (fun g => 2 * (ω.w g * ω.w (g⁻¹ * x))) (sunHaar 2) := int_c (continuous_const.mul (c0.mul c2))
    have j4 : Integrable (fun g => ω.w g * ω.w g + ω.w (g⁻¹ * x) * ω.w (g⁻¹ * x)) (sunHaar 2) := j1.add j2
    have h0 : ∫ g, (ω.w g - ω.w (g⁻¹ * x)) ^ 2 ∂sunHaar 2 = 0 := by
      have e : ∀ g, (ω.w g - ω.w (g⁻¹ * x)) ^ 2 =
          (ω.w g * ω.w g + ω.w (g⁻¹ * x) * ω.w (g⁻¹ * x)) - 2 * (ω.w g * ω.w (g⁻¹ * x)) := fun g => by ring
      simp only [e]
      rw [integral_sub j4 j3, integral_add j1 j2, integral_const_mul, i2, i3]
      ring
    have c3 : Continuous fun g : SUN 2 => (ω.w g - ω.w (g⁻¹ * x)) ^ 2 := (c0.sub c2).pow 2
    have h1 := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg _) (int_c c3)).1 h0
    have h2 := (Continuous.ae_eq_iff_eq (sunHaar 2) c3 continuous_const).1 h1
    intro g
    have h3 : (ω.w g - ω.w (g⁻¹ * x)) ^ 2 = 0 := congrFun h2 g
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  intro x y
  have := key (x * y) x
  rwa [inv_mul_cancel_left] at this

theorem const_of_mkStep {ω : PlaqWeight 2} (h : ∀ x y, (mkStep ω).w x = (mkStep ω).w y) : ∀ x y, ω.w x = ω.w y := fun x y => by
  have h1 : ω.w x ^ 4 = ω.w y ^ 4 := const_of_convW (const_of_convW h) x y
  exact (pow_left_inj₀ (ω.w_pos x).le (ω.w_pos y).le (by norm_num)).1 h1

/-- **From Wilson's weight at `β > 0` no number of steps gives a constant weight.** -/
theorem mkIter_not_const {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ¬ ∀ x y, (mkIter k (wilson 2 hβ.le)).w x = (mkIter k (wilson 2 hβ.le)).w y := by
  induction k with
  | zero =>
    intro h
    have h1 : Real.exp (-(β * RH.TransferOperator.plaq 2 (1 : SUN 2))) = Real.exp (-(β * RH.TransferOperator.plaq 2 negOne)) :=
      h 1 negOne
    have e1 : RH.TransferOperator.plaq 2 (1 : SUN 2) = 0 := by simp [RH.TransferOperator.plaq]
    have e2 : RH.TransferOperator.plaq 2 negOne = 2 := by
      unfold RH.TransferOperator.plaq
      rw [coe_negOne]
      simp
      norm_num
    rw [e1, e2] at h1
    have := Real.exp_injective h1
    linarith
  | succ k ih =>
    rw [mkIter_succ]
    exact fun h => ih (const_of_mkStep h)

/-- The floor of the normalised weight is below `1` at every step. -/
theorem floor_lt_one {β : ℝ} (hβ : 0 < β) (k : ℕ) : (renorm (mkIter k (wilson 2 hβ.le))).c < 1 := by
  refine lt_of_le_of_ne (PlaqWeight.c_le_one _) fun h => mkIter_not_const hβ k fun x y => ?_
  set ω := mkIter k (wilson 2 hβ.le)
  have h1 : ∀ g, (renorm ω).w g = 1 := fun g => le_antisymm ((renorm ω).hi g) (h ▸ (renorm ω).lo g)
  have h2 : ω.w x / ω.w (exists_max ω).choose = ω.w y / ω.w (exists_max ω).choose := (h1 x).trans (h1 y).symm
  exact (div_left_inj' (ω.w_pos _).ne').1 h2

/-- **An explicit bound on the number of steps.** -/
theorem blockSteps_le_exp {β : ℝ} (hβ : 0 ≤ β) :
    blockSteps hβ ≤ ⌈Real.log (75 * β + 1) * (2 * (1 + β * Real.pi ^ 2 / 2) * Real.exp (8 * Real.pi ^ 2 * β))⌉₊ := by
  set q := gain (4 * β) with hq
  have hq0 : 0 < q := gain_pos (by linarith)
  have hq1 : q ≤ 1 / 2 := gain_le_half (by linarith)
  have hinv : 2 * (1 + β * Real.pi ^ 2 / 2) * Real.exp (8 * Real.pi ^ 2 * β) = q⁻¹ := by
    rw [hq]
    unfold gain
    rw [inv_div, Real.exp_neg, div_inv_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  rw [hinv]
  refine blockSteps_le hβ ?_
  set k := ⌈Real.log (75 * β + 1) * q⁻¹⌉₊ with hk
  have h1 : Real.log (75 * β + 1) ≤ q * k := by
    have := Nat.le_ceil (Real.log (75 * β + 1) * q⁻¹)
    rw [← hk, ← div_eq_mul_inv, div_le_iff₀ hq0] at this
    linarith
  have hpos : 0 < 75 * β + 1 := by linarith
  have h2 : (1 - q) ^ k ≤ (75 * β + 1)⁻¹ := by
    calc (1 - q) ^ k ≤ Real.exp (-q) ^ k := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) k
      _ = Real.exp (-(q * k)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (75 * β + 1)) := Real.exp_le_exp.2 (neg_le_neg h1)
      _ = _ := by rw [Real.exp_neg, Real.exp_log hpos]
  have h3 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h4 : 2 / 15 ≤ Real.log (15 / 13) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 15 / 13)
    norm_num at this ⊢
    linarith
  refine lt_of_lt_of_le ?_ h4
  have h5 : β * (1 - q) ^ k * Real.pi ^ 2 ≤ β * (75 * β + 1)⁻¹ * 10 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2 hβ) h3.le (sq_nonneg _) (mul_nonneg hβ (inv_nonneg.2 hpos.le))
  refine h5.trans_lt ?_
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_lt_div_iff₀ hpos (by norm_num)]
  linarith

end RH.WeakCoupling

#print axioms RH.WeakCoupling.const_of_convW
#print axioms RH.WeakCoupling.mkIter_not_const
#print axioms RH.WeakCoupling.floor_lt_one
#print axioms RH.WeakCoupling.blockSteps_le_exp
