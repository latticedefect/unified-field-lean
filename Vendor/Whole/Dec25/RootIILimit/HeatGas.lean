import Vendor.Whole.Dec25.RootIILimit.HeatMode
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A gas of modes at one temperature: its energy is half of temperature times entropy

One frequency for each `W > 0`, each with Planck's number `planck (W/T) = 1/(e^{W/T} − 1)` of quanta.

* `temp_planck`: the temperature by detailed balance of that number is `T`.
* **`gas_law`**: `∫₀^∞ S dW = 2 ∫₀^∞ W B dW / T` for `S = entr B`: the energy of the gas is `½ T S`. The proof is one derivative, `T S = 2 W B − T (W log (1 + B))'`.
* **`gas_energy`**, `gas_entropy`: the integrals are `(π²/6) T²` and `(π²/3) T`.
* **`gas_not_hole`**: the energy of the rotating hole's Gowdy metric is `4 T S` (`ThermoFirstLaw.lean`). A gas of modes with the entropy and the temperature of the horizon, whatever its length, has the
  energy `E/8`. So the hole's `E = 4TS` is not the heat of a gas of modes in one dimension at the temperature `κ/2π` with that entropy: it is `8` times it.

Used by name: `entr`, `entr_le`, `hasDerivAt_entr` (`HeatMode.lean`). New: the statements above (the integrals are classical).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set Filter Topology MeasureTheory

/-- Planck's number. -/
def planck (x : ℝ) : ℝ := 1 / (Real.exp x - 1)

theorem planck_pos {x : ℝ} (hx : 0 < x) : 0 < planck x := one_div_pos.2 (sub_pos.2 (Real.one_lt_exp_iff.2 hx))

theorem ratio_planck {x : ℝ} (hx : 0 < x) : (1 + planck x) / planck x = Real.exp x := by
  have h : Real.exp x - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hx)).ne'
  rw [planck]; field_simp; ring

/-- **The temperature of Planck's number is `T`.** -/
theorem temp_planck {W T : ℝ} (hW : 0 < W) (hT : 0 < T) : temp W (planck (W / T)) = T := by
  rw [temp, ratio_planck (div_pos hW hT), Real.log_exp, div_div_cancel₀ hW.ne']

/-- `x B ≤ e^{−x/2}`. -/
theorem planck_le {x : ℝ} (hx : 0 < x) : planck x ≤ x⁻¹ * Real.exp (-(x / 2)) := by
  have h : 0 < Real.exp x - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hx)
  have h1 := Real.self_le_sinh_iff.2 (show 0 ≤ x / 2 by linarith)
  rw [Real.sinh_eq] at h1
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(x / 2))
  rw [planck, one_div, inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ h hx, one_mul]
  have h5 : x * Real.exp (x / 2) ≤ Real.exp x - 1 := by
    rw [h2]; nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (x / 2)).le]
  have h6 := mul_le_mul_of_nonneg_left h5 h4.le
  have h7 : Real.exp (-(x / 2)) * (x * Real.exp (x / 2)) = x := by linear_combination x * h3
  linarith

theorem hasDerivAt_planck {x : ℝ} (hx : 0 < x) : HasDerivAt planck (-(planck x * (1 + planck x))) x := by
  have h : Real.exp x - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hx)).ne'
  have := ((Real.hasDerivAt_exp x).sub_const 1).inv h
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [planck])).congr_deriv ?_
  rw [planck]; field_simp; ring

theorem planck_continuousOn : ContinuousOn planck (Ioi 0) := fun _ hx => (hasDerivAt_planck hx).continuousAt.continuousWithinAt

/-- The entropy of Planck's number: `x B + log (1 + B)`. -/
theorem entr_planck {x : ℝ} (hx : 0 < x) : entr (planck x) = x * planck x + Real.log (1 + planck x) := by
  have hB := planck_pos hx
  have h := congrArg Real.log (ratio_planck hx)
  rw [Real.log_exp, Real.log_div (by positivity) hB.ne'] at h
  rw [entr]; linear_combination planck x * h

theorem entr_planck_le {x : ℝ} (hx : 0 < x) : entr (planck x) ≤ 6 * (x ^ (-(3 / 4) : ℝ) * Real.exp (-(3 / 8) * x)) := by
  refine (entr_le (planck_pos hx).le).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (Real.rpow_le_rpow (planck_pos hx).le (planck_le hx) (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.rpow_neg_one, ← Real.rpow_mul hx.le]
  congr 2 <;> ring

theorem entr_planck_int : IntegrableOn (fun x => entr (planck x)) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(3 / 4)) (b := 3 / 8) (by norm_num) one_pos (by norm_num)).const_mul 6
  simp only [Real.rpow_one] at h
  refine h.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    exact ((hasDerivAt_entr (planck_pos hx)).comp x (hasDerivAt_planck hx)).continuousAt.continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (entr_nonneg (planck_pos hx).le)]
    exact entr_planck_le hx

theorem planck_int : IntegrableOn (fun x => x * planck x) (Ioi 0) := by
  refine entr_planck_int.mono' ?_ ?_
  · exact (continuousOn_id.mul planck_continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 0 < x := hx
    have hB := planck_pos hx
    rw [Real.norm_of_nonneg (by positivity), entr_planck hx]
    linarith [Real.log_nonneg (show 1 ≤ 1 + planck x by linarith)]

/-- **The entropy of the gas is twice its energy over the temperature** (at the temperature `1`). -/
theorem gas_law_one : ∫ x in Ioi (0 : ℝ), entr (planck x) = 2 * ∫ x in Ioi (0 : ℝ), x * planck x := by
  -- `S = 2 x B + (x log (1 + B))'`
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => x * Real.log (1 + planck x)) (entr (planck x) - 2 * (x * planck x)) x := fun x hx => by
    have hx : 0 < x := hx
    have hB := planck_pos hx
    refine ((hasDerivAt_id x).mul (((hasDerivAt_planck hx).const_add 1).log (by positivity))).congr_deriv ?_
    rw [entr_planck hx]
    have : 1 + planck x ≠ 0 := by positivity
    simp only [id]; field_simp; ring
  have hb : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.log (1 + planck x) ∧ x * Real.log (1 + planck x) ≤ 6 * (x ^ (1 / 4 : ℝ) * Real.exp (-(3 / 8) * x)) := fun x hx => by
    have hx : 0 < x := hx
    have hB := planck_pos hx
    have h0 := Real.log_nonneg (show 1 ≤ 1 + planck x by linarith)
    refine ⟨by positivity, ?_⟩
    have h1 : Real.log (1 + planck x) ≤ entr (planck x) := by rw [entr_planck hx]; have : 0 ≤ x * planck x := by positivity
                                                              linarith
    have h2 : x * x ^ (-(3 / 4) : ℝ) = x ^ (1 / 4 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]; norm_num
    calc x * Real.log (1 + planck x) ≤ x * (6 * (x ^ (-(3 / 4) : ℝ) * Real.exp (-(3 / 8) * x))) := by gcongr; exact h1.trans (entr_planck_le hx)
      _ = _ := by rw [← h2]; ring
  have t0 : Tendsto (fun x : ℝ => x * Real.log (1 + planck x)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => 6 * (x ^ (1 / 4 : ℝ) * Real.exp (-(3 / 8) * x)) :=
      continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).mul (by fun_prop))
    have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow (by norm_num), zero_mul, mul_zero] at hl
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).1
    · filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).2
  have t1 : Tendsto (fun x : ℝ => x * Real.log (1 + planck x)) atTop (𝓝 0) := by
    have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 4) (3 / 8) (by norm_num)).const_mul 6
    rw [mul_zero] at hl
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [eventually_gt_atTop 0] with x hx using (hb x hx).1
    · filter_upwards [eventually_gt_atTop 0] with x hx using (hb x hx).2
  have hi := entr_planck_int.sub (planck_int.const_mul 2)
  have c0 : ContinuousWithinAt (fun x : ℝ => x * Real.log (1 + planck x)) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, zero_mul]; exact t0
  have h := integral_Ioi_of_hasDerivAt_of_tendsto c0 hd hi t1
  rw [zero_mul, sub_zero] at h
  rw [integral_sub entr_planck_int (planck_int.const_mul 2), integral_const_mul] at h
  linarith

/-- The energy at the temperature `1`. -/
theorem gas_energy_one : ∫ x in Ioi (0 : ℝ), x * planck x = Real.pi ^ 2 / 6 := by
  have hF : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), x * Real.exp (-(((n : ℝ) + 1) * x)) = 1 / ((n : ℝ) + 1) ^ 2 := fun n => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := (n : ℝ) + 1) two_pos (by positivity)
    have g : Real.Gamma 2 = 1 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [g, mul_one, Real.rpow_two, div_pow, one_pow] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    norm_num
  have hI : ∀ n : ℕ, IntegrableOn (fun x : ℝ => x * Real.exp (-(((n : ℝ) + 1) * x))) (Ioi 0) := fun n => by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := (n : ℝ) + 1) (by norm_num) one_pos (by positivity)
    simpa only [Real.rpow_one, neg_mul] using h
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
    simpa using this
  have hn : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), ‖x * Real.exp (-(((n : ℝ) + 1) * x))‖ = 1 / ((n : ℝ) + 1) ^ 2 := fun n => by
    rw [← hF n]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => Real.norm_of_nonneg (mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)
  have h := hasSum_integral_of_summable_integral_norm hI (by simp only [hn]; exact hz.summable)
  simp only [hF] at h
  rw [← h.unique hz]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have k := ((hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le h1).mul_left (x * Real.exp (-x)))
  have e : ∀ n : ℕ, x * Real.exp (-x) * Real.exp (-x) ^ n = x * Real.exp (-(((n : ℝ) + 1) * x)) := fun n => by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  simp only [e] at k
  rw [k.tsum_eq, planck, Real.exp_neg]
  have h2 : Real.exp x - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hx)).ne'
  have h3 : 1 - (Real.exp x)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; linarith
  field_simp

/-- **The energy of the gas is `(π²/6) T²`.** -/
theorem gas_energy {T : ℝ} (hT : 0 < T) : ∫ W in Ioi (0 : ℝ), W * planck (W / T) = Real.pi ^ 2 / 6 * T ^ 2 := by
  have h := integral_comp_mul_left_Ioi (fun x => x * planck x) 0 (inv_pos.2 hT)
  rw [mul_zero, inv_inv, smul_eq_mul, gas_energy_one] at h
  have e : ∀ W, W * planck (W / T) = T * (T⁻¹ * W * planck (T⁻¹ * W)) := fun W => by
    rw [show T⁻¹ * W = W / T by field_simp]; field_simp
  simp only [e]
  rw [integral_const_mul, h]; ring

/-- The entropy of the gas is `(π²/3) T`. -/
theorem gas_entropy {T : ℝ} (hT : 0 < T) : ∫ W in Ioi (0 : ℝ), entr (planck (W / T)) = Real.pi ^ 2 / 3 * T := by
  have h := integral_comp_mul_left_Ioi (fun x => entr (planck x)) 0 (inv_pos.2 hT)
  rw [mul_zero, inv_inv, smul_eq_mul, gas_law_one, gas_energy_one] at h
  have e : ∀ W, entr (planck (W / T)) = entr (planck (T⁻¹ * W)) := fun W => by rw [show T⁻¹ * W = W / T by field_simp]
  simp only [e]
  rw [h]; ring

/-- **The energy of the gas is half of temperature times entropy.** -/
theorem gas_law {T : ℝ} (hT : 0 < T) : ∫ W in Ioi (0 : ℝ), W * planck (W / T) = 1 / 2 * (T * ∫ W in Ioi (0 : ℝ), entr (planck (W / T))) := by
  rw [gas_energy hT, gas_entropy hT]; ring

/-- **A gas of modes is not the hole**: for a density `ν` of modes with the entropy `S` at the temperature `T`, and the hole's energy `E = 4TS`, the energy of the gas is `E/8`, for every `ν`. -/
theorem gas_not_hole {T ν S E : ℝ} (hT : 0 < T) (hS : ν * ∫ W in Ioi (0 : ℝ), entr (planck (W / T)) = S) (hE : E = 4 * (T * S)) :
    ν * ∫ W in Ioi (0 : ℝ), W * planck (W / T) = E / 8 := by
  rw [gas_law hT, hE, ← hS]; ring

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.temp_planck
#print axioms RH.GravityLaw.RootIILimit.Heat.gas_energy
#print axioms RH.GravityLaw.RootIILimit.Heat.gas_law
#print axioms RH.GravityLaw.RootIILimit.Heat.gas_not_hole
