import Vendor.Whole.Dec25.AeonCurve.Crossover
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The length of an aeon in conformal time

Tom, 2026-12-25: "okay keep going". The universe `a'² = a⁴ − K a² + 1` of `Crossover.lean`, for `K < 2` (no turning point), spends the
conformal time `da/√(a⁴ − K a² + 1)` on the step `da`.

* `clock_inv`: that element of time is unchanged by `a ↦ 1/a`.
* **`time_reflect`**: the time from the big bang to the size `x` is the time from the size `1/x` to infinity.
* `integrableOn_clock`: the whole aeon, from the bang to infinity, lasts a finite conformal time. **`aeon_length`**: it is twice the time
  from the bang to the size `1`, the one size that `a ↦ 1/a` fixes. `aeon_length_pos`: it is positive.

What is not here: that the length is a rational multiple of `L(E, 1)` when the curve has rank `0` (computed at 30 curvatures, twice
`L(E, 1)` for the flat universe).
-/

set_option autoImplicit false

noncomputable section

namespace RH.AeonCurve

open Real Set MeasureTheory

/-- Conformal time per unit of size: `1/√(a⁴ − K a² + 1)`. -/
def clock (K x : ℝ) : ℝ := 1 / √(x ^ 4 - K * x ^ 2 + 1)

theorem quartic_pos {K : ℝ} (hK : K < 2) (x : ℝ) : 0 < x ^ 4 - K * x ^ 2 + 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  · have h1 : 0 < x ^ 2 := by positivity
    nlinarith [sq_nonneg (x ^ 2 - 1), mul_pos (sub_pos.2 hK) h1]

theorem clock_pos {K : ℝ} (hK : K < 2) (x : ℝ) : 0 < clock K x := one_div_pos.2 (sqrt_pos.2 (quartic_pos hK x))

theorem continuous_clock {K : ℝ} (hK : K < 2) : Continuous (clock K) :=
  continuous_const.div (by fun_prop) fun x => (sqrt_pos.2 (quartic_pos hK x)).ne'

/-- **The element of conformal time is unchanged by the crossover.** -/
theorem clock_inv {K x : ℝ} (hx : 0 < x) : |-(x ^ 2)⁻¹| • clock K x⁻¹ = clock K x := by
  have h2 : 0 < x ^ 2 := by positivity
  have e : x⁻¹ ^ 4 - K * x⁻¹ ^ 2 + 1 = (x ^ 4 - K * x ^ 2 + 1) / (x ^ 2) ^ 2 := by field_simp; ring
  rw [abs_neg, abs_of_pos (inv_pos.2 h2), smul_eq_mul, clock, clock, e, sqrt_div' _ (by positivity), sqrt_sq h2.le]
  field_simp

theorem image_inv_Ioi {x : ℝ} (hx : 0 < x) : (fun t : ℝ => t⁻¹) '' Ioi x = Ioo 0 x⁻¹ := by
  rw [Set.image_inv_eq_inv, Set.inv_Ioi₀ hx]

theorem hasDeriv_inv {x : ℝ} (hx : 0 < x) : ∀ t ∈ Ioi x, HasDerivWithinAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) (Ioi x) t :=
  fun _ ht => (hasDerivAt_inv (hx.trans ht).ne').hasDerivWithinAt

/-- **The time from the bang to the size `x⁻¹` is the time from the size `x` to infinity.** -/
theorem time_reflect (K : ℝ) {x : ℝ} (hx : 0 < x) : ∫ t in Ioo 0 x⁻¹, clock K t = ∫ t in Ioi x, clock K t := by
  rw [← image_inv_Ioi hx, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (hasDeriv_inv hx) (inv_injective.injOn)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => clock_inv (hx.trans ht)

theorem integrableOn_clock {K : ℝ} (hK : K < 2) : IntegrableOn (clock K) (Ioi 0) := by
  have h1 : IntegrableOn (clock K) (Ioc 0 1) :=
    ((continuous_clock hK).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (clock K) (Ioi 1) := by
    have h3 : IntegrableOn (clock K) ((fun t : ℝ => t⁻¹) '' Ioi 1) := by
      rw [image_inv_Ioi one_pos, inv_one]; exact h1.mono_set Ioo_subset_Ioc_self
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi (hasDeriv_inv one_pos) (inv_injective.injOn)] at h3
    exact h3.congr_fun (fun t ht => clock_inv (one_pos.trans ht)) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  exact h1.union h2

/-- **An aeon lasts twice the time from the bang to the size `1`.** For `K < 2`. -/
theorem aeon_length {K : ℝ} (hK : K < 2) : ∫ t in Ioi 0, clock K t = 2 * ∫ t in Ioc 0 1, clock K t := by
  have h := integrableOn_clock hK
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)), setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi zero_le_one)), ← time_reflect K one_pos, inv_one,
    ← integral_Ioc_eq_integral_Ioo]
  ring

theorem aeon_length_pos {K : ℝ} (hK : K < 2) : 0 < ∫ t in Ioi 0, clock K t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun x => (clock_pos hK x).le) (integrableOn_clock hK)]
  have : Function.support (clock K) = univ := eq_univ_of_forall fun x => (clock_pos hK x).ne'
  rw [this, univ_inter, volume_Ioi]
  exact ENNReal.zero_lt_top

end RH.AeonCurve

#print axioms RH.AeonCurve.time_reflect
#print axioms RH.AeonCurve.integrableOn_clock
#print axioms RH.AeonCurve.aeon_length
#print axioms RH.AeonCurve.aeon_length_pos
