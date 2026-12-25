import Vendor.Whole.Dec24.GravityLaw.Greybody.Tortoise
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The coefficient of the radial equation of Kerr on the line

`Bogoliubov.kerr_mode` reduces the wave equation of Kerr on a mode to `u″ + Q u = 0` in the tortoise coordinate, with
`Q = (ω − ma/(r² + a²))² − V`. For `0 ≤ a < M` and all real `ω`, `m`, `lam`:

* `Qr` is `Q` as a function of `r`, `Qx` as a function of `x = r*` (`Qx_tort`); `Qx_continuous`: `Qx` is continuous on `ℝ`.
* `Qr_sub_horizon`: `Q − (ω − mΩ₊)²` has the factor `Δ/(r² + a²)`; `Qx_isBigO_atBot`: it is `O(e^{2κ₊x})` at `x = −∞`.
* `Qr_sub_infinity`: `Q − ω²` has the factor `1/(r² + a²)`; `Qx_isBigO_atTop`: it is `O(x⁻²)` at `x = +∞`.
* `Qx_tendsto_atBot`, `Qx_tendsto_atTop`: the limits `(ω − mΩ₊)²` and `ω²`.
* `Qx_integrableOn_Iic`, `Qx_integrableOn_Ici`: the differences from the limits are integrable on `(−∞, x]` and on `[x, ∞)`.

On the proof path: these are the hypotheses under which the solutions of the radial equation with plane-wave behaviour at the horizon
and at infinity are constructed, and the reflection and transmission coefficients of the hole are read off from those solutions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set MeasureTheory Asymptotics RH.GravityLaw.Bogoliubov
open RH.GravityLaw.Horizon (Del Del_eq rm_lt_rp rp_pos')
open RH.KerrComplexTime (rp rm kp omp)

/-- The coefficient of the radial equation of `Bogoliubov.kerr_mode`, as a function of `r`. -/
def Qr (M a om m lam r : ℝ) : ℝ := (om - m * a / (r ^ 2 + a ^ 2)) ^ 2 - pot M a lam r

/-- The same coefficient as a function of the tortoise coordinate. -/
def Qx (M a om m lam x : ℝ) : ℝ := Qr M a om m lam (rOf M a x)

theorem Qx_tort {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {r : ℝ} (hr : rp M a < r) :
    Qx M a om m lam (tort M a r) = Qr M a om m lam r := by
  rw [Qx, rOf_tort ha h hr]

/-! ## Continuity and the limit at the horizon -/

theorem Qr_continuousAt (M a om m lam : ℝ) {r : ℝ} (hr : 0 < r) : ContinuousAt (Qr M a om m lam) r := by
  have h1 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : (r ^ 2 + a ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  unfold Qr pot Del
  fun_prop (disch := assumption)

/-- **The coefficient of the radial equation is continuous on the whole line.** -/
theorem Qx_continuous {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) : Continuous (Qx M a om m lam) :=
  continuous_iff_continuousAt.2 fun x =>
    (Qr_continuousAt M a om m lam ((rp_pos' ha h).trans (rp_lt_rOf ha h x))).comp (rOf_continuous ha h).continuousAt

/-- **At the horizon the coefficient tends to `(ω − mΩ₊)²`.** -/
theorem Qx_tendsto_atBot {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    Tendsto (Qx M a om m lam) atBot (𝓝 ((om - m * omp M a) ^ 2)) := by
  have e : Qr M a om m lam (rp M a) = (om - m * omp M a) ^ 2 := by
    unfold Qr pot RH.KerrComplexTime.omp
    rw [Del_horizon ha h]; ring
  have := (Qr_continuousAt M a om m lam (rp_pos' ha h)).tendsto
  rw [e] at this
  exact (this.mono_left nhdsWithin_le_nhds).comp (rOf_tendsto_atBot ha h)

/-! ## The rate at the horizon -/

/-- The cofactor of `Δ/(r² + a²)` in `Q − (ω − mΩ₊)²`. -/
def horCof (M a om m lam r : ℝ) : ℝ :=
  m * a * (r + rp M a) / ((rp M a ^ 2 + a ^ 2) * (r - rm M a)) *
      (2 * om - m * a / (r ^ 2 + a ^ 2) - m * a / (rp M a ^ 2 + a ^ 2)) -
    1 / (r ^ 2 + a ^ 2) * (lam + (Del M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * Del M a r / (r ^ 2 + a ^ 2) ^ 2)

/-- `Q − (ω − mΩ₊)²` has the factor `Δ/(r² + a²)`. -/
theorem Qr_sub_horizon {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {r : ℝ} (hr : rp M a < r) :
    Qr M a om m lam r - (om - m * omp M a) ^ 2 = Del M a r / (r ^ 2 + a ^ 2) * horCof M a om m lam r := by
  have hp := rp_pos' ha h
  have hr0 : 0 < r := hp.trans hr
  have h1 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h3 : r - rm M a ≠ 0 := by have := rm_lt_rp ha h; linarith
  have key : (om - m * a / (r ^ 2 + a ^ 2)) ^ 2 - (om - m * omp M a) ^ 2 = Del M a r / (r ^ 2 + a ^ 2) *
      (m * a * (r + rp M a) / ((rp M a ^ 2 + a ^ 2) * (r - rm M a)) *
        (2 * om - m * a / (r ^ 2 + a ^ 2) - m * a / (rp M a ^ 2 + a ^ 2))) := by
    rw [Del_eq ha h.le]
    unfold RH.KerrComplexTime.omp
    generalize rm M a = s at *
    generalize rp M a = p at *
    field_simp
    ring
  unfold Qr horCof pot
  generalize r ^ 2 + a ^ 2 = ρ at *
  linear_combination key

/-- **At `x = −∞` the coefficient approaches its limit at the rate `e^{2κ₊x}`**, `κ₊` the surface gravity. -/
theorem Qx_isBigO_atBot {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    (fun y => Qx M a om m lam y - (om - m * omp M a) ^ 2) =O[atBot] fun y => Real.exp (2 * kp M a * y) := by
  have hp := rp_pos' ha h
  have c : ContinuousAt (horCof M a om m lam) (rp M a) := by
    have h1 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
    have h2 : (rp M a ^ 2 + a ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1
    have h3 : (rp M a ^ 2 + a ^ 2) * (rp M a - rm M a) ≠ 0 :=
      mul_ne_zero h1 (sub_ne_zero.2 (rm_lt_rp ha h).ne')
    unfold horCof Del
    fun_prop (disch := assumption)
  have t := (((lapseReg_tendsto ha h).1.mul (c.tendsto.mono_left nhdsWithin_le_nhds)).comp (rOf_tendsto_atBot ha h)).isBigO_one ℝ
  have b := t.mul (isBigO_refl (fun y : ℝ => Real.exp (2 * kp M a * y)) atBot)
  refine (b.congr_left fun y => ?_).congr_right fun y => one_mul _
  have hy := rp_lt_rOf ha h y
  have e := lapse_eq ha h hy
  rw [tort_rOf ha h] at e
  simp only [Qx, Function.comp_apply]
  rw [Qr_sub_horizon ha h om m lam hy, e]
  ring

/-- **The difference from the horizon value is integrable up to the horizon.** -/
theorem Qx_integrableOn_Iic {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam x : ℝ) :
    IntegrableOn (fun y => Qx M a om m lam y - (om - m * omp M a) ^ 2) (Iic x) := by
  have hc : Continuous fun y => Qx M a om m lam y - (om - m * omp M a) ^ 2 := (Qx_continuous ha h om m lam).sub continuous_const
  have hk : 0 < 2 * kp M a := by have := kp_pos ha h; linarith
  exact (hc.locallyIntegrable.locallyIntegrableOn _).integrableOn_of_isBigO_atBot (Qx_isBigO_atBot ha h om m lam)
    ⟨Iic 0, Iic_mem_atBot 0, integrableOn_exp_mul_Iic hk 0⟩

/-! ## The rate at infinity -/

/-- The cofactor of `1/(r² + a²)` in `Q − ω²`, as a polynomial in `s = 1/(r² + a²)` and `t = r/(r² + a²)`. -/
def infCof (M a om m lam s t : ℝ) : ℝ :=
  -(2 * om * m * a) + (m * a) ^ 2 * s -
    (1 - 2 * M * t) * (lam + (1 - 2 * M * t) + (2 - 2 * a ^ 2 * s - 2 * M * t) - 3 * (1 - a ^ 2 * s) * (1 - 2 * M * t))

/-- `Q − ω²` has the factor `1/(r² + a²)`. -/
theorem Qr_sub_infinity (M a om m lam : ℝ) {r : ℝ} (hr : 0 < r) :
    Qr M a om m lam r - om ^ 2 =
      1 / (r ^ 2 + a ^ 2) * infCof M a om m lam (1 / (r ^ 2 + a ^ 2)) (r / (r ^ 2 + a ^ 2)) := by
  have h1 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold Qr infCof pot Del
  field_simp
  ring

/-- The tortoise coordinate grows at most like `3r`: `x/3 ≤ r` for large `x`. -/
theorem third_le_rOf {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : ∀ᶠ x in atTop, x / 3 ≤ rOf M a x := by
  have hM : 0 < M := ha.trans_lt h
  set r₁ := max (4 * M) (rp M a + 1) with hr₁
  have h1 : rp M a < r₁ := (lt_add_one _).trans_le (le_max_right _ _)
  have h4 : 4 * M ≤ r₁ := le_max_left _ _
  have up : ∀ r, r₁ ≤ r → tort M a r - tort M a r₁ ≤ 2 * (r - r₁) := fun r hr =>
    (convex_Ici r₁).image_sub_le_mul_sub_of_deriv_le ((tort_continuousOn ha h).mono fun s hs => h1.trans_le hs)
      (fun s hs => (tort_hasDerivAt ha h (h1.trans_le (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs1 : r₁ ≤ s := interior_subset hs
        have hs2 := h1.trans_le hs1
        rw [(tort_hasDerivAt ha h hs2).deriv, div_le_iff₀ (Del_pos ha h hs2)]
        unfold Del
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (by linarith : (0 : ℝ) ≤ s - 4 * M), sq_nonneg a])
      r₁ self_mem_Ici r hr hr
  filter_upwards [(rOf_tendsto_atTop ha h).eventually_ge_atTop r₁, eventually_ge_atTop (3 * (tort M a r₁ - 2 * r₁))] with x h2 h3
  have := up _ h2
  rw [tort_rOf ha h] at this
  linarith

/-- **At `x = +∞` the coefficient approaches `ω²` at the rate `x⁻²`.** -/
theorem Qx_isBigO_atTop {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    (fun y => Qx M a om m lam y - om ^ 2) =O[atTop] fun y : ℝ => y ^ (-2 : ℝ) := by
  have hR := rOf_tendsto_atTop ha h
  have inv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hs : Tendsto (fun r : ℝ => 1 / (r ^ 2 + a ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ inv
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [one_div]
    exact inv_anti₀ (by linarith) (by nlinarith [sq_nonneg a])
  have ht : Tendsto (fun r : ℝ => r / (r ^ 2 + a ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ inv
    · filter_upwards [eventually_ge_atTop 0] with r hr using by positivity
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have : 0 < r := by linarith
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ this]
      nlinarith [sq_nonneg a]
  have hc : Continuous fun p : ℝ × ℝ => infCof M a om m lam p.1 p.2 := by unfold infCof; fun_prop
  have t := (((hc.tendsto (0, 0)).comp (hs.prodMk_nhds ht)).comp hR).isBigO_one ℝ
  have b1 : (fun y => 1 / (rOf M a y ^ 2 + a ^ 2)) =O[atTop] fun y : ℝ => y ^ (-2 : ℝ) := by
    refine IsBigO.of_bound 9 ?_
    filter_upwards [third_le_rOf ha h, eventually_gt_atTop 0] with y h1 h2
    have h3 : y ^ 2 / 9 ≤ rOf M a y ^ 2 + a ^ 2 := by nlinarith [sq_nonneg a]
    have h4 : 0 < y ^ 2 / 9 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.rpow_neg h2.le, Real.rpow_two]
    calc 1 / (rOf M a y ^ 2 + a ^ 2) ≤ 1 / (y ^ 2 / 9) := one_div_le_one_div_of_le h4 h3
      _ = 9 * (y ^ 2)⁻¹ := by field_simp
  refine ((b1.mul t).congr_left fun y => ?_).congr_right fun y => mul_one _
  exact (Qr_sub_infinity M a om m lam ((rp_pos' ha h).trans (rp_lt_rOf ha h y))).symm

/-- **At infinity the coefficient tends to `ω²`.** -/
theorem Qx_tendsto_atTop {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    Tendsto (Qx M a om m lam) atTop (𝓝 (om ^ 2)) := by
  have h0 : Tendsto (fun y : ℝ => y ^ (-2 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop two_pos
  have t := ((Qx_isBigO_atTop ha h om m lam).trans_tendsto h0).add_const (om ^ 2)
  rw [zero_add] at t
  exact t.congr fun y => sub_add_cancel _ _

/-- **The difference from the value at infinity is integrable up to infinity.** -/
theorem Qx_integrableOn_Ici {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam x : ℝ) :
    IntegrableOn (fun y => Qx M a om m lam y - om ^ 2) (Ici x) := by
  have hc : Continuous fun y => Qx M a om m lam y - om ^ 2 := (Qx_continuous ha h om m lam).sub continuous_const
  exact (hc.locallyIntegrable.locallyIntegrableOn _).integrableOn_of_isBigO_atTop (Qx_isBigO_atTop ha h om m lam)
    (integrableAtFilter_rpow_atTop_iff.2 (by norm_num))

end RH.GravityLaw.Greybody
