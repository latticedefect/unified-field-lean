import Vendor.Whole.Dec24.GravityLaw.Greybody.Tortoise
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The tortoise coordinate of the extremal hole

At `a = M` the two horizons of Kerr meet at `r = M`: `Del M M r = (r − M)²` (`Del_extremal`). The function `Bogoliubov.tort` is the
tortoise coordinate only for `a < M`; at `a = M` its surface gravities vanish and it is not an antiderivative of `(r² + M²)/Δ`. For
`0 < M` this file has the extremal one, `tortE M r = r + 2M log(r − M) − 2M²/(r − M)` on `r > M`:

* `tortE_hasDerivAt` (every real `M`): its derivative is `(r² + M²)/Δ`. `one_le_deriv_tortE`, `tortE_sub_ge`: this is `≥ 1`.
* `tortE_strictMonoOn`, `tortE_atBot`, `tortE_atTop`, `tortE_surjOn`: it is a strictly increasing map of `(M, ∞)` onto `ℝ`.
* `rOfE`: its inverse, with `M_lt_rOfE`, `tortE_rOfE`, `rOfE_tortE`, `rOfE_strictMono`, `rOfE_lipschitz`, `rOfE_continuous`,
  `rOfE_tendsto_atBot`, `rOfE_tendsto_atTop`, and its derivative `rOfE_hasDerivAt`.
* `rOfE_mul_tendsto`: `(r − M) x → −2M²` as `x → −∞`, so the horizon is approached like `1/|x|`; `rOfE_sub_isBigO` is the bound.

`0 < M` is assumed in every statement except `Del_extremal`, `tortE_hasDerivAt` and `tortE_continuousOn`.

On the proof path: `ExtremalPotential.lean` writes the coefficient of the radial equation at `a = M` as a function on the line by `rOfE`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set Asymptotics
open RH.GravityLaw.Horizon (Del)

/-! ## The tortoise coordinate -/

/-- The tortoise coordinate of the extremal hole `a = M`, for `r > M`. -/
def tortE (M r : ℝ) : ℝ := r + 2 * M * Real.log (r - M) - 2 * M ^ 2 / (r - M)

/-- At `a = M` the horizon is a double root. -/
theorem Del_extremal (M r : ℝ) : Del M M r = (r - M) ^ 2 := by unfold Del; ring

/-- **`dr*/dr = (r² + M²)/Δ`** at `a = M`, for `r > M`. -/
theorem tortE_hasDerivAt {M r : ℝ} (hr : M < r) : HasDerivAt (tortE M) ((r ^ 2 + M ^ 2) / Del M M r) r := by
  have h0 : r - M ≠ 0 := (sub_pos.2 hr).ne'
  have h1 : HasDerivAt (fun s : ℝ => s - M) 1 r := (hasDerivAt_id' r).sub_const M
  have h := ((hasDerivAt_id' r).fun_add ((h1.log h0).const_mul (2 * M))).fun_sub ((hasDerivAt_const r (2 * M ^ 2)).fun_div h1 h0)
  refine h.congr_deriv ?_
  rw [Del_extremal]
  field_simp
  ring

theorem tortE_continuousOn (M : ℝ) : ContinuousOn (tortE M) (Ioi M) :=
  fun _ hr => (tortE_hasDerivAt hr).continuousAt.continuousWithinAt

/-- `dr*/dr ≥ 1` outside the horizon, for `0 < M`. -/
theorem one_le_deriv_tortE {M : ℝ} (hM : 0 < M) {r : ℝ} (hr : M < r) : 1 ≤ deriv (tortE M) r := by
  have h0 : 0 < r - M := sub_pos.2 hr
  rw [(tortE_hasDerivAt hr).deriv, Del_extremal, one_le_div (by positivity)]
  nlinarith [mul_pos hM (hM.trans hr)]

/-- **`r* − r` is nondecreasing outside the horizon**, for `0 < M`. -/
theorem tortE_sub_ge {M : ℝ} (hM : 0 < M) {r s : ℝ} (hr : M < r) (hrs : r ≤ s) : s - r ≤ tortE M s - tortE M r := by
  have H := (convex_Ioi M).mul_sub_le_image_sub_of_le_deriv (tortE_continuousOn M)
    (fun x hx => by
      rw [interior_Ioi] at hx
      exact (tortE_hasDerivAt hx).differentiableAt.differentiableWithinAt)
    (C := 1) (fun x hx => by rw [interior_Ioi] at hx; exact one_le_deriv_tortE hM hx) r hr s (hr.trans_le hrs) hrs
  linarith

/-- **The extremal tortoise coordinate is strictly increasing on `(M, ∞)`**, for `0 < M`. -/
theorem tortE_strictMonoOn {M : ℝ} (hM : 0 < M) : StrictMonoOn (tortE M) (Ioi M) := by
  intro r hr s _ hrs
  have := tortE_sub_ge hM hr hrs.le
  linarith

theorem tortE_atTop {M : ℝ} (hM : 0 < M) : Tendsto (tortE M) atTop atTop := by
  have h1 : Tendsto (fun s : ℝ => s + (tortE M (M + 1) - (M + 1))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop (M + 1)] with s hs
  have := tortE_sub_ge hM (lt_add_one M) hs
  linarith

/-- The distance `r − M` to the horizon tends to `0` from above as `r → M` from above. -/
theorem sub_tendsto_nhdsGT (M : ℝ) : Tendsto (fun r : ℝ => r - M) (𝓝[>] M) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun r : ℝ => r - M) (𝓝 M) (𝓝 (M - M)) := (continuous_id.sub continuous_const).tendsto M
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 hr))

/-- **At the horizon `r* → −∞`**, for `0 < M`. -/
theorem tortE_atBot {M : ℝ} (hM : 0 < M) : Tendsto (tortE M) (𝓝[>] M) atBot := by
  have hs := sub_tendsto_nhdsGT M
  have h1 : Tendsto (fun r : ℝ => 2 * M * Real.log (r - M)) (𝓝[>] M) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hs).const_mul_atBot (by positivity)
  have h2 : Tendsto (fun r : ℝ => 2 * M ^ 2 * (r - M)⁻¹) (𝓝[>] M) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop (by positivity)
  have h3 : Tendsto (fun r : ℝ => M + 1 + 2 * M * Real.log (r - M)) (𝓝[>] M) atBot := tendsto_atBot_add_const_left _ _ h1
  refine tendsto_atBot_mono' _ ?_ h3
  have h4 : ∀ᶠ r : ℝ in 𝓝[>] M, r < M + 1 := nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one M))
  filter_upwards [h4, h2.eventually_ge_atTop 0] with r hr h5
  unfold tortE
  rw [div_eq_mul_inv]
  linarith

/-- **The extremal tortoise coordinate maps `(M, ∞)` onto `ℝ`**, for `0 < M`. -/
theorem tortE_surjOn {M : ℝ} (hM : 0 < M) : SurjOn (tortE M) (Ioi M) univ := by
  refine (tortE_continuousOn M).surjOn_of_tendsto nonempty_Ioi ?_ ?_
  · exact (tendsto_comp_coe_Ioi_atBot (a := M)).2 (tortE_atBot hM)
  · exact tendsto_comp_val_Ioi_atTop.2 (tortE_atTop hM)

/-! ## The inverse -/

/-- The radius at the extremal tortoise coordinate `x`: the inverse of `tortE` on `(M, ∞)`. -/
def rOfE (M x : ℝ) : ℝ := Function.invFunOn (tortE M) (Ioi M) x

theorem M_lt_rOfE {M : ℝ} (hM : 0 < M) (x : ℝ) : M < rOfE M x := Function.invFunOn_mem (tortE_surjOn hM (mem_univ x))

/-- **`rOfE` is a right inverse of the extremal tortoise coordinate**, for `0 < M`. -/
theorem tortE_rOfE {M : ℝ} (hM : 0 < M) (x : ℝ) : tortE M (rOfE M x) = x := Function.invFunOn_eq (tortE_surjOn hM (mem_univ x))

/-- **`rOfE` is a left inverse of the extremal tortoise coordinate on `(M, ∞)`**, for `0 < M`. -/
theorem rOfE_tortE {M : ℝ} (hM : 0 < M) {r : ℝ} (hr : M < r) : rOfE M (tortE M r) = r :=
  (tortE_strictMonoOn hM).injOn (M_lt_rOfE hM _) hr (tortE_rOfE hM _)

theorem rOfE_strictMono {M : ℝ} (hM : 0 < M) : StrictMono (rOfE M) := by
  intro x y hxy
  have := ((tortE_strictMonoOn hM).lt_iff_lt (M_lt_rOfE hM x) (M_lt_rOfE hM y)).1
  rw [tortE_rOfE hM, tortE_rOfE hM] at this
  exact this hxy

theorem rOfE_lipschitz {M : ℝ} (hM : 0 < M) : LipschitzWith 1 (rOfE M) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · have := (rOfE_strictMono hM).monotone hxy
    linarith [abs_nonneg (x - y)]
  · have := tortE_sub_ge hM (M_lt_rOfE hM y) ((rOfE_strictMono hM).monotone hxy)
    rw [tortE_rOfE hM, tortE_rOfE hM] at this
    linarith [le_abs_self (x - y)]

/-- **The radius is a continuous function of the extremal tortoise coordinate**, for `0 < M`. -/
theorem rOfE_continuous {M : ℝ} (hM : 0 < M) : Continuous (rOfE M) := (rOfE_lipschitz hM).continuous

/-- **At `r* = −∞` the radius tends to `M` from outside**, for `0 < M`. -/
theorem rOfE_tendsto_atBot {M : ℝ} (hM : 0 < M) : Tendsto (rOfE M) atBot (𝓝[>] M) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, Eventually.of_forall (M_lt_rOfE hM)⟩
  · exact Eventually.of_forall fun x => hb.trans (M_lt_rOfE hM x)
  · filter_upwards [eventually_lt_atBot (tortE M b)] with x hx
    have := rOfE_strictMono hM hx
    rwa [rOfE_tortE hM hb] at this

/-- **At `r* = +∞` the radius tends to `+∞`**, for `0 < M`. -/
theorem rOfE_tendsto_atTop {M : ℝ} (hM : 0 < M) : Tendsto (rOfE M) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb : M < max b (M + 1) := (lt_add_one _).trans_le (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (tortE M (max b (M + 1)))] with x hx
  have := (rOfE_strictMono hM).monotone hx
  rw [rOfE_tortE hM hb] at this
  exact (le_max_left _ _).trans this

/-- **`dr/dr* = (r − M)²/(r² + M²)`**, for `0 < M`. -/
theorem rOfE_hasDerivAt {M : ℝ} (hM : 0 < M) (x : ℝ) :
    HasDerivAt (rOfE M) ((rOfE M x - M) ^ 2 / (rOfE M x ^ 2 + M ^ 2)) x := by
  have hr := M_lt_rOfE hM x
  have h0 : 0 < rOfE M x - M := sub_pos.2 hr
  have hd := tortE_hasDerivAt hr
  rw [Del_extremal] at hd
  have h := HasDerivAt.of_local_left_inverse (rOfE_continuous hM).continuousAt hd (by positivity)
    (Eventually.of_forall (tortE_rOfE hM))
  rwa [inv_div] at h

/-! ## The rate at the degenerate horizon -/

/-- **The rate at the degenerate horizon: `(r − M) x → −2M²`** as `x → −∞`, for `0 < M`. -/
theorem rOfE_mul_tendsto {M : ℝ} (hM : 0 < M) : Tendsto (fun x => (rOfE M x - M) * x) atBot (𝓝 (-(2 * M ^ 2))) := by
  have c : Continuous fun r : ℝ => (r - M) * r + 2 * M * ((r - M) * Real.log (r - M)) - 2 * M ^ 2 := by
    have := Real.continuous_mul_log.comp (continuous_id.sub (continuous_const (y := M)))
    exact ((by fun_prop : Continuous fun r : ℝ => (r - M) * r).add (this.const_mul (2 * M))).sub continuous_const
  have t := c.tendsto M
  simp only [sub_self, zero_mul, mul_zero, add_zero, zero_sub] at t
  refine ((t.mono_left nhdsWithin_le_nhds).comp (rOfE_tendsto_atBot hM)).congr fun x => ?_
  have h0 : rOfE M x - M ≠ 0 := (sub_pos.2 (M_lt_rOfE hM x)).ne'
  have e : (rOfE M x - M) * x = (rOfE M x - M) * tortE M (rOfE M x) := by rw [tortE_rOfE hM]
  simp only [Function.comp_apply]
  rw [e]
  unfold tortE
  field_simp

/-- **`r − M = O(1/x)` as `x → −∞`**, for `0 < M`. -/
theorem rOfE_sub_isBigO {M : ℝ} (hM : 0 < M) : (fun x => rOfE M x - M) =O[atBot] fun x : ℝ => x⁻¹ := by
  have b := ((rOfE_mul_tendsto hM).isBigO_one ℝ).mul (isBigO_refl (fun x : ℝ => x⁻¹) atBot)
  refine (b.congr' ?_ (Eventually.of_forall fun x => one_mul _))
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [mul_assoc, mul_inv_cancel₀ hx.ne, mul_one]

end RH.GravityLaw.Greybody
