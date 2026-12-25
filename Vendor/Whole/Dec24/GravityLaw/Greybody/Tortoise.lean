import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Kruskal

/-!
# The radius as a function of the tortoise coordinate

Outside the outer horizon of Kerr, `0 ≤ a < M`, for the tortoise coordinate `Bogoliubov.tort`:

* `tort_sub_ge`: `r* − r` is nondecreasing, because `dr*/dr = (r² + a²)/Δ ≥ 1`.
* `tort_continuousOn`, `tort_strictMonoOn`, `tort_atTop`, `tort_surjOn`: `r*` is a strictly increasing continuous map of `(r₊, ∞)`
  onto `ℝ`.
* `rOf`: its inverse. `rp_lt_rOf`, `tort_rOf`, `rOf_tort`: it is a two-sided inverse with values in `(r₊, ∞)`.
* `rOf_strictMono`, `rOf_continuous`, `rOf_tendsto_atBot`, `rOf_tendsto_atTop`: it is increasing, continuous (`rOf_lipschitz`: with
  constant `1`), and goes to `r₊` at `−∞` and to `∞` at `+∞`.

On the proof path: the radial equation of `Bogoliubov.kerr_mode` is an equation on the whole line in `r*`, and `rOf` writes its
coefficient as a function on that line (`Greybody.Potential`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set RH.GravityLaw.Bogoliubov
open RH.GravityLaw.Horizon (Del rp_pos')
open RH.KerrComplexTime (rp)

/-! ## The tortoise coordinate is an increasing bijection -/

theorem tort_continuousOn {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : ContinuousOn (tort M a) (Ioi (rp M a)) :=
  fun _ hr => (tort_hasDerivAt ha h hr).continuousAt.continuousWithinAt

/-- `dr*/dr ≥ 1` outside the horizon. -/
theorem one_le_deriv_tort {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) : 1 ≤ deriv (tort M a) r := by
  have h0 : 0 < r := (rp_pos' ha h).trans hr
  have hM : 0 < M := ha.trans_lt h
  rw [(tort_hasDerivAt ha h hr).deriv, one_le_div (Del_pos ha h hr)]
  unfold Del
  nlinarith [mul_pos hM h0]

/-- **`r* − r` is nondecreasing outside the horizon.** -/
theorem tort_sub_ge {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r s : ℝ} (hr : rp M a < r) (hrs : r ≤ s) :
    s - r ≤ tort M a s - tort M a r := by
  have H := (convex_Ioi (rp M a)).mul_sub_le_image_sub_of_le_deriv (tort_continuousOn ha h)
    (fun x hx => by
      rw [interior_Ioi] at hx
      exact (tort_hasDerivAt ha h hx).differentiableAt.differentiableWithinAt)
    (C := 1) (fun x hx => by rw [interior_Ioi] at hx; exact one_le_deriv_tort ha h hx) r hr s (hr.trans_le hrs) hrs
  linarith

/-- **The tortoise coordinate is strictly increasing on `(r₊, ∞)`.** -/
theorem tort_strictMonoOn {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : StrictMonoOn (tort M a) (Ioi (rp M a)) := by
  intro r hr s _ hrs
  have := tort_sub_ge ha h hr hrs.le
  linarith

theorem tort_atTop {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : Tendsto (tort M a) atTop atTop := by
  have h1 : Tendsto (fun s : ℝ => s + (tort M a (rp M a + 1) - (rp M a + 1))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop (rp M a + 1)] with s hs
  have := tort_sub_ge ha h (lt_add_one (rp M a)) hs
  linarith

/-- **The tortoise coordinate maps `(r₊, ∞)` onto `ℝ`.** -/
theorem tort_surjOn {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : SurjOn (tort M a) (Ioi (rp M a)) univ := by
  refine (tort_continuousOn ha h).surjOn_of_tendsto nonempty_Ioi ?_ ?_
  · exact (tendsto_comp_coe_Ioi_atBot (a := rp M a)).2 (tort_atBot ha h)
  · exact tendsto_comp_val_Ioi_atTop.2 (tort_atTop ha h)

/-! ## The inverse -/

/-- The radius at the tortoise coordinate `x`: the inverse of `tort` on `(r₊, ∞)`. -/
def rOf (M a x : ℝ) : ℝ := Function.invFunOn (tort M a) (Ioi (rp M a)) x

theorem rp_lt_rOf {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (x : ℝ) : rp M a < rOf M a x :=
  Function.invFunOn_mem (tort_surjOn ha h (mem_univ x))

/-- **`rOf` is a right inverse of the tortoise coordinate.** -/
theorem tort_rOf {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (x : ℝ) : tort M a (rOf M a x) = x :=
  Function.invFunOn_eq (tort_surjOn ha h (mem_univ x))

/-- **`rOf` is a left inverse of the tortoise coordinate on `(r₊, ∞)`.** -/
theorem rOf_tort {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) : rOf M a (tort M a r) = r :=
  (tort_strictMonoOn ha h).injOn (rp_lt_rOf ha h _) hr (tort_rOf ha h _)

theorem rOf_strictMono {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : StrictMono (rOf M a) := by
  intro x y hxy
  have := ((tort_strictMonoOn ha h).lt_iff_lt (rp_lt_rOf ha h x) (rp_lt_rOf ha h y)).1
  rw [tort_rOf ha h, tort_rOf ha h] at this
  exact this hxy

theorem rOf_lipschitz {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : LipschitzWith 1 (rOf M a) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · have := (rOf_strictMono ha h).monotone hxy
    linarith [abs_nonneg (x - y)]
  · have := tort_sub_ge ha h (rp_lt_rOf ha h y) ((rOf_strictMono ha h).monotone hxy)
    rw [tort_rOf ha h, tort_rOf ha h] at this
    linarith [le_abs_self (x - y)]

/-- **The radius is a continuous function of the tortoise coordinate.** -/
theorem rOf_continuous {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : Continuous (rOf M a) := (rOf_lipschitz ha h).continuous

/-- **At `r* = −∞` the radius tends to `r₊` from outside.** -/
theorem rOf_tendsto_atBot {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : Tendsto (rOf M a) atBot (𝓝[>] rp M a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, Eventually.of_forall (rp_lt_rOf ha h)⟩
  · exact Eventually.of_forall fun x => hb.trans (rp_lt_rOf ha h x)
  · filter_upwards [eventually_lt_atBot (tort M a b)] with x hx
    have := rOf_strictMono ha h hx
    rwa [rOf_tort ha h hb] at this

/-- **At `r* = +∞` the radius tends to `+∞`.** -/
theorem rOf_tendsto_atTop {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : Tendsto (rOf M a) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb : rp M a < max b (rp M a + 1) := (lt_add_one _).trans_le (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (tort M a (max b (rp M a + 1)))] with x hx
  have := (rOf_strictMono ha h).monotone hx
  rw [rOf_tort ha h hb] at this
  exact (le_max_left _ _).trans this

end RH.GravityLaw.Greybody
