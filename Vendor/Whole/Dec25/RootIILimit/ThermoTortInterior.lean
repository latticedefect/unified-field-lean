import Vendor.Whole.Dec25.RootIILimit.ThermoFlip

/-!
# The tortoise coordinate between the horizons, known only by its derivative, gives the surface gravity

**Used by name.** `Horizon.rstar`, `Horizon.hasDerivAt_rstar` (`Vendor/Whole/Dec24/GravityLaw/Horizon/Ingoing.lean`; `rstar` is the same function as
`Bogoliubov.tort`, and its derivative is proved there at every `r` off the two horizons, so also between them); `Bogoliubov.tort`
(`Bogoliubov/Modes.lean`); `tort_outer`, `tort_inner`, `HoleEnd.P_sub`, `rate_of_limits` (`ThermoFlip.lean`); `gowdyKappa`, `HoleEnd.kappa_tendsto`
(`ThermoHorizon.lean`); `outer_numbers`, `inner_numbers` (`ThermoFirstLaw.lean`).

**New here.**
* `tort_hasDerivAt_off`, **`tort_hasDerivAt_interior`**: `dr*/dr = (r² + a²)/Δ` for the tree's `tort`, `Del`, at `r₋ < r < r₊`, for either sign of `a`.
* `IsTortoise M a F`: `F` is differentiable between the horizons with that derivative. No surface gravity is in it.
  `IsTortoise.eq_add`: such an `F` is `tort` plus a constant there.
* **`tort_slots_iff`**: `r + log|r − r₊|/(2κ) − log|r − r₋|/(2κ')` is a tortoise coordinate only for `κ = κ₊`, `κ' = κ₋`.
* **`tortoise_rate_outer_iff`**, **`tortoise_rate_inner_iff`**: for every tortoise coordinate `F`, `log(height) − c F` has a finite limit along the
  hole's path if and only if `c = κ₊` (at the inner horizon: `c = −κ₋`).
* **`tortoise_rate_is_gravity`**: with `κ` the limit of `e^((λ+τ−2P)/4)`, read off the Gowdy fields: the only such `c` is `κ`.
* **`tortoise_flip_rate`**: the rate of `log(height)` in `F` over `2π` is the flip rate `1/β(κ) = T(κ)`, `κ` the number read off the fields.

**Triviality check.** `ThermoFlip.flip_rate_outer` holds with any nonzero constant in the slot of `κ₊` in the formula of `r*`. Here the
formula is not used in the statements; `tort_slots_iff` says the function with another constant is not a tortoise coordinate. What the proof uses of the hole
is: `Δ` has a simple zero at `r₊`, with residue `1/(2κ₊)` for `(r² + a²)/Δ`, and the velocity of the path is `1`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open RH.KerrComplexTime (rp rm kp km omp omm)
open RH.FlipTemperature (temp beta flipRate_eq_temp)
open RH.GravityLaw.Bogoliubov (tort)
open RH.GravityLaw.Horizon (Del Del_eq)
open RH.GravityLaw.KerrMirror (rIn kerrPin kerrPin_eq)
open scoped Topology

variable {M a k Z₀ : ℝ} {q : Coord 2} {F : ℝ → ℝ}

/-! ## 1. The derivative between the horizons -/

theorem horizons_abs (M a : ℝ) : rp M |a| = rp M a ∧ rm M |a| = rm M a ∧ kp M |a| = kp M a ∧ km M |a| = km M a := by
  unfold kp km rp rm RH.KerrComplexTime.D; simp only [sq_abs, and_self]

/-- `dr*/dr = (r² + a²)/Δ` at every `r` off the two horizons. -/
theorem tort_hasDerivAt_off (h : |a| < M) {r : ℝ} (h1 : r ≠ rp M a) (h2 : r ≠ rm M a) :
    HasDerivAt (tort M a) ((r ^ 2 + a ^ 2) / Del M a r) r := by
  obtain ⟨e1, e2, e3, e4⟩ := horizons_abs M a
  have d := RH.GravityLaw.Horizon.hasDerivAt_rstar (abs_nonneg a) h (r := r) (by rwa [e1]) (by rwa [e2])
  have e : RH.GravityLaw.Horizon.rstar M |a| = tort M a := by
    funext s; unfold RH.GravityLaw.Horizon.rstar tort; rw [e1, e2, e3, e4]
  rw [e] at d
  refine d.congr_deriv ?_
  unfold Del; simp only [sq_abs]

/-- **`tort` is the tortoise coordinate between the horizons.** -/
theorem tort_hasDerivAt_interior (h : |a| < M) {r : ℝ} (hr : r ∈ Ioo (rm M a) (rp M a)) :
    HasDerivAt (tort M a) ((r ^ 2 + a ^ 2) / Del M a r) r := tort_hasDerivAt_off h hr.2.ne hr.1.ne'

/-- **A tortoise coordinate of the interior**: a function with the derivative `(r² + a²)/Δ` between the horizons. -/
def IsTortoise (M a : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioo (rm M a) (rp M a), HasDerivAt F ((r ^ 2 + a ^ 2) / Del M a r) r

theorem isTortoise_tort (h : |a| < M) : IsTortoise M a (tort M a) := fun _ hr => tort_hasDerivAt_interior h hr

/-- A tortoise coordinate is `tort` up to a constant. -/
theorem IsTortoise.eq_add (hF : IsTortoise M a F) (h : |a| < M) :
    ∃ C, ∀ r ∈ Ioo (rm M a) (rp M a), F r = tort M a r + C := by
  have hd : 0 < RH.KerrComplexTime.D M a := by
    unfold RH.KerrComplexTime.D
    exact Real.sqrt_pos.2 (by have := sq_lt_sq' (by linarith [neg_abs_le a, abs_nonneg a]) ((le_abs_self a).trans_lt h); linarith)
  have hM : M ∈ Ioo (rm M a) (rp M a) := by unfold rm rp; constructor <;> linarith
  refine ⟨F M - tort M a M, fun r hr => ?_⟩
  have d : ∀ s ∈ Ioo (rm M a) (rp M a), HasDerivAt (fun x => F x - tort M a x) 0 s := fun s hs =>
    ((hF s hs).fun_sub (tort_hasDerivAt_interior h hs)).congr_deriv (sub_self _)
  have : F r - tort M a r = F M - tort M a M := isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun x => F x - tort M a x) isPreconnected_Ioo
    (fun s hs => (d s hs).differentiableAt.differentiableWithinAt) (fun s hs => (d s hs).deriv) hr hM
  linarith

/-- **The two constants in the formula of the tortoise coordinate are forced**: with `κ`, `κ'` in the places of `κ₊`, `κ₋` the function is a
tortoise coordinate if and only if `κ = κ₊` and `κ' = κ₋`. -/
theorem tort_slots_iff (h : |a| < M) {κ κ' : ℝ} :
    IsTortoise M a (fun r => r + (1 / (2 * κ)) * log (r - rp M a) - (1 / (2 * κ')) * log (r - rm M a)) ↔
      κ = kp M a ∧ κ' = km M a := by
  constructor
  · intro hF
    have hd : 0 < RH.KerrComplexTime.D M a := by
      unfold RH.KerrComplexTime.D
      exact Real.sqrt_pos.2 (by have := sq_lt_sq' (by linarith [neg_abs_le a, abs_nonneg a]) ((le_abs_self a).trans_lt h); linarith)
    have key : ∀ r ∈ Ioo (rm M a) (rp M a),
        (1 / (2 * κ) - 1 / (2 * kp M a)) * (r - rm M a) = (1 / (2 * κ') - 1 / (2 * km M a)) * (r - rp M a) := by
      intro r hr
      have s1 : r - rp M a ≠ 0 := sub_ne_zero.2 hr.2.ne
      have s2 : r - rm M a ≠ 0 := sub_ne_zero.2 hr.1.ne'
      have d : ∀ A B : ℝ, HasDerivAt (fun r => r + A * log (r - rp M a) - B * log (r - rm M a))
          (1 + A * (1 / (r - rp M a)) - B * (1 / (r - rm M a))) r := fun A B =>
        ((hasDerivAt_id' r).fun_add ((((hasDerivAt_id' r).sub_const _).log s1).const_mul A)).fun_sub
          ((((hasDerivAt_id' r).sub_const _).log s2).const_mul B)
      have e1 := (d _ _).unique (hF r hr)
      have e2 : 1 + 1 / (2 * kp M a) * (1 / (r - rp M a)) - 1 / (2 * km M a) * (1 / (r - rm M a)) = _ :=
        (d _ _).unique (tort_hasDerivAt_interior h hr)
      have e3 := e1.trans e2.symm
      generalize 1 / (2 * κ) = A at *
      generalize 1 / (2 * κ') = B at *
      generalize 1 / (2 * kp M a) = A' at *
      generalize 1 / (2 * km M a) = B' at *
      clear e1 e2 d
      field_simp at e3
      linear_combination e3
    have hm : rm M a = M - RH.KerrComplexTime.D M a := rfl
    have hp : rp M a = M + RH.KerrComplexTime.D M a := rfl
    rw [hm, hp] at key
    generalize RH.KerrComplexTime.D M a = D at *
    have k1 := key M ⟨by linarith, by linarith⟩
    have k2 := key (M + D / 2) ⟨by linarith, by linarith⟩
    have a1 : (1 / (2 * κ) - 1 / (2 * kp M a)) * D = 0 := by linear_combination k2 - k1 / 2
    have a2 : (1 / (2 * κ') - 1 / (2 * km M a)) * D = 0 := by linear_combination k1 - a1
    have b1 := sub_eq_zero.1 ((mul_eq_zero.1 a1).resolve_right hd.ne')
    have b2 := sub_eq_zero.1 ((mul_eq_zero.1 a2).resolve_right hd.ne')
    simp only [one_div, inv_inj] at b1 b2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact isTortoise_tort h

/-! ## 2. The path of the hole -/

theorem abs_lt_of_sub (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : |a| < M :=
  abs_lt_of_sq_lt_sq (by nlinarith [pow_pos hk 2]) hM.le

/-- Both wedges lie between the horizons. -/
theorem radius_mem (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    rK M k q ∈ Ioo (rm M a) (rp M a) ∧ rIn M k q ∈ Ioo (rm M a) (rp M a) := by
  obtain ⟨h0, h1, -, -, -⟩ := chart_range hk hq
  have hx : xK k q < 1 := by nlinarith
  have hD := (outer_numbers hk hkM).1
  have h2 : k * xK k q < k := by nlinarith
  have h3 : 0 < k * xK k q := mul_pos hk h0
  unfold rIn rm rp
  rw [hD, rK_xK]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem eventually_path (hk : 0 < k) (hZ : |Z₀| < k) : ∀ᶠ t in atTop, pt t Z₀ ∈ wedge k :=
  (tendsto_path Z₀).eventually (end_lim hk hZ).1

theorem IsTortoise.outer (hF : IsTortoise M a F) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    ∃ C, Tendsto (fun t => kp M a * F (rK M k (pt t Z₀)) + t) atTop (𝓝 C) := by
  obtain ⟨c, hc⟩ := hF.eq_add (abs_lt_of_sub hM hk hkM)
  obtain ⟨C, h1⟩ := tort_outer hM hk hkM hZ
  refine ⟨_, (h1.add_const (kp M a * c)).congr' ((eventually_path hk hZ).mono fun t ht => ?_)⟩
  simp only [hc _ (radius_mem hk hkM ht).1]; ring

theorem IsTortoise.inner (hF : IsTortoise M a F) (hM : 0 < M) (ha : a ≠ 0) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (hZ : |Z₀| < k) : ∃ C, Tendsto (fun t => km M a * F (rIn M k (pt t Z₀)) - t) atTop (𝓝 C) := by
  obtain ⟨c, hc⟩ := hF.eq_add (abs_lt_of_sub hM hk hkM)
  obtain ⟨C, h1⟩ := tort_inner hM ha hk hkM hZ
  refine ⟨_, (h1.add_const (km M a * c)).congr' ((eventually_path hk hZ).mono fun t ht => ?_)⟩
  simp only [hc _ (radius_mem hk hkM ht).2]; ring

/-- If `κ u + s t` and `y + t` converge, `s = ±1`, then `y − c u` converges only for `c = s κ`. -/
theorem rate_unique {u y : ℝ → ℝ} {κ s C c₀ c : ℝ} (hκ : κ ≠ 0) (hs : s * s = 1)
    (h1 : Tendsto (fun t => κ * u t + s * t) atTop (𝓝 C)) (h2 : Tendsto (fun t => y t + t) atTop (𝓝 c₀)) :
    (∃ D, Tendsto (fun t => y t - c * u t) atTop (𝓝 D)) ↔ c = s * κ := by
  constructor
  · rintro ⟨D, h3⟩
    by_contra hne
    have h4 := (h2.sub h3).sub ((h1.const_mul (c / κ)))
    have h5 : Tendsto (fun t : ℝ => (1 - c * s / κ) * t) atTop (𝓝 (c₀ - D - c / κ * C)) :=
      h4.congr fun t => by field_simp; ring
    have hn : 1 - c * s / κ ≠ 0 := fun h0 => hne (by
      have : c * s = κ := by field_simp at h0; linarith
      linear_combination s * this - c * hs)
    have h6 := h5.const_mul (1 - c * s / κ)⁻¹
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ (h6.congr fun t => inv_mul_cancel_left₀ hn t)
  · rintro rfl
    exact ⟨_, (rate_of_limits hκ hs h1 h2).1⟩

theorem log_height (M a k : ℝ) (q : Coord 2) : log (HoleTable.holeShape M a k q).im = -kerrP M a k q := by
  rw [HoleTable.holeShape_im, log_exp]

/-- **`κ₊` is the only rate at the outer horizon**: for every tortoise coordinate `F` of the interior, known by its derivative alone,
`log(height of the hole's path) − c F(r)` has a finite limit if and only if `c = κ₊`. -/
theorem tortoise_rate_outer_iff (hF : IsTortoise M a F) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k)
    {c : ℝ} :
    (∃ C, Tendsto (fun t => log (HoleTable.holeShape M a k (pt t Z₀)).im - c * F (rK M k (pt t Z₀))) atTop (𝓝 C)) ↔
      c = kp M a := by
  have h := HoleEnd.outer hM hk hkM
  have hκ : kp M a ≠ 0 := by rw [← (outer_numbers hk hkM).2.1]; exact h.endKappa_pos.ne'
  obtain ⟨C, h1⟩ := hF.outer hM hk hkM hZ
  obtain ⟨c₀, h2⟩ := h.P_sub hZ
  simp only [log_height]
  have := rate_unique (u := fun t => F (rK M k (pt t Z₀))) (y := fun t => -kerrP M a k (pt t Z₀)) (s := 1) (c := c) hκ (one_mul 1)
    (by simpa only [one_mul] using h1) (h2.neg.congr fun t => by ring)
  rwa [one_mul] at this

/-- **`−κ₋` is the only rate at the inner horizon.** -/
theorem tortoise_rate_inner_iff (hF : IsTortoise M a F) (hM : 0 < M) (ha : a ≠ 0) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (hZ : |Z₀| < k) {c : ℝ} :
    (∃ C, Tendsto (fun t => log (exp (-kerrPin M a k (pt t Z₀))) - c * F (rIn M k (pt t Z₀))) atTop (𝓝 C)) ↔ c = -km M a := by
  have h := HoleEnd.inner hM ha hk hkM
  have hκ : km M a ≠ 0 := by rw [← (inner_numbers hk hkM).1]; exact h.endKappa_pos.ne'
  obtain ⟨C, h1⟩ := hF.inner hM ha hk hkM hZ
  obtain ⟨c₀, h2⟩ := h.P_sub hZ
  rw [← kerrPin_eq] at h2
  simp only [log_exp]
  have := rate_unique (u := fun t => F (rIn M k (pt t Z₀))) (y := fun t => -kerrPin M a k (pt t Z₀)) (s := -1) (c := c) hκ
    (by norm_num) (h1.congr fun t => by ring) (h2.neg.congr fun t => by ring)
  rwa [neg_one_mul] at this

/-- **The rate is the surface gravity read off the fields.** Let `κ` be the limit of `e^((λ + τ − 2P)/4)` at the horizon and `F` any function with
`dF/dr = (r² + a²)/Δ` between the horizons. Then `c = κ` is the only number for which `log(height) − c F` has a finite limit. -/
theorem tortoise_rate_is_gravity (hF : IsTortoise M a F) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k)
    {κ : ℝ} (hκ : Tendsto (fun t => gowdyKappa (kerrP M a k) (kerrLam M a k) (pt t Z₀)) atTop (𝓝 κ)) {c : ℝ} :
    (∃ C, Tendsto (fun t => log (HoleTable.holeShape M a k (pt t Z₀)).im - c * F (rK M k (pt t Z₀))) atTop (𝓝 C)) ↔ c = κ := by
  have e := tendsto_nhds_unique hκ
    (along_path (f := gowdyKappa (kerrP M a k) (kerrLam M a k)) ((HoleEnd.outer hM hk hkM).kappa_tendsto hZ))
  rw [e, (outer_numbers hk hkM).2.1]
  exact tortoise_rate_outer_iff hF hM hk hkM hZ

/-- **The flip rate is the temperature of the fields**, for every tortoise coordinate: `log(height)/(2π F) → 1/β(κ) = κ/2π`, `κ` the limit
of `e^((λ + τ − 2P)/4)`. -/
theorem tortoise_flip_rate (hF : IsTortoise M a F) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k)
    {κ : ℝ} (hκ : Tendsto (fun t => gowdyKappa (kerrP M a k) (kerrLam M a k) (pt t Z₀)) atTop (𝓝 κ)) :
    Tendsto (fun t => log (HoleTable.holeShape M a k (pt t Z₀)).im / (2 * π * F (rK M k (pt t Z₀)))) atTop (𝓝 (1 / beta κ)) ∧
      1 / beta κ = temp κ := by
  have h := HoleEnd.outer hM hk hkM
  have e := tendsto_nhds_unique hκ
    (along_path (f := gowdyKappa (kerrP M a k) (kerrLam M a k)) (h.kappa_tendsto hZ))
  rw [(outer_numbers hk hkM).2.1] at e
  subst e
  have hκ0 : kp M a ≠ 0 := by rw [← (outer_numbers hk hkM).2.1]; exact h.endKappa_pos.ne'
  obtain ⟨C, h1⟩ := hF.outer hM hk hkM hZ
  obtain ⟨c₀, h2⟩ := h.P_sub hZ
  have key := (rate_of_limits (u := fun t => F (rK M k (pt t Z₀))) (y := fun t => -kerrP M a k (pt t Z₀)) (s := 1) hκ0
    (one_mul 1) (by simpa only [one_mul] using h1) (h2.neg.congr fun t => by ring)).2
  simp only [one_mul] at key
  simp only [log_height]
  refine ⟨?_, flipRate_eq_temp _⟩
  rw [flipRate_eq_temp]
  exact key

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.tort_hasDerivAt_interior
#print axioms RH.GravityLaw.RootIILimit.IsTortoise.eq_add
#print axioms RH.GravityLaw.RootIILimit.tort_slots_iff
#print axioms RH.GravityLaw.RootIILimit.tortoise_rate_outer_iff
#print axioms RH.GravityLaw.RootIILimit.tortoise_rate_inner_iff
#print axioms RH.GravityLaw.RootIILimit.tortoise_rate_is_gravity
#print axioms RH.GravityLaw.RootIILimit.tortoise_flip_rate
