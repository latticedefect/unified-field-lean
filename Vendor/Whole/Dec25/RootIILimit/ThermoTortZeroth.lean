import Vendor.Whole.Dec25.RootIILimit.ThermoFirstLaw

/-!
# The zeroth law of the hole's horizon, from the derivatives of its Gowdy fields

**Used by name.** `kappa_flux`, `gowdyKappa`, `tendsto_integral_end`, `end_lim`, `eventually_segment`, `HoleEnd.contDiffAt_P`, `_Q`, `_lam`
(`ThermoHorizon.lean`); `HoleEnd.spin_potential`, `spinPot`, `spinDensity`, `chart_partials`, `gtf_div_gff`, `gff_bigB` (`ThermoField.lean`);
`hasDerivAt_theta`, `hasDerivAt_tau` (`Vendor/Whole/Dec24/GravityLaw/Gowdy/Null.lean`); `waveP`, `FieldEquations`, `LambdaEquations` (`Gowdy/Ricci.lean`).
Limits are joint, `τ → ∞` and `Z → Z₀`.

**New here.**
* **`kappa_slope_tendsto`**: on any solution of the equations for `λ`, if `P_τ → v`, `P_Z → p`, `Q_Z → b` and the spin density `e^(2P) Q_τ → s`, then
  `∂_Z log gowdyKappa → ((v − 1) p + b s)/2`. So velocity `1` alone does not give a constant surface gravity: the second condition is `b s = 0`, and `b = 0` is that the
  angular velocity `−lim Q` is constant.
* **`zeroth_law`**: for any solution on the wedge with `P_τ → 1`, `P_Z` and `e^(2P) Q_τ` convergent and `Q_Z → 0`: if `gowdyKappa → κ` and `Q → −Ω` at one
  latitude, then at every latitude, with the same `κ` and `Ω`.
* **`QZ_zero_of_velocity_one`**: the second condition is forced by the field equation for `P`: if `P − τ` converges, `P_τ → 1`, `e^(2P) Q_τ` converges,
  `e^(−2τ) P_ZZ → 0` and `Q_Z → b`, then `b = 0`. **`zeroth_law_of_field`**: the zeroth law with `Q_Z → 0` replaced by "`Q_Z` converges".
* `pot_tau_tendsto`, `pot_Z_tendsto`: the limits of the derivatives of a function of `(r, cos θ)` at the horizon.
* **`HoleEnd.horizon_jet`**: the hole meets every condition, at either horizon. **`HoleEnd.zeroth_law`**: so its surface gravity and angular velocity at one
  latitude are those at every latitude.

**Triviality check.** `HoleEnd.kappa_tendsto` and `HoleEnd.Q_tendsto` already give the two constants from the closed form of the metric; `HoleEnd.zeroth_law` does
not use them, and gives constancy, not the values. That the conditions hold for the hole does use its closed form (`x = cos u` and `Q` do not depend on the latitude
at the horizon). `KerrVelocity.kerr_freeLimit` already has `P_τ → 1` and `e^P Q_τ → 0` at the outer horizon (on shrinking intervals); `horizon_jet` is the joint limit, at both
horizons, with `P_Z`, `Q_Z` and the spin density. `zeroth_law_of_field` is a statement about solutions; that the hole meets its hypothesis on `P_ZZ` is not proved here.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open scoped Topology

variable {m a k Z₀ : ℝ} {q : Coord 2} {P Q lam : Coord 2 → ℝ}

/-! ## 1. Any solution -/

theorem log_gowdyKappa (P lam : Coord 2 → ℝ) : (fun p => log (gowdyKappa P lam p)) = fun p => (lam p + p 0 - 2 * P p) / 4 := by
  funext p; unfold gowdyKappa; rw [log_exp]

/-- **The slope of the surface gravity along the horizon**: `∂_Z log κ → ((v − 1) p + b s)/2`, with `v = lim P_τ`, `p = lim P_Z`, `b = lim Q_Z`,
`s = lim e^(2P) Q_τ`. -/
theorem kappa_slope_tendsto (hk : 0 < k) (hZ : |Z₀| < k) (hP : ∀ q ∈ wedge k, DifferentiableAt ℝ P q)
    (hl : ∀ q ∈ wedge k, DifferentiableAt ℝ lam q) (hL : LambdaEquations P Q lam (wedge k)) {v p b s : ℝ}
    (hv : Tendsto (fun x : ℝ × ℝ => coordPartial 0 P (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 v))
    (hp : Tendsto (fun x : ℝ × ℝ => coordPartial 1 P (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 p))
    (hb : Tendsto (fun x : ℝ × ℝ => coordPartial 1 Q (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 b))
    (hs : Tendsto (fun x : ℝ × ℝ => spinDensity P Q (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 s)) :
    Tendsto (fun x : ℝ × ℝ => coordPartial 1 (fun p => log (gowdyKappa P lam p)) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (((v - 1) * p + b * s) / 2)) := by
  refine ((((hv.sub_const 1).mul hp).add (hb.mul hs)).div_const 2).congr' ((end_lim hk hZ).1.mono fun x hx => ?_)
  refine Eq.trans ?_ (kappa_flux hL hx (hP _ hx) (hl _ hx)).symm
  unfold spinDensity
  ring

/-- A function whose `Z`-derivative goes out at the horizon takes there the same values at all latitudes. -/
theorem const_along_horizon {f : Coord 2 → ℝ} (hf : ∀ q ∈ wedge k, ContDiffAt ℝ 2 f q)
    (h0 : ∀ Z, |Z| < k → Tendsto (fun x : ℝ × ℝ => coordPartial 1 f (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 0)) {Z₁ Z : ℝ}
    (h1 : |Z₁| < k) (h2 : |Z| < k) : Tendsto (fun t => f (pt t Z) - f (pt t Z₁)) atTop (𝓝 0) := by
  have key : ∀ z₁ z₂ : ℝ, |z₁| < k → |z₂| < k → z₁ ≤ z₂ → Tendsto (fun t => f (pt t z₂) - f (pt t z₁)) atTop (𝓝 0) := by
    intro z₁ z₂ h1 h2 h12
    have hz : max |z₁| |z₂| < k := max_lt h1 h2
    have hsub : Icc z₁ z₂ ⊆ Icc (-max |z₁| |z₂|) (max |z₁| |z₂|) :=
      Icc_subset_Icc (by linarith [neg_abs_le z₁, le_max_left |z₁| |z₂|]) (by linarith [le_abs_self z₂, le_max_right |z₁| |z₂|])
    have hev := eventually_segment hz
    have hcont : ∀ᶠ t in atTop, ContinuousOn (fun z => coordPartial 1 f (pt t z)) (Icc z₁ z₂) := hev.mono fun t ht s hs =>
      ((continuousAt_partial (hf _ (ht s (hsub hs))) 1).comp (f := fun z : ℝ => pt t z)
        (continuous_pt_right t).continuousAt).continuousWithinAt
    have t := tendsto_integral_end (f := coordPartial 1 f) (L := fun _ => 0) h12 hcont continuousOn_const
      fun Z hZ => h0 Z (abs_lt_of_mem hz (hsub hZ))
    rw [intervalIntegral.integral_zero] at t
    refine t.congr' ?_
    filter_upwards [hev, hcont] with t ht hc
    rw [← uIcc_of_le h12] at hc hsub
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (pt t s))
      (fun s hs => hasDerivAt_theta ((hf _ (ht s (hsub hs))).differentiableAt two_ne_zero)) hc.intervalIntegrable
  rcases le_total Z₁ Z with h | h
  · exact key _ _ h1 h2 h
  · have := (key _ _ h2 h1 h).neg
    rw [neg_zero] at this
    exact this.congr fun t => neg_sub _ _

/-- **The zeroth law for a Gowdy metric.** On the wedge let `P_τ → 1`, `P_Z` and `e^(2P) Q_τ` converge and `Q_Z → 0` at the horizon. If the surface gravity and
the angular velocity have limits `κ`, `Ω` at one latitude, they have the same limits at every latitude. -/
theorem zeroth_law (hk : 0 < k) (hP : ∀ q ∈ wedge k, ContDiffAt ℝ 2 P q) (hQ : ∀ q ∈ wedge k, ContDiffAt ℝ 2 Q q)
    (hl : ∀ q ∈ wedge k, ContDiffAt ℝ 2 lam q) (hL : LambdaEquations P Q lam (wedge k))
    (hv : ∀ Z, |Z| < k → Tendsto (fun x : ℝ × ℝ => coordPartial 0 P (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 1))
    (hp : ∀ Z, |Z| < k → ∃ p, Tendsto (fun x : ℝ × ℝ => coordPartial 1 P (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 p))
    (hs : ∀ Z, |Z| < k → ∃ s, Tendsto (fun x : ℝ × ℝ => spinDensity P Q (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 s))
    (hb : ∀ Z, |Z| < k → Tendsto (fun x : ℝ × ℝ => coordPartial 1 Q (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 0))
    {κ Ω Z₁ : ℝ} (h1 : |Z₁| < k) (hκ : Tendsto (fun t => gowdyKappa P lam (pt t Z₁)) atTop (𝓝 κ))
    (hΩ : Tendsto (fun t => Q (pt t Z₁)) atTop (𝓝 (-Ω))) :
    ∀ Z, |Z| < k → Tendsto (fun t => gowdyKappa P lam (pt t Z)) atTop (𝓝 κ) ∧ Tendsto (fun t => Q (pt t Z)) atTop (𝓝 (-Ω)) := by
  intro Z hZ
  constructor
  · have hf : ∀ q ∈ wedge k, ContDiffAt ℝ 2 (fun p => log (gowdyKappa P lam p)) q := fun q hq => by
      rw [log_gowdyKappa]
      exact (((hl q hq).add (contDiffAt_c0 q)).sub (contDiffAt_const.mul (hP q hq))).div_const 4
    have t := const_along_horizon hf (fun Z hZ => ?_) h1 hZ
    · have t2 := hκ.mul (Real.continuous_exp.continuousAt.tendsto.comp t)
      rw [exp_zero, mul_one] at t2
      refine t2.congr fun s => ?_
      simp only [Function.comp]
      rw [exp_sub, exp_log (gowdyKappa_pos _ _ _), exp_log (gowdyKappa_pos _ _ _)]
      exact mul_div_cancel₀ _ (gowdyKappa_pos _ _ _).ne'
    · obtain ⟨p, hp⟩ := hp Z hZ
      obtain ⟨s, hs⟩ := hs Z hZ
      have := kappa_slope_tendsto hk hZ (fun q hq => (hP q hq).differentiableAt two_ne_zero)
        (fun q hq => (hl q hq).differentiableAt two_ne_zero) hL (hv Z hZ) hp (hb Z hZ) hs
      simpa using this
  · have t := hΩ.add (const_along_horizon hQ hb h1 hZ)
    rw [add_zero] at t
    exact t.congr fun s => by ring

/-- If `f` and `f'` converge at `+∞`, the limit of `f'` is `0`. -/
theorem deriv_limit_zero {f f' : ℝ → ℝ} {v L : ℝ} (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (h : Tendsto f atTop (𝓝 v))
    (h' : Tendsto f' atTop (𝓝 L)) : L = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hd
  have hc : ∀ t : ℝ, ∃ c, T ≤ t → t < c ∧ f' c = f (t + 1) - f t := fun t => by
    by_cases ht : T ≤ t
    · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one t)
        (fun s hs => (hT s (ht.trans hs.1)).continuousAt.continuousWithinAt) (fun s hs => hT s (ht.trans hs.1.le))
      exact ⟨c, fun _ => ⟨hc.1, by rw [e]; ring⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose c hc using hc
  have h1 : Tendsto c atTop atTop := tendsto_atTop_mono' _ ((eventually_ge_atTop T).mono fun t ht => (hc t ht).1.le) tendsto_id
  have h2 := (h.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub h
  rw [sub_self] at h2
  exact tendsto_nhds_unique (h'.comp h1) (h2.congr' ((eventually_ge_atTop T).mono fun t ht => ((hc t ht).2).symm))

/-- **Where the velocity is `1` the field equation makes the angular velocity constant.** Along the line of one latitude let `P − τ → φ`, `P_τ → 1`, `e^(2P) Q_τ → s`,
`e^(−2τ) P_ZZ → 0`, `Q_Z → b`. Then `P_ττ → −e^(2φ) b²`, so `b = 0`. -/
theorem QZ_zero_of_velocity_one (hk : 0 < k) (hZ : |Z₀| < k) (hP : ∀ q ∈ wedge k, ContDiffAt ℝ 2 P q)
    (hF : FieldEquations P Q (wedge k)) {φ s b : ℝ}
    (h1 : Tendsto (fun t => P (pt t Z₀) - t) atTop (𝓝 φ)) (h2 : Tendsto (fun t => coordPartial 0 P (pt t Z₀)) atTop (𝓝 1))
    (h3 : Tendsto (fun t => spinDensity P Q (pt t Z₀)) atTop (𝓝 s))
    (h4 : Tendsto (fun t => exp (-2 * t) * coordPartial 1 (coordPartial 1 P) (pt t Z₀)) atTop (𝓝 0))
    (h5 : Tendsto (fun t => coordPartial 1 Q (pt t Z₀)) atTop (𝓝 b)) : b = 0 := by
  have hw : ∀ᶠ t in atTop, pt t Z₀ ∈ wedge k := (tendsto_path Z₀).eventually (end_lim hk hZ).1
  have hi : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have e1 : Tendsto (fun t => exp (-(P (pt t Z₀) - t)) * exp (-t)) atTop (𝓝 (exp (-φ) * 0)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp h1.neg).mul hi
  have e2 := Real.continuous_exp.continuousAt.tendsto.comp (h1.const_mul 2)
  have key := (h4.add ((h3.pow 2).mul (e1.pow 2))).sub (e2.mul (h5.pow 2))
  have key' : Tendsto (fun t => coordPartial 0 (coordPartial 0 P) (pt t Z₀)) atTop (𝓝 (0 + s ^ 2 * (exp (-φ) * 0) ^ 2 - exp (2 * φ) * b ^ 2)) := by
    refine key.congr' (hw.mono fun t ht => ?_)
    have e := (hF _ ht).1
    unfold waveP at e
    rw [pt_zero] at e
    have a1 : exp (-(P (pt t Z₀) - t)) * exp (-t) = exp (-P (pt t Z₀)) := by rw [← exp_add]; congr 1; ring
    have a2 : exp (2 * (P (pt t Z₀) - t)) = exp (2 * P (pt t Z₀)) * exp (-2 * t) := by rw [← exp_add]; congr 1; ring
    have a3 : exp (2 * P (pt t Z₀)) * exp (-P (pt t Z₀)) ^ 2 = 1 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    simp only [Function.comp]
    rw [a1, a2]
    unfold spinDensity
    linear_combination -e + exp (2 * P (pt t Z₀)) * coordPartial 0 Q (pt t Z₀) ^ 2 * a3
  have hz := deriv_limit_zero (hw.mono fun t ht => hasDerivAt_tau (F := coordPartial 0 P) (differentiableAt_coordPartial (hP _ ht) 0)) h2 key'
  have : exp (2 * φ) * b ^ 2 = 0 := by linear_combination -hz
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (exp_ne_zero _))

/-- **The zeroth law from the field equations**: velocity `1` with convergent derivatives; that `Ω` is constant is a conclusion. -/
theorem zeroth_law_of_field (hk : 0 < k) (hP : ∀ q ∈ wedge k, ContDiffAt ℝ 2 P q) (hQ : ∀ q ∈ wedge k, ContDiffAt ℝ 2 Q q)
    (hl : ∀ q ∈ wedge k, ContDiffAt ℝ 2 lam q) (hF : FieldEquations P Q (wedge k)) (hL : LambdaEquations P Q lam (wedge k))
    (hv : ∀ Z, |Z| < k → Tendsto (fun x : ℝ × ℝ => coordPartial 0 P (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 1))
    (hφ : ∀ Z, |Z| < k → ∃ φ, Tendsto (fun t => P (pt t Z) - t) atTop (𝓝 φ))
    (hp : ∀ Z, |Z| < k → ∃ p, Tendsto (fun x : ℝ × ℝ => coordPartial 1 P (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 p))
    (hpp : ∀ Z, |Z| < k → Tendsto (fun t => exp (-2 * t) * coordPartial 1 (coordPartial 1 P) (pt t Z)) atTop (𝓝 0))
    (hs : ∀ Z, |Z| < k → ∃ s, Tendsto (fun x : ℝ × ℝ => spinDensity P Q (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 s))
    (hb : ∀ Z, |Z| < k → ∃ b, Tendsto (fun x : ℝ × ℝ => coordPartial 1 Q (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z) (𝓝 b))
    {κ Ω Z₁ : ℝ} (h1 : |Z₁| < k) (hκ : Tendsto (fun t => gowdyKappa P lam (pt t Z₁)) atTop (𝓝 κ))
    (hΩ : Tendsto (fun t => Q (pt t Z₁)) atTop (𝓝 (-Ω))) :
    ∀ Z, |Z| < k → Tendsto (fun t => gowdyKappa P lam (pt t Z)) atTop (𝓝 κ) ∧ Tendsto (fun t => Q (pt t Z)) atTop (𝓝 (-Ω)) := by
  refine zeroth_law hk hP hQ hl hL hv hp hs (fun Z hZ => ?_) h1 hκ hΩ
  obtain ⟨b, hb⟩ := hb Z hZ
  obtain ⟨φ, hφ⟩ := hφ Z hZ
  obtain ⟨s, hs⟩ := hs Z hZ
  have := QZ_zero_of_velocity_one hk hZ hP hF hφ (along_path (f := coordPartial 0 P) (hv Z hZ))
    (along_path (f := spinDensity P Q) hs) (hpp Z hZ) (along_path (f := coordPartial 1 Q) hb)
  rwa [this] at hb

/-! ## 2. Functions of the radius and the latitude at the horizon -/

/-- The derivatives of the chart at the horizon: `r_τ, r_Z, c_τ → 0`, `c_Z → 1/k`. -/
theorem chart_partials_tendsto (m : ℝ) (hk : 0 < k) (hZ : |Z₀| < k) :
    Tendsto (fun x : ℝ × ℝ => coordPartial 0 (rK m k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) ∧
      Tendsto (fun x : ℝ × ℝ => coordPartial 1 (rK m k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) ∧
      Tendsto (fun x : ℝ × ℝ => coordPartial 0 (cK k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) ∧
      Tendsto (fun x : ℝ × ℝ => coordPartial 1 (cK k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 (1 / k)) := by
  obtain ⟨hw, hx, hc⟩ := end_lim hk hZ
  have hy := (end_c_lt hk hZ).ne'
  have hx2 := (hx.pow 2).const_sub 1
  have hc2 := (hc.pow 2).const_sub 1
  have hD := (hx.pow 2).sub (hc.pow 2)
  have hy' : (1 : ℝ) ^ 2 - (Z₀ / k) ^ 2 ≠ 0 := by rwa [one_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t := (((hx.const_mul k).mul hx2).mul hc2).div hD hy'
    simp only [one_pow, sub_self, mul_zero, zero_mul, zero_div] at t
    exact t.congr' (hw.mono fun x h => ((chart_partials m hk h).1).symm)
  · have t := ((hc.mul hx2).neg).div hD hy'
    simp only [one_pow, sub_self, mul_zero, neg_zero, zero_div] at t
    exact t.congr' (hw.mono fun x h => ((chart_partials m hk h).2.1).symm)
  · have t := (((hc.mul hx2).mul hc2).neg).div hD hy'
    simp only [one_pow, sub_self, mul_zero, zero_mul, neg_zero, zero_div] at t
    exact t.congr' (hw.mono fun x h => ((chart_partials m hk h).2.2.1).symm)
  · have t := (hx.mul hc2).div (hD.const_mul k) (mul_ne_zero hk.ne' hy')
    have e : 1 * (1 - (Z₀ / k) ^ 2) / (k * (1 ^ 2 - (Z₀ / k) ^ 2)) = 1 / k := by
      rw [one_pow, mul_div_mul_right _ _ hy]
    rw [e] at t
    exact t.congr' (hw.mono fun x h => ((chart_partials m hk h).2.2.2).symm)

variable {Φ : ℝ → ℝ → ℝ}

/-- The chain rule along the chart, near the horizon, with the limit of the outer derivative. -/
theorem pot_tendsto (m : ℝ) (hk : 0 < k) (hZ : |Z₀| < k) (hΦ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Φ p.1 p.2) (m + k, Z₀ / k)) (i : Fin 2)
    {u v : ℝ} (hu : Tendsto (fun x : ℝ × ℝ => coordPartial i (rK m k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 u))
    (hv : Tendsto (fun x : ℝ × ℝ => coordPartial i (cK k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 v)) :
    Tendsto (fun x : ℝ × ℝ => coordPartial i (fun q => Φ (rK m k q) (cK k q)) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (m + k, Z₀ / k) (u, v))) := by
  obtain ⟨hw, -, hc⟩ := end_lim hk hZ
  have hr := end_lim_r m hk hZ
  have hrc : Tendsto (fun x : ℝ × ℝ => ((rK m k (pt x.1 x.2), cK k (pt x.1 x.2)) : ℝ × ℝ)) (atTop ×ˢ 𝓝 Z₀) (𝓝 (m + k, Z₀ / k)) :=
    hr.prodMk_nhds hc
  have hd := (hΦ.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto.comp hrc
  have hdiff := hrc.eventually ((hΦ.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero)
  have hap : Continuous fun z : ((ℝ × ℝ) →L[ℝ] ℝ) × (ℝ × ℝ) => z.1 z.2 := isBoundedBilinearMap_apply.continuous
  refine (hap.continuousAt.tendsto.comp (hd.prodMk_nhds (hu.prodMk_nhds hv))).congr' ?_
  filter_upwards [hw, hdiff] with x hx hx2
  have h1 := ((contDiffAt_rK m hk hx (m := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((contDiffAt_cK hk hx (m := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := HasFDerivAt.comp (pt x.1 x.2) (g := fun p : ℝ × ℝ => Φ p.1 p.2) hx2.hasFDerivAt (h1.prodMk h2)
  unfold coordPartial
  rw [show (fun p => Φ (rK m k p) (cK k p)) = (fun p : ℝ × ℝ => Φ p.1 p.2) ∘ fun x => (rK m k x, cK k x) from rfl, hcomp.fderiv]
  rfl

/-- `∂_τ Φ(r, c) → 0`. -/
theorem pot_tau_tendsto (m : ℝ) (hk : 0 < k) (hZ : |Z₀| < k) (hΦ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Φ p.1 p.2) (m + k, Z₀ / k)) :
    Tendsto (fun x : ℝ × ℝ => coordPartial 0 (fun q => Φ (rK m k q) (cK k q)) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) := by
  obtain ⟨h1, -, h2, -⟩ := chart_partials_tendsto m hk hZ
  have := pot_tendsto m hk hZ hΦ 0 h1 h2
  rwa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at this

/-- `∂_Z Φ(r, c) → (1/k) Φ_c(m + k, Z₀/k)`. -/
theorem pot_Z_tendsto (m : ℝ) (hk : 0 < k) (hZ : |Z₀| < k) (hΦ : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Φ p.1 p.2) (m + k, Z₀ / k)) :
    Tendsto (fun x : ℝ × ℝ => coordPartial 1 (fun q => Φ (rK m k q) (cK k q)) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (deriv (fun c => Φ (m + k) c) (Z₀ / k) / k)) := by
  obtain ⟨-, h1, -, h2⟩ := chart_partials_tendsto m hk hZ
  have t := pot_tendsto m hk hZ hΦ 1 h1 h2
  have g := HasFDerivAt.comp_hasDerivAt (Z₀ / k) (l := fun p : ℝ × ℝ => Φ p.1 p.2) (f := fun s => (m + k, s))
    (hΦ.differentiableAt one_ne_zero).hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have e : deriv (fun c => Φ (m + k) c) (Z₀ / k) = fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (m + k, Z₀ / k) (0, 1) := g.deriv
  rw [e]
  rwa [show ((0 : ℝ), 1 / k) = (1 / k) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul, one_div_mul_eq_div] at t

/-! ## 3. The hole -/

theorem HoleEnd.end_gff (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    0 < KerrInterior.gff m a (m + k) (Z₀ / k) := by
  have hS := h.end_sig (Z₀ / k)
  have hR : 0 < (m + k) ^ 2 + a ^ 2 := by have := h.hr; positivity
  rw [gff_bigB m a hS.ne', h.bigB_end]
  exact div_pos (mul_pos (end_c_lt h.hk hZ) (pow_pos hR 2)) hS

theorem HoleEnd.smooth_sig (h : HoleEnd m a k) (c : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1 ^ 2 + a ^ 2 * p.2 ^ 2)⁻¹) (m + k, c) :=
  ContDiffAt.inv (by fun_prop) (h.end_sig c).ne'

theorem HoleEnd.smooth_gff (h : HoleEnd m a k) (c : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => KerrInterior.gff m a p.1 p.2) (m + k, c) := by
  have i := h.smooth_sig c
  unfold KerrInterior.gff
  simp only [div_eq_mul_inv]
  fun_prop

theorem HoleEnd.smooth_gtf (h : HoleEnd m a k) (c : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => KerrInterior.gtf m a p.1 p.2) (m + k, c) := by
  have i := h.smooth_sig c
  unfold KerrInterior.gtf
  simp only [div_eq_mul_inv]
  fun_prop

theorem HoleEnd.smooth_spinPot (h : HoleEnd m a k) (c : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => spinPot m a p.1 p.2) (m + k, c) := by
  have i := h.smooth_sig c
  unfold spinPot
  simp only [div_eq_mul_inv]
  fun_prop

/-- At the horizon `g_tφ/g_φφ` does not depend on the latitude. -/
theorem HoleEnd.ratio_end (h : HoleEnd m a k) {c : ℝ} (hc : 1 - c ^ 2 ≠ 0) :
    KerrInterior.gtf m a (m + k) c / KerrInterior.gff m a (m + k) c = -(a / ((m + k) ^ 2 + a ^ 2)) := by
  have hR : (m + k) ^ 2 + a ^ 2 ≠ 0 := by have := h.hr; positivity
  have hB : bigB m a (m + k) c ≠ 0 := by rw [h.bigB_end]; exact pow_ne_zero 2 hR
  rw [gtf_div_gff m a (h.end_sig c).ne' hc hB, h.bigB_end]
  have : 2 * m * (m + k) = (m + k) ^ 2 + a ^ 2 := by linear_combination -h.hkm
  rw [show 2 * m * a * (m + k) = a * (2 * m * (m + k)) by ring, this]
  field_simp

set_option maxHeartbeats 1600000 in
/-- **The derivatives of the hole's fields at either horizon**: velocity `P_τ → 1`, `P_Z` and the spin density `e^(2P) Q_τ` converge, `Q_Z → 0`, and `e^P Q_τ → 0`. -/
theorem HoleEnd.horizon_jet (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    Tendsto (fun x : ℝ × ℝ => coordPartial 0 (kerrP m a k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 1) ∧
      (∃ p, Tendsto (fun x : ℝ × ℝ => coordPartial 1 (kerrP m a k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 p)) ∧
      (∃ s, Tendsto (fun x : ℝ × ℝ => spinDensity (kerrP m a k) (kerrQ m a k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 s)) ∧
      Tendsto (fun x : ℝ × ℝ => coordPartial 1 (kerrQ m a k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) ∧
      Tendsto (fun x : ℝ × ℝ => exp (kerrP m a k (pt x.1 x.2)) * coordPartial 0 (kerrQ m a k) (pt x.1 x.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) := by
  obtain ⟨hw, -, hc⟩ := end_lim h.hk hZ
  have hr := end_lim_r m h.hk hZ
  have hg := h.smooth_gff (Z₀ / k)
  have hg0 := (h.end_gff hZ).ne'
  have hlog : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (fun r c => log (KerrInterior.gff m a r c)) p.1 p.2) (m + k, Z₀ / k) := hg.log hg0
  have hratio : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (fun r c => KerrInterior.gtf m a r c / KerrInterior.gff m a r c) p.1 p.2)
      (m + k, Z₀ / k) := (h.smooth_gtf _).div hg hg0
  have eP : ∀ i, ∀ᶠ x : ℝ × ℝ in atTop ×ˢ 𝓝 Z₀, coordPartial i (fun q => log (KerrInterior.gff m a (rK m k q) (cK k q))) (pt x.1 x.2) +
      (if i = 0 then 1 else 0) = coordPartial i (kerrP m a k) (pt x.1 x.2) := fun i => hw.mono fun x hx => by
    have d0 : DifferentiableAt ℝ (fun q : Coord 2 => q 0) (pt x.1 x.2) := (contDiffAt_c0 _ (m := 1)).differentiableAt one_ne_zero
    have e : (fun q => log (KerrInterior.gff m a (rK m k q) (cK k q))) = fun q => kerrP m a k q - q 0 := by
      funext q; unfold kerrP; ring
    rw [e, coordPartial_sub ((h.contDiffAt_P hx (n := 1)).differentiableAt one_ne_zero) d0, coordPartial_coord]
    ring
  have t0 := (pot_tau_tendsto (Φ := fun r c => log (KerrInterior.gff m a r c)) m h.hk hZ hlog).add_const 1
  have t1 := (pot_Z_tendsto (Φ := fun r c => log (KerrInterior.gff m a r c)) m h.hk hZ hlog).add_const 0
  rw [zero_add] at t0
  have ts := (pot_Z_tendsto (Φ := spinPot m a) m h.hk hZ (h.smooth_spinPot (Z₀ / k))).congr' (hw.mono fun x hx => (h.spin_potential hx).2)
  have tq := pot_Z_tendsto (Φ := fun r c => KerrInterior.gtf m a r c / KerrInterior.gff m a r c) m h.hk hZ hratio
  have hq0 : deriv (fun c => KerrInterior.gtf m a (m + k) c / KerrInterior.gff m a (m + k) c) (Z₀ / k) = 0 := by
    have e : (fun c => KerrInterior.gtf m a (m + k) c / KerrInterior.gff m a (m + k) c) =ᶠ[𝓝 (Z₀ / k)]
        fun _ => -(a / ((m + k) ^ 2 + a ^ 2)) := by
      have : ContinuousAt (fun c : ℝ => 1 - c ^ 2) (Z₀ / k) := by fun_prop
      exact (this.eventually_ne (end_c_lt h.hk hZ).ne').mono fun c hc => h.ratio_end hc
    rw [e.deriv_eq, deriv_const]
  rw [hq0, zero_div] at tq
  refine ⟨t0.congr' ((eP 0).mono fun x hx => by simpa using hx), ⟨_, t1.congr' ((eP 1).mono fun x hx => by simpa using hx)⟩, ⟨_, ts⟩, tq, ?_⟩
  have hgl : Tendsto (fun x : ℝ × ℝ => KerrInterior.gff m a (rK m k (pt x.1 x.2)) (cK k (pt x.1 x.2))) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (KerrInterior.gff m a (m + k) (Z₀ / k))) := hg.continuousAt.tendsto.comp (hr.prodMk_nhds hc)
  have hR : Tendsto (fun x : ℝ × ℝ => exp (-x.1)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_fst
  have t := (ts.mul (hgl.inv₀ hg0)).mul hR
  rw [mul_zero] at t
  refine t.congr' (hw.mono fun x hx => ?_)
  have e1 := h.exp_kerrP hx
  have e3 : exp (kerrP m a k (pt x.1 x.2)) * (KerrInterior.gff m a (rK m k (pt x.1 x.2)) (cK k (pt x.1 x.2)))⁻¹ * exp (-x.1) = 1 := by
    have e2 : exp (x.1) * exp (-x.1) = 1 := by rw [← exp_add]; simp
    have := (h.gff _ hx).ne'
    rw [e1, pt_zero]
    field_simp
    exact e2
  unfold spinDensity
  rw [Gowdy.exp_two]
  linear_combination exp (kerrP m a k (pt x.1 x.2)) * coordPartial 0 (kerrQ m a k) (pt x.1 x.2) * e3

/-- **The zeroth law of the hole**: at either horizon, if the surface gravity `e^((λ + τ − 2P)/4)` and the angular velocity `−Q` reach `κ`, `Ω` at one latitude, they
reach the same `κ`, `Ω` at every latitude. -/
theorem HoleEnd.zeroth_law (h : HoleEnd m a k) {κ Ω Z₁ : ℝ} (h1 : |Z₁| < k)
    (hκ : Tendsto (fun t => gowdyKappa (kerrP m a k) (kerrLam m a k) (pt t Z₁)) atTop (𝓝 κ))
    (hΩ : Tendsto (fun t => kerrQ m a k (pt t Z₁)) atTop (𝓝 (-Ω))) :
    ∀ Z, |Z| < k → Tendsto (fun t => gowdyKappa (kerrP m a k) (kerrLam m a k) (pt t Z)) atTop (𝓝 κ) ∧
      Tendsto (fun t => kerrQ m a k (pt t Z)) atTop (𝓝 (-Ω)) :=
  RootIILimit.zeroth_law h.hk (fun _ hq => h.contDiffAt_P hq) (fun _ hq => h.contDiffAt_Q hq) (fun _ hq => h.contDiffAt_lam hq) h.lam
    (fun _ hZ => (h.horizon_jet hZ).1) (fun _ hZ => (h.horizon_jet hZ).2.1) (fun _ hZ => (h.horizon_jet hZ).2.2.1)
    (fun _ hZ => (h.horizon_jet hZ).2.2.2.1) h1 hκ hΩ

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.kappa_slope_tendsto
#print axioms RH.GravityLaw.RootIILimit.const_along_horizon
#print axioms RH.GravityLaw.RootIILimit.zeroth_law
#print axioms RH.GravityLaw.RootIILimit.QZ_zero_of_velocity_one
#print axioms RH.GravityLaw.RootIILimit.zeroth_law_of_field
#print axioms RH.GravityLaw.RootIILimit.pot_tau_tendsto
#print axioms RH.GravityLaw.RootIILimit.pot_Z_tendsto
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.horizon_jet
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.zeroth_law
