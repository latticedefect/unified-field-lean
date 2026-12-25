import Vendor.Whole.Dec25.RootIILimit.ThermoFirstLaw
import Vendor.Whole.Dec24.GravityLaw.HoleTable
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Modes

/-!
# The flip's temperature along the Gowdy time, and the two horizons

**Used by name.** `FlipTemperature.beta`, `temp`, `flip_pow`, `flipRate_eq_temp` (`Vendor/Whole/Nov08/FlipTemperature.lean`); the tortoise
coordinate `Bogoliubov.tort` (`Vendor/Whole/Dec24/GravityLaw/Bogoliubov/Modes.lean`); `holeShape`, `holeShape_im`
(`Vendor/Whole/Dec24/GravityLaw/HoleTable.lean`); `rIn`, `kerrPin` (`KerrMirror.lean`); the definitions `KerrCFT.tL`, `tR`
(`Horizon.tR_eq` is the first clause of `two_rates` in another form); `FabricEntropy.entropy_product`; `GowdyReading` and the readings (`ThermoFirstLaw.lean`).

**New here.**
* `HoleEnd.slope_tendsto`: `e^P (Q + Ω) → 0` at both horizons.
* **`HoleEnd.generator_rate`**: with `χ = ∂_t + Ω ∂_φ`, `g(χ, χ)/(−g(∂_τ, ∂_τ)) → κ²` along the Gowdy time: per unit of proper time the length of the
  horizon's generator changes at the rate `κ`.
* **`tort_outer`**: along the path `κ₊ r* + τ` has a finite limit, `r*` the tortoise coordinate. So `τ` is the time `−κ₊ r*` up to a constant.
  **`tort_inner`**: `κ₋ r* − τ` has a finite limit in the inner wedge.
* **`flip_rate_outer`**: `log Im z − κ₊ r*` has a finite limit: the height of the hole's path over the table is `C e^(κ₊ r*)`; its rate in `r*` over `2π`
  is the flip rate `1/β = T₊` (`flipRate_eq_temp`), and `n` thermal periods in imaginary `r*` turn the half-weight amplitude `e^(κ₊ r*/2)` by `(−1)^n`.
  **`flip_rate_inner`**: the same at the inner horizon with `−κ₋`.
* `tort_shift`: a step `ℓ` of the Gowdy time is `ℓ/2π` thermal periods of `r*`.
* **`two_rates`**: `T_R` is the temperature over the angular velocity at either horizon, `T₊ = Ω₊ T_R`, `T₋ = Ω₋ T_R`; `T_L (κ₋ − κ₊) = T_R (κ₋ + κ₊)`; and
  `β₊ − β₋ = 8πM`, `T_R (β₊ + β₋) = 8πM T_L`.
* **`two_horizons_product`**: `S₊ S₋ = (2πJ)²` and `E² = (4J)² κ₊ κ₋`, for the energy `E` of the Gowdy metric, the same at both ends.

**Triviality check.** In the Gowdy time itself the rate of approach is `1` for every hole (velocity `1`); `κ` appears only when the time is
measured in a clock with a unit: proper time, or `r*`. That conversion is what is proved. The clause on `(−1)^n` holds for every `κ ≠ 0`. `T_L` and
`T_R` are not the two rates at the two horizons: `T_R` belongs to both and `T_L` is a combination of the two.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open RH.KerrComplexTime (rp rm kp km omp omm)
open RH.FabricEntropy (area innerArea angMom)
open RH.FlipTemperature (temp beta flip_pow flipRate_eq_temp)
open RH.GravityLaw.Bogoliubov (tort)
open scoped Topology

variable {m a k Z₀ : ℝ} {q : Coord 2}

/-! ## 1. The generator of the horizon -/

theorem tendsto_rho (Z₀ : ℝ) : Tendsto (fun p : ℝ × ℝ => exp (-(pt p.1 p.2) 0)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_fst

/-- `e^P (Q + Ω) = e^(−τ) · (a function that is bounded at the horizon)`. -/
theorem HoleEnd.slope_eq (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    exp (kerrP m a k q) * (kerrQ m a k q + a / ((m + k) ^ 2 + a ^ 2)) =
      exp (-q 0) * (a * (-(4 * m ^ 2 * rK m k q) + k * (1 + xK k q) * (k ^ 2 * (1 - xK k q ^ 2) - 4 * m * rK m k q +
        a ^ 2 * (1 - cK k q ^ 2))) /
        (k * (1 + xK k q) * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) * ((m + k) ^ 2 + a ^ 2))) := by
  obtain ⟨hx, -, hc, -, hR⟩ := chart_range h.hk hq
  obtain ⟨hS, hB, -⟩ := h.pt_facts hq
  have hE : exp (q 0) = exp (-q 0) / exp (-q 0) ^ 2 := by rw [exp_neg]; field_simp
  rw [h.exp_kerrP hq, h.kerrQ_bigB hq, gff_bigB m a hS.ne', hE, hR]
  have hx' := (chart_range h.hk hq).2.1
  have hk0 := h.hk.ne'
  have hS0 := hS.ne'
  have hB0 := hB.ne'
  have hc0 := hc.ne'
  have hx0 := hx'.ne'
  have h1 : 1 + xK k q ≠ 0 := by positivity
  have hR0 : (m + k) ^ 2 + a ^ 2 ≠ 0 := by have := h.hr; positivity
  have ha : a ^ 2 = m ^ 2 - k ^ 2 := by linarith [h.hkm]
  have hBdef : bigB m a (rK m k q) (cK k q) = (rK m k q ^ 2 + a ^ 2) * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) +
    2 * m * a ^ 2 * rK m k q * (1 - cK k q ^ 2) := rfl
  have key : bigB m a (rK m k q) (cK k q) - 2 * m * rK m k q * ((m + k) ^ 2 + a ^ 2) =
      k * (1 - xK k q) * (-(4 * m ^ 2 * rK m k q) + k * (1 + xK k q) * (k ^ 2 * (1 - xK k q ^ 2) - 4 * m * rK m k q +
        a ^ 2 * (1 - cK k q ^ 2))) := by
    rw [hBdef, rK_xK, ha]; ring
  have e : -(2 * m * a * rK m k q) / bigB m a (rK m k q) (cK k q) + a / ((m + k) ^ 2 + a ^ 2) =
      a * (bigB m a (rK m k q) (cK k q) - 2 * m * rK m k q * ((m + k) ^ 2 + a ^ 2)) /
        (bigB m a (rK m k q) (cK k q) * ((m + k) ^ 2 + a ^ 2)) := by
    field_simp; ring
  rw [e, key]
  have e2 : 1 - xK k q ^ 2 = (1 - xK k q) * (1 + xK k q) := by ring
  have h3 : 1 - xK k q ≠ 0 := by intro h0; rw [e2, h0, zero_mul] at hx0; exact hx0 rfl
  generalize hF : (-(4 * m ^ 2 * rK m k q) + k * (1 + xK k q) * (k ^ 2 * (1 - xK k q ^ 2) - 4 * m * rK m k q +
        a ^ 2 * (1 - cK k q ^ 2))) = F
  rw [e2]
  clear hF key e hBdef hE hR hx0 hx' ha e2
  generalize bigB m a (rK m k q) (cK k q) = B at *
  generalize rK m k q ^ 2 + a ^ 2 * cK k q ^ 2 = S at *
  generalize (m + k) ^ 2 + a ^ 2 = R at *
  generalize 1 - cK k q ^ 2 = C at *
  field_simp

/-- **`e^P (Q + Ω) → 0`** at the horizon. -/
theorem HoleEnd.slope_tendsto (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    Tendsto (fun p : ℝ × ℝ => exp (kerrP m a k (pt p.1 p.2)) * (kerrQ m a k (pt p.1 p.2) + a / ((m + k) ^ 2 + a ^ 2)))
      (atTop ×ˢ 𝓝 Z₀) (𝓝 0) := by
  obtain ⟨hw, hx, hc⟩ := end_lim h.hk hZ
  have hr := end_lim_r m h.hk hZ
  have hR : (m + k) ^ 2 + a ^ 2 ≠ 0 := by have := h.hr; positivity
  have hn := (((hr.const_mul (4 * m ^ 2)).neg).add (((hx.const_add 1).const_mul k).mul
    (((((hx.pow 2).const_sub 1).const_mul (k ^ 2)).sub (hr.const_mul (4 * m))).add
      (((hc.pow 2).const_sub 1).const_mul (a ^ 2))))).const_mul a
  have hd := (((hx.const_add 1).const_mul k).mul ((hr.pow 2).add ((hc.pow 2).const_mul (a ^ 2)))).mul_const ((m + k) ^ 2 + a ^ 2)
  have hd0 : k * (1 + 1) * ((m + k) ^ 2 + a ^ 2 * (Z₀ / k) ^ 2) * ((m + k) ^ 2 + a ^ 2) ≠ 0 := by
    have h1 := (h.end_sig (Z₀ / k)).ne'
    have h2 := h.hk.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (by norm_num)) h1) hR
  have t := (tendsto_rho Z₀).mul (hn.div hd hd0)
  rw [zero_mul] at t
  exact t.congr' (hw.mono fun p hp => (h.slope_eq hp).symm)

/-- **The rate of the horizon's generator in proper time is the surface gravity**: with `χ = Ω ∂_σ + ∂_δ`, that is `∂_t + Ω ∂_φ`,
`g(χ, χ)/(−g(∂_τ, ∂_τ)) → κ²`, at both horizons and every latitude. The length `√g(χ, χ)` goes to `0` like `e^(−τ)`, and `√(−g(∂_τ, ∂_τ)) dτ` is the
proper time, so the quotient is the square of the rate `d√g(χ, χ)/d(proper time)`. -/
theorem HoleEnd.generator_rate (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    Tendsto (fun t => quad (gowdy (kerrP m a k) (kerrQ m a k) (kerrLam m a k)) ![t, Z₀, 0, 0] ![0, 0, a / ((m + k) ^ 2 + a ^ 2), 1] /
      -quad (gowdy (kerrP m a k) (kerrQ m a k) (kerrLam m a k)) ![t, Z₀, 0, 0] ![1, 0, 0, 0]) atTop (𝓝 (endKappa m a k ^ 2)) := by
  have hK := along_path (f := gowdyKappa (kerrP m a k) (kerrLam m a k)) (h.kappa_tendsto hZ)
  have hs := along_path (f := fun q => exp (kerrP m a k q) * (kerrQ m a k q + a / ((m + k) ^ 2 + a ^ 2))) (h.slope_tendsto hZ)
  have t := (hK.pow 2).mul ((hs.pow 2).const_add 1)
  rw [zero_pow two_ne_zero, add_zero, mul_one] at t
  refine t.congr fun s => ?_
  have hb : base (![s, Z₀, 0, 0] : Coord 4) = pt s Z₀ := rfl
  rw [quad_gowdy, quad_gowdy, hb]
  have h0 : (![s, Z₀, 0, 0] : Coord 4) 0 = s := rfl
  rw [h0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have e1 : gowdyKappa (kerrP m a k) (kerrLam m a k) (pt s Z₀) ^ 2 =
      exp (-s) * exp (-kerrP m a k (pt s Z₀)) / (exp ((s - kerrLam m a k (pt s Z₀)) / 2) * exp (-2 * s)) := by
    rw [gowdyKappa, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_sub, pt_zero]
    congr 1; push_cast; ring
  rw [e1]
  have e2 : exp (-kerrP m a k (pt s Z₀)) * exp (kerrP m a k (pt s Z₀)) = 1 := by rw [← exp_add]; simp
  generalize exp ((s - kerrLam m a k (pt s Z₀)) / 2) = W at *
  generalize exp (-2 * s) = R at *
  generalize exp (-kerrP m a k (pt s Z₀)) = Y at *
  generalize exp (kerrP m a k (pt s Z₀)) = X at *
  generalize a / ((m + k) ^ 2 + a ^ 2) = Ω at *
  generalize kerrQ m a k (pt s Z₀) = Q at *
  have e3 : (W * (-R * 0 ^ 2 + 0 ^ 2) + exp (-s) * (X * (Ω + Q * 1) ^ 2 + Y * 1 ^ 2)) /
      -(W * (-R * 1 ^ 2 + 0 ^ 2) + exp (-s) * (X * (0 + Q * 0) ^ 2 + Y * 0 ^ 2)) =
      exp (-s) * (X * (Q + Ω) ^ 2 + Y) / (W * R) := by
    congr 1 <;> ring
  rw [e3, div_mul_eq_mul_div]
  congr 1
  linear_combination exp (-s) * X * (Q + Ω) ^ 2 * e2

/-! ## 2. The tortoise coordinate along the Gowdy time -/

/-- `log (k (1 − x)) + 2τ` has a finite limit. -/
theorem log_gap (hk : 0 < k) (hZ : |Z₀| < k) :
    Tendsto (fun t => log (k * (1 - xK k (pt t Z₀))) + 2 * t) atTop (𝓝 (-log (k * (1 + 1) * (1 - (Z₀ / k) ^ 2)))) := by
  obtain ⟨hw, hx, hc⟩ := end_lim hk hZ
  have hx' := along_path (f := xK k) hx
  have hc' := along_path (f := cK k) hc
  have hw' := (tendsto_path Z₀).eventually hw
  have hy := end_c_lt hk hZ
  have t := (((hx'.const_add 1).const_mul k).mul ((hc'.pow 2).const_sub 1)).log
    (by have := hk.ne'; have := hy.ne'; positivity)
  refine t.neg.congr' (hw'.mono fun s hs => ?_)
  change pt s Z₀ ∈ wedge k at hs
  show _ = log (k * (1 - xK k (pt s Z₀))) + 2 * s
  obtain ⟨h0, h1, h2, -, hR⟩ := chart_range hk hs
  have h3 : 0 < 1 - xK k (pt s Z₀) := by nlinarith
  have e : k * (1 - xK k (pt s Z₀)) = exp (-(2 * s)) / (k * (1 + xK k (pt s Z₀)) * (1 - cK k (pt s Z₀) ^ 2)) := by
    have e0 : exp (-(2 * s)) = exp (-(pt s Z₀) 0) ^ 2 := by rw [pt_zero, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [e0, hR]
    have := h2.ne'
    have : 1 + xK k (pt s Z₀) ≠ 0 := by positivity
    field_simp
    ring
  rw [e, log_div (exp_pos _).ne' (by positivity), log_exp]
  ring

/-- **The Gowdy time of the outer wedge is `−κ₊ r*`** up to a constant: `κ₊ r* + τ` has a finite limit at the outer horizon. -/
theorem tort_outer {M : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    ∃ C, Tendsto (fun t => kp M a * tort M a (rK M k (pt t Z₀)) + t) atTop (𝓝 C) := by
  have h := HoleEnd.outer hM hk hkM
  obtain ⟨hD, e1, -, -⟩ := outer_numbers hk hkM
  have hκ : kp M a ≠ 0 := by rw [← e1]; exact h.endKappa_pos.ne'
  have hx := along_path (f := xK k) (end_lim hk hZ).2.1
  have hr := along_path (f := rK M k) (end_lim_r M hk hZ)
  have h1 := ((log_gap hk hZ).const_mul (1 / 2)).add (hr.const_mul (kp M a))
  have h2 := (((hx.const_add 1).const_mul k).log (by have := hk.ne'; positivity)).const_mul (kp M a * (1 / (2 * km M a)))
  refine ⟨_, (h1.sub h2).congr fun t => ?_⟩
  have e2 : rK M k (pt t Z₀) - rp M a = -(k * (1 - xK k (pt t Z₀))) := by unfold rp; rw [hD, rK_xK]; ring
  have e3 : rK M k (pt t Z₀) - rm M a = k * (1 + xK k (pt t Z₀)) := by unfold rm; rw [hD, rK_xK]; ring
  unfold tort
  rw [e2, e3, log_neg_eq_log]
  field_simp
  ring

open RH.GravityLaw.KerrMirror in
/-- **The Gowdy time of the inner wedge is `κ₋ r*`** up to a constant. -/
theorem tort_inner {M : ℝ} (hM : 0 < M) (ha : a ≠ 0) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    ∃ C, Tendsto (fun t => km M a * tort M a (rIn M k (pt t Z₀)) - t) atTop (𝓝 C) := by
  have h := HoleEnd.inner hM ha hk hkM
  obtain ⟨hD, -, -, -⟩ := outer_numbers hk hkM
  obtain ⟨e1, -, -⟩ := inner_numbers hk hkM
  have hκ : km M a ≠ 0 := by rw [← e1]; exact h.endKappa_pos.ne'
  have hx := along_path (f := xK k) (end_lim hk hZ).2.1
  have h1 := (((log_gap hk hZ).const_mul (-(1 / 2))).add (((hx.const_mul k).const_sub M).const_mul (km M a)))
  have h2 := (((hx.const_add 1).const_mul k).log (by have := hk.ne'; positivity)).const_mul (km M a * (1 / (2 * kp M a)))
  refine ⟨_, (h1.add h2).congr fun t => ?_⟩
  have e0 : rIn M k (pt t Z₀) = M - k * xK k (pt t Z₀) := by unfold rIn; rw [rK_xK]; ring
  have e2 : rIn M k (pt t Z₀) - rp M a = -(k * (1 + xK k (pt t Z₀))) := by unfold rp; rw [hD, e0]; ring
  have e3 : rIn M k (pt t Z₀) - rm M a = k * (1 - xK k (pt t Z₀)) := by unfold rm; rw [hD, e0]; ring
  unfold tort
  rw [e2, e3, log_neg_eq_log, e0]
  field_simp
  ring

/-- `P − τ` has a finite limit at either horizon. -/
theorem HoleEnd.P_sub (h : HoleEnd m a k) (hZ : |Z₀| < k) : ∃ C, Tendsto (fun t => kerrP m a k (pt t Z₀) - t) atTop (𝓝 C) := by
  obtain ⟨hw, -, hc⟩ := end_lim h.hk hZ
  have hr := end_lim_r m h.hk hZ
  have hS := (h.end_sig (Z₀ / k)).ne'
  have hy := (end_c_lt h.hk hZ).ne'
  have hR : (m + k) ^ 2 + a ^ 2 ≠ 0 := by have := h.hr; positivity
  have hB : Tendsto (fun p : ℝ × ℝ => bigB m a (rK m k (pt p.1 p.2)) (cK k (pt p.1 p.2))) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (bigB m a (m + k) (Z₀ / k))) := by
    unfold bigB
    exact (((hr.pow 2).add_const (a ^ 2)).mul ((hr.pow 2).add ((hc.pow 2).const_mul (a ^ 2)))).add
      ((hr.const_mul (2 * m * a ^ 2)).mul ((hc.pow 2).const_sub 1))
  rw [h.bigB_end] at hB
  have t := ((((hc.pow 2).const_sub 1).mul hB).div ((hr.pow 2).add ((hc.pow 2).const_mul (a ^ 2))) hS).log
    (div_ne_zero (mul_ne_zero hy (pow_ne_zero 2 hR)) hS)
  refine ⟨_, (t.comp (tendsto_path Z₀)).congr' (((tendsto_path Z₀).eventually hw).mono fun s hs => ?_)⟩
  change pt s Z₀ ∈ wedge k at hs
  have e := gff_bigB m a (h.sig _ hs).ne'
  show log ((1 - cK k (pt s Z₀) ^ 2) * bigB m a (rK m k (pt s Z₀)) (cK k (pt s Z₀)) /
    (rK m k (pt s Z₀) ^ 2 + a ^ 2 * cK k (pt s Z₀) ^ 2)) = _
  rw [← e]
  show _ = log (KerrInterior.gff m a (rK m k (pt s Z₀)) (cK k (pt s Z₀))) + s - s
  ring

/-- If `κ u + s t → C` and `y + t → c` with `s = ±1`, then `y − s κ u` has a limit and `y/(2π u) → s κ/2π`. -/
theorem rate_of_limits {u y : ℝ → ℝ} {κ s C c : ℝ} (hκ : κ ≠ 0) (hs : s * s = 1)
    (h1 : Tendsto (fun t => κ * u t + s * t) atTop (𝓝 C)) (h2 : Tendsto (fun t => y t + t) atTop (𝓝 c)) :
    Tendsto (fun t => y t - s * κ * u t) atTop (𝓝 (c - s * C)) ∧
      Tendsto (fun t => y t / (2 * π * u t)) atTop (𝓝 (s * (κ / (2 * π)))) := by
  refine ⟨(h2.sub (h1.const_mul s)).congr fun t => by linear_combination (-t) * hs, ?_⟩
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have a1 : Tendsto (fun t => y t * t⁻¹) atTop (𝓝 (-1)) := by
    have := (h2.mul hi).sub_const 1
    rw [mul_zero, zero_sub] at this
    refine this.congr' ((eventually_ne_atTop 0).mono fun t ht => ?_)
    field_simp; ring
  have a2 : Tendsto (fun t => u t * t⁻¹) atTop (𝓝 (-s / κ)) := by
    have := ((h1.mul hi).sub_const s).const_mul κ⁻¹
    rw [mul_zero, zero_sub] at this
    rw [show κ⁻¹ * -s = -s / κ by ring] at this
    refine this.congr' ((eventually_ne_atTop 0).mono fun t ht => ?_)
    field_simp; ring
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have hp := pi_pos.ne'
  have t := a1.div (a2.const_mul (2 * π)) (mul_ne_zero (by positivity) (div_ne_zero (neg_ne_zero.2 hs0) hκ))
  have e : -1 / (2 * π * (-s / κ)) = s * (κ / (2 * π)) := by
    field_simp; linear_combination -hs
  rw [e] at t
  refine t.congr' ((eventually_ne_atTop 0).mono fun t ht => ?_)
  show y t * t⁻¹ / (2 * π * (u t * t⁻¹)) = _
  rw [show 2 * π * (u t * t⁻¹) = 2 * π * u t * t⁻¹ by ring, mul_div_mul_right _ _ (inv_ne_zero ht)]

/-! ## 3. The flip -/

/-- One flip per thermal period of the half-weight amplitude `e^(κ u/2)` continued in `u`: `flip_pow`. For every `κ ≠ 0`. -/
theorem flip_amplitude {κ : ℝ} (hκ : κ ≠ 0) (n : ℕ) (u : ℝ) :
    Complex.exp ((κ / 2 : ℝ) * (u + Complex.I * (n * beta κ : ℝ))) = (-1) ^ n * Complex.exp ((κ / 2 : ℝ) * u) := by
  rw [← flip_pow hκ n, ← Complex.exp_add]
  congr 1; ring

/-- **The flip rate along the Gowdy time at the outer horizon is the temperature.** Along the path of the hole at fixed `Z₀`, `z` the shape and
`r*` the tortoise coordinate: `log Im z − κ₊ r*` has a finite limit, so `Im z ~ C e^(κ₊ r*)`; the rate of `log Im z` in `r*` over `2π` tends to the flip rate
`1/β`, which is the temperature `κ₊/2π`. -/
theorem flip_rate_outer {M : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    (∃ C, Tendsto (fun t => log (HoleTable.holeShape M a k (pt t Z₀)).im - kp M a * tort M a (rK M k (pt t Z₀))) atTop (𝓝 C)) ∧
      Tendsto (fun t => log (HoleTable.holeShape M a k (pt t Z₀)).im / (2 * π * tort M a (rK M k (pt t Z₀)))) atTop
        (𝓝 (1 / beta (kp M a))) ∧
      1 / beta (kp M a) = temp (kp M a) := by
  have h := HoleEnd.outer hM hk hkM
  have hκ : kp M a ≠ 0 := by rw [← (outer_numbers hk hkM).2.1]; exact h.endKappa_pos.ne'
  obtain ⟨C, h1⟩ := tort_outer hM hk hkM hZ
  obtain ⟨c, h2⟩ := h.P_sub hZ
  have e : ∀ t, log (HoleTable.holeShape M a k (pt t Z₀)).im = -kerrP M a k (pt t Z₀) := fun t => by
    rw [HoleTable.holeShape_im, log_exp]
  have key := rate_of_limits (u := fun t => tort M a (rK M k (pt t Z₀))) (y := fun t => -kerrP M a k (pt t Z₀)) (s := 1)
    (C := C) (c := -c) hκ (one_mul 1) (by simpa only [one_mul] using h1) (h2.neg.congr fun t => by ring)
  simp only [one_mul] at key
  simp only [e]
  refine ⟨⟨_, key.1⟩, ?_, flipRate_eq_temp _⟩
  rw [flipRate_eq_temp]
  exact key.2

open RH.GravityLaw.KerrMirror in
/-- **At the inner horizon** the rate is `−κ₋`: `−P₋ + κ₋ r*` has a finite limit, `e^(−P₋)` the height of the shape of the torus in the inner wedge. -/
theorem flip_rate_inner {M : ℝ} (hM : 0 < M) (ha : a ≠ 0) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    (∃ C, Tendsto (fun t => log (exp (-kerrPin M a k (pt t Z₀))) + km M a * tort M a (rIn M k (pt t Z₀))) atTop (𝓝 C)) ∧
      Tendsto (fun t => log (exp (-kerrPin M a k (pt t Z₀))) / (2 * π * tort M a (rIn M k (pt t Z₀)))) atTop
        (𝓝 (-(1 / beta (km M a)))) ∧
      1 / beta (km M a) = temp (km M a) := by
  have h := HoleEnd.inner hM ha hk hkM
  have hκ : km M a ≠ 0 := by rw [← (inner_numbers hk hkM).1]; exact h.endKappa_pos.ne'
  obtain ⟨C, h1⟩ := tort_inner hM ha hk hkM hZ
  obtain ⟨c, h2⟩ := h.P_sub hZ
  rw [← kerrPin_eq] at h2
  have key := rate_of_limits (u := fun t => tort M a (rIn M k (pt t Z₀))) (y := fun t => -kerrPin M a k (pt t Z₀)) (s := -1)
    (C := C) (c := -c) hκ (by norm_num) (h1.congr fun t => by ring) (h2.neg.congr fun t => by ring)
  simp only [log_exp]
  refine ⟨⟨_, key.1.congr fun t => by ring⟩, ?_, flipRate_eq_temp _⟩
  rw [flipRate_eq_temp]
  have := key.2
  rwa [neg_one_mul] at this

/-- **A step `ℓ` of the Gowdy time is `ℓ/2π` thermal periods of `r*`**: `r*(τ + ℓ) − r*(τ) → −(ℓ/2π) β₊`. -/
theorem tort_shift {M : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (ℓ : ℝ) :
    Tendsto (fun t => tort M a (rK M k (pt (t + ℓ) Z₀)) - tort M a (rK M k (pt t Z₀))) atTop (𝓝 (-(ℓ / (2 * π) * beta (kp M a)))) := by
  have hκ : kp M a ≠ 0 := by
    rw [← (outer_numbers hk hkM).2.1]; exact (HoleEnd.outer hM hk hkM).endKappa_pos.ne'
  obtain ⟨C, h1⟩ := tort_outer hM hk hkM hZ
  have h2 := h1.comp (tendsto_atTop_add_const_right atTop ℓ tendsto_id)
  have h3 := ((h2.sub h1).sub_const ℓ).const_mul (kp M a)⁻¹
  have hp := pi_pos.ne'
  have e : (kp M a)⁻¹ * (C - C - ℓ) = -(ℓ / (2 * π) * beta (kp M a)) := by unfold beta; field_simp; ring
  rw [e] at h3
  refine h3.congr fun t => ?_
  simp only [Function.comp, id]
  field_simp
  ring

/-! ## 4. The two horizons -/

/-- **The left and right temperatures from the two rates.** For `0 < a < M`: `T_R` is the temperature over the angular velocity at the outer and at the
inner horizon alike; the left temperature is `T_R (κ₋ + κ₊)/(κ₋ − κ₊)`; the two thermal periods have the difference `8πM` and
`T_R (β₊ + β₋) = 8πM T_L`. -/
theorem two_rates {M : ℝ} (ha : 0 < a) (h : a < M) :
    temp (kp M a) = omp M a * RH.KerrCFT.tR M a ∧ temp (km M a) = omm M a * RH.KerrCFT.tR M a ∧
      RH.KerrCFT.tL M a * (km M a - kp M a) = RH.KerrCFT.tR M a * (km M a + kp M a) ∧
      beta (kp M a) - beta (km M a) = 8 * π * M ∧
      RH.KerrCFT.tR M a * (beta (kp M a) + beta (km M a)) = 8 * π * M * RH.KerrCFT.tL M a := by
  have hM : 0 < M := ha.trans h
  have h1 := RH.KerrComplexTime.rp_sq_add h.le ha.le
  have h2 := RH.KerrComplexTime.rm_sq_add h.le ha.le
  have hm := (RH.KerrComplexTime.rm_pos h ha)
  have hg := RH.KerrComplexTime.rp_gt_rm h ha
  have hp : 0 < rp M a := hm.trans hg
  have hs : rp M a + rm M a = 2 * M := RH.KerrComplexTime.rp_add_rm
  have hd : rp M a - rm M a ≠ 0 := (sub_pos.2 hg).ne'
  have hpi := pi_pos.ne'
  have ha0 := ha.ne'
  have hM0 := hM.ne'
  have hp0 := hp.ne'
  have hm0 := hm.ne'
  unfold temp beta kp km omp omm RH.KerrCFT.tL RH.KerrCFT.tR
  rw [h1, h2]
  have eM : M = (rp M a + rm M a) / 2 := by linarith
  have hs0 : rp M a + rm M a ≠ 0 := by rw [hs]; positivity
  generalize rp M a = P at *
  generalize rm M a = R at *
  subst eM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The two ends of the Gowdy time.** For `0 < a < M`, `k = √(M² − a²)`: the product of the entropies of the two horizons is `(2πJ)²`
(`entropy_product`), the energy of the Gowdy metric is the same `E = 2k` at both, `E = 4 T₊ S₊ = 4 T₋ S₋`, and `E² = (4J)² κ₊ κ₋`. -/
theorem two_horizons_product {M : ℝ} (ha : 0 < a) (hk : 0 < k) (hM : 0 < M) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    area M a / 4 * (innerArea M a / 4) = (2 * π * angMom M a) ^ 2 ∧
      2 * k = 4 * (temp (kp M a) * (area M a / 4)) ∧ 2 * k = 4 * (temp (km M a) * (innerArea M a / 4)) ∧
      (2 * k) ^ 2 = (4 * angMom M a) ^ 2 * (kp M a * km M a) := by
  have e0 : √(4 * a ^ 2) / 2 = a := by
    rw [show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  have p1 := (RH.FabricEntropy.entropy_product (q := 4 * a ^ 2) (lam := 4 * M) (by positivity) (by nlinarith [pow_pos hk 2])).2.2
  rw [e0, show 4 * M / 4 = M by ring] at p1
  obtain ⟨-, e1, -, e3⟩ := outer_numbers hk hkM
  obtain ⟨f1, -, f3⟩ := inner_numbers hk hkM
  have hpi := pi_pos.ne'
  have p2 : 2 * k = 4 * (temp (kp M a) * (area M a / 4)) := by
    have : (M + k) ^ 2 + a ^ 2 ≠ 0 := by positivity
    rw [← e1, ← e3]; unfold temp endKappa; field_simp; try ring
  have p3 : 2 * k = 4 * (temp (km M a) * (innerArea M a / 4)) := by
    have : (-M + k) ^ 2 + a ^ 2 ≠ 0 := by positivity
    rw [← f1, ← f3]; unfold temp endKappa; field_simp; try ring
  refine ⟨p1, p2, p3, ?_⟩
  have e : (2 * k) ^ 2 = 16 * (temp (kp M a) * temp (km M a)) * (area M a / 4 * (innerArea M a / 4)) := by
    calc (2 * k) ^ 2 = (2 * k) * (2 * k) := sq _
      _ = (4 * (temp (kp M a) * (area M a / 4))) * (4 * (temp (km M a) * (innerArea M a / 4))) := by rw [← p2, ← p3]
      _ = _ := by ring
  rw [e, p1]
  unfold temp
  field_simp
  try ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.HoleEnd.slope_tendsto
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.generator_rate
#print axioms RH.GravityLaw.RootIILimit.tort_outer
#print axioms RH.GravityLaw.RootIILimit.tort_inner
#print axioms RH.GravityLaw.RootIILimit.flip_amplitude
#print axioms RH.GravityLaw.RootIILimit.flip_rate_outer
#print axioms RH.GravityLaw.RootIILimit.flip_rate_inner
#print axioms RH.GravityLaw.RootIILimit.tort_shift
#print axioms RH.GravityLaw.RootIILimit.two_rates
#print axioms RH.GravityLaw.RootIILimit.two_horizons_product
