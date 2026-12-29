import Vendor.Whole.Dec28.TwistedTime.Instanton

/-!
# Turok and Boyle's gravitational entropy

Tom, 2026-12-28: "Prove the entropy".

Turok and Boyle (arXiv:2201.07279, eq. 2) give a universe with dark energy `λ`, curvature `κ`, radiation `r` and comoving volume `V` the exponent

  `iS/ħ = i (V/L²) ∮ (−3 a'² + 3κ a² − λ a⁴ − r) dη`

(lapse one, `L` the Planck length) and read it, around one loop of imaginary conformal time, as its gravitational entropy. The two orientations of the loop give opposite signs and they
take the positive one.

* `exponent`: that integral along the vertical loop through the real time `x`. `entropy V L λ κ r`: the number `6 (V/L²) √(r/3) (r/λ)^{1/4} · loopE K`, `K = 3κ/√(λr)`.
* **`exponent_eq`**: for `3κ > −2√(λr)`, off the static universe, the exponent around the loop of length `2 · conformalLength λ (−κ) r` is `entropy V L λ κ r`, on every vertical line that
  avoids the poles.
* **`first_law`**: `d(entropy)/dr = (V/L²) · 2 · conformalLength λ (−κ) r`. The energy of the radiation in the conformal frame is `U = V r/L²`, so `dS/dU` is the loop of imaginary time. It holds through the static universe, where the entropy is `0` (`entropy_static`) and changes sign (`entropy_pos`, `entropy_neg`).
* **`temperature_neg`**, **`temperature_pos`**: gravity's own energy is `E = −U`, the constraint making the total zero. In `E` the entropy, taken positive, has minus the loop as its derivative for a universe that
  never turns and plus the loop for one that recollapses: the sign of the temperature in Boyle and Turok (arXiv:2210.01142), who measure the same loop in ordinary time.
* **`entropy_flat`**: for flat space it is `(8/√3) K(½) V r^{3/4} λ^{−1/4}/L²`, their constant `C`, exactly.
* For the three-sphere, `V = 2π² κ^{−3/2}`, in units of the de Sitter entropy `S_Λ = 24π²/(λL²)` it depends on `K` alone (`entropy_eq_rel`). **`rel_strictAnti`**: it falls strictly as the
  curvature grows. **`tendsto_deSitter`**: without radiation its size is `S_Λ`. **`tendsto_flat`**: it grows without bound as space becomes flat.
* **`never_turns_of_deSitter_lt`**: a closed universe with more gravitational entropy than de Sitter space never turns.

**Triviality check.** The exponent is defined from the scale factor over complex time and the action; that it is a real number, does not depend on the line, and has the loop of time as its derivative are
theorems. The formula agrees with the paper's Table I to eight digits at `K = 2.5, 3, 5`, a computation.

The entropy of the radiation and `S_g ≈ D S_r S_Λ^{1/4}` are `Vendor/Whole/Dec28/RadiationEntropy/`. What is not here: that this exponent counts states; open universes with `3κ < −2√(λr)`; the perturbations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology Set MeasureTheory RH.SheetSwap
open RH.TwistedTime.IsAeon (life)
open RH.GravityLaw.Friedmann (IsUniverse radConst)

/-- **Turok and Boyle's exponent** `iS/ħ` (their eq. 2 with lapse one) along the vertical segment of length `β` through the real time `x`; `dη = i dy`. -/
def exponent (V L lam κ r : ℝ) (a : ℂ → ℂ) (x β : ℝ) : ℂ :=
  I * (V / L ^ 2 : ℝ) * ∫ y in (0 : ℝ)..β, (-3 * deriv a (x + y * I) ^ 2 + 3 * κ * a (x + y * I) ^ 2 - lam * a (x + y * I) ^ 4 - r) * I

/-- **The gravitational entropy**, with its sign: positive for a universe close to flat. -/
def entropy (V L lam κ r : ℝ) : ℝ := 6 * (V / L ^ 2) * (√(r / 3) * unitA lam r) * loopE (curv lam κ r)

variable {lam κ r : ℝ} {a : ℂ → ℂ}

theorem neg_two_lt_curv (hl : 0 < lam) (hr : 0 < r) (h : -(2 * √(lam * r)) < 3 * κ) : -2 < curv lam κ r := by
  have := (curv_lt_iff (κ := -κ) hl hr).2 (by linarith)
  rw [curv_neg] at this
  linarith

/-- **The exponent is the entropy, on every loop**: around the loop of imaginary time, along every vertical line that is not in a column of poles. -/
theorem exponent_eq (V L : ℝ) (hl : 0 < lam) (hr : 0 < r) (h : -(2 * √(lam * r)) < 3 * κ) (hne : (3 * κ) ^ 2 ≠ 4 * lam * r) (ha : IsComplexUniverse lam κ r a) {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ m * conformalLength lam κ r) (han : ∀ y : ℝ, AnalyticAt ℂ a (x + y * I)) :
    exponent V L lam κ r a x (2 * conformalLength lam (-κ) r) = entropy V L lam κ r := by
  have hA := (unitA_pos hl hr).ne'
  have hT := (unitT_pos hl hr).ne'
  have hAc : (unitA lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 hA
  have hTc : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  set b : ℂ → ℂ := fun z => (unitA lam r : ℂ)⁻¹ * a ((unitT lam r : ℂ)⁻¹ * z) with hb
  have hB : IsAeon (curv lam κ r) b := ha.isAeon hl hr
  have hbd : ∀ z, deriv b z = (unitA lam r : ℂ)⁻¹ * ((unitT lam r : ℂ)⁻¹ * deriv a ((unitT lam r : ℂ)⁻¹ * z)) := fun z => by
    rw [hb, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have hpt : ∀ y : ℝ, (unitT lam r : ℂ)⁻¹ * (((unitT lam r * x : ℝ) : ℂ) + ((unitT lam r * y : ℝ) : ℂ) * I) = x + y * I := fun y => by
    push_cast; field_simp
  -- Friedmann's equation on the line
  have hF : ∀ y : ℝ, deriv a (x + y * I) ^ 2 = turning (lam : ℂ) κ r (a (x + y * I) ^ 2) / 3 := fun y => by
    have h1 := ((han y).deriv.continuousAt.pow 2).tendsto.mono_left (nhdsWithin_le_nhds (s := {(x + y * I : ℂ)}ᶜ))
    have h2 : Tendsto (fun z => turning (lam : ℂ) κ r (a z ^ 2) / 3) (𝓝[≠] (x + y * I : ℂ)) (𝓝 (turning (lam : ℂ) κ r (a (x + y * I) ^ 2) / 3)) := by
      have h3 : ContinuousAt (fun z => turning (lam : ℂ) κ r (a z ^ 2) / 3) (x + y * I : ℂ) := by
        have h4 := (han y).continuousAt
        unfold turning
        fun_prop
      exact h3.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h1.congr' (ha.friedmann _)) h2
  -- the loop integral in the units of the universe
  have hloop : ∫ y in (0 : ℝ)..2 * conformalLength lam (-κ) r, deriv a (x + y * I) ^ 2 = ((√(r / 3) * unitA lam r : ℝ) : ℂ) * loopE (curv lam κ r) := by
    have hxu : ∀ m : ℤ, unitT lam r * x ≠ m * life (curv lam κ r) := fun m hm => hx m (by
      unfold conformalLength; field_simp; linarith)
    have hanb : ∀ y : ℝ, AnalyticAt ℂ b (((unitT lam r * x : ℝ) : ℂ) + y * I) := fun y => by
      refine analyticAt_const.mul (AnalyticAt.comp (g := a) (f := fun z => (unitT lam r : ℂ)⁻¹ * z) ?_ (by fun_prop))
      have h1 := hpt ((unitT lam r)⁻¹ * y)
      rw [mul_inv_cancel_left₀ hT] at h1
      show AnalyticAt ℂ a ((unitT lam r : ℂ)⁻¹ * _)
      rw [h1]
      exact han _
    have hact := hB.loop_action (neg_two_lt_curv hl hr h) (fun h2 => curv_sq_ne hl hr hne (by rw [h2]; norm_num)) hxu hanb
    have hsub := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 2 * conformalLength lam (-κ) r)
      (fun y : ℝ => deriv b (((unitT lam r * x : ℝ) : ℂ) + y * I) ^ 2) (unitT lam r)
    rw [mul_zero, show unitT lam r * (2 * conformalLength lam (-κ) r) = 2 * life (-curv lam κ r) by unfold conformalLength; rw [curv_neg]; field_simp, hact] at hsub
    rw [← hsub, real_smul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    show deriv a (x + y * I) ^ 2 = _
    rw [hbd, hpt, ← unitT_mul hl hr]
    push_cast
    field_simp
  unfold exponent entropy
  have hint : ∀ y ∈ uIcc 0 (2 * conformalLength lam (-κ) r), (-3 * deriv a (x + y * I) ^ 2 + 3 * κ * a (x + y * I) ^ 2 - lam * a (x + y * I) ^ 4 - r) * I =
      (-6 * I) * deriv a (x + y * I) ^ 2 := fun y _ => by
    have h1 := hF y
    unfold turning at h1
    linear_combination (3 * I) * h1
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul, hloop]
  push_cast
  linear_combination (-6 * ((V : ℂ) / (L : ℂ) ^ 2) * ((√(r / 3) : ℝ) * (unitA lam r : ℂ)) * (loopE (curv lam κ r) : ℂ)) * I_sq

/-- **Every universe has such a loop**, half way to the end of time, for a scale factor with its removable points filled in. -/
theorem exists_loop (hl : 0 < lam) (hr : 0 < r) (hne : (3 * κ) ^ 2 ≠ 4 * lam * r) :
    ∃ a, IsComplexUniverse lam κ r a ∧ ∃ x : ℝ, (∀ m : ℤ, x ≠ m * conformalLength lam κ r) ∧ ∀ y : ℝ, AnalyticAt ℂ a (x + y * I) := by
  have hK := curv_sq_ne hl hr hne
  have hT := (unitT_pos hl hr).ne'
  obtain ⟨b, hb⟩ := exists_aeon (K := (curv lam κ r : ℂ)) (by exact_mod_cast hK)
  obtain ⟨c, hc, -, hn⟩ := hb.exists_normal
  have hlf := (hc.real_shifts hK).1
  have hhalf : ∀ m : ℤ, life (curv lam κ r) / 2 ≠ m * life (curv lam κ r) := fun m hm => by
    have h1 : (1 : ℝ) = 2 * m := mul_left_cancel₀ hlf.ne' (by linarith : life (curv lam κ r) * 1 = life (curv lam κ r) * (2 * m))
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  have hTc : unitT lam r * conformalLength lam κ r = life (curv lam κ r) := mul_div_cancel₀ _ hT
  refine ⟨_, hc.toUniverse hl hr, conformalLength lam κ r / 2, fun m hm => hhalf m ?_, fun y => ?_⟩
  · rw [← hTc]
    linear_combination unitT lam r * hm
  · refine analyticAt_const.mul (AnalyticAt.comp (g := c) (f := fun z => (unitT lam r : ℂ) * z) ?_ (by fun_prop))
    refine hc.analytic_column hn hK fun m hm => hhalf m ?_
    have h1 : ((unitT lam r : ℂ) * (((conformalLength lam κ r / 2 : ℝ) : ℂ) + y * I)).re = unitT lam r * (conformalLength lam κ r / 2) := by
      rw [re_ofReal_mul]; simp
    rw [← hm, h1, ← hTc]
    ring

/-! ## Its sign -/

variable {V L : ℝ}

/-- **Close to flat the entropy is positive.** -/
theorem entropy_pos (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (h1 : -(2 * √(lam * r)) < 3 * κ) (h2 : 3 * κ < 2 * √(lam * r)) : 0 < entropy V L lam κ r := by
  have hA := unitA_pos hl hr
  have hs : 0 < √(r / 3) := Real.sqrt_pos.2 (by positivity)
  exact mul_pos (by positivity) (loopE_pos (neg_two_lt_curv hl hr h1) ((curv_lt_iff hl hr).2 h2))

/-- **It vanishes at Einstein's static universe**, which has no horizon. -/
theorem entropy_static (V L : ℝ) (hl : 0 < lam) (hr : 0 < r) (h : 3 * κ = 2 * √(lam * r)) : entropy V L lam κ r = 0 := by
  have h1 : curv lam κ r = 2 := by
    rw [curv, h, mul_div_assoc, div_self (Real.sqrt_pos.2 (mul_pos hl hr)).ne', mul_one]
  rw [entropy, h1, loopE_two, mul_zero]

/-- **Beyond it the sign is the other one.** -/
theorem entropy_neg (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (h : 2 * √(lam * r) < 3 * κ) : entropy V L lam κ r < 0 := by
  have hA := unitA_pos hl hr
  have hs : 0 < √(r / 3) := Real.sqrt_pos.2 (by positivity)
  exact mul_neg_of_pos_of_neg (by positivity) (loopE_neg ((lt_curv_iff hl hr).2 h))

/-! ## The first law -/

/-- **The first law.** The derivative of the entropy in the radiation `r` is `V/L²` times the loop of imaginary time. With `U = V r/L²` the energy of the radiation in the conformal frame,
`dS/dU = 2 · conformalLength λ (−κ) r`. -/
theorem first_law (V L : ℝ) (hl : 0 < lam) (hr : 0 < r) (h : -(2 * √(lam * r)) < 3 * κ) :
    HasDerivAt (fun r => entropy V L lam κ r) (V / L ^ 2 * (2 * conformalLength lam (-κ) r)) r := by
  have hK := neg_two_lt_curv hl hr h
  obtain ⟨d, hd, hfl⟩ := first_law_unit hK
  set q := √√r with hq
  have hr1 : 0 < √r := Real.sqrt_pos.2 hr
  have hq0 : 0 < q := Real.sqrt_pos.2 hr1
  have hq2 : q ^ 2 = √r := Real.sq_sqrt hr1.le
  have hr2 : √r ^ 2 = r := Real.sq_sqrt hr.le
  have hl1 : 0 < √lam := Real.sqrt_pos.2 hl
  have hl2 : 0 < √√lam := Real.sqrt_pos.2 hl1
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have e1 : ∀ s : ℝ, 0 < s → entropy V L lam κ s = 6 * (V / L ^ 2) / (√3 * √√lam) * (√s * √√s * loopE (3 * κ / √lam / √s)) := fun s hs => by
    have hs1 : 0 < √s := Real.sqrt_pos.2 hs
    rw [entropy, unitA, curv, Real.sqrt_div hs.le, Real.sqrt_div hs.le, Real.sqrt_div hs1.le, Real.sqrt_mul hl.le, div_div]
    field_simp
  have ek : curv lam κ r = 3 * κ / √lam / √r := by rw [curv, Real.sqrt_mul hl.le, div_div]
  have d1 := Real.hasDerivAt_sqrt hr.ne'
  have d2 : HasDerivAt (fun s => √√s) (1 / (2 * √r) / (2 * √√r)) r := d1.sqrt hr1.ne'
  have d3 : HasDerivAt (fun s => 3 * κ / √lam / √s) (-(3 * κ / √lam) * (1 / (2 * √r)) / √r ^ 2) r := by
    refine ((hasDerivAt_const r (3 * κ / √lam)).fun_div d1 hr1.ne').congr_deriv ?_
    ring
  have d4 : HasDerivAt (fun s => loopE (3 * κ / √lam / √s)) (d * (-(3 * κ / √lam) * (1 / (2 * √r)) / √r ^ 2)) r :=
    HasDerivAt.comp (h₂ := loopE) (h := fun s => 3 * κ / √lam / √s) r (by rw [← ek]; exact hd) d3
  have d5 := (((d1.fun_mul d2).fun_mul d4).const_mul (6 * (V / L ^ 2) / (√3 * √√lam))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs => e1 s hs)
  refine d5.congr_deriv ?_
  have hsq : √√(lam * r) = √√lam * q := by rw [Real.sqrt_mul hl.le, Real.sqrt_mul hl1.le]
  rw [conformalLength, curv_neg, unitT_eq hl hr, hsq, show life (-curv lam κ r) = (3 * loopE (curv lam κ r) - 2 * curv lam κ r * d) / 4 by linarith, ek]
  rw [← hq, ← hq2]
  field_simp
  rw [h33]
  ring

/-! ## The temperature and its sign

The constraint sets the total energy to zero, so gravity's energy is `E = −U = −V r/L²`, minus the radiation's. The derivative of the entropy, taken positive, in `E` is their inverse temperature, measured in
conformal time: minus the loop for a universe that never turns, plus the loop for one that recollapses (Boyle and Turok, arXiv:2210.01142: "`T_g` is positive for a turnaround universe, and negative otherwise"). -/

/-- The entropy as a function of gravity's energy `E = −V r/L²`. -/
theorem entropy_energy (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (h : -(2 * √(lam * r)) < 3 * κ) :
    HasDerivAt (fun E => entropy V L lam κ (-E * (L ^ 2 / V))) (-(2 * conformalLength lam (-κ) r)) (-(V / L ^ 2 * r)) := by
  have e : -(-(V / L ^ 2 * r)) * (L ^ 2 / V) = r := by field_simp
  have h1 : HasDerivAt (fun E : ℝ => -E * (L ^ 2 / V)) (-1 * (L ^ 2 / V)) (-(V / L ^ 2 * r)) := (hasDerivAt_id _).neg.mul_const _
  have h2 := first_law V L hl hr h
  rw [← e] at h2
  refine (h2.comp (-(V / L ^ 2 * r)) h1).congr_deriv ?_
  rw [e]
  field_simp

/-- **A universe that never turns has a negative temperature**: `d|S|/dE` is minus the loop of imaginary time. -/
theorem temperature_neg (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (h1 : -(2 * √(lam * r)) < 3 * κ) (h2 : 3 * κ < 2 * √(lam * r)) :
    HasDerivAt (fun E => |entropy V L lam κ (-E * (L ^ 2 / V))|) (-(2 * conformalLength lam (-κ) r)) (-(V / L ^ 2 * r)) := by
  have e : -(-(V / L ^ 2 * r)) * (L ^ 2 / V) = r := by field_simp
  have hp := entropy_pos hV hL hl hr h1 h2
  have h := entropy_energy hV hL hl hr h1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds (show 0 < entropy V L lam κ (-(-(V / L ^ 2 * r)) * (L ^ 2 / V)) by rw [e]; exact hp))] with E hE
  exact abs_of_pos hE

/-- **A universe that recollapses has a positive one**: `d|S|/dE` is the loop of imaginary time. -/
theorem temperature_pos (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (h2 : 2 * √(lam * r) < 3 * κ) :
    HasDerivAt (fun E => |entropy V L lam κ (-E * (L ^ 2 / V))|) (2 * conformalLength lam (-κ) r) (-(V / L ^ 2 * r)) := by
  have e : -(-(V / L ^ 2 * r)) * (L ^ 2 / V) = r := by field_simp
  have hn := entropy_neg hV hL hl hr h2
  have h := entropy_energy hV hL hl hr (by linarith [Real.sqrt_nonneg (lam * r)] : -(2 * √(lam * r)) < 3 * κ)
  refine (h.neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds (show entropy V L lam κ (-(-(V / L ^ 2 * r)) * (L ^ 2 / V)) < 0 by rw [e]; exact hn))] with E hE
  exact abs_of_neg hE

/-! ## Flat space -/

/-- The complete elliptic integral `K(½)`. -/
def ellK : ℝ := ∫ θ in (0 : ℝ)..Real.pi / 2, 1 / √(1 - Real.sin θ ^ 2 / 2)

theorem J₀_zero : J₀ 0 = ellK := by
  have hpos : ∀ θ : ℝ, 0 < 1 - Real.sin θ ^ 2 / 2 := fun θ => by nlinarith [Real.sin_sq_le_one θ]
  have e : ∀ θ : ℝ, 1 / √(lapse 0 θ) = 1 / 2 * (1 / √(1 - Real.sin θ ^ 2 / 2)) := fun θ => by
    rw [lapse_eq, show 4 - (2 - 0) * Real.sin θ ^ 2 = 2 ^ 2 * (1 - Real.sin θ ^ 2 / 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have := Real.sqrt_pos.2 (hpos θ)
    field_simp
  have hc : Continuous fun θ : ℝ => 1 / √(1 - Real.sin θ ^ 2 / 2) := continuous_const.div (by fun_prop) fun θ => (Real.sqrt_pos.2 (hpos θ)).ne'
  have h1 := intervalIntegral.integral_comp_sub_left (a := Real.pi / 2) (b := Real.pi) (fun θ : ℝ => 1 / √(1 - Real.sin θ ^ 2 / 2)) Real.pi
  rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
  simp only [Real.sin_pi_sub] at h1
  unfold J₀ ellK
  rw [intervalIntegral.integral_congr fun θ _ => e θ, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable _ _), h1]
  ring

/-- **The entropy of a flat universe** is `(8/√3) K(½) · V r^{3/4} λ^{−1/4}/L²`: Turok and Boyle's constant `C`, with no approximation. -/
theorem entropy_flat (V L : ℝ) (hl : 0 < lam) (hr : 0 < r) : entropy V L lam 0 r = 8 / √3 * ellK * (V * (√r * √√r) / √√lam / L ^ 2) := by
  have h1 := loopE_eq (K := 0) (by norm_num)
  have h2 : loopE 0 = 4 / 3 * ellK := by rw [← J₀_zero]; linarith
  have hr1 : 0 < √r := Real.sqrt_pos.2 hr
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hl2 : 0 < √√lam := Real.sqrt_pos.2 (Real.sqrt_pos.2 hl)
  rw [entropy, show curv lam 0 r = 0 by simp [curv], h2, unitA, Real.sqrt_div hr.le, Real.sqrt_div hr.le, Real.sqrt_div hr1.le]
  field_simp
  ring

/-! ## The closed universe against de Sitter space -/

/-- The volume of the three-sphere of curvature `κ`. -/
def sphereVolume (κ : ℝ) : ℝ := 2 * Real.pi ^ 2 / (κ * √κ)

/-- The de Sitter entropy `24π²/(λL²)`. -/
def deSitter (L lam : ℝ) : ℝ := 24 * Real.pi ^ 2 / (lam * L ^ 2)

/-- The entropy of a closed universe in units of the de Sitter entropy, as a function of `K = 3κ/√(λr)`. -/
def rel (K : ℝ) : ℝ := 3 / 2 * (loopE K / (K * √K))

theorem rel_alg {p q s t κ L : ℝ} (P E : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hκ : κ ≠ 0) (hL : L ≠ 0) :
    6 * (2 * P ^ 2 / (κ * s) / L ^ 2) * (q ^ 2 / t * (q / p)) * E =
      24 * P ^ 2 / (p ^ 4 * L ^ 2) * (3 / 2 * (E / (3 * κ / (p ^ 2 * q ^ 2) * (t * s / (p * q))))) := by
  field_simp
  ring

theorem entropy_eq_rel (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (hκ : 0 < κ) : entropy (sphereVolume κ) L lam κ r = deSitter L lam * rel (curv lam κ r) := by
  have hr1 : 0 < √r := Real.sqrt_pos.2 hr
  have hr2 : 0 < √√r := Real.sqrt_pos.2 hr1
  have hl1 : 0 < √lam := Real.sqrt_pos.2 hl
  have hl2 : 0 < √√lam := Real.sqrt_pos.2 hl1
  have hκ1 : 0 < √κ := Real.sqrt_pos.2 hκ
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have a1 : √r = √√r ^ 2 := (Real.sq_sqrt hr1.le).symm
  have a2 : √lam = √√lam ^ 2 := (Real.sq_sqrt hl1.le).symm
  have a3 : lam = √lam ^ 2 := (Real.sq_sqrt hl.le).symm
  have e1 : curv lam κ r = 3 * κ / (√lam * √r) := by rw [curv, Real.sqrt_mul hl.le]
  have e2 : √(curv lam κ r) = √3 * √κ / (√√lam * √√r) := by
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul hl1.le]
  have e3 : unitA lam r = √√r / √√lam := by rw [unitA, Real.sqrt_div hr.le, Real.sqrt_div hr1.le]
  have h := rel_alg Real.pi (loopE (curv lam κ r)) hl2.ne' hr2.ne' hκ1.ne' h3.ne' hκ.ne' hL
  rw [show √√lam ^ 4 = lam by rw [show √√lam ^ 4 = (√√lam ^ 2) ^ 2 by ring, ← a2, ← a3], ← a1, ← a2, ← e1, ← e2, ← e3] at h
  rw [entropy, rel, sphereVolume, deSitter, Real.sqrt_div hr.le]
  exact h

/-- **The first law for the closed universe**: `rel` falls strictly as the curvature grows. -/
theorem rel_strictAnti : StrictAntiOn rel (Ioi 0) := by
  have hd : ∀ K : ℝ, 0 < K → HasDerivAt rel (-(3 * life (-K) / (K ^ 2 * √K))) K := fun K hK => by
    obtain ⟨d, hd, hfl⟩ := first_law_unit (K := K) (by linarith)
    have hs := Real.sqrt_pos.2 hK
    have hs2 : √K ^ 2 = K := Real.sq_sqrt hK.le
    have h1 : HasDerivAt (fun k => k * √k) (1 * √K + K * (1 / (2 * √K))) K := (hasDerivAt_id K).fun_mul (Real.hasDerivAt_sqrt hK.ne')
    refine ((hd.fun_div h1 (mul_pos hK hs).ne').const_mul (3 / 2)).congr_deriv ?_
    rw [show life (-K) = (3 * loopE K - 2 * K * d) / 4 by linarith]
    field_simp
    rw [hs2]
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun K hK => (hd K hK).continuousAt.continuousWithinAt) fun K hK => ?_
  rw [interior_Ioi] at hK
  have hK0 : (0 : ℝ) < K := hK
  rw [(hd K hK).deriv]
  have h1 : 0 < life (-K) := by rw [← J₀_eq_life (by linarith)]; exact J₀_pos (by linarith)
  have := Real.sqrt_pos.2 hK0
  exact neg_neg_of_pos (by positivity)

theorem rel_tendsto : Tendsto rel atTop (𝓝 (-1)) := by
  have h := (loopE_tendsto.neg).const_mul (3 / 2)
  rw [show (3 / 2 : ℝ) * -(2 / 3) = -1 by norm_num] at h
  exact h.congr fun K => by unfold rel; ring

/-- In size it is below the de Sitter entropy once the universe turns. -/
theorem neg_one_lt_rel {K : ℝ} (hK : 0 < K) : -1 < rel K := by
  have h1 : rel (K + 1) < rel K := rel_strictAnti hK (show (0 : ℝ) < K + 1 by linarith) (by linarith)
  refine lt_of_le_of_lt (le_of_tendsto rel_tendsto ?_) h1
  filter_upwards [eventually_gt_atTop (K + 1)] with k hk
  exact (rel_strictAnti (show (0 : ℝ) < K + 1 by linarith) (show (0 : ℝ) < k by linarith) hk).le

/-- **Without radiation the entropy is de Sitter's**: as `r → 0` its size tends to `24π²/(λL²)`. -/
theorem tendsto_deSitter (hL : L ≠ 0) (hl : 0 < lam) (hκ : 0 < κ) :
    Tendsto (fun r => |entropy (sphereVolume κ) L lam κ r|) (𝓝[>] 0) (𝓝 (deSitter L lam)) := by
  have hD : 0 < deSitter L lam := by unfold deSitter; positivity
  have h1 : Tendsto (fun r => curv lam κ r) (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun r => √(lam * r)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun r hr => Real.sqrt_pos.2 (mul_pos hl hr)⟩
      have h3 : Continuous fun r => √(lam * r) := by fun_prop
      simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop (by positivity : 0 < 3 * κ)
  have h4 := ((rel_tendsto.comp h1).const_mul (deSitter L lam)).abs
  rw [mul_neg_one, abs_neg, abs_of_pos hD] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [entropy_eq_rel hL hl hr hκ]; rfl

/-- **The flatter the more**: as `κ → 0` the entropy of the closed universe grows without bound. -/
theorem tendsto_flat (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) : Tendsto (fun κ => entropy (sphereVolume κ) L lam κ r) (𝓝[>] 0) atTop := by
  have hD : 0 < deSitter L lam := by unfold deSitter; positivity
  have hs := Real.sqrt_pos.2 (mul_pos hl hr)
  have hc : Tendsto (fun κ => curv lam κ r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun κ hκ => div_pos (mul_pos (by norm_num) hκ) hs⟩
    have h1 : Continuous fun κ => curv lam κ r := by unfold curv; fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [curv] using h2
  have hrel : Tendsto rel (𝓝[>] 0) atTop := by
    obtain ⟨d, hd, -⟩ := first_law_unit (K := 0) (by norm_num)
    have h1 : Tendsto loopE (𝓝[>] 0) (𝓝 (loopE 0)) := hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun K : ℝ => (K * √K)⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun K hK => mul_pos hK (Real.sqrt_pos.2 hK)⟩)
      have h3 : Continuous fun K : ℝ => K * √K := by fun_prop
      simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h4 := (h1.pos_mul_atTop (loopE_pos (by norm_num) (by norm_num)) h2).const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2)
    exact h4.congr fun K => by unfold rel; rw [div_eq_mul_inv (loopE K)]
  refine ((hrel.comp hc).const_mul_atTop hD).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  rw [entropy_eq_rel hL hl hr hκ]; rfl

/-- **Among closed universes with the same dark energy and radiation, the flatter one has more entropy.** -/
theorem entropy_strictAnti (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) : StrictAntiOn (fun κ => entropy (sphereVolume κ) L lam κ r) (Ioi 0) := by
  intro κ₁ h1 κ₂ h2 h
  have hD : 0 < deSitter L lam := by unfold deSitter; positivity
  have hs := Real.sqrt_pos.2 (mul_pos hl hr)
  show entropy _ L lam κ₂ r < entropy _ L lam κ₁ r
  rw [entropy_eq_rel hL hl hr h1, entropy_eq_rel hL hl hr h2]
  refine mul_lt_mul_of_pos_left (rel_strictAnti (div_pos (mul_pos (by norm_num) h1) hs) (div_pos (mul_pos (by norm_num) h2) hs) ?_) hD
  exact div_lt_div_of_pos_right (by linarith) hs

/-- **More entropy than de Sitter space means close to flat**: `3κ < 2√(λr)`. -/
theorem close_to_flat_of_deSitter_lt (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (hκ : 0 < κ) (h : deSitter L lam < |entropy (sphereVolume κ) L lam κ r|) :
    3 * κ < 2 * √(lam * r) := by
  have hD : 0 < deSitter L lam := by unfold deSitter; positivity
  have hK : 0 < curv lam κ r := div_pos (mul_pos (by norm_num) hκ) (Real.sqrt_pos.2 (mul_pos hl hr))
  by_contra h1
  have h2 : 2 ≤ curv lam κ r := not_lt.1 fun h3 => h1 ((curv_lt_iff hl hr).1 h3)
  have h4 : rel (curv lam κ r) ≤ 0 := by
    have h5 : loopE (curv lam κ r) ≤ 0 := by
      rcases h2.eq_or_lt with h6 | h6
      · rw [← h6, loopE_two]
      · exact (loopE_neg h6).le
    unfold rel
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg h5 (mul_nonneg hK.le (Real.sqrt_nonneg _)))
  have h5 := neg_one_lt_rel hK
  rw [entropy_eq_rel hL hl hr hκ, abs_mul, abs_of_pos hD, abs_of_nonpos h4] at h
  nlinarith

/-- **A closed universe with more gravitational entropy than de Sitter space never turns**: no solution of Einstein's equations with its constants has `a' = 0`. -/
theorem never_turns_of_deSitter_lt {Λ K G ρ₀ : ℝ} (hL : L ≠ 0) (hl : 0 < Λ) (hK : 0 < K) (hr : 0 < radConst G ρ₀)
    (h : deSitter L Λ < |entropy (sphereVolume K) L Λ K (radConst G ρ₀)|) :
    ∀ (u : ℝ → ℝ) (J : Set ℝ), IsUniverse Λ K G ρ₀ u J → ∀ t ∈ J, deriv u t ≠ 0 := by
  refine (RH.GravityLaw.Friedmann.close_to_flat_universe_iff hl hK).1 ?_
  have h1 := close_to_flat_of_deSitter_lt hL hl hr hK h
  have h2 := Real.sqrt_nonneg (Λ * radConst G ρ₀)
  have h3 : √(Λ * radConst G ρ₀) ^ 2 = Λ * radConst G ρ₀ := Real.sq_sqrt (mul_pos hl hr).le
  nlinarith

end RH.TwistedTime
