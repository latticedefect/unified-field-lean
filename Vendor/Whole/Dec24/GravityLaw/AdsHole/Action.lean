import Vendor.Whole.Dec24.GravityLaw.AdsHole.Surface
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The free energy of the anti-de Sitter hole from the Einstein action

`action g Λ G β a R` is the Euclidean gravitational action of a metric `g` on `0 ≤ τ ≤ β`, `a ≤ r ≤ R`:
`−(1/16πG) ∫ √g (R − 2Λ) − (1/8πG) ∮ √h K`, the scalar curvature taken from the metric by its definition, the boundary term
over the wall `r = R` with its extrinsic curvature `√h K = √(g^{rr}) ∂_r √h`.

* `action_euclid`: its value on the Euclidean section of the hole and of thermal anti-de Sitter space, for every cutoff `R`.
* `tendsto_action_sub`: with the two thermal circles of equal proper length on the wall, the action of the hole less the
  action of thermal anti-de Sitter space tends, as `R → ∞`, to `β (ω Lⁿ/16πG) freeEnergy (n + 2) (r₊/L)`, with the tree's
  `RH.HorizonHecke.freeEnergy` and `ω` the volume of the unit horizon (`omega`).
* `hawkingPage_action`: the limit is negative exactly when `r₊ > L`.
* `entropy_of_action`, `hasDerivAt_actionLimit`: with `I(r₊)` this limit at the period of the horizon and
  `M = ω(n + 1)μ/(16πG)`: `dI = M dβ` along the family of holes, and `βM − I = A/(4G)`, `A = ω r₊^{n+1}`.

On the proof path: the tree's free energy, a closed formula there, is the on-shell action of a solution of Einstein's equations.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.GravityLaw.AdsHole

open scoped BigOperators Topology Matrix
open Filter Matrix MeasureTheory
open RH.GravityLaw.Calculus

variable {n : ℕ}

/-! ## The action -/

/-- The volume density `√|det h|` of the level set of `r`: `det h = det g · g^{rr}`. -/
def wallDensity (g : MetricField (n + 3)) (p : Coord (n + 3)) : ℝ := √|(g p).det * inverseMetric g p 1 1|

/-- `√h K` of the level set of `r` for a metric without `r`-cross terms: the derivative of `√h` along the unit normal
`√(g^{rr}) ∂_r`. -/
def wallCurvature (g : MetricField (n + 3)) (p : Coord (n + 3)) : ℝ :=
  √(inverseMetric g p 1 1) * coordPartial 1 (wallDensity g) p

/-- The Euclidean Einstein action with its boundary term on `0 ≤ τ ≤ β`, `a ≤ r ≤ R`, `x` over the whole horizon chart:
`−(1/16πG) ∫ √g (R − 2Λ) − (1/8πG) ∮ √h K`. -/
def action (g : MetricField (n + 3)) (Lam G β a R : ℝ) : ℝ :=
  -(1 / (16 * Real.pi * G)) * (∫ τ in (0 : ℝ)..β, ∫ r in a..R, ∫ x : Fin (n + 1) → ℝ,
      √|(g (pt τ r x)).det| * (scalarCurvature g (pt τ r x) - 2 * Lam)) -
    1 / (8 * Real.pi * G) * ∫ τ in (0 : ℝ)..β, ∫ x : Fin (n + 1) → ℝ, wallCurvature g (pt τ R x)

/-- The volume density `(1 + |x|²/4)^{−(n+1)}` of the unit sphere in the chart. -/
def sphereDensity (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ := (1 / (1 + 1 / 4 * ∑ i, x i ^ 2)) ^ (n + 1)

/-- The volume of the unit horizon, the integral of its volume density over the chart. -/
def omega (n : ℕ) : ℝ := ∫ x : Fin (n + 1) → ℝ, sphereDensity n x

theorem sphereDensity_pos (x : Fin (n + 1) → ℝ) : 0 < sphereDensity n x := by
  unfold sphereDensity; positivity

theorem continuous_sphereDensity : Continuous (sphereDensity n) := by
  unfold sphereDensity
  refine Continuous.pow (Continuous.div continuous_const (by fun_prop) fun x => ?_) _
  positivity

theorem integrable_sphereDensity : Integrable (sphereDensity n) := by
  have h1 : Integrable (fun x : Fin (n + 1) → ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(2 * (n + 1) : ℝ) / 2)) volume := by
    apply integrable_rpow_neg_one_add_norm_sq
    rw [Module.finrank_fin_fun]
    push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  refine (h1.const_mul (4 ^ (n + 1))).mono' continuous_sphereDensity.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sphereDensity_pos x).le]
  have h2 : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, ‖x i‖ = ‖x‖ := by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x i‖
      exact ⟨i, le_antisymm (norm_le_pi_norm x i) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)⟩
    rw [← hi, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 : ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(2 * (n + 1) : ℝ) / 2) = (1 / (1 + ‖x‖ ^ 2)) ^ (n + 1) := by
    rw [show -(2 * (n + 1) : ℝ) / 2 = -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by positivity),
      Real.rpow_natCast, one_div, inv_pow]
  rw [h3, ← mul_pow, sphereDensity]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The volume of the unit horizon is positive.** -/
theorem omega_pos (n : ℕ) : 0 < omega n := by
  rw [omega, integral_pos_iff_support_of_nonneg (fun x => (sphereDensity_pos x).le) integrable_sphereDensity]
  have : Function.support (sphereDensity n) = Set.univ :=
    Set.eq_univ_of_forall fun x => (sphereDensity_pos x).ne'
  rw [this]
  simp

/-! ## The action on the two solutions -/

section Values

variable {μ L : ℝ}

theorem sphereDensity_eq (t r : ℝ) (x : Fin (n + 1) → ℝ) : (1 / conf 1 (pt t r x)) ^ (n + 1) = sphereDensity n x := by
  rw [conf_pt, sphereDensity]

/-- `√g (R − 2Λ)` on the Euclidean section: `−2(n + 2)/L² · r^{n+1}` times the density of the sphere. -/
theorem bulk_euclid (hL : L ≠ 0) (t : ℝ) {r : ℝ} (hr : 0 < r) (hF : lapse n 1 μ L r ≠ 0) (x : Fin (n + 1) → ℝ) :
    √|(euclid n 1 μ L (pt t r x)).det| * (scalarCurvature (euclid n 1 μ L) (pt t r x) -
      2 * (-((n + 2) * (n + 1)) / (2 * L ^ 2))) = -(2 * (n + 2) / L ^ 2) * r ^ (n + 1) * sphereDensity n x := by
  have hc : 0 < conf 1 (pt t r x) := conf_pos zero_le_one _
  have hd : pt t r x ∈ holeDomain n 1 μ L := ⟨hr, hF, hc.ne'⟩
  have h1 : scalarCurvature (euclid n 1 μ L) (pt t r x) = -(n + 2) / L ^ 2 * ((n + 3 : ℕ) : ℝ) :=
    scalarCurvature_of_einstein (stat_isSymm _ _ _ _) (isUnit_det_stat one_ne_zero hF hr.ne' hc.ne')
      (isEinstein_stat_lapse (Or.inl rfl) n 1 μ hL _ hd)
  have h2 : √|(euclid n 1 μ L (pt t r x)).det| = r ^ (n + 1) * sphereDensity n x := by
    rw [euclid, det_stat hF, one_mul, pt_one, abs_of_nonneg (by positivity), ← pow_mul, mul_comm 2, pow_mul,
      Real.sqrt_sq (by positivity), ← sphereDensity_eq t r x, ← mul_pow, mul_one_div]
  rw [h1, h2]
  push_cast
  field_simp
  ring

/-- `√h K` on the wall: `((n + 1) rⁿ f + r^{n+1} f'/2)` times the density of the sphere. -/
theorem wall_euclid (t : ℝ) {r : ℝ} (hr : 0 < r) (hF : 0 < lapse n 1 μ L r) (x : Fin (n + 1) → ℝ) :
    wallCurvature (euclid n 1 μ L) (pt t r x) =
      ((n + 1) * r ^ n * lapse n 1 μ L r + r ^ (n + 1) * deriv (lapse n 1 μ L) r / 2) * sphereDensity n x := by
  set F := lapse n 1 μ L with hFdef
  set p := pt t r x with hp
  have hp1 : p 1 = r := rfl
  have hc : ∀ q : Coord (n + 3), 0 < conf 1 q := conf_pos zero_le_one
  have hdF : HasDerivAt F (deriv F r) r := (hasDerivAt_lapse 1 μ L hr.ne').differentiableAt.hasDerivAt
  have hFc : ContinuousAt (fun q : Coord (n + 3) => F (q 1)) p :=
    ContinuousAt.comp (g := F) (f := fun q : Coord (n + 3) => q 1) (x := p) (show ContinuousAt F (p 1) from hdF.continuousAt)
      (continuous_apply 1).continuousAt
  have hev : wallDensity (euclid n 1 μ L) =ᶠ[𝓝 p]
      fun q => (q 1) ^ (n + 1) * √(F (q 1)) * (1 / conf 1 q) ^ (n + 1) := by
    filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds (show 0 < p 1 from hr)),
      hFc.eventually (lt_mem_nhds (show 0 < F (p 1) from hF))] with q h1 h2
    have h1' : 0 < q 1 := h1
    have h2' : 0 < F (q 1) := h2
    have hcq := hc q
    rw [wallDensity, euclid, inverseMetric_stat one_ne_zero h2'.ne' h1'.ne' hcq.ne', if_pos rfl, statDiag_one, inv_inv,
      det_stat h2'.ne', one_mul, abs_of_nonneg (by positivity), Real.sqrt_mul (by positivity), ← pow_mul, mul_comm 2,
      pow_mul, Real.sqrt_sq (by positivity), div_eq_mul_one_div, mul_pow]
    ring
  have h3 : inverseMetric (euclid n 1 μ L) p 1 1 = F r := by
    rw [euclid, inverseMetric_stat one_ne_zero hF.ne' hr.ne' (hc p).ne', if_pos rfl, statDiag_one, inv_inv, hp1]
  have hs : 0 < √(F r) := Real.sqrt_pos.2 hF
  have hu : HasDerivAt (fun s => s ^ (n + 1) * √(F s))
      (((n + 1 : ℕ) : ℝ) * r ^ n * √(F r) + r ^ (n + 1) * (deriv F r / (2 * √(F r)))) r :=
    (hasDerivAt_pow (n + 1) r).fun_mul (hdF.sqrt hF.ne')
  have hd1 : DifferentiableAt ℝ (fun q : Coord (n + 3) => q 1 ^ (n + 1) * √(F (q 1))) p :=
    DifferentiableAt.comp (f := fun q : Coord (n + 3) => q 1) p (hu.differentiableAt :
      DifferentiableAt ℝ (fun s => s ^ (n + 1) * √(F s)) (p 1)) (differentiableAt_apply 1 p)
  have hdc : DifferentiableAt ℝ (conf (n := n) 1) p := (contDiff_conf 1 (m := 1)).differentiable (by norm_num) p
  have hd2 : DifferentiableAt ℝ (fun q : Coord (n + 3) => 1 / conf 1 q) p := by
    simp only [one_div]; exact hdc.fun_inv (hc p).ne'
  have h4 : coordPartial 1 (fun q : Coord (n + 3) => (1 / conf 1 q) ^ (n + 1)) p = 0 := by
    rw [coordPartial_pow hd2, coordPartial_div (differentiableAt_const _) hdc (hc p).ne', coordPartial_const,
      coordPartial_conf_one]
    simp
  have h5 : coordPartial 1 (fun q : Coord (n + 3) => q 1 ^ (n + 1) * √(F (q 1))) p =
      ((n + 1 : ℕ) : ℝ) * r ^ n * √(F r) + r ^ (n + 1) * (deriv F r / (2 * √(F r))) := by
    rw [coordPartial_coord_fun (fun s => s ^ (n + 1) * √(F s)) 1 1 p, if_pos rfl]
    exact hu.deriv
  rw [wallCurvature, h3, coordPartial_congr hev, coordPartial_mul hd1 (hd2.fun_pow _), h4, h5, sphereDensity_eq, mul_zero,
    add_zero]
  have hss : √(F r) * √(F r) = F r := Real.mul_self_sqrt hF.le
  push_cast
  field_simp
  rw [show √(F r) ^ 2 = F r by rw [sq]; exact hss]
  ring

/-- **The action of the Euclidean section, at every cutoff**, for `f > 0` on `a < r ≤ R`:
`βω/(8πG) · ((R^{n+2} − a^{n+2})/L² − (n + 1)Rⁿ f(R) − R^{n+1} f'(R)/2)`. -/
theorem action_euclid (hL : L ≠ 0) (G β : ℝ) {a R : ℝ} (ha : 0 ≤ a) (haR : a < R)
    (hF : ∀ r ∈ Set.Ioc a R, 0 < lapse n 1 μ L r) :
    action (euclid n 1 μ L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G β a R =
      β * omega n / (8 * Real.pi * G) * ((R ^ (n + 2) - a ^ (n + 2)) / L ^ 2 -
        ((n + 1) * R ^ n * lapse n 1 μ L R + R ^ (n + 1) * deriv (lapse n 1 μ L) R / 2)) := by
  have hR : 0 < R := lt_of_le_of_lt ha haR
  have hin : ∀ τ : ℝ, ∫ r in a..R, ∫ x : Fin (n + 1) → ℝ, √|(euclid n 1 μ L (pt τ r x)).det| *
      (scalarCurvature (euclid n 1 μ L) (pt τ r x) - 2 * (-((n + 2) * (n + 1)) / (2 * L ^ 2))) =
      -(2 / L ^ 2) * (R ^ (n + 2) - a ^ (n + 2)) * omega n := by
    intro τ
    have h1 : ∫ r in a..R, ∫ x : Fin (n + 1) → ℝ, √|(euclid n 1 μ L (pt τ r x)).det| *
        (scalarCurvature (euclid n 1 μ L) (pt τ r x) - 2 * (-((n + 2) * (n + 1)) / (2 * L ^ 2))) =
        ∫ r in a..R, (-(2 * (n + 2) / L ^ 2) * omega n) * r ^ (n + 1) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
      rw [Set.uIoc_of_le haR.le] at hr
      have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
      simp only [bulk_euclid hL τ hr0 (hF r hr).ne']
      rw [integral_const_mul, omega]
      ring
    rw [h1, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    have : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hw : ∀ τ : ℝ, ∫ x : Fin (n + 1) → ℝ, wallCurvature (euclid n 1 μ L) (pt τ R x) =
      ((n + 1) * R ^ n * lapse n 1 μ L R + R ^ (n + 1) * deriv (lapse n 1 μ L) R / 2) * omega n := by
    intro τ
    simp only [wall_euclid τ hR (hF R ⟨haR, le_rfl⟩)]
    rw [integral_const_mul, omega]
  rw [action]
  simp only [hin, hw, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  by_cases hG : G = 0
  · subst hG; simp
  · have := Real.pi_pos.ne'
    field_simp
    ring

end Values

/-! ## The limit of the difference -/

/-- `√(Y(Y − μ)) − Y → −μ/2` as `Y → ∞`. -/
theorem tendsto_sqrt_sub (μ : ℝ) : Tendsto (fun Y : ℝ => √(Y * (Y - μ)) - Y) atTop (𝓝 (-μ / 2)) := by
  have h1 : Tendsto (fun Y : ℝ => -μ / (√(1 - μ * Y⁻¹) + 1)) atTop (𝓝 (-μ / (√(1 - μ * 0) + 1))) := by
    refine Tendsto.div tendsto_const_nhds ?_ (by positivity)
    exact ((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul μ)).sqrt).add_const 1
  rw [mul_zero, sub_zero, Real.sqrt_one, one_add_one_eq_two] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop μ] with Y h2 h3
  have h4 : 0 ≤ 1 - μ * Y⁻¹ := by
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_one h2]; exact h3.le
  have h5 : √(Y * (Y - μ)) = Y * √(1 - μ * Y⁻¹) := by
    rw [show Y * (Y - μ) = Y ^ 2 * (1 - μ * Y⁻¹) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq h2.le]
  rw [h5, div_eq_iff (by positivity)]
  have h6 := Real.mul_self_sqrt h4
  have h7 : Y * (√(1 - μ * Y⁻¹) * √(1 - μ * Y⁻¹)) = Y - μ := by rw [h6]; field_simp
  linear_combination -h7

/-- The period of thermal anti-de Sitter space whose thermal circle has, on the wall `r = R`, the proper length of the hole's. -/
def matchedPeriod (n : ℕ) (μ L β R : ℝ) : ℝ := β * √(euclid n 1 μ L (pt 0 R 0) 0 0) / √(euclid n 1 0 L (pt 0 R 0) 0 0)

open RH.HorizonHecke in
/-- **The free energy of the hole from the Einstein action.** The hole of horizon radius `r₊` with thermal period `β`, less
thermal anti-de Sitter space (`μ = 0`, `0 ≤ r`) with the same thermal circle on the wall `r = R`, has action tending to
`β · (ω Lⁿ/(16πG)) · freeEnergy (n + 2) (r₊/L)` as `R → ∞`. -/
theorem tendsto_action_sub {L rp : ℝ} (hL : 0 < L) (h : 0 < rp) (G β : ℝ) :
    Tendsto (fun R => action (euclid n 1 (massOf n 1 L rp) L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G β rp R -
        action (euclid n 1 0 L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G (matchedPeriod n (massOf n 1 L rp) L β R) 0 R)
      atTop (𝓝 (β * (omega n * L ^ n / (16 * Real.pi * G)) * freeEnergy (n + 2) (rp / L))) := by
  set μ := massOf n 1 L rp with hμ
  have h0 : lapse n 1 μ L rp = 0 := (lapse_eq_zero_iff h.ne').2 rfl
  have hY : Tendsto (fun R : ℝ => R ^ n * (1 + R ^ 2 / L ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.atTop_div_const (show 0 < L ^ 2 by positivity) (tendsto_pow_atTop two_ne_zero))
    filter_upwards [eventually_ge_atTop 1] with R hR
    have h1 : 1 ≤ R ^ n := one_le_pow₀ hR
    have h2 : 0 ≤ R ^ 2 / L ^ 2 := by positivity
    nlinarith
  have hlim := ((tendsto_sqrt_sub μ).comp hY).const_mul ((n : ℝ) + 1)
  have hlim2 := (hlim.add_const (-rp ^ (n + 2) / L ^ 2 + (n + 1) * μ - n * μ / 2)).const_mul
    (β * omega n / (8 * Real.pi * G))
  have hval : β * omega n / (8 * Real.pi * G) * ((n + 1) * (-μ / 2) + (-rp ^ (n + 2) / L ^ 2 + (n + 1) * μ - n * μ / 2)) =
      β * (omega n * L ^ n / (16 * Real.pi * G)) * freeEnergy (n + 2) (rp / L) := by
    have h1 : (rp / L) ^ ((n : ℝ) + 2 - 2) = rp ^ n / L ^ n := by
      rw [add_sub_cancel_right, Real.rpow_natCast, div_pow]
    rw [freeEnergy, h1, hμ, massOf]
    by_cases hG : G = 0
    · subst hG; simp
    · have := Real.pi_pos.ne'
      field_simp
      ring
  rw [hval] at hlim2
  refine hlim2.congr' ?_
  filter_upwards [eventually_gt_atTop rp] with R hR
  have hR0 : 0 < R := h.trans hR
  have hF : 0 < lapse n 1 μ L R := lapse_pos zero_le_one hL.ne' h h0 hR
  have hF0 : ∀ r : ℝ, 0 < lapse n 1 0 L r := fun r => by unfold lapse; rw [zero_div, sub_zero]; positivity
  rw [action_euclid hL.ne' G β h.le hR fun r hr => lapse_pos zero_le_one hL.ne' h h0 hr.1,
    action_euclid hL.ne' G _ le_rfl hR0 fun r _ => hF0 r]
  have e1 : matchedPeriod n μ L β R = β * √(lapse n 1 μ L R) / √(lapse n 1 0 L R) := by
    simp [matchedPeriod, euclid, stat]
  have hRn : 0 < R ^ n := pow_pos hR0 n
  have e2 : R ^ n * lapse n 1 0 L R = R ^ n * (1 + R ^ 2 / L ^ 2) := by unfold lapse; simp
  have e3 : R ^ n * lapse n 1 μ L R = R ^ n * (1 + R ^ 2 / L ^ 2) - μ := by unfold lapse; field_simp; ring
  have hs0 : 0 < √(lapse n 1 0 L R) := Real.sqrt_pos.2 (hF0 R)
  have e4 : √(lapse n 1 μ L R) / √(lapse n 1 0 L R) * (R ^ n * (1 + R ^ 2 / L ^ 2)) =
      √(R ^ n * (1 + R ^ 2 / L ^ 2) * (R ^ n * (1 + R ^ 2 / L ^ 2) - μ)) := by
    rw [← e3, ← e2, show R ^ n * lapse n 1 0 L R * (R ^ n * lapse n 1 μ L R) =
      (R ^ n) ^ 2 * (lapse n 1 0 L R * lapse n 1 μ L R) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hRn.le,
      Real.sqrt_mul (hF0 R).le]
    have h5 := Real.mul_self_sqrt (hF0 R).le
    field_simp
    linear_combination (-1 : ℝ) * h5
  have e5 : R ^ (n + 1) * deriv (lapse n 1 μ L) R / 2 = n * μ / 2 + R ^ (n + 2) / L ^ 2 := by
    rw [deriv_lapse 1 μ L hR0.ne']; field_simp; ring
  have e6 : R ^ (n + 1) * deriv (lapse n 1 0 L) R / 2 = R ^ (n + 2) / L ^ 2 := by
    rw [deriv_lapse 1 0 L hR0.ne']; field_simp; ring
  rw [e1, e5, e6, mul_assoc _ (R ^ n) (lapse n 1 μ L R), mul_assoc _ (R ^ n) (lapse n 1 0 L R), e2, e3]
  simp only [Function.comp_apply]
  rw [← e4]
  rw [zero_pow (by omega)]
  ring

open RH.HorizonHecke in
/-- **The Hawking–Page transition from the action**: at the temperature `T` of the horizon the limit of the difference of actions,
times `T`, is `(ω Lⁿ/(16πG)) freeEnergy (n + 2) (r₊/L)`, and it is negative exactly when `r₊ > L`. -/
theorem hawkingPage_action (hn : 1 ≤ n) {L rp G T I : ℝ} (hL : 0 < L) (h : 0 < rp) (hG : 0 < G)
    (hT : IsTemperature (euclid n 1 (massOf n 1 L rp) L) 1 rp T)
    (hI : Tendsto (fun R => action (euclid n 1 (massOf n 1 L rp) L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G T⁻¹ rp R -
        action (euclid n 1 0 L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G (matchedPeriod n (massOf n 1 L rp) L T⁻¹ R) 0 R)
      atTop (𝓝 I)) :
    T * I = omega n * L ^ n / (16 * Real.pi * G) * freeEnergy (n + 2) (rp / L) ∧ (T * I < 0 ↔ L < rp) := by
  have hT0 := hT.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := tendsto_nhds_unique hI (tendsto_action_sub hL h G T⁻¹)
  have h2 : T * I = omega n * L ^ n / (16 * Real.pi * G) * freeEnergy (n + 2) (rp / L) := by
    rw [h1]; field_simp
  have h3 : 0 < omega n * L ^ n / (16 * Real.pi * G) := by
    have := omega_pos n; have := Real.pi_pos; positivity
  refine ⟨h2, ?_⟩
  rw [h2, mul_neg_iff]
  have h4 := freeEnergy_neg_iff (d := (n : ℝ) + 2) (div_pos h hL)
  rw [one_lt_div hL] at h4
  rw [← h4]
  constructor
  · rintro (⟨_, h5⟩ | ⟨h5, _⟩)
    · exact h5
    · exact absurd h5 (not_lt.2 h3.le)
  · exact fun h5 => Or.inl ⟨h3, h5⟩

/-! ## Energy and entropy from the action -/

/-- The period `4π/f'(r₊)` of the horizon. -/
def period (n : ℕ) (L rp : ℝ) : ℝ := 4 * Real.pi / deriv (lapse n 1 (massOf n 1 L rp) L) rp

open RH.HorizonHecke in
/-- The limit of the difference of actions at the period of the horizon, as a function of `r₊`. -/
def actionLimit (n : ℕ) (L G rp : ℝ) : ℝ :=
  period n L rp * (omega n * L ^ n / (16 * Real.pi * G)) * freeEnergy (n + 2) (rp / L)

/-- `M = ω(n + 1)μ/(16πG)`. -/
def energy (n : ℕ) (L G rp : ℝ) : ℝ := omega n * (n + 1) * massOf n 1 L rp / (16 * Real.pi * G)

theorem period_eq {L rp : ℝ} (hL : 0 < L) (h : 0 < rp) :
    period n L rp = 4 * Real.pi * L ^ 2 * rp / (n * L ^ 2 + (n + 2) * rp ^ 2) := by
  rw [period, deriv_lapse_horizon h.ne' ((lapse_eq_zero_iff h.ne').2 rfl)]
  field_simp

theorem actionLimit_eq {L : ℝ} (hL : 0 < L) (rp G : ℝ) :
    actionLimit n L G rp = period n L rp * (omega n / (16 * Real.pi * G)) * (rp ^ n - rp ^ (n + 2) / L ^ 2) := by
  have h1 : (rp / L) ^ ((n : ℝ) + 2 - 2) = rp ^ n / L ^ n := by
    rw [add_sub_cancel_right, Real.rpow_natCast, div_pow]
  rw [actionLimit, RH.HorizonHecke.freeEnergy, h1]
  field_simp
  ring

/-- **The entropy is a quarter of the horizon's area**: `βM − I = ω r₊^{n+1}/(4G)`. -/
theorem entropy_of_action {L rp G : ℝ} (hL : 0 < L) (h : 0 < rp) (hG : 0 < G) :
    period n L rp * energy n L G rp - actionLimit n L G rp = omega n * rp ^ (n + 1) / (4 * G) := by
  have hpi := Real.pi_pos
  rw [actionLimit_eq hL, energy, massOf, period_eq hL h]
  have : 0 < (n : ℝ) * L ^ 2 + (n + 2) * rp ^ 2 := by positivity
  field_simp
  ring

/-- **The energy is the derivative of the action by the period**: along the family of holes `dI/dr₊ = M dβ/dr₊`. -/
theorem hasDerivAt_actionLimit {L rp G β' : ℝ} (hL : 0 < L) (h : 0 < rp) (hG : 0 < G)
    (hβ : HasDerivAt (period n L) β' rp) : HasDerivAt (actionLimit n L G) (energy n L G rp * β') rp := by
  have hpi := Real.pi_pos
  have hE : HasDerivAt (energy n L G) (omega n * (n + 1) * (n * rp ^ (n - 1) * (1 + rp ^ 2 / L ^ 2) +
      rp ^ n * (2 * rp / L ^ 2)) / (16 * Real.pi * G)) rp := by
    have h1 := (hasDerivAt_pow n rp).fun_mul (((hasDerivAt_pow 2 rp).div_const (L ^ 2)).const_add 1)
    have h2 := (h1.const_mul (omega n * (n + 1))).div_const (16 * Real.pi * G)
    refine h2.congr_deriv ?_
    norm_num
  have hS : HasDerivAt (fun r => omega n * r ^ (n + 1) / (4 * G)) (omega n * ((n + 1) * rp ^ n) / (4 * G)) rp := by
    have := ((hasDerivAt_pow (n + 1) rp).const_mul (omega n)).div_const (4 * G)
    simpa using this
  have hev : actionLimit n L G =ᶠ[𝓝 rp] fun r => period n L r * energy n L G r - omega n * r ^ (n + 1) / (4 * G) := by
    filter_upwards [lt_mem_nhds h] with r hr
    rw [← entropy_of_action hL hr hG]; ring
  refine (((hβ.fun_mul hE).fun_sub hS).congr_of_eventuallyEq hev).congr_deriv ?_
  have h4 : (n : ℝ) * rp ^ (n - 1) = n * rp ^ n / rp := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [h4, period_eq hL h]
  have : 0 < (n : ℝ) * L ^ 2 + (n + 2) * rp ^ 2 := by positivity
  field_simp
  ring

end RH.GravityLaw.AdsHole
