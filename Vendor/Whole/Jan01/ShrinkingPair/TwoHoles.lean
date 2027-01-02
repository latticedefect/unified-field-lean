import Vendor.Whole.Jan01.ShrinkingPair.Rods
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two black holes at rest: the exact field, and the exact force between them

Tom, 2027-01-01: "now go after two slow bodies". On the metric of `Weyl.lean`, for bodies at rest on a line. A black hole of mass `m` at the height `z` is there a rod of the axis, from `z − m` to `z + m`, with the potential of the rod (`Rods.lean`).

* **`holes_empty`**: any number of black holes at rest on a line, of any masses: the field is an exact solution of Einstein's vacuum equations everywhere off the axis.
* **`one_hole`**: for one hole it is Schwarzschild's, in the coordinates `ρ = √(r² − 2Mr) sin θ`, `z = (r − M) cos θ`.
* **`axis_angle`**: on the axis between them something is left. A small circle round the axis at the height `h` is `2π e^G` times its distance from the axis, where `G` (`gap`) is the sum over the pairs of a hole below and a hole above of `log (d² − (m − m')²)/(d² − (m + m')²)`, `d` the distance of the two centres. **`outside_closes`**: beyond the holes `G = 0` and the axis is smooth. **`between_open`**: between any two `G > 0`.
* **`nobody_rests`**: so no two or more holes stay at rest by themselves: somewhere between them the axis is not smooth.
* **`two_push`**: read as a force, `(angle/2π − 1)/4`, what stands between two holes pushes them apart with exactly **`F = m₀ m₁/(d² − (m₀ + m₁)²)`**. **`newton_far`**: far apart that is Newton's `m₀ m₁/d²`. `above_newton`: it is always more, and **`blows_up`**: it passes every bound as the two horizons come together.
* `cross_ratio`: the angle is the cross-ratio of the four ends of the two rods.

**What it teaches.** In Einstein's exact equations the pull of two bodies at rest is an angle that does not close. It is a holonomy, as in `Holonomy.lean`: go round the axis between them and you come back turned, by the force. Newton's inverse square is its first term.

**Triviality check.** Bach and Weyl, 1922; Israel and Khan, 1964, for more than two. The proof is short because `γ` is bilinear in the ends of the rods, with one function for each pair (`slope_S`).

**Put in, and not here.** That `(angle/2π − 1)/4` is a force: it is the pressure of a rod that Einstein's equations put where an angle does not close (Israel), not derived here; `newton_far` says that it is the right one, with its factor. The distances `d` and the masses `m` are those of the coordinate `z`. What the two holes do when nothing holds them: they fall, and no exact solution of that is known. That the rods are horizons is said for one hole only (`one_hole`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.TwoHoles

open Filter Topology MeasureTheory RH.GravityLaw RH.ShrinkingPair.Weyl RH.ShrinkingPair.Rods
open scoped Real

/-! ## 1. Black holes at rest -/

section holes
variable {κ : Type*} [Fintype κ]

/-- The two ends of the rod of each hole. -/
def rodEnd (m z : κ → ℝ) (k : κ × Bool) : ℝ := if k.2 then z k.1 - m k.1 else z k.1 + m k.1

/-- Their weights: `½` below and `−½` above. -/
def weight (k : κ × Bool) : ℝ := if k.2 then 1 / 2 else -(1 / 2)

theorem weight_sum : ∑ k : κ × Bool, weight k = 0 := by rw [Fintype.sum_prod_type]; simp [weight]

/-- Newton's potential of the rods, halved logarithm of the clock's rate. -/
def psi (m z : κ → ℝ) : ℝ × ℝ → ℝ := pot weight (rodEnd m z)

/-- What follows from it. -/
def gamma (m z : κ → ℝ) : ℝ × ℝ → ℝ := gam weight (rodEnd m z)

/-- The metric of black holes of the masses `m` at rest at the heights `z`. -/
def holes (m z : κ → ℝ) : MetricField 4 := weyl (psi m z) (gamma m z)

/-- **Any number of black holes at rest on a line: an exact solution of Einstein's vacuum equations**, everywhere off the axis. -/
theorem holes_empty (m z : κ → ℝ) : IsVacuum (holes m z) (mer ⁻¹' {w | 0 < w.1}) := ends_empty weight_sum

end holes

/-! ## 2. One hole is Schwarzschild's -/

theorem R_hole {M r θ : ℝ} (hM : 0 < M) (hr : 2 * M < r) (s : ℝ) (hs : s ^ 2 = 1) :
    R (-(s * M)) (√(r ^ 2 - 2 * M * r) * Real.sin θ, (r - M) * Real.cos θ) = r - M + s * M * Real.cos θ := by
  have h0 : 0 ≤ r ^ 2 - 2 * M * r := by nlinarith
  have hc := Real.neg_one_le_cos θ
  have hc' := Real.cos_le_one θ
  have h1 : 0 ≤ r - M + s * M * Real.cos θ := by
    have hs1 : s = 1 ∨ s = -1 := mul_self_eq_one_iff.1 (by rw [← sq]; exact hs)
    rcases hs1 with rfl | rfl <;> nlinarith
  have e : (√(r ^ 2 - 2 * M * r) * Real.sin θ) ^ 2 + ((r - M) * Real.cos θ - -(s * M)) ^ 2 = (r - M + s * M * Real.cos θ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0, Real.sin_sq]
    linear_combination (M ^ 2 * (1 - Real.cos θ ^ 2)) * hs
  rw [R]
  show √((√(r ^ 2 - 2 * M * r) * Real.sin θ) ^ 2 + ((r - M) * Real.cos θ - -(s * M)) ^ 2) = _
  rw [e, Real.sqrt_sq h1]

theorem one_hole_alg (X M Q c s dr dt : ℝ) (hQ : Q ≠ 0) (h : X ^ 2 = Q + M ^ 2) :
    X ^ 2 / Q * (1 - c ^ 2) * dr ^ 2 + 2 * X * (s * c * dr * dt) + Q * c ^ 2 * dt ^ 2 + (c ^ 2 * dr ^ 2 - 2 * X * (s * c * dr * dt) + X ^ 2 * (1 - c ^ 2) * dt ^ 2) = (X ^ 2 - M ^ 2 * c ^ 2) * (dr ^ 2 / Q + dt ^ 2) := by
  rw [h]; field_simp; ring

/-- **For one hole the metric is Schwarzschild's**: the rate of the clock, the circle round the axis, and the two other directions with `dρ`, `dz` written out in `dr`, `dθ`. -/
theorem one_hole {M r θ : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hθ : 0 < Real.sin θ) :
    let w : ℝ × ℝ := (√(r ^ 2 - 2 * M * r) * Real.sin θ, (r - M) * Real.cos θ)
    let ψ := psi (κ := Unit) (fun _ => M) (fun _ => 0) w
    let γ := gamma (κ := Unit) (fun _ => M) (fun _ => 0) w
    Real.exp (2 * ψ) = 1 - 2 * M / r ∧ w.1 ^ 2 * Real.exp (-(2 * ψ)) = (r * Real.sin θ) ^ 2 ∧
      ∀ dr dt : ℝ, Real.exp (2 * γ - 2 * ψ) * (((r - M) / √(r ^ 2 - 2 * M * r) * Real.sin θ * dr + √(r ^ 2 - 2 * M * r) * Real.cos θ * dt) ^ 2 + (Real.cos θ * dr - (r - M) * Real.sin θ * dt) ^ 2) =
        dr ^ 2 / (1 - 2 * M / r) + r ^ 2 * dt ^ 2 := by
  intro w ψ γ
  have h0 : 0 < r ^ 2 - 2 * M * r := by nlinarith
  have hq : 0 < √(r ^ 2 - 2 * M * r) := Real.sqrt_pos.2 h0
  have hqq : √(r ^ 2 - 2 * M * r) ^ 2 = r ^ 2 - 2 * M * r := Real.sq_sqrt h0.le
  have hw : 0 < w.1 := mul_pos hq hθ
  have hsc := Real.sin_sq_add_cos_sq θ
  have hc1 : Real.cos θ < 1 := by nlinarith [Real.cos_le_one θ, sq_pos_of_pos hθ]
  have hcm : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hr0 : 0 < r := by linarith
  have Ra : R (-M) w = r - M + M * Real.cos θ := by
    have h1 : R (-(1 * M)) w = r - M + 1 * M * Real.cos θ := R_hole (θ := θ) hM hr 1 (by norm_num)
    rw [one_mul] at h1; exact h1
  have Rb : R M w = r - M - M * Real.cos θ := by
    have h1 : R (-(-1 * M)) w = r - M + -1 * M * Real.cos θ := R_hole (θ := θ) hM hr (-1) (by norm_num)
    rw [show -(-1 * M) = M by ring] at h1; rw [h1]; ring
  have ha : 0 < R (-M) w - (w.2 - -M) := end_pos _ hw
  have hb : 0 < R M w - (w.2 - M) := end_pos _ hw
  have w2 : w.2 = (r - M) * Real.cos θ := rfl
  have w1 : w.1 = √(r ^ 2 - 2 * M * r) * Real.sin θ := rfl
  have eψ : 2 * ψ = Real.log (R (-M) w - (w.2 - -M)) - Real.log (R M w - (w.2 - M)) := by
    have e : ψ = ∑ k : Unit × Bool, weight k * L (rodEnd (κ := Unit) (fun _ => M) (fun _ => 0) k) w := rfl
    rw [e, Fintype.sum_prod_type]
    simp [weight, rodEnd, L]; ring
  have E1 : Real.exp (2 * ψ) = 1 - 2 * M / r := by
    rw [eψ, Real.exp_sub, Real.exp_log ha, Real.exp_log hb, Ra, Rb, w2]
    have : r - M - M * Real.cos θ - ((r - M) * Real.cos θ - M) = r * (1 - Real.cos θ) := by ring
    rw [this, div_eq_iff (mul_ne_zero hr0.ne' (by linarith))]
    field_simp; ring
  have hF : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  have hP := S_pos (-M) M hw
  have sP : S (-M) M w = 2 * (r ^ 2 - 2 * M * r) := by
    rw [S, Ra, Rb, w2, w1, mul_pow, hqq]
    linear_combination (r ^ 2 - 2 * M * r) * hsc
  have pa : 0 < R (-M) w := R_pos _ hw
  have pb : 0 < R M w := R_pos _ hw
  have sa : S (-M) (-M) w = 2 * R (-M) w ^ 2 := by have := R_sq (-M) w; rw [S]; linarith
  have sb : S M M w = 2 * R M w ^ 2 := by have := R_sq M w; rw [S]; linarith
  have sc : S M (-M) w = S (-M) M w := by rw [S, S]; ring
  have eγ : 2 * γ = Real.log (S (-M) M w) - Real.log (2 * (R (-M) w * R M w)) := by
    have h1 : Real.log (2 * (R (-M) w * R M w)) = 1 / 2 * (Real.log (S (-M) (-M) w) + Real.log (S M M w)) := by
      rw [← Real.log_mul (S_pos _ _ hw).ne' (S_pos _ _ hw).ne', sa, sb]
      have : 2 * R (-M) w ^ 2 * (2 * R M w ^ 2) = (2 * (R (-M) w * R M w)) ^ 2 := by ring
      rw [this, Real.log_pow]; push_cast; ring
    rw [h1]
    have e : γ = -∑ k : Unit × Bool, ∑ l : Unit × Bool, weight k * weight l * Real.log (S (rodEnd (κ := Unit) (fun _ => M) (fun _ => 0) k) (rodEnd (κ := Unit) (fun _ => M) (fun _ => 0) l) w) := rfl
    rw [e]
    simp only [Fintype.sum_prod_type]
    simp [weight, rodEnd, sc]; ring
  have E2 : Real.exp (2 * γ) = (r ^ 2 - 2 * M * r) / ((r - M) ^ 2 - M ^ 2 * Real.cos θ ^ 2) := by
    rw [eγ, Real.exp_sub, Real.exp_log hP, Real.exp_log (by positivity), sP, Ra, Rb, mul_div_mul_left _ _ two_ne_zero]
    congr 1; ring
  have hD : 0 < (r - M) ^ 2 - M ^ 2 * Real.cos θ ^ 2 := by
    have : (r - M) ^ 2 - M ^ 2 * Real.cos θ ^ 2 = R (-M) w * R M w := by rw [Ra, Rb]; ring
    rw [this]; positivity
  refine ⟨E1, ?_, fun dr dt => ?_⟩
  · rw [Real.exp_neg, E1, w1, mul_pow, hqq, show r ^ 2 - 2 * M * r = r ^ 2 * (1 - 2 * M / r) by field_simp, mul_right_comm (r ^ 2), mul_assoc, mul_inv_cancel₀ hF.ne', mul_one, mul_pow]
  · rw [Real.exp_sub, E1, E2]
    have e : ((r - M) / √(r ^ 2 - 2 * M * r) * Real.sin θ * dr + √(r ^ 2 - 2 * M * r) * Real.cos θ * dt) ^ 2 + (Real.cos θ * dr - (r - M) * Real.sin θ * dt) ^ 2 =
        ((r - M) ^ 2 - M ^ 2 * Real.cos θ ^ 2) * (dr ^ 2 / (r ^ 2 - 2 * M * r) + dt ^ 2) := by
      have h1 : (r - M) / √(r ^ 2 - 2 * M * r) * √(r ^ 2 - 2 * M * r) = r - M := div_mul_cancel₀ _ hq.ne'
      have h2 : ((r - M) / √(r ^ 2 - 2 * M * r)) ^ 2 = (r - M) ^ 2 / (r ^ 2 - 2 * M * r) := by rw [div_pow, hqq]
      have expand : ((r - M) / √(r ^ 2 - 2 * M * r) * Real.sin θ * dr + √(r ^ 2 - 2 * M * r) * Real.cos θ * dt) ^ 2 + (Real.cos θ * dr - (r - M) * Real.sin θ * dt) ^ 2 =
          ((r - M) / √(r ^ 2 - 2 * M * r)) ^ 2 * Real.sin θ ^ 2 * dr ^ 2 + 2 * ((r - M) / √(r ^ 2 - 2 * M * r) * √(r ^ 2 - 2 * M * r)) * (Real.sin θ * Real.cos θ * dr * dt) + √(r ^ 2 - 2 * M * r) ^ 2 * Real.cos θ ^ 2 * dt ^ 2 +
            (Real.cos θ ^ 2 * dr ^ 2 - 2 * (r - M) * (Real.sin θ * Real.cos θ * dr * dt) + (r - M) ^ 2 * Real.sin θ ^ 2 * dt ^ 2) := by ring
      rw [expand, h1, h2, hqq, Real.sin_sq]
      exact one_hole_alg _ _ _ _ _ _ _ h0.ne' (by ring)
    rw [e]
    have hr2 : r ^ 2 - 2 * M * r = r ^ 2 * (1 - 2 * M / r) := by field_simp
    have hF' := hF.ne'
    have hD' := hD.ne'
    have h0' := h0.ne'
    have step : (r ^ 2 - 2 * M * r) / ((r - M) ^ 2 - M ^ 2 * Real.cos θ ^ 2) / (1 - 2 * M / r) * (((r - M) ^ 2 - M ^ 2 * Real.cos θ ^ 2) * (dr ^ 2 / (r ^ 2 - 2 * M * r) + dt ^ 2)) =
        (dr ^ 2 + (r ^ 2 - 2 * M * r) * dt ^ 2) / (1 - 2 * M / r) := by
      rw [div_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hD' hF') hF']
      have : (r ^ 2 - 2 * M * r) * (dr ^ 2 / (r ^ 2 - 2 * M * r) + dt ^ 2) = dr ^ 2 + (r ^ 2 - 2 * M * r) * dt ^ 2 := by rw [mul_add, mul_div_cancel₀ _ h0']
      linear_combination ((r - M) ^ 2 - M ^ 2 * Real.cos θ ^ 2) * (1 - 2 * M / r) * this
    rw [step, add_div, hr2]
    congr 1
    rw [mul_assoc, mul_comm (1 - 2 * M / r), ← mul_assoc, mul_div_assoc, div_self hF', mul_one]

/-! ## 3. Near the axis -/

section axis
variable {h : ℝ}

theorem R_axis (β h : ℝ) : Tendsto (fun ρ : ℝ => R β (ρ, h)) (𝓝[>] 0) (𝓝 |h - β|) := by
  have h1 : Continuous fun ρ : ℝ => R β (ρ, h) := by unfold R; fun_prop
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e : R β ((0 : ℝ), h) = |h - β| := by
    show √((0 : ℝ) ^ 2 + (h - β) ^ 2) = _
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  rwa [e] at h2

theorem rho_sq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h2 := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [zero_pow two_ne_zero] at h2

/-- On which side of the height `h` an end lies. -/
def side (β h : ℝ) : ℝ := if β < h then 1 else -1

theorem side_cases {β : ℝ} (hβ : β ≠ h) : (β < h ∧ side β h = 1) ∨ (h < β ∧ side β h = -1) := by
  rcases lt_or_gt_of_ne hβ with h1 | h1
  · exact Or.inl ⟨h1, if_pos h1⟩
  · exact Or.inr ⟨h1, if_neg (not_lt.2 h1.le)⟩

/-- The logarithm of one end near the axis. -/
theorem L_axis {β : ℝ} (hβ : β ≠ h) : Tendsto (fun ρ : ℝ => L β (ρ, h) - (1 + side β h) * Real.log ρ) (𝓝[>] 0) (𝓝 (-(side β h * Real.log (2 * |h - β|)))) := by
  have hR := R_axis β h
  rcases side_cases hβ with ⟨h1, hs⟩ | ⟨h1, hs⟩
  · have hx : 0 < h - β := sub_pos.2 h1
    have h3 : Tendsto (fun ρ : ℝ => -Real.log (R β (ρ, h) + (h - β))) (𝓝[>] 0) (𝓝 (-Real.log (|h - β| + (h - β)))) := ((hR.add_const _).log (by rw [abs_of_pos hx]; linarith)).neg
    have e1 : -(side β h * Real.log (2 * |h - β|)) = -Real.log (|h - β| + (h - β)) := by rw [hs, one_mul, abs_of_pos hx, two_mul]
    rw [e1]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ : 0 < ρ := hρ
    have p1 : 0 < R β (ρ, h) - (h - β) := end_pos β (w := (ρ, h)) hρ
    have p2 : 0 < R β (ρ, h) + (h - β) := add_pos (R_pos β (w := (ρ, h)) hρ) hx
    have e2 : (R β (ρ, h) - (h - β)) * (R β (ρ, h) + (h - β)) = ρ ^ 2 := by have := R_sq β (ρ, h); simp only at this; linear_combination this
    have e3 := congrArg Real.log e2
    rw [Real.log_mul p1.ne' p2.ne', Real.log_pow] at e3
    show _ = Real.log (R β (ρ, h) - (h - β)) - _
    rw [hs]; push_cast at e3; linarith
  · have hx : h - β < 0 := sub_neg.2 h1
    have h3 : Tendsto (fun ρ : ℝ => Real.log (R β (ρ, h) - (h - β))) (𝓝[>] 0) (𝓝 (Real.log (|h - β| - (h - β)))) := (hR.sub_const _).log (by rw [abs_of_neg hx]; linarith)
    have e1 : -(side β h * Real.log (2 * |h - β|)) = Real.log (|h - β| - (h - β)) := by rw [hs, abs_of_neg hx, neg_one_mul, neg_neg]; congr 1; ring
    rw [e1, hs]
    refine h3.congr fun ρ => ?_
    show _ = Real.log (R β (ρ, h) - (h - β)) - _
    ring

/-- The logarithm of `S` for a pair of ends near the axis. -/
theorem S_axis {β β' : ℝ} (hβ : β ≠ h) (hβ' : β' ≠ h) : Tendsto (fun ρ : ℝ => Real.log (S β β' (ρ, h)) - (1 - side β h * side β' h) * Real.log ρ) (𝓝[>] 0)
    (𝓝 (side β h * side β' h * (Real.log 2 + Real.log |h - β| + Real.log |h - β'|) + (1 - side β h * side β' h) * Real.log |β - β'|)) := by
  have hR := R_axis β h
  have hR' := R_axis β' h
  have n0 : 0 < |h - β| := abs_pos.2 (sub_ne_zero.2 hβ.symm)
  have n1 : 0 < |h - β'| := abs_pos.2 (sub_ne_zero.2 hβ'.symm)
  have same : 0 < (h - β) * (h - β') → side β h * side β' h = 1 → Tendsto (fun ρ : ℝ => Real.log (S β β' (ρ, h)) - (1 - side β h * side β' h) * Real.log ρ) (𝓝[>] 0)
      (𝓝 (side β h * side β' h * (Real.log 2 + Real.log |h - β| + Real.log |h - β'|) + (1 - side β h * side β' h) * Real.log |β - β'|)) := fun hp hs => by
    have h1 : Tendsto (fun ρ : ℝ => S β β' (ρ, h)) (𝓝[>] 0) (𝓝 (|h - β| * |h - β'| + (h - β) * (h - β') + 0)) := ((hR.mul hR').add_const _).add rho_sq
    have e : |h - β| * |h - β'| + (h - β) * (h - β') + 0 = 2 * (|h - β| * |h - β'|) := by rw [← abs_mul, abs_of_pos hp]; ring
    rw [e] at h1
    have h2 := h1.log (by positivity)
    rw [Real.log_mul two_ne_zero (mul_pos n0 n1).ne', Real.log_mul n0.ne' n1.ne', ← add_assoc] at h2
    rw [hs, sub_self, zero_mul, add_zero, one_mul]
    refine h2.congr fun ρ => by ring
  have opp : (h - β) * (h - β') < 0 → |β - β'| = |h - β| + |h - β'| → side β h * side β' h = -1 → Tendsto (fun ρ : ℝ => Real.log (S β β' (ρ, h)) - (1 - side β h * side β' h) * Real.log ρ) (𝓝[>] 0)
      (𝓝 (side β h * side β' h * (Real.log 2 + Real.log |h - β| + Real.log |h - β'|) + (1 - side β h * side β' h) * Real.log |β - β'|)) := fun hp ha hs => by
    have h1 : Tendsto (fun ρ : ℝ => R β (ρ, h) * R β' (ρ, h) - (h - β) * (h - β') + ρ ^ 2) (𝓝[>] 0) (𝓝 (|h - β| * |h - β'| - (h - β) * (h - β') + 0)) := ((hR.mul hR').sub_const _).add rho_sq
    have e : |h - β| * |h - β'| - (h - β) * (h - β') + 0 = 2 * (|h - β| * |h - β'|) := by rw [← abs_mul, abs_of_neg hp]; ring
    rw [e] at h1
    have h2 := h1.log (by positivity)
    have h3 := ((hR.add hR').log (add_pos n0 n1).ne').const_mul 2
    have h4 := h3.sub h2
    rw [Real.log_mul two_ne_zero (mul_pos n0 n1).ne', Real.log_mul n0.ne' n1.ne', ← ha] at h4
    have e1 : side β h * side β' h * (Real.log 2 + Real.log |h - β| + Real.log |h - β'|) + (1 - side β h * side β' h) * Real.log |β - β'| = 2 * Real.log |β - β'| - (Real.log 2 + (Real.log |h - β| + Real.log |h - β'|)) := by rw [hs]; ring
    rw [e1]
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ : 0 < ρ := hρ
    have p1 := R_pos β (w := (ρ, h)) hρ
    have p2 := R_pos β' (w := (ρ, h)) hρ
    have pS := S_pos β β' (w := (ρ, h)) hρ
    have pT : 0 < R β (ρ, h) * R β' (ρ, h) - (h - β) * (h - β') + ρ ^ 2 := by nlinarith [mul_pos p1 p2, sq_pos_of_pos hρ]
    have e2 : S β β' (ρ, h) * (R β (ρ, h) * R β' (ρ, h) - (h - β) * (h - β') + ρ ^ 2) = ρ ^ 2 * (R β (ρ, h) + R β' (ρ, h)) ^ 2 := by
      have s1 := R_sq β (ρ, h)
      have s2 := R_sq β' (ρ, h)
      simp only at s1 s2
      show (R β (ρ, h) * R β' (ρ, h) + (h - β) * (h - β') + ρ ^ 2) * _ = _
      set a := R β (ρ, h); set b := R β' (ρ, h); set x := h - β; set y := h - β'
      linear_combination (b ^ 2 - ρ ^ 2) * s1 + (ρ ^ 2 + x ^ 2 - ρ ^ 2) * s2
    have e3 := congrArg Real.log e2
    rw [Real.log_mul pS.ne' pT.ne', Real.log_mul (pow_pos hρ 2).ne' (pow_pos (add_pos p1 p2) 2).ne', Real.log_pow, Real.log_pow] at e3
    rw [hs]; push_cast at e3; linarith
  rcases side_cases hβ with ⟨h1, s1⟩ | ⟨h1, s1⟩ <;> rcases side_cases hβ' with ⟨h2, s2⟩ | ⟨h2, s2⟩
  · exact same (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (by rw [s1, s2]; norm_num)
  · refine opp (mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 h2)) ?_ (by rw [s1, s2]; norm_num)
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]; ring
  · refine opp (mul_neg_of_neg_of_pos (sub_neg.2 h1) (sub_pos.2 h2)) ?_ (by rw [s1, s2]; norm_num)
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]; ring
  · exact same (mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 h2)) (by rw [s1, s2]; norm_num)

section sums
variable {ι : Type*} [Fintype ι] {c β : ι → ℝ}

/-- **`γ` on the axis**: only the pairs of ends on different sides of `h` count. -/
theorem gam_axis (hβ : ∀ k, β k ≠ h) (hc : ∑ k, c k = 0) (hs : ∑ k, c k * side (β k) h = 0) :
    Tendsto (fun ρ : ℝ => gam c β (ρ, h)) (𝓝[>] 0) (𝓝 (-∑ k, ∑ l, c k * c l * ((1 - side (β k) h * side (β l) h) * Real.log |β k - β l|))) := by
  have h1 : Tendsto (fun ρ : ℝ => -∑ k, ∑ l, c k * c l * (Real.log (S (β k) (β l) (ρ, h)) - (1 - side (β k) h * side (β l) h) * Real.log ρ)) (𝓝[>] 0) _ :=
    (tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun l _ => (S_axis (hβ k) (hβ l)).const_mul (c k * c l)).neg
  have z1 : ∀ x : ℝ, ∑ k, ∑ l, c k * c l * ((1 - side (β k) h * side (β l) h) * x) = 0 := fun x => by
    have e : ∑ k, ∑ l, c k * c l * ((1 - side (β k) h * side (β l) h) * x) = ((∑ k, c k) * (∑ l, c l) - (∑ k, c k * side (β k) h) * ∑ l, c l * side (β l) h) * x := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, hc, hs]; ring
  have z2 : ∑ k, ∑ l, c k * c l * (side (β k) h * side (β l) h * (Real.log 2 + Real.log |h - β k| + Real.log |h - β l|)) = 0 := by
    have e : ∑ k, ∑ l, c k * c l * (side (β k) h * side (β l) h * (Real.log 2 + Real.log |h - β k| + Real.log |h - β l|)) =
        (∑ k, c k * side (β k) h * (Real.log 2 + Real.log |h - β k|)) * (∑ l, c l * side (β l) h) + (∑ k, c k * side (β k) h) * ∑ l, c l * side (β l) h * Real.log |h - β l| := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, hs]; ring
  have e1 : ∀ ρ : ℝ, -∑ k, ∑ l, c k * c l * (Real.log (S (β k) (β l) (ρ, h)) - (1 - side (β k) h * side (β l) h) * Real.log ρ) = gam c β (ρ, h) := fun ρ => by
    rw [gam, neg_inj]
    have := z1 (Real.log ρ)
    rw [← sub_zero (∑ k, ∑ l, c k * c l * Real.log (S (β k) (β l) (ρ, h))), ← this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e1] at h1
  have e2 : ∑ k, ∑ l, c k * c l * (side (β k) h * side (β l) h * (Real.log 2 + Real.log |h - β k| + Real.log |h - β l|) + (1 - side (β k) h * side (β l) h) * Real.log |β k - β l|) =
      ∑ k, ∑ l, c k * c l * ((1 - side (β k) h * side (β l) h) * Real.log |β k - β l|) := by
    rw [← zero_add (∑ k, ∑ l, c k * c l * ((1 - side (β k) h * side (β l) h) * Real.log |β k - β l|)), ← z2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rwa [e2] at h1

/-- The potential has a limit on the axis off the rods. -/
theorem pot_axis (hβ : ∀ k, β k ≠ h) (hc : ∑ k, c k = 0) (hs : ∑ k, c k * side (β k) h = 0) : ∃ p, Tendsto (fun ρ : ℝ => pot c β (ρ, h)) (𝓝[>] 0) (𝓝 p) := by
  refine ⟨_, (tendsto_finset_sum Finset.univ fun k _ => (L_axis (hβ k)).const_mul (c k)).congr fun ρ => ?_⟩
  have z : ∑ k, c k * ((1 + side (β k) h) * Real.log ρ) = 0 := by
    have e : ∑ k, c k * ((1 + side (β k) h) * Real.log ρ) = (∑ k, c k + ∑ k, c k * side (β k) h) * Real.log ρ := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, hc, hs]; ring
  rw [pot, ← sub_zero (∑ k, c k * L (β k) (ρ, h)), ← z, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end sums

/-- A circle round the axis against its distance from the axis, in the metric of `Weyl.lean`. -/
theorem angle_limit {ψ γ : ℝ → ℝ} {p g : ℝ} (hψ : Tendsto ψ (𝓝[>] 0) (𝓝 p)) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 g)) (cψ : ContinuousOn ψ (Set.Ioi 0)) (cγ : ContinuousOn γ (Set.Ioi 0)) :
    Tendsto (fun ρ => 2 * π * (ρ * Real.exp (-ψ ρ)) / ∫ s in (0 : ℝ)..ρ, Real.exp (γ s - ψ s)) (𝓝[>] 0) (𝓝 (2 * π * Real.exp (-g))) := by
  set f : ℝ → ℝ := fun s => Real.exp (γ s - ψ s)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (Real.exp (g - p))) := (Real.continuous_exp.tendsto _).comp (hγ.sub hψ)
  have hm : StronglyMeasurableAtFilter f (𝓝[>] 0) volume := ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin (Real.continuous_exp.comp_continuousOn (cγ.sub cψ)) measurableSet_Ioi 0
  have h1 : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, f s) (Real.exp (g - p)) (Set.Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Set.Ioi 0) IntervalIntegrable.refl hm (hf.mono_left inf_le_left)
  have h2 := hasDerivWithinAt_iff_tendsto_slope.1 h1
  rw [Set.Ici_sdiff_left] at h2
  have h3 : Tendsto (fun ρ : ℝ => (∫ s in (0 : ℝ)..ρ, f s) / ρ) (𝓝[>] 0) (𝓝 (Real.exp (g - p))) := by
    refine h2.congr fun ρ => ?_
    rw [slope_def_field, intervalIntegral.integral_same, sub_zero, sub_zero]
  have h4 := ((Real.continuous_exp.tendsto _).comp hψ.neg).const_mul (2 * π)
  have h5 := h4.div h3 (Real.exp_ne_zero _)
  have e : 2 * π * Real.exp (-p) / Real.exp (g - p) = 2 * π * Real.exp (-g) := by
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ : (ρ : ℝ) ≠ 0 := ne_of_gt hρ
  simp only [Pi.div_apply, Function.comp]
  rw [div_div_eq_mul_div]
  congr 1; ring

end axis

/-! ## 4. Between the holes -/

section between
variable {κ : Type*} [Fintype κ] (m z : κ → ℝ) (h : ℝ)

/-- What two holes at the distance `d` put on the axis between them. -/
def pair (m m' d : ℝ) : ℝ := Real.log ((d ^ 2 - (m - m') ^ 2) / (d ^ 2 - (m + m') ^ 2))

/-- The sum of it over the pairs of a hole below `h` and a hole above. -/
def gap : ℝ := ∑ i, ∑ j, if z i < h ∧ h < z j then pair (m i) (m j) (z j - z i) else 0

variable {m z h}

theorem pair_pos {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) : 0 < pair a b d := by
  have h1 : 0 < d ^ 2 - (a + b) ^ 2 := by nlinarith
  refine Real.log_pos ((one_lt_div h1).2 ?_)
  nlinarith [mul_pos ha hb]

theorem ends_off (hh : ∀ i, m i < |h - z i|) (hm : ∀ i, 0 < m i) (k : κ × Bool) : rodEnd m z k ≠ h ∧ side (rodEnd m z k) h = side (z k.1) h := by
  have h1 := hh k.1
  have h2 := hm k.1
  obtain ⟨i, b⟩ := k
  rcases lt_abs.1 h1 with h3 | h3
  · have h4 : rodEnd m z (i, b) < h := by cases b <;> simp only [rodEnd] <;> simp at h3 h2 ⊢ <;> linarith
    have h5 : z i < h := by simp at h3 h2; linarith
    exact ⟨h4.ne, by rw [side, side, if_pos h4, if_pos h5]⟩
  · have h4 : h < rodEnd m z (i, b) := by cases b <;> simp only [rodEnd] <;> simp at h3 h2 ⊢ <;> linarith
    have h5 : h < z i := by simp at h3 h2; linarith
    exact ⟨h4.ne', by rw [side, side, if_neg (not_lt.2 h4.le), if_neg (not_lt.2 h5.le)]⟩

/-- **`γ` on the axis off the rods is `−G`.** -/
theorem gamma_axis (hh : ∀ i, m i < |h - z i|) (hm : ∀ i, 0 < m i) : Tendsto (fun ρ : ℝ => gamma m z (ρ, h)) (𝓝[>] 0) (𝓝 (-gap m z h)) := by
  have ho := ends_off hh hm
  have hs : ∑ k : κ × Bool, weight k * side (rodEnd m z k) h = 0 := by
    simp only [fun k => (ho k).2]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [weight]
  have h1 := gam_axis (fun k => (ho k).1) weight_sum hs
  have e : ∑ k : κ × Bool, ∑ l : κ × Bool, weight k * weight l * ((1 - side (rodEnd m z k) h * side (rodEnd m z l) h) * Real.log |rodEnd m z k - rodEnd m z l|) = gap m z h := by
    simp only [fun k => (ho k).2]
    have hz : ∀ i, z i < h ∨ h < z i := fun i => by
      rcases lt_abs.1 (hh i) with h3 | h3
      · exact Or.inl (by linarith [hm i])
      · exact Or.inr (by linarith [hm i])
    have hsum : ∀ i j : κ, ∑ b : Bool, ∑ b' : Bool, weight (i, b) * weight (j, b') * ((1 - side (z i) h * side (z j) h) * Real.log |rodEnd m z (i, b) - rodEnd m z (j, b')|) =
        1 / 2 * (if z i < h ∧ h < z j then pair (m i) (m j) (z j - z i) else 0) + 1 / 2 * (if z j < h ∧ h < z i then pair (m j) (m i) (z i - z j) else 0) := fun i j => by
      have key : ∀ x y a b : ℝ, 0 < a → 0 < b → a + b < y - x → Real.log |x - a - (y - b)| + Real.log |x + a - (y + b)| - Real.log |x - a - (y + b)| - Real.log |x + a - (y - b)| = pair a b (y - x) := fun x y a b ha hb hd => by
        have p1 : 0 < y - x - (b - a) := by linarith
        have p2 : 0 < y - x + (b - a) := by linarith
        have p3 : 0 < y - x + (a + b) := by linarith
        have p4 : 0 < y - x - (a + b) := by linarith
        rw [pair, show (y - x) ^ 2 - (a - b) ^ 2 = (y - x - (b - a)) * (y - x + (b - a)) by ring, show (y - x) ^ 2 - (a + b) ^ 2 = (y - x + (a + b)) * (y - x - (a + b)) by ring,
          Real.log_div (mul_pos p1 p2).ne' (mul_pos p3 p4).ne', Real.log_mul p1.ne' p2.ne', Real.log_mul p3.ne' p4.ne',
          show |x - a - (y - b)| = y - x - (b - a) by rw [abs_of_neg (by linarith)]; ring, show |x + a - (y + b)| = y - x + (b - a) by rw [abs_of_neg (by linarith)]; ring,
          show |x - a - (y + b)| = y - x + (a + b) by rw [abs_of_neg (by linarith)]; ring, show |x + a - (y - b)| = y - x - (a + b) by rw [abs_of_neg (by linarith)]; ring]
        ring
      have hi := hh i
      have hj := hh j
      have pi := hm i
      have pj := hm j
      simp only [Fintype.sum_bool, weight, rodEnd, if_true, Bool.false_eq_true, if_false]
      rcases hz i with h1 | h1 <;> rcases hz j with h2 | h2
      · rw [side, side, if_pos h1, if_pos h2, if_neg (by rintro ⟨-, h3⟩; linarith), if_neg (by rintro ⟨-, h3⟩; linarith)]; ring
      · rw [side, side, if_pos h1, if_neg (not_lt.2 h2.le), if_pos ⟨h1, h2⟩, if_neg (by rintro ⟨h3, -⟩; linarith)]
        rw [abs_of_pos (by linarith)] at hi
        rw [abs_of_neg (by linarith)] at hj
        have k1 := key (z i) (z j) (m i) (m j) pi pj (by linarith)
        rw [← k1]; ring
      · rw [side, side, if_neg (not_lt.2 h1.le), if_pos h2, if_neg (by rintro ⟨h3, -⟩; linarith), if_pos ⟨h2, h1⟩]
        rw [abs_of_neg (by linarith)] at hi
        rw [abs_of_pos (by linarith)] at hj
        have k1 := key (z j) (z i) (m j) (m i) pj pi (by linarith)
        rw [← k1, abs_sub_comm (z j - m j) (z i - m i), abs_sub_comm (z j + m j) (z i + m i), abs_sub_comm (z j - m j) (z i + m i), abs_sub_comm (z j + m j) (z i - m i)]; ring
      · rw [side, side, if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le), if_neg (by rintro ⟨h3, -⟩; linarith), if_neg (by rintro ⟨h3, -⟩; linarith)]; ring
    have sw : ∑ k : κ × Bool, ∑ l : κ × Bool, weight k * weight l * ((1 - side (z k.1) h * side (z l.1) h) * Real.log |rodEnd m z k - rodEnd m z l|) =
        ∑ i, ∑ j, ∑ b : Bool, ∑ b' : Bool, weight (i, b) * weight (j, b') * ((1 - side (z i) h * side (z j) h) * Real.log |rodEnd m z (i, b) - rodEnd m z (j, b')|) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [sw]
    simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have c : ∑ i, ∑ j, (if z j < h ∧ h < z i then pair (m j) (m i) (z i - z j) else 0) = gap m z h := by rw [gap, Finset.sum_comm]
    rw [c]; show 1 / 2 * gap m z h + 1 / 2 * gap m z h = _; ring
  rw [e] at h1
  exact h1

/-- **The angle round the axis is `2π e^G`**: a small circle round it at the height `h`, over its distance from the axis. -/
theorem axis_angle (hh : ∀ i, m i < |h - z i|) (hm : ∀ i, 0 < m i) :
    Tendsto (fun ρ => 2 * π * (ρ * Real.exp (-psi m z (ρ, h))) / ∫ s in (0 : ℝ)..ρ, Real.exp (gamma m z (s, h) - psi m z (s, h))) (𝓝[>] 0) (𝓝 (2 * π * Real.exp (gap m z h))) := by
  have ho := ends_off hh hm
  have hs : ∑ k : κ × Bool, weight k * side (rodEnd m z k) h = 0 := by
    simp only [fun k => (ho k).2]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => by simp [weight]
  obtain ⟨p, hp⟩ := pot_axis (fun k => (ho k).1) weight_sum hs
  have hl : Continuous fun ρ : ℝ => (ρ, h) := by fun_prop
  have c1 : ContinuousOn (fun ρ => psi m z (ρ, h)) (Set.Ioi 0) := fun ρ hρ => ((smooth_pot (w := (ρ, h)) hρ).continuousAt.comp (f := fun ρ : ℝ => (ρ, h)) hl.continuousAt).continuousWithinAt
  have c2 : ContinuousOn (fun ρ => gamma m z (ρ, h)) (Set.Ioi 0) := fun ρ hρ => ((smooth_gam (w := (ρ, h)) hρ).continuousAt.comp (f := fun ρ : ℝ => (ρ, h)) hl.continuousAt).continuousWithinAt
  have := angle_limit hp (gamma_axis hh hm) c1 c2
  rwa [neg_neg] at this

/-- **Beyond the holes the axis is smooth.** -/
theorem outside_closes (hh : (∀ i, z i < h) ∨ ∀ i, h < z i) : gap m z h = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
  rintro ⟨h1, h2⟩
  rcases hh with h3 | h3
  · linarith [h3 j]
  · linarith [h3 i]

/-- **Between any two holes it is not.** -/
theorem between_open (hh : ∀ i, m i < |h - z i|) (hm : ∀ i, 0 < m i) {i j : κ} (hi : z i < h) (hj : h < z j) : 0 < gap m z h := by
  have far : ∀ a b, z a < h → h < z b → m a + m b < z b - z a := fun a b ha hb => by
    have h1 := hh a
    have h2 := hh b
    rw [abs_of_pos (by linarith)] at h1
    rw [abs_of_neg (by linarith)] at h2
    linarith
  have nn : ∀ a b, 0 ≤ if z a < h ∧ h < z b then pair (m a) (m b) (z b - z a) else 0 := fun a b => by
    split_ifs with h1
    · exact (pair_pos (hm a) (hm b) (far a b h1.1 h1.2)).le
    · exact le_rfl
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => nn a b) ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun b _ => nn i b) ⟨j, Finset.mem_univ j, ?_⟩⟩
  rw [if_pos ⟨hi, hj⟩]
  exact pair_pos (hm i) (hm j) (far i j hi hj)

/-- **No two or more holes stay at rest by themselves**: of holes whose rods do not touch, take any two. Somewhere between them, off every rod, the angle round the axis is more than `2π`. -/
theorem nobody_rests (hm : ∀ i, 0 < m i) (hd : ∀ i j, i ≠ j → m i + m j < |z i - z j|) {i j : κ} (hij : z i < z j) :
    ∃ h, (∀ k, m k < |h - z k|) ∧ z i < h ∧ h < z j ∧ 2 * π < 2 * π * Real.exp (gap m z h) := by
  have hj := hd i j fun e => hij.ne (by rw [e])
  rw [abs_of_neg (by linarith)] at hj
  have h1 : ∀ᶠ h in 𝓝[>] (z i + m i), ∀ k, m k < |h - z k| := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = i
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh : z k + m k < h := hh
      rw [abs_of_pos (by linarith [hm k])]; linarith
    · have h2 : m k < |z i + m i - z k| := by
        have h3 := hd i k (Ne.symm hk)
        rcases lt_abs.1 h3 with h4 | h4
        · exact lt_abs.2 (Or.inl (by linarith [hm i]))
        · exact lt_abs.2 (Or.inr (by linarith))
      have h3 : Continuous fun h : ℝ => |h - z k| := by fun_prop
      exact (h3.continuousAt.eventually (lt_mem_nhds h2)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ h in 𝓝[>] (z i + m i), h < z j := (gt_mem_nhds (by linarith [hm j])).filter_mono nhdsWithin_le_nhds
  obtain ⟨h, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have h5 : z i + m i < h := h5
  have h6 : z i < h := by linarith [hm i]
  refine ⟨h, h3, h6, h4, ?_⟩
  have h7 := Real.one_lt_exp_iff.2 (between_open h3 hm h6 h4)
  nlinarith [Real.pi_pos]

end between

/-! ## 5. The force -/

/-- The force of what stands between, read from the angle round the axis. -/
def push {κ : Type*} [Fintype κ] (m z : κ → ℝ) (h : ℝ) : ℝ := (Real.exp (gap m z h) - 1) / 4

/-- The exact force between two holes of the masses `a`, `b` at the distance `d`. -/
def force (a b d : ℝ) : ℝ := a * b / (d ^ 2 - (a + b) ^ 2)

theorem two_gap {m z : Fin 2 → ℝ} {h : ℝ} (h0 : z 0 < h) (h1 : h < z 1) : gap m z h = pair (m 0) (m 1) (z 1 - z 0) := by
  rw [gap]
  simp only [Fin.sum_univ_two]
  rw [if_neg (by rintro ⟨-, h3⟩; linarith), if_pos ⟨h0, h1⟩, if_neg (by rintro ⟨h3, -⟩; linarith), if_neg (by rintro ⟨h3, -⟩; linarith)]
  ring

/-- **The exact force between two black holes at rest is `m₀ m₁/(d² − (m₀ + m₁)²)`.** -/
theorem two_push {m z : Fin 2 → ℝ} {h : ℝ} (hm : ∀ i, 0 < m i) (hh : ∀ i, m i < |h - z i|) (h0 : z 0 < h) (h1 : h < z 1) : push m z h = force (m 0) (m 1) (z 1 - z 0) := by
  have a0 := hh 0
  have a1 := hh 1
  rw [abs_of_pos (by linarith)] at a0
  rw [abs_of_neg (by linarith)] at a1
  have p0 := hm 0
  have p1 := hm 1
  have d1 : 0 < (z 1 - z 0) ^ 2 - (m 0 + m 1) ^ 2 := by nlinarith
  have d2 : 0 < (z 1 - z 0) ^ 2 - (m 0 - m 1) ^ 2 := by nlinarith [mul_pos p0 p1]
  rw [push, two_gap h0 h1, pair, Real.exp_log (div_pos d2 d1), force]
  field_simp
  ring

/-- The angle between two holes is the cross-ratio of the four ends of their rods. -/
theorem cross_ratio {m z : Fin 2 → ℝ} {h : ℝ} (hm : ∀ i, 0 < m i) (hh : ∀ i, m i < |h - z i|) (h0 : z 0 < h) (h1 : h < z 1) :
    Real.exp (gap m z h) = ((z 1 - m 1) - (z 0 - m 0)) * ((z 1 + m 1) - (z 0 + m 0)) / (((z 1 - m 1) - (z 0 + m 0)) * ((z 1 + m 1) - (z 0 - m 0))) := by
  have a0 := hh 0
  have a1 := hh 1
  rw [abs_of_pos (by linarith)] at a0
  rw [abs_of_neg (by linarith)] at a1
  have p0 := hm 0
  have p1 := hm 1
  have d1 : 0 < (z 1 - z 0) ^ 2 - (m 0 + m 1) ^ 2 := by nlinarith
  have d2 : 0 < (z 1 - z 0) ^ 2 - (m 0 - m 1) ^ 2 := by nlinarith [mul_pos p0 p1]
  rw [two_gap h0 h1, pair, Real.exp_log (div_pos d2 d1)]
  congr 1 <;> ring

/-- **Far apart it is Newton's**: `d² F → m₀ m₁`. -/
theorem newton_far (a b : ℝ) : Tendsto (fun d => d ^ 2 * force a b d) atTop (𝓝 (a * b)) := by
  have h1 : Tendsto (fun d : ℝ => (a + b) ^ 2 / d ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun d : ℝ => a * b / (1 - (a + b) ^ 2 / d ^ 2)) atTop (𝓝 (a * b / (1 - 0))) := tendsto_const_nhds.div (tendsto_const_nhds.sub h1) (by norm_num)
  rw [sub_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' := hd.ne'
  rw [force, mul_div_assoc', show 1 - (a + b) ^ 2 / d ^ 2 = (d ^ 2 - (a + b) ^ 2) / d ^ 2 by field_simp, div_div_eq_mul_div, mul_comm]

/-- It is always more than Newton's. -/
theorem above_newton {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : a + b < d) : a * b / d ^ 2 < force a b d := by
  have h1 : 0 < d ^ 2 - (a + b) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left (mul_pos ha hb) h1 (by nlinarith [sq_pos_of_pos (add_pos ha hb)])

/-- **It passes every bound as the two horizons come together.** -/
theorem blows_up {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Tendsto (force a b) (𝓝[>] (a + b)) atTop := by
  have h1 : Tendsto (fun d : ℝ => d ^ 2 - (a + b) ^ 2) (𝓝[>] (a + b)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun d : ℝ => d ^ 2 - (a + b) ^ 2 := by fun_prop
      have h2 := (this.tendsto (a + b)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (a + b)))
      rwa [sub_self] at h2
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have hd : a + b < d := hd
      show (0 : ℝ) < d ^ 2 - (a + b) ^ 2
      nlinarith
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (mul_pos ha hb)
  exact h2.congr fun d => by rw [force, div_eq_mul_inv]; rfl

end RH.ShrinkingPair.TwoHoles

end

#print axioms RH.ShrinkingPair.TwoHoles.holes_empty
#print axioms RH.ShrinkingPair.TwoHoles.one_hole
#print axioms RH.ShrinkingPair.TwoHoles.axis_angle
#print axioms RH.ShrinkingPair.TwoHoles.outside_closes
#print axioms RH.ShrinkingPair.TwoHoles.between_open
#print axioms RH.ShrinkingPair.TwoHoles.nobody_rests
#print axioms RH.ShrinkingPair.TwoHoles.two_push
#print axioms RH.ShrinkingPair.TwoHoles.cross_ratio
#print axioms RH.ShrinkingPair.TwoHoles.newton_far
#print axioms RH.ShrinkingPair.TwoHoles.blows_up
