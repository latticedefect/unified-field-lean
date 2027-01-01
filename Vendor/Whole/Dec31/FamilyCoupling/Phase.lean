import Vendor.Whole.Dec31.FamilyCoupling.Broken
import Vendor.Whole.Dec25.AbcStacking.Stacking
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# The phase of a turn: what it is, what cannot set it, and what would

Tom, 2026-12-31: "search the tree for what sets the phase"; "Prove it".

A turn has a weight `μ`: its fair part `Re μ`, its hand `Im μ`. `Broken.lean` leaves the phase of `μ` open. Once round the three colours it is `3 arg μ`.

**What the tree had**, used by name: `turn`, `restE`, `loop_product`, `closes_iff`, `re_cube`, `im_cube` (`RH.TurnCost`); `vol`, `koide_iff` (`Broken.lean`); the stacking peak `factor`, its handedness `hand` and its flow `factor_flow` (`RH.AbcStacking`). `mass_shell` at rest is the cubic
of `levelCurve`. The number `1/486` is chapter 7's second Koide relation (§7.3.4), Sage-checked against the masses to 0.28% there.

**What it is.**
* **`phase_is_ratio`**: with `E₈`'s coupling at the Higgs value `t` beside a fair part `f` the weight is `f + it`, and the tangent of its phase is `t/f`.
* **`levels_are_stack`**: the stacking peak of the three levels is `3 μ̄`; `hand_of_levels`: their handedness is `6√3 Im μ³`. So the phase of a turn is the phase of three layers `ABC`.
* **`phase_is_j`**: the three levels are the roots of `x³ − 3|μ|² x − 2 Re μ³` (`levels_roots`), and the curve `y² =` that cubic has `c₄³ sin²(3 arg μ) = 1728 Δ`: its invariant is `j = 1728 / sin²(3 arg μ)`. Two equal masses are the cusp.

**What cannot set it.**
* `koide_iff` has no phase in it.
* **`fair_cost_two_equal`**: let a cost depend on the phase through `Re μ³`, the first quantity that neither the names of the colours nor the exchange of the two hands changes (`fair_quantity`). Wherever such a cost is least or greatest in the phase, two of the three levels agree, or the cost
  stands still in `Re μ³` itself there.
* **`flow_moves`**: under the flow of a closed universe's faces the cotangent of the round of the stacking peak changes at the rate `4 |F|⁴ / Im F³`, which is never zero while the three differ. That flow holds no phase but the ones with two equal.

**What would.**
* **`hand_cost`**: a cost `A Re μ³ + B Im μ³` is least or greatest only where the round has the tangent `B/A`. So a hand in the cost sets the phase, and the phase says how large the hand is.
* **`product_of_roots`**, **`kappa_of_phase`**: with Koide's rule the product of the three roots over the cube of their sum is `(cos(3 arg μ)/√2 − ½)/27`. So one more relation between the masses is the phase. **`kappa_iff`**: chapter 7's `1/486` is `cos(3 arg μ) = 5√2/9`; `massless_iff`: a massless
  lightest one is `cos(3 arg μ) = √2/2`.

**What it teaches.** The phase is the shape of the triple of masses, as `j` is the shape of a curve. Everything fair ends where two masses are equal, so three different ones are the mark of a hand, and the size of the hand is what is to be found.

**Triviality check.** `phase_is_j` is the discriminant of a cubic by its trigonometric roots. `fair_cost_two_equal` is that `cos` stands still where `sin` is zero. New is that these are one phase, with the stacking and with `E₈`'s coupling.

**What is not here.** The value. Measured, for e, μ, τ, a round is 0.66667 radians; `cos(3 arg μ) = 5√2/9` gives 0.66701, which misses `m_μ/m_e` by 0.65% (checked in numbers, not in Lean). A cost of nature with a hand in it. That a cost must depend on `Re μ³` in a way that never stands still.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FamilyCoupling

open Finset Matrix Complex RH.TurnCost RH.TurnHand

/-! ### What it is -/

/-- **The phase is the ratio of `E₈`'s part to the fair part.** -/
theorem phase_is_ratio (f t : ℝ) : turn (f : ℂ) + I • vol (fun _ => (t : ℂ)) = turn ⟨f, t⟩ ∧ Real.tan (arg ⟨f, t⟩) = t / f := by
  refine ⟨?_, by rw [Complex.tan_arg]⟩
  have h : (⟨f, t⟩ : ℂ) = f + t * I := by apply Complex.ext <;> simp
  rw [h]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [vol, turn] <;> ring

/-- The cube of a weight from its size and its phase. -/
theorem cube_polar (μ : ℂ) : (μ ^ 3).re = ‖μ‖ ^ 3 * Real.cos (3 * arg μ) ∧ (μ ^ 3).im = ‖μ‖ ^ 3 * Real.sin (3 * arg μ) := by
  have h : μ ^ 3 = ((‖μ‖ ^ 3 : ℝ) : ℂ) * cexp ((3 * arg μ : ℝ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I μ]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  constructor
  · rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **The stacking peak of the three levels is the weight of the turn**, three times and conjugate. -/
theorem levels_are_stack (μ : ℂ) : RH.AbcStacking.factor (restE μ 0) (restE μ 1) (restE μ 2) = 3 * (starRingEnd ℂ) μ := by
  have h := sq3
  rw [restE_zero, restE_one, restE_two]
  apply Complex.ext
  · rw [RH.AbcStacking.factor_re]; simp; ring
  · rw [RH.AbcStacking.factor_im]; simp; linear_combination (-μ.im) * h

/-- Their handedness is the hand of one round. -/
theorem hand_of_levels (μ : ℂ) : RH.AbcStacking.hand (restE μ 0) (restE μ 1) (restE μ 2) = 6 * √3 * (μ ^ 3).im := loop_product μ

/-- The three levels are the roots of one cubic. -/
theorem levels_roots (μ : ℂ) (x : ℝ) : (x - restE μ 0) * (x - restE μ 1) * (x - restE μ 2) = x ^ 3 - 3 * normSq μ * x - 2 * (μ ^ 3).re := by
  have h := sq3
  rw [restE_zero, restE_one, restE_two, normSq_apply, re_cube]
  linear_combination (-(x - 2 * μ.re) * μ.im ^ 2) * h

/-- The curve `y² = x³ − 3|μ|² x − 2 Re μ³` through the three levels. -/
def levelCurve (μ : ℂ) : WeierstrassCurve ℝ := ⟨0, 0, 0, -3 * normSq μ, -2 * (μ ^ 3).re⟩

/-- **The phase is the invariant of a curve**: `c₄³ sin² = 1728 Δ`, so `j = 1728 / sin²(3 arg μ)`. -/
theorem phase_is_j (μ : ℂ) : (levelCurve μ).c₄ ^ 3 * Real.sin (3 * arg μ) ^ 2 = 1728 * (levelCurve μ).Δ := by
  have c := (cube_polar μ).1
  have s := Real.sin_sq_add_cos_sq (3 * arg μ)
  simp only [levelCurve, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [c, normSq_eq_norm_sq]
  linear_combination (2985984 * ‖μ‖ ^ 6) * s

/-! ### What cannot set it -/

/-- `Re μ³` does not see the names of the colours or the exchange of the two hands; `Im μ³` changes sign with the hands. -/
theorem fair_quantity (μ : ℂ) : (μ * om) ^ 3 = μ ^ 3 ∧ (((starRingEnd ℂ) μ) ^ 3).re = (μ ^ 3).re ∧ (((starRingEnd ℂ) μ) ^ 3).im = -(μ ^ 3).im := by
  refine ⟨by rw [mul_pow, om_cube, mul_one], ?_, ?_⟩
  · rw [← map_pow, conj_re]
  · rw [← map_pow, conj_im]

/-- A weight of the size `m` with the phase `δ`. -/
def weight (m δ : ℝ) : ℂ := (m : ℂ) * cexp (δ * I)

theorem weight_cube (m δ : ℝ) : (weight m δ ^ 3).re = m ^ 3 * Real.cos (3 * δ) ∧ (weight m δ ^ 3).im = m ^ 3 * Real.sin (3 * δ) := by
  have h : weight m δ ^ 3 = ((m ^ 3 : ℝ) : ℂ) * cexp ((3 * δ : ℝ) * I) := by
    rw [weight, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  constructor
  · rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem deriv_cos3 (δ : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (3 * x)) (-(3 * Real.sin (3 * δ))) δ := by
  have h := ((hasDerivAt_id δ).const_mul (3 : ℝ)).cos
  exact h.congr_deriv (by simp; ring)

theorem deriv_sin3 (δ : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (3 * x)) (3 * Real.cos (3 * δ)) δ := by
  have h := ((hasDerivAt_id δ).const_mul (3 : ℝ)).sin
  exact h.congr_deriv (by simp; ring)

/-- **A fair cost ends with two equal masses**: where a cost `g (Re μ³)` is least or greatest in the phase, two levels agree, unless `g` itself stands still there. -/
theorem fair_cost_two_equal {g : ℝ → ℝ} {g' m δ : ℝ} (hg : HasDerivAt g g' (weight m δ ^ 3).re) (h0 : g' ≠ 0) (h : IsLocalExtr (fun x => g (weight m x ^ 3).re) δ) :
    restE (weight m δ) 0 = restE (weight m δ) 1 ∨ restE (weight m δ) 1 = restE (weight m δ) 2 ∨ restE (weight m δ) 2 = restE (weight m δ) 0 := by
  rw [← closes_iff, (weight_cube m δ).2]
  have d : HasDerivAt (fun x => (weight m x ^ 3).re) (m ^ 3 * -(3 * Real.sin (3 * δ))) δ := by
    simp only [(weight_cube m _).1]
    exact (deriv_cos3 δ).const_mul _
  have k := h.hasDerivAt_eq_zero (hg.comp δ d)
  have k' := (mul_eq_zero.1 k).resolve_left h0
  linarith

/-- **The flow of a closed universe holds no phase**: the cotangent of the round changes at the rate `4|F|⁴ / Im F³`. -/
theorem flow_moves {p q r : ℝ → ℝ} {t : ℝ} (h : RH.HalphenFlow.Halphen p q r t) :
    let F := fun s => RH.AbcStacking.factor (p s) (q s) (r s)
    (F t ^ 3).im ≠ 0 → HasDerivAt (fun s => (F s ^ 3).re / (F s ^ 3).im) (4 * normSq (F t) ^ 2 / (F t ^ 3).im) t ∧ 4 * normSq (F t) ^ 2 / (F t ^ 3).im ≠ 0 := by
  intro F hi
  have d : HasDerivAt (fun s => F s ^ 3) (3 * F t ^ 2 * (-(4 / 3) * ((p t + q t + r t : ℝ) : ℂ) * F t + 4 / 3 * (starRingEnd ℂ) (F t) ^ 2)) t := by
    have k := (RH.AbcStacking.factor_flow h).fun_pow 3
    exact k.congr_deriv (by simp [F])
  have e : 3 * F t ^ 2 * (-(4 / 3) * ((p t + q t + r t : ℝ) : ℂ) * F t + 4 / 3 * (starRingEnd ℂ) (F t) ^ 2) =
      ((-(4 * (p t + q t + r t)) : ℝ) : ℂ) * F t ^ 3 + ((4 * normSq (F t) ^ 2 : ℝ) : ℂ) := by
    have n : (normSq (F t) : ℂ) = F t * (starRingEnd ℂ) (F t) := (Complex.mul_conj _).symm
    push_cast; rw [n]; ring
  rw [e] at d
  have dr : HasDerivAt (fun s => (F s ^ 3).re) (-(4 * (p t + q t + r t)) * (F t ^ 3).re + 4 * normSq (F t) ^ 2) t := by
    have k := (Complex.reCLM.hasFDerivAt (x := F t ^ 3)).comp_hasDerivAt t d
    refine k.congr_deriv ?_
    rw [Complex.reCLM_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have di : HasDerivAt (fun s => (F s ^ 3).im) (-(4 * (p t + q t + r t)) * (F t ^ 3).im) t := by
    have k := (Complex.imCLM.hasFDerivAt (x := F t ^ 3)).comp_hasDerivAt t d
    refine k.congr_deriv ?_
    rw [Complex.imCLM_apply, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  have f0 : F t ≠ 0 := fun z => hi (by rw [z]; simp)
  refine ⟨(dr.fun_div di hi).congr_deriv ?_, div_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 (normSq_pos.2 f0).ne')) hi⟩
  field_simp
  ring

/-! ### What would -/

/-- **A cost with a hand sets the phase**: `A Re μ³ + B Im μ³` is least or greatest only where `A sin(3δ) = B cos(3δ)`. -/
theorem hand_cost {A B m δ : ℝ} (hm : m ≠ 0) (h : IsLocalExtr (fun x => A * (weight m x ^ 3).re + B * (weight m x ^ 3).im) δ) : A * Real.sin (3 * δ) = B * Real.cos (3 * δ) := by
  have d : HasDerivAt (fun x => A * (weight m x ^ 3).re + B * (weight m x ^ 3).im) (A * (m ^ 3 * -(3 * Real.sin (3 * δ))) + B * (m ^ 3 * (3 * Real.cos (3 * δ)))) δ := by
    simp only [(weight_cube m _).1, (weight_cube m _).2]
    exact (((deriv_cos3 δ).const_mul _).const_mul A).fun_add (((deriv_sin3 δ).const_mul _).const_mul B)
  have k := h.hasDerivAt_eq_zero d
  have m3 : 3 * m ^ 3 ≠ 0 := by positivity
  have e : 3 * m ^ 3 * (A * Real.sin (3 * δ) - B * Real.cos (3 * δ)) = 0 := by linear_combination -k
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left m3)

/-- The product of the three roots sees the phase only by `Re μ³`. -/
theorem product_of_roots (a : ℝ) (μ : ℂ) : ∏ j : Fin 3, (a + restE μ j) = a ^ 3 - 3 * a * normSq μ + 2 * (μ ^ 3).re := by
  have h := levels_roots μ (-a)
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  linear_combination -h

/-- The three levels add up to nothing, so the roots add up to `3a`. -/
theorem sum_of_roots (a : ℝ) (μ : ℂ) : ∑ j : Fin 3, (a + restE μ j) = 3 * a := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, restE_zero, restE_one, restE_two]
  ring

/-- **With Koide's rule the product of the roots is the phase.** -/
theorem kappa_of_phase {a : ℝ} {μ : ℂ} (ha : 0 < a) (hk : a ^ 2 = 2 * normSq μ) :
    (∏ j : Fin 3, (a + restE μ j)) / (∑ j : Fin 3, (a + restE μ j)) ^ 3 = (Real.cos (3 * arg μ) / √2 - 1 / 2) / 27 := by
  have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : (√2 : ℝ) ≠ 0 := by positivity
  have n : a = √2 * ‖μ‖ := by
    rw [normSq_eq_norm_sq] at hk
    refine (pow_left_inj₀ ha.le (by positivity) two_ne_zero).1 ?_
    rw [hk]; linear_combination (-‖μ‖ ^ 2) * s
  have m0 : ‖μ‖ ≠ 0 := fun z => ha.ne' (by rw [n, z, mul_zero])
  rw [product_of_roots, sum_of_roots, (cube_polar μ).1, normSq_eq_norm_sq, n]
  generalize Real.cos (3 * arg μ) = c
  generalize ‖μ‖ = x at m0
  have s3 : (√2 : ℝ) ^ 3 = 2 * √2 := by linear_combination √2 * s
  rw [div_eq_iff (by positivity)]
  rw [mul_pow, mul_pow, mul_pow, s3]
  field_simp
  linear_combination (0 : ℝ) * s

/-- **Chapter 7's second relation is a value of the phase.** -/
theorem kappa_iff {a : ℝ} {μ : ℂ} (ha : 0 < a) (hk : a ^ 2 = 2 * normSq μ) :
    (∏ j : Fin 3, (a + restE μ j)) / (∑ j : Fin 3, (a + restE μ j)) ^ 3 = 1 / 486 ↔ Real.cos (3 * arg μ) = 5 * √2 / 9 := by
  have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : (√2 : ℝ) ≠ 0 := by positivity
  rw [kappa_of_phase ha hk]
  constructor <;> intro h
  · have e : Real.cos (3 * arg μ) / √2 = 5 / 9 := by linarith
    rw [(div_eq_iff s0).1 e]; ring
  · rw [h, show 5 * √2 / 9 / √2 = (5 / 9 : ℝ) by field_simp]; norm_num

/-- **The lightest has no mass exactly at `cos = √2/2`.** -/
theorem massless_iff {a : ℝ} {μ : ℂ} (ha : 0 < a) (hk : a ^ 2 = 2 * normSq μ) : ∏ j : Fin 3, (a + restE μ j) = 0 ↔ Real.cos (3 * arg μ) = √2 / 2 := by
  have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : (√2 : ℝ) ≠ 0 := by positivity
  have k := kappa_of_phase ha hk
  have d : (∑ j : Fin 3, (a + restE μ j)) ^ 3 ≠ 0 := by rw [sum_of_roots]; positivity
  rw [div_eq_iff d] at k
  rw [k, mul_eq_zero, or_iff_left d]
  constructor <;> intro h
  · have e : Real.cos (3 * arg μ) / √2 = 1 / 2 := by linarith
    rw [(div_eq_iff s0).1 e]; ring
  · rw [h, show √2 / 2 / √2 = (1 / 2 : ℝ) by field_simp]; norm_num

end RH.FamilyCoupling
