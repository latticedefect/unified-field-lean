import Vendor.Whole.Jan01.ShrinkingPair.Weyl
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# Rods on the axis: every collection whose weights add up to nothing is an exact solution

Tom, 2027-01-01: "now go after two slow bodies". On the metric of `Weyl.lean`. A point `β` of the axis is the end of a half line, with the potential `L β = log(R − (z − β))`, `R` the distance from `β`. A black hole is two ends with the weights `½` and `−½` (`TwoHoles.lean`).

* **`slope_S`**: for a pair of ends one function, `S = R R' + (z − β)(z − β') + ρ²`, has in its logarithm the products of the slopes of the two potentials.
* **`ends_empty`**: so for ends of any number, places and weights `c`, `Σ c = 0`, the potential `Σ c L` and `γ = −Σ Σ c c' log S` make an exact solution of Einstein's vacuum equations everywhere off the axis.

**Triviality check.** Known (Israel and Khan, 1964; the functions `L` are the solitons of Belinski and Zakharov). The proof is two identities in `R² = ρ² + (z − β)²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Rods

open Filter Topology RH.GravityLaw RH.ShrinkingPair.Weyl

/-! ## 1. One end of a rod, and a pair of ends -/

/-- The distance from the point `β` of the axis. -/
def R (β : ℝ) (w : ℝ × ℝ) : ℝ := √(w.1 ^ 2 + (w.2 - β) ^ 2)

/-- The potential of a half line of the axis that ends at `β`. -/
def L (β : ℝ) (w : ℝ × ℝ) : ℝ := Real.log (R β w - (w.2 - β))

/-- The function of a pair of ends from which `γ` is made. -/
def S (β β' : ℝ) (w : ℝ × ℝ) : ℝ := R β w * R β' w + (w.2 - β) * (w.2 - β') + w.1 ^ 2

section one
variable (β β' : ℝ) {w : ℝ × ℝ}

theorem R_sq (w : ℝ × ℝ) : R β w ^ 2 = w.1 ^ 2 + (w.2 - β) ^ 2 := Real.sq_sqrt (by positivity)

theorem R_nonneg (w : ℝ × ℝ) : 0 ≤ R β w := Real.sqrt_nonneg _

theorem R_pos (h : 0 < w.1) : 0 < R β w := Real.sqrt_pos.2 (by positivity)

theorem abs_lt_R (h : 0 < w.1) : |w.2 - β| < R β w := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos h])

theorem end_pos (h : 0 < w.1) : 0 < R β w - (w.2 - β) := by linarith [abs_lt_R β h, le_abs_self (w.2 - β)]

theorem S_pos (h : 0 < w.1) : 0 < S β β' w := by
  have h1 := abs_lt_R β h
  have h2 := abs_lt_R β' h
  have h3 : |(w.2 - β) * (w.2 - β')| ≤ R β w * R β' w := by rw [abs_mul]; exact mul_le_mul h1.le h2.le (abs_nonneg _) (R_nonneg β w)
  have h4 := neg_abs_le ((w.2 - β) * (w.2 - β'))
  unfold S
  nlinarith [sq_pos_of_pos h]

/-- A function of the meridian with slopes `A` and `B` at `w`. -/
def Slope (F : ℝ × ℝ → ℝ) (A B : ℝ) (w : ℝ × ℝ) : Prop := HasFDerivAt F (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) w

theorem Slope.pr {F : ℝ × ℝ → ℝ} {A B : ℝ} (h : Slope F A B w) : pr F w = A := by rw [Weyl.pr, HasFDerivAt.fderiv h]; simp
theorem Slope.pz {F : ℝ × ℝ → ℝ} {A B : ℝ} (h : Slope F A B w) : pz F w = B := by rw [Weyl.pz, HasFDerivAt.fderiv h]; simp

theorem Slope.of {F : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivAt F D w) {A B : ℝ} (hA : D (1, 0) = A) (hB : D (0, 1) = B) : Slope F A B w := by
  refine h.congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
  have e : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, hA, hB]
  simp [mul_comm]

theorem slope_R (h : 0 < w.1) : Slope (R β) (w.1 / R β w) ((w.2 - β) / R β w) w := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2 + (w.2 - β) ^ 2) _ w := ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).pow 2).add (((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).sub_const β).pow 2)
  have h2 := h1.sqrt (by positivity)
  have hR := (R_pos β h).ne'
  have e : √(w.1 ^ 2 + (w.2 - β) ^ 2) = R β w := rfl
  refine Slope.of h2 ?_ ?_ <;> rw [e] <;> simp <;> field_simp

theorem slope_L (h : 0 < w.1) : Slope (L β) ((1 + (w.2 - β) / R β w) / w.1) (-(1 / R β w)) w := by
  have hR := (R_pos β h).ne'
  have hE := (end_pos β h).ne'
  have h0 := h.ne'
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => R β w - (w.2 - β)) _ w := HasFDerivAt.sub (slope_R β h) ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).sub_const β)
  have hs := R_sq β w
  refine Slope.of (h1.log hE) ?_ ?_
  · simp
    field_simp
    linear_combination -hs
  · simp
    field_simp
    ring

/-- **The slopes of `log S`**: products of those of the two ends. -/
theorem slope_S (h : 0 < w.1) : Slope (fun w => Real.log (S β β' w)) ((R β w * R β' w - (w.2 - β) * (w.2 - β') + w.1 ^ 2) / (w.1 * (R β w * R β' w))) (((w.2 - β) + (w.2 - β')) / (R β w * R β' w)) w := by
  have hR := (R_pos β h).ne'
  have hR' := (R_pos β' h).ne'
  have h0 := h.ne'
  have hS := (S_pos β β' h).ne'
  have hs := R_sq β w
  have hs' := R_sq β' w
  have hz : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w := hasFDerivAt_snd
  have hr : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w := hasFDerivAt_fst
  have h1 : HasFDerivAt (S β β') _ w := ((HasFDerivAt.mul (slope_R β h) (slope_R β' h)).add ((hz.sub_const β).mul (hz.sub_const β'))).add (hr.pow 2)
  refine Slope.of (h1.log hS) ?_ ?_
  · rw [eq_div_iff (mul_ne_zero h0 (mul_ne_zero hR hR'))]
    simp
    field_simp
    simp only [S]
    linear_combination (w.1 ^ 2 - R β' w ^ 2) * hs - (w.2 - β) ^ 2 * hs'
  · rw [eq_div_iff (mul_ne_zero hR hR')]
    simp
    field_simp
    simp only [S]
    linear_combination (w.2 - β') * hs + (w.2 - β) * hs'

theorem smooth_R (h : 0 < w.1) : ContDiffAt ℝ 2 (R β) w := by
  have h1 : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => w.1 ^ 2 + (w.2 - β) ^ 2) w := by fun_prop
  exact h1.sqrt (by positivity)

theorem smooth_L (h : 0 < w.1) : ContDiffAt ℝ 2 (L β) w := ((smooth_R β h).sub (contDiffAt_snd.sub contDiffAt_const)).log (end_pos β h).ne'

theorem smooth_S (h : 0 < w.1) : ContDiffAt ℝ 2 (fun w => Real.log (S β β' w)) w := by
  have h1 : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => (w.2 - β) * (w.2 - β')) w := by fun_prop
  have h2 : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => w.1 ^ 2) w := by fun_prop
  exact ((((smooth_R β h).mul (smooth_R β' h)).add h1).add h2).log (S_pos β β' h).ne'

/-- The second slopes of one end: its potential solves Laplace's equation. -/
theorem slope_two (h : 0 < w.1) : Slope (fun w => (1 + (w.2 - β) / R β w) / w.1) (-((w.2 - β) / R β w ^ 3) - (1 + (w.2 - β) / R β w) / w.1 ^ 2) (w.1 / R β w ^ 3) w ∧ Slope (fun w => -(1 / R β w)) (w.1 / R β w ^ 3) ((w.2 - β) / R β w ^ 3) w := by
  have hR := (R_pos β h).ne'
  have h0 := h.ne'
  have hs := R_sq β w
  have hz : HasFDerivAt (fun w : ℝ × ℝ => w.2 - β) (ContinuousLinearMap.snd ℝ ℝ ℝ) w := (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).sub_const β
  have hr : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w := hasFDerivAt_fst
  have hi : HasFDerivAt (fun w => (R β w)⁻¹) (-(R β w ^ 2)⁻¹ • ((w.1 / R β w) • ContinuousLinearMap.fst ℝ ℝ ℝ + ((w.2 - β) / R β w) • ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
    (hasDerivAt_inv hR).comp_hasFDerivAt w (slope_R β h)
  have hj : HasFDerivAt (fun w : ℝ × ℝ => w.1⁻¹) (-(w.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) w := (hasDerivAt_inv h0).comp_hasFDerivAt w hr
  constructor
  · have h1 : HasFDerivAt (fun w => (1 + (w.2 - β) * (R β w)⁻¹) * w.1⁻¹) _ w := ((hz.mul hi).const_add 1).mul hj
    have e : (fun w : ℝ × ℝ => (1 + (w.2 - β) / R β w) / w.1) = fun w => (1 + (w.2 - β) * (R β w)⁻¹) * w.1⁻¹ := by funext w; simp only [div_eq_mul_inv]
    rw [e]
    refine Slope.of h1 ?_ ?_
    · simp
      field_simp
      ring
    · simp
      field_simp
      linear_combination hs
  · have e : (fun w : ℝ × ℝ => -(1 / R β w)) = fun w => -(R β w)⁻¹ := by funext w; simp only [one_div]
    rw [e]
    refine Slope.of hi.neg ?_ ?_ <;> simp <;> field_simp

end one

/-! ## 2. Any number of ends whose weights add up to nothing -/

section ends
variable {ι : Type*} [Fintype ι] (c β : ι → ℝ)

/-- The potential of the ends, each with its weight. -/
def pot (w : ℝ × ℝ) : ℝ := ∑ k, c k * L (β k) w

/-- The function `γ` of the ends: one term for each pair. -/
def gam (w : ℝ × ℝ) : ℝ := -∑ k, ∑ l, c k * c l * Real.log (S (β k) (β l) w)

variable {c β} {w : ℝ × ℝ}

theorem slope_sum {κ : Type*} (s : Finset κ) {F : κ → ℝ × ℝ → ℝ} {A B : κ → ℝ} (a : κ → ℝ) (h : ∀ k ∈ s, Slope (F k) (A k) (B k) w) :
    Slope (fun w => ∑ k ∈ s, a k * F k w) (∑ k ∈ s, a k * A k) (∑ k ∈ s, a k * B k) w := by
  have h1 := HasFDerivAt.fun_sum fun k hk => HasFDerivAt.const_mul (h k hk) (a k)
  refine Slope.of h1 ?_ ?_ <;> simp [ContinuousLinearMap.sum_apply]

theorem slope_pot (h : 0 < w.1) : Slope (pot c β) (∑ k, c k * ((1 + (w.2 - β k) / R (β k) w) / w.1)) (∑ k, c k * -(1 / R (β k) w)) w := slope_sum _ c fun k _ => slope_L (β k) h

theorem smooth_pot (h : 0 < w.1) : ContDiffAt ℝ 2 (pot c β) w := ContDiffAt.sum fun k _ => contDiffAt_const.mul (smooth_L (β k) h)

theorem smooth_gam (h : 0 < w.1) : ContDiffAt ℝ 2 (gam c β) w := (ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => contDiffAt_const.mul (smooth_S (β k) (β l) h)).neg

theorem isOpen_off : IsOpen {w : ℝ × ℝ | 0 < w.1} := isOpen_lt continuous_const continuous_fst

theorem pot_harmonic (h : 0 < w.1) : lap (pot c β) w = 0 := by
  have h1 : pr (pot c β) =ᶠ[𝓝 w] fun w => ∑ k, c k * ((1 + (w.2 - β k) / R (β k) w) / w.1) := by
    filter_upwards [isOpen_off.mem_nhds h] with y hy using (slope_pot hy).pr
  have h2 : pz (pot c β) =ᶠ[𝓝 w] fun w => ∑ k, c k * -(1 / R (β k) w) := by
    filter_upwards [isOpen_off.mem_nhds h] with y hy using (slope_pot hy).pz
  have e1 : pr (pr (pot c β)) w = ∑ k, c k * (-((w.2 - β k) / R (β k) w ^ 3) - (1 + (w.2 - β k) / R (β k) w) / w.1 ^ 2) := by
    rw [Weyl.pr, h1.fderiv_eq]; exact (slope_sum _ c fun k _ => (slope_two (β k) h).1).pr
  have e2 : pz (pz (pot c β)) w = ∑ k, c k * ((w.2 - β k) / R (β k) w ^ 3) := by
    rw [Weyl.pz, h2.fderiv_eq]; exact (slope_sum _ c fun k _ => (slope_two (β k) h).2).pz
  rw [lap, e1, e2, (slope_pot h).pr, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 := h.ne'
  field_simp
  ring

theorem slope_gam (h : 0 < w.1) : pr (gam c β) w = -∑ k, ∑ l, c k * c l * ((R (β k) w * R (β l) w - (w.2 - β k) * (w.2 - β l) + w.1 ^ 2) / (w.1 * (R (β k) w * R (β l) w))) ∧
    pz (gam c β) w = -∑ k, ∑ l, c k * c l * (((w.2 - β k) + (w.2 - β l)) / (R (β k) w * R (β l) w)) := by
  have h1 : Slope (fun w => ∑ k, (1 : ℝ) * ∑ l, c k * c l * Real.log (S (β k) (β l) w)) _ _ w := slope_sum Finset.univ (fun _ => 1) fun k _ => slope_sum Finset.univ (fun l => c k * c l) fun l _ => slope_S (β k) (β l) h
  simp only [one_mul] at h1
  have h2 := Slope.of (HasFDerivAt.fun_neg h1) (A := -_) (B := -_) (by simp; rfl) (by simp; rfl)
  exact ⟨h2.pr, h2.pz⟩

/-- **Every collection of ends with weights that add up to nothing gives an exact solution of Einstein's vacuum equations**, everywhere off the axis. -/
theorem ends_empty (hc : ∑ k, c k = 0) : IsVacuum (weyl (pot c β) (gam c β)) (mer ⁻¹' {w | 0 < w.1}) := by
  refine (weyl_vacuum_iff isOpen_off (fun w hw => hw) (fun w hw => smooth_pot hw) fun w hw => smooth_gam hw).2 fun w hw => ⟨pot_harmonic hw, ?_, ?_⟩
  all_goals
    have hw : 0 < w.1 := hw
    have h0 := hw.ne'
    have hR : ∀ k, R (β k) w ≠ 0 := fun k => (R_pos (β k) hw).ne'
    have e1 : pr (pot c β) w = (∑ k, c k * ((w.2 - β k) / R (β k) w)) / w.1 := by
      rw [(slope_pot hw).pr, Finset.sum_div, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      have : ∀ k, c k * ((1 + (w.2 - β k) / R (β k) w) / w.1) - c k * ((w.2 - β k) / R (β k) w) / w.1 = c k * (1 / w.1) := fun k => by ring
      simp only [this, ← Finset.sum_mul, hc, zero_mul]
    have e2 : pz (pot c β) w = -∑ k, c k * (1 / R (β k) w) := by rw [(slope_pot hw).pz, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  · have z : ∑ k, ∑ l, c k * c l * (1 / w.1) = 0 := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero, zero_mul]
    rw [(slope_gam hw).1, e1, e2, neg_sq, div_pow, sq (∑ k, c k * ((w.2 - β k) / R (β k) w)), sq (∑ k, c k * (1 / R (β k) w)), Finset.sum_mul_sum, Finset.sum_mul_sum, ← sub_eq_zero]
    have e3 : w.1 * ((∑ k, ∑ l, c k * ((w.2 - β k) / R (β k) w) * (c l * ((w.2 - β l) / R (β l) w))) / w.1 ^ 2 - ∑ k, ∑ l, c k * (1 / R (β k) w) * (c l * (1 / R (β l) w))) =
        ∑ k, ∑ l, w.1 * (c k * ((w.2 - β k) / R (β k) w) * (c l * ((w.2 - β l) / R (β l) w)) / w.1 ^ 2 - c k * (1 / R (β k) w) * (c l * (1 / R (β l) w))) := by
      simp only [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e3, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← neg_zero, ← z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := hR k
    have h2 := hR l
    field_simp
    ring
  · rw [(slope_gam hw).2, e1, e2]
    have e3 : ∑ k, ∑ l, c k * c l * (((w.2 - β k) + (w.2 - β l)) / (R (β k) w * R (β l) w)) = 2 * ((∑ k, c k * ((w.2 - β k) / R (β k) w)) * ∑ k, c k * (1 / R (β k) w)) := by
      have s1 : (∑ k, c k * ((w.2 - β k) / R (β k) w)) * ∑ k, c k * (1 / R (β k) w) = ∑ k, ∑ l, c k * ((w.2 - β k) / R (β k) w) * (c l * (1 / R (β l) w)) := Finset.sum_mul_sum _ _ _ _
      have s2 : (∑ k, c k * ((w.2 - β k) / R (β k) w)) * ∑ k, c k * (1 / R (β k) w) = ∑ k, ∑ l, c l * ((w.2 - β l) / R (β l) w) * (c k * (1 / R (β k) w)) := by rw [s1, Finset.sum_comm]
      rw [two_mul]
      nth_rewrite 1 [s1]
      rw [s2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 := hR k
      have h2 := hR l
      field_simp
    rw [e3]
    field_simp

end ends

end RH.ShrinkingPair.Rods

end

#print axioms RH.ShrinkingPair.Rods.ends_empty
