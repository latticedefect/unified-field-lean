import Vendor.Whole.Jan01.PairWaves.Antenna
import Vendor.Whole.Jan01.PairWaves.Pair

/-!
# The energy that the wave of two bodies carries off

Tom, 2027-01-01: "Energy loss". `Pair.lean` has the wave of Kepler's pair from Einstein's first-order equations with the bodies as the source. Here is what it costs them.

**What is counted.** A stress that is kept in the metric `η + h` changes its energy at the rate `−½ ∫ T^{cd} ∂_t h_{cd}` (`WaveWeight.lean`, `stress_in_field`, for every metric). `given T` is that loss, with `h` the field that the stress itself sends out.

* **`given_sky`**: for every kept stress that repeats, over one period the loss is `(2π)⁻¹` times the square of what arrives far away, across the direction and without trace (`lam`), added up over the period and over the whole sky. Nothing is approximated: what the bodies lose is what the wave takes through the sky.
* **`given_nonneg`**: it is never a gain.
* **`pair_loss`**: for Kepler's pair at the distance `r`, in the mean over the orbit, it is `(32/5) (m₀m₁)² (m₀ + m₁)/r⁵`, with an error `C Ω³/r` for one constant `C` and every `r ≥ 1`. **`pair_loss_limit`**: so `r⁵` times the loss tends to `(32/5) (m₀m₁)² (m₀ + m₁)`.

**What it teaches.** In each component of the stress the loss is that of a scalar antenna (`radiates`), with the signs of the metric: those of energy and momentum count against the others. That the sum is not negative is the conservation of the stress and nothing else.

**Triviality check.** `32/5` is known (Peters and Mathews, 1963), and so is Einstein's `1/5`. Here they come from `einstein_with_source` with Newton's bodies as the source, strings included, and with a bound for the error.

**What it is not.** The stress is the one that Newton's force keeps, so the loss is a rate and the orbit does not shrink in this file (`Inspiral.lean`, and `Spiral.lean` from the bodies' own motion). The first-order field is used in the law of the second order, as it must be for the loss to begin with. That the same energy is what the wave bends space by is in `WaveWeight.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised RH.ShrinkingPair RH.ColeyProblems
open scoped ContDiff

/-! ## 1. What a stress gives to its own field -/

/-- **What the stress loses**: `½ ∫ T^{cd} ∂_t h_{cd}`, `h` the field it sends out. -/
def given (T : MetricField 4) (t : ℝ) : ℝ := slice (fun q => (∑ c, ∑ d, sg c * sg d * T q c d * coordPartial 0 (fun q => unbar (sent T) q c d) q) / 2) t

/-- The trace of the stress. -/
def whole4 (T : MetricField 4) (q : Coord 4) : ℝ := ∑ c, sg c * T q c c

section gives
variable {T : MetricField 4} {P : ℝ}

theorem sg_sq (a : Fin 4) : sg a * sg a = 1 := by unfold sg; split_ifs <;> norm_num

theorem whole4_src (hT : Stress T) : Src (whole4 T) := Src.sum Finset.univ fun c _ => (hT.src c c).smul (sg c)

theorem whole4_ret (hT : Stress T) (q : Coord 4) : ∑ c, sg c * sent T q c c = 4 * Ret (whole4 T) q := by
  rw [show whole4 T = fun q => ∑ c, sg c * (fun q => T q c c) q from rfl, ret_sum Finset.univ sg (fun c _ => hT.src c c), Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by show sg c * (4 * Ret (fun q => T q c c) q) = _; ring

/-- The loss, component by component. -/
theorem given_parts (hT : Stress T) (t : ℝ) : given T t = 2 * (∑ x : Fin 4 × Fin 4, sg x.1 * sg x.2 * slice (fun q => T q x.1 x.2 * coordPartial 0 (Ret fun q => T q x.1 x.2) q) t) - slice (fun q => whole4 T q * coordPartial 0 (Ret (whole4 T)) q) t := by
  have sR : ∀ c d, ContDiff ℝ ∞ (Ret fun q => T q c d) := fun c d => ret_smooth (hT.src c d)
  have sW := ret_smooth (whole4_src hT)
  have d0 : ∀ c d q, coordPartial 0 (fun q => unbar (sent T) q c d) q = 4 * coordPartial 0 (Ret fun q => T q c d) q - (if c = d then sg c / 2 else 0) * (4 * coordPartial 0 (Ret (whole4 T)) q) := fun c d q => by
    have e : (fun q => unbar (sent T) q c d) = fun q => 4 * Ret (fun q => T q c d) q + (-((if c = d then sg c / 2 else 0) * 4)) * Ret (whole4 T) q := funext fun q => by
      show sent T q c d - (if c = d then sg c / 2 else 0) * ∑ c, sg c * sent T q c c = _
      rw [whole4_ret hT]; show 4 * Ret (fun q => T q c d) q - _ = _; ring
    have h1 := (sR c d).differentiable (by simp) q
    have h2 := sW.differentiable (by simp) q
    rw [e, coordPartial_add (h1.const_mul _) (h2.const_mul _), coordPartial_const_mul, coordPartial_const_mul]; ring
  have point : ∀ q, (∑ c, ∑ d, sg c * sg d * T q c d * coordPartial 0 (fun q => unbar (sent T) q c d) q) / 2 = (∑ x : Fin 4 × Fin 4, 2 * (sg x.1 * sg x.2) * (T q x.1 x.2 * coordPartial 0 (Ret fun q => T q x.1 x.2) q)) + -(whole4 T q * coordPartial 0 (Ret (whole4 T)) q) := fun q => by
    have a : ∀ c d, sg c * sg d * T q c d * coordPartial 0 (fun q => unbar (sent T) q c d) q = 2 * (2 * (sg c * sg d) * (T q c d * coordPartial 0 (Ret fun q => T q c d) q)) - (if c = d then 2 * (sg c * T q c d) * coordPartial 0 (Ret (whole4 T)) q else 0) := fun c d => by
      rw [d0]; split_ifs with h
      · subst h; linear_combination (-(2 * sg c * T q c c * coordPartial 0 (Ret (whole4 T)) q)) * sg_sq c
      · ring
    simp only [a, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
    have w : ∑ c, sg c * T q c c = whole4 T q := rfl
    rw [w]; ring
  have s1 : ∀ c d, Src fun q => T q c d * coordPartial 0 (Ret fun q => T q c d) q := fun c d => by
    have := (hT.src c d).mul (d_smooth (sR c d) 0); simpa only [mul_comm] using this
  have s2 : Src fun q => whole4 T q * coordPartial 0 (Ret (whole4 T)) q := by
    have := (whole4_src hT).mul (d_smooth sW 0); simpa only [mul_comm] using this
  have neg : Src fun q => -(whole4 T q * coordPartial 0 (Ret (whole4 T)) q) := by simpa using s2.smul (-1)
  rw [given, show (fun q => (∑ c, ∑ d, sg c * sg d * T q c d * coordPartial 0 (fun q => unbar (sent T) q c d) q) / 2) = _ from funext point,
    slice_add (Src.sum Finset.univ fun x _ => (s1 x.1 x.2).smul _) neg, slice_neg, slice_sum _ fun x _ => (s1 x.1 x.2).smul _, Finset.mul_sum, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  show ∫ y, 2 * (sg x.1 * sg x.2) * _ = _
  rw [integral_const_mul, slice]; ring

/-- What arrives of each component. -/
def signal (T : MetricField 4) (n : Coord 3) (t : ℝ) (a b : Fin 4) : ℝ := pulse (fun q => T q a b) n t

/-- **The stress is kept, so energy and momentum arrive only as the delay of the rest.** -/
theorem signal_kept (hT : Stress T) (n : Coord 3) (t : ℝ) (b : Fin 4) : signal T n t 0 b = -∑ i : Fin 3, n i * signal T n t i.succ b := by
  have k : ∀ q, coordPartial 0 (fun q => T q 0 b) q = ∑ i : Fin 3, coordPartial i.succ (fun q => T q i.succ b) q := fun q => by
    have h := hT.kept b q
    rw [Fin.sum_univ_succ] at h
    simp only [sg, if_true, Fin.succ_ne_zero, if_false, one_mul] at h; linarith
  show ∫ y, coordPartial 0 (fun q => T q 0 b) (ev (t + part n y) y) = _
  simp only [k]
  rw [integral_finsetSum _ fun i _ => lag_int ((hT.src i.succ b).d i.succ) n t, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => lag_space (hT.src i.succ b) n t i

theorem signal_symm (hT : Stress T) (n : Coord 3) (t : ℝ) (a b : Fin 4) : signal T n t a b = signal T n t b a := by
  rw [signal, signal, show (fun q => T q a b) = fun q => T q b a from funext fun q => (hT.symm q).apply b a]

theorem signal_whole (hT : Stress T) (n : Coord 3) (t : ℝ) : pulse (whole4 T) n t = ∑ c, sg c * signal T n t c c := by
  have e : ∀ q, coordPartial 0 (whole4 T) q = ∑ c, sg c * coordPartial 0 (fun q => T q c c) q := fun q => by
    rw [show whole4 T = fun q => ∑ c, sg c * T q c c from rfl, coordPartial_sum Finset.univ fun c _ => ((hT.src c c).diff q).const_mul _]
    exact Finset.sum_congr rfl fun c _ => coordPartial_const_mul _ _ _ _
  show ∫ y, coordPartial 0 (whole4 T) (ev (t + part n y) y) = _
  simp only [e]
  rw [integral_finsetSum _ fun c _ => (lag_int ((hT.src c c).d 0) n t).const_mul _]
  exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _

/-- **With the signs of the metric the sixteen components and the trace leave the part across the direction.** -/
theorem signal_lam (hT : Stress T) (n : Coord 3) (t : ℝ) : (∑ x : Fin 4 × Fin 4, sg x.1 * sg x.2 * signal T n t x.1 x.2 ^ 2) - (∑ c, sg c * signal T n t c c) ^ 2 / 2 = lam n fun i j => signal T n t i.succ j.succ := by
  have h0 := signal_kept hT n t 0
  have hj : ∀ j : Fin 3, signal T n t 0 j.succ = -∑ i : Fin 3, n i * signal T n t i.succ j.succ := fun j => signal_kept hT n t j.succ
  have s0 : ∀ j : Fin 3, signal T n t j.succ 0 = signal T n t 0 j.succ := fun j => signal_symm hT n t _ _
  have h10 := signal_symm hT n t (1 : Fin 3).succ (0 : Fin 3).succ
  have h20 := signal_symm hT n t (2 : Fin 3).succ (0 : Fin 3).succ
  have h21 := signal_symm hT n t (2 : Fin 3).succ (1 : Fin 3).succ
  simp only [Fintype.sum_prod_type, lam, Fin.sum_univ_succ (n := 3), s0, hj, h0]
  simp only [sg, if_true, Fin.succ_ne_zero, if_false, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- **What the bodies lose is what the wave takes through the sky.** -/
theorem given_sky (hT : Stress T) (hP : 0 < P) (hp : ∀ a b, Turns P fun q => T q a b) :
    ∫ t in (0 : ℝ)..P, given T t = (2 * Real.pi)⁻¹ * sky fun n => ∫ t in (0 : ℝ)..P, lam n fun i j => signal T n t i.succ j.succ := by
  have sR : ∀ c d, ContDiff ℝ ∞ (Ret fun q => T q c d) := fun c d => ret_smooth (hT.src c d)
  have sW := ret_smooth (whole4_src hT)
  have hw : Turns P (whole4 T) := fun q => Finset.sum_congr rfl fun c _ => by rw [show T (q + P • Pi.single 0 1) c c = T q c c from hp c c q]
  have s1 : ∀ c d, Src fun q => T q c d * coordPartial 0 (Ret fun q => T q c d) q := fun c d => by
    have := (hT.src c d).mul (d_smooth (sR c d) 0); simpa only [mul_comm] using this
  have s2 : Src fun q => whole4 T q * coordPartial 0 (Ret (whole4 T)) q := by
    have := (whole4_src hT).mul (d_smooth sW 0); simpa only [mul_comm] using this
  have i1 : ∀ x : Fin 4 × Fin 4, IntervalIntegrable (fun t => sg x.1 * sg x.2 * slice (fun q => T q x.1 x.2 * coordPartial 0 (Ret fun q => T q x.1 x.2) q) t) volume 0 P := fun x => (continuous_const.mul (slice_cont (s1 x.1 x.2))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => slice (fun q => whole4 T q * coordPartial 0 (Ret (whole4 T)) q) t) volume 0 P := (slice_cont s2).intervalIntegrable _ _
  simp only [given_parts hT]
  have k0 : Continuous fun t => 2 * ∑ x : Fin 4 × Fin 4, sg x.1 * sg x.2 * slice (fun q => T q x.1 x.2 * coordPartial 0 (Ret fun q => T q x.1 x.2) q) t := continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul (slice_cont (s1 x.1 x.2)))
  rw [intervalIntegral.integral_sub (k0.intervalIntegrable _ _) i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun x _ => i1 x]
  simp only [intervalIntegral.integral_const_mul]
  simp only [fun x : Fin 4 × Fin 4 => radiates (hT.src x.1 x.2) hP (hp x.1 x.2)]
  rw [radiates (whole4_src hT) hP hw]
  have dc : ∀ c d, Continuous (dose (fun q => T q c d) P) := fun c d => dose_cont (hT.src c d)
  have dw : Continuous (dose (whole4 T) P) := dose_cont (whole4_src hT)
  have e : (fun n => ∫ t in (0 : ℝ)..P, lam n fun i j => signal T n t i.succ j.succ) = fun n => (∑ x : Fin 4 × Fin 4, sg x.1 * sg x.2 * dose (fun q => T q x.1 x.2) P n) + -(1 / 2) * dose (whole4 T) P n := funext fun n => by
    have c1 : ∀ c d, Continuous fun t => signal T n t c d ^ 2 := fun c d => ((pulse_continuous (hT.src c d)).comp (continuous_const.prodMk continuous_id)).pow 2
    have c2 : Continuous fun t => pulse (whole4 T) n t ^ 2 := ((pulse_continuous (whole4_src hT)).comp (continuous_const.prodMk continuous_id)).pow 2
    have l : ∀ t, lam n (fun i j => signal T n t i.succ j.succ) = (∑ x : Fin 4 × Fin 4, sg x.1 * sg x.2 * signal T n t x.1 x.2 ^ 2) + -(1 / 2) * pulse (whole4 T) n t ^ 2 := fun t => by rw [← signal_lam hT, signal_whole hT]; ring
    simp only [l]
    have k3 : ∀ x : Fin 4 × Fin 4, Continuous fun t => sg x.1 * sg x.2 * signal T n t x.1 x.2 ^ 2 := fun x => continuous_const.mul (c1 x.1 x.2)
    have k1 : Continuous fun t => ∑ x : Fin 4 × Fin 4, sg x.1 * sg x.2 * signal T n t x.1 x.2 ^ 2 := continuous_finsetSum _ fun x _ => k3 x
    have k2 : Continuous fun t => -(1 / 2 : ℝ) * pulse (whole4 T) n t ^ 2 := continuous_const.mul c2
    rw [intervalIntegral.integral_add (k1.intervalIntegrable _ _) (k2.intervalIntegrable _ _), intervalIntegral.integral_finsetSum fun x _ => (k3 x).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_const_mul]; rfl
  have k4 : Continuous fun n => ∑ x : Fin 4 × Fin 4, sg x.1 * sg x.2 * dose (fun q => T q x.1 x.2) P n := continuous_finsetSum _ fun x _ => continuous_const.mul (dc x.1 x.2)
  have k5 : Continuous fun n => -(1 / 2 : ℝ) * dose (whole4 T) P n := continuous_const.mul dw
  rw [e, sky_add k4 k5, sky_sum _ _ fun x _ => dc x.1 x.2, sky_mul, mul_add, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_inv, mul_inv, show (4 : ℝ)⁻¹ = 2⁻¹ * 2⁻¹ by norm_num]; ring
  · rw [mul_inv, mul_inv]; ring

/-- **It is never a gain.** -/
theorem given_nonneg (hT : Stress T) (hP : 0 < P) (hp : ∀ a b, Turns P fun q => T q a b) : 0 ≤ ∫ t in (0 : ℝ)..P, given T t := by
  rw [given_sky hT hP hp]
  refine mul_nonneg (by positivity) (integral_nonneg fun n => ?_)
  exact intervalIntegral.integral_nonneg hP.le fun t _ => lam_nonneg (dir_sq_sum n) fun i j => signal_symm hT _ t _ _
end gives

/-! ## 2. Two stresses that are near -/

/-- What `lam` can change. -/
theorem lam_near {n : Coord 3} (hn : ∑ a, n a ^ 2 = 1) {M E : Fin 3 → Fin 3 → ℝ} {α ε : ℝ} (hM : ∀ i j, |M i j| ≤ α) (hE : ∀ i j, |E i j| ≤ ε) :
    |lam n (fun i j => M i j + E i j) - lam n M| ≤ 135 * (2 * α * ε + ε ^ 2) := by
  have a0 : 0 ≤ α := (abs_nonneg _).trans (hM 0 0)
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hE 0 0)
  have n1 : ∀ i, |n i| ≤ 1 := fun i => by
    rw [← sq_le_one_iff_abs_le_one, ← hn]; exact Finset.single_le_sum (f := fun a => n a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  have sum3 : ∀ {g : Fin 3 → ℝ} {b : ℝ}, (∀ i, |g i| ≤ b) → |∑ i, g i| ≤ 3 * b := fun {g b} h => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans (by simp))
  -- a linear part, and the change of its square
  have sq : ∀ {x y L : ℝ}, 0 ≤ L → |x| ≤ L * α → |y| ≤ L * ε → |(x + y) ^ 2 - x ^ 2| ≤ L ^ 2 * (2 * α * ε + ε ^ 2) := fun {x y L} hL hx hy => by
    rw [show (x + y) ^ 2 - x ^ 2 = y * (2 * x + y) by ring, abs_mul]
    have h2 : |2 * x + y| ≤ 2 * (L * α) + L * ε := (abs_add_le _ _).trans (by rw [abs_mul, abs_two]; linarith)
    exact (mul_le_mul hy h2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have r : ∀ (F : Fin 3 → Fin 3 → ℝ) (b : ℝ), (∀ i j, |F i j| ≤ b) → 0 ≤ b → (∀ i, |∑ j, F i j * n j| ≤ 3 * b) ∧ |∑ i, ∑ j, n i * F i j * n j| ≤ 9 * b ∧ |∑ i, F i i| ≤ 3 * b := fun F b hF b0 => by
    refine ⟨fun i => sum3 fun j => ?_, ?_, sum3 fun i => hF i i⟩
    · rw [abs_mul]; exact (mul_le_mul (hF i j) (n1 j) (abs_nonneg _) b0).trans (le_of_eq (mul_one _))
    · rw [show (9 : ℝ) * b = 3 * (3 * b) by ring]
      refine sum3 fun i => sum3 fun j => ?_
      rw [abs_mul, abs_mul]
      exact (mul_le_mul ((mul_le_mul (n1 i) (hF i j) (abs_nonneg _) zero_le_one)) (n1 j) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨m1, m2, m3⟩ := r M α hM a0
  obtain ⟨g1, g2, g3⟩ := r E ε hE e0
  have t1 : |∑ i, ∑ j, ((M i j + E i j) ^ 2 - M i j ^ 2)| ≤ 3 * (3 * (1 ^ 2 * (2 * α * ε + ε ^ 2))) := sum3 fun i => sum3 fun j => sq zero_le_one (by rw [one_mul]; exact hM i j) (by rw [one_mul]; exact hE i j)
  have t2 : |∑ i, ((∑ j, M i j * n j + ∑ j, E i j * n j) ^ 2 - (∑ j, M i j * n j) ^ 2)| ≤ 3 * (3 ^ 2 * (2 * α * ε + ε ^ 2)) := sum3 fun i => sq (by norm_num) (m1 i) (g1 i)
  have t3 := sq (by norm_num : (0 : ℝ) ≤ 9) m2 g2
  have t4 := sq (by norm_num : (0 : ℝ) ≤ 3) m3 g3
  have t5 : |((∑ i, M i i) + ∑ i, E i i) * ((∑ i, ∑ j, n i * M i j * n j) + ∑ i, ∑ j, n i * E i j * n j) - (∑ i, M i i) * ∑ i, ∑ j, n i * M i j * n j| ≤ 27 * (2 * α * ε + ε ^ 2) := by
    rw [show ∀ a b c d : ℝ, (a + b) * (c + d) - a * c = a * d + b * c + b * d from fun a b c d => by ring]
    have p1 := mul_le_mul m3 g2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul g3 m2 (abs_nonneg _) (by positivity)
    have p3 := mul_le_mul g3 g2 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at p1 p2 p3
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) p3)).trans (le_of_eq (by ring))
  have e : lam n (fun i j => M i j + E i j) - lam n M = (∑ i, ∑ j, ((M i j + E i j) ^ 2 - M i j ^ 2)) - 2 * (∑ i, ((∑ j, M i j * n j + ∑ j, E i j * n j) ^ 2 - (∑ j, M i j * n j) ^ 2))
      + (((∑ i, ∑ j, n i * M i j * n j) + ∑ i, ∑ j, n i * E i j * n j) ^ 2 - (∑ i, ∑ j, n i * M i j * n j) ^ 2) / 2 - (((∑ i, M i i) + ∑ i, E i i) ^ 2 - (∑ i, M i i) ^ 2) / 2
      + (((∑ i, M i i) + ∑ i, E i i) * ((∑ i, ∑ j, n i * M i j * n j) + ∑ i, ∑ j, n i * E i j * n j) - (∑ i, M i i) * ∑ i, ∑ j, n i * M i j * n j) := by
    simp only [lam, Fin.sum_univ_three]; ring
  rw [e]
  rw [abs_le] at t1 t2 t3 t4 t5 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

/-- **The delay across the source** costs what the source changes meanwhile. -/
theorem lag_near {g : Coord 4 → ℝ} (hg : Src g) {A C : ℝ} (A0 : 0 ≤ A) (hA : ∀ q, g q ≠ 0 → ‖space q‖ ≤ A) (hC : ∀ q, |coordPartial 0 g q| ≤ C) {n : Coord 3} (hn : Unit3 n) (t : ℝ) :
    |(∫ y, g (ev (t + part n y) y)) - slice g t| ≤ 24 * A ^ 4 * C := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have far : ∀ s y, g (ev s y) ≠ 0 → ‖y‖ ≤ A := fun s y h => by have := hA _ h; rwa [space_ev] at this
  have step : ∀ s s' y, |g (ev s' y) - g (ev s y)| ≤ C * |s' - s| := fun s s' y =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (fun x _ => (hasDerivAt_time hg x y).hasDerivWithinAt) (fun x _ => hC _) convex_univ (mem_univ _) (mem_univ _)
  have b : ∀ y, ‖g (ev (t + part n y) y) - g (ev t y)‖ ≤ (Metric.closedBall (0 : Coord 3) A).indicator (fun _ => 3 * A * C) y := fun y => by
    by_cases hy : ‖y‖ ≤ A
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy)]
      refine (step t (t + part n y) y).trans ?_
      rw [add_sub_cancel_left, mul_comm C]
      exact mul_le_mul_of_nonneg_right ((part_le hn y).trans (by linarith)) C0
    · have z : ∀ s, g (ev s y) = 0 := fun s => by by_contra h; exact hy (far _ _ h)
      rw [z, z, sub_zero, norm_zero, indicator_of_notMem fun h => hy (mem_closedBall_zero_iff.1 h)]
  have v : ∫ y, (Metric.closedBall (0 : Coord 3) A).indicator (fun _ => 3 * A * C) y = (2 * A) ^ 3 * (3 * A * C) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real, Real.volume_pi_closedBall _ A0, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have n1 := norm_integral_le_of_norm_le (int_ball A (3 * A * C)) (.of_forall b)
  rw [v, integral_sub (lag_int hg n t) (slice_int hg t), Real.norm_eq_abs] at n1
  exact n1.trans (le_of_eq (by ring))

/-! ## 3. Kepler's pair -/

theorem sky_near {F G : (Fin 3 → ℝ) → ℝ} (hF : Continuous F) (hG : Continuous G) {b : ℝ} (h : ∀ n, ∑ a, n a ^ 2 = 1 → |F n - G n| ≤ b) : |sky F - sky G| ≤ 4 * Real.pi * b := by
  have e : ∀ c : ℝ, sky (fun n => G n + c * 1) = sky G + c * (4 * Real.pi) := fun c => by rw [sky_add hG (by fun_prop), sky_mul, sky_one]
  have u := sky_mono_le hF (G := fun n => G n + b * 1) (by fun_prop) fun n hn => by linarith [(abs_le.1 (h n hn)).2]
  have l := sky_mono_le (F := fun n => G n + -b * 1) (by fun_prop) hF fun n hn => by linarith [(abs_le.1 (h n hn)).1]
  rw [e] at u l
  rw [abs_le]; constructor <;> linarith

section pair
variable {m : Fin 2 → ℝ} {χ : Coord 3 → ℝ}

/-- The pair is back after one turn. -/
theorem body_turn {r Ω : ℝ} (hΩ : 0 < Ω) (t : ℝ) : dir Ω (t + 2 * Real.pi / Ω) = dir Ω t ∧ dir' Ω (t + 2 * Real.pi / Ω) = dir' Ω t ∧ body m r Ω (t + 2 * Real.pi / Ω) = body m r Ω t := by
  have e : Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi := by field_simp
  have d : dir Ω (t + 2 * Real.pi / Ω) = dir Ω t := by rw [dir, dir, e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact ⟨d, by rw [dir', dir', e, Real.cos_add_two_pi, Real.sin_add_two_pi], funext fun a => by rw [body, body, d]⟩

theorem bodies_turn {r Ω : ℝ} (hΩ : 0 < Ω) (a b : Fin 4) : Turns (2 * Real.pi / Ω) fun q => bodies m χ (body m r Ω) q a b := fun q => by
  have q0 : (q + (2 * Real.pi / Ω) • (Pi.single 0 1 : Coord 4)) 0 = q 0 + 2 * Real.pi / Ω := by simp
  obtain ⟨-, d', bd⟩ := body_turn (m := m) (r := r) hΩ (q 0)
  have lm : ∀ a, lumpOf χ (body m r Ω) a (q + (2 * Real.pi / Ω) • Pi.single 0 1) = lumpOf χ (body m r Ω) a q := fun a => by simp only [lumpOf, lump, space_shift, q0, bd]
  have gp : ∀ a b, gap (body m r Ω) a b (q 0 + 2 * Real.pi / Ω) = gap (body m r Ω) a b (q 0) := fun a b => by simp only [gap, bd]
  have tn : ∀ a b, tension m (body m r Ω) a b (q 0 + 2 * Real.pi / Ω) = tension m (body m r Ω) a b (q 0) := fun a b => by simp only [tension, bd]
  have vl : ∀ a, vel3 (body m r Ω) a (q 0 + 2 * Real.pi / Ω) = vel3 (body m r Ω) a (q 0) := fun a => by rw [body_vel, body_vel, d']
  have st : ∀ a b, stringOf χ (body m r Ω) a b (q + (2 * Real.pi / Ω) • Pi.single 0 1) = stringOf χ (body m r Ω) a b q := fun a b => by simp only [stringOf, string, space_shift, q0, bd, gp]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp only [bodies_00, lm]
  · simp only [bodies_0s, lm, q0, vl]
  · simp only [bodies_s0, lm, q0, vl]
  · simp only [bodies_ss, pull3, lm, q0, vl, gp, tn, st]

/-- A source read at another scale of time and space. -/
theorem scaled_d {F G : Coord 4 → ℝ} (hF : Src F) (hG : Src G) {κ c r : ℝ} (e : ∀ q, F q = κ * G (ev (c * q 0) (r⁻¹ • space q))) (q : Coord 4) : coordPartial 0 F q = κ * c * coordPartial 0 G (ev (c * q 0) (r⁻¹ • space q)) := by
  have g1 := hasDerivAt_time hF (q 0) (space q)
  have g2 : HasDerivAt (fun t => F (ev t (space q))) (κ * (coordPartial 0 G (ev (c * q 0) (r⁻¹ • space q)) * c)) (q 0) := by
    have e' : (fun t => F (ev t (space q))) = fun t => κ * G (ev (c * t) (r⁻¹ • space q)) := funext fun t => by rw [e, ev_zero, space_ev]
    rw [e']
    have l : HasDerivAt (fun t : ℝ => c * t) c (q 0) := by simpa using (hasDerivAt_id (q 0)).const_mul c
    exact (HasDerivAt.comp (q 0) (h₂ := fun t => G (ev t (r⁻¹ • space q))) (hasDerivAt_time hG (c * q 0) (r⁻¹ • space q)) l).const_mul _
  have g3 := g1.unique g2
  rw [ev_eta] at g3
  rw [g3]; ring

/-- **What arrives of the change of the stress** is half the third change of the second moment, for every size of the orbit with one constant. -/
theorem pair_signal (hm : ∀ i, 0 < m i) (hχ : Shape χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r Ω : ℝ, 0 < r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ n, Unit3 n → ∀ (i j : Fin 3) (t : ℝ),
    |signal (pairStress m χ r Ω) n t i.succ j.succ - deriv (deriv (deriv (pairMoment m r Ω i j))) t / 2| ≤ C * Ω ^ 2 := by
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  set W := √(m 0 + m 1) with hWd
  have hW : 0 < W := Real.sqrt_pos.2 hM
  have hW2 : W ^ 2 = m 0 + m 1 := Real.sq_sqrt hM.le
  have hG : ∀ i j, Src (pull3 m χ (body m 1 W) i j) := fun i j => (bodies_stress hχ (pair_moves hm one_pos (by rw [hW2]; ring)) (pair_bounded 1 W)).src i.succ j.succ
  have tG : ∀ i j, Turns (2 * Real.pi / W) (pull3 m χ (body m 1 W) i j) := fun i j => bodies_turn (m := m) (χ := χ) (r := 1) hW i.succ j.succ
  have hP : 0 < 2 * Real.pi / W := by positivity
  choose A C1 A0 C10 far1 b1 using fun i j => ((tG i j).d 0).bound ((hG i j).d 0) hP
  choose A2 K A20 K0 far2 b2 using fun i j => (((tG i j).d 0).d 0).bound (((hG i j).d 0).d 0) hP
  have D0 : ∀ i j, 0 ≤ 24 * A i j ^ 4 * K i j / W ^ 2 := fun i j => by have := A0 i j; have := K0 i j; positivity
  refine ⟨∑ i, ∑ j, 24 * A i j ^ 4 * K i j / W ^ 2, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => D0 i j, fun r Ω hr hΩ hk n hn i j t => ?_⟩
  set c := Ω / W with hcd
  have hc : W * c = Ω := by rw [hcd]; field_simp
  have c0 : 0 < c := div_pos hΩ hW
  have h1 : c ^ 2 * r ^ 3 = 1 := by rw [hcd, div_pow, hW2, div_mul_eq_mul_div, hk, div_self hM.ne']
  have hT := pair_stress hm hχ hr hk
  have hF := hT.src i.succ j.succ
  have sc : ∀ q, pairStress m χ r Ω q i.succ j.succ = (r ^ 4)⁻¹ * pull3 m χ (body m 1 W) i j (ev (c * q 0) (r⁻¹ • space q)) := fun q => pull_scaled hr hc h1 i j q
  have sd := scaled_d hF (hG i j) sc
  have sdd := scaled_d (hF.d 0) ((hG i j).d 0) sd
  have size : ∀ q, coordPartial 0 (fun q => pairStress m χ r Ω q i.succ j.succ) q ≠ 0 → ‖space q‖ ≤ r * A i j := fun q hq => by
    rw [sd] at hq
    have h := far1 i j _ _ (right_ne_zero_of_mul hq)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at h; exact h
  have rate : ∀ q, |coordPartial 0 (coordPartial 0 fun q => pairStress m χ r Ω q i.succ j.succ) q| ≤ (r ^ 4)⁻¹ * c * c * K i j := fun q => by
    rw [sdd, abs_mul, abs_of_pos (by positivity : 0 < (r ^ 4)⁻¹ * c * c)]
    exact mul_le_mul_of_nonneg_left (b2 i j _ _) (by positivity)
  have q := lag_near (hF.d 0) (mul_nonneg hr.le (A0 i j)) size rate hn t
  have e : slice (coordPartial 0 fun q => pairStress m χ r Ω q i.succ j.succ) t = deriv (deriv (deriv (pairMoment m r Ω i j))) t / 2 := by
    rw [← (hasDerivAt_slice hF t).deriv, ← deriv_div_const]
    congr 1; funext t
    have h2 := stress_is_moment hT i j t
    rw [pair_moment hm (scaled_shape hχ hr) hr hk] at h2
    linarith
  rw [e] at q
  refine q.trans ?_
  have e2 : 24 * (r * A i j) ^ 4 * ((r ^ 4)⁻¹ * c * c * K i j) = 24 * A i j ^ 4 * K i j / W ^ 2 * Ω ^ 2 := by rw [hcd]; field_simp
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Finset.single_le_sum (f := fun j => 24 * A i j ^ 4 * K i j / W ^ 2) (fun j _ => D0 i j) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, 24 * A i j ^ 4 * K i j / W ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => D0 i j) (Finset.mem_univ i))

/-- The two halves of the turn. -/
def half1 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]
def half2 : Fin 3 → Fin 3 → ℝ := ![![0, -1, 0], ![-1, 0, 0], ![0, 0, 0]]

/-- **The third change of the pair's second moment.** -/
theorem third_moment (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (i j : Fin 3) (t : ℝ) :
    deriv (deriv (deriv (pairMoment m r Ω i j))) t / 2 = 2 * (m 0 * m 1 / r) * Ω * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j) := by
  have hl : ∀ t, HasDerivAt (fun t : ℝ => 2 * Ω * t) (2 * Ω) t := fun t => by simpa using (hasDerivAt_id t).const_mul (2 * Ω)
  have e : ∀ (c : ℝ) (f : ℝ → ℝ), deriv (fun t => c * f t) = fun t => c * deriv f t := fun c f => funext fun t => deriv_const_mul_field _
  have z := kepler_size hm hr hk
  have sy : ∀ i j, double Ω i j = double Ω j i := fun i j => funext fun t => by fin_cases i <;> fin_cases j <;> simp [double]
  have z02 : double Ω 0 2 = fun _ => 0 := funext fun t => by simp [double]
  have d00 : deriv (deriv (double Ω 0 0)) = fun t => -(2 * Ω ^ 2 * Real.cos (2 * Ω * t)) := funext fun t => (deriv2_double Ω t).1
  have d11 : deriv (deriv (double Ω 1 1)) = fun t => 2 * Ω ^ 2 * Real.cos (2 * Ω * t) := funext fun t => (deriv2_double Ω t).2.1
  have d01 : deriv (deriv (double Ω 0 1)) = fun t => -(2 * Ω ^ 2 * Real.sin (2 * Ω * t)) := funext fun t => (deriv2_double Ω t).2.2.1
  have d22 : deriv (deriv (double Ω 2 2)) = fun _ => 0 := funext fun t => (deriv2_double Ω t).2.2.2.1
  have d12 : deriv (deriv (double Ω 1 2)) = fun _ => 0 := funext fun t => (deriv2_double Ω t).2.2.2.2
  have t00 : deriv (deriv (deriv (double Ω 0 0))) t = 4 * Ω ^ 3 * Real.sin (2 * Ω * t) := by
    rw [d00]; exact ((((hl t).cos.const_mul (2 * Ω ^ 2)).fun_neg).deriv).trans (by ring)
  have t11 : deriv (deriv (deriv (double Ω 1 1))) t = -(4 * Ω ^ 3 * Real.sin (2 * Ω * t)) := by
    rw [d11]; exact (((hl t).cos.const_mul (2 * Ω ^ 2)).deriv).trans (by ring)
  have t01 : deriv (deriv (deriv (double Ω 0 1))) t = -(4 * Ω ^ 3 * Real.cos (2 * Ω * t)) := by
    rw [d01]; exact ((((hl t).sin.const_mul (2 * Ω ^ 2)).fun_neg).deriv).trans (by ring)
  have q : ∀ i j, deriv (deriv (deriv (pairMoment m r Ω i j))) t = m 0 * m 1 / (m 0 + m 1) * r ^ 2 * deriv (deriv (deriv (double Ω i j))) t := fun i j => by rw [moment_double hm, e, e, e]
  rw [q, ← z]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sy 1 0, sy 2 0, sy 2 1, t00, t11, t01, d22, d12, z02, deriv_const', deriv_const] <;> simp [half1, half2] <;> ring

/-- **The loss of the pair**, in the mean over one turn. -/
def loss (m : Fin 2 → ℝ) (χ : Coord 3 → ℝ) (r Ω : ℝ) : ℝ := Ω / (2 * Real.pi) * ∫ t in (0 : ℝ)..2 * Real.pi / Ω, given (pairStress m χ r Ω) t

theorem lam_cont {M : Coord 3 → ℝ → Fin 3 → Fin 3 → ℝ} (h : ∀ i j, Continuous fun x : Coord 3 × ℝ => M x.1 x.2 i j) : Continuous fun x : Coord 3 × ℝ => lam x.1 (M x.1 x.2) := by
  have c : ∀ i : Fin 3, Continuous fun x : Coord 3 × ℝ => x.1 i := fun i => (continuous_apply i).comp continuous_fst
  unfold lam; fun_prop

/-- The mean of a swing in two halves. -/
theorem swing_mean {Ω : ℝ} (hΩ : 0 < Ω) (a : ℝ) (n : Coord 3) : ∫ t in (0 : ℝ)..2 * Real.pi / Ω, lam n (fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)) = Real.pi / Ω * a ^ 2 * lam n half1 + Real.pi / Ω * a ^ 2 * lam n half2 := by
  have e : ∀ t, lam n (fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)) = (a ^ 2 * (lam n half1 + lam n half2)) / 2 + (a ^ 2 * (lam n half2 - lam n half1) / 2) * Real.cos (4 * Ω * t) + (a ^ 2 * (lam n (fun i j => half1 i j + half2 i j) - lam n half1 - lam n half2) / 2) * Real.sin (4 * Ω * t) := fun t => by
    have c4 : Real.cos (4 * Ω * t) = Real.cos (2 * Ω * t) ^ 2 - Real.sin (2 * Ω * t) ^ 2 := by rw [show 4 * Ω * t = 2 * (2 * Ω * t) by ring, Real.cos_two_mul']
    have s4 : Real.sin (4 * Ω * t) = 2 * Real.sin (2 * Ω * t) * Real.cos (2 * Ω * t) := by rw [show 4 * Ω * t = 2 * (2 * Ω * t) by ring, Real.sin_two_mul]
    have one := Real.sin_sq_add_cos_sq (2 * Ω * t)
    have l : lam n (fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)) = a ^ 2 * (Real.sin (2 * Ω * t) ^ 2 * lam n half1 + Real.cos (2 * Ω * t) ^ 2 * lam n half2 + Real.sin (2 * Ω * t) * Real.cos (2 * Ω * t) * (lam n (fun i j => half1 i j + half2 i j) - lam n half1 - lam n half2)) := by
      simp only [lam, Fin.sum_univ_three]; ring
    rw [l, c4, s4]; linear_combination (a ^ 2 * (lam n half1 + lam n half2) / 2) * one
  have hl : ∀ t, HasDerivAt (fun t : ℝ => 4 * Ω * t) (4 * Ω) t := fun t => by simpa using (hasDerivAt_id t).const_mul (4 * Ω)
  have d : ∀ (A B C : ℝ) (t : ℝ), HasDerivAt (fun t => A * t + B * (Real.sin (4 * Ω * t) / (4 * Ω)) + C * (-Real.cos (4 * Ω * t) / (4 * Ω))) (A + B * Real.cos (4 * Ω * t) + C * Real.sin (4 * Ω * t)) t := fun A B C t => by
    refine (((((hasDerivAt_id t).const_mul A).fun_add (((hl t).sin.div_const (4 * Ω)).const_mul B))).fun_add (((hl t).cos.fun_neg.div_const (4 * Ω)).const_mul C)).congr_deriv ?_
    field_simp
  simp only [e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d _ _ _ t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have f1 : 4 * Ω * (2 * Real.pi / Ω) = (4 : ℕ) * (2 * Real.pi) := by push_cast; field_simp
  have s1 : Real.sin (4 * Ω * (2 * Real.pi / Ω)) = 0 := by rw [f1]; simpa using Real.sin_nat_mul_two_pi_sub 0 4
  have c1 : Real.cos (4 * Ω * (2 * Real.pi / Ω)) = 1 := by rw [f1, Real.cos_nat_mul_two_pi]
  rw [s1, c1]; simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, add_zero, zero_add]; field_simp; ring

theorem sky_halves : sky (fun n => lam n half1) = 16 * Real.pi / 5 ∧ sky (fun n => lam n half2) = 16 * Real.pi / 5 := by
  constructor
  · rw [sky_lam (by intro i j; fin_cases i <;> fin_cases j <;> simp [half1])]; simp [Fin.sum_univ_three, half1]; ring
  · rw [sky_lam (by intro i j; fin_cases i <;> fin_cases j <;> simp [half2])]; simp [Fin.sum_univ_three, half2]; ring

/-- **The energy that the wave of Kepler's pair carries off**: `(32/5) (m₀m₁)² (m₀ + m₁)/r⁵`, with one constant in the error for every orbit. -/
theorem pair_loss (hm : ∀ i, 0 < m i) (hχ : Shape χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r Ω : ℝ, 1 ≤ r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 →
    |loss m χ r Ω - 32 / 5 * (m 0 * m 1) ^ 2 * (m 0 + m 1) / r ^ 5| ≤ C * (Ω ^ 3 / r) := by
  obtain ⟨C, C0, hC⟩ := pair_signal (χ := χ) hm hχ
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  have m0 := hm 0; have m1 := hm 1
  refine ⟨270 * (4 * (m 0 * m 1) * C + C ^ 2 * √(m 0 + m 1)), by positivity, fun r Ω hr1 hΩ hk => ?_⟩
  have hr : 0 < r := by linarith
  have hT := pair_stress (χ := χ) hm hχ hr hk
  have hP : 0 < 2 * Real.pi / Ω := by positivity
  have tT : ∀ a b, Turns (2 * Real.pi / Ω) fun q => pairStress m χ r Ω q a b := fun a b => bodies_turn hΩ a b
  set a := 2 * (m 0 * m 1 / r) * Ω with ha
  have a0 : 0 ≤ a := by positivity
  set ε := C * Ω ^ 2 with hε
  have cs : ∀ i j : Fin 3, Continuous fun x : Coord 3 × ℝ => signal (pairStress m χ r Ω) x.1 x.2 i.succ j.succ := fun i j => pulse_continuous (hT.src _ _)
  have cw : ∀ i j : Fin 3, Continuous fun x : Coord 3 × ℝ => a * (Real.sin (2 * Ω * x.2) * half1 i j + Real.cos (2 * Ω * x.2) * half2 i j) := fun i j => by fun_prop
  have cF : Continuous fun x : Coord 3 × ℝ => lam x.1 (fun i j => signal (pairStress m χ r Ω) x.1 x.2 i.succ j.succ) := lam_cont (M := fun n t i j => signal (pairStress m χ r Ω) n t i.succ j.succ) cs
  have cG : Continuous fun x : Coord 3 × ℝ => lam x.1 (fun i j => a * (Real.sin (2 * Ω * x.2) * half1 i j + Real.cos (2 * Ω * x.2) * half2 i j)) := lam_cont (M := fun _ t i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)) cw
  have iF : Continuous fun n : Coord 3 => ∫ t in (0 : ℝ)..2 * Real.pi / Ω, lam n fun i j => signal (pairStress m χ r Ω) n t i.succ j.succ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun n t => lam n fun i j => signal (pairStress m χ r Ω) n t i.succ j.succ) cF _ _
  have iG : Continuous fun n : Coord 3 => ∫ t in (0 : ℝ)..2 * Real.pi / Ω, lam n fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun n t => lam n fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)) cG _ _
  have near : ∀ n : Coord 3, ∑ k, n k ^ 2 = 1 → |(∫ t in (0 : ℝ)..2 * Real.pi / Ω, lam n fun i j => signal (pairStress m χ r Ω) n t i.succ j.succ) - ∫ t in (0 : ℝ)..2 * Real.pi / Ω, lam n fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)| ≤ 135 * (2 * a * ε + ε ^ 2) * (2 * Real.pi / Ω) := fun n hn => by
    have hnu : Unit3 n := by rw [Fin.sum_univ_three] at hn; exact hn
    have sl : ∀ (F : Coord 3 × ℝ → ℝ), Continuous F → IntervalIntegrable (fun t => F (n, t)) volume 0 (2 * Real.pi / Ω) := fun F hF => (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (sl _ cF) (sl _ cG)]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi / Ω) (C := 135 * (2 * a * ε + ε ^ 2)) (f := fun t => lam n (fun i j => signal (pairStress m χ r Ω) n t i.succ j.succ) - lam n fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)) fun t _ => by
      have bM : ∀ i j, |a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)| ≤ a := fun i j => by
        rw [abs_mul, abs_of_nonneg a0]
        refine mul_le_of_le_one_right a0 ?_
        have hs := Real.abs_sin_le_one (2 * Ω * t); have hc := Real.abs_cos_le_one (2 * Ω * t)
        fin_cases i <;> fin_cases j <;> simp [half1, half2, hs, hc]
      have bE : ∀ i j : Fin 3, |signal (pairStress m χ r Ω) n t i.succ j.succ - a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)| ≤ ε := fun i j => by
        have := hC r Ω hr hΩ hk n hnu i j t; rwa [third_moment hm hr hk] at this
      have l := lam_near hn bM bE
      simp only [add_sub_cancel] at l
      exact l
    rwa [sub_zero, abs_of_pos hP] at b
  have s := sky_near iF iG near
  have sG : sky (fun n : Coord 3 => ∫ t in (0 : ℝ)..2 * Real.pi / Ω, lam n fun i j => a * (Real.sin (2 * Ω * t) * half1 i j + Real.cos (2 * Ω * t) * half2 i j)) = 2 * (Real.pi / Ω * a ^ 2 * (16 * Real.pi / 5)) := by
    have cl : ∀ M : Fin 3 → Fin 3 → ℝ, Continuous fun n : Coord 3 => lam n M := fun M => by unfold lam; fun_prop
    simp only [swing_mean hΩ]
    have k : ∀ M : Fin 3 → Fin 3 → ℝ, Continuous fun n : Coord 3 => Real.pi / Ω * a ^ 2 * lam n M := fun M => continuous_const.mul (cl M)
    rw [sky_add (k half1) (k half2), sky_mul, sky_mul, sky_halves.1, sky_halves.2]; ring
  rw [sG] at s
  have Lo : loss m χ r Ω = Ω / (2 * Real.pi) * ((2 * Real.pi)⁻¹ * sky fun n => ∫ t in (0 : ℝ)..2 * Real.pi / Ω, lam n fun i j => signal (pairStress m χ r Ω) n t i.succ j.succ) := by rw [loss, given_sky hT hP tT]
  have pi0 := Real.pi_pos
  have main : 32 / 5 * (m 0 * m 1) ^ 2 * (m 0 + m 1) / r ^ 5 = Ω / (2 * Real.pi) * ((2 * Real.pi)⁻¹ * (2 * (Real.pi / Ω * a ^ 2 * (16 * Real.pi / 5)))) := by
    rw [ha, ← hk]; field_simp; ring
  have size : Ω * r ≤ √(m 0 + m 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ← hk, pow_succ r 2, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hr1
  rw [Lo, main, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Ω / (2 * Real.pi)), abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s (by positivity)) (by positivity)).trans ?_
  have e1 : Ω / (2 * Real.pi) * ((2 * Real.pi)⁻¹ * (4 * Real.pi * (135 * (2 * a * ε + ε ^ 2) * (2 * Real.pi / Ω)))) = 270 * (4 * (m 0 * m 1) * C * (Ω ^ 3 / r) + C ^ 2 * (Ω * r) * (Ω ^ 3 / r)) := by
    rw [ha, hε]; field_simp; ring
  rw [e1, mul_assoc 270, add_mul]
  have p : 0 ≤ Ω ^ 3 / r := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size (sq_nonneg C)) p]

/-- **The formula in the limit of a wide pair.** -/
theorem pair_loss_limit (hm : ∀ i, 0 < m i) (hχ : Shape χ) : Tendsto (fun r : ℝ => r ^ 5 * loss m χ r √((m 0 + m 1) / r ^ 3)) atTop (𝓝 (32 / 5 * (m 0 * m 1) ^ 2 * (m 0 + m 1))) := by
  obtain ⟨C, C0, h⟩ := pair_loss hm hχ
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  have z : Tendsto (fun r : ℝ => C * ((m 0 + m 1) * √((m 0 + m 1) / r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (m 0 + m 1) / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (m 0 + m 1)
    have h3 := h2.const_mul C
    simpa using h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun r => norm_nonneg _) ?_ z
  filter_upwards [eventually_ge_atTop 1] with r hr1
  have hr : 0 < r := by linarith
  set Ω := √((m 0 + m 1) / r ^ 3) with hO
  have hΩ : 0 < Ω := Real.sqrt_pos.2 (by positivity)
  have hk : Ω ^ 2 * r ^ 3 = m 0 + m 1 := by rw [hO, Real.sq_sqrt (by positivity)]; field_simp
  have b := h r Ω hr1 hΩ hk
  have e : r ^ 5 * loss m χ r Ω - 32 / 5 * (m 0 * m 1) ^ 2 * (m 0 + m 1) = r ^ 5 * (loss m χ r Ω - 32 / 5 * (m 0 * m 1) ^ 2 * (m 0 + m 1) / r ^ 5) := by field_simp
  rw [e, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r ^ 5), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
  have s : √((m 0 + m 1) / r) = Ω * r := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; rw [← hk]; ring
  rw [s]
  have : r ^ 5 * (C * (Ω ^ 3 / r)) = C * (Ω ^ 2 * r ^ 3 * (Ω * r)) := by field_simp
  rw [this, hk]
end pair

end RH.PairWaves

end

#print axioms RH.PairWaves.given_sky
#print axioms RH.PairWaves.given_nonneg
#print axioms RH.PairWaves.lam_near
#print axioms RH.PairWaves.lag_near
#print axioms RH.PairWaves.pair_signal
#print axioms RH.PairWaves.third_moment
#print axioms RH.PairWaves.pair_loss
#print axioms RH.PairWaves.pair_loss_limit
