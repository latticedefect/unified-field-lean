import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.SelbergProduct
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PeriodNonzero
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Kernel

/-!
# The two determinants beyond `Re s = ½`, and the odd waves as zeros of `det (1 + L_s)`

The matrix `extM s` is the matrix of Mayer's operator with the one series that diverges at `Re s = ½`, `∑ (m + 2)^{−2s}`,
replaced by `ζ(2s) − 1`.

* `entry_eq_extM`: for `Re s > ½` it is the matrix of `mayerOp s`.
* `detMinus s = det (1 − extM s)`, `detPlus s = det (1 + extM s)`: `differentiableOn_detMinus`, `differentiableOn_detPlus`:
  both are holomorphic on `Re s > 0`, `s ≠ ½`; `detMinus_eq`, `detPlus_eq`: they continue `det (1 ∓ mayerOp s)`.
* `det_mul_eq_selbergZeta`: their product is the zeta function of the closed orbits for `Re s > 1`.
* `detPlus_wave`: **for every odd Hecke wave, `detPlus s = 0` at its parameter `s`.**

On the proof path: the parameters of the quantum waves of the table are zeros of a determinant whose other factor completes it
to the zeta function of the classical closed orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real
open Filter Metric Set RH.BilliardBound

/-! ## The branches with the value at `z = 0` removed -/

/-- The coordinate of `z = 0`. -/
def c₀ : ℂ := tz 0

theorem c₀_eq : c₀ = -(2 / 3) := by simp [c₀, tz]

theorem norm_c₀ : ‖c₀‖ = 2 / 3 := by rw [c₀_eq, norm_neg]; norm_num

theorem norm_pow_sub_pow_le' {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * r ^ (k - 1) * ‖a - b‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e, Nat.add_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖a‖ * ‖a ^ k - b ^ k‖ ≤ k * r ^ k * ‖a - b‖ := by
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel] at ih
        calc ‖a‖ * ‖a ^ (k + 1) - b ^ (k + 1)‖ ≤ r * (((k + 1 : ℕ) : ℝ) * r ^ k * ‖a - b‖) :=
              mul_le_mul ha ih (norm_nonneg _) hr
          _ = _ := by rw [pow_succ]; ring
    have h2 : ‖a - b‖ * ‖b‖ ^ k ≤ ‖a - b‖ * r ^ k := by gcongr
    push_cast
    nlinarith

/-- The summable weight of the columns. -/
def colW (k : ℕ) : ℝ := (k + 1) * (5 / 6 : ℝ) ^ (k - 1)

theorem colW_nonneg (k : ℕ) : 0 ≤ colW k := by unfold colW; positivity

theorem summable_colW : Summable colW := by
  rw [← summable_nat_add_iff 1]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 5 / 6) (by norm_num)
  have h2 := summable_geometric_of_lt_one (r := (5 : ℝ) / 6) (by norm_num) (by norm_num)
  refine (h1.add (h2.mul_left 2)).congr fun k => ?_
  simp [colW]; ring

theorem norm_tau_sub_le (m : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 28 / 27) : ‖gtau [m] t - c₀‖ ≤ 3 / 2 * ((m : ℝ) + 1)⁻¹ := by
  have h1 := norm_letter_ge ht m
  have h2 : (0 : ℝ) < 4 / 9 * (m + 1) := by positivity
  have e : gtau [m] t - c₀ = 2 / 3 * (zt t + ((m : ℂ) + 1))⁻¹ := by
    simp only [gtau, psi, c₀, tz]; ring
  rw [e, norm_mul, norm_inv]
  have h3 : ‖zt t + ((m : ℂ) + 1)‖⁻¹ ≤ (4 / 9 * ((m : ℝ) + 1))⁻¹ := inv_anti₀ h2 (h1.trans (Complex.re_le_norm _))
  have h4 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
  rw [h4]
  calc 2 / 3 * ‖zt t + ((m : ℂ) + 1)‖⁻¹ ≤ 2 / 3 * (4 / 9 * ((m : ℝ) + 1))⁻¹ := by gcongr
    _ = _ := by rw [mul_inv]; ring

/-- The entry of the branch `m` with the value at `z = 0` removed. -/
def brk (s : ℂ) (m i k : ℕ) : ℂ := arr s m i k - c₀ ^ k * arr s m i 0

theorem taylor_sub_const_mul {F G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball 0 r))
    (hG : DifferentiableOn ℂ G (ball 0 r)) (c : ℂ) (i : ℕ) :
    taylor (fun t => F t - c * G t) i = taylor F i - c * taylor G i := by
  have hF' : ContDiffAt ℂ i F 0 := ((hF.analyticOnNhd isOpen_ball) 0 (mem_ball_self hr)).contDiffAt
  have hG' : ContDiffAt ℂ i G 0 := ((hG.analyticOnNhd isOpen_ball) 0 (mem_ball_self hr)).contDiffAt
  have h1 : iteratedDeriv i (fun t => F t - c * G t) 0 = iteratedDeriv i F 0 - c * iteratedDeriv i G 0 := by
    have h2 := iteratedDeriv_fun_sub (n := i) (x := (0 : ℂ)) hF' (contDiffAt_const.mul hG' : ContDiffAt ℂ i (fun t => c * G t) 0)
    rw [h2, iteratedDeriv_const_mul_field]
  rw [taylor, taylor, taylor, h1]; ring

theorem brk_eq (s : ℂ) (m i k : ℕ) : brk s m i k = taylor (fun t => gphi s [m] t * (gtau [m] t ^ k - c₀ ^ k)) i := by
  have h1 := taylor_sub_const_mul (r := 4 / 3) (by norm_num) ((differentiableOn_gphi s [m]).mul ((differentiableOn_gtau [m]).pow k))
    ((differentiableOn_gphi s [m]).mul ((differentiableOn_gtau [m]).pow 0)) (c₀ ^ k) i
  rw [brk, arr, arr]
  refine h1.symm.trans (congrArg (fun F => taylor F i) (funext fun t => ?_))
  simp; ring

/-- The bound of a branch, with one more power of `m`. -/
def brC' (s : ℂ) (m : ℕ) : ℝ := brC s m * (3 / 2 * ((m : ℝ) + 1)⁻¹)

theorem brC'_nonneg (s : ℂ) (m : ℕ) : 0 ≤ brC' s m := mul_nonneg (brC_nonneg s m) (by positivity)

theorem summable_brC' {s : ℂ} (hs : 0 < s.re) : Summable (brC' s) := by
  have h1 : Summable fun m : ℕ => ((m : ℝ) + 1) ^ (-(2 * s.re) - 1) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -(2 * s.re) - 1 < -1))
    exact_mod_cast this
  refine (h1.mul_left (Real.exp (2 * π * |s.im|) * (4 / 9) ^ (-(2 * s.re)) * (3 / 2))).congr fun m => ?_
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [brC', brC, Real.mul_rpow (by norm_num) hm.le, Real.rpow_sub_one hm.ne']
  ring

theorem norm_brk_le {s : ℂ} (hs : 0 < s.re) (m i k : ℕ) : ‖brk s m i k‖ ≤ brC' s m * colW k * (27 / 28) ^ i := by
  rw [brk_eq]
  have h := norm_taylor_le (r := 4 / 3) (ρ := 28 / 27) (M := brC' s m * colW k)
    ((differentiableOn_gphi s [m]).mul (((differentiableOn_gtau [m]).pow k).sub_const (c₀ ^ k))) (by norm_num) (by norm_num)
    (fun t ht => ?_) i
  · have e : ((28 : ℝ) / 27)⁻¹ = 27 / 28 := by norm_num
    rw [e] at h
    exact h
  · show ‖gphi s [m] t * (gtau [m] t ^ k - c₀ ^ k)‖ ≤ _
    rw [norm_mul]
    have h1 := norm_gphi_le hs m ht.le
    have h2 := norm_pow_sub_pow_le' (norm_gtau_le' m ht.le) (norm_c₀.le.trans (by norm_num : (2 : ℝ) / 3 ≤ 5 / 6)) k
    have h3 := norm_tau_sub_le m ht.le
    calc ‖gphi s [m] t‖ * ‖gtau [m] t ^ k - c₀ ^ k‖ ≤ brC s m * (k * (5 / 6) ^ (k - 1) * (3 / 2 * ((m : ℝ) + 1)⁻¹)) :=
          mul_le_mul h1 (h2.trans (by gcongr)) (norm_nonneg _) (brC_nonneg s m)
      _ ≤ brC s m * ((k + 1) * (5 / 6) ^ (k - 1) * (3 / 2 * ((m : ℝ) + 1)⁻¹)) := by
          have := brC_nonneg s m
          gcongr
          linarith
      _ = _ := by rw [brC', colW]; ring

/-- The coefficients `i ≥ 1` of the weight of a branch have one more power of `m`. -/
theorem norm_arr_zero_le {s : ℂ} (hs : 0 < s.re) (m : ℕ) {i : ℕ} (hi : i ≠ 0) :
    ‖arr s m i 0‖ ≤ 5 * ‖s‖ * brC' s m * (27 / 28) ^ i := by
  -- the coefficients of `φ` and of `φ − φ(0)` agree for `i ≥ 1`
  have hd := differentiableOn_gphi s [m]
  have e1 : arr s m i 0 = taylor (fun t => gphi s [m] t - gphi s [m] 0 * 1) i := by
    rw [taylor_sub_const_mul (r := 4 / 3) (by norm_num) hd (differentiableOn_const _)]
    have h1 : taylor (fun _ : ℂ => (1 : ℂ)) i = 0 := by
      rw [taylor, iteratedDeriv_const, if_neg hi, mul_zero]
    rw [h1, mul_zero, sub_zero, arr]
    simp
  have h := norm_taylor_le (r := 4 / 3) (ρ := 28 / 27) (M := 5 * ‖s‖ * brC' s m) (F := fun t => gphi s [m] t - gphi s [m] 0 * 1)
    (hd.sub_const _) (by norm_num) (by norm_num) (fun t ht => ?_) i
  · have e : ((28 : ℝ) / 27)⁻¹ = 27 / 28 := by norm_num
    rw [e] at h
    rw [e1]
    exact h
  · -- the mean value inequality
    have hder : ∀ u ∈ closedBall (0 : ℂ) (28 / 27), HasDerivWithinAt (gphi s [m])
        (-(2 * s) * (zt u + ((m : ℂ) + 1)) ^ (-(2 * s) - 1) * (3 / 2)) (closedBall 0 (28 / 27)) u := by
      intro u hu
      have hu' : ‖u‖ ≤ 28 / 27 := by simpa using hu
      have h1 : HasDerivAt (fun u => zt u + ((m : ℂ) + 1)) (3 / 2) u := by
        unfold zt
        simpa using (((hasDerivAt_id u).const_mul (3 / 2 : ℂ)).const_add 1).add_const ((m : ℂ) + 1)
      have h2 : zt u + ((m : ℂ) + 1) ∈ Complex.slitPlane := by
        left
        have h3 := norm_letter_ge hu' m
        have h4 : (0 : ℝ) < 4 / 9 * (m + 1) := by positivity
        linarith
      have h3 := h1.cpow_const (c := -(2 * s)) h2
      have e2 : gphi s [m] = fun u => (zt u + ((m : ℂ) + 1)) ^ (-(2 * s)) := by funext u; simp [gphi, phi]
      rw [e2]
      exact h3.hasDerivWithinAt
    have hb : ∀ u ∈ closedBall (0 : ℂ) (28 / 27),
        ‖-(2 * s) * (zt u + ((m : ℂ) + 1)) ^ (-(2 * s) - 1) * (3 / 2)‖ ≤ 3 * ‖s‖ * (brC s m * (4 / 9 * ((m : ℝ) + 1))⁻¹) := by
      intro u hu
      have hu' : ‖u‖ ≤ 28 / 27 := by simpa using hu
      have h3 := norm_letter_ge hu' m
      have h4 : (0 : ℝ) < 4 / 9 * (m + 1) := by positivity
      have h5 : zt u + ((m : ℂ) + 1) ≠ 0 := fun h0 => by rw [h0] at h3; simp at h3; linarith
      have h6 := norm_gphi_le hs m hu'
      simp only [gphi, phi, mul_one] at h6
      rw [Complex.cpow_sub _ _ h5, Complex.cpow_one, norm_mul, norm_mul, norm_div, norm_neg, norm_mul]
      have h7 : ‖zt u + ((m : ℂ) + 1)‖⁻¹ ≤ (4 / 9 * ((m : ℝ) + 1))⁻¹ := inv_anti₀ h4 (h3.trans (Complex.re_le_norm _))
      rw [div_eq_mul_inv]
      have e3 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have e4 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      rw [e3, e4]
      calc 2 * ‖s‖ * (‖(zt u + ((m : ℂ) + 1)) ^ (-(2 * s))‖ * ‖zt u + ((m : ℂ) + 1)‖⁻¹) * (3 / 2)
          ≤ 2 * ‖s‖ * (brC s m * (4 / 9 * ((m : ℝ) + 1))⁻¹) * (3 / 2) := by
            have := brC_nonneg s m
            gcongr
        _ = _ := by ring
    have h2 := (convex_closedBall (0 : ℂ) (28 / 27)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
      (mem_closedBall_self (by norm_num)) (show t ∈ closedBall (0 : ℂ) (28 / 27) by simp [ht])
    rw [sub_zero, ht] at h2
    rw [mul_one]
    refine h2.trans ?_
    rw [brC', mul_inv]
    have h3 : 0 ≤ ‖s‖ * (brC s m * ((m : ℝ) + 1)⁻¹) := mul_nonneg (norm_nonneg _) (mul_nonneg (brC_nonneg s m) (by positivity))
    have e5 : 3 * ‖s‖ * (brC s m * ((4 / 9 : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹)) * (28 / 27) =
        7 * (‖s‖ * (brC s m * ((m : ℝ) + 1)⁻¹)) := by ring
    rw [e5]
    have e6 : 5 * ‖s‖ * (brC s m * (3 / 2 * ((m : ℝ) + 1)⁻¹)) = 15 / 2 * (‖s‖ * (brC s m * ((m : ℝ) + 1)⁻¹)) := by ring
    rw [e6]
    linarith

/-! ## The matrix -/

/-- The coefficients of the sum of the weights, `∑ (z + m + 1)^{−2s}`: the zeroth is `ζ(2s) − 1`. -/
def extCol (s : ℂ) (i : ℕ) : ℂ := if i = 0 then riemannZeta (2 * s) - 1 else ∑' m, arr s m i 0

/-- **The matrix of Mayer's operator for `Re s > 0`, `s ≠ ½`.** -/
def extM (s : ℂ) (i k : ℕ) : ℂ := ∑' m, brk s m i k + c₀ ^ k * extCol s i

/-- `det (1 − L_s)`, continued. -/
def detMinus (s : ℂ) : ℂ := fdet fun i k => -extM s i k

/-- `det (1 + L_s)`, continued. -/
def detPlus (s : ℂ) : ℂ := fdet (extM s)

theorem arr_zero_zero (s : ℂ) (m : ℕ) : arr s m 0 0 = 1 / ((m : ℂ) + 2) ^ (2 * s) := by
  have e : zt 0 + ((m : ℂ) + 1) = (m : ℂ) + 2 := by simp [zt]; ring
  simp only [arr, taylor, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, gphi,
    phi]
  rw [e, Complex.cpow_neg, one_div]

theorem hasSum_arr_zero {s : ℂ} (hs : 1 / 2 < s.re) (i : ℕ) : HasSum (fun m => arr s m i 0) (extCol s i) := by
  have hsum := (hasSum_entry hs i 0).summable
  by_cases hi : i = 0
  · subst hi
    rw [extCol, if_pos rfl]
    have h2 : 1 < (2 * s).re := by simp; linarith
    have h1 : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 * s) := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h2)
      refine this.congr fun n => ?_
      push_cast; rfl
    have h3 := zeta_eq_tsum_one_div_nat_add_one_cpow h2
    rw [h1.tsum_eq_zero_add] at h3
    have e : ∀ m : ℕ, arr s m 0 0 = 1 / (((m + 1 : ℕ) : ℂ) + 1) ^ (2 * s) := fun m => by
      rw [arr_zero_zero]; push_cast; ring_nf
    have h4 : riemannZeta (2 * s) - 1 = ∑' m, arr s m 0 0 := by
      rw [h3, tsum_congr e]; simp
    rw [h4]
    exact hsum.hasSum
  · rw [extCol, if_neg hi]; exact hsum.hasSum

theorem summable_brk {s : ℂ} (hs : 0 < s.re) (i k : ℕ) : Summable fun m => ‖brk s m i k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_brk_le hs m i k)
    (((summable_brC' hs).mul_right _).mul_right _)

/-- **For `Re s > ½` it is the matrix of `mayerOp s`.** -/
theorem entry_eq_extM {s : ℂ} (hs : 1 / 2 < s.re) (i k : ℕ) : entry (mayerOp s) i k = extM s i k := by
  have h1 := (summable_brk (by linarith : 0 < s.re) i k).of_norm.hasSum.add ((hasSum_arr_zero hs i).mul_left (c₀ ^ k))
  refine (hasSum_entry hs i k).unique (h1.congr_fun fun m => ?_)
  rw [brk]; ring

theorem detMinus_eq {s : ℂ} (hs : 1 / 2 < s.re) : detMinus s = Det (mayerOp s) := by
  rw [detMinus, Det]; congr 1; funext i k; rw [entry_eq_extM hs]

theorem detPlus_eq {s : ℂ} (hs : 1 / 2 < s.re) : detPlus s = Det (-mayerOp s) := by
  rw [detPlus, Det]; congr 1; funext i k
  rw [← entry_eq_extM hs]; simp [entry]

/-- **The product of the two continued determinants is the zeta function of the closed orbits**, `Re s > 1`. -/
theorem det_mul_eq_selbergZeta {s : ℂ} (hs : 1 < s.re) : detMinus s * detPlus s = selbergZeta s := by
  rw [detMinus_eq (by linarith), detPlus_eq (by linarith), mayer_selberg hs]

/-- The size of the matrix. -/
def extK (s : ℂ) (B : ℝ) : ℝ := B + ‖riemannZeta (2 * s) - 1‖ + 5 * ‖s‖ * B

theorem norm_extCol_le {s : ℂ} (hs : 0 < s.re) {D : ℕ → ℝ} (hD : Summable D) (hb : ∀ m, brC' s m ≤ D m) (i : ℕ) :
    ‖extCol s i‖ ≤ (‖riemannZeta (2 * s) - 1‖ + 5 * ‖s‖ * ∑' m, D m) * (27 / 28) ^ i := by
  have hD0 : 0 ≤ ∑' m, D m := tsum_nonneg fun m => (brC'_nonneg s m).trans (hb m)
  by_cases hi : i = 0
  · subst hi
    rw [extCol, if_pos rfl, pow_zero, mul_one]
    have : 0 ≤ 5 * ‖s‖ * ∑' m, D m := by positivity
    linarith
  · rw [extCol, if_neg hi]
    have h1 : HasSum (fun m => 5 * ‖s‖ * D m * (27 / 28) ^ i) (5 * ‖s‖ * (∑' m, D m) * (27 / 28) ^ i) :=
      (hD.hasSum.mul_left _).mul_right _
    refine (tsum_of_norm_bounded h1 fun m => (norm_arr_zero_le hs m hi).trans ?_).trans ?_
    · have := hb m
      gcongr
    · have : 0 ≤ ‖riemannZeta (2 * s) - 1‖ := norm_nonneg _
      gcongr
      linarith

theorem norm_extM_le {s : ℂ} (hs : 0 < s.re) {D : ℕ → ℝ} (hD : Summable D) (hb : ∀ m, brC' s m ≤ D m) (i k : ℕ) :
    ‖extM s i k‖ ≤ extK s (∑' m, D m) * (27 / 28) ^ i * (colW k + (2 / 3) ^ k) := by
  have hD0 : 0 ≤ ∑' m, D m := tsum_nonneg fun m => (brC'_nonneg s m).trans (hb m)
  have hz : 0 ≤ ‖riemannZeta (2 * s) - 1‖ := norm_nonneg _
  have h1 : ‖∑' m, brk s m i k‖ ≤ (∑' m, D m) * colW k * (27 / 28) ^ i :=
    tsum_of_norm_bounded ((hD.hasSum.mul_right _).mul_right _) fun m => (norm_brk_le hs m i k).trans (by
      have := hb m
      have := colW_nonneg k
      gcongr)
  have h2 : ‖c₀ ^ k * extCol s i‖ ≤ (2 / 3) ^ k * ((‖riemannZeta (2 * s) - 1‖ + 5 * ‖s‖ * ∑' m, D m) * (27 / 28) ^ i) := by
    rw [norm_mul, norm_pow, norm_c₀]
    exact mul_le_mul_of_nonneg_left (norm_extCol_le hs hD hb i) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 := colW_nonneg k
  have h4 : 0 ≤ 5 * ‖s‖ * ∑' m, D m := by positivity
  have e : extK s (∑' m, D m) * (27 / 28) ^ i * (colW k + (2 / 3) ^ k) -
      ((∑' m, D m) * colW k * (27 / 28) ^ i +
        (2 / 3) ^ k * ((‖riemannZeta (2 * s) - 1‖ + 5 * ‖s‖ * ∑' m, D m) * (27 / 28) ^ i)) =
      (27 / 28) ^ i * ((‖riemannZeta (2 * s) - 1‖ + 5 * ‖s‖ * ∑' m, D m) * colW k + (∑' m, D m) * (2 / 3) ^ k) := by
    rw [extK]; ring
  have : 0 ≤ (27 / 28 : ℝ) ^ i * ((‖riemannZeta (2 * s) - 1‖ + 5 * ‖s‖ * ∑' m, D m) * colW k + (∑' m, D m) * (2 / 3) ^ k) := by
    positivity
  linarith

theorem summable_colW' : Summable fun k => colW k + (2 / 3 : ℝ) ^ k :=
  summable_colW.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem rowBound_extM {s : ℂ} (hs : 0 < s.re) : ∃ R, RowBound (extM s) R :=
  ⟨_, rowBound_of_prod (hasSum_geo.summable.mul_left _) summable_colW'
    (norm_extM_le hs (summable_brC' hs) fun _ => le_rfl)⟩

/-! ## Dependence on `s` -/

/-- The region of continuation. -/
def extU : Set ℂ := {s | 0 < s.re} \ {1 / 2}

theorem isOpen_extU : IsOpen extU := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

theorem differentiable_arr (m i k : ℕ) : Differentiable ℂ fun s => arr s m i k := by
  have hV : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => gphi p.1 [m] p.2 * gtau [m] p.2 ^ k) (univ ×ˢ ball (0 : ℂ) (4 / 3)) := by
    rintro ⟨s, t⟩ ⟨-, ht⟩
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => gtau [m] p.2) (s, t) :=
      AnalyticAt.fun_comp (f := fun p : ℂ × ℂ => p.2) (((differentiableOn_gtau [m]).analyticOnNhd isOpen_ball) t ht) analyticAt_snd
    have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => zt p.2 + ((m : ℂ) + 1)) (s, t) := by
      unfold zt
      exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_snd))).add analyticAt_const
    have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => (zt p.2 + ((m : ℂ) + 1)) ^ (-(2 * p.1))) (s, t) :=
      h2.cpow (analyticAt_const.mul analyticAt_fst).neg (Or.inl (re_add_letter (zt_mem_halfPl (by simpa using ht)) m))
    have h4 : (fun p : ℂ × ℂ => gphi p.1 [m] p.2) = fun p : ℂ × ℂ => (zt p.2 + ((m : ℂ) + 1)) ^ (-(2 * p.1)) := by
      funext p; simp [gphi, phi]
    exact (h4 ▸ h3).mul (h1.pow k)
  intro s
  have h1 := (analytic_iteratedDeriv hV i) (s, 0) ⟨mem_univ _, mem_ball_self (by norm_num)⟩
  have h2 : AnalyticAt ℂ (fun s : ℂ => (s, (0 : ℂ))) s := analyticAt_id.prod analyticAt_const
  have h3 : AnalyticAt ℂ (fun s : ℂ => iteratedDeriv i (fun t => gphi s [m] t * gtau [m] t ^ k) 0) s := AnalyticAt.fun_comp (f := fun s : ℂ => (s, (0 : ℂ))) h1 h2
  exact (h3.differentiableAt).const_mul _

/-- One summable majorant of the branches on a small disc. -/
theorem local_majorant {s₀ : ℂ} (hs₀ : s₀ ∈ extU) : ∃ δ : ℝ, 0 < δ ∧ closedBall s₀ δ ⊆ extU ∧
    ∃ D : ℕ → ℝ, Summable D ∧ ∀ s ∈ ball s₀ δ, ∀ m, brC' s m ≤ D m := by
  obtain ⟨δ₁, hδ₁, h1⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_extU.mem_nhds hs₀)
  have hre : 0 < s₀.re := hs₀.1
  set δ : ℝ := min δ₁ (s₀.re / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (by linarith)
  refine ⟨δ, hδ0, (closedBall_subset_closedBall (min_le_left _ _)).trans h1, fun m =>
    Real.exp (2 * π * (|s₀.im| + δ)) * (4 / 9 : ℝ) ^ (-(2 * (s₀.re + δ))) * (((m : ℝ) + 1) ^ (-s₀.re - 1)) * (3 / 2), ?_, ?_⟩
  · refine (Summable.mul_left _ ?_).mul_right _
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s₀.re - 1 < -1))
    exact_mod_cast this
  · intro s hs m
    rw [mem_ball_iff_norm] at hs
    have h2 := abs_lt.1 ((Complex.abs_re_le_norm (s - s₀)).trans_lt hs)
    have h3 := (Complex.abs_im_le_norm (s - s₀)).trans_lt hs
    simp only [Complex.sub_re, Complex.sub_im] at h2 h3
    have h4 : |s.im| ≤ |s₀.im| + δ := by
      have := abs_sub_abs_le_abs_sub s.im s₀.im
      linarith
    have h5 : δ ≤ s₀.re / 2 := min_le_right _ _
    have hm : (1 : ℝ) ≤ m + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hm0 : (0 : ℝ) < m + 1 := by linarith
    show brC' s m ≤ Real.exp (2 * π * (|s₀.im| + δ)) * (4 / 9 : ℝ) ^ (-(2 * (s₀.re + δ))) *
      (((m : ℝ) + 1) ^ (-s₀.re - 1)) * (3 / 2)
    rw [brC', brC, Real.mul_rpow (by norm_num) hm0.le]
    have h6 : ((m : ℝ) + 1) ^ (-(2 * s.re)) * ((m : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1) ^ (-s₀.re - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm0]
      exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
    have h7 : (4 / 9 : ℝ) ^ (-(2 * s.re)) ≤ (4 / 9 : ℝ) ^ (-(2 * (s₀.re + δ))) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h8 : Real.exp (2 * π * |s.im|) ≤ Real.exp (2 * π * (|s₀.im| + δ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 (by positivity))
    calc Real.exp (2 * π * |s.im|) * ((4 / 9 : ℝ) ^ (-(2 * s.re)) * ((m : ℝ) + 1) ^ (-(2 * s.re))) * (3 / 2 * ((m : ℝ) + 1)⁻¹)
        = Real.exp (2 * π * |s.im|) * (4 / 9 : ℝ) ^ (-(2 * s.re)) * (((m : ℝ) + 1) ^ (-(2 * s.re)) * ((m : ℝ) + 1)⁻¹) * (3 / 2) := by
          ring
      _ ≤ _ := by gcongr

theorem differentiableOn_extM {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ extU) {D : ℕ → ℝ} (hD : Summable D)
    (hb : ∀ s ∈ U, ∀ m, brC' s m ≤ D m) {S : ℝ} (hS : ∀ s ∈ U, ‖s‖ ≤ S) (i k : ℕ) :
    DifferentiableOn ℂ (fun s => extM s i k) U := by
  have hre : ∀ s ∈ U, 0 < s.re := fun s hs => (hsub hs).1
  refine DifferentiableOn.add ?_ (DifferentiableOn.const_mul ?_ _)
  · refine Complex.differentiableOn_tsum_of_summable_norm (u := fun m => D m * colW k * (27 / 28) ^ i)
      ((hD.mul_right _).mul_right _) (fun m => ?_) hU fun m s hs => (norm_brk_le (hre s hs) m i k).trans ?_
    · exact ((differentiable_arr m i k).sub ((differentiable_arr m i 0).const_mul _)).differentiableOn
    · have := hb s hs m
      have := colW_nonneg k
      gcongr
  · by_cases hi : i = 0
    · simp only [extCol, hi, if_true]
      intro s hs
      have h1 : 2 * s ≠ 1 := fun h => (hsub hs).2 (by
        show s = 1 / 2
        linear_combination h / 2)
      have h2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (2 * s)) s :=
        DifferentiableAt.comp s (differentiableAt_riemannZeta h1) (by fun_prop)
      exact (h2.sub_const 1).differentiableWithinAt
    · simp only [extCol, hi, if_false]
      refine Complex.differentiableOn_tsum_of_summable_norm (u := fun m => 5 * S * D m * (27 / 28) ^ i)
        ((hD.mul_left _).mul_right _) (fun m => (differentiable_arr m i 0).differentiableOn) hU
        fun m s hs => (norm_arr_zero_le (hre s hs) m hi).trans ?_
      have h1 := hb s hs m
      have h2 := hS s hs
      have h3 := brC'_nonneg s m
      have h4 : 0 ≤ S := (norm_nonneg _).trans h2
      gcongr

/-- **Both determinants are holomorphic** on `Re s > 0`, `s ≠ ½`. -/
theorem differentiableOn_fdet_extM (c : ℂ) : DifferentiableOn ℂ (fun s => fdet fun i k => c * extM s i k) extU := by
  intro s₀ hs₀
  obtain ⟨δ, hδ, hsub, D, hD, hb⟩ := local_majorant hs₀
  have hS : ∀ s ∈ ball s₀ δ, ‖s‖ ≤ ‖s₀‖ + δ := fun s hs => by
    rw [mem_ball_iff_norm] at hs
    linarith [norm_sub_norm_le s s₀]
  -- `ζ(2s)` is bounded on the closed disc
  have hζ : ContinuousOn (fun s : ℂ => riemannZeta (2 * s) - 1) (closedBall s₀ δ) := fun s hs => by
    have h1 : 2 * s ≠ 1 := fun h => (hsub hs).2 (by
      show s = 1 / 2
      linear_combination h / 2)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (2 * s)) s :=
      DifferentiableAt.comp s (differentiableAt_riemannZeta h1) (by fun_prop)
    exact (h2.sub_const 1).continuousAt.continuousWithinAt
  obtain ⟨Z, hZ⟩ := (isCompact_closedBall s₀ δ).exists_bound_of_continuousOn hζ
  have hball : ball s₀ δ ⊆ extU := ball_subset_closedBall.trans hsub
  have hne : s₀ ∈ ball s₀ δ := mem_ball_self hδ
  have hD0 : 0 ≤ ∑' m, D m := tsum_nonneg fun m => (brC'_nonneg s₀ m).trans (hb s₀ hne m)
  set K : ℝ := ‖c‖ * ((∑' m, D m) + Z + 5 * (‖s₀‖ + δ) * ∑' m, D m) with hK
  have hrow : ∀ s ∈ ball s₀ δ, RowBound (fun i k => c * extM s i k) fun i =>
      K * (27 / 28) ^ i * ∑' k, (colW k + (2 / 3 : ℝ) ^ k) := fun s hs => by
    refine rowBound_of_prod (hasSum_geo.summable.mul_left K) summable_colW' fun i k => ?_
    rw [norm_mul]
    have h1 := norm_extM_le (hball hs).1 hD (hb s hs) i k
    have h2 : extK s (∑' m, D m) ≤ (∑' m, D m) + Z + 5 * (‖s₀‖ + δ) * ∑' m, D m := by
      rw [extK]
      have h3 := hZ s (ball_subset_closedBall hs)
      have h4 := hS s hs
      gcongr
    have h5 := colW_nonneg k
    calc ‖c‖ * ‖extM s i k‖ ≤ ‖c‖ * (extK s (∑' m, D m) * (27 / 28) ^ i * (colW k + (2 / 3) ^ k)) := by gcongr
      _ ≤ ‖c‖ * (((∑' m, D m) + Z + 5 * (‖s₀‖ + δ) * ∑' m, D m) * (27 / 28) ^ i * (colW k + (2 / 3) ^ k)) := by gcongr
      _ = _ := by rw [hK]; ring
  have h1 := differentiableOn_fdet (A := fun s i k => c * extM s i k) isOpen_ball hrow fun i k =>
    (differentiableOn_extM isOpen_ball hball hD hb hS i k).const_mul c
  exact (h1.differentiableAt (ball_mem_nhds _ hδ)).differentiableWithinAt

theorem differentiableOn_detMinus : DifferentiableOn ℂ detMinus extU := by
  refine (differentiableOn_fdet_extM (-1)).congr fun s _ => ?_
  rw [detMinus]; congr 1; funext i k; ring

theorem differentiableOn_detPlus : DifferentiableOn ℂ detPlus extU := by
  refine (differentiableOn_fdet_extM 1).congr fun s _ => ?_
  rw [detPlus]; congr 1; funext i k; ring

/-! ## The odd waves are zeros of `det (1 + L_s)` -/

theorem pt_injective {a b : W} (h : ∀ (t : ℂ) (ht : ‖t‖ ≤ 1), pt t ht a = pt t ht b) : a = b := by
  have h0 : ∀ (t : ℂ) (ht : ‖t‖ ≤ 1), pt t ht (a - b) = (fun _ : ℂ => (0 : ℂ)) t := fun t ht => by
    rw [map_sub, h t ht, sub_self]
  have h1 : ∀ k, (a - b) k = 0 := fun k => by
    rw [coeff_eq_integral (F := fun _ => 0) (differentiableOn_const _) h0 k]
    simp [circleIntegral]
  rw [← sub_eq_zero]
  ext k
  exact h1 k

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The period function of the wave as an element of `W`. -/
theorem exists_wave_vec (h : HeckeWave ψ s lam) : ∃ a : W, ∀ z ∈ disc, fn a z = perW ψ s z := by
  have hd : DifferentiableOn ℂ (fun t => perW ψ s (zt t)) (ball 0 (4 / 3)) :=
    (differentiableOn_perW h).comp differentiable_zt.differentiableOn mapsTo_zt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (28 / 27)).exists_bound_of_continuousOn
    (hd.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))))
  have h1 := norm_taylor_le hd (ρ := 28 / 27) (M := M) (by norm_num) (by norm_num) fun t ht => hM t (by simpa using ht)
  have e : ((28 : ℝ) / 27)⁻¹ = 27 / 28 := by norm_num
  rw [e] at h1
  refine ⟨mkW (taylor fun t => perW ψ s (zt t)) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1
    (hasSum_geo.summable.mul_left M)), fun z hz => ?_⟩
  have h2 := hasSum_taylor hd (t := tz z) (by linarith [norm_tz_le hz])
  rw [zt_tz] at h2
  exact h2.tsum_eq

/-- **The parameter of every odd Hecke wave is a zero of `det (1 + L_s)`.** -/
theorem detPlus_wave (h : HeckeWave ψ s lam) : detPlus s = 0 := by
  have hs : 0 < s.re := by rw [h.half]; norm_num
  obtain ⟨a, ha⟩ := exists_wave_vec h
  -- the value at `z = 0` vanishes
  have h0disc : (0 : ℂ) ∈ disc := by simp [disc]; norm_num
  have hzero : ∑' k, c₀ ^ k * a k = 0 := by
    have h1 := ha 0 h0disc
    rw [perW_zero h, fn] at h1
    rw [← h1]
    exact tsum_congr fun k => by rw [mul_comm]; rfl
  have hc₀ : ‖c₀‖ ≤ 1 := by rw [norm_c₀]; norm_num
  have hsc : Summable fun k => c₀ ^ k * a k := by
    refine (summable_pt a hc₀).of_norm.congr fun k => mul_comm _ _
  -- the coefficients of a branch applied to the vector
  have hbr : ∀ m i, HasSum (fun k => brk s m i k * a k) (branch s m a i) := fun m i => by
    have h1 := hasSum_apply (branch s m) a i
    have h2 := h1.sub (hsc.hasSum.mul_left (arr s m i 0))
    rw [hzero, mul_zero, sub_zero] at h2
    refine h2.congr_fun fun k => ?_
    rw [entry_branch hs, brk]; ring
  have hak : ∀ k, ‖a k‖ ≤ ‖a‖ := fun k => lp.norm_apply_le_norm (by simp) a k
  have hbig : ∀ i, Summable fun p : ℕ × ℕ => ‖brk s p.1 i p.2 * a p.2‖ := fun i => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (((summable_brC' hs).mul_of_nonneg summable_colW (brC'_nonneg s) colW_nonneg).mul_right ((27 / 28) ^ i * ‖a‖))
    rw [norm_mul]
    calc ‖brk s p.1 i p.2‖ * ‖a p.2‖ ≤ brC' s p.1 * colW p.2 * (27 / 28) ^ i * ‖a‖ :=
          mul_le_mul (norm_brk_le hs _ _ _) (hak _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (brC'_nonneg s _) (colW_nonneg _)) (by positivity))
      _ = _ := by ring
  have hbn : ∀ m, ‖branch s m a‖ ≤ brC' s m * ((∑' k, colW k) * ‖a‖ * 28) := fun m => by
    rw [norm_W]
    have h1 : ∀ i, ‖branch s m a i‖ ≤ brC' s m * ((∑' k, colW k) * ‖a‖) * (27 / 28) ^ i := fun i => by
      rw [← (hbr m i).tsum_eq]
      have h2 : HasSum (fun k => brC' s m * (colW k * ‖a‖) * (27 / 28) ^ i) (brC' s m * ((∑' k, colW k) * ‖a‖) * (27 / 28) ^ i) :=
        ((summable_colW.hasSum.mul_right _).mul_left _).mul_right _
      refine tsum_of_norm_bounded h2 fun k => ?_
      rw [norm_mul]
      calc ‖brk s m i k‖ * ‖a k‖ ≤ brC' s m * colW k * (27 / 28) ^ i * ‖a‖ :=
            mul_le_mul (norm_brk_le hs _ _ _) (hak _) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (brC'_nonneg s _) (colW_nonneg _)) (by positivity))
        _ = _ := by ring
    have h3 := (summable_W (branch s m a)).tsum_le_tsum h1 (hasSum_geo.summable.mul_left _)
    rw [tsum_mul_left, hasSum_geo.tsum_eq] at h3
    linarith
  -- the sum of the branches is `−a`
  have hS : Summable fun m => branch s m a := Summable.of_norm_bounded ((summable_brC' hs).mul_right _) hbn
  have hsum : ∑' m, branch s m a = -a := by
    refine pt_injective fun t ht => ?_
    have hz : zt t ∈ disc := by
      simp only [disc, mem_closedBall, dist_eq_norm]
      have : ‖tz (zt t)‖ ≤ 1 := by rwa [tz_zt]
      rw [norm_tz] at this; linarith
    have hptfn : ∀ b : W, pt t ht b = fn b (zt t) := fun b => by simp only [fn, tz_zt, pt_apply]
    have h1 := ((pt t ht).hasSum hS.hasSum).tsum_eq
    rw [← h1, map_neg, hptfn a, ha _ hz]
    have h2 := mayer_perW h (z := zt t) (by linarith [disc_re hz])
    rw [← h2, mayer]
    refine tsum_congr fun m => ?_
    have h3 := acts_branch hs m a (zt t) hz
    show pt t ht (branch s m a) = _
    rw [hptfn, h3, ha _ (psi_mem_disc hz)]
    simp [phi, psi]
  -- the null vector
  have hnull : ∀ i, a i + ∑' k, extM s i k * a k = 0 := fun i => by
    have h1 : ∑' m, branch s m a i = -a i := by
      have h2 := ((ev i).hasSum hS.hasSum).tsum_eq
      rw [hsum] at h2
      simpa using h2
    have h3 : ∑' k, extM s i k * a k = ∑' m, branch s m a i := by
      have h4 := (hbig i).of_norm
      have h5 : ∑' m, ∑' k, brk s m i k * a k = ∑' k, ∑' m, brk s m i k * a k :=
        (Summable.tsum_comm (f := fun k m => brk s m i k * a k) h4.prod_symm)
      rw [← tsum_congr fun m => (hbr m i).tsum_eq, h5]
      have h6 : Summable fun k => ∑' m, brk s m i k * a k := h4.prod_symm.prod
      have h7 : ∀ k, extM s i k * a k = (∑' m, brk s m i k * a k) + extCol s i * (c₀ ^ k * a k) := fun k => by
        rw [extM, tsum_mul_right]; ring
      rw [tsum_congr h7, h6.tsum_add (hsc.mul_left _), tsum_mul_left, hzero, mul_zero, add_zero]
    rw [h3, h1, add_neg_cancel]
  obtain ⟨R, hR⟩ := rowBound_extM hs
  have hne : ∃ j, a j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hz0⟩ := exists_perW_ne_zero h
    refine hz0 ?_
    rw [← ha z (ball_subset_closedBall hz), fn]
    simp [hcon]
  exact fdet_eq_zero hR ((summable_W a).of_norm.tendsto_atTop_zero) hne hnull

end RH.GravityLaw.ClassicalLimit
