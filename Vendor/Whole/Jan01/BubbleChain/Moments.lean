import Vendor.Whole.Jan01.BubbleChain.Chain

/-!
# The bubble chain, step 2: the moments, and `∫₀¹ (−log u)ᵏ/(1 − u) du = k! ζ(k + 1)`

Tom, 2027-01-01: "Do these steps in order, then stop: 2. The moments ∫ηᵏe^(−mη) = k!/m^(k+1), and ∫₀¹(−log u)ᵏ/(1−u) = k! ζ(k+1)".
Plan: `dag/plans/2027-01-01_bubble_chain_lean.md`.

* **`moment`**: `∫₀^∞ ηᵏ e^{−mη} dη = k!/m^{k+1}` for `m > 0` (Mathlib's Gamma integral).
* `zr s = ∑ 1/(m + 1)ˢ`, `ζ(s)` at an integer `s ≥ 2`; **`zr_eq_riemannZeta`**: it is Mathlib's `riemannZeta s`; `zr_two`,
  `zr_four`: `π²/6`, `π⁴/90`.
* **`zeta_integral_eta`**: `∫₀^∞ ηᵏ e^{−η}/(1 − e^{−η}) dη = k! ζ(k + 1)` for `k ≥ 1`: the geometric series in `e^{−η}` summed term by
  term over the moments (`integral_tsum_of_summable_integral_norm`).
* **`zeta_integral`**: the same in `u = e^{−η}`: `∫₀¹ (−log u)ᵏ/(1 − u) du = k! ζ(k + 1)`.

**What it teaches.** Every zeta value in the bubble chain will come through this one integral: a power of the logarithm against the
simple pole at `u = 1`, which is the pole of `coth(η/2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory
open scoped Nat

/-- **The moments**: `∫₀^∞ ηᵏ e^{−mη} dη = k!/m^{k+1}`. -/
theorem moment (k : ℕ) {m : ℝ} (hm : 0 < m) : ∫ η in Ioi (0 : ℝ), η ^ k * exp (-(m * η)) = k ! / m ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hm
  rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast] at h
  rw [h, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div_pow]
  ring

theorem moment_integrable (k : ℕ) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun η : ℝ => η ^ k * exp (-(m * η))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := m)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos hm
  refine this.congr_fun (fun η _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-! ## Zeta at the integers -/

/-- `ζ(s) = ∑ 1/(m + 1)ˢ`. -/
def zr (s : ℕ) : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ s

theorem summable_zr {s : ℕ} (hs : 2 ≤ s) : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ s := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < s))
  simpa [Nat.cast_add, Nat.cast_one] using this

theorem hasSum_shift {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (h : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ s) a) : zr s = a := by
  have h1 := (hasSum_nat_add_iff' 1).2 h
  have h0 : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ s = 0 := by
    simp [zero_pow (by omega : s ≠ 0)]
  rw [h0, sub_zero] at h1
  unfold zr
  refine h1.tsum_eq.symm ▸ ?_
  congr 1; ext m; push_cast; ring

theorem zr_two : zr 2 = π ^ 2 / 6 := hasSum_shift (by norm_num) hasSum_zeta_two

theorem zr_four : zr 4 = π ^ 4 / 90 := hasSum_shift (by norm_num) hasSum_zeta_four

/-- **`zr s` is Mathlib's `ζ(s)`.** -/
theorem zr_eq_riemannZeta {s : ℕ} (hs : 2 ≤ s) : ((zr s : ℝ) : ℂ) = riemannZeta s := by
  have h2 : Summable fun m : ℕ => ((1 / ((m : ℝ) + 1) ^ s : ℝ) : ℂ) := Complex.ofRealCLM.summable (summable_zr hs)
  have hC : Summable fun n : ℕ => 1 / (n : ℂ) ^ s :=
    (summable_nat_add_iff 1).1 (h2.congr fun m => by push_cast; ring)
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < s), zr, Complex.ofReal_tsum, hC.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (by omega : s ≠ 0), div_zero, zero_add]
  congr 1; ext m; push_cast; ring

/-! ## The zeta integral -/

/-- The geometric series of the pole: `∑ₘ ηᵏ e^{−(m+1)η} = ηᵏ e^{−η}/(1 − e^{−η})`. -/
theorem geom_sum {k : ℕ} {η : ℝ} (hη : 0 < η) :
    ∑' m : ℕ, η ^ k * exp (-(((m : ℝ) + 1) * η)) = η ^ k * exp (-η) / (1 - exp (-η)) := by
  have h0 : 0 ≤ exp (-η) := (exp_pos _).le
  have h1 : exp (-η) < 1 := exp_lt_one_iff.2 (by linarith)
  have e : ∀ m : ℕ, η ^ k * exp (-(((m : ℝ) + 1) * η)) = η ^ k * exp (-η) * exp (-η) ^ m := fun m => by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [e]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

/-- **`∫₀^∞ ηᵏ e^{−η}/(1 − e^{−η}) dη = k! ζ(k + 1)`** for `k ≥ 1`. -/
theorem zeta_integral_eta {k : ℕ} (hk : 1 ≤ k) :
    ∫ η in Ioi (0 : ℝ), η ^ k * exp (-η) / (1 - exp (-η)) = k ! * zr (k + 1) := by
  set F : ℕ → ℝ → ℝ := fun m η => η ^ k * exp (-(((m : ℝ) + 1) * η)) with hF
  have hint : ∀ m, Integrable (F m) (volume.restrict (Ioi 0)) := fun m => moment_integrable k (by positivity)
  have hval : ∀ m : ℕ, ∫ η in Ioi (0 : ℝ), F m η = k ! / ((m : ℝ) + 1) ^ (k + 1) := fun m => moment k (by positivity)
  have hnorm : ∀ m : ℕ, ∫ η in Ioi (0 : ℝ), ‖F m η‖ = k ! / ((m : ℝ) + 1) ^ (k + 1) := fun m => by
    rw [← hval m]
    refine setIntegral_congr_fun measurableSet_Ioi fun η hη => ?_
    have : (0 : ℝ) ≤ η := le_of_lt hη
    exact Real.norm_of_nonneg (by simp only [hF]; positivity)
  have hsum : Summable fun m : ℕ => ∫ η in Ioi (0 : ℝ), ‖F m η‖ := by
    simp_rw [hnorm]
    have := (summable_zr (by omega : 2 ≤ k + 1)).mul_left (k ! : ℝ)
    refine this.congr fun m => ?_
    ring
  have key := integral_tsum_of_summable_integral_norm hint hsum
  rw [show (∫ η in Ioi (0 : ℝ), η ^ k * exp (-η) / (1 - exp (-η))) = ∫ η in Ioi (0 : ℝ), ∑' m, F m η from
    setIntegral_congr_fun measurableSet_Ioi fun η hη => (geom_sum hη).symm, ← key]
  simp_rw [hval]
  rw [zr, ← tsum_mul_left]
  congr 1; ext m; ring

/-- **`∫₀¹ (−log u)ᵏ/(1 − u) du = k! ζ(k + 1)`** for `k ≥ 1`. -/
theorem zeta_integral {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in Ioo (0 : ℝ) 1, (-log u) ^ k / (1 - u) = k ! * zr (k + 1) := by
  rw [← image_exp_neg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun η _ => exp_neg_deriv η)
    exp_neg_injOn, ← zeta_integral_eta hk]
  refine setIntegral_congr_fun measurableSet_Ioi fun η _ => ?_
  rw [smul_eq_mul, abs_neg, abs_of_pos (exp_pos _), log_exp, neg_neg]
  ring

/-- **Step 2 in one statement.** -/
theorem chain_step_two :
    (∀ (k : ℕ) (m : ℝ), 0 < m → ∫ η in Ioi (0 : ℝ), η ^ k * exp (-(m * η)) = k ! / m ^ (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → ∫ u in Ioo (0 : ℝ) 1, (-log u) ^ k / (1 - u) = k ! * zr (k + 1)) ∧
      (∀ s : ℕ, 2 ≤ s → ((zr s : ℝ) : ℂ) = riemannZeta s) ∧ zr 2 = π ^ 2 / 6 ∧ zr 4 = π ^ 4 / 90 :=
  ⟨fun k _ hm => moment k hm, fun _ hk => zeta_integral hk, fun _ hs => zr_eq_riemannZeta hs, zr_two, zr_four⟩

end RH.BubbleChain

end
