import Vendor.Whole.Jan02.PrimeClusters.ThetaError
import Vendor.Whole.Jan01.BoundedGaps.PiBound

/-!
# Bombieri–Vinogradov for `θ`, from the tree's primes in progressions

DeepMind's sieve asks for one analytic input, `Chebyshev.ThetaBombieriVinogradov`: the errors of `θ` in progressions, summed over
the moduli `q ≤ Q ≤ √x / log^B x`, are at most `C x / log^A x`. They prove it by the large sieve, Vaughan's identity and Siegel–Walfisz, in
18 files. Here it is one page: the tree has the error of each modulus separately, of square-root size with one constant
(`RH.BoundedGaps.theta_AP_bound`, from the tree's GRH for Dirichlet `L`-functions).

* `maxTheta_le`: `E_θ(x; q) ≤ C √x log⁴ x` for every `1 ≤ q ≤ x`, `x ≥ 3`.
* **`thetaBombieriVinogradov`**: DeepMind's statement word for word, with `B = A + 4`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeClusters

open Finset RH.BoundedGaps

/-- The tree's weighted sum is the error of `θ` in one class. -/
theorem sum_dAP_eq (q a : ℕ) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, dAP q (a : ZMod q) n = Chebyshev.thetaIntMod x q a - Chebyshev.theta x / q.totient := by
  have e : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext n; simp [Nat.succ_le_iff]
  have h1 : ∑ n ∈ Ioc 0 ⌊x⌋₊, wAP q (a : ZMod q) n = Chebyshev.thetaIntMod x q a := by
    rw [Chebyshev.thetaIntMod_eq_thetaMod, Chebyshev.thetaMod_def, sum_filter]
    exact sum_congr rfl fun n _ => by simp [wAP]
  have h2 : ∑ n ∈ Ioc 0 ⌊x⌋₊, wP n = Chebyshev.theta x := by
    rw [Chebyshev.theta, sum_filter]
    exact sum_congr rfl fun n _ => by simp [wP]
  unfold dAP
  rw [sum_sub_distrib, ← sum_div, e, h1, h2]

/-- **The error of `θ` for one modulus**, of square-root size, one constant for every `q ≤ x`. -/
theorem maxTheta_le : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x →
    Chebyshev.maxThetaModError x q ≤ C * Real.sqrt x * Real.log x ^ 4 := by
  obtain ⟨C₁, hC₁, h⟩ := theta_AP_bound
  refine ⟨9 * C₁ + 480, by positivity, fun x hx q hq hqx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have : NeZero q := ⟨by omega⟩
  refine Chebyshev.maxThetaModError_le (by positivity) fun a ha => ?_
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2
  rw [← sum_dAP_eq]
  set k := ⌊x⌋₊ with hk
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0.le
  have hk3 : 3 ≤ k := Nat.le_floor (by exact_mod_cast hx)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL4 : 1 ≤ Real.log x ^ 4 := one_le_pow₀ hL1
  rcases le_or_gt 16 k with h16 | h16
  · refine (h q a hu k h16).trans ?_
    have hlogq : Real.log ((q : ℝ) + 1) ≤ 2 * Real.log x := by
      have h1 : Real.log ((q : ℝ) + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlq0 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith [q.cast_nonneg (α := ℝ)])
    have hsq : (1 + Real.log ((q : ℝ) + 1)) ^ 2 ≤ 9 * Real.log x ^ 2 := by nlinarith
    have hlk : Real.log k ≤ Real.log x := Real.log_le_log hk0 hkx
    have hlk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    calc C₁ * (1 + Real.log ((q : ℝ) + 1)) ^ 2 * Real.sqrt k * Real.log k ^ 2
        ≤ C₁ * (9 * Real.log x ^ 2) * Real.sqrt x * Real.log x ^ 2 := by gcongr
      _ = 9 * C₁ * Real.sqrt x * Real.log x ^ 4 := by ring
      _ ≤ (9 * C₁ + 480) * Real.sqrt x * Real.log x ^ 4 := by gcongr; linarith
  · have h1 : |∑ n ∈ Icc 1 k, dAP q (a : ZMod q) n| ≤ ∑ n ∈ Icc 1 k, (30 : ℝ) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => (abs_dAP_le q _ n).trans (by
        have : (n : ℝ) ≤ 15 := by exact_mod_cast (by have := (mem_Icc.mp hn).2; omega : n ≤ 15)
        linarith))
    have h2 : ∑ n ∈ Icc 1 k, (30 : ℝ) ≤ 480 := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : ((k + 1 - 1 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : k + 1 - 1 ≤ 15)
      linarith
    have h3 : (1 : ℝ) ≤ Real.sqrt x * Real.log x ^ 4 := one_le_mul_of_one_le_of_one_le hs1 hL4
    have h4 : (480 : ℝ) ≤ (9 * C₁ + 480) * (Real.sqrt x * Real.log x ^ 4) := by nlinarith
    calc _ ≤ (480 : ℝ) := h1.trans h2
      _ ≤ _ := h4
      _ = _ := by ring

end RH.PrimeClusters

/-- **Bombieri–Vinogradov for `θ`**, DeepMind's statement word for word, from the tree's primes in progressions. -/
theorem RH.PrimeClusters.thetaBombieriVinogradov : Chebyshev.ThetaBombieriVinogradov := by
  intro A hA
  obtain ⟨C, hC, h⟩ := RH.PrimeClusters.maxTheta_le
  refine ⟨A + 4, by linarith, C, hC, fun x hx Q hQ => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hL0 : 0 < Real.log x := by linarith
  have hQs : (Q : ℝ) ≤ Real.sqrt x :=
    hQ.trans (div_le_self (Real.sqrt_nonneg x) (Real.one_le_rpow hL1 (by linarith)))
  have hsx : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
  have h1 : (∑ q ∈ Finset.Icc 1 Q, Chebyshev.maxThetaModError x q) ≤
      ∑ q ∈ Finset.Icc 1 Q, C * Real.sqrt x * Real.log x ^ 4 :=
    Finset.sum_le_sum fun q hq => h x hx q (Finset.mem_Icc.mp hq).1
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (hQs.trans hsx))
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at h1
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_right hQ (by positivity)).trans (le_of_eq ?_)
  have hpow : Real.log x ^ (A + 4) = Real.log x ^ A * Real.log x ^ 4 := by
    rw [Real.rpow_add hL0]; norm_cast
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hA0 : Real.log x ^ A ≠ 0 := (Real.rpow_pos_of_pos hL0 A).ne'
  rw [hpow]
  field_simp
  rw [Real.sq_sqrt hx0.le]

end
