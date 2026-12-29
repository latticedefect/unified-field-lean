import Vendor.P2M.Theorems.Thm_Mertens_E1Lambda_ge
import Vendor.P2M.Theorems.Thm_Mertens_E1Lambda_le
import Vendor.Nov05.WeilCohnElkies
import Mathlib.NumberTheory.AbelSummation

/-!
# Mertens' first and second theorems over the primes

Tom, 2026-12-28: "Prove Mertens".

The tree has Mertens' first theorem in von Mangoldt form, from the PrimeNumberTheorem+ port: `E₁Λ x = Σ_{d ≤ x} Λ(d)/d − log x`
lies in `[−2, log 4 + 4]` for `x ≥ 1` (`Mertens.E1Lambda.ge`, `Mertens.E1Lambda.le`; the upstream second and third theorems were
not ported). Here:

* **`sum_vonMangoldt_eq`**: `Σ_{d ≤ M} Λ(d)/d = Σ_{p ≤ M} log p/p + T(M)`, `T(M)` the prime powers `p^k`, `k ≥ 2`
  (`RH.Hammer.WeilCohnElkies.vonMangoldt_regroup_vendored`), with `0 ≤ T(M) ≤ CT` (`T_nonneg`, `T_le`).
* **`S_sub_log_le`**: Mertens' first theorem over the primes, `|Σ_{p ≤ t} log p/p − log t| ≤ 6 + log 4 + CT` for `t ≥ 1`.
* **`recipSum_eq`**: Abel's summation (Mathlib's `sum_mul_eq_sub_sub_integral_mul`) with the weight `1/log t`:
  `Σ_{p ≤ x} 1/p = S(x)/log x + ∫_{3/2}^x S(t)/(t log² t) dt`.
* **`mertens_second`**: `Σ_{p ≤ x} 1/p − log log x → M₂`.
* **`mertens_log`**: `Σ_{p ≤ x} −log(1 − 1/p) − log log x → K = M₂ + H`, `H = Σ_p (−log(1 − 1/p) − 1/p)`.

The identification `K = γ` is `MertensThird.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MertensProd

open Real Finset Filter Topology MeasureTheory

/-! ## 1. Mertens' first theorem over the primes -/

/-- `log p / p` on the primes, `0` elsewhere. -/
def cLog (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- `Σ_{p ≤ M} log p / p`. -/
def SN (M : ℕ) : ℝ := ∑ k ∈ Icc 0 M, cLog k

/-- `S(t) = Σ_{p ≤ t} log p / p`. -/
def S (t : ℝ) : ℝ := SN ⌊t⌋₊

/-- The prime powers `p^k`, `k ≥ 2`, of the von Mangoldt sum up to `M`. -/
def T (M : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 2 M,
    if p ^ k ≤ M then Real.log p * (1 / ((p ^ k : ℕ) : ℝ)) else 0

theorem SN_eq_filter (M : ℕ) : SN M = ∑ p ∈ (Icc 1 M).filter Nat.Prime, Real.log p / p := by
  unfold SN cLog
  rw [← Finset.sum_filter]
  congr 1

/-- **The von Mangoldt sum is the prime sum plus the prime powers.** -/
theorem sum_vonMangoldt_eq (M : ℕ) :
    ∑ n ∈ Ioc 0 M, ArithmeticFunction.vonMangoldt n / (n : ℝ) = SN M + T M := by
  have h := RH.Hammer.WeilCohnElkies.vonMangoldt_regroup_vendored M (fun n => 1 / (n : ℝ))
  have hI : Ioc 0 M = Icc 1 M := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  have hL : ∑ n ∈ Ioc 0 M, ArithmeticFunction.vonMangoldt n / (n : ℝ) =
      ∑ n ∈ Icc 1 M, ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ)) := by
    rw [hI]; refine sum_congr rfl fun n _ => ?_; ring
  rw [hL, h, SN_eq_filter, T, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpM, hpp⟩ := mem_filter.1 hp
  have h1M : 1 ≤ M := (mem_Icc.1 hpM).1.trans (mem_Icc.1 hpM).2
  have hins : Icc 1 M = insert 1 (Icc 2 M) := by ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hins, sum_insert (by simp)]
  congr 1
  rw [if_pos (by simpa using (mem_Icc.1 hpM).2), pow_one]
  ring

theorem T_nonneg (M : ℕ) : 0 ≤ T M := by
  unfold T
  refine sum_nonneg fun p hp => sum_nonneg fun k _ => ?_
  split_ifs
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.one_lt.le
    have := Real.log_nonneg hp1
    positivity
  · exact le_rfl

/-- The bound of the prime powers. -/
def CT : ℝ := ∑' n : ℕ, 4 * (n : ℝ) ^ (-(3 / 2 : ℝ))

theorem summable_CT : Summable fun n : ℕ => 4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
  (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4

theorem CT_nonneg : 0 ≤ CT := tsum_nonneg fun n => by positivity

theorem geom_tail_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (M : ℕ) : ∑ k ∈ Icc 2 M, x ^ k ≤ 2 * x ^ 2 := by
  rcases lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega), sum_empty]; positivity
  · have hx1 : x ≠ 1 := by linarith
    have e : Icc 2 M = Ico 2 (M + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [e, geom_sum_Ico hx1 (by omega), div_le_iff_of_neg (by linarith)]
    nlinarith [pow_nonneg h0 (M + 1), mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]

theorem T_le (M : ℕ) : T M ≤ CT := by
  unfold T
  calc ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 2 M,
        (if p ^ k ≤ M then Real.log p * (1 / ((p ^ k : ℕ) : ℝ)) else 0)
      ≤ ∑ p ∈ (Icc 1 M).filter Nat.Prime, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := sum_le_sum fun p hp => ?_
    _ ≤ CT := summable_CT.sum_le_tsum _ (fun i _ => by positivity)
  have hpp := (mem_filter.1 hp).2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hx0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hx1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  calc ∑ k ∈ Icc 2 M, (if p ^ k ≤ M then Real.log p * (1 / ((p ^ k : ℕ) : ℝ)) else 0)
      ≤ ∑ k ∈ Icc 2 M, Real.log p * (1 / (p : ℝ)) ^ k := sum_le_sum fun k _ => by
        split_ifs
        · rw [Nat.cast_pow, one_div_pow]
        · exact mul_nonneg hlog0 (pow_nonneg hx0 _)
    _ = Real.log p * ∑ k ∈ Icc 2 M, (1 / (p : ℝ)) ^ k := by rw [mul_sum]
    _ ≤ Real.log p * (2 * (1 / (p : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left (geom_tail_le hx0 hx1 M) hlog0
    _ ≤ 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hl := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 2)
        have e : (p : ℝ) ^ (-(3 / 2 : ℝ)) = (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2 := by
          rw [show -(3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hp0, Real.rpow_two]
        rw [e, div_pow, one_pow]
        have hp2' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
        rw [show Real.log p * (2 * (1 / (p : ℝ) ^ 2)) = 2 * Real.log p / (p : ℝ) ^ 2 by ring,
          show 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2) = 4 * (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hp2'.le
        have : (p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by ring
        linarith

/-- The constant of Mertens' first theorem over the primes. -/
def C1 : ℝ := 6 + Real.log 4 + CT

/-- **Mertens' first theorem over the primes**: `|Σ_{p ≤ t} log p/p − log t| ≤ C1` for `t ≥ 1`. -/
theorem S_sub_log_le {t : ℝ} (ht : 1 ≤ t) : |S t - Real.log t| ≤ C1 := by
  have hge := Mertens.E1Lambda.ge ht
  have hle := Mertens.E1Lambda.le ht
  have e := sum_vonMangoldt_eq ⌊t⌋₊
  have hT0 := T_nonneg ⌊t⌋₊
  have hT1 := T_le ⌊t⌋₊
  have hC := CT_nonneg
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  simp only [Mertens.E₁Λ] at hge hle
  unfold S C1
  rw [abs_le]
  constructor <;> linarith

/-! ## 2. Mertens' second theorem -/

/-- `1/p` on the primes, `0` elsewhere. -/
def cInv (n : ℕ) : ℝ := if n.Prime then 1 / (n : ℝ) else 0

/-- `Σ_{p ≤ x} 1/p`. -/
def recipSum (x : ℝ) : ℝ := ∑ k ∈ Icc 0 ⌊x⌋₊, cInv k

theorem S_eq_zero_of_lt_two {t : ℝ} (h0 : 0 ≤ t) (ht : t < 2) : S t = 0 := by
  unfold S SN
  have hf : ⌊t⌋₊ ≤ 1 := Nat.le_of_lt_succ ((Nat.floor_lt h0).2 (by norm_num; linarith))
  refine sum_eq_zero fun k hk => ?_
  have hk1 : k ≤ 1 := ((mem_Icc.1 hk).2).trans hf
  unfold cLog
  rw [if_neg (fun hp => by have := hp.two_le; omega)]

theorem hasDerivAt_invLog {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (-(t⁻¹) / Real.log t ^ 2) t :=
  (Real.hasDerivAt_log (by linarith)).inv (Real.log_pos ht).ne'

/-- **Abel's summation with the weight `1/log t`**: `Σ_{p ≤ x} 1/p = S(x)/log x + ∫_{3/2}^x S(t)/(t log² t) dt`. -/
theorem recipSum_eq {x : ℝ} (hx : 3 / 2 ≤ x) :
    recipSum x = S x / Real.log x + ∫ t in Set.Ioc (3 / 2 : ℝ) x, S t / (t * Real.log t ^ 2) := by
  have hdiff : ∀ t ∈ Set.Icc (3 / 2 : ℝ) x, DifferentiableAt ℝ (fun t : ℝ => (Real.log t)⁻¹) t :=
    fun t ht => (hasDerivAt_invLog (by linarith [ht.1])).differentiableAt
  have hderiv : ∀ t ∈ Set.Icc (3 / 2 : ℝ) x, deriv (fun t : ℝ => (Real.log t)⁻¹) t = -(t⁻¹) / Real.log t ^ 2 :=
    fun t ht => (hasDerivAt_invLog (by linarith [ht.1])).deriv
  have hcont : ContinuousOn (fun t : ℝ => -(t⁻¹) / Real.log t ^ 2) (Set.Icc (3 / 2 : ℝ) x) := by
    refine ContinuousOn.div (ContinuousOn.neg (continuousOn_inv₀.mono fun t ht => ?_))
      ((Real.continuousOn_log.mono fun t ht => ?_).pow 2) fun t ht => ?_
    · exact ne_of_gt (by linarith [ht.1])
    · exact ne_of_gt (by linarith [ht.1])
    · exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
  have hint : IntegrableOn (deriv fun t : ℝ => (Real.log t)⁻¹) (Set.Icc (3 / 2 : ℝ) x) :=
    (hcont.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul cLog (by norm_num : (0 : ℝ) ≤ 3 / 2) hx hdiff hint
  have hfl : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hS0 : ∑ k ∈ Icc 0 ⌊(3 / 2 : ℝ)⌋₊, cLog k = 0 := S_eq_zero_of_lt_two (by norm_num) (by norm_num)
  rw [hS0, mul_zero, sub_zero, hfl] at h
  have hL : ∑ k ∈ Ioc 1 ⌊x⌋₊, (Real.log k)⁻¹ * cLog k = recipSum x := by
    unfold recipSum
    have h1x : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have e : Icc 0 ⌊x⌋₊ = insert 0 (insert 1 (Ioc 1 ⌊x⌋₊)) := by
      ext n; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [e, sum_insert (by simp), sum_insert (by simp)]
    simp only [cInv, Nat.not_prime_zero, Nat.not_prime_one, if_false, zero_add]
    refine sum_congr rfl fun k hk => ?_
    unfold cLog
    split_ifs with hp
    · have hk2 : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
      have hl : Real.log k ≠ 0 := (Real.log_pos hk2).ne'
      field_simp
    · simp
  have hI : ∫ t in Set.Ioc (3 / 2 : ℝ) x, deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, cLog k =
      ∫ t in Set.Ioc (3 / 2 : ℝ) x, -(S t / (t * Real.log t ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hderiv t ⟨ht.1.le, ht.2⟩]
    unfold S SN
    ring
  rw [hL, hI, integral_neg] at h
  rw [h]
  unfold S SN
  ring

/-- `R(t) = S(t) − log t`, bounded by Mertens' first theorem. -/
def R (t : ℝ) : ℝ := S t - Real.log t

theorem measurable_S : Measurable S := by
  have : S = (fun n : ℕ => SN n) ∘ Nat.floor := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

theorem integrableOn_invLogSq : IntegrableOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.Ioi (3 / 2)) := by
  have hderiv : ∀ t ∈ Set.Ioi (3 / 2 : ℝ), HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
    intro t ht
    have h := (hasDerivAt_invLog (by linarith [show (3 / 2 : ℝ) < t from ht])).neg
    exact h.congr_deriv (by ring)
  have hcont : ContinuousWithinAt (fun t : ℝ => -(Real.log t)⁻¹) (Set.Ici (3 / 2)) (3 / 2) := by
    refine (ContinuousAt.neg ?_).continuousWithinAt
    exact (Real.continuousAt_log (by norm_num)).inv₀ (Real.log_pos (by norm_num)).ne'
  have hlim : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 (-0)) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  rw [neg_zero] at hlim
  refine integrableOn_Ioi_deriv_of_nonneg (g' := fun t : ℝ => 1 / (t * Real.log t ^ 2)) hcont hderiv
    (fun t ht => ?_) hlim
  have ht' : (3 / 2 : ℝ) < t := ht
  have : 0 < t * Real.log t ^ 2 := mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)
  positivity

theorem integrableOn_R : IntegrableOn (fun t : ℝ => R t / (t * Real.log t ^ 2)) (Set.Ioi (3 / 2)) := by
  refine (integrableOn_invLogSq.const_mul C1).mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    unfold R
    exact (measurable_S.sub Real.measurable_log).div (measurable_id.mul (Real.measurable_log.pow_const 2))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : (3 / 2 : ℝ) < t := ht
    have hpos : 0 < t * Real.log t ^ 2 := mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, mul_one_div]
    exact div_le_div_of_nonneg_right (S_sub_log_le (by linarith)) hpos.le

/-- **The constant of Mertens' second theorem.** -/
def M2 : ℝ := 1 - Real.log (Real.log (3 / 2)) + ∫ t in Set.Ioi (3 / 2 : ℝ), R t / (t * Real.log t ^ 2)

theorem integral_invLog {x : ℝ} (hx : 3 / 2 ≤ x) :
    ∫ t in Set.Ioc (3 / 2 : ℝ) x, 1 / (t * Real.log t) = Real.log (Real.log x) - Real.log (Real.log (3 / 2)) := by
  rw [← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.log (Real.log t))
    (f' := fun t : ℝ => 1 / (t * Real.log t)) (fun t ht => ?_) ?_
  · rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have h : HasDerivAt (fun t : ℝ => Real.log (Real.log t)) ((Real.log t)⁻¹ * t⁻¹) t :=
      (Real.hasDerivAt_log (Real.log_pos ht1).ne').comp t (Real.hasDerivAt_log (by linarith))
    exact h.congr_deriv (by ring)
  · refine (ContinuousOn.intervalIntegrable ?_)
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.div continuousOn_const (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ?_))
      fun t ht => ?_
    · exact ne_of_gt (by linarith [ht.1])
    · exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'

/-- **Mertens' second theorem**: `Σ_{p ≤ x} 1/p − log log x → M₂`. -/
theorem mertens_second : Tendsto (fun x : ℝ => recipSum x - Real.log (Real.log x)) atTop (𝓝 M2) := by
  have hint := integrableOn_R
  have h1 : Tendsto (fun x : ℝ => S x / Real.log x) atTop (𝓝 1) := by
    have hr : Tendsto (fun x : ℝ => R x / Real.log x) atTop (𝓝 0) := by
      have hb : ∀ᶠ x : ℝ in atTop, |R x / Real.log x| ≤ C1 / Real.log x := by
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
        have hl : 0 < Real.log x := Real.log_pos (by linarith)
        rw [abs_div, abs_of_pos hl]
        exact div_le_div_of_nonneg_right (S_sub_log_le (by linarith)) hl.le
      have h0 : Tendsto (fun x : ℝ => C1 / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      exact squeeze_zero_norm' (hb.mono fun x hx => by rwa [Real.norm_eq_abs]) h0
    have := hr.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    unfold R
    field_simp
    ring
  have h2 : Tendsto (fun x : ℝ => ∫ t in Set.Ioc (3 / 2 : ℝ) x, R t / (t * Real.log t ^ 2)) atTop
      (𝓝 (∫ t in Set.Ioi (3 / 2 : ℝ), R t / (t * Real.log t ^ 2))) := by
    refine (intervalIntegral_tendsto_integral_Ioi _ hint tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (3 / 2 : ℝ)] with x hx
    exact intervalIntegral.integral_of_le hx
  have hsum := (h1.sub_const (Real.log (Real.log (3 / 2)))).add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx' : 3 / 2 ≤ x := by linarith
  rw [recipSum_eq hx']
  have hsplit : ∫ t in Set.Ioc (3 / 2 : ℝ) x, S t / (t * Real.log t ^ 2) =
      (∫ t in Set.Ioc (3 / 2 : ℝ) x, 1 / (t * Real.log t)) +
        ∫ t in Set.Ioc (3 / 2 : ℝ) x, R t / (t * Real.log t ^ 2) := by
    have hi1 : IntegrableOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.Ioc (3 / 2 : ℝ) x) := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx').1
        (by
          have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.uIcc (3 / 2 : ℝ) x) := by
            rw [Set.uIcc_of_le hx']
            refine ContinuousOn.div continuousOn_const
              (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ?_)) fun t ht => ?_
            · exact ne_of_gt (by linarith [ht.1])
            · exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
          exact hcont.intervalIntegrable (μ := MeasureTheory.volume))
      exact this
    have hi2 : IntegrableOn (fun t : ℝ => R t / (t * Real.log t ^ 2)) (Set.Ioc (3 / 2 : ℝ) x) :=
      hint.mono_set Set.Ioc_subset_Ioi_self
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    unfold R
    field_simp
    ring
  rw [hsplit, integral_invLog hx']
  ring

/-! ## 3. The logarithm of Mertens' product -/

/-- `−log(1 − 1/p)` on the primes, `0` elsewhere. -/
def cA (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - 1 / (n : ℝ)) else 0

/-- `B(x) = Σ_{p ≤ x} −log(1 − 1/p) = −log ∏_{p ≤ x}(1 − 1/p)`. -/
def B (x : ℝ) : ℝ := ∑ k ∈ Icc 0 ⌊x⌋₊, cA k

/-- The difference `−log(1 − 1/p) − 1/p`. -/
def hD (n : ℕ) : ℝ := cA n - cInv n

theorem neg_log_one_sub_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    y ≤ -Real.log (1 - y) ∧ -Real.log (1 - y) ≤ y + 2 * y ^ 2 := by
  have hpos : 0 < 1 - y := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - y)⁻¹ = -(y / (1 - y)) := by field_simp; ring
    rw [e] at h
    have hq : y / (1 - y) ≤ y + 2 * y ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

theorem hD_bounds (n : ℕ) : 0 ≤ hD n ∧ hD n ≤ 2 * (1 / (n : ℝ) ^ 2) := by
  unfold hD cA cInv
  split_ifs with hp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have hy0 : (0 : ℝ) ≤ 1 / n := by positivity
    have hy1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    obtain ⟨a, b⟩ := neg_log_one_sub_bounds hy0 hy1
    refine ⟨by linarith, ?_⟩
    have : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by rw [div_pow, one_pow]
    linarith
  · simp only [sub_self]
    exact ⟨le_rfl, by positivity⟩

theorem summable_hD : Summable hD :=
  Summable.of_nonneg_of_le (fun n => (hD_bounds n).1) (fun n => (hD_bounds n).2)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2)

/-- `H = Σ_p (−log(1 − 1/p) − 1/p)`. -/
def H : ℝ := ∑' n : ℕ, hD n

/-- **The constant of the logarithm of Mertens' product**: `K = M₂ + H`. -/
def K : ℝ := M2 + H

theorem tendsto_floor_succ : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
  (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop

/-- **`Σ_{p ≤ x} −log(1 − 1/p) − log log x → K`.** -/
theorem mertens_log : Tendsto (fun x : ℝ => B x - Real.log (Real.log x)) atTop (𝓝 K) := by
  have hH : Tendsto (fun x : ℝ => ∑ k ∈ Icc 0 ⌊x⌋₊, hD k) atTop (𝓝 H) := by
    have h := (summable_hD.hasSum.tendsto_sum_nat).comp tendsto_floor_succ
    refine h.congr fun x => ?_
    simp only [Function.comp_apply]
    congr 1
    ext n; simp only [mem_range, mem_Icc]; omega
  have hsum := mertens_second.add hH
  refine hsum.congr fun x => ?_
  unfold B recipSum hD
  rw [Finset.sum_sub_distrib (f := cA) (g := cInv)]
  ring

end RH.MertensProd
