import Vendor.Whole.Dec22.HartnollAdelic.WaveEuler
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The logarithmic derivative of an Euler product of degree two

For `b : ℕ → ℂ` with Hecke's recursion (`RH.BilliardBound.HeckeRec`: `b 1 = 1`, `b(p) b(n) = b(pn) + [p ∣ n] b(n/p)`), the
`L`-series `∑ b(n) n^{−u}` is `∏_p (1 − b(p) p^{−u} + p^{−2u})⁻¹`. Its local factor is `(1 − α X)⁻¹ (1 − β X)⁻¹` with
`α + β = b(p)`, `αβ = 1`, and `−L′/L = ∑ Λ_b(n) n^{−u}` with `Λ_b(p^k) = (α^k + β^k) log p`.

* `tpow c k`: the power sums `α^k + β^k` of the roots of `X² − c X + 1`, by `t₀ = 2`, `t₁ = c`, `t_{k+2} = c t_{k+1} − t_k`.
* `satakeVM b n`: `tpow (b p) k · log p` at `n = p^k`, `k ≥ 1`, and `0` off the prime powers. It uses `b` at primes only.
* `logMul_eq_convolution`: `b(n) log n = ∑_{d ∣ n} Λ_b(d) b(n/d)`.
* `norm_satakeVM_le`: `‖Λ_b(n)‖ ≤ 2 n⁴` when `‖b(p)‖ ≤ 2√p` at every prime.
* `deriv_LSeries_eq`: `L′(u) = −(∑ Λ_b(n) n^{−u}) L(u)` for `Re u > 5`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WavePrimeDoor

open RH.BilliardBound

/-- The power sums of the roots of `X² − c X + 1`: `tpow c k = α^k + β^k` when `α + β = c`, `αβ = 1`. -/
def tpow (c : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => c
  | k + 2 => c * tpow c (k + 1) - tpow c k

open Classical in
/-- The von Mangoldt coefficients of the Euler product with local factors `(1 − b(p) X + X²)⁻¹`: `tpow (b p) k · log p` at
`n = p^k` with `k ≥ 1`, and `0` elsewhere. -/
def satakeVM (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if IsPrimePow n then tpow (b n.minFac) (n.factorization n.minFac) * (Real.log n.minFac : ℂ) else 0

/-! ## Helpers -/

/-- `tpow c (k + 2) = c · tpow c (k + 1) − tpow c k`. -/
private theorem tpow_succ_succ (c : ℂ) (k : ℕ) : tpow c (k + 2) = c * tpow c (k + 1) - tpow c k := rfl

/-- `tpow (α + β) k = α^k + β^k` when `α β = 1`. -/
private theorem tpow_eq {α β : ℂ} (h : α * β = 1) : ∀ k, tpow (α + β) k = α ^ k + β ^ k
  | 0 => by norm_num [tpow]
  | 1 => by simp [tpow]
  | k + 2 => by
    rw [tpow_succ_succ, tpow_eq h (k + 1), tpow_eq h k]
    linear_combination (α ^ k + β ^ k) * h

/-- `‖tpow c k‖ ≤ 2 (‖c‖ + 1)^k`. -/
private theorem norm_tpow_le (c : ℂ) : ∀ k, ‖tpow c k‖ ≤ 2 * (‖c‖ + 1) ^ k
  | 0 => by norm_num [tpow]
  | 1 => by
    have := norm_nonneg c
    simp only [tpow, pow_one]
    linarith
  | k + 2 => by
    have h1 := norm_tpow_le c (k + 1)
    have h0 := norm_tpow_le c k
    have hc := norm_nonneg c
    have hk : (‖c‖ + 1) ^ k ≤ (‖c‖ + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
    calc ‖tpow c (k + 2)‖ = ‖c * tpow c (k + 1) - tpow c k‖ := by rw [tpow_succ_succ]
      _ ≤ ‖c‖ * ‖tpow c (k + 1)‖ + ‖tpow c k‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ‖c‖ * (2 * (‖c‖ + 1) ^ (k + 1)) + 2 * (‖c‖ + 1) ^ k := by gcongr
      _ ≤ 2 * (‖c‖ + 1) ^ (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ _ (k + 1)]
          nlinarith

/-- Every `c` is `α + β` with `α β = 1`. -/
private theorem exists_roots (c : ℂ) : ∃ α β : ℂ, α + β = c ∧ α * β = 1 := by
  have hz := Complex.cpow_nat_inv_pow (c ^ 2 - 4) two_ne_zero
  set z := (c ^ 2 - 4) ^ ((2 : ℕ) : ℂ)⁻¹
  exact ⟨(c + z) / 2, (c - z) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hz⟩

/-- `∑_{i ≤ k + 1} α^i β^{k+1−i} = α^{k+1} + β ∑_{i ≤ k} α^i β^{k−i}`. -/
private theorem sum_pow_mul_pow_succ (α β : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1 + 1), α ^ i * β ^ (k + 1 - i) =
      α ^ (k + 1) + β * ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_succ]
  ring

/-- `b(p^k) = ∑_{i ≤ k} α^i β^{k−i}` when `α + β = b(p)` and `α β = 1`. -/
private theorem heckeRec_prime_pow {b : ℕ → ℂ} (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) {α β : ℂ}
    (hs : α + β = b p) (hm : α * β = 1) :
    ∀ k, b (p ^ k) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)
  | 0 => by simp [hb.one]
  | 1 => by
    rw [pow_one, ← hs]
    simp [Finset.sum_range_succ, add_comm]
  | k + 2 => by
    show b (p ^ (k + 2)) = ∑ i ∈ Finset.range (k + 1 + 1 + 1), α ^ i * β ^ (k + 1 + 1 - i)
    rw [hb.pow_two_step hp k, heckeRec_prime_pow hb hp hs hm (k + 1), heckeRec_prime_pow hb hp hs hm k,
      sum_pow_mul_pow_succ α β (k + 1), sum_pow_mul_pow_succ α β k, ← hs]
    linear_combination (∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)) * hm

/-- `toArithmeticFunction f n = f n` for `n ≠ 0`. -/
private theorem toAF_apply {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) : toArithmeticFunction f n = f n := if_neg hn

/-- The completely multiplicative function `n ↦ ∏_p a(p)^{v_p(n)}` on `n ≠ 0`, and `0` at `0`. -/
private def cmul (a : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => a p ^ k, if_pos rfl⟩

/-- `cmul a n = ∏_p a(p)^{v_p(n)}` for `n ≠ 0`. -/
private theorem cmul_apply {a : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    cmul a n = n.factorization.prod fun p k => a p ^ k := if_neg hn

/-- `cmul a` is completely multiplicative. -/
private theorem cmul_mul {a : ℕ → ℂ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    cmul a (m * n) = cmul a m * cmul a n := by
  rw [cmul_apply (mul_ne_zero hm hn), cmul_apply hm, cmul_apply hn, Nat.factorization_mul hm hn,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- `cmul a (p^k) = a(p)^k`. -/
private theorem cmul_prime_pow {a : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (k : ℕ) : cmul a (p ^ k) = a p ^ k := by
  rw [cmul_apply (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

/-- `cmul a` is multiplicative. -/
private theorem cmul_isMultiplicative (a : ℕ → ℂ) : (cmul a).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, fun hm hn _ => cmul_mul hm hn⟩
  rw [cmul_apply one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]

/-- `(cmul a ⋆ cmul c)(p^k) = ∑_{i ≤ k} a(p)^i c(p)^{k−i}`. -/
private theorem cmul_mul_cmul_prime_pow (a c : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (cmul a * cmul c) (p ^ k) = ∑ i ∈ Finset.range (k + 1), a p ^ i * c p ^ (k - i) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => cmul a x * cmul c y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hp.pos, cmul_prime_pow hp, cmul_prime_pow hp]

/-- `n ↦ log n · f n` as an arithmetic function. -/
private def logD (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (Real.log n : ℂ) * f n, by simp⟩

/-- `logD f n = log n · f n`. -/
private theorem logD_apply (f : ArithmeticFunction ℂ) (n : ℕ) : logD f n = (Real.log n : ℂ) * f n := rfl

/-- `logD` is a derivation of Dirichlet convolution: `log · (f ⋆ g) = (log · f) ⋆ g + f ⋆ (log · g)`. -/
private theorem logD_mul (f g : ArithmeticFunction ℂ) : logD (f * g) = logD f * g + f * logD g := by
  ext n
  simp only [logD_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx, hn⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  have h0 : x.1 * x.2 ≠ 0 := hx ▸ hn
  have h1 : (x.1 : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h0
  have h2 : (x.2 : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h0
  rw [← hx, Nat.cast_mul, Real.log_mul h1 h2, Complex.ofReal_add]
  ring

/-- `n ↦ f n · Λ n` as an arithmetic function. -/
private def vmD (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n * (ArithmeticFunction.vonMangoldt n : ℂ), by simp⟩

/-- `vmD f n = f n · Λ n`. -/
private theorem vmD_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    vmD f n = f n * (ArithmeticFunction.vonMangoldt n : ℂ) := rfl

/-- For completely multiplicative `A = cmul a`: `(A Λ) ⋆ A = A log`. -/
private theorem vmD_cmul_mul (a : ℕ → ℂ) : vmD (cmul a) * cmul a = logD (cmul a) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply, logD_apply]
  have h : ∀ x ∈ n.divisorsAntidiagonal,
      vmD (cmul a) x.1 * cmul a x.2 = (ArithmeticFunction.vonMangoldt x.1 : ℂ) * cmul a n := by
    intro x hx
    obtain ⟨hx, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    have h0 : x.1 * x.2 ≠ 0 := hx ▸ hn
    rw [vmD_apply, ← hx, cmul_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (fun i _ => (ArithmeticFunction.vonMangoldt i : ℂ)), ← Complex.ofReal_sum,
    ArithmeticFunction.vonMangoldt_sum]

/-! ## The theorems -/

/-- `satakeVM b` depends on `b` at the primes only. -/
theorem satakeVM_congr {b b' : ℕ → ℂ} (h : ∀ p : ℕ, p.Prime → b p = b' p) : satakeVM b = satakeVM b' := by
  funext n
  unfold satakeVM
  split_ifs with hn
  · rw [h _ (Nat.minFac_prime hn.ne_one)]
  · rfl

/-- **`b · log = Λ_b ⋆ b`.** For `b` with Hecke's recursion and `b 0 = 0`. -/
theorem logMul_eq_convolution {b : ℕ → ℂ} (hb : HeckeRec b) (hb0 : b 0 = 0) :
    LSeries.logMul b = LSeries.convolution (satakeVM b) b := by
  choose α β hs hm using fun p : ℕ => exists_roots (b p)
  have hbA : toArithmeticFunction b = cmul α * cmul β := by
    have hmul : (toArithmeticFunction b).IsMultiplicative := by
      refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, fun {m n} hm0 hn0 hmn => ?_⟩
      · rw [toAF_apply one_ne_zero, hb.one]
      · rw [toAF_apply (mul_ne_zero hm0 hn0), toAF_apply hm0, toAF_apply hn0, hb.mul m n hmn]
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmul _
      ((cmul_isMultiplicative α).mul (cmul_isMultiplicative β))).2 fun p k hp => ?_
    rw [cmul_mul_cmul_prime_pow α β hp k, toAF_apply (pow_ne_zero _ hp.ne_zero),
      heckeRec_prime_pow hb hp (hs p) (hm p) k]
  have hsat : toArithmeticFunction (satakeVM b) = vmD (cmul α) + vmD (cmul β) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [toAF_apply hn, ArithmeticFunction.add_apply, vmD_apply, vmD_apply, ArithmeticFunction.vonMangoldt_apply]
    by_cases h : IsPrimePow n
    · have hp : n.minFac.Prime := Nat.minFac_prime h.ne_one
      have hk := h.minFac_pow_factorization_eq
      simp only [satakeVM, if_pos h]
      generalize n.minFac = p at hp hk ⊢
      generalize n.factorization p = k at hk ⊢
      subst hk
      rw [cmul_prime_pow hp, cmul_prime_pow hp, ← hs p, tpow_eq (hm p)]
      push_cast
      ring
    · simp [satakeVM, h]
  have key : logD (toArithmeticFunction b) = toArithmeticFunction (satakeVM b) * toArithmeticFunction b := by
    rw [hsat, hbA, logD_mul, ← vmD_cmul_mul α, ← vmD_cmul_mul β]
    ring
  funext n
  rw [LSeries.convolution, ← key, logD_apply, LSeries.logMul, ← Complex.natCast_log]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb0]
  · rw [toAF_apply hn]

/-- `‖Λ_b(n)‖ ≤ 2 n⁴` when `‖b(p)‖ ≤ 2√p` at every prime. -/
theorem norm_satakeVM_le {b : ℕ → ℂ} (hbp : ∀ p : ℕ, p.Prime → ‖b p‖ ≤ 2 * √(p : ℝ)) (n : ℕ) :
    ‖satakeVM b n‖ ≤ 2 * (n : ℝ) ^ 4 := by
  by_cases h : IsPrimePow n
  · have hp : n.minFac.Prime := Nat.minFac_prime h.ne_one
    have hk := h.minFac_pow_factorization_eq
    have hn1 := h.ne_one
    rw [satakeVM, if_pos h]
    generalize n.minFac = p at hp hk ⊢
    generalize n.factorization p = k at hk ⊢
    subst hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hn1 (pow_zero p)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : (1 : ℝ) ≤ p := by linarith
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlog : Real.log p ≤ p := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hsq : √(p : ℝ) ≤ p := Real.sqrt_le_left (by linarith) |>.mpr (by nlinarith)
    have hc : ‖b p‖ + 1 ≤ (p : ℝ) ^ 3 := by
      have hb2 := hbp p hp
      have hp2 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have hp3 : 4 * (p : ℝ) ≤ (p : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hp2 (by linarith : (0 : ℝ) ≤ p)
        nlinarith
      linarith
    have ht := norm_tpow_le (b p) k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog0]
    push_cast
    calc ‖tpow (b p) k‖ * Real.log p ≤ 2 * (‖b p‖ + 1) ^ k * p :=
          mul_le_mul ht hlog hlog0 (by positivity)
      _ ≤ 2 * ((p : ℝ) ^ 3) ^ k * (p : ℝ) ^ k := by
          gcongr
          exact le_self_pow₀ hp1 hk0
      _ = 2 * ((p : ℝ) ^ k) ^ 4 := by ring
  · rw [satakeVM, if_neg h, norm_zero]
    positivity

/-- **`L′ = −(∑ Λ_b(n) n^{−u}) L` on `Re u > 5`.** -/
theorem deriv_LSeries_eq {b : ℕ → ℂ} (hb : HeckeRec b) (hb0 : b 0 = 0)
    (hbp : ∀ p : ℕ, p.Prime → ‖b p‖ ≤ 2 * √(p : ℝ)) {u : ℂ} (hu : 5 < u.re) :
    deriv (LSeries b) u = -(LSeries (satakeVM b) u * LSeries b u) := by
  have hbn : ∀ n ≠ 0, ‖b n‖ ≤ 1 * (n : ℝ) ^ ((4 : ℝ) - 1) := fun n hn => by
    rw [one_mul, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hb.norm_le hbp n (Nat.pos_of_ne_zero hn)
  have hsn : ∀ n ≠ 0, ‖satakeVM b n‖ ≤ 2 * (n : ℝ) ^ ((5 : ℝ) - 1) := fun n _ => by
    rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact norm_satakeVM_le hbp n
  have hbs : LSeriesSummable b u := LSeriesSummable_of_le_const_mul_rpow (by linarith) ⟨1, hbn⟩
  have hss : LSeriesSummable (satakeVM b) u := LSeriesSummable_of_le_const_mul_rpow hu ⟨2, hsn⟩
  have habs : LSeries.abscissaOfAbsConv b < u.re := by
    refine (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨1, hbn⟩).trans_lt ?_
    exact_mod_cast (show (4 : ℝ) - 1 + 1 < u.re by linarith)
  rw [LSeries_deriv habs, logMul_eq_convolution hb hb0, LSeries_convolution' hss hbs]

end RH.WavePrimeDoor
