import Vendor.Whole.Jan01.PrimeSpeeds.Parity
import Vendor.Whole.Dec24.PrimeErrors.MertensSqrt

/-!
# Even less odd up to `N`, with no weights: half the whole numbers have an even number of prime factors, with a square-root error

Tom, 2027-01-01: "keep going", "I want to solve the math". `Parity.lean` had even less odd with the weights `n^(−s)`, `ζ(2s)/ζ(s)²`; here the count itself, up to `N`, with no weight.

**What was there**, used by name. The tree's Mertens bound, `|M(x)| ≤ C x^(½+ε)` for every `ε > 0`, which rests on `RH.riemann_hypothesis` (`RH.PrimeErrors.mertensSqrt`, `RH.Thesis.MoebiusDoor.mertens`). Mathlib's `liouville`, `moebius`, `sum_Ioc_mul_eq_sum_sum`.

* **`sq_prime_pow`**, `sq_bounds`, **`sq_square`**: `λ * ζ` is `1` at `p^k` for `k` even and `0` for `k` odd, so it lies in `[0, 1]` and is zero off the squares. **`sq_mul_moebius`**: `λ = (λ * ζ) * μ`.
* **`L_eq`**: so `L(N) = Σ_{n ≤ N} λ(n)`, the even less the odd, is `Σ_{b ≤ N} (λ * ζ)(b) M(N/b)`: the Mertens sums at `N` over the squares.
* **`count_sqrt`**: **for every `ε > 0` there is `C` with `|L(N)| ≤ C N^(½+ε)` for all `N ≥ 1`.** The squares `d²` carry the weights `(N/d²)^(½+ε)`, whose sum is `N^(½+ε) ζ(1 + 2ε)`.
* `L_evens`: `L(N) = 2·evens(N) − N`. **`half`**: `evens(N)/N → ½`: half the whole numbers have an even number of prime factors.

**What it teaches.** With the weight `1/n²` even is ahead, `7/10` to `3/10`, by the product of the primes' speeds; counted up to `N` it is not ahead at all, and what it is ahead by is at most `N^(½+ε)`, the same square root as the primes' error. So the speeds' product is the weighted form of a cancellation that, without the weight, is the Riemann hypothesis.

**Triviality check.** `λ = Σ_{d²∣n} μ(n/d²)` and `L(x) = O(x^(½+ε))` from RH are classical (Landau). New in the tree: the proof, from the tree's own `mertensSqrt`, with no hypothesis left.

**What it is not.** A proof of anything about the zeros: the bound is a consequence of `RH.riemann_hypothesis`. Nothing about the sign of `L(N)` (Pólya's question, which is false). Nothing at `n` and `n + 2` together.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Count

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.Omega

/-! ## 1. `λ = sq * μ`, with `sq` the squares -/

/-- `λ * ζ`: at `n` it is `1` if `n` is a square and `0` if not (`sq_square`, `sq_bounds`). -/
def sq : ArithmeticFunction ℤ := liouville * (ζ : ArithmeticFunction ℤ)

theorem sq_mult : sq.IsMultiplicative := isMultiplicative_liouville.mul isMultiplicative_zeta.natCast

theorem alt_sum (k : ℕ) : ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · rw [if_pos h, if_neg (by rw [Nat.even_add_one]; exact not_not.2 h), (h.add_one).neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 h), if_pos (by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 h), (h.add_one).neg_one_pow]; ring

theorem sq_prime_pow {p k : ℕ} (hp : p.Prime) : sq (p ^ k) = if Even k then 1 else 0 := by
  rw [sq, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, ← alt_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

theorem sq_eq {n : ℕ} (hn : n ≠ 0) : sq n = ∏ p ∈ n.primeFactors, if Even (n.factorization p) then 1 else 0 := by
  rw [sq_mult.multiplicative_factorization sq hn, Finsupp.prod, Nat.support_factorization]
  exact prod_congr rfl fun p hp => sq_prime_pow (Nat.prime_of_mem_primeFactors hp)

theorem sq_bounds (n : ℕ) : 0 ≤ sq n ∧ sq n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [sq_eq hn]
  exact ⟨prod_nonneg fun p _ => by split_ifs <;> norm_num, prod_le_one (fun p _ => by split_ifs <;> norm_num) fun p _ => by split_ifs <;> norm_num⟩

/-- **Where `sq` is not zero the number is a square.** -/
theorem sq_square {n : ℕ} (h : sq n ≠ 0) : ∃ d : ℕ, 0 < d ∧ d ^ 2 = n := by
  have hn : n ≠ 0 := by rintro rfl; exact h (by simp)
  have he : ∀ p ∈ n.primeFactors, Even (n.factorization p) := fun p hp => by
    by_contra hc
    exact h (by rw [sq_eq hn]; exact prod_eq_zero hp (if_neg hc))
  set d := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hd : d ^ 2 = n := by
    rw [← prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn, Finsupp.prod, Nat.support_factorization]
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_mul, mul_comm, Nat.two_mul_div_two_of_even (he p hp)]
  refine ⟨d, Nat.pos_of_ne_zero fun h0 => hn ?_, hd⟩
  rw [← hd, h0]; rfl

theorem sq_mul_moebius : sq * μ = liouville := by rw [sq, mul_assoc, coe_zeta_mul_moebius, mul_one]

/-! ## 2. The count -/

/-- **Even less odd up to `N`**: `Σ_{n ≤ N} λ(n)`, the number of `n ≤ N` with an even number of prime factors less those with an odd number. -/
def L (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 N, liouville n

theorem inner_eq (K : ℕ) : ∑ m ∈ Ioc 0 K, μ m = RH.Thesis.MoebiusDoor.mertens (K : ℝ) := by
  rw [RH.Thesis.MoebiusDoor.mertens, Nat.floor_natCast]
  congr 1

/-- **`L(N) = Σ_{b ≤ N} sq(b) M(N/b)`**: the count is the Mertens sums at `N` over the squares. -/
theorem L_eq (N : ℕ) : L N = ∑ b ∈ Ioc 0 N, sq b * RH.Thesis.MoebiusDoor.mertens ((N / b : ℕ) : ℝ) := by
  rw [L, ← sq_mul_moebius, sum_Ioc_mul_eq_sum_sum]
  exact sum_congr rfl fun b _ => by rw [inner_eq]

/-- The sum of `g` over the `b ≤ N` where `sq` is not zero is at most that of `g(d²)` over the `d ≤ N`. -/
theorem sum_sq_le (N : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ b ∈ Ioc 0 N, (sq b : ℝ) * g b ≤ ∑ d ∈ Ioc 0 N, g (d ^ 2) := by
  have h1 : ∑ b ∈ Ioc 0 N, (sq b : ℝ) * g b ≤ ∑ b ∈ (Ioc 0 N).filter (fun b => sq b ≠ 0), g b := by
    rw [← sum_filter_add_sum_filter_not (Ioc 0 N) (fun b => sq b ≠ 0)]
    have h0 : ∑ b ∈ (Ioc 0 N).filter (fun b => ¬ sq b ≠ 0), (sq b : ℝ) * g b = 0 :=
      sum_eq_zero fun b hb => by rw [not_not.1 (mem_filter.1 hb).2]; simp
    rw [h0, add_zero]
    refine sum_le_sum fun b _ => ?_
    have := (sq_bounds b).2
    have h' : (sq b : ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith [hg b]
  have h2 : (Ioc 0 N).filter (fun b => sq b ≠ 0) ⊆ (Ioc 0 N).image (fun d => d ^ 2) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    obtain ⟨d, hd, rfl⟩ := sq_square hb2
    simp only [mem_image, mem_Ioc] at hb1 ⊢
    exact ⟨d, ⟨hd, le_trans (Nat.le_self_pow (by norm_num) d) hb1.2⟩, rfl⟩
  have h3 := sum_le_sum_of_subset_of_nonneg h2 fun b _ _ => hg b
  rw [sum_image fun x _ y _ h => Nat.pow_left_injective (by norm_num) h] at h3
  linarith

/-- **Even less odd up to `N` is at most `C N^{½ + ε}`**, for every `ε > 0`. From the tree's Mertens bound (`RH.PrimeErrors.mertensSqrt`, which rests on `RH.riemann_hypothesis`). -/
theorem count_sqrt {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(L N : ℝ)| ≤ C * (N : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hM⟩ := RH.PrimeErrors.mertensSqrt ε hε
  set a := 1 / 2 + ε
  have ha : 0 ≤ a := by positivity
  have hs : Summable fun d : ℕ => (d : ℝ) ^ (-(2 * a)) := Real.summable_nat_rpow.2 (by have : a = 1 / 2 + ε := rfl; linarith)
  set S := ∑' d : ℕ, (d : ℝ) ^ (-(2 * a))
  refine ⟨C * S, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have step : ∀ b ∈ Ioc 0 N, |(sq b : ℝ) * (RH.Thesis.MoebiusDoor.mertens ((N / b : ℕ) : ℝ) : ℝ)| ≤ (sq b : ℝ) * (C * (N : ℝ) ^ a * (b : ℝ) ^ (-a)) := by
    intro b hb
    obtain ⟨hb0, hbN⟩ := mem_Ioc.1 hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
    have hsq : (0 : ℝ) ≤ sq b := by exact_mod_cast (sq_bounds b).1
    have hx : (1 : ℝ) ≤ ((N / b : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hbN hb0
    have hle : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / b := Nat.cast_div_le
    rw [abs_mul, abs_of_nonneg hsq]
    refine mul_le_mul_of_nonneg_left ((hM _ hx).trans ?_) hsq
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc ((N / b : ℕ) : ℝ) ^ a ≤ ((N : ℝ) / b) ^ a := Real.rpow_le_rpow (by linarith) hle ha
      _ = (N : ℝ) ^ a * (b : ℝ) ^ (-a) := by rw [Real.div_rpow hN0.le hb'.le, Real.rpow_neg hb'.le, div_eq_mul_inv]
  have hsum : ∑ b ∈ Ioc 0 N, (sq b : ℝ) * (b : ℝ) ^ (-a) ≤ S := by
    refine (sum_sq_le N (fun n => (n : ℝ) ^ (-a)) fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ?_
    have e : ∀ d : ℕ, (((d ^ 2 : ℕ) : ℝ)) ^ (-a) = (d : ℝ) ^ (-(2 * a)) := fun d => by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring
    simp only [e]
    exact hs.sum_le_tsum _ fun d _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hL : (L N : ℝ) = ∑ b ∈ Ioc 0 N, (sq b : ℝ) * (RH.Thesis.MoebiusDoor.mertens ((N / b : ℕ) : ℝ) : ℝ) := by
    rw [L_eq]; push_cast; rfl
  rw [hL]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans ?_)
  have e : ∑ b ∈ Ioc 0 N, (sq b : ℝ) * (C * (N : ℝ) ^ a * (b : ℝ) ^ (-a)) = C * (N : ℝ) ^ a * ∑ b ∈ Ioc 0 N, (sq b : ℝ) * (b : ℝ) ^ (-a) := by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  rw [e, mul_comm C S, mul_assoc S, mul_comm S]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ## 3. Half -/

/-- The number of `n ≤ N` with an even number of prime factors. -/
def evens (N : ℕ) : ℕ := ((Ioc 0 N).filter fun n => Even (Ω n)).card

theorem L_evens (N : ℕ) : (L N : ℝ) = 2 * evens N - N := by
  have h : ∀ n ∈ Ioc 0 N, (liouville n : ℝ) = 2 * (if Even (Ω n) then 1 else 0) - 1 := fun n hn => by
    rw [liouville_apply (Nat.pos_iff_ne_zero.1 (mem_Ioc.1 hn).1)]
    split_ifs with he
    · rw [he.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow]; norm_num
  rw [L, Int.cast_sum, sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole, evens]
  simp

/-- **Half the whole numbers have an even number of prime factors**, counted up to `N`, with no weights. -/
theorem half : Tendsto (fun N : ℕ => (evens N : ℝ) / N) atTop (𝓝 (1 / 2)) := by
  obtain ⟨C, hC⟩ := count_sqrt (ε := 1 / 4) (by norm_num)
  have key : ∀ N : ℕ, 1 ≤ N → |(evens N : ℝ) / N - 1 / 2| ≤ C / 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := fun N hN => by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have e : (evens N : ℝ) / N - 1 / 2 = (L N : ℝ) / (2 * N) := by rw [L_evens]; field_simp
    have h1 := hC N hN
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), div_le_iff₀ (by positivity)]
    have e2 : C / 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * N) = C * (N : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) := by
      rw [show (1 / 2 + 1 / 4 : ℝ) = -(1 / 4) + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]; ring
    rw [e2]; exact h1
  have hz : Tendsto (fun N : ℕ => C / 2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul (C / 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs]; exact key N hN

end RH.PrimeSpeeds.Count
