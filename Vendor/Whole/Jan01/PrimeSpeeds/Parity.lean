import Vendor.Whole.Jan01.PrimeSpeeds.Speeds

/-!
# Seven tenths of the whole numbers have an even number of prime factors: the product of the primes' speeds is even less odd

Tom, 2027-01-01: "okay keep going where else is this", of the speed `(n − 1)/(n + 1)` of a number.

**What was there**, used by name. The product of the speeds of all the primes, `2/5` (`prime_speeds`, join 931), the value at `σ = 1` of the primon gas's `∏_p tanh(σ log p) = ζ(4σ)/ζ(2σ)²` (`RH.DensityFabric.hasProd_tanh`, `totalDefect_eq_doubling`).

* **`one_prime`**: let a number be divided by the prime `p` exactly `k` times with the chance `(1 − p^(−s)) p^(−ks)`, which is its chance under the weight `n^(−s)`. Then the even powers less the odd ones is the speed of `p^s`. So the ratio is once more what goes forward less what comes back (`Crystal.forward_less_back`), and forward is even.
* **`speeds_are_parity`**: for every `s > 1` the speeds of `p^s` over all the primes multiply to the share of the whole numbers with an even number of prime factors less the share of those with an odd number, under the weight `n^(−s)`.
* **`two_fifths`**, **`seven_tenths`**: at the weight `1/n²` that is `2/5`, so seven tenths of the whole numbers have an even number of prime factors and three tenths an odd one.
* **`parity_eq`**, **`balance`**: even less odd is `ζ(2s)/ζ(s)²`, and as `s → 1` it goes to zero. At the pole of `ζ` no side is ahead.
* `two_states`: the same number is the lower state less the upper in a system of two states with the gap `log x` at the temperature 1. **`mirror`**: and it is what a border between two media sends back, `r = velocity a b`; from `n` to `1` it is the speed of `n`.

**What it teaches.** The `2/5` is a count. Each prime pushes a number towards an even number of factors by its speed, the pushes are independent, and they multiply. The sign of a number is what the primes' speeds are about, and that sign is the parity of the twin prime problem (`RH.TwinPrime.TwinParityZ`): there it is asked of `n` and `n + 2`
together, where the primes' pushes are not independent of one another in this way.

**Triviality check.** `Σ λ(n) n^(−s) = ζ(2s)/ζ(s)` is classical (Liouville's function), and the rest is Euler's product at two functions. `mirror` is Fresnel's formula for light straight on, `two_states` Gibbs's law. New in the tree: the count, and that it is the product of the speeds.

**What it is not.** The share of the numbers up to `N`: that even and odd balance there is the prime number theorem, and how fast they do is the Riemann hypothesis; `balance` has only the weights `n^(−s)`. Nothing on twin primes. One formula in a mirror, a gas and a prime does not join them: each is a pair of positive numbers.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Parity

open Filter Topology RH.PrimeSpeeds RH.DensityFabric YangMills.SurfaceGravity

/-! ## 1. One prime -/

/-- **At one prime the speed is even less odd.** Let a number be divided by a prime exactly `k` times with the chance `(1 − 1/x) x^(−k)`, `x = p^s`: even powers less odd powers is the speed of `x`. -/
theorem one_prime {x : ℝ} (hx : 1 < x) : ∑' k : ℕ, (-1 : ℝ) ^ k * ((1 - x⁻¹) * x⁻¹ ^ k) = spd x := by
  have h0 : 0 < x := by linarith
  have h1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have h2 : 0 < x⁻¹ := inv_pos.2 h0
  have e : ∀ k : ℕ, (-1 : ℝ) ^ k * ((1 - x⁻¹) * x⁻¹ ^ k) = (1 - x⁻¹) * (-x⁻¹) ^ k := fun k => by rw [neg_pow x⁻¹ k]; ring
  have h3 : x + 1 ≠ 0 := by linarith
  have h4 : 1 - -x⁻¹ ≠ 0 := by linarith
  rw [tsum_congr e, tsum_mul_left, tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos h2]; exact h1), spd]
  rw [← div_eq_mul_inv, div_eq_div_iff h4 h3]; field_simp; ring

/-- The same number is the excess of the lower state over the upper one in a system of two states with the gap `log x`, at the temperature 1. -/
theorem two_states {x : ℝ} (hx : 0 < x) : (1 - Real.exp (-Real.log x)) / (1 + Real.exp (-Real.log x)) = spd x := by
  have h1 : x + 1 ≠ 0 := by linarith
  have h2 : 1 + x⁻¹ ≠ 0 := by positivity
  rw [Real.exp_neg, Real.exp_log hx, spd, div_eq_div_iff h2 h1]; field_simp

/-- **A mirror.** Light goes from a medium `a` to a medium `b`: the field and its slope fit at the border, `1 + r = t` and `a (1 − r) = b t`. What comes back is the velocity of the pair `a`, `b`; from `n` to `1` it is the speed of `n`. -/
theorem mirror {a b r t : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 1 + r = t) (h2 : a * (1 - r) = b * t) : r = velocity a b := by
  have h : a + b ≠ 0 := by positivity
  rw [velocity, eq_div_iff h]; subst h1; linarith

/-! ## 2. All the primes -/

/-- `+1` for an even number of prime factors, each counted as often as it divides, and `−1` for an odd one. -/
def sign (n : ℕ) : ℝ := (-1) ^ ArithmeticFunction.cardFactors n

theorem sign_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : sign (m * n) = sign m * sign n := by
  rw [sign, ArithmeticFunction.cardFactors_mul hm hn, pow_add]; rfl

theorem sign_prime {p : ℕ} (hp : p.Prime) : sign p = -1 := by
  rw [sign, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]

theorem abs_sign (n : ℕ) : |sign n| = 1 := by rw [sign, abs_pow, abs_neg, abs_one, one_pow]

/-- `n ↦ n^(−s)`. -/
def wt (s : ℝ) (hs : 1 < s) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_zero' := by rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  map_one' := by simp
  map_mul' m n := by push_cast; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `n ↦ ± n^(−s)`. -/
def swt (s : ℝ) (hs : 1 < s) : ℕ →*₀ ℝ where
  toFun n := sign n * (n : ℝ) ^ (-s)
  map_zero' := by rw [Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
  map_one' := by simp [sign]
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
    rw [sign_mul hm hn]; push_cast; rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring

theorem summable_wt {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => (n : ℝ) ^ (-s) := Real.summable_nat_rpow.2 (by linarith)

theorem summable_swt {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => sign n * (n : ℝ) ^ (-s) := by
  refine Summable.of_norm ((summable_wt hs).congr fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sign, one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- All the weight. -/
def all (s : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-s)
/-- The numbers with an even number of prime factors. -/
def even (s : ℝ) : ℝ := ∑' n : ℕ, if Even (ArithmeticFunction.cardFactors n) then (n : ℝ) ^ (-s) else 0
/-- The numbers with an odd number of prime factors. -/
def odd (s : ℝ) : ℝ := ∑' n : ℕ, if Even (ArithmeticFunction.cardFactors n) then 0 else (n : ℝ) ^ (-s)

theorem all_eq (s : ℝ) : all s = primonZ s := tsum_congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]

theorem all_pos {s : ℝ} (hs : 1 < s) : 0 < all s := by rw [all_eq]; exact primonZ_pos hs

theorem sign_eq (n : ℕ) : sign n = if Even (ArithmeticFunction.cardFactors n) then 1 else -1 := by
  rw [sign]; split_ifs with h
  · exact h.neg_one_pow
  · exact (Nat.not_even_iff_odd.1 h).neg_one_pow

theorem summable_even {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => if Even (ArithmeticFunction.cardFactors n) then (n : ℝ) ^ (-s) else 0 :=
  (((summable_wt hs).add (summable_swt hs)).div_const 2).congr fun n => by rw [sign_eq]; split_ifs <;> ring

theorem summable_odd {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => if Even (ArithmeticFunction.cardFactors n) then 0 else (n : ℝ) ^ (-s) :=
  (((summable_wt hs).sub (summable_swt hs)).div_const 2).congr fun n => by rw [sign_eq]; split_ifs <;> ring

theorem even_add_odd {s : ℝ} (hs : 1 < s) : even s + odd s = all s := by
  rw [even, odd, ← (summable_even hs).tsum_add (summable_odd hs)]
  exact tsum_congr fun n => by split_ifs <;> ring

theorem even_sub_odd {s : ℝ} (hs : 1 < s) : even s - odd s = ∑' n : ℕ, sign n * (n : ℝ) ^ (-s) := by
  rw [even, odd, ← (summable_even hs).tsum_sub (summable_odd hs)]
  exact tsum_congr fun n => by rw [sign_eq]; split_ifs <;> ring

/-- **The product of the speeds is even less odd.** For every `s > 1`, with the weight `n^(−s)` on the whole numbers: the speeds of `p^s` over all the primes multiply to the share of the numbers with an even number of prime factors less the share of those with an odd number. -/
theorem speeds_are_parity {s : ℝ} (hs : 1 < s) : HasProd (fun p : Nat.Primes => spd (((p : ℕ) : ℝ) ^ s)) ((even s - odd s) / all s) := by
  have h1 := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := wt s hs) ((summable_wt hs).norm)
  have h2 := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := swt s hs) ((summable_swt hs).norm)
  have h := h2.div₀ h1 (all_pos hs).ne'
  rw [even_sub_odd hs]
  refine h.congr_fun fun p => ?_
  have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  have hx : 1 < ((p : ℕ) : ℝ) ^ s := Real.one_lt_rpow (by exact_mod_cast p.2.one_lt) (by linarith)
  show spd (((p : ℕ) : ℝ) ^ s) = (1 - sign p * ((p : ℕ) : ℝ) ^ (-s))⁻¹ / (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹
  rw [sign_prime p.2, Real.rpow_neg hp.le]
  set x := ((p : ℕ) : ℝ) ^ s
  have a1 : x ≠ 0 := by linarith
  have a2 : x + 1 ≠ 0 := by linarith
  have a3 : x - 1 ≠ 0 := by linarith
  have e1 : 1 - -1 * x⁻¹ = (x + 1) / x := by field_simp; ring
  have e2 : 1 - x⁻¹ = (x - 1) / x := by field_simp
  rw [e1, e2, spd]; field_simp

/-- **Even less odd is `2/5`** at the weight `1/n²`. -/
theorem two_fifths : (even 2 - odd 2) / all 2 = 2 / 5 := by
  have h := speeds_are_parity (s := 2) (by norm_num)
  refine h.unique (prime_speeds.congr_fun fun p => ?_)
  rw [spd]; norm_cast

/-- **Seven tenths of the whole numbers, each with the weight `1/n²`, have an even number of prime factors**, and three tenths an odd number. -/
theorem seven_tenths : even 2 / all 2 = 7 / 10 ∧ odd 2 / all 2 = 3 / 10 := by
  have h1 := two_fifths
  have h2 := even_add_odd (s := 2) (by norm_num)
  have h3 := (all_pos (s := 2) (by norm_num)).ne'
  rw [div_eq_iff h3] at h1
  constructor <;> rw [div_eq_iff h3] <;> linarith

/-! ## 3. At the pole of `ζ` -/

/-- Even less odd is `ζ(2s)/ζ(s)²`. -/
theorem parity_eq {s : ℝ} (hs : 1 < s) : (even s - odd s) / all s = primonZ (2 * s) / primonZ s ^ 2 := by
  have h := hasProd_tanh 0 (σ := s / 2) (by linarith)
  have e : Real.exp (-totalDefect 0 (s / 2)) = primonZ (2 * s) / primonZ s ^ 2 := by
    have e1 : 2 * (s / 2) = s := by ring
    rw [totalDefect_eq_doubling 0 (by linarith), e1, neg_sub, Real.exp_sub, Real.exp_log (primonZ_pos (by linarith)), exp_two_log (primonZ_pos hs)]
  rw [e] at h
  refine (speeds_are_parity hs).unique (h.congr_fun fun p => ?_)
  have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  rw [spd_eq_tanh (Real.rpow_pos_of_pos hp s), RH.BoostRotation.rapidity, Real.log_rpow hp]; congr 1; ring

/-- **At the pole of `ζ` even and odd balance**: as `s → 1` the even less the odd goes to zero. -/
theorem balance : Tendsto (fun s : ℝ => (even s - odd s) / all s) (𝓝[>] 1) (𝓝 0) := by
  have h := tendsto_sub_mul_tsum_nat_rpow
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.sub_const 1
    rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun s : ℝ => primonZ 2 * (s - 1) ^ 2 / ((s - 1) * primonZ s) ^ 2) (𝓝[>] 1) (𝓝 (primonZ 2 * 0 ^ 2 / 1 ^ 2)) :=
    (tendsto_const_nhds.mul (h1.pow 2)).div (h.pow 2) (by norm_num)
  rw [show primonZ 2 * 0 ^ 2 / 1 ^ 2 = 0 by ring] at hb
  refine squeeze_zero' ?_ ?_ hb <;> filter_upwards [self_mem_nhdsWithin] with s hs
  · rw [parity_eq hs]; exact div_nonneg (primonZ_pos (by have : 1 < s := hs; linarith)).le (sq_nonneg _)
  · have hs' : 1 < s := hs
    have h0 : 0 < s - 1 := by linarith
    have hz := primonZ_pos hs'
    have hle : primonZ (2 * s) ≤ primonZ 2 := by
      rw [← all_eq, ← all_eq]
      refine (summable_wt (by linarith)).tsum_le_tsum (fun n => ?_) (summable_wt (by norm_num))
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    rw [parity_eq hs', mul_pow, mul_comm ((s - 1) ^ 2), mul_div_mul_right _ _ (pow_pos h0 2).ne']
    gcongr

end RH.PrimeSpeeds.Parity
