import Vendor.Whole.Dec24.PrimeErrors.PNTError

/-!
# Mills' theorem and Mills' constant, from the tree's prime number theorem with square-root error

Formal Conjectures (@dafc97c4), `FormalConjectures/Wikipedia/Mills.lean`:
* `Mills.exists'`: there is `A > 1` with `⌊A^{3^n}⌋` prime for every `n ≥ 1` (Mills, 1947);
* `Mills.exists_least`: there is a least such `A`, Mills' constant.

Both hold here (`mills_exists`, `mills_exists_least`). The input is `RH.PrimeErrors.theta_sharp`,
`|θ(x) − x| ≤ C √x log² x`, which the tree has from the Riemann hypothesis (OpenAI's effective prime number theorem with the root
`RH.riemann_hypothesis`). From it: for every large `N` there is a prime `p` with `N³ < p` and `p + 1 < (N + 1)³`
(`exists_prime_between_cubes`): the gap `(N + 1)³ − N³ ≈ 3N²` beats the error `≈ N^{3/2} log² N`. Mills' nested intervals
`[q_n^{3^{-n}}, (q_n + 1)^{3^{-n}})` then shrink to one `A`. The least one exists because `⌊·⌋` is continuous from the right.

The numerical value `1.3063778838…` (Caldwell–Cheng) is not proved here: it needs the error constant of `theta_sharp` made explicit
and the first terms `2, 11, 1361, 2521008887, …` checked.
-/

set_option autoImplicit false

namespace RH.FormalConjectures

namespace FC.Mills

/-- Formal Conjectures' `Mills.IsMills`: `⌊A^{3^n}⌋` is prime for every positive integer `n`. -/
abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

/-- Formal Conjectures' `Mills.IsMinMills`: `A` is the least Mills number. -/
abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

end FC.Mills

open Real

/-! ## A prime between consecutive cubes -/

/-- `√x · log² x ≤ 576 x^{7/12}` for `x ≥ 1`. -/
theorem sqrt_mul_log_sq_le {x : ℝ} (hx : 1 ≤ x) : √x * Real.log x ^ 2 ≤ 576 * x ^ (7 / 12 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl : Real.log x ≤ 24 * x ^ (1 / 24 : ℝ) := by
    have := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 24)
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  have hsq : Real.log x ^ 2 ≤ 576 * x ^ (1 / 12 : ℝ) := by
    have h2 : Real.log x ^ 2 ≤ (24 * x ^ (1 / 24 : ℝ)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have h3 : (24 * x ^ (1 / 24 : ℝ)) ^ 2 = 576 * x ^ (1 / 12 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 24 : ℝ)), ← Real.rpow_mul hx0]
      norm_num
    linarith
  rw [Real.sqrt_eq_rpow]
  calc x ^ (1 / 2 : ℝ) * Real.log x ^ 2 ≤ x ^ (1 / 2 : ℝ) * (576 * x ^ (1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx0 _)
    _ = 576 * x ^ (7 / 12 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add' hx0 (by norm_num)]
        norm_num

/-- With no prime in `(a, b]`, `θ(b) = θ(a)`. -/
theorem theta_eq_of_no_prime {a b : ℕ} (hab : a ≤ b) (h : ∀ p : ℕ, p.Prime → a < p → b < p) :
    Chebyshev.theta (b : ℝ) = Chebyshev.theta (a : ℝ) := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpb⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hpa
    exact absurd hpb (not_le.mpr (h p hp (not_le.mp hpa)))
  · rintro ⟨⟨h0, hpa⟩, hp⟩
    exact ⟨⟨h0, hpa.trans hab⟩, hp⟩

/-- **A prime between consecutive cubes**: for every large `N` there is a prime `p` with `N³ < p` and `p + 1 < (N + 1)³`. -/
theorem exists_prime_between_cubes :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ p : ℕ, p.Prime ∧ N ^ 3 < p ∧ p + 1 < (N + 1) ^ 3 := by
  obtain ⟨C, hC, hθ⟩ := RH.PrimeErrors.theta_sharp
  refine ⟨⌈(1536 * C) ^ (12 : ℕ)⌉₊ + 2, fun N hN => ?_⟩
  by_contra hno
  push Not at hno
  have hN2 : 2 ≤ N := by omega
  -- `a = N³`, `b = (N + 1)³ − 2`
  set a : ℕ := N ^ 3 with ha
  set b : ℕ := (N + 1) ^ 3 - 2 with hb
  have hab3 : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
  have hbval : b + 2 = (N + 1) ^ 3 := by rw [hb]; omega
  have hab : a ≤ b := by rw [ha]; omega
  have hgap : 3 * N ^ 2 ≤ b - a := by rw [ha]; omega
  have hnoP : ∀ p : ℕ, p.Prime → a < p → b < p := by
    intro p hp hap
    by_contra hpb
    push Not at hpb
    have := hno p hp hap
    omega
  have hθeq := theta_eq_of_no_prime hab hnoP
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by
    have : 8 ≤ a := by rw [ha]; nlinarith
    exact_mod_cast this.trans' (by norm_num)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := ha2.trans (by exact_mod_cast hab)
  have hθa := hθ a ha2
  have hθb := hθ b hb2
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  -- the error at `a` is at most the error at `b`
  have hmono : √(a : ℝ) * Real.log a ^ 2 ≤ √(b : ℝ) * Real.log b ^ 2 := by
    have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
    have hl : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab'
    exact mul_le_mul (Real.sqrt_le_sqrt hab') (pow_le_pow_left₀ hla hl 2) (by positivity) (Real.sqrt_nonneg _)
  have hdiff : ((b : ℝ) - a) ≤ 2 * C * (√(b : ℝ) * Real.log b ^ 2) := by
    rw [hθeq] at hθb
    have h1 := (abs_le.mp hθa).2
    have h2 := (abs_le.mp hθb).1
    nlinarith [mul_le_mul_of_nonneg_left hmono hC.le]
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have herr := sqrt_mul_log_sq_le hb1
  -- the gap: `b − a ≥ 3N² ≥ (3/4) b^{2/3}`
  have hgapR : (3 : ℝ) * (N : ℝ) ^ 2 ≤ (b : ℝ) - a := by
    have : ((3 * N ^ 2 : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hgap
    rw [Nat.cast_sub hab] at this
    push_cast at this
    exact this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hb8 : (b : ℝ) ≤ (2 * (N : ℝ)) ^ 3 := by
    have : b ≤ (2 * N) ^ 3 := by rw [hb]; nlinarith
    exact_mod_cast this
  have hcube : (b : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (N : ℝ) := by
    have h := Real.rpow_le_rpow hb0 hb8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h
  have htwo : (b : ℝ) ^ (2 / 3 : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hb0 _) hcube 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0] at h
    norm_num at h
    nlinarith
  -- `b^{1/12} > 1536 C`
  have hbig : (1536 * C) ^ (12 : ℕ) < (b : ℝ) := by
    have h1 : (1536 * C) ^ (12 : ℕ) ≤ (⌈(1536 * C) ^ (12 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(1536 * C) ^ (12 : ℕ)⌉₊ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have h3 : (N : ℝ) ≤ (b : ℝ) := by
      have : N ≤ b := by rw [hb]; nlinarith
      exact_mod_cast this
    linarith
  have h12 : 1536 * C < (b : ℝ) ^ (1 / 12 : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity) hbig (by norm_num : (0 : ℝ) < 1 / 12)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((12 : ℕ) : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one] at h
  have hsplit : (b : ℝ) ^ (2 / 3 : ℝ) = (b : ℝ) ^ (7 / 12 : ℝ) * (b : ℝ) ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add' hb0 (by norm_num)]; norm_num
  have h7 : 0 < (b : ℝ) ^ (7 / 12 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have : (3 / 4 : ℝ) * (b : ℝ) ^ (2 / 3 : ℝ) ≤ 1152 * C * (b : ℝ) ^ (7 / 12 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤ 2 * C)]
  rw [hsplit] at this
  nlinarith [mul_lt_mul_of_pos_left h12 h7]

/-! ## Mills' nested intervals -/

/-- `(x^{(1/3)^n})^{3^n} = x` for `x ≥ 0`. -/
theorem rpow_third_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ ((1 / 3 : ℝ) ^ n)) ^ (3 ^ n : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  push_cast
  rw [← mul_pow, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_pow, Real.rpow_one]

/-- `x^{(1/3)^n} = (x³)^{(1/3)^{n+1}}` for `x ≥ 0`. -/
theorem rpow_third_succ {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((1 / 3 : ℝ) ^ n) = (x ^ (3 : ℕ)) ^ ((1 / 3 : ℝ) ^ (n + 1)) := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  congr 1
  rw [pow_succ]
  push_cast
  ring

/-- **Mills' theorem** (Formal Conjectures' `Mills.exists'`): there is `A > 1` with `⌊A^{3^n}⌋` prime for every `n ≥ 1`. -/
theorem mills_exists : ∃ A > 1, FC.Mills.IsMills A := by
  obtain ⟨N₀, hN₀⟩ := exists_prime_between_cubes
  obtain ⟨p₀, hp₀le, hp₀⟩ := Nat.exists_infinite_primes (N₀ + 2)
  classical
  let next : ℕ → ℕ := fun m => if hm : N₀ ≤ m then Classical.choose (hN₀ m hm) else m
  let q : ℕ → ℕ := fun n => next^[n] p₀
  have hq0 : q 0 = p₀ := rfl
  have hqs : ∀ n, q (n + 1) = next (q n) := fun n => Function.iterate_succ_apply' next n p₀
  have hinv : ∀ n, N₀ + 2 ≤ q n ∧ (q n).Prime := by
    intro n
    induction n with
    | zero => exact ⟨hp₀le, hp₀⟩
    | succ n ih =>
      have hm : N₀ ≤ q n := by omega
      have hspec := Classical.choose_spec (hN₀ (q n) hm)
      have hnext : q (n + 1) = Classical.choose (hN₀ (q n) hm) := by rw [hqs]; simp [next, hm]
      rw [hnext]
      refine ⟨?_, hspec.1⟩
      have : q n ≤ q n ^ 3 := Nat.le_self_pow (by norm_num) _
      omega
  have hstep : ∀ n, q n ^ 3 < q (n + 1) ∧ q (n + 1) + 1 < (q n + 1) ^ 3 := by
    intro n
    have hm : N₀ ≤ q n := by have := (hinv n).1; omega
    have hspec := Classical.choose_spec (hN₀ (q n) hm)
    have hnext : q (n + 1) = Classical.choose (hN₀ (q n) hm) := by rw [hqs]; simp [next, hm]
    rw [hnext]
    exact hspec.2
  set t : ℕ → ℝ := fun n => (1 / 3 : ℝ) ^ n with ht
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  set u : ℕ → ℝ := fun n => ((q n : ℕ) : ℝ) ^ t n with hu
  set v : ℕ → ℝ := fun n => (((q n : ℕ) : ℝ) + 1) ^ t n with hv
  have hu_mono : Monotone u := by
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [hu, ht]
    rw [rpow_third_succ (Nat.cast_nonneg _) n]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast (hstep n).1.le
  have hv_anti : ∀ n, v (n + 1) < v n := by
    intro n
    simp only [hv, ht]
    rw [rpow_third_succ (by positivity : (0 : ℝ) ≤ (q n : ℝ) + 1) n]
    apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
    exact_mod_cast (hstep n).2
  have hv_antitone : Antitone v := antitone_nat_of_succ_le fun n => (hv_anti n).le
  have huv : ∀ n, u n < v n := fun n =>
    Real.rpow_lt_rpow (Nat.cast_nonneg _) (by linarith) (htpos n)
  have hle : ∀ m n, u m ≤ v n := by
    intro m n
    calc u m ≤ u (max m n) := hu_mono (le_max_left _ _)
      _ ≤ v (max m n) := (huv _).le
      _ ≤ v n := hv_antitone (le_max_right _ _)
  have hbdd : BddAbove (Set.range u) := ⟨v 0, by rintro _ ⟨m, rfl⟩; exact hle m 0⟩
  set A : ℝ := ⨆ n, u n with hA
  have huA : ∀ n, u n ≤ A := fun n => le_ciSup hbdd n
  have hAv : ∀ n, A < v n := fun n =>
    lt_of_le_of_lt (ciSup_le fun m => hle m (n + 1)) (hv_anti n)
  have hu0 : u 0 = (q 0 : ℝ) := by simp [hu, ht]
  have hA1 : 1 < A := by
    have : (2 : ℝ) ≤ q 0 := by exact_mod_cast (hinv 0).2.two_le
    linarith [huA 0, hu0]
  have hA0 : 0 ≤ A := by linarith
  have hfloor : ∀ n : ℕ, ⌊A ^ (3 ^ n)⌋₊ = q n := by
    intro n
    rw [Nat.floor_eq_iff (pow_nonneg hA0 _)]
    constructor
    · have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (huA n) (3 ^ n)
      simp only [ht] at h
      rwa [rpow_third_pow (Nat.cast_nonneg _)] at h
    · have h := pow_lt_pow_left₀ (hAv n) hA0 (pow_ne_zero n (by norm_num : (3 : ℕ) ≠ 0))
      simp only [hv, ht] at h
      rwa [rpow_third_pow (by positivity)] at h
  refine ⟨A, hA1, fun n => ?_⟩
  rw [hfloor n]
  exact (hinv n).2.prime

/-- Every Mills number is at least `2^{1/3}`, so above `1` by a fixed amount. -/
theorem mills_ge {x : ℝ} (hx1 : 1 < x) (hx : FC.Mills.IsMills x) : (2 : ℝ) ≤ x ^ 3 := by
  have h := hx 1
  simp only [PNat.one_coe, pow_one] at h
  have h2 : 2 ≤ ⌊x ^ 3⌋₊ := (Nat.prime_iff.mpr h).two_le
  have h3 : (⌊x ^ 3⌋₊ : ℝ) ≤ x ^ 3 := Nat.floor_le (by positivity)
  have : (2 : ℝ) ≤ (⌊x ^ 3⌋₊ : ℝ) := by exact_mod_cast h2
  linarith

/-- **Mills' constant exists** (Formal Conjectures' `Mills.exists_least`): there is a least Mills number. -/
theorem mills_exists_least : ∃ A, FC.Mills.IsMinMills A := by
  set S : Set ℝ := {x | x > 1 ∧ FC.Mills.IsMills x} with hS
  obtain ⟨A₀, hA₀1, hA₀⟩ := mills_exists
  have hne : S.Nonempty := ⟨A₀, hA₀1, hA₀⟩
  have hbdd : BddBelow S := ⟨1, fun x hx => hx.1.le⟩
  set m : ℝ := sInf S with hm
  have hm1 : 1 ≤ m := le_csInf hne fun x hx => hx.1.le
  have hm0 : 0 ≤ m := by linarith
  -- `m > 1`: every element has `x³ ≥ 2`
  have hcube : ∀ x ∈ S, (2 : ℝ) ≤ x ^ 3 := fun x hx => mills_ge hx.1 hx.2
  have hm3 : (2 : ℝ) ≤ m ^ 3 := by
    by_contra hlt
    push Not at hlt
    -- some element of `S` is below `2^{1/3}`, as close to `m` as we like
    have hcont : ContinuousAt (fun y : ℝ => y ^ 3) m := (continuous_pow 3).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (2 - m ^ 3) (by linarith)
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < m + δ by linarith)
    have hmx : m ≤ x := csInf_le hbdd hxS
    have hdist : dist x m < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have := hball hdist
    rw [Real.dist_eq] at this
    have := hcube x hxS
    linarith [abs_lt.mp ‹|x ^ 3 - m ^ 3| < 2 - m ^ 3›]
  have hmgt : 1 < m := by
    by_contra hle
    push Not at hle
    have : m ^ 3 ≤ 1 := pow_le_one₀ hm0 hle
    linarith
  refine ⟨m, ⟨hmgt, fun n => ?_⟩, fun x hx => csInf_le hbdd hx⟩
  -- right-continuity of `⌊·⌋`: some element of `S` has the same floor at `3^n`
  set k : ℕ := 3 ^ (n : ℕ) with hk
  set y : ℝ := m ^ k with hy
  have hy0 : 0 ≤ y := pow_nonneg hm0 _
  have hylt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hcont : ContinuousAt (fun z : ℝ => z ^ k) m := (continuous_pow k).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ((⌊y⌋₊ : ℝ) + 1 - y) (by linarith)
  obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < m + δ by linarith)
  have hmx : m ≤ x := csInf_le hbdd hxS
  have hdist : dist x m < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have hxk := hball hdist
  rw [Real.dist_eq] at hxk
  have hxk' : x ^ k < (⌊y⌋₊ : ℝ) + 1 := by linarith [(abs_lt.mp hxk).2]
  have hyx : y ≤ x ^ k := pow_le_pow_left₀ hm0 hmx k
  have hfl : ⌊x ^ k⌋₊ = ⌊y⌋₊ := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨(Nat.floor_le hy0).trans hyx, hxk'⟩
  have := hxS.2 n
  rw [← hk, hfl] at this
  exact this

end RH.FormalConjectures

#print axioms RH.FormalConjectures.exists_prime_between_cubes
#print axioms RH.FormalConjectures.mills_exists
#print axioms RH.FormalConjectures.mills_exists_least
