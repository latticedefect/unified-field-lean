import Vendor.Whole.Jan01.BoundedGaps.Defs
import Vendor.Whole.Dec26.PrimesInAP.LeastPrime

/-!
# Primes in progressions counted one by one, with square-root error, one constant for every modulus

From `RH.PrimesInAP.psiAP_bound_uniform` at `Q` and at `Q = 1` (von Koch): `E(t) = ψ(t; Q, a) − ψ(t)/φ(Q)` is
`O((1 + log(Q+1))² √t log² t)`; the prime powers `p^k`, `k ≥ 2`, weigh `≤ 2 √t log t` (`RH.PrimesInAP.sumW_not_prime_le`);
Abel summation against `1/log t` turns the prime-weighted difference into `π(x; Q, a) − π(x)/φ(Q)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundedGaps

open Finset
open scoped ArithmeticFunction.vonMangoldt

/-! ### Summation by parts, discrete -/

/-- `Σ_{i ≤ N} d_i f_i = S_N f_N + Σ_{k < N} S_k (f_k − f_{k+1})`, `S_k = Σ_{i ≤ k} d_i`. -/
theorem abel_id (d f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), d i * f i = (∑ i ∈ range (N + 1), d i) * f N +
      ∑ k ∈ range N, (∑ i ∈ range (k + 1), d i) * (f k - f (k + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => d i * f i), ih,
      Finset.sum_range_succ (fun k => (∑ i ∈ range (k + 1), d i) * (f k - f (k + 1))),
      Finset.sum_range_succ d (n + 1)]
    ring

/-- **Abel's bound**: `f` decreasing and nonnegative, partial sums `≤ M` in size up to `N`: `|Σ_{i ≤ N} d_i f_i| ≤ M f(0)`. -/
theorem abel_bound (d f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ k, 0 ≤ f k) (M : ℝ) (N : ℕ)
    (hS : ∀ k ≤ N, |∑ i ∈ range (k + 1), d i| ≤ M) : |∑ i ∈ range (N + 1), d i * f i| ≤ M * f 0 := by
  rw [abel_id]
  have hΔ : ∀ k, 0 ≤ f k - f (k + 1) := fun k => sub_nonneg.mpr (hf (Nat.le_succ k))
  have h1 : |(∑ i ∈ range (N + 1), d i) * f N| ≤ M * f N := by
    rw [abs_mul, abs_of_nonneg (hf0 N)]
    exact mul_le_mul_of_nonneg_right (hS N le_rfl) (hf0 N)
  have h2 : |∑ k ∈ range N, (∑ i ∈ range (k + 1), d i) * (f k - f (k + 1))| ≤ M * (f 0 - f N) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_range_sub' f N, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul, abs_of_nonneg (hΔ k)]
    exact mul_le_mul_of_nonneg_right (hS k (Finset.mem_range.mp hk).le) (hΔ k)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ M * f N + M * (f 0 - f N) := add_le_add h1 h2
    _ = M * f 0 := by ring

/-! ### The prime weights -/

/-- `log p` on the primes `p ≡ a`. -/
def wAP (Q : ℕ) (a : ZMod Q) (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod Q) = a then Real.log n else 0

/-- `log p` on the primes. -/
def wP (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- `Λ` on the prime powers that are not primes. -/
def wNP (n : ℕ) : ℝ := if n.Prime then 0 else Λ n

theorem range_succ_eq_insert (k : ℕ) : range (k + 1) = insert 0 (Icc 1 k) := by
  ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

theorem residueClass_split {Q : ℕ} (a : ZMod Q) (n : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass a n =
      wAP Q a n + (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) := by
  by_cases hp : n.Prime
  · simp only [wAP, hp, true_and, if_true, add_zero]
    rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
    by_cases h : (n : ZMod Q) = a
    · simp [h, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [h]
  · simp [wAP, hp]

theorem vonMangoldt_split (n : ℕ) : Λ n = wP n + wNP n := by
  by_cases hp : n.Prime
  · simp [wP, wNP, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [wP, wNP, hp]

/-- `ψ(x) = ψ(x; 1, 0)`. -/
theorem psiAP_one (k : ℕ) : RH.PrimesInAP.psiAP (0 : ZMod 1) k = ∑ n ∈ Icc 1 k, Λ n := by
  unfold RH.PrimesInAP.psiAP RH.PrimesInAP.sumW
  rw [Nat.floor_natCast]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
  simp [Subsingleton.elim (n : ZMod 1) 0]

theorem sum_wNP_le (k : ℕ) (hk : 1 ≤ k) : ∑ n ∈ Icc 1 k, wNP n ≤ 2 * Real.sqrt k * Real.log k := by
  have h := RH.PrimesInAP.sumW_not_prime_le (x := (k : ℝ)) (by exact_mod_cast hk)
  unfold RH.PrimesInAP.sumW at h
  rw [Nat.floor_natCast] at h
  exact h

/-- The weighted difference `d(n) = (1_{p ≡ a} − 1_p/φ(Q)) log n` and its partial sums. -/
def dAP (Q : ℕ) (a : ZMod Q) (n : ℕ) : ℝ := wAP Q a n - wP n / (Q.totient : ℝ)

theorem dAP_zero (Q : ℕ) (a : ZMod Q) : dAP Q a 0 = 0 := by simp [dAP, wAP, wP, Nat.not_prime_zero]

theorem abs_dAP_le (Q : ℕ) [NeZero Q] (a : ZMod Q) (n : ℕ) : |dAP Q a n| ≤ 2 * n := by
  have hφ : (1 : ℝ) ≤ Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hlog : ∀ n : ℕ, 0 ≤ Real.log n ∧ Real.log n ≤ n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨Real.log_nonneg hn1, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  obtain ⟨l0, l1⟩ := hlog n
  have ha : 0 ≤ wAP Q a n ∧ wAP Q a n ≤ n := by unfold wAP; split_ifs <;> constructor <;> linarith
  have hp : 0 ≤ wP n ∧ wP n ≤ n := by unfold wP; split_ifs <;> constructor <;> linarith
  have hq : 0 ≤ wP n / Q.totient ∧ wP n / Q.totient ≤ n := by
    refine ⟨div_nonneg hp.1 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold dAP
  rw [abs_le]; constructor <;> nlinarith

/-- The bookkeeping: `S = (ψ_a − k/φ) − (ψ − k)/φ + (P/φ − R)`, so `|S| ≤ X + Y + P`. -/
theorem comb_bound {S ψa ψ SA SP R P k φ X Y : ℝ} (hφ : 1 ≤ φ) (hS : S = SA - SP / φ) (ha : ψa = SA + R)
    (hb : ψ = SP + P) (hA : |ψa - k / φ| ≤ X) (hB : |ψ - k| ≤ Y) (hR0 : 0 ≤ R) (hRP : R ≤ P) :
    |S| ≤ X + Y + P := by
  have hφ0 : 0 < φ := by linarith
  have hP : 0 ≤ P := hR0.trans hRP
  have e : S = (ψa - k / φ) - (ψ - k) / φ + (P / φ - R) := by rw [hS, ha, hb]; ring
  have h2 : |(ψ - k) / φ| ≤ Y := by
    rw [abs_div, abs_of_pos hφ0]
    exact (div_le_self (abs_nonneg _) hφ).trans hB
  have h3 : |P / φ - R| ≤ P := by
    have := div_le_self hP hφ
    have := div_nonneg hP hφ0.le
    rw [abs_le]; constructor <;> linarith
  rw [e]
  calc _ ≤ |(ψa - k / φ) - (ψ - k) / φ| + |P / φ - R| := abs_add_le _ _
    _ ≤ |ψa - k / φ| + |(ψ - k) / φ| + |P / φ - R| := by gcongr; exact abs_sub _ _
    _ ≤ X + Y + P := by gcongr

/-- **`θ(k; Q, a) − θ(k)/φ(Q)` with square-root error, uniformly in the modulus**, `k ≥ 16`. -/
theorem theta_AP_bound : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Q : ℕ) [NeZero Q] (a : ZMod Q), IsUnit a → ∀ k : ℕ, 16 ≤ k →
    |∑ n ∈ Icc 1 k, dAP Q a n| ≤ C₁ * (1 + Real.log (Q + 1)) ^ 2 * Real.sqrt k * Real.log k ^ 2 := by
  obtain ⟨C, hC, h⟩ := RH.PrimesInAP.psiAP_bound_uniform
  refine ⟨2 * C + 2, by positivity, fun Q _ a ha k hk => ?_⟩
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hA := h Q a ha k hk16
  have hB := h 1 0 (isUnit_of_subsingleton 0) k hk16
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hB
  have hφ : (1 : ℝ) ≤ Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hℓ0 : 0 ≤ Real.log ((Q : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q); linarith)
  have hW1 : 1 ≤ (1 + Real.log ((Q : ℝ) + 1)) ^ 2 := one_le_pow₀ (by linarith)
  have hW2 : (1 + Real.log ((1 : ℝ) + 1)) ^ 2 ≤ (1 + Real.log ((Q : ℝ) + 1)) ^ 2 := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
    have : Real.log ((1 : ℝ) + 1) ≤ Real.log ((Q : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
    have h0 : 0 ≤ Real.log ((1 : ℝ) + 1) := Real.log_nonneg (by norm_num)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; linarith [Real.exp_one_lt_d9]
  have hs0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hNP := sum_wNP_le k (by omega)
  have hsplitA : RH.PrimesInAP.psiAP a k = ∑ n ∈ Icc 1 k, wAP Q a n +
      ∑ n ∈ Icc 1 k, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) := by
    unfold RH.PrimesInAP.psiAP RH.PrimesInAP.sumW
    rw [Nat.floor_natCast, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => residueClass_split a n
  have hsplit1 : RH.PrimesInAP.psiAP (0 : ZMod 1) k = ∑ n ∈ Icc 1 k, wP n + ∑ n ∈ Icc 1 k, wNP n := by
    rw [psiAP_one, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => vonMangoldt_split n
  have hS : ∑ n ∈ Icc 1 k, dAP Q a n = ∑ n ∈ Icc 1 k, wAP Q a n - (∑ n ∈ Icc 1 k, wP n) / Q.totient := by
    unfold dAP; rw [Finset.sum_sub_distrib, Finset.sum_div]
  have hR0 : 0 ≤ ∑ n ∈ Icc 1 k, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) :=
    Finset.sum_nonneg fun n _ => by
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hRP : ∑ n ∈ Icc 1 k, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) ≤
      ∑ n ∈ Icc 1 k, wNP n :=
    Finset.sum_le_sum fun n _ => by
      unfold wNP; split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_le a n
  have key := comb_bound hφ hS hsplitA hsplit1 hA hB hR0 hRP
  refine key.trans ?_
  have hlogL : Real.log k ≤ Real.log k ^ 2 := by nlinarith
  have e1 : C * (1 + Real.log (1 + 1)) ^ 2 * Real.sqrt k * Real.log k ^ 2 ≤
      C * (1 + Real.log ((Q : ℝ) + 1)) ^ 2 * Real.sqrt k * Real.log k ^ 2 := by gcongr
  have e2 : 2 * Real.sqrt k * Real.log k ≤ 2 * (1 + Real.log ((Q : ℝ) + 1)) ^ 2 * Real.sqrt k * Real.log k ^ 2 := by
    have : Real.log k ≤ (1 + Real.log ((Q : ℝ) + 1)) ^ 2 * Real.log k ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- **`π(x; Q, a) − π(x)/φ(Q)` with square-root error, uniformly in the modulus.** -/
theorem pi_AP_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (a : ZMod Q), IsUnit a → ∀ x : ℝ, 3 ≤ x →
    |(primeCountingZMod x Q a : ℝ) - (⌊x⌋₊.primeCounting : ℝ) / (Nat.totient Q : ℝ)| ≤
      C * (1 + Real.log (Q + 1)) ^ 2 * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C₁, hC₁, hθ⟩ := theta_AP_bound
  refine ⟨2 * (C₁ + 480), by positivity, fun Q _ a ha x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  set N := ⌊x⌋₊ with hNdef
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN0 : (0 : ℝ) < N := by linarith
  have hφ : (1 : ℝ) ≤ (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  set φ : ℝ := (Q.totient : ℝ) with hφdef
  set W : ℝ := (1 + Real.log ((Q : ℝ) + 1)) ^ 2 with hWdef
  have hℓ0 : 0 ≤ Real.log ((Q : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q); linarith)
  have hW1 : 1 ≤ W := one_le_pow₀ (by linarith)
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  have hsN : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; linarith
  -- the count as a sum
  let f : ℕ → ℝ := fun i => 1 / Real.log ((max i 2 : ℕ) : ℝ)
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    have : (2 : ℝ) ≤ ((max i 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right i 2
    exact div_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hfa : Antitone f := fun i j hij => by
    have h2 : (2 : ℝ) ≤ ((max i 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right i 2
    have hij' : ((max i 2 : ℕ) : ℝ) ≤ ((max j 2 : ℕ) : ℝ) := by exact_mod_cast max_le_max hij le_rfl
    have hl : 0 < Real.log ((max i 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    exact one_div_le_one_div_of_le hl (Real.log_le_log (by linarith) hij')
  have hcount : (primeCountingZMod x Q a : ℝ) - (N.primeCounting : ℝ) / φ =
      ∑ i ∈ range (N + 1), dAP Q a i * f i := by
    have h1 : primeCountingZMod x Q a = ((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod Q) = a)).card := by
      unfold primeCountingZMod
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range, Nat.lt_succ_iff, hNdef,
        Nat.le_floor_iff hx0]
      tauto
    have h2 : N.primeCounting = ((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime)).card := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [h1, h2, Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hp : i.Prime
    · have hi2 : max i 2 = i := max_eq_left hp.two_le
      have hl : Real.log (i : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [dAP, wAP, wP, hp, true_and, if_true, f, hi2]
      split_ifs <;> field_simp <;> rw [hφdef] <;> ring
    · simp [dAP, wAP, wP, hp]
  -- partial sums
  set M : ℝ := (C₁ + 480) * W * Real.sqrt N * Real.log N ^ 2 with hMdef
  have hWsL : 1 ≤ W * Real.sqrt N * Real.log N ^ 2 := by
    have : 1 ≤ Real.log N ^ 2 := one_le_pow₀ hL1
    have : 1 ≤ W * Real.sqrt N := by nlinarith
    nlinarith
  have hS : ∀ k ≤ N, |∑ i ∈ range (k + 1), dAP Q a i| ≤ M := by
    intro k hk
    by_cases hk16 : 16 ≤ k
    · rw [range_succ_eq_insert, Finset.sum_insert (by simp), dAP_zero, zero_add]
      refine (hθ Q a ha k hk16).trans ?_
      have hk16' : (16 : ℝ) ≤ k := by exact_mod_cast hk16
      have hk0 : (0 : ℝ) < k := by linarith
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
      have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
      have e1 : Real.sqrt k ≤ Real.sqrt N := Real.sqrt_le_sqrt hkN
      have e2 : Real.log k ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlk (Real.log_le_log hk0 hkN) 2
      have e3 : C₁ * W * Real.sqrt k * Real.log k ^ 2 ≤ C₁ * W * Real.sqrt N * Real.log N ^ 2 := by gcongr
      have e4 : 0 ≤ 480 * (W * Real.sqrt N * Real.log N ^ 2) := by positivity
      rw [hMdef]; nlinarith
    · push Not at hk16
      have hsum : ∑ i ∈ range (k + 1), (2 * (i : ℝ)) ≤ ∑ i ∈ range 16, (2 * (i : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          (fun i _ _ => by positivity)
      have h240 : ∑ i ∈ range 16, (2 * (i : ℝ)) = 240 := by
        simp [Finset.sum_range_succ]; norm_num
      calc |∑ i ∈ range (k + 1), dAP Q a i| ≤ ∑ i ∈ range (k + 1), |dAP Q a i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range (k + 1), (2 * (i : ℝ)) := Finset.sum_le_sum fun i _ => abs_dAP_le Q a i
        _ ≤ 480 * (W * Real.sqrt N * Real.log N ^ 2) := by linarith
        _ ≤ M := by
          rw [hMdef]
          have : 0 ≤ C₁ * (W * Real.sqrt N * Real.log N ^ 2) := by positivity
          nlinarith
  have hab := abel_bound (dAP Q a) f hfa hf0 M N hS
  have hf00 : f 0 ≤ 2 := by
    have : f 0 = 1 / Real.log 2 := by simp [f]
    rw [this, div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_two_gt_d9]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hS 0 (by omega))
  rw [hcount]
  refine hab.trans ?_
  have hlN : 0 ≤ Real.log N := by linarith
  have e1 : Real.sqrt N ≤ Real.sqrt x := Real.sqrt_le_sqrt hNx
  have e2 : Real.log N ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hlN (Real.log_le_log hN0 hNx) 2
  have e3 : M ≤ (C₁ + 480) * W * Real.sqrt x * Real.log x ^ 2 := by rw [hMdef]; gcongr
  calc M * f 0 ≤ M * 2 := mul_le_mul_of_nonneg_left hf00 hM0
    _ ≤ 2 * (C₁ + 480) * (1 + Real.log (Q + 1)) ^ 2 * Real.sqrt x * Real.log x ^ 2 := by
      rw [← hWdef]; nlinarith

end RH.BoundedGaps

#print axioms RH.BoundedGaps.pi_AP_bound
