import Vendor.Whole.Dec25.NoEscape.Large
import Vendor.Whole.Dec25.NoEscape.Primes

/-!
# Soundararajan's arithmetic theorem

**`mass_ratio`**: for every `b : ℕ → ℂ` with Hecke's recursion (`RH.BilliardBound.HeckeRec`,
`Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean`), every real `x` and every `y ≥ 1`,

  `y · (∑_{n ≤ x/y} |b n|²)⁴ ≤ B⁴ · (∑_{n ≤ x} |b n|²)⁴`,  `B = 2³²`,

that is `∑_{n ≤ x/y} |b n|² ≤ 2³² y^{−1/4} ∑_{n ≤ x} |b n|²` (`arith_bound`). No bound on the size of `b` is assumed.
This is Theorem 3 of Soundararajan (Annals 172, 2010), with the exponent `1/4` in place of his `1/2 − ε`: the bootstrap below
runs with the rate `y^{−1/4}`, which needs no logarithms and leaves room for Mathlib's Chebyshev constants. Any rate that tends
to zero gives `NoEscape`.

The proof is his: fix `x`; take `y` almost maximal with `F(y) = A(x/y)/A(x) > B y^{−1/4}`; take the primes `p ∈ (√y/32, √y]`
(`many_primes`). Either half of them have `|b p| ≤ ½` (Case 1, squares `p²`, `few_sq_divisors` and `many_sq_le`) or half have
`|b p| > ½`, and then one dyadic class of `|b p|²` is large (Case 2, pairs `p₁ p₂`, `few_divisors` and `many_le`). In each case
the `n ≤ x/y` with few divisors from the class carry less than `F/4` of the mass, those with many are bounded through
`F(y') ≤ B y'^{−1/4}` at a larger `y'` by less than `F/2`, a contradiction.

Used by name: `HeckeRec` and `HeckeRec.one` (`WaveEuler.lean`); `A`, `box`, `sq_A_le`, `sq_eq`, `A_mono`, `one_le_A`, `A_eq_zero`
(`HeckeSums.lean`); `few_sq_divisors`, `few_divisors` (`Count.lean`); `many_sq_le`, `many_le`, `choose_le` (`Large.lean`);
`many_primes`, `mem_primesIoc` (`Primes.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open Finset RH.BilliardBound

variable {b : ℕ → ℂ}

/-- `β = 2¹⁶`. -/
def sB : ℝ := 2 ^ 16

/-- The constant `B = β² = 2³²`. -/
def bigB : ℝ := sB ^ 2

theorem sB_pos : 0 < sB := by unfold sB; positivity

theorem bigB_pos : 0 < bigB := by unfold bigB; exact pow_pos sB_pos 2

theorem bigB_eq : bigB = 2 ^ 32 := by unfold bigB sB; norm_num

/-! ## 1. Numerical closings -/

/-- **The tail**: if `y q^n a⁴ ≤ B⁴ S⁴`, `B⁴ < y F⁴` and `q t⁴ ≥ 1`, then `a ≤ S F tⁿ`. -/
theorem tail_le {S F y q t a Bc : ℝ} (n : ℕ) (hS : 0 < S) (hF : 0 ≤ F) (hy : 0 < y) (hq : 0 < q) (ht : 0 ≤ t)
    (hyF : Bc ^ 4 < y * F ^ 4) (hqt : 1 ≤ q * t ^ 4) (hmax : y * q ^ n * a ^ 4 ≤ Bc ^ 4 * S ^ 4) :
    a ≤ S * F * t ^ n := by
  by_contra h
  push Not at h
  have hR0 : 0 ≤ S * F * t ^ n := by positivity
  have h4 : (S * F * t ^ n) ^ 4 < a ^ 4 := pow_lt_pow_left₀ h hR0 (by norm_num)
  have hY : 0 < y * q ^ n := by positivity
  have h5 : y * q ^ n * (S * F * t ^ n) ^ 4 < Bc ^ 4 * S ^ 4 := lt_of_lt_of_le (mul_lt_mul_of_pos_left h4 hY) hmax
  have e : y * q ^ n * (S * F * t ^ n) ^ 4 = S ^ 4 * (y * F ^ 4) * (q * t ^ 4) ^ n := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  rw [e] at h5
  have h6 : 1 ≤ (q * t ^ 4) ^ n := one_le_pow₀ hqt
  have h7 : S ^ 4 * Bc ^ 4 < S ^ 4 * (y * F ^ 4) := mul_lt_mul_of_pos_left hyF (by positivity)
  have h8 : S ^ 4 * (y * F ^ 4) ≤ S ^ 4 * (y * F ^ 4) * (q * t ^ 4) ^ n := le_mul_of_one_le_right (by positivity) h6
  linarith

/-- **Case 1, the closing**: `C(N, K+1) 11^{K+1} A₁ ≤ S F/2`. -/
theorem case_one_num {S F N Bc Ch A₁ : ℝ} {K : ℕ} (hS : 0 < S) (hF : 0 < F) (hN : 0 < N) (hK : N * F / 16 ≤ K + 1)
    (hB : 6336 ≤ Bc) (hCh : Ch ≤ (3 * N / (K + 1)) ^ (K + 1)) (hA₁ : A₁ ≤ S * F * (6 * F / Bc) ^ (K + 1)) (hA0 : 0 ≤ A₁) :
    Ch * (11 ^ (K + 1) * A₁) ≤ S * F / 2 := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  have hB0 : 0 < Bc := by linarith
  have h48 : 3 * N / (K + 1) ≤ 48 / F := by
    rw [div_le_div_iff₀ hK0 hF]; linarith
  have hCh' : Ch ≤ (48 / F) ^ (K + 1) := hCh.trans (pow_le_pow_left₀ (by positivity) h48 _)
  have hp : (0 : ℝ) ≤ 11 ^ (K + 1) * A₁ := by positivity
  calc Ch * (11 ^ (K + 1) * A₁) ≤ (48 / F) ^ (K + 1) * (11 ^ (K + 1) * (S * F * (6 * F / Bc) ^ (K + 1))) :=
        mul_le_mul hCh' (mul_le_mul_of_nonneg_left hA₁ (by positivity)) hp (by positivity)
    _ = S * F * (48 / F * 11 * (6 * F / Bc)) ^ (K + 1) := by rw [mul_pow, mul_pow]; ring
    _ = S * F * (3168 / Bc) ^ (K + 1) := by
        have hbase : 48 / F * 11 * (6 * F / Bc) = 3168 / Bc := by field_simp; ring
        rw [hbase]
    _ ≤ S * F * (1 / 2) ^ (K + 1) := by
        have hb2 : 3168 / Bc ≤ 1 / 2 := by rw [div_le_div_iff₀ hB0 (by norm_num)]; linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb2 _) (by positivity)
    _ ≤ S * F * (1 / 2) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    _ = S * F / 2 := by ring

/-- **Case 2, the closing**: `C(M, K+1) (3g)^{K+1} A₂ ≤ S F/2`. -/
theorem case_two_num {S F M g σ β Ch A₂ : ℝ} {K : ℕ} (hS : 0 < S) (hF : 0 < F) (hg : 0 < g) (hσ : 0 < σ) (hM : 0 < M)
    (hK : g * M * σ / 64 ≤ K + 1) (hβ : 3456 ≤ β) (hCh : Ch ≤ (3 * M / (K + 1)) ^ (K + 1))
    (hA₂ : A₂ ≤ S * F * (3 * σ / β) ^ (K + 1)) (hA0 : 0 ≤ A₂) :
    Ch * ((3 * g) ^ (K + 1) * A₂) ≤ S * F / 2 := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  have hβ0 : 0 < β := by linarith
  have h192 : 3 * M / (K + 1) ≤ 192 / (g * σ) := by
    rw [div_le_div_iff₀ hK0 (by positivity)]; nlinarith
  have hCh' : Ch ≤ (192 / (g * σ)) ^ (K + 1) := hCh.trans (pow_le_pow_left₀ (by positivity) h192 _)
  have hp : (0 : ℝ) ≤ (3 * g) ^ (K + 1) * A₂ := by positivity
  calc Ch * ((3 * g) ^ (K + 1) * A₂) ≤ (192 / (g * σ)) ^ (K + 1) * ((3 * g) ^ (K + 1) * (S * F * (3 * σ / β) ^ (K + 1))) :=
        mul_le_mul hCh' (mul_le_mul_of_nonneg_left hA₂ (by positivity)) hp (by positivity)
    _ = S * F * (192 / (g * σ) * (3 * g) * (3 * σ / β)) ^ (K + 1) := by
        rw [mul_pow (192 / (g * σ) * (3 * g)), mul_pow (192 / (g * σ))]; ring
    _ = S * F * (1728 / β) ^ (K + 1) := by
        have hbase : 192 / (g * σ) * (3 * g) * (3 * σ / β) = 1728 / β := by field_simp; ring
        rw [hbase]
    _ ≤ S * F * (1 / 2) ^ (K + 1) := by
        have hb2 : 1728 / β ≤ 1 / 2 := by rw [div_le_div_iff₀ hβ0 (by norm_num)]; linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb2 _) (by positivity)
    _ ≤ S * F * (1 / 2) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    _ = S * F / 2 := by ring

/-! ## 2. The step -/

/-- **Case 1** of the step: half of the primes of `P` have `|b p| ≤ ½`. -/
theorem case_one (hb : HeckeRec b) {x y F : ℝ} {P : Finset ℕ} (hx0 : 0 ≤ x) (hy0 : 0 < y) (hS : 0 < A b x)
    (hF0 : 0 < F) (hF1 : F ≤ 1) (haF : A b (x / y) = A b x * F) (hyF : bigB ^ 4 < y * F ^ 4) (hyB : bigB ^ 4 < y)
    (hPF : bigB < P.card * F) (hprime : ∀ p ∈ P, p.Prime)
    (hpy : ∀ p ∈ P, ((p ^ 2 : ℕ) : ℝ) ≤ y) (hpy' : ∀ p ∈ P, y / 1024 ≤ ((p ^ 2 : ℕ) : ℝ))
    (hmax : ∀ y' : ℝ, y + 1 ≤ y' → y' * A b (x / y') ^ 4 ≤ bigB ^ 4 * A b x ^ 4)
    (hcase : P.card ≤ 2 * (P.filter (fun p => ‖b p‖ ≤ 1 / 2)).card) : False := by
  have hB0 := bigB_pos
  have hBv : bigB = 2 ^ 32 := bigB_eq
  have hxy0 : 0 ≤ x / y := div_nonneg hx0 hy0.le
  set P₀ := P.filter (fun p => ‖b p‖ ≤ 1 / 2) with hP₀
  have hP₀mem : ∀ p ∈ P₀, p ∈ P ∧ ‖b p‖ ≤ 1 / 2 := fun p hp => mem_filter.1 hp
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = P₀.card := ⟨_, rfl⟩
  have hNF : bigB / 2 < N * F := by
    have h1 : (P.card : ℝ) ≤ 2 * N := by rw [hNdef]; exact_mod_cast hcase
    have h2 := mul_le_mul_of_nonneg_right h1 hF0.le
    linarith
  have hB32 : (32 : ℝ) ≤ bigB := by rw [hBv]; norm_num
  have hN0 : 0 < N := by
    by_contra h
    push Not at h
    have : N * F ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hF0.le
    linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊N * F / 16⌋₊ := ⟨_, rfl⟩
  have hK1 : (K : ℝ) ≤ N * F / 16 := by rw [hKdef]; exact Nat.floor_le (div_nonneg (mul_nonneg hN0.le hF0.le) (by norm_num))
  have hK2 : N * F / 16 < K + 1 := by rw [hKdef]; exact Nat.lt_floor_add_one _
  have hK3 : (K : ℝ) + 1 ≤ N * F / 8 := by linarith
  have hKN : (K : ℝ) ≤ N / 16 := by
    have : N * F ≤ N := mul_le_of_le_one_right hN0.le hF1
    linarith
  -- the `n` with few square divisors
  have hsmall := few_sq_divisors hb P₀ hy0 (fun p hp => ⟨hprime p (hP₀mem p hp).1, (hP₀mem p hp).2,
    hpy p (hP₀mem p hp).1⟩) K (x := x)
  obtain ⟨sSm, hsSm⟩ : ∃ t : ℝ, t = ∑ n ∈ (box (x / y)).filter (fun n => omegaSq P₀ n ≤ K), ‖b n‖ ^ 2 := ⟨_, rfl⟩
  rw [← hsSm, ← hNdef] at hsmall
  have hsSm0 : 0 ≤ sSm := by rw [hsSm]; exact sum_nonneg fun _ _ => by positivity
  have hsmall' : sSm ≤ A b x * F / 4 := by
    push_cast at hsmall
    have h0 : 15 * N / 16 ≤ N - K := by linarith
    have h1 : 9 / 16 * (15 * N / 16) * sSm ≤ (K + 1) * A b x :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (by norm_num)) hsSm0) hsmall
    have h2 : (K + 1) * A b x ≤ N * F / 8 * A b x := mul_le_mul_of_nonneg_right hK3 hS.le
    have h3 : N * (135 * sSm) ≤ N * (32 * (A b x * F)) := by linarith
    have h4 := le_of_mul_le_mul_left h3 hN0
    linarith
  -- the `n` with many square divisors
  have hc11 : ∀ p ∈ P₀, 3 * (2 + ‖b (p ^ 2)‖ ^ 2) ≤ 11 := by
    intro p hp
    have hbp := (hP₀mem p hp).2
    have hpr := hprime p (hP₀mem p hp).1
    have h1 : ‖b (p ^ 2)‖ ≤ 5 / 4 := by
      rw [sq_eq hb hpr]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_one]
      have := mul_le_mul hbp hbp (norm_nonneg _) (by norm_num)
      linarith
    have h2 : ‖b (p ^ 2)‖ ^ 2 ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hY0 : (0 : ℝ) < y / 1024 := by positivity
  have hlarge := many_sq_le hb P₀ hY0 (c := 11) (fun p hp => ⟨hprime p (hP₀mem p hp).1, hc11 p hp,
    hpy' p (hP₀mem p hp).1⟩) K hxy0
  have hy1024 : (2 : ℝ) ≤ y / 1024 := by
    rw [le_div_iff₀ (by norm_num)]
    rw [hBv] at hyB; norm_num at hyB; linarith
  have hy' : y + 1 ≤ y * (y / 1024) ^ (K + 1) := by
    have h1 : (2 : ℝ) ≤ (y / 1024) ^ (K + 1) := hy1024.trans (le_self_pow₀ (by linarith) (by omega))
    have h2 := mul_le_mul_of_nonneg_left h1 hy0.le
    have h3 : (1 : ℝ) ≤ y := by linarith
    linarith
  have hmax1 := hmax _ hy'
  rw [← div_div] at hmax1
  have hA₁ : A b (x / y / (y / 1024) ^ (K + 1)) ≤ A b x * F * (6 * F / bigB) ^ (K + 1) := by
    refine tail_le (K + 1) hS hF0.le hy0 hY0 (div_nonneg (by positivity) hB0.le) hyF ?_ hmax1
    have e : y / 1024 * (6 * F / bigB) ^ 4 = 1296 / 1024 * (y * F ^ 4) / bigB ^ 4 := by
      field_simp; ring
    rw [e, le_div_iff₀ (pow_pos hB0 4)]
    have : 0 ≤ y * F ^ 4 := by positivity
    linarith
  have hch := choose_le P₀.card (K + 1) (by omega)
  rw [← hNdef] at hch
  push_cast at hch
  have hl := case_one_num hS hF0 hN0 (K := K) (by linarith) (by rw [hBv]; norm_num) hch hA₁ (A_nonneg _)
  -- the contradiction
  have hsplit := sum_filter_add_sum_filter_not (box (x / y)) (fun n => omegaSq P₀ n ≤ K) (fun n => ‖b n‖ ^ 2)
  have hnot : ∑ n ∈ (box (x / y)).filter (fun n => ¬ omegaSq P₀ n ≤ K), ‖b n‖ ^ 2 =
      ∑ n ∈ (box (x / y)).filter (fun n => K < omegaSq P₀ n), ‖b n‖ ^ 2 := by
    congr 1; ext n; simp [not_le]
  have hA : A b (x / y) = sSm + ∑ n ∈ (box (x / y)).filter (fun n => K < omegaSq P₀ n), ‖b n‖ ^ 2 := by
    rw [A, ← hsplit, hnot, hsSm]
  have hfin : A b (x / y) ≤ A b x * F / 4 + A b x * F / 2 := by
    rw [hA]; push_cast at hlarge; linarith
  rw [haF] at hfin
  have : 0 < A b x * F := mul_pos hS hF0
  linarith

/-- **Case 2** of the step: half of the primes of `P` have `|b p| > ½`. -/
theorem case_two (hb : HeckeRec b) {x y z F : ℝ} {P : Finset ℕ} (hx0 : 0 ≤ x) (hy0 : 0 < y) (hS : 0 < A b x)
    (hF0 : 0 < F) (hF1 : F ≤ 1) (haF : A b (x / y) = A b x * F) (hyF : bigB ^ 4 < y * F ^ 4)
    (hz2 : z ^ 2 = y) (hzF : bigB ^ 2 < z * F ^ 2) (hz64 : 64 ≤ z)
    (hPF : bigB < P.card * F) (hprime : ∀ p ∈ P, p.Prime ∧ z / 32 < p ∧ (p : ℝ) ≤ z)
    (hpy : ∀ p ∈ P, ((p ^ 2 : ℕ) : ℝ) ≤ y) (hL31 : ∀ p ∈ P, ‖b (p ^ 2)‖ ^ 2 * F ≤ 9)
    (hmax : ∀ y' : ℝ, y + 1 ≤ y' → y' * A b (x / y') ^ 4 ≤ bigB ^ 4 * A b x ^ 4)
    (hcase : ¬ P.card ≤ 2 * (P.filter (fun p => ‖b p‖ ≤ 1 / 2)).card) : False := by
  have hB0 := bigB_pos
  have hBv : bigB = 2 ^ 32 := bigB_eq
  have hxy0 : 0 ≤ x / y := div_nonneg hx0 hy0.le
  have hz0 : 0 < z := by linarith
  set P₁ := P.filter (fun p => ¬ ‖b p‖ ≤ 1 / 2) with hP₁
  have hP₁c : (P.card : ℝ) ≤ 2 * P₁.card := by
    have e : (P.filter (fun p => ‖b p‖ ≤ 1 / 2)).card + P₁.card = P.card :=
      card_filter_add_card_filter_not (s := P) (fun p => ‖b p‖ ≤ 1 / 2)
    push Not at hcase
    have : P.card ≤ 2 * P₁.card := by omega
    exact_mod_cast this
  have hP₁mem : ∀ p ∈ P₁, p ∈ P ∧ 1 / 2 < ‖b p‖ := fun p hp => by
    have := mem_filter.1 hp; exact ⟨this.1, lt_of_not_ge this.2⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = √F := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.2 hF0
  have hσ2 : σ ^ 2 = F := by rw [hσdef]; exact Real.sq_sqrt hF0.le
  have hσ1 : σ ≤ 1 := by rw [hσdef]; exact (Real.sqrt_le_sqrt hF1).trans_eq Real.sqrt_one
  -- the dyadic classes
  let j : ℕ → ℕ := fun p => Nat.log 2 ⌊4 * ‖b p‖ ^ 2⌋₊
  have hjlow : ∀ p ∈ P₁, ((2 ^ j p : ℕ) : ℝ) ≤ 4 * ‖b p‖ ^ 2 := by
    intro p hp
    have hh := (hP₁mem p hp).2
    have h0 : (1 : ℝ) ≤ 4 * ‖b p‖ ^ 2 := by
      have := mul_lt_mul'' hh hh (by norm_num) (by norm_num)
      rw [sq]; linarith
    have h1 : 1 ≤ ⌊4 * ‖b p‖ ^ 2⌋₊ := Nat.le_floor (by exact_mod_cast h0)
    exact (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by linarith))
  have hjup : ∀ p ∈ P₁, 4 * ‖b p‖ ^ 2 < 2 * ((2 ^ j p : ℕ) : ℝ) := by
    intro p _
    have h1 : ⌊4 * ‖b p‖ ^ 2⌋₊ < 2 ^ (j p + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
    have h1' : ⌊4 * ‖b p‖ ^ 2⌋₊ + 1 ≤ 2 * 2 ^ (j p) := by
      have e : 2 ^ (j p + 1) = 2 * 2 ^ (j p) := by rw [Nat.pow_succ, mul_comm]
      omega
    have h2 : 4 * ‖b p‖ ^ 2 < ⌊4 * ‖b p‖ ^ 2⌋₊ + 1 := Nat.lt_floor_add_one _
    have h3 : ((⌊4 * ‖b p‖ ^ 2⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 * 2 ^ (j p) : ℕ) : ℝ) := by exact_mod_cast h1'
    push_cast at h3 ⊢
    linarith
  have hjσ : ∀ p ∈ P₁, ((2 ^ j p : ℕ) : ℝ) * σ ≤ 16 := by
    intro p hp
    have hpP := (hP₁mem p hp).1
    have hpr := (hprime p hpP).1
    have h1 : ‖b (p ^ 2)‖ * σ ≤ 3 := by
      have e : (‖b (p ^ 2)‖ * σ) ^ 2 = ‖b (p ^ 2)‖ ^ 2 * F := by rw [mul_pow, hσ2]
      have h2 : (‖b (p ^ 2)‖ * σ) ^ 2 ≤ 3 ^ 2 := by rw [e]; have := hL31 p hpP; linarith
      exact (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) hσ0.le) (by norm_num) (by norm_num)).1 h2
    have h3 : ‖b p‖ ^ 2 ≤ ‖b (p ^ 2)‖ + 1 := by
      have e : b p * b p = b (p ^ 2) + 1 := by rw [sq_eq hb hpr]; ring
      have : ‖b p * b p‖ ≤ ‖b (p ^ 2)‖ + ‖(1 : ℂ)‖ := by rw [e]; exact norm_add_le _ _
      rw [norm_mul, norm_one] at this
      rw [sq]; exact this
    have h4 := mul_le_mul_of_nonneg_right (hjlow p hp) hσ0.le
    have h5 := mul_le_mul_of_nonneg_right h3 hσ0.le
    have e2 : (‖b (p ^ 2)‖ + 1) * σ = ‖b (p ^ 2)‖ * σ + σ := by ring
    have e3 : 4 * ‖b p‖ ^ 2 * σ = 4 * (‖b p‖ ^ 2 * σ) := by ring
    rw [e2] at h5
    rw [e3] at h4
    linarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊16 / σ⌋₊ := ⟨_, rfl⟩
  have hjR : ∀ p ∈ P₁, j p ∈ range (R + 1) := by
    intro p hp
    rw [mem_range, Nat.lt_succ_iff, hRdef]
    refine Nat.le_floor ?_
    have h1 : ((j p : ℕ) : ℝ) < ((2 ^ j p : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 := hjσ p hp
    rw [le_div_iff₀ hσ0]
    have := mul_le_mul_of_nonneg_right h1.le hσ0.le
    linarith
  have hRσ : ((R : ℝ) + 1) * σ ≤ 17 := by
    have h1 : (R : ℝ) ≤ 16 / σ := by rw [hRdef]; exact Nat.floor_le (div_nonneg (by norm_num) hσ0.le)
    have h2 : (R : ℝ) * σ ≤ 16 := by rwa [le_div_iff₀ hσ0] at h1
    have e : ((R : ℝ) + 1) * σ = R * σ + σ := by ring
    rw [e]; linarith
  -- pigeonhole
  have hfib := card_eq_sum_card_fiberwise (f := j) (s := P₁) (t := range (R + 1)) (fun p hp => hjR p hp)
  have hR0 : (0 : ℝ) < R + 1 := by have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith
  have hex : ∃ i ∈ range (R + 1), (P₁.card : ℝ) / (R + 1) ≤ ((P₁.filter (fun p => j p = i)).card : ℝ) := by
    refine exists_le_of_sum_le ⟨0, mem_range.2 (Nat.succ_pos R)⟩ ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have : ((P₁.card : ℕ) : ℝ) = ∑ i ∈ range (R + 1), ((P₁.filter (fun p => j p = i)).card : ℝ) := by
      rw [hfib]; push_cast; rfl
    rw [← this]
    push_cast
    rw [mul_div_cancel₀ _ hR0.ne']
  obtain ⟨i, -, hi⟩ := hex
  set Pj := P₁.filter (fun p => j p = i) with hPj
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = Pj.card := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = ((2 ^ i : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMdef] at hi
  have hg1 : 1 ≤ g := by rw [hgdef]; exact_mod_cast Nat.one_le_two_pow
  have hPjmem : ∀ p ∈ Pj, p ∈ P₁ ∧ j p = i := fun p hp => mem_filter.1 hp
  have hM0' : 0 ≤ M := by rw [hMdef]; exact Nat.cast_nonneg _
  have hMσ : bigB / 34 < M * σ := by
    have h1 : (P₁.card : ℝ) ≤ M * (R + 1) := by rwa [div_le_iff₀ hR0] at hi
    have h2 := mul_le_mul_of_nonneg_right h1 hσ0.le
    have h3 : M * (R + 1) * σ ≤ M * 17 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRσ hM0'
    -- `B < |P| F = |P| σ² ≤ 2 |P₁| σ · σ ≤ 34 M σ`
    have h4 : (P.card : ℝ) * F ≤ 2 * ((P₁.card : ℝ) * σ) * σ := by
      have := mul_le_mul_of_nonneg_right hP₁c hF0.le
      rw [← hσ2] at this ⊢
      linarith
    have h5 : 2 * ((P₁.card : ℝ) * σ) * σ ≤ 2 * (M * 17) * σ := by
      have := mul_le_mul_of_nonneg_right (h2.trans h3) hσ0.le
      linarith
    have h6 : 2 * (M * 17) * σ = 34 * (M * σ) := by ring
    linarith
  have hB34 : (34 * 128 : ℝ) ≤ bigB := by rw [hBv]; norm_num
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    have : M * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hσ0.le
    linarith
  have hPjne : Pj.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < Pj.card := by rw [← hMdef]; exact hM0
    exact_mod_cast this
  obtain ⟨p₀, hp₀⟩ := hPjne
  have hgσ : g * σ ≤ 16 := by
    have := hjσ p₀ (hPjmem p₀ hp₀).1
    rw [(hPjmem p₀ hp₀).2, ← hgdef] at this
    exact this
  have hgMσ : 128 ≤ g * M * σ := by
    have h := mul_le_mul_of_nonneg_right hg1 (mul_nonneg hM0.le hσ0.le)
    have e : g * M * σ = g * (M * σ) := by ring
    rw [e]; linarith
  have hgσM : g * M * σ ≤ 16 * M := by
    have := mul_le_mul_of_nonneg_right hgσ hM0.le
    have e : g * M * σ = g * σ * M := by ring
    rw [e]; exact this
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊g * M * σ / 64⌋₊ := ⟨_, rfl⟩
  have hK1 : (K : ℝ) ≤ g * M * σ / 64 := by rw [hKdef]; exact Nat.floor_le (by linarith)
  have hK2 : g * M * σ / 64 < K + 1 := by rw [hKdef]; exact Nat.lt_floor_add_one _
  have hK3 : (K : ℝ) + 2 ≤ g * M * σ / 32 := by linarith
  have hKM : (K : ℝ) ≤ M / 4 := by linarith
  have hM8 : 8 ≤ M := by linarith
  have hkP : K + 1 ≤ Pj.card := by
    have : (K : ℝ) + 1 ≤ Pj.card := by rw [← hMdef]; linarith
    exact_mod_cast this
  have hcls : ∀ p ∈ Pj, g / 4 ≤ ‖b p‖ ^ 2 ∧ ‖b p‖ ^ 2 < g / 2 := by
    intro p hp
    have h1 := hjlow p (hPjmem p hp).1
    have h2 := hjup p (hPjmem p hp).1
    rw [(hPjmem p hp).2, ← hgdef] at h1 h2
    constructor <;> linarith
  have hPjP : ∀ p ∈ Pj, p ∈ P := fun p hp => (hP₁mem p (hPjmem p hp).1).1
  -- the `n` with few prime divisors
  have hsmall := few_divisors hb Pj hy0 (c := g / 4) (by linarith)
    (fun p hp => ⟨(hprime p (hPjP p hp)).1, (hcls p hp).1, hpy p (hPjP p hp)⟩) K hkP (x := x)
  obtain ⟨sSm, hsSm⟩ : ∃ t : ℝ, t = ∑ n ∈ (box (x / y)).filter (fun n => omegaP Pj n ≤ K), ‖b n‖ ^ 2 := ⟨_, rfl⟩
  rw [← hsSm, ← hMdef] at hsmall
  have hsSm0 : 0 ≤ sSm := by rw [hsSm]; exact sum_nonneg fun _ _ => by positivity
  have hsmall' : sSm ≤ A b x * F / 24 := by
    push_cast at hsmall
    have hd : 3 * M / 4 ≤ M - K := by linarith
    have hMK : 3 * M ^ 2 / 8 ≤ (M - K) * (M - K - 1) := by
      have h1 := mul_nonneg (sub_nonneg.2 hd) (by linarith : (0 : ℝ) ≤ (M - K) + 3 * M / 4 - 1)
      have h2 : 0 ≤ M * (M - 4) := mul_nonneg hM0.le (by linarith)
      have e : (M - K) * (M - K - 1) - 3 * M ^ 2 / 8 =
          (M - K - 3 * M / 4) * ((M - K) + 3 * M / 4 - 1) + 3 / 16 * (M * (M - 4)) := by ring
      linarith
    have hg4 : 0 ≤ (g / 4) ^ 2 := sq_nonneg _
    have h1 : (g / 4) ^ 2 * (3 * M ^ 2 / 8) * sSm ≤ (K + 2) ^ 2 * A b x :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMK hg4) hsSm0) hsmall
    have h2 : ((K : ℝ) + 2) ^ 2 ≤ (g * M * σ / 32) ^ 2 :=
      pow_le_pow_left₀ (by have := (Nat.cast_nonneg K : (0 : ℝ) ≤ K); linarith) hK3 2
    have h3 : (g / 4) ^ 2 * (3 * M ^ 2 / 8) * sSm ≤ (g * M * σ / 32) ^ 2 * A b x :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hS.le)
    have e : (g * M * σ / 32) ^ 2 * A b x = (g * M) ^ 2 * (A b x * F / 1024) := by rw [← hσ2]; ring
    have e2 : (g / 4) ^ 2 * (3 * M ^ 2 / 8) * sSm = (g * M) ^ 2 * (3 * sSm / 128) := by ring
    rw [e, e2] at h3
    have h4 := le_of_mul_le_mul_left h3 (pow_pos (mul_pos (by linarith) hM0) 2)
    linarith
  -- the `n` with many prime divisors
  have hY0 : (0 : ℝ) < z / 32 := by linarith
  have hlarge := many_le hb Pj hY0 (c := 3 * g) (fun p hp => ⟨(hprime p (hPjP p hp)).1,
    by have := (hcls p hp).2; linarith, (hprime p (hPjP p hp)).2.1.le⟩) K hxy0
  have hz2' : (2 : ℝ) ≤ z / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hy' : y + 1 ≤ y * (z / 32) ^ (K + 1) := by
    have h1 : (2 : ℝ) ≤ (z / 32) ^ (K + 1) := hz2'.trans (le_self_pow₀ (by linarith) (by omega))
    have h2 := mul_le_mul_of_nonneg_left h1 hy0.le
    have h3 : (1 : ℝ) ≤ y := by
      have h4 := mul_le_mul hz64 hz64 (by norm_num) hz0.le
      rw [← hz2, sq]; linarith
    linarith
  have hmax2 := hmax _ hy'
  rw [← div_div] at hmax2
  have hsB : bigB = sB ^ 2 := rfl
  have hsB0 := sB_pos
  have hA₂ : A b (x / y / (z / 32) ^ (K + 1)) ≤ A b x * F * (3 * σ / sB) ^ (K + 1) := by
    refine tail_le (K + 1) hS hF0.le hy0 hY0 (div_nonneg (by linarith) hsB0.le) hyF ?_ hmax2
    have e : z / 32 * (3 * σ / sB) ^ 4 = 81 / 32 * (z * F ^ 2) / bigB ^ 2 := by
      rw [hsB, div_pow, mul_pow]
      have hσ4 : σ ^ 4 = F ^ 2 := by rw [← hσ2]; ring
      rw [hσ4]
      field_simp
      ring
    rw [e, le_div_iff₀ (pow_pos hB0 2)]
    have : 0 ≤ z * F ^ 2 := by positivity
    linarith
  have hch := choose_le Pj.card (K + 1) (by omega)
  rw [← hMdef] at hch
  push_cast at hch
  have hl := case_two_num hS hF0 (by linarith : 0 < g) hσ0 hM0 (K := K) (by linarith)
    (by unfold sB; norm_num) hch hA₂ (A_nonneg _)
  -- the contradiction
  have hsplit := sum_filter_add_sum_filter_not (box (x / y)) (fun n => omegaP Pj n ≤ K) (fun n => ‖b n‖ ^ 2)
  have hnot : ∑ n ∈ (box (x / y)).filter (fun n => ¬ omegaP Pj n ≤ K), ‖b n‖ ^ 2 =
      ∑ n ∈ (box (x / y)).filter (fun n => K < omegaP Pj n), ‖b n‖ ^ 2 := by
    congr 1; ext n; simp [not_le]
  have hA : A b (x / y) = sSm + ∑ n ∈ (box (x / y)).filter (fun n => K < omegaP Pj n), ‖b n‖ ^ 2 := by
    rw [A, ← hsplit, hnot, hsSm]
  have hfin : A b (x / y) ≤ A b x * F / 24 + A b x * F / 2 := by
    rw [hA]; push_cast at hlarge; linarith
  rw [haF] at hfin
  have : 0 < A b x * F := mul_pos hS hF0
  linarith

/-- **The maximal step.** If `F(y) = A(x/y)/A(x)` has `y F(y)⁴ > B⁴`, then some `y' ≥ y + 1` has `y' F(y')⁴ > B⁴`. -/
theorem key_step (hb : HeckeRec b) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hF : bigB ^ 4 * A b x ^ 4 < y * A b (x / y) ^ 4)
    (hmax : ∀ y' : ℝ, y + 1 ≤ y' → y' * A b (x / y') ^ 4 ≤ bigB ^ 4 * A b x ^ 4) : False := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 < y := by linarith
  have hS1 : 1 ≤ A b x := one_le_A hb hx
  have hS : 0 < A b x := by linarith
  have haS : A b (x / y) ≤ A b x := A_mono (div_le_self hx0 hy)
  have ha0 : 0 ≤ A b (x / y) := A_nonneg _
  have hB0 := bigB_pos
  have ha : 0 < A b (x / y) := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hF
      have : 0 ≤ bigB ^ 4 * A b x ^ 4 := by positivity
      simp at hF
      linarith
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = A b (x / y) / A b x := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hFdef]; exact div_pos ha hS
  have hF1 : F ≤ 1 := by rw [hFdef]; exact (div_le_one hS).2 haS
  have haF : A b (x / y) = A b x * F := by rw [hFdef]; field_simp
  have hyF : bigB ^ 4 < y * F ^ 4 := by
    rw [haF, mul_pow] at hF
    have : A b x ^ 4 * bigB ^ 4 < A b x ^ 4 * (y * F ^ 4) := by linarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hF4 : F ^ 4 ≤ 1 := pow_le_one₀ hF0.le hF1
  have hyB : bigB ^ 4 < y := by
    have := mul_le_mul_of_nonneg_left hF4 hy0.le
    linarith
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = √y := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hzdef]; exact Real.sqrt_nonneg _
  have hz2 : z ^ 2 = y := by rw [hzdef]; exact Real.sq_sqrt hy0.le
  have hzF : bigB ^ 2 < z * F ^ 2 := by
    have h1 : (bigB ^ 2) ^ 2 < (z * F ^ 2) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul, hz2]; exact hyF
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hz0 (sq_nonneg _)) h1
  have hF2 : F ^ 2 ≤ 1 := pow_le_one₀ hF0.le hF1
  have hzB : bigB ^ 2 < z := by
    have := mul_le_mul_of_nonneg_left hF2 hz0
    linarith
  have hBv : bigB = 2 ^ 32 := bigB_eq
  have hz60 : 2 ^ 60 ≤ z := by rw [hBv] at hzB; norm_num at hzB ⊢; linarith
  have hz64 : (64 : ℝ) ≤ z := by linarith
  -- the primes
  obtain ⟨P, hPdef⟩ : ∃ P : Finset ℕ, P = primesIoc ⌊z / 32⌋₊ ⌊z⌋₊ := ⟨_, rfl⟩
  have hPz : z ≤ (P.card : ℝ) ^ 2 := by rw [hPdef]; exact many_primes hz60
  have hPF : bigB < P.card * F := by
    have h1 : bigB ^ 2 < (P.card * F) ^ 2 := by
      rw [mul_pow]
      calc bigB ^ 2 < z * F ^ 2 := hzF
        _ ≤ (P.card : ℝ) ^ 2 * F ^ 2 := mul_le_mul_of_nonneg_right hPz (sq_nonneg F)
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Nat.cast_nonneg _) hF0.le) h1
  have hprime : ∀ p ∈ P, p.Prime ∧ z / 32 < p ∧ (p : ℝ) ≤ z := by
    intro p hp
    rw [hPdef] at hp
    obtain ⟨h1, h2, h3⟩ := mem_primesIoc.1 hp
    refine ⟨h3, (Nat.floor_lt (div_nonneg hz0 (by norm_num))).1 h1, ?_⟩
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le hz0)
  have hpy : ∀ p ∈ P, ((p ^ 2 : ℕ) : ℝ) ≤ y := by
    intro p hp
    obtain ⟨-, -, h⟩ := hprime p hp
    push_cast
    rw [← hz2]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  have hpy' : ∀ p ∈ P, y / 1024 ≤ ((p ^ 2 : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨-, h, -⟩ := hprime p hp
    push_cast
    rw [← hz2]
    have h1 : (z / 32) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg hz0 (by norm_num)) h.le 2
    have e : (z / 32) ^ 2 = z ^ 2 / 1024 := by ring
    linarith
  have hL31 : ∀ p ∈ P, ‖b (p ^ 2)‖ ^ 2 * F ≤ 9 := by
    intro p hp
    have hpr := (hprime p hp).1
    have h1 := sq_A_le hb hx0 hpr
    have h2 : A b (x / y) ≤ A b (x / (p ^ 2 : ℕ)) :=
      A_mono (div_le_div_of_nonneg_left hx0 (by exact_mod_cast pow_pos hpr.pos 2) (hpy p hp))
    have h3 : ‖b (p ^ 2)‖ ^ 2 * A b (x / y) ≤ 9 * A b x :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans h1
    rw [haF] at h3
    have : A b x * (‖b (p ^ 2)‖ ^ 2 * F) ≤ A b x * 9 := by linarith
    exact le_of_mul_le_mul_left this hS
  by_cases hcase : P.card ≤ 2 * (P.filter (fun p => ‖b p‖ ≤ 1 / 2)).card
  · exact case_one hb hx0 hy0 hS hF0 hF1 haF hyF hyB hPF (fun p hp => (hprime p hp).1) hpy hpy' hmax hcase
  · exact case_two hb hx0 hy0 hS hF0 hF1 haF hyF hz2 hzF hz64 hPF hprime hpy hL31 hmax hcase

/-! ## 3. The theorem -/

/-- **Soundararajan's arithmetic theorem**, in fourth powers: for `b` with Hecke's recursion, every `x` and every `y ≥ 1`,
`y (∑_{n ≤ x/y} |b n|²)⁴ ≤ B⁴ (∑_{n ≤ x} |b n|²)⁴`, `B = 2³²`. -/
theorem mass_ratio (hb : HeckeRec b) (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    y * A b (x / y) ^ 4 ≤ bigB ^ 4 * A b x ^ 4 := by
  have hB := bigB_pos
  rcases lt_or_ge x 1 with hx | hx
  · have hxy : x / y < 1 := by
      rcases lt_or_ge x 0 with h0 | h0
      · exact lt_of_lt_of_le (div_neg_of_neg_of_pos h0 (by linarith)) zero_le_one
      · exact lt_of_le_of_lt (div_le_self h0 hy) hx
    rw [A_eq_zero hxy]
    have : 0 ≤ bigB ^ 4 * A b x ^ 4 := by have := A_nonneg (b := b) x; positivity
    simpa using this
  by_contra hcon
  push Not at hcon
  set E : Set ℝ := {y' | 1 ≤ y' ∧ bigB ^ 4 * A b x ^ 4 < y' * A b (x / y') ^ 4} with hE
  have hyE : y ∈ E := ⟨hy, hcon⟩
  have hbdd : BddAbove E := by
    refine ⟨x, fun y' hy' => ?_⟩
    by_contra h
    push Not at h
    have hxy : x / y' < 1 := by rw [div_lt_one (by linarith)]; exact h
    have := hy'.2
    rw [A_eq_zero hxy] at this
    have : 0 ≤ bigB ^ 4 * A b x ^ 4 := by have := A_nonneg (b := b) x; positivity
    simp at *
    linarith
  obtain ⟨y₀, hy₀E, hy₀⟩ := exists_lt_of_lt_csSup ⟨y, hyE⟩ (by linarith : sSup E - 1 < sSup E)
  refine key_step hb hx hy₀E.1 hy₀E.2 fun y' hy' => ?_
  by_contra h
  push Not at h
  have hmem : y' ∈ E := ⟨by linarith [hy₀E.1], h⟩
  have := le_csSup hbdd hmem
  linarith

/-- **Soundararajan's arithmetic theorem**: `∑_{n ≤ x/y} |b n|² ≤ 2³² y^{−1/4} ∑_{n ≤ x} |b n|²` for `y ≥ 1`. -/
theorem arith_bound (hb : HeckeRec b) (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    A b (x / y) ≤ 2 ^ 32 * y ^ (-(1 / 4 : ℝ)) * A b x := by
  have h := mass_ratio hb x hy
  have hy0 : 0 < y := by linarith
  set r := y ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hy0 _
  have hr4 : r ^ 4 = y := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have h1 : (r * A b (x / y)) ^ 4 ≤ (bigB * A b x) ^ 4 := by
    rw [mul_pow, mul_pow, hr4]; exact h
  have h2 : r * A b (x / y) ≤ bigB * A b x :=
    (pow_le_pow_iff_left₀ (by have := A_nonneg (b := b) (x / y); positivity)
      (by have := A_nonneg (b := b) x; have := bigB_pos; positivity) (by norm_num)).1 h1
  rw [Real.rpow_neg hy0.le, ← hr, ← bigB_eq]
  rw [mul_comm r, ← le_div_iff₀ hr0] at h2
  calc A b (x / y) ≤ bigB * A b x / r := h2
    _ = bigB * r⁻¹ * A b x := by field_simp

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.tail_le
#print axioms RH.GravityLaw.NoEscapeProof.case_one
#print axioms RH.GravityLaw.NoEscapeProof.case_two
#print axioms RH.GravityLaw.NoEscapeProof.key_step
#print axioms RH.GravityLaw.NoEscapeProof.mass_ratio
#print axioms RH.GravityLaw.NoEscapeProof.arith_bound
