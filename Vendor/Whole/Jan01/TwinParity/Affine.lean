import Vendor.Whole.Jan01.TwinParity.Defs

/-!
# Each truncated piece is one of OpenAI's affine Liouville sums

If `d` or `e` is even, or `gcd(d, e) > 1`, no `k` has `d² ∣ 2k − 1` and `e² ∣ 2k + 1` (both odd, and coprime). Otherwise those `k`
form one class `k ≡ r mod M`, `M = d²e²`, `1 ≤ r ≤ M` (CRT, `2` a unit mod `M`). For `k = Mn + r`, `n ≥ 1`:
`2k − 1 = d² (2e² n + (2r − 1)/d²)`, `2k + 1 = e² (2d² n + (2r + 1)/e²)`, and `λ(d²) = λ(e²) = 1`. So `S(d, e, K)` is one term plus
`affineSum liouville liouville (2e²) (2d²) ((2r−1)/d²) ((2r+1)/e²) N`, `N ≤ K/M`; the forms are nonproportional, since
`2e² · (2r + 1)/e² = 2(2r + 1) ≠ 2(2r − 1) = 2d² · (2r − 1)/d²`. OpenAI's saving `C X/(log X)^c` is `o(X)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinParity

open Filter

/-- `|λ(n)| ≤ 1`. -/
lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    simp

/-- `λ(d² x) = λ(x)` for `d ≠ 0`: `λ(d²) = λ(d)² = 1`. -/
lemma liouville_sq_mul (d x : ℕ) (hd : d ≠ 0) :
    ArithmeticFunction.liouville (d ^ 2 * x) = ArithmeticFunction.liouville x := by
  rw [ArithmeticFunction.liouville_apply_mul, pow_two, ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hd, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Splitting off the term `n = 0`. -/
lemma sum_range_succ_eq_zero_add_Icc (a : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), a i = a 0 + ∑ i ∈ Finset.Icc 1 N, a i := by
  have h : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h, Finset.sum_insert (by simp)]

/-- The analytic step: a sequence bounded by `B + |A(N_K)|` with `N_K ≤ K`, where `A(N) = o(N)` and `|A(N)| ≤ N`,
is `o(K)`. -/
lemma tendsto_div_of_saving (S A : ℕ → ℝ) (Nf : ℕ → ℕ) (r : ℕ) (B : ℝ)
    (hNf : ∀ K, Nf K ≤ K) (hS : ∀ K, r ≤ K → |S K| ≤ B + |A (Nf K)|)
    (hA : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, |A N| ≤ ε * N) (hAtriv : ∀ N, |A N| ≤ N) :
    Tendsto (fun K : ℕ => S K / K) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hA (ε / 2) (by positivity)
  have hAall : ∀ N, |A N| ≤ ε / 2 * N + N₀ := by
    intro N
    rcases le_or_gt N₀ N with hN | hN
    · have h1 := hN₀ N hN
      have h2 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      linarith
    · have h1 := hAtriv N
      have h2 : (N : ℝ) ≤ N₀ := by exact_mod_cast hN.le
      have h3 : 0 ≤ ε / 2 * (N : ℝ) := by positivity
      linarith
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * (B + N₀) / ε)
  refine ⟨max r K₁ + 1, fun K hK => ?_⟩
  have hm1 := le_max_left r K₁
  have hm2 := le_max_right r K₁
  have hrK : r ≤ K := by omega
  have hK₁K : (K₁ : ℝ) < K := by exact_mod_cast (by omega : K₁ < K)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ hKpos]
  have h1 := hS K hrK
  have h2 := hAall (Nf K)
  have h3 : ((Nf K : ℕ) : ℝ) ≤ K := by exact_mod_cast hNf K
  have h4 : 2 * (B + N₀) < K * ε := (div_lt_iff₀ hε).1 (hK₁.trans hK₁K)
  have h5 : ε / 2 * (Nf K : ℝ) ≤ ε / 2 * K := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- **Each piece is `o(K)`, by two-point Chowla.** -/
theorem S_div_tendsto_zero (h : OAI.TwoPointCorrelations.LiouvilleLogSaving) (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Tendsto (fun K : ℕ => S d e K / K) atTop (nhds 0) := by
  -- (i) no `k ≥ 1` in the filter: `S = 0` identically.
  by_cases hex : ∃ r, 1 ≤ r ∧ (d ^ 2 ∣ 2 * r - 1 ∧ e ^ 2 ∣ 2 * r + 1)
  swap
  · have h0 : ∀ K, S d e K = 0 := by
      intro K
      unfold S
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact absurd ⟨k, hk.1.1, hk.2⟩ hex
    simp only [h0, zero_div]
    exact tendsto_const_nhds
  -- (ii) the least such `r`; the filter is the class `k ≡ r mod d²e²`, `k ≥ r`.
  obtain ⟨r, ⟨hr1, hrd, hre⟩, hmin⟩ : ∃ r, (1 ≤ r ∧ (d ^ 2 ∣ 2 * r - 1 ∧ e ^ 2 ∣ 2 * r + 1)) ∧
      ∀ k, k < r → ¬ (1 ≤ k ∧ (d ^ 2 ∣ 2 * k - 1 ∧ e ^ 2 ∣ 2 * k + 1)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hd0 : d ≠ 0 := by omega
  have he0 : e ≠ 0 := by omega
  have hMpos : 0 < d ^ 2 * e ^ 2 := by positivity
  have hodd1 : Nat.Coprime 2 (2 * r - 1) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have hodd2 : Nat.Coprime 2 (2 * r + 1) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have hd2 : Nat.Coprime 2 (d ^ 2) := Nat.Coprime.coprime_dvd_right hrd hodd1
  have he2 : Nat.Coprime 2 (e ^ 2) := Nat.Coprime.coprime_dvd_right hre hodd2
  have hde : Nat.Coprime (d ^ 2) (e ^ 2) := by
    have hg1 : Nat.gcd (d ^ 2) (e ^ 2) ∣ 2 * r - 1 := (Nat.gcd_dvd_left _ _).trans hrd
    have hg2 : Nat.gcd (d ^ 2) (e ^ 2) ∣ 2 * r + 1 := (Nat.gcd_dvd_right _ _).trans hre
    have hg3 : Nat.gcd (d ^ 2) (e ^ 2) ∣ 2 := by
      have := Nat.dvd_sub hg2 hg1
      rwa [show 2 * r + 1 - (2 * r - 1) = 2 by omega] at this
    exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hg1 hodd1.symm) hg3
  have hchar : ∀ k, (1 ≤ k ∧ (d ^ 2 ∣ 2 * k - 1 ∧ e ^ 2 ∣ 2 * k + 1)) ↔
      (r ≤ k ∧ d ^ 2 * e ^ 2 ∣ k - r) := by
    intro k
    constructor
    · rintro ⟨hk1, hkd, hke⟩
      have hrk : r ≤ k := by
        by_contra hlt
        exact hmin k (by omega) ⟨hk1, hkd, hke⟩
      refine ⟨hrk, ?_⟩
      have h1 : d ^ 2 ∣ 2 * (k - r) := by
        have := Nat.dvd_sub hkd hrd
        rwa [show 2 * k - 1 - (2 * r - 1) = 2 * (k - r) by omega] at this
      have h2 : e ^ 2 ∣ 2 * (k - r) := by
        have := Nat.dvd_sub hke hre
        rwa [show 2 * k + 1 - (2 * r + 1) = 2 * (k - r) by omega] at this
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hde (hd2.symm.dvd_of_dvd_mul_left h1)
        (he2.symm.dvd_of_dvd_mul_left h2)
    · rintro ⟨hrk, m, hm⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [show 2 * k - 1 = (2 * r - 1) + 2 * (k - r) by omega, hm]
        exact dvd_add hrd (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_mul_right _ _) _) _)
      · rw [show 2 * k + 1 = (2 * r + 1) + 2 * (k - r) by omega, hm]
        exact dvd_add hre (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_mul_left _ _) _) _)
  have himage : ∀ K, r ≤ K →
      (Finset.Icc 1 K).filter (fun k => d ^ 2 ∣ 2 * k - 1 ∧ e ^ 2 ∣ 2 * k + 1) =
        (Finset.range ((K - r) / (d ^ 2 * e ^ 2) + 1)).image (fun n => d ^ 2 * e ^ 2 * n + r) := by
    intro K hK
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hk1, hkK⟩, hP⟩
      obtain ⟨hrk, m, hm⟩ := (hchar k).1 ⟨hk1, hP⟩
      refine ⟨m, ?_, by omega⟩
      have hle : d ^ 2 * e ^ 2 * m ≤ K - r := by omega
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hMpos, mul_comm]
      exact hle
    · rintro ⟨n, hn, rfl⟩
      have hle : d ^ 2 * e ^ 2 * n ≤ K - r :=
        le_trans (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 hn)) (Nat.mul_div_le _ _)
      obtain ⟨h1, h2⟩ := (hchar (d ^ 2 * e ^ 2 * n + r)).2 ⟨by omega, by simp⟩
      exact ⟨⟨h1, by omega⟩, h2⟩
  -- the two linear forms
  obtain ⟨b₁, hb₁⟩ := id hrd
  obtain ⟨b₂, hb₂⟩ := id hre
  have hg1 : ∀ n, ArithmeticFunction.liouville (2 * (d ^ 2 * e ^ 2 * n + r) - 1) =
      ArithmeticFunction.liouville (2 * e ^ 2 * n + b₁) := by
    intro n
    have key : 2 * (d ^ 2 * e ^ 2 * n + r) - 1 = d ^ 2 * (2 * e ^ 2 * n + b₁) := by
      have : d ^ 2 * (2 * e ^ 2 * n + b₁) = 2 * (d ^ 2 * e ^ 2 * n) + d ^ 2 * b₁ := by ring
      rw [this, ← hb₁]
      omega
    rw [key, liouville_sq_mul d _ hd0]
  have hg2 : ∀ n, ArithmeticFunction.liouville (2 * (d ^ 2 * e ^ 2 * n + r) + 1) =
      ArithmeticFunction.liouville (2 * d ^ 2 * n + b₂) := by
    intro n
    have key : 2 * (d ^ 2 * e ^ 2 * n + r) + 1 = e ^ 2 * (2 * d ^ 2 * n + b₂) := by
      have : e ^ 2 * (2 * d ^ 2 * n + b₂) = 2 * (d ^ 2 * e ^ 2 * n) + e ^ 2 * b₂ := by ring
      rw [this, ← hb₂]
      omega
    rw [key, liouville_sq_mul e _ he0]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun n => (ArithmeticFunction.liouville (2 * e ^ 2 * n + b₁) : ℝ) *
      (ArithmeticFunction.liouville (2 * d ^ 2 * n + b₂) : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun N => ∑ n ∈ Finset.Icc 1 N, a n := ⟨_, rfl⟩
  have ha1 : ∀ n, |a n| ≤ 1 := by
    intro n
    rw [ha, abs_mul]
    exact mul_le_one₀ (abs_liouville_le_one _) (abs_nonneg _) (abs_liouville_le_one _)
  have hsum : ∀ K, r ≤ K → S d e K = a 0 + A ((K - r) / (d ^ 2 * e ^ 2)) := by
    intro K hK
    unfold S
    rw [himage K hK, Finset.sum_image]
    · rw [hA]
      simp only
      rw [← sum_range_succ_eq_zero_add_Icc]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hg1, hg2, ha]
    · intro x _ y _ hxy
      simp only at hxy
      exact Nat.eq_of_mul_eq_mul_left hMpos (Nat.add_right_cancel hxy)
  -- OpenAI's saving for the pair `(2e² n + b₁, 2d² n + b₂)`
  obtain ⟨c, hc, hall⟩ := h
  have hnp : 2 * e ^ 2 * b₂ ≠ 2 * d ^ 2 * b₁ := by
    rw [mul_assoc, mul_assoc, ← hb₁, ← hb₂]
    omega
  obtain ⟨C, hC, hbound⟩ := hall (2 * e ^ 2) (2 * d ^ 2) b₁ b₂ (by positivity) (by positivity) hnp
  have haff : ∀ N, OAI.TwoPointCorrelations.affineSum OAI.TwoPointCorrelations.liouville
      OAI.TwoPointCorrelations.liouville (2 * e ^ 2) (2 * d ^ 2) b₁ b₂ N = ((A N : ℝ) : ℂ) := by
    intro N
    simp only [OAI.TwoPointCorrelations.affineSum, OAI.TwoPointCorrelations.liouville, hA, ha]
    push_cast
    rfl
  have hAsav : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, |A N| ≤ ε * N := by
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => C / (Real.log N) ^ c) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
    refine ⟨max N₀ 3, fun N hN => ?_⟩
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (le_of_max_le_right hN)
    have hb := hbound N hN3
    rw [Nat.floor_natCast, haff, Complex.norm_real, Real.norm_eq_abs] at hb
    calc |A N| ≤ C * N / Real.rpow (Real.log N) c := hb
      _ = C / (Real.log N) ^ c * N := by rw [Real.rpow_eq_pow]; ring
      _ ≤ ε * N := mul_le_mul_of_nonneg_right (hN₀ N (le_of_max_le_left hN)).le (Nat.cast_nonneg _)
  have hAtriv : ∀ N, |A N| ≤ N := by
    intro N
    rw [hA]
    calc |∑ n ∈ Finset.Icc 1 N, a n| ≤ ∑ n ∈ Finset.Icc 1 N, |a n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => ha1 n
      _ = N := by simp
  refine tendsto_div_of_saving (S d e) A (fun K => (K - r) / (d ^ 2 * e ^ 2)) r 1
    (fun K => le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) (fun K hK => ?_) hAsav hAtriv
  rw [hsum K hK]
  have := ha1 0
  have := abs_add_le (a 0) (A ((K - r) / (d ^ 2 * e ^ 2)))
  linarith

#print axioms S_div_tendsto_zero

end RH.TwinParity
