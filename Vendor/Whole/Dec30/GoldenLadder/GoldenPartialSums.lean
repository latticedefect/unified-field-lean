import Vendor.Whole.Dec30.GoldenLadder.ZetaKTwo

/-!
# `Σ_{N𝔫 ≤ X} σ(𝔫) ~ (2π⁴ log φ/375) X²`: the golden divisor sums summed over the ideals of norm at most `X`

**What the tree had**, used here by name: the coefficients `Σ_{N𝔫 = m} σ(𝔫) = Σ_{d ∣ m} d c(d) c(m/d)` (`zcoef`, `zcoef_eq`), the
divisor sum `sigD` and the icosians over each ideal (`count_gen`, `gen`, `GoldenZetaIdeals.lean`); `ζ_K(2) = 2π⁴/(75√5)`
(`dedekindZeta_two`, `ZetaKTwo.lean`); the class number formula residue `2 log φ/√5` (`RH.GoldenResidue.residue`); the summability
of `Σ c(n) n^{−s}` (`c_summable`). From Mathlib: the count of ideals of norm `≤ x`, `#{𝔫 : N𝔫 ≤ x}/x → ` the residue
(`Ideal.tendsto_norm_le_div_atTop₀`, read in the same way as Mathlib's own class number formula and `.lake/alpoge_dl`'s `M24093`);
Cesàro means (`Filter.Tendsto.cesaro`); Tannery's theorem (`tendsto_tsum_of_dominated_convergence`); `⌊x⌋/x → 1`.

No Tauberian theorem is needed: the series is the convolution `(n c) ⋆ c`, so its partial sums are `Σ_{k ≤ N} c(k) F(N/k)` with
`F(Y) = Σ_{d ≤ Y} d c(d)`, and `F(Y) ~ (R/2) Y²` follows from `#{N𝔫 ≤ Y} ~ R Y` by partial summation.

* `cSum`, **`tendsto_cSum`**: `#{𝔫 ≠ 0 : N𝔫 ≤ n}/n → 2 log φ/√5`.
* `fSum`, `abel_sum`, `cesaro_half`, **`tendsto_fSum`**: `Σ_{d ≤ n} d c(d) / n² → log φ/√5`.
* `sum_divisorsAntidiagonal_Icc`, `partial_eq`: `Σ_{m ≤ N} Σ_{N𝔫 = m} σ(𝔫) = Σ_{k ≤ N} c(k) F(⌊N/k⌋)`.
* **`tendsto_zcoef_partial`**: `Σ_{m ≤ N} Σ_{N𝔫 = m} σ(𝔫) / N² → 2π⁴ log φ/375`, by Tannery with the dominating series
  `Σ c(k)/k² = ζ_K(2)`.
* **`tendsto_sigma_partial`**: **`Σ_{𝔫 ≠ 0, N𝔫 ≤ X} σ(𝔫) / X² → 2π⁴ log φ/375`** as the real `X → ∞` (`idealsLe`, `mem_idealsLe`).
* **`tendsto_icosian_partial`**: `Σ_{N𝔫 ≤ X} #T(ν_𝔫) / X² → 16π⁴ log φ/25`.

**What it teaches.** Half the residue of the series at `s = 2`, `ζ_K(2) · log φ/√5`, is the density: the golden divisor sums grow
like `X²` with the pentagon's `L(2, χ₅)`, `ζ(2)` and the regulator `log φ` as the constant. The constant comes out of the ideal
count `R X` at the small ideals, weighted by `ζ_K(2)`, the sum of `1/N𝔨²` over the cofactors.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open NumberField Real Filter
open scoped Topology

local notation "Kg" => RH.GoldenResidue.K
local notation "cK" => RH.GoldenResidue.c

/-! ### The ideal count -/

/-- `C(n) = #{𝔫 : 1 ≤ N𝔫 ≤ n}`. -/
def cSum (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, cK k

/-- **`#{𝔫 ≠ 0 : N𝔫 ≤ n}/n → 2 log φ/√5`**, from Mathlib's ideal count and the tree's residue. -/
theorem tendsto_cSum :
    Tendsto (fun n : ℕ => (cSum n : ℝ) / n) atTop (𝓝 (2 * Real.log goldenRatio / √5)) := by
  rw [← RH.GoldenResidue.residue]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ Kg).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, cSum, RH.GoldenResidue.c]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 Kg) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-! ### Partial summation -/

/-- `F(n) = Σ_{1 ≤ d ≤ n} d c(d)`. -/
def fSum (n : ℕ) : ℕ := ∑ d ∈ Finset.Icc 1 n, d * cK d

/-- `F(n) + Σ_{j < n} C(j) = n C(n)`. -/
theorem abel_sum (n : ℕ) : fSum n + ∑ j ∈ Finset.range n, cSum j = n * cSum n := by
  induction n with
  | zero => simp [fSum, cSum]
  | succ n ih =>
    have hF : fSum (n + 1) = fSum n + (n + 1) * cK (n + 1) := by
      rw [fSum, fSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    have hC : cSum (n + 1) = cSum n + cK (n + 1) := by
      rw [cSum, cSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    rw [hF, hC, Finset.sum_range_succ]
    nlinarith [ih]

theorem sum_range_cast (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **If `u(j)/j → R` then `Σ_{j < n} u(j) / n² → R/2`**, through Mathlib's Cesàro mean. -/
theorem cesaro_half {u : ℕ → ℝ} {R : ℝ} (hu0 : u 0 = 0) (h : Tendsto (fun j : ℕ => u j / j) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, u j) / (n : ℝ) ^ 2) atTop (𝓝 (R / 2)) := by
  set w : ℕ → ℝ := fun j => u j / j - R with hw_def
  have hw : Tendsto (fun j => |w j|) atTop (𝓝 0) := by
    have : Tendsto w atTop (𝓝 0) := by simpa [w] using h.sub_const R
    simpa using this.abs
  have hc := hw.cesaro
  have hu : ∀ j : ℕ, u j = R * j + j * w j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hu0]
    · have : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
      simp only [w]
      field_simp
      ring
  have hsplit : ∀ n : ℕ, 0 < n → (∑ j ∈ Finset.range n, u j) / (n : ℝ) ^ 2 =
      R / 2 * (1 - 1 / n) + (∑ j ∈ Finset.range n, (j : ℝ) * w j) / (n : ℝ) ^ 2 := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Finset.sum_congr rfl (fun j _ => hu j), Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast]
    field_simp
  have h1 : Tendsto (fun n : ℕ => R / 2 * (1 - 1 / (n : ℝ))) atTop (𝓝 (R / 2)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat.const_sub 1).const_mul (R / 2)
    simpa using this
  have h2 : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, (j : ℝ) * w j) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    calc |∑ j ∈ Finset.range n, (j : ℝ) * w j| ≤ ∑ j ∈ Finset.range n, |(j : ℝ) * w j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n, (n : ℝ) * |w j| := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, Nat.abs_cast]
          have : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hj).le
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, |w j|) * (n : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]; field_simp
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hsplit n hn).symm

/-- **`Σ_{d ≤ n} d c(d) / n² → log φ/√5`**: half the residue, by partial summation. -/
theorem tendsto_fSum : Tendsto (fun n : ℕ => (fSum n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (Real.log goldenRatio / √5)) := by
  have hC := tendsto_cSum
  have hS := cesaro_half (u := fun j => (cSum j : ℝ)) (by simp [cSum]) hC
  have := hC.sub hS
  have e : 2 * Real.log goldenRatio / √5 - 2 * Real.log goldenRatio / √5 / 2 = Real.log goldenRatio / √5 := by ring
  rw [e] at this
  refine this.congr (fun n => ?_)
  have ha : (fSum n : ℝ) = n * cSum n - ∑ j ∈ Finset.range n, (cSum j : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) (abel_sum n)
    push_cast at this
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fSum, cSum]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [ha]
    field_simp

/-! ### The hyperbola identity -/

/-- `Σ_{m ≤ N} Σ_{dk = m} g(d, k) = Σ_{k ≤ N} Σ_{d ≤ N/k} g(d, k)`. -/
theorem sum_divisorsAntidiagonal_Icc (g : ℕ → ℕ → ℕ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ m.divisorsAntidiagonal, g p.1 p.2 =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / k), g d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun x _ => (⟨x.2.2, x.2.1⟩ : Σ _ : ℕ, ℕ))
    (fun y _ => (⟨y.2 * y.1, (y.2, y.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
  · rintro ⟨m, d, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hm1, hmN⟩, hdk, hm0⟩ := hx
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hdk; omega)
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdk; omega)
    refine ⟨⟨hk, ?_⟩, hd, ?_⟩
    · calc k ≤ d * k := Nat.le_mul_of_pos_left k hd
        _ = m := hdk
        _ ≤ N := hmN
    · rw [Nat.le_div_iff_mul_le hk, hdk]; exact hmN
  · rintro ⟨k, d⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hy ⊢
    obtain ⟨⟨hk1, hkN⟩, hd1, hdN⟩ := hy
    have hdk : d * k ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hdN
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), hdk⟩, trivial,
      Nat.mul_ne_zero (by omega) (by omega)⟩
  · rintro ⟨m, d, k⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨-, hdk, -⟩ := hx
    subst hdk
    rfl
  · rintro ⟨k, d⟩ _
    rfl
  · rintro ⟨m, d, k⟩ _
    rfl

/-- **`Σ_{m ≤ N} Σ_{N𝔫 = m} σ(𝔫) = Σ_{k ≤ N} c(k) F(⌊N/k⌋)`.** -/
theorem partial_eq (N : ℕ) : ∑ m ∈ Finset.Icc 1 N, zcoef m = ∑ k ∈ Finset.Icc 1 N, cK k * fSum (N / k) := by
  have h : ∀ m ∈ Finset.Icc 1 N, zcoef m = ∑ p ∈ m.divisorsAntidiagonal, p.1 * cK p.1 * cK p.2 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [zcoef_eq m (by omega), Nat.sum_divisorsAntidiagonal (fun a b => a * cK a * cK b)]
  rw [Finset.sum_congr rfl h, sum_divisorsAntidiagonal_Icc (fun a b => a * cK a * cK b)]
  apply Finset.sum_congr rfl
  intro k _
  rw [fSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-! ### Tannery -/

theorem term_c_two (k : ℕ) :
    LSeries.term (fun n => (cK n : ℂ)) 2 k = (((cK k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [LSeries.term_of_ne_zero hk.ne', Complex.cpow_ofNat]
    push_cast
    rfl

theorem summable_c_two : Summable (fun k : ℕ => (cK k : ℝ) / (k : ℝ) ^ 2) := by
  have h := c_summable (s := 2) (by norm_num)
  unfold LSeriesSummable at h
  rw [show LSeries.term (fun n => (cK n : ℂ)) 2 = fun k => (((cK k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) from
    funext term_c_two] at h
  exact Complex.summable_ofReal.1 h

/-- `Σ c(k)/k² = ζ_K(2) = 2π⁴/(75√5)`. -/
theorem tsum_c_two : ∑' k : ℕ, (cK k : ℝ) / (k : ℝ) ^ 2 = 2 * π ^ 4 / (75 * √5) := by
  have h : ((∑' k : ℕ, (cK k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) = dedekindZeta Kg 2 := by
    rw [Complex.ofReal_tsum]
    unfold dedekindZeta LSeries
    exact tsum_congr (fun k => (term_c_two k).symm)
  rw [dedekindZeta_two] at h
  exact_mod_cast h

/-- The `k`-th term of `Σ_{k ≤ N} c(k) F(⌊N/k⌋) / N²`. -/
def tTerm (N k : ℕ) : ℝ := if k ∈ Finset.Icc 1 N then (cK k : ℝ) * fSum (N / k) / (N : ℝ) ^ 2 else 0

theorem div_cast_le (N k : ℕ) : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le

theorem tendsto_div_k {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ) / N) atTop (𝓝 (1 / (k : ℝ))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : Tendsto (fun N : ℕ => 1 / (k : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_sub (1 / (k : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hlt : N < k * (N / k + 1) := Nat.lt_mul_div_succ N hk
    have hlt' : (N : ℝ) < k * (((N / k : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_add_div _ _ hN'.ne' hN'.ne', div_le_div_iff₀ hk' (by positivity)]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_div_iff₀ hN' hk']
    have := div_cast_le N k
    rw [le_div_iff₀ hk'] at this
    linarith

/-- **`Σ_{m ≤ N} Σ_{N𝔫 = m} σ(𝔫) / N² → 2π⁴ log φ/375`.** -/
theorem tendsto_zcoef_partial :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ)) / (N : ℝ) ^ 2) atTop
      (𝓝 (2 * π ^ 4 * Real.log goldenRatio / 375)) := by
  set L := Real.log goldenRatio / √5 with hL
  obtain ⟨B, hB⟩ := tendsto_fSum.bddAbove_range
  have hB' : ∀ n : ℕ, (fSum n : ℝ) ≤ B * (n : ℝ) ^ 2 := by
    intro n
    have := hB ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [fSum]
    · have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rwa [div_le_iff₀ hn'] at this
  have hB0 : 0 ≤ B := by
    have := hB ⟨0, rfl⟩
    simpa using this
  have hsum : Summable (fun k : ℕ => B * ((cK k : ℝ) / (k : ℝ) ^ 2)) := summable_c_two.mul_left B
  have hlim : ∀ k : ℕ, Tendsto (fun N => tTerm N k) atTop (𝓝 (L * ((cK k : ℝ) / (k : ℝ) ^ 2))) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [tTerm]
    · have hA : Tendsto (fun N : ℕ => (fSum (N / k) : ℝ) / ((N / k : ℕ) : ℝ) ^ 2) atTop (𝓝 L) :=
        tendsto_fSum.comp (Nat.tendsto_div_const_atTop hk.ne')
      have hP := (hA.mul ((tendsto_div_k hk).pow 2)).const_mul (cK k : ℝ)
      have e : (cK k : ℝ) * (L * (1 / (k : ℝ)) ^ 2) = L * ((cK k : ℝ) / (k : ℝ) ^ 2) := by ring
      rw [e] at hP
      refine hP.congr' ?_
      filter_upwards [eventually_ge_atTop k] with N hN
      have hq : 0 < N / k := Nat.div_pos hN hk
      have hq' : ((N / k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [tTerm, if_pos (Finset.mem_Icc.2 ⟨hk, hN⟩)]
      field_simp
  have hbound : ∀ᶠ N in atTop, ∀ k, ‖tTerm N k‖ ≤ B * ((cK k : ℝ) / (k : ℝ) ^ 2) := by
    refine Eventually.of_forall (fun N k => ?_)
    unfold tTerm
    split_ifs with hk
    · rw [Finset.mem_Icc] at hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk.1
      have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hq := div_cast_le N k
      have hq0 : (0 : ℝ) ≤ ((N / k : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : (fSum (N / k) : ℝ) ≤ B * ((N : ℝ) / k) ^ 2 :=
        (hB' (N / k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 2) hB0)
      rw [div_le_iff₀ (by positivity)]
      have hc0 : (0 : ℝ) ≤ cK k := Nat.cast_nonneg _
      calc (cK k : ℝ) * fSum (N / k) ≤ (cK k : ℝ) * (B * ((N : ℝ) / k) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hc0
        _ = B * ((cK k : ℝ) / (k : ℝ) ^ 2) * (N : ℝ) ^ 2 := by field_simp
    · rw [norm_zero]
      exact mul_nonneg hB0 (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hT := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  rw [tsum_mul_left, tsum_c_two] at hT
  have e : L * (2 * π ^ 4 / (75 * √5)) = 2 * π ^ 4 * Real.log goldenRatio / 375 := by
    have h5 := sqrt5_ne
    have hs : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    rw [hL]
    field_simp
    linear_combination (-75 * Real.log goldenRatio) * hs
  rw [e] at hT
  refine hT.congr (fun N => ?_)
  rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun k hk => by simp [tTerm, hk]), ← Nat.cast_sum, partial_eq,
    Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [tTerm, if_pos hk]
  push_cast
  ring

/-! ### Over the ideals of norm at most `X` -/

/-- The nonzero ideals of norm at most `n`. -/
def idealsLe (n : ℕ) : Finset (Ideal (𝓞 Kg)) :=
  (Finset.Icc 1 n).biUnion (fun m => (RH.GoldenResidue.S_finite m).toFinset)

theorem mem_idealsLe {n : ℕ} {I : Ideal (𝓞 Kg)} : I ∈ idealsLe n ↔ I ≠ ⊥ ∧ Ideal.absNorm I ≤ n := by
  unfold idealsLe
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hm, hI⟩
    rw [Set.Finite.mem_toFinset] at hI
    change Ideal.absNorm I = m at hI
    rw [Finset.mem_Icc] at hm
    refine ⟨fun h => ?_, by omega⟩
    rw [h, Ideal.absNorm_bot] at hI
    omega
  · rintro ⟨hI, hle⟩
    refine ⟨Ideal.absNorm I, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (absNorm_ne_zero hI), hle⟩, ?_⟩
    exact (Set.Finite.mem_toFinset _).2 rfl

theorem sum_idealsLe (n : ℕ) : ∑ I ∈ idealsLe n, sigD I = ∑ m ∈ Finset.Icc 1 n, zcoef m := by
  unfold idealsLe zcoef
  rw [Finset.sum_biUnion]
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro J h1 h2
  rw [Set.Finite.mem_toFinset] at h1 h2
  exact hne (h1.symm.trans h2)

/-- **`Σ_{𝔫 ≠ 0, N𝔫 ≤ X} σ(𝔫) / X² → 2π⁴ log φ/375`** as `X → ∞`. -/
theorem tendsto_sigma_partial :
    Tendsto (fun X : ℝ => (∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ)) / X ^ 2) atTop
      (𝓝 (2 * π ^ 4 * Real.log goldenRatio / 375)) := by
  have h1 := tendsto_zcoef_partial.comp (tendsto_nat_floor_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop)
  have h2 := (tendsto_nat_floor_div_atTop : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1)).pow 2
  have := h1.mul h2
  rw [one_pow, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hf : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.floor_eq_zero] at h; linarith)
  have hX0 : X ≠ 0 := by linarith
  have hf0 : (⌊X⌋₊ : ℝ) ≠ 0 := by linarith
  have hs : (∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ)) = ((∑ m ∈ Finset.Icc 1 ⌊X⌋₊, zcoef m : ℕ) : ℝ) := by
    rw [← sum_idealsLe]
    push_cast
    rfl
  simp only [Function.comp_apply]
  rw [hs]
  push_cast
  field_simp

/-- **The icosians over the ideals of norm at most `X`**: `Σ_{N𝔫 ≤ X} #T(ν_𝔫) / X² → 16π⁴ log φ/25`. -/
theorem tendsto_icosian_partial :
    Tendsto (fun X : ℝ => (∑ I ∈ idealsLe ⌊X⌋₊, ((Tn (gen I)).card : ℝ)) / X ^ 2) atTop
      (𝓝 (16 * π ^ 4 * Real.log goldenRatio / 25)) := by
  have h := tendsto_sigma_partial.const_mul 120
  have e : (120 : ℝ) * (2 * π ^ 4 * Real.log goldenRatio / 375) = 16 * π ^ 4 * Real.log goldenRatio / 25 := by ring
  rw [e] at h
  refine h.congr (fun X => ?_)
  have hs : ∑ I ∈ idealsLe ⌊X⌋₊, ((Tn (gen I)).card : ℝ) = ∑ I ∈ idealsLe ⌊X⌋₊, 120 * (sigD I : ℝ) := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [count_gen I (mem_idealsLe.1 hI).1]
    push_cast
    ring
  rw [hs, ← Finset.mul_sum]
  ring

end RH.GoldenLadder

end
