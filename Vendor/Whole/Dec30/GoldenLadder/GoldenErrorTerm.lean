import Vendor.Whole.Dec30.GoldenLadder.GoldenPartialSums

/-!
# The error term: `Σ_{N𝔫 ≤ X} σ(𝔫) = (2π⁴ log φ/375) X² + O(X^{3/2})`

**What the tree had**, used here by name: `c = 1 ⋆ χ₅` (`RH.GoldenResidue.cAF_eq`, `toAF_one`, 8 November), the values of `χ₅`
(`chi5_two`, `chi5_three`, `chi5_four`, `ZetaKTwo.lean`); the ideal count and its limit (`cSum`, `tendsto_cSum`), the weighted count
and its partial summation (`fSum`, `abel_sum`, `sum_range_cast`), the hyperbola identity and the convolution (`partial_eq`, with the
proof of `sum_divisorsAntidiagonal_Icc` repeated for any coefficients), `Σ c(k)/k² = ζ_K(2)` (`tsum_c_two`), the ideals of norm
`≤ n` (`idealsLe`, `sum_idealsLe`, `count_gen`, `mem_idealsLe`), all in `GoldenPartialSums.lean`; `c_summable`. Mathlib's
`Ideal.tendsto_norm_le_div_atTop₀` gives the ideal count's limit and no rate; its Dirichlet hyperbola method is a TODO
(`Mathlib/NumberTheory/ArithmeticFunction/Misc.lean`). The rate is proved here.

* `chiR`, `chi5_eq_chiR`, `chiS_eq`: `χ₅` as a real sequence; its partial sums run `1, 0, −1, 0, 0` and stay in `[−1, 1]`.
* `abel_chi`: `|Σ_{a < d ≤ b} χ₅(d) w(d)| ≤ 2 w(a)` for `w` decreasing and nonnegative from `a` on (summation by parts).
* `c_eq_sum`, `cSum_eq`: `#{N𝔫 ≤ N} = Σ_{k ≤ N} χ₅(k) ⌊N/k⌋`. `chiP`, `chiP_tendsto`: `Σ_{k ≤ u} χ₅(k)/k → A` within `2/u`.
* `cSum_split`: `|#{N𝔫 ≤ N} − N Σ_{k ≤ √N} χ₅(k)/k| ≤ √N + 2N/⌊√N⌋`.
* **`ideal_count_error`**: **`|#{𝔫 ≠ 0 : N𝔫 ≤ N} − (2 log φ/√5) N| ≤ 17 √N`** for every `N`: the golden ideal count with its rate
  (the limit of `Σ χ₅(k)/k` is `2 log φ/√5` by `tendsto_cSum`: **`tendsto_chiP_residue`**, `L(1, χ₅) = 2 log φ/√5` as the
  limit of the partial sums).
* **`fSum_error`**: `|Σ_{d ≤ N} d c(d) − (log φ/√5) N²| ≤ 35 N √N`.
* **`zcoef_partial_error`**: `|Σ_{m ≤ N} Σ_{N𝔫 = m} σ(𝔫) − (2π⁴ log φ/375) N²| ≤ K N √N`, with `K = 37 Σ c(k)/k^{3/2}`.
* **`sigma_partial_error`**, **`sigma_partial_isBigO`**: `Σ_{𝔫 ≠ 0, N𝔫 ≤ X} σ(𝔫) − (2π⁴ log φ/375) X² = O(X^{3/2})`;
  **`icosian_partial_error`**: `Σ_{N𝔫 ≤ X} #T(ν_𝔫) − (16π⁴ log φ/25) X² = O(X^{3/2})`.

**What it teaches.** The error of the golden divisor sums is the error of the golden ideal count, carried through the
convolution: an `O(√x)` in `#{N𝔫 ≤ x}` becomes `O(X^{3/2})` in `Σ σ(𝔫)`. The `O(√x)` itself comes from `χ₅` alone: its partial sums
never leave `[−1, 1]` (the pentagon's characters cancel in every block of five), and summation by parts turns that into a rate.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

attribute [-instance] Classical.decEq Classical.propDecidable

open NumberField Real Filter
open scoped Topology

local notation "Kg" => RH.GoldenResidue.K
local notation "cK" => RH.GoldenResidue.c

/-! ### `χ₅` as a real sequence and its partial sums -/

/-- `χ₅(n)`: `1` at `n ≡ ±1`, `−1` at `n ≡ ±2`, `0` at `n ≡ 0 (mod 5)`. -/
def chiR (n : ℕ) : ℝ := if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

theorem abs_chiR_le (n : ℕ) : |chiR n| ≤ 1 := by
  unfold chiR; split_ifs <;> norm_num

theorem chi5_eq_chiR (n : ℕ) : RH.Golden.chi5 (n : ZMod 5) = (chiR n : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  have hz : ((5 * q + r : ℕ) : ZMod 5) = (r : ZMod 5) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hm : (5 * q + r) % 5 = r := by omega
  rw [hz]
  unfold chiR
  rw [hm]
  interval_cases r
  · simp [MulChar.map_zero]
  · simp
  · rw [chi5_two]; norm_num
  · rw [chi5_three]; norm_num
  · rw [chi5_four]; norm_num

/-- `S(n) = Σ_{d ≤ n} χ₅(d)`. -/
def chiS (n : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 n, chiR d

/-- `S(n)` runs `0, 1, 0, −1, 0` with `n mod 5`. -/
theorem chiS_eq (n : ℕ) : chiS n = if n % 5 = 1 then 1 else if n % 5 = 3 then -1 else 0 := by
  induction n with
  | zero => simp [chiS]
  | succ n ih =>
    rw [chiS, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ← chiS, ih]
    unfold chiR
    have h1 : (n + 1) % 5 = (n % 5 + 1) % 5 := by omega
    rw [h1]
    have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

theorem abs_chiS_le (n : ℕ) : |chiS n| ≤ 1 := by
  rw [chiS_eq]; split_ifs <;> norm_num

theorem abs_chiS_sub_le (a b : ℕ) : |chiS b - chiS a| ≤ 2 := by
  have ha := abs_le.1 (abs_chiS_le a)
  have hb := abs_le.1 (abs_chiS_le b)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Summation by parts -/

theorem abel_inv (w : ℕ → ℝ) (a : ℕ) (hw : ∀ n, a ≤ n → w (n + 1) ≤ w n) (b : ℕ) (hab : a ≤ b) :
    |∑ d ∈ Finset.Ioc a b, chiR d * w d - (chiS b - chiS a) * w b| ≤ 2 * (w a - w b) := by
  induction b, hab using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab]
    have hS : chiS (b + 1) = chiS b + chiR (b + 1) := by
      rw [chiS, chiS, Finset.sum_Icc_succ_top (Nat.le_add_left 1 b)]
    have hwb := hw b hab
    have key : ∑ d ∈ Finset.Ioc a b, chiR d * w d + chiR (b + 1) * w (b + 1) - (chiS (b + 1) - chiS a) * w (b + 1) =
        (∑ d ∈ Finset.Ioc a b, chiR d * w d - (chiS b - chiS a) * w b) + (chiS b - chiS a) * (w b - w (b + 1)) := by
      rw [hS]; ring
    rw [key]
    have h2 : |(chiS b - chiS a) * (w b - w (b + 1))| ≤ 2 * (w b - w (b + 1)) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ w b - w (b + 1))]
      exact mul_le_mul_of_nonneg_right (abs_chiS_sub_le a b) (by linarith)
    calc _ ≤ |∑ d ∈ Finset.Ioc a b, chiR d * w d - (chiS b - chiS a) * w b| +
          |(chiS b - chiS a) * (w b - w (b + 1))| := abs_add_le _ _
      _ ≤ 2 * (w a - w b) + 2 * (w b - w (b + 1)) := add_le_add ih h2
      _ = 2 * (w a - w (b + 1)) := by ring

/-- **`|Σ_{a < d ≤ b} χ₅(d) w(d)| ≤ 2 w(a)`** for `w` decreasing and nonnegative from `a` on. -/
theorem abel_chi (w : ℕ → ℝ) (a : ℕ) (hw : ∀ n, a ≤ n → w (n + 1) ≤ w n) (hw0 : ∀ n, a ≤ n → 0 ≤ w n)
    (b : ℕ) (hab : a ≤ b) : |∑ d ∈ Finset.Ioc a b, chiR d * w d| ≤ 2 * w a := by
  have h1 := abel_inv w a hw b hab
  have hwb := hw0 b hab
  have h2 : |(chiS b - chiS a) * w b| ≤ 2 * w b := by
    rw [abs_mul, abs_of_nonneg hwb]
    exact mul_le_mul_of_nonneg_right (abs_chiS_sub_le a b) hwb
  calc |∑ d ∈ Finset.Ioc a b, chiR d * w d|
        = |(∑ d ∈ Finset.Ioc a b, chiR d * w d - (chiS b - chiS a) * w b) + (chiS b - chiS a) * w b| := by
          congr 1; ring
    _ ≤ |∑ d ∈ Finset.Ioc a b, chiR d * w d - (chiS b - chiS a) * w b| + |(chiS b - chiS a) * w b| := abs_add_le _ _
    _ ≤ 2 * (w a - w b) + 2 * w b := add_le_add h1 h2
    _ = 2 * w a := by ring

/-! ### The ideal count as a sum over `χ₅` -/

theorem c_eq_sum (n : ℕ) (hn : n ≠ 0) : (cK n : ℝ) = ∑ d ∈ n.divisors, chiR d := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n) RH.GoldenResidue.cAF_eq
  try dsimp only at h
  rw [toAF_ne hn, RH.GoldenResidue.toAF_one, ArithmeticFunction.coe_zeta_mul_apply] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast, h]
  push_cast
  apply Finset.sum_congr rfl
  intro d hd
  rw [toAF_ne (Nat.pos_of_mem_divisors hd).ne']
  exact chi5_eq_chiR d

theorem sum_dA_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (N : ℕ) :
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

/-- **`#{N𝔫 ≤ N} = Σ_{k ≤ N} χ₅(k) ⌊N/k⌋`.** -/
theorem cSum_eq (N : ℕ) : (cSum N : ℝ) = ∑ k ∈ Finset.Icc 1 N, chiR k * ((N / k : ℕ) : ℝ) := by
  rw [cSum, Nat.cast_sum]
  have h : ∀ n ∈ Finset.Icc 1 N, ((cK n : ℕ) : ℝ) = ∑ p ∈ n.divisorsAntidiagonal, chiR p.2 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [c_eq_sum n (by omega), Nat.sum_divisorsAntidiagonal' (fun _ b => chiR b)]
  rw [Finset.sum_congr rfl h, sum_dA_Icc (fun _ b => chiR b) N]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  ring

/-! ### `Σ χ₅(k)/k` -/

/-- `P(u) = Σ_{k ≤ u} χ₅(k)/k`. -/
def chiP (u : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 u, chiR k / k

theorem Icc_one_eq_Ioc (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := Finset.Icc_succ_left_eq_Ioc _ _

theorem chiP_cauchy {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) : |chiP v - chiP u| ≤ 2 / u := by
  have e : chiP v - chiP u = ∑ k ∈ Finset.Ioc u v, chiR k * (1 / (k : ℝ)) := by
    rw [chiP, chiP, Icc_one_eq_Ioc, Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le u) huv]
    simp only [div_eq_mul_one_div (chiR _)]
    ring
  rw [e]
  have h := abel_chi (fun k : ℕ => 1 / (k : ℝ)) u
    (fun n hn => by
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      push_cast
      exact one_div_le_one_div_of_le hn' (by linarith))
    (fun n _ => by positivity) v huv
  calc _ ≤ 2 * (1 / (u : ℝ)) := h
    _ = 2 / u := by ring

theorem abs_chiP_le (u : ℕ) : |chiP u| ≤ 3 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [chiP]
  · have h := chiP_cauchy (le_refl 1) hu
    have h1 : chiP 1 = 1 := by simp [chiP, chiR]
    rw [h1] at h
    have := abs_le.1 h
    exact abs_le.2 ⟨by norm_num at this ⊢; linarith, by norm_num at this ⊢; linarith⟩

/-- **`Σ_{k ≤ u} χ₅(k)/k` converges, within `2/u` of its limit.** -/
theorem chiP_tendsto : ∃ A : ℝ, Tendsto chiP atTop (𝓝 A) ∧ ∀ u, 1 ≤ u → |chiP u - A| ≤ 2 / u := by
  have hc : CauchySeq chiP := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 8 / ((N : ℝ) + 1)) (fun n m N hn hm => ?_) ?_
    · rw [Real.dist_eq]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have := abs_chiP_le n
        have := abs_chiP_le m
        calc |chiP n - chiP m| ≤ |chiP n| + |chiP m| := abs_sub _ _
          _ ≤ 8 / ((0 : ℕ) + 1 : ℝ) := by norm_num; linarith
      · have h1 := chiP_cauchy hN hn
        have h2 := chiP_cauchy hN hm
        have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
        calc |chiP n - chiP m| ≤ |chiP n - chiP N| + |chiP N - chiP m| := abs_sub_le _ _ _
          _ = |chiP n - chiP N| + |chiP m - chiP N| := by rw [abs_sub_comm (chiP N)]
          _ ≤ 2 / N + 2 / N := add_le_add h1 h2
          _ ≤ 8 / ((N : ℝ) + 1) := by
              rw [← add_div, div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 : ℝ)
      simpa [div_eq_mul_inv] using this
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨A, hA, fun u hu => ?_⟩
  have hT : Tendsto (fun v => |chiP v - chiP u|) atTop (𝓝 |A - chiP u|) := (hA.sub_const _).abs
  have hle : ∀ᶠ v in atTop, |chiP v - chiP u| ≤ 2 / u :=
    eventually_atTop.2 ⟨u, fun v hv => chiP_cauchy hu hv⟩
  rw [abs_sub_comm]
  exact le_of_tendsto hT hle

/-! ### The ideal count with its rate -/

theorem div_cast_bounds (N k : ℕ) (hk : 0 < k) :
    (N : ℝ) / k - 1 ≤ ((N / k : ℕ) : ℝ) ∧ ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨?_, Nat.cast_div_le⟩
  have hlt : N < k * (N / k + 1) := Nat.lt_mul_div_succ N hk
  have hlt' : (N : ℝ) < k * (((N / k : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [sub_le_iff_le_add, div_le_iff₀ hk']
  linarith

/-- `|#{N𝔫 ≤ N} − N P(⌊√N⌋)| ≤ ⌊√N⌋ + 2N/⌊√N⌋`. -/
theorem cSum_split (N : ℕ) (hN : 1 ≤ N) :
    |(cSum N : ℝ) - N * chiP (Nat.sqrt N)| ≤ Nat.sqrt N + 2 * (N : ℝ) / Nat.sqrt N := by
  set u := Nat.sqrt N with hu_def
  have hu1 : 1 ≤ u := Nat.sqrt_pos.2 hN
  have huN : u ≤ N := Nat.sqrt_le_self N
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu1
  rw [cSum_eq, Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le u) huN]
  -- the long sum, by parts
  have h2 : |∑ k ∈ Finset.Ioc u N, chiR k * ((N / k : ℕ) : ℝ)| ≤ 2 * (N : ℝ) / u := by
    have h := abel_chi (fun k : ℕ => ((N / k : ℕ) : ℝ)) u
      (fun n hn => by
        exact_mod_cast Nat.div_le_div_left (Nat.le_succ n) (by omega))
      (fun n _ => by positivity) N huN
    calc _ ≤ 2 * ((N / u : ℕ) : ℝ) := h
      _ ≤ 2 * ((N : ℝ) / u) := by gcongr; exact Nat.cast_div_le
      _ = 2 * (N : ℝ) / u := by ring
  -- the short sum, against `N P(u)`
  have h1 : |∑ k ∈ Finset.Ioc 0 u, chiR k * ((N / k : ℕ) : ℝ) - N * chiP u| ≤ u := by
    rw [chiP, Icc_one_eq_Ioc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k ∈ Finset.Ioc 0 u, |chiR k * ((N / k : ℕ) : ℝ) - N * (chiR k / k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc 0 u, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ioc] at hk
          obtain ⟨hlo, hhi⟩ := div_cast_bounds N k hk.1
          have e : chiR k * ((N / k : ℕ) : ℝ) - N * (chiR k / k) = chiR k * (((N / k : ℕ) : ℝ) - (N : ℝ) / k) := by
            ring
          rw [e, abs_mul]
          have hd : |((N / k : ℕ) : ℝ) - (N : ℝ) / k| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          calc |chiR k| * |((N / k : ℕ) : ℝ) - (N : ℝ) / k| ≤ 1 * 1 :=
                mul_le_mul (abs_chiR_le k) hd (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = u := by simp
  calc |∑ k ∈ Finset.Ioc 0 u, chiR k * ((N / k : ℕ) : ℝ) + ∑ k ∈ Finset.Ioc u N, chiR k * ((N / k : ℕ) : ℝ) - N * chiP u|
        = |(∑ k ∈ Finset.Ioc 0 u, chiR k * ((N / k : ℕ) : ℝ) - N * chiP u) +
            ∑ k ∈ Finset.Ioc u N, chiR k * ((N / k : ℕ) : ℝ)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ u + 2 * (N : ℝ) / u := add_le_add h1 h2

theorem sqrt_bounds (N : ℕ) (hN : 1 ≤ N) :
    (Nat.sqrt N : ℝ) ≤ √(N : ℝ) ∧ (N : ℝ) / Nat.sqrt N ≤ 4 * √(N : ℝ) := by
  set u := Nat.sqrt N
  have hu1 : 1 ≤ u := Nat.sqrt_pos.2 hN
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu1
  have hsq : u * u ≤ N := Nat.sqrt_le N
  have hlt : N < (u + 1) * (u + 1) := Nat.lt_succ_sqrt N
  have hsq' : (u : ℝ) ^ 2 ≤ N := by exact_mod_cast (by nlinarith : u ^ 2 ≤ N)
  have hle : (u : ℝ) ≤ √(N : ℝ) := by
    rw [← Real.sqrt_sq hu'.le]; exact Real.sqrt_le_sqrt hsq'
  refine ⟨hle, ?_⟩
  have h4 : (N : ℝ) ≤ 4 * (u : ℝ) ^ 2 := by
    have : N ≤ 4 * u ^ 2 := by nlinarith
    exact_mod_cast this
  rw [div_le_iff₀ hu']
  nlinarith

/-- **`Σ_{k ≤ u} χ₅(k)/k → 2 log φ/√5`**: `L(1, χ₅) = 2 log φ/√5`, Dirichlet's class number formula for `ℚ(√5)`, as the limit of
the partial sums, from the ideal count. -/
theorem tendsto_chiP_residue : Tendsto chiP atTop (𝓝 (2 * Real.log goldenRatio / √5)) := by
  obtain ⟨A, hA, -⟩ := chiP_tendsto
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩)
  have hAR : A = 2 * Real.log goldenRatio / √5 := by
    have hE : Tendsto (fun N : ℕ => (cSum N : ℝ) / N - chiP (Nat.sqrt N)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun N : ℕ => 3 / (Nat.sqrt N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat 3).comp hsqrt
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hu1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.2 hn
      have hu' : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast hu1
      have hs := cSum_split n hn
      have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ n := by
        exact_mod_cast (by nlinarith [Nat.sqrt_le n] : (Nat.sqrt n) ^ 2 ≤ n)
      rw [Real.norm_eq_abs]
      have e : (cSum n : ℝ) / n - chiP (Nat.sqrt n) = ((cSum n : ℝ) - n * chiP (Nat.sqrt n)) / n := by
        field_simp
      rw [e, abs_div, abs_of_pos hn', div_le_iff₀ hn']
      calc |(cSum n : ℝ) - n * chiP (Nat.sqrt n)| ≤ Nat.sqrt n + 2 * (n : ℝ) / Nat.sqrt n := hs
        _ ≤ 3 / (Nat.sqrt n : ℝ) * n := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hu']
            have : (2 * (n : ℝ) / Nat.sqrt n) * Nat.sqrt n = 2 * n := by field_simp
            nlinarith
    have h1 : Tendsto (fun N : ℕ => (cSum N : ℝ) / N) atTop (𝓝 A) := by
      have := hE.add (hA.comp hsqrt)
      rw [zero_add] at this
      exact this.congr (fun n => by simp)
    exact tendsto_nhds_unique h1 tendsto_cSum
  rw [← hAR]
  exact hA

/-- **`|#{𝔫 ≠ 0 : N𝔫 ≤ N} − (2 log φ/√5) N| ≤ 17 √N`** for every `N`. -/
theorem ideal_count_error (N : ℕ) :
    |(cSum N : ℝ) - 2 * Real.log goldenRatio / √5 * N| ≤ 17 * √(N : ℝ) := by
  obtain ⟨A, hA, hAb⟩ := chiP_tendsto
  have hAR : A = 2 * Real.log goldenRatio / √5 := tendsto_nhds_unique hA tendsto_chiP_residue
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cSum]
  have hu1 : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.2 hN
  have hu' : (0 : ℝ) < Nat.sqrt N := by exact_mod_cast hu1
  obtain ⟨hb1, hb2⟩ := sqrt_bounds N hN
  have hs := cSum_split N hN
  have hP := hAb (Nat.sqrt N) hu1
  rw [hAR] at hP
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hP' : |(N : ℝ) * chiP (Nat.sqrt N) - 2 * Real.log goldenRatio / √5 * N| ≤ 2 * ((N : ℝ) / Nat.sqrt N) := by
    have e : (N : ℝ) * chiP (Nat.sqrt N) - 2 * Real.log goldenRatio / √5 * N =
        N * (chiP (Nat.sqrt N) - 2 * Real.log goldenRatio / √5) := by ring
    rw [e, abs_mul, abs_of_nonneg hN0]
    calc (N : ℝ) * |chiP (Nat.sqrt N) - 2 * Real.log goldenRatio / √5| ≤ N * (2 / Nat.sqrt N) :=
          mul_le_mul_of_nonneg_left hP hN0
      _ = 2 * ((N : ℝ) / Nat.sqrt N) := by ring
  calc |(cSum N : ℝ) - 2 * Real.log goldenRatio / √5 * N|
        = |((cSum N : ℝ) - N * chiP (Nat.sqrt N)) + ((N : ℝ) * chiP (Nat.sqrt N) - 2 * Real.log goldenRatio / √5 * N)| := by
          congr 1; ring
    _ ≤ |(cSum N : ℝ) - N * chiP (Nat.sqrt N)| + |(N : ℝ) * chiP (Nat.sqrt N) - 2 * Real.log goldenRatio / √5 * N| :=
          abs_add_le _ _
    _ ≤ (Nat.sqrt N + 2 * (N : ℝ) / Nat.sqrt N) + 2 * ((N : ℝ) / Nat.sqrt N) := add_le_add hs hP'
    _ = Nat.sqrt N + 4 * ((N : ℝ) / Nat.sqrt N) := by ring
    _ ≤ √(N : ℝ) + 4 * (4 * √(N : ℝ)) := by gcongr
    _ = 17 * √(N : ℝ) := by ring

/-! ### The weighted count -/

theorem residue_le_one : 2 * Real.log goldenRatio / √5 ≤ 1 := by
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  rw [div_le_one h5]
  have hl := Real.log_le_sub_one_of_pos goldenRatio_pos
  unfold goldenRatio at hl ⊢
  linarith

theorem residue_nonneg : 0 ≤ 2 * Real.log goldenRatio / √5 := by
  have := Real.log_pos one_lt_goldenRatio
  positivity

/-- **`|Σ_{d ≤ N} d c(d) − (log φ/√5) N²| ≤ 35 N √N`.** -/
theorem fSum_error (N : ℕ) :
    |(fSum N : ℝ) - Real.log goldenRatio / √5 * (N : ℝ) ^ 2| ≤ 35 * N * √(N : ℝ) := by
  set R := 2 * Real.log goldenRatio / √5 with hR
  have hR1 := residue_le_one
  have hR0 := residue_nonneg
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [fSum]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs1 : (1 : ℝ) ≤ √(N : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hN1
  have ha : (fSum N : ℝ) = N * cSum N - ∑ j ∈ Finset.range N, (cSum j : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) (abel_sum N)
    push_cast at this
    linarith
  set E : ℕ → ℝ := fun j => (cSum j : ℝ) - R * j with hE
  have hEb : ∀ j, j ≤ N → |E j| ≤ 17 * √(N : ℝ) := by
    intro j hj
    calc |E j| ≤ 17 * √(j : ℝ) := ideal_count_error j
      _ ≤ 17 * √(N : ℝ) := by gcongr
  have hsum : ∑ j ∈ Finset.range N, (cSum j : ℝ) = R * (N * (N - 1) / 2) + ∑ j ∈ Finset.range N, E j := by
    rw [← sum_range_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; simp only [hE]; ring
  have key : (fSum N : ℝ) - Real.log goldenRatio / √5 * (N : ℝ) ^ 2 =
      N * E N - ∑ j ∈ Finset.range N, E j + R * N / 2 := by
    rw [ha, hsum]; simp only [hE, hR]; ring
  rw [key]
  have hsumE : |∑ j ∈ Finset.range N, E j| ≤ N * (17 * √(N : ℝ)) := by
    calc |∑ j ∈ Finset.range N, E j| ≤ ∑ j ∈ Finset.range N, |E j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, 17 * √(N : ℝ) :=
          Finset.sum_le_sum (fun j hj => hEb j (Finset.mem_range.1 hj).le)
      _ = N * (17 * √(N : ℝ)) := by simp
  have h1 : |(N : ℝ) * E N| ≤ N * (17 * √(N : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hEb N le_rfl) (Nat.cast_nonneg _)
  have h3 : |R * N / 2| ≤ N * √(N : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have htri : |(N : ℝ) * E N - ∑ j ∈ Finset.range N, E j + R * N / 2| ≤
      |(N : ℝ) * E N| + |∑ j ∈ Finset.range N, E j| + |R * N / 2| := by
    have a1 := abs_add_le ((N : ℝ) * E N - ∑ j ∈ Finset.range N, E j) (R * N / 2)
    have a2 := abs_sub ((N : ℝ) * E N) (∑ j ∈ Finset.range N, E j)
    linarith
  calc _ ≤ _ := htri
    _ ≤ N * (17 * √(N : ℝ)) + N * (17 * √(N : ℝ)) + N * √(N : ℝ) := by linarith
    _ = 35 * N * √(N : ℝ) := by ring

/-! ### The golden divisor sums -/

theorem rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

theorem summable_c_three_halves : Summable (fun k : ℕ => (cK k : ℝ) / (k * √(k : ℝ))) := by
  have h := (c_summable (s := 3 / 2) (by norm_num)).norm
  refine h.congr (fun k => ?_)
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg hk.ne']
    have hre : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
    rw [hre, Complex.norm_natCast, rpow_three_halves _ (Nat.cast_nonneg _)]

theorem sum_Icc_eq_range (f : ℕ → ℝ) (hf0 : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range (N + 1), f k := by
  induction N with
  | zero => simp [hf0]
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ _ (N + 1)]

/-- `ζ_K(2) − Σ_{k ≤ N} c(k)/k² ≤ (Σ c(k)/k^{3/2})/√N`. -/
theorem tail_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, (cK k : ℝ) / (k : ℝ) ^ 2 - ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k : ℝ) ^ 2 ≤
      (∑' k : ℕ, (cK k : ℝ) / (k * √(k : ℝ))) / √(N : ℝ) := by
  set f : ℕ → ℝ := fun k => (cK k : ℝ) / (k : ℝ) ^ 2 with hf_def
  set g : ℕ → ℝ := fun k => (cK k : ℝ) / (k * √(k : ℝ)) with hg_def
  have hf : Summable f := summable_c_two
  have hg : Summable g := summable_c_three_halves
  have hsN : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hg0 : ∀ k, 0 ≤ g k := fun k => by simp only [hg_def]; positivity
  rw [sum_Icc_eq_range f (by simp [hf_def]) N, ← hf.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  have hfs : Summable (fun i => f (i + (N + 1))) := (summable_nat_add_iff (N + 1)).2 hf
  have hgs : Summable (fun i => g (i + (N + 1))) := (summable_nat_add_iff (N + 1)).2 hg
  have hle : ∀ i, f (i + (N + 1)) ≤ g (i + (N + 1)) / √(N : ℝ) := by
    intro i
    set k := i + (N + 1)
    have hk : (N : ℝ) ≤ k := by simp only [k]; push_cast; linarith
    have hk0 : (0 : ℝ) < k := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    have hsk : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.2 hk0
    have hsNk : √(N : ℝ) ≤ √(k : ℝ) := Real.sqrt_le_sqrt hk
    have hkk : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt hk0.le
    simp only [hf_def, hg_def]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : (0 : ℝ) ≤ cK k := Nat.cast_nonneg _
    have : (k : ℝ) * √(k : ℝ) * √(N : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc (k : ℝ) * √(k : ℝ) * √(N : ℝ) ≤ (k : ℝ) * √(k : ℝ) * √(k : ℝ) := by gcongr
        _ = (k : ℝ) ^ 2 := by rw [mul_assoc, hkk]; ring
    exact mul_le_mul_of_nonneg_left this hc
  calc ∑' i, f (i + (N + 1)) ≤ ∑' i, g (i + (N + 1)) / √(N : ℝ) :=
        Summable.tsum_le_tsum hle hfs (hgs.div_const _)
    _ = (∑' i, g (i + (N + 1))) / √(N : ℝ) := tsum_div_const
    _ ≤ (∑' k, g k) / √(N : ℝ) := by
        refine (div_le_div_iff_of_pos_right hsN).2 ?_
        rw [← hg.sum_add_tsum_nat_add (N + 1)]
        have : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg (fun i _ => hg0 i)
        linarith

theorem three_halves_div (N k : ℕ) (hk : 0 < k) :
    (N : ℝ) / k * √((N : ℝ) / k) = N * √(N : ℝ) / (k * √(k : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.2 hk'
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp

theorem div_le_three_halves (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    (N : ℝ) / k ≤ N * √(N : ℝ) / (k * √(k : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.2 hk'
  have hs : √(k : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hkN)
  rw [div_le_div_iff₀ hk' (by positivity)]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (N : ℝ) * (k * √(k : ℝ)) = N * √(k : ℝ) * k := by ring
    _ ≤ N * √(N : ℝ) * k := by gcongr

/-- **`|Σ_{m ≤ N} Σ_{N𝔫 = m} σ(𝔫) − (2π⁴ log φ/375) N²| ≤ K N √N`**, with `K = 37 Σ c(k)/k^{3/2}`. -/
theorem zcoef_partial_error : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
    |∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ) - 2 * π ^ 4 * Real.log goldenRatio / 375 * (N : ℝ) ^ 2| ≤
      K * N * √(N : ℝ) := by
  set Z3 := ∑' k : ℕ, (cK k : ℝ) / (k * √(k : ℝ)) with hZ3
  set Z2 := ∑' k : ℕ, (cK k : ℝ) / (k : ℝ) ^ 2 with hZ2
  set H := Real.log goldenRatio / √5 with hH
  have hZ30 : 0 ≤ Z3 := tsum_nonneg (fun k => by positivity)
  have hH2 : 2 * Real.log goldenRatio / √5 = 2 * H := by rw [hH]; ring
  have hH0 : 0 ≤ H := by have := residue_nonneg; linarith
  have hH1 : H ≤ 1 / 2 := by have := residue_le_one; linarith
  refine ⟨37 * Z3, by positivity, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsN : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hL : 2 * π ^ 4 * Real.log goldenRatio / 375 = H * Z2 := by
    have h5 := sqrt5_ne
    have hs : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    rw [hZ2, tsum_c_two, hH]
    field_simp
    linear_combination (75 * Real.log goldenRatio) * hs
  have hpe : (∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ)) = ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) * fSum (N / k) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) (partial_eq N)
    push_cast at this
    exact this
  set B : ℕ → ℝ := fun k => (cK k : ℝ) * (fSum (N / k) - H * ((N / k : ℕ) : ℝ) ^ 2) +
    H * (cK k : ℝ) * (((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / k) ^ 2) with hB
  have hterm : ∀ k ∈ Finset.Icc 1 N, (cK k : ℝ) * fSum (N / k) = B k + H * (N : ℝ) ^ 2 * ((cK k : ℝ) / (k : ℝ) ^ 2) := by
    intro k _
    simp only [hB]
    rw [div_pow]
    ring
  have hdec : ∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ) - 2 * π ^ 4 * Real.log goldenRatio / 375 * (N : ℝ) ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, B k - H * (N : ℝ) ^ 2 * (Z2 - ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k : ℝ) ^ 2) := by
    rw [hpe, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hL]
    ring
  rw [hdec]
  -- each term
  have hBk : ∀ k ∈ Finset.Icc 1 N, |B k| ≤ 36 * (N * √(N : ℝ)) * ((cK k : ℝ) / (k * √(k : ℝ))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : 0 < k := hk.1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hsk : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.2 hk'
    obtain ⟨hlo, hhi⟩ := div_cast_bounds N k hk0
    have hq0 : (0 : ℝ) ≤ ((N / k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ cK k := Nat.cast_nonneg _
    have hT := three_halves_div N k hk0
    have hD := div_le_three_halves N k hk0 hk.2
    set T := N * √(N : ℝ) / (k * √(k : ℝ)) with hT_def
    -- the weighted count at `⌊N/k⌋`
    have h1 : |fSum (N / k) - H * ((N / k : ℕ) : ℝ) ^ 2| ≤ 35 * T := by
      have hf := fSum_error (N / k)
      calc _ ≤ 35 * ((N / k : ℕ) : ℝ) * √(((N / k : ℕ) : ℝ)) := hf
        _ ≤ 35 * ((N : ℝ) / k) * √((N : ℝ) / k) := by
            gcongr
        _ = 35 * T := by rw [mul_assoc, hT]
    -- the square of `⌊N/k⌋` against `(N/k)²`
    have h2 : |((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / k) ^ 2| ≤ 2 * T := by
      have hx0 : (0 : ℝ) ≤ (N : ℝ) / k := by positivity
      rw [abs_le]
      constructor <;> nlinarith
    have hTc : 0 ≤ (cK k : ℝ) / (k * √(k : ℝ)) := by positivity
    have hTe : (cK k : ℝ) * T = N * √(N : ℝ) * ((cK k : ℝ) / (k * √(k : ℝ))) := by
      simp only [hT_def]; field_simp
    calc |B k| ≤ |(cK k : ℝ) * (fSum (N / k) - H * ((N / k : ℕ) : ℝ) ^ 2)| +
          |H * (cK k : ℝ) * (((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / k) ^ 2)| := abs_add_le _ _
      _ = (cK k : ℝ) * |fSum (N / k) - H * ((N / k : ℕ) : ℝ) ^ 2| +
          H * (cK k : ℝ) * |((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / k) ^ 2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hH0]
      _ ≤ (cK k : ℝ) * (35 * T) + H * (cK k : ℝ) * (2 * T) := by gcongr
      _ ≤ (cK k : ℝ) * (35 * T) + 1 / 2 * (cK k : ℝ) * (2 * T) := by
          have : 0 ≤ (cK k : ℝ) * (2 * T) := by
            have : 0 ≤ T := by simp only [hT_def]; positivity
            positivity
          nlinarith
      _ = 36 * ((cK k : ℝ) * T) := by ring
      _ = 36 * (N * √(N : ℝ)) * ((cK k : ℝ) / (k * √(k : ℝ))) := by rw [hTe]; ring
  have hsumB : |∑ k ∈ Finset.Icc 1 N, B k| ≤ 36 * (N * √(N : ℝ)) * Z3 := by
    calc |∑ k ∈ Finset.Icc 1 N, B k| ≤ ∑ k ∈ Finset.Icc 1 N, |B k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, 36 * (N * √(N : ℝ)) * ((cK k : ℝ) / (k * √(k : ℝ))) := Finset.sum_le_sum hBk
      _ = 36 * (N * √(N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k * √(k : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 36 * (N * √(N : ℝ)) * Z3 := by
          gcongr
          exact summable_c_three_halves.sum_le_tsum _ (fun k _ => by positivity)
  -- the tail
  have htail0 : 0 ≤ Z2 - ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k : ℝ) ^ 2 := by
    rw [sub_nonneg]
    exact summable_c_two.sum_le_tsum _ (fun k _ => by positivity)
  have htail := tail_le N hN
  have hNN : (N : ℝ) ^ 2 / √(N : ℝ) = N * √(N : ℝ) := by
    have hs : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0
    field_simp
    nlinarith
  have hT3 : |H * (N : ℝ) ^ 2 * (Z2 - ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k : ℝ) ^ 2)| ≤ 1 / 2 * (N * √(N : ℝ)) * Z3 := by
    rw [abs_of_nonneg (by positivity)]
    calc H * (N : ℝ) ^ 2 * (Z2 - ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k : ℝ) ^ 2) ≤ H * (N : ℝ) ^ 2 * (Z3 / √(N : ℝ)) := by
          gcongr
      _ = H * ((N : ℝ) ^ 2 / √(N : ℝ)) * Z3 := by ring
      _ = H * (N * √(N : ℝ)) * Z3 := by rw [hNN]
      _ ≤ 1 / 2 * (N * √(N : ℝ)) * Z3 := by gcongr
  calc |∑ k ∈ Finset.Icc 1 N, B k - H * (N : ℝ) ^ 2 * (Z2 - ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k : ℝ) ^ 2)|
        ≤ |∑ k ∈ Finset.Icc 1 N, B k| + |H * (N : ℝ) ^ 2 * (Z2 - ∑ k ∈ Finset.Icc 1 N, (cK k : ℝ) / (k : ℝ) ^ 2)| :=
          abs_sub _ _
    _ ≤ 36 * (N * √(N : ℝ)) * Z3 + 1 / 2 * (N * √(N : ℝ)) * Z3 := add_le_add hsumB hT3
    _ ≤ 37 * Z3 * N * √(N : ℝ) := by
        have : 0 ≤ (N : ℝ) * √(N : ℝ) * Z3 := by positivity
        nlinarith

/-! ### Over the ideals of norm at most `X` -/

/-- **`|Σ_{𝔫 ≠ 0, N𝔫 ≤ X} σ(𝔫) − (2π⁴ log φ/375) X²| ≤ K X √X`** for every real `X ≥ 1`. -/
theorem sigma_partial_error : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X →
    |∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ) - 2 * π ^ 4 * Real.log goldenRatio / 375 * X ^ 2| ≤ K * X * √X := by
  obtain ⟨K, hK, hb⟩ := zcoef_partial_error
  set L := 2 * π ^ 4 * Real.log goldenRatio / 375 with hL
  have hL0 : 0 ≤ L := by have := Real.log_pos one_lt_goldenRatio; positivity
  refine ⟨K + 2 * L, by positivity, fun X hX => ?_⟩
  set N := ⌊X⌋₊ with hN
  have hX0 : 0 ≤ X := by linarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hXN : X < N + 1 := Nat.lt_floor_add_one X
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsX : 1 ≤ √X := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hX
  have hs : (∑ I ∈ idealsLe N, (sigD I : ℝ)) = ∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ) := by
    rw [← Nat.cast_sum, sum_idealsLe, Nat.cast_sum]
  rw [hs]
  have h1 := hb N
  have h2 : |L * (N : ℝ) ^ 2 - L * X ^ 2| ≤ 2 * L * X * √X := by
    rw [abs_sub_comm, show L * X ^ 2 - L * (N : ℝ) ^ 2 = L * ((X - N) * (X + N)) by ring, abs_of_nonneg (by
      have : 0 ≤ X - N := by linarith
      positivity)]
    calc L * ((X - N) * (X + N)) ≤ L * (1 * (2 * X)) := by
          gcongr <;> linarith
      _ = 2 * L * X * 1 := by ring
      _ ≤ 2 * L * X * √X := by gcongr
  have h3 : K * N * √(N : ℝ) ≤ K * X * √X := by
    gcongr
  calc |∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ) - L * X ^ 2|
        = |(∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ) - L * (N : ℝ) ^ 2) + (L * (N : ℝ) ^ 2 - L * X ^ 2)| := by
          congr 1; ring
    _ ≤ |∑ m ∈ Finset.Icc 1 N, (zcoef m : ℝ) - L * (N : ℝ) ^ 2| + |L * (N : ℝ) ^ 2 - L * X ^ 2| := abs_add_le _ _
    _ ≤ K * X * √X + 2 * L * X * √X := add_le_add (h1.trans h3) h2
    _ = (K + 2 * L) * X * √X := by ring

/-- **`Σ_{𝔫 ≠ 0, N𝔫 ≤ X} σ(𝔫) − (2π⁴ log φ/375) X² = O(X^{3/2})`.** -/
theorem sigma_partial_isBigO :
    (fun X : ℝ => ∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ) - 2 * π ^ 4 * Real.log goldenRatio / 375 * X ^ 2) =O[atTop]
      (fun X : ℝ => X ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, _, hb⟩ := sigma_partial_error
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX0 : 0 ≤ X := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX0 _), rpow_three_halves X hX0]
  calc _ ≤ K * X * √X := hb X hX
    _ = K * (X * √X) := by ring

/-- **The icosians over the ideals of norm at most `X`**: `|Σ_{N𝔫 ≤ X} #T(ν_𝔫) − (16π⁴ log φ/25) X²| ≤ K X √X`. -/
theorem icosian_partial_error : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X →
    |∑ I ∈ idealsLe ⌊X⌋₊, ((Tn (gen I)).card : ℝ) - 16 * π ^ 4 * Real.log goldenRatio / 25 * X ^ 2| ≤ K * X * √X := by
  obtain ⟨K, hK, hb⟩ := sigma_partial_error
  refine ⟨120 * K, by positivity, fun X hX => ?_⟩
  have hs : ∑ I ∈ idealsLe ⌊X⌋₊, ((Tn (gen I)).card : ℝ) = 120 * ∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    rw [count_gen I (mem_idealsLe.1 hI).1]
    push_cast
    ring
  rw [hs, show 120 * ∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ) - 16 * π ^ 4 * Real.log goldenRatio / 25 * X ^ 2 =
      120 * (∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ) - 2 * π ^ 4 * Real.log goldenRatio / 375 * X ^ 2) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
  calc 120 * |∑ I ∈ idealsLe ⌊X⌋₊, (sigD I : ℝ) - 2 * π ^ 4 * Real.log goldenRatio / 375 * X ^ 2| ≤ 120 * (K * X * √X) := by
        gcongr; exact hb X hX
    _ = 120 * K * X * √X := by ring

end RH.GoldenLadder

end
