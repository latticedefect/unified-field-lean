import Vendor.Whole.Jan01.TwinParity.Reduce
import Vendor.Whole.Jan01.TwinParity.Truncate
import Vendor.Whole.Jan01.TwinParity.Affine

/-!
# `TwinParityZ`, from two-point Chowla

`Σ_{m < x} μ(m² − 1) = T((x − 1)/2)` (`sum_twin_level`); `|T K| ≤ Σ_{d, e ≤ D} |S(d, e, K)| + 4K/D + 2(D + 1)√(2K + 1)`
(`truncation`); each `S(d, e, K) = o(K)` (`S_div_tendsto_zero`, OpenAI's `LiouvilleLogSaving`). So `T K / K → 0`, and
`TwinParityZ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinParity

open Filter Finset Topology

/-- **The twin parity at even middles averages to zero.** -/
theorem T_div_tendsto_zero (h : OAI.TwoPointCorrelations.LiouvilleLogSaving) :
    Tendsto (fun K : ℕ => T K / K) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D : ℕ := ⌈12 / ε⌉₊ + 1 with hD
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have h4D : 4 / (D : ℝ) < ε / 3 := by
    have h1 : 12 / ε < D := by
      have := Nat.le_ceil (12 / ε)
      have h2 : ((⌈12 / ε⌉₊ : ℕ) : ℝ) + 1 = D := by rw [hD]; push_cast; ring
      linarith
    rw [div_lt_iff₀ hDpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  -- the main term, term by term
  have hterm : ∀ d ∈ Icc 1 D, ∀ e ∈ Icc 1 D, Tendsto (fun K : ℕ =>
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * (S d e K / K)) atTop (nhds 0) :=
    fun d hd e he => by
      simpa using (S_div_tendsto_zero h d e (mem_Icc.1 hd).1 (mem_Icc.1 he).1).const_mul
        ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ))
  have hsum : Tendsto (fun K : ℕ => ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * (S d e K / K)) atTop (nhds 0) := by
    have := tendsto_finsetSum (Icc 1 D) (fun d hd => tendsto_finsetSum (Icc 1 D) (fun e he => hterm d hd e he))
    simpa using this
  -- the square-root term
  have hG : Tendsto (fun K : ℕ => 2 * ((D : ℝ) + 1) * Real.sqrt (2 * K + 1) / K) atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℕ => (Real.sqrt (K : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := h1.const_mul (4 * ((D : ℝ) + 1))
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun K => by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hs : Real.sqrt (2 * K + 1) ≤ 2 * Real.sqrt K := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    have hKs : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt (by linarith)).symm
    calc 2 * ((D : ℝ) + 1) * Real.sqrt (2 * K + 1) / K ≤ 2 * ((D : ℝ) + 1) * (2 * Real.sqrt K) / K := by gcongr
      _ = 4 * ((D : ℝ) + 1) * Real.sqrt K / (Real.sqrt K * Real.sqrt K) := by rw [← hKs]; ring
      _ = 4 * ((D : ℝ) + 1) * (Real.sqrt (K : ℝ))⁻¹ := by field_simp
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hsum (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hG (ε / 3) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun K hK => ?_⟩
  have hK1 : N₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK2 : N₂ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK3 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK3
  have hA := hN₁ K hK1
  have hB := hN₂ K hK2
  rw [Real.dist_eq, sub_zero] at hA hB ⊢
  have htr := truncation D hD1 K
  set M := ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * S d e K with hMdef
  have hMK : M / K = ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * (S d e K / K) := by
    rw [hMdef, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [← hMK] at hA
  have hGnn : 0 ≤ 2 * ((D : ℝ) + 1) * Real.sqrt (2 * K + 1) / K := by positivity
  rw [abs_of_nonneg hGnn] at hB
  have hsplit : T K / K = (T K - M) / K + M / K := by field_simp; ring
  have h1 : |(T K - M) / K| ≤ 4 / (D : ℝ) + 2 * ((D : ℝ) + 1) * Real.sqrt (2 * K + 1) / K := by
    rw [abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    have : (4 / (D : ℝ) + 2 * ((D : ℝ) + 1) * Real.sqrt (2 * K + 1) / K) * K =
        4 * (K : ℝ) / D + 2 * ((D : ℝ) + 1) * Real.sqrt (2 * K + 1) := by field_simp
    rw [this]; exact htr
  calc |T K / K| = |(T K - M) / K + M / K| := by rw [hsplit]
    _ ≤ |(T K - M) / K| + |M / K| := abs_add_le _ _
    _ < ε := by linarith

/-- **`TwinParityZ`**: `(1/x) Σ_{m < x} μ(m² − 1) → 0`, from OpenAI's two-point Chowla. -/
theorem twinParityZ (h : OAI.TwoPointCorrelations.LiouvilleLogSaving) : RH.TwinPrime.TwinParityZ := by
  unfold RH.TwinPrime.TwinParityZ
  have hK : Tendsto (fun x : ℕ => (x - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b + 1, fun x hx => by omega⟩
  have hT := (T_div_tendsto_zero h).comp hK
  refine squeeze_zero_norm (fun x => ?_) ((tendsto_zero_iff_norm_tendsto_zero).1 hT)
  rw [sum_twin_level x]
  simp only [Function.comp, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos ((x - 1) / 2) with h0 | hpos
  · rw [h0]; simp [T]
  · have hK1 : (1 : ℝ) ≤ ((x - 1) / 2 : ℕ) := by exact_mod_cast hpos
    have hKx : (((x - 1) / 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast (by omega : (x - 1) / 2 ≤ x)
    rw [abs_div, abs_div, Nat.abs_cast, Nat.abs_cast]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hKx

#print axioms RH.TwinParity.T_div_tendsto_zero
#print axioms RH.TwinParity.twinParityZ

end RH.TwinParity
