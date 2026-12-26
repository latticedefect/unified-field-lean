import Vendor.Whole.Dec26.CurveExplicit.Lower
import Vendor.Whole.Dec26.CurveExplicit.InputRiesz

/-!
# The square-root prime sum of an elliptic curve over `ℚ`, with no hypothesis (2026-12-26)

For every elliptic curve `E` over `ℚ`, with `Λ_E` its von Mangoldt coefficients (`curveVM E`, `Coefficients.lean`:
`Λ_E(p^k) = (α_p^k + β_p^k) log p` for the roots of Mathlib's local polynomial `1 − a_p X + d_p X²`, and **`Λ_E(p) = a_p log p`
at every prime**, `a_p = E.LFunction p`, `curveVM_prime`):

* **`explicitInput_curve`**: `F(u) = L(E, u + ½)` with `c(n) = Λ_E(n)/√n` is an `ExplicitInput` (`InputZeros.lean`): entire
  (`differentiable_curveF`), `F(0) = L(E, ½) ≠ 0` and `F(1) ≠ 0` (`curveF_zero_ne`, `curveF_one_ne`), `‖F(u)‖ ≤ C (1 + ‖u‖)²` on
  `Re u ≥ −½` (`curveF_growth`, `Growth.lean`), `‖F(2 + it)‖ ≥ e^{−M}` (`curveF_lower`), every zero with `Re ρ > −½` on
  `Re ρ = ½` (`curveF_zero_re`: the tree's Riemann hypothesis for `L(E, s)`, `RH.DensityFunctional.curveL_zero_re_eq_one`), and
  `F′/F = −Σ c(n) n^{−u}` on `Re u > 1` (`logDeriv_curveF`, `Lower.lean`).
* **`curve_primeSum_bound`**: `‖Σ_{n ≤ x} Λ_E(n)/√n‖ ≤ C √x log² x` for `x ≥ 2` (`ExplicitInput.primeSum_bound_real`,
  `InputRiesz.lean`).
* **`curve_vonMangoldt_sum_bound`**: `‖Σ_{n ≤ x} Λ_E(n)‖ ≤ C x log² x`, by Abel summation
  (`Σ_{k ≤ N} √k c(k) = √N S(N) − Σ_{n < N} (√(n + 1) − √n) S(n)`, `abel_sqrt`).
* **`curve_trace_sum_bound`**: `|Σ_{p ≤ x} a_p log p| ≤ C x log² x`: the prime powers `p^k ≤ x`, `k ≥ 2`, number at most
  `√x · 2 log x` (`card_higher_powers_le`; `RH.PrimeLayer.natLog_le_two_log`, `RH.PrimeLayer.primePow_eq`) and each weighs at most
  `2 √x log x` (`norm_curveVM_le`).

No hypothesis: the zeros input is the Riemann hypothesis for `L(E, s)`, which the tree proves (OpenAI's `EllipticRank.arithmetic`).
The central zero `s = 1`, of order the rank of `E(ℚ)` (`RH.DensityFunctional.order_curveL_eq_finrank`), is a zero on the line and
costs `O(√x)`.

**Triviality check.** The coefficients are the curve's own: `Λ_E(p) = a_p log p` at every prime (`curveVM_prime`), the values at
prime powers from Mathlib's local polynomials, nothing defined from the bound. The bounds beat the trivial ones: Hasse alone gives
`‖Σ_{n ≤ x} Λ_E(n)/√n‖ ≤ Σ 2 log n ≈ 2x log x` and `|Σ_{p ≤ x} a_p log p| ≤ Σ 2√p log p ≈ (4/3) x^{3/2} log x`; here they are
`√x log² x` and `x log² x`, square-root cancellation in the signs of `a_p`. The statements are about every elliptic curve over `ℚ`,
which exist (`RH.DensityFunctional.isElliptic_fermatCubic`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveExplicit

open Complex

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-! ## 1. The curve is an `ExplicitInput` -/

/-- **`L(E, u + ½)` with `Λ_E(n)/√n` is an `ExplicitInput`**, with no hypothesis. -/
theorem explicitInput_curve : ExplicitInput (curveF E) (curveC E) where
  diff := differentiable_curveF E
  one_ne := curveF_one_ne E
  zero_ne := curveF_zero_ne E
  growth := curveF_growth E
  lower := curveF_lower E
  onLine := fun _ hρ h0 => curveF_zero_re E hρ h0
  summable := lseriesSummable_curveC E (by simp; norm_num)
  logDeriv_eq := fun _ hu => logDeriv_curveF E (by linarith)

/-! ## 2. The normalised prime sum -/

/-- **The square-root prime sum of an elliptic curve over `ℚ`**: `‖Σ_{n ≤ x} Λ_E(n)/√n‖ ≤ C √x log² x` for `x ≥ 2`. -/
theorem curve_primeSum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, curveVM E n / ((√(n : ℝ) : ℝ) : ℂ)‖ ≤ C * Real.sqrt x * Real.log x ^ 2 :=
  (explicitInput_curve E).primeSum_bound_real

/-! ## 3. Abel summation -/

/-- `S(n) = Σ_{k ≤ n} c(k)`. -/
def partialC (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, curveC E k

omit [E.IsElliptic] in
/-- **Abel summation**: `Σ_{k ≤ N} √k c(k) = √N S(N) − Σ_{n < N} (√(n + 1) − √n) S(n)`. -/
theorem abel_sqrt (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((√(k : ℝ) : ℝ) : ℂ) * curveC E k =
      ((√(N : ℝ) : ℝ) : ℂ) * partialC E N -
        ∑ n ∈ Finset.range N, (((√((n + 1 : ℕ) : ℝ) - √(n : ℝ) : ℝ)) : ℂ) * partialC E n := by
  induction N with
  | zero => simp [partialC]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    simp only [partialC]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    push_cast
    ring

omit [E.IsElliptic] in
/-- `Λ_E(k) = √k c(k)`. -/
theorem curveVM_eq_sqrt_mul (k : ℕ) : curveVM E k = ((√(k : ℝ) : ℝ) : ℂ) * curveC E k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [curveVM_zero]
  have hs : ((√(k : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne'
  rw [curveC]
  field_simp

/-- **`‖Σ_{n ≤ x} Λ_E(n)‖ ≤ C x log² x`** for `x ≥ 2`. -/
theorem curve_vonMangoldt_sum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, curveVM E n‖ ≤ C * x * Real.log x ^ 2 := by
  obtain ⟨C, hC, hB⟩ := (explicitInput_curve E).primeSum_bound
  -- `‖S(n)‖ ≤ C √n log² n` for every `n`
  have hS : ∀ n : ℕ, ‖partialC E n‖ ≤ C * Real.sqrt n * Real.log n ^ 2 := by
    intro n
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [partialC]
      · simp [partialC, curveC, curveVM_one]
    · exact hB n hn
  refine ⟨2 * C, by positivity, fun x hx => ?_⟩
  set N := ⌊x⌋₊ with hN
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set K := C * Real.sqrt N * Real.log N ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hSn : ∀ n ≤ N, ‖partialC E n‖ ≤ K := by
    intro n hn
    refine (hS n).trans ?_
    have h1 : Real.sqrt n ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have h2 : Real.log n ^ 2 ≤ Real.log N ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp; positivity
      · have h3 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
        exact pow_le_pow_left₀ h3 (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn)) 2
    calc C * Real.sqrt n * Real.log n ^ 2 = C * (Real.sqrt n * Real.log n ^ 2) := by ring
      _ ≤ C * (Real.sqrt N * Real.log N ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)) hC
      _ = K := by rw [hK]; ring
  have hsum : ∑ n ∈ Finset.Icc 1 N, curveVM E n = ∑ k ∈ Finset.Icc 1 N, ((√(k : ℝ) : ℝ) : ℂ) * curveC E k :=
    Finset.sum_congr rfl fun k _ => curveVM_eq_sqrt_mul E k
  have htel : ∑ n ∈ Finset.range N, (√((n + 1 : ℕ) : ℝ) - √(n : ℝ)) = √(N : ℝ) := by
    rw [Finset.sum_range_sub (fun n => √(n : ℝ)) N]; simp
  have hdiff : ∀ n : ℕ, 0 ≤ √((n + 1 : ℕ) : ℝ) - √(n : ℝ) := fun n =>
    sub_nonneg.2 (Real.sqrt_le_sqrt (by push_cast; linarith))
  have hrest : ‖∑ n ∈ Finset.range N, (((√((n + 1 : ℕ) : ℝ) - √(n : ℝ) : ℝ)) : ℂ) * partialC E n‖ ≤
      √(N : ℝ) * K := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range N, ‖(((√((n + 1 : ℕ) : ℝ) - √(n : ℝ) : ℝ)) : ℂ) * partialC E n‖
        ≤ ∑ n ∈ Finset.range N, (√((n + 1 : ℕ) : ℝ) - √(n : ℝ)) * K := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff n)]
          exact mul_le_mul_of_nonneg_left (hSn n (Finset.mem_range.1 hn).le) (hdiff n)
      _ = √(N : ℝ) * K := by rw [← Finset.sum_mul, htel]
  have hmain : ‖∑ n ∈ Finset.Icc 1 N, curveVM E n‖ ≤ 2 * C * N * Real.log N ^ 2 := by
    rw [hsum, abel_sqrt]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖((√(N : ℝ) : ℝ) : ℂ) * partialC E N‖ ≤ √(N : ℝ) * K := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hSn N le_rfl) (Real.sqrt_nonneg _)
    have hsq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
    calc _ ≤ √(N : ℝ) * K + √(N : ℝ) * K := add_le_add h1 hrest
      _ = 2 * C * (√(N : ℝ) * √(N : ℝ)) * Real.log N ^ 2 := by rw [hK]; ring
      _ = 2 * C * N * Real.log N ^ 2 := by rw [hsq]
  refine hmain.trans ?_
  have hl : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) hNx
  have hl2 : Real.log N ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hlogN hl 2
  calc 2 * C * N * Real.log N ^ 2 = 2 * C * ((N : ℝ) * Real.log N ^ 2) := by ring
    _ ≤ 2 * C * (x * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hNx hl2 (by positivity) (by linarith)) (by positivity)
    _ = 2 * C * x * Real.log x ^ 2 := by ring

/-! ## 4. The primes alone -/

/-- **The prime powers `p^k ≤ N` with `k ≥ 2` number at most `√N · 2 log N`.** -/
theorem card_higher_powers_le {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter fun n => IsPrimePow n ∧ ¬n.Prime).card : ℝ) ≤ √(N : ℝ) * (2 * Real.log N) := by
  classical
  set S := (Finset.Icc 1 N).filter fun n => IsPrimePow n ∧ ¬n.Prime with hS
  have hcard : S.card ≤ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.log 2 N)).card := by
    refine Finset.card_le_card_of_injOn (fun n => (n.minFac, n.factorization n.minFac)) ?_ ?_
    · intro n hn
      rw [hS, Finset.coe_filter] at hn
      obtain ⟨hnI, hpp, hnp⟩ := hn
      have hnN : n ≤ N := (Finset.mem_Icc.1 hnI).2
      have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
      have heq := RH.PrimeLayer.primePow_eq hpp
      set p := n.minFac
      set k := n.factorization p
      have hk2 : 2 ≤ k := by
        by_contra hk
        interval_cases k
        · rw [pow_zero] at heq; exact hpp.ne_one heq.symm
        · rw [pow_one] at heq; exact hnp (heq ▸ hp)
      have hpk : p * p ≤ n := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
          _ = n := heq
      have h2k : 2 ^ k ≤ N := (Nat.pow_le_pow_left hp.two_le k).trans (heq.le.trans hnN)
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
      exact ⟨⟨hp.one_lt.le, Nat.le_sqrt.2 (hpk.trans hnN)⟩,
        ⟨le_trans one_le_two hk2, Nat.le_log_of_pow_le (by norm_num) h2k⟩⟩
    · intro n₁ hn₁ n₂ hn₂ h
      rw [hS, Finset.coe_filter] at hn₁ hn₂
      have e1 := RH.PrimeLayer.primePow_eq hn₁.2.1
      have e2 := RH.PrimeLayer.primePow_eq hn₂.2.1
      simp only [Prod.mk.injEq] at h
      rw [← e1, ← e2, h.2, h.1]
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at hcard
  have h1 : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have h2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := RH.PrimeLayer.natLog_le_two_log hN
  calc (S.card : ℝ) ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by push_cast; ring
    _ ≤ √(N : ℝ) * (2 * Real.log N) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The prime powers that are not primes weigh at most `4 N log² N`. -/
theorem norm_nonprime_le {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n.Prime), curveVM E n‖ ≤ 4 * N * Real.log N ^ 2 := by
  classical
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hfilt : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n.Prime), curveVM E n =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬n.Prime), curveVM E n := by
    rw [← Finset.sum_filter_of_ne (p := fun n => IsPrimePow n)
      (fun n _ hne => by by_contra h; exact hne (curveVM_of_not E h)), Finset.filter_filter]
    congr 1
    ext n
    simp [and_comm]
  rw [hfilt]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬n.Prime),
      ‖curveVM E n‖ ≤ 2 * √(N : ℝ) * Real.log N := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    refine (norm_curveVM_le E n).trans ?_
    have h1 : √(n : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnN)
    have h2 : Real.log n ≤ Real.log N := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
    have h3 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    calc 2 * √(n : ℝ) * Real.log n ≤ 2 * √(N : ℝ) * Real.log N := by gcongr
      _ = 2 * √(N : ℝ) * Real.log N := rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc := card_higher_powers_le hN
  have hsq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  calc (((Finset.Icc 1 N).filter fun n => IsPrimePow n ∧ ¬n.Prime).card : ℝ) * (2 * √(N : ℝ) * Real.log N)
      ≤ (√(N : ℝ) * (2 * Real.log N)) * (2 * √(N : ℝ) * Real.log N) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 4 * (√(N : ℝ) * √(N : ℝ)) * Real.log N ^ 2 := by ring
    _ = 4 * N * Real.log N ^ 2 := by rw [hsq]

/-- **`|Σ_{p ≤ x} a_p log p| ≤ C x log² x`** for `x ≥ 2`, `a_p = E.LFunction p` the coefficient of Mathlib's `L`-function. -/
theorem curve_trace_sum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (E.LFunction p : ℝ) * Real.log p| ≤ C * x * Real.log x ^ 2 := by
  classical
  obtain ⟨C, hC, hB⟩ := curve_vonMangoldt_sum_bound E
  refine ⟨C + 4, by positivity, fun x hx => ?_⟩
  set N := ⌊x⌋₊ with hN
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hcast : ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (E.LFunction p : ℝ) * Real.log p : ℝ) : ℂ) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, curveVM E p := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [curveVM_prime E (Finset.mem_filter.1 hp).2, Complex.ofReal_mul, Complex.ofReal_intCast]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (curveVM E)
  have hnp := norm_nonprime_le E (by omega : 1 ≤ N)
  have htot := hB x hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  have heq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, curveVM E p =
      ∑ n ∈ Finset.Icc 1 N, curveVM E n - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n.Prime), curveVM E n := by
    rw [← hsplit]; ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  have hl : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) hNx
  have hl2 : Real.log N ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hlogN hl 2
  have h4 : 4 * (N : ℝ) * Real.log N ^ 2 ≤ 4 * x * Real.log x ^ 2 := by
    have := mul_le_mul hNx hl2 (by positivity) (by linarith)
    nlinarith
  calc ‖∑ n ∈ Finset.Icc 1 N, curveVM E n‖ + ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n.Prime), curveVM E n‖
      ≤ C * x * Real.log x ^ 2 + 4 * x * Real.log x ^ 2 := add_le_add htot (hnp.trans h4)
    _ = (C + 4) * x * Real.log x ^ 2 := by ring

end RH.CurveExplicit

end

#print axioms RH.CurveExplicit.explicitInput_curve
#print axioms RH.CurveExplicit.curve_primeSum_bound
#print axioms RH.CurveExplicit.abel_sqrt
#print axioms RH.CurveExplicit.curve_vonMangoldt_sum_bound
#print axioms RH.CurveExplicit.card_higher_powers_le
#print axioms RH.CurveExplicit.curve_trace_sum_bound
