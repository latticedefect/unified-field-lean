import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.SingSeries

/-!
# `𝔖_q(h) = H_h(1) = Σ_i b_i(h)`

Lichtman, p. 2: "`Σ_j j [z^j] A_h(z) = A_h′(1) = −H_h(1) = −𝔖_q(h)`". Here `H_h(1)` is the sum of the coefficients
`b_i(h) = Σ_{j ≤ i} a_j(h)` of `H_h`, and the identification with the Euler product runs through the truncations
`G_N = Π_{deg P ≤ N} L_P` (`aPoly · ePoly`): `G_N(1) = Π_{deg P ≤ N} singFactor h P · Π_{deg P ≤ N} (1 − |P|^{−(N+1)})`
(**`eval_one_locPoly`**), the second product tends to `1`, and `G_N(1)` differs from `Σ_{i ≤ N} b_i` by the coefficients of
degree `> N`, which are `O(q^{−N/2})`.

* **`summable_bSum`**: `i ↦ b_i(h)` is summable.
* **`singSeries_eq_tsum`**: `𝔖_q(h) = Σ_i b_i(h)` for `h ≠ 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset Filter Topology

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `b_i(h) = Σ_{j ≤ i} a_j(h)`, the coefficients of `H_h`. -/
def bSum (F : Type) [Field F] [Fintype F] [DecidableEq F] (i : ℕ) (h : F[X]) : ℝ :=
  ∑ j ∈ range (i + 1), aSum F j h

/-- The constant of the coefficient bound: `θ^{−ω(h)} e^{4/θ²}`. -/
def bConst (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : F[X]) : ℝ :=
  (thetaQ F)⁻¹ ^ (primeDivisors h).card * Real.exp (4 / thetaQ F ^ 2)

theorem bConst_nonneg (h : F[X]) : 0 ≤ bConst F h := by
  have := thetaQ_pos (F := F); unfold bConst; positivity

theorem abs_bSum_le' {h : F[X]} (hh : h ≠ 0) (i : ℕ) : |bSum F i h| ≤ bConst F h * (sqrtQ F)⁻¹ ^ i :=
  abs_bSum_le hh i

theorem summable_bSum {h : F[X]} (hh : h ≠ 0) : Summable fun i => bSum F i h := by
  have hs := one_lt_sqrtQ (F := F)
  have hg : Summable fun i : ℕ => bConst F h * (sqrtQ F)⁻¹ ^ i :=
    (summable_geometric_of_lt_one (inv_pos.2 sqrtQ_pos).le (inv_lt_one_of_one_lt₀ hs)).mul_left _
  exact Summable.of_norm_bounded hg fun i => by rw [Real.norm_eq_abs]; exact abs_bSum_le' hh i

/-- The coefficients of `G_N` in every degree: `|[Xᵏ] G_N| ≤ θ^{−ω(h)} e^{4/θ²} q^{−k/2}`. -/
theorem abs_coeff_G_le {N : ℕ} (hN : 2 ≤ N) {h : F[X]} (hh : h ≠ 0) (k : ℕ) :
    |(∏ P ∈ primesUpTo F N, locPoly N h P).coeff k| ≤ bConst F h * (sqrtQ F)⁻¹ ^ k := by
  have hs0 := sqrtQ_pos (F := F)
  have hM := maj_prod (primesUpTo F N) (locPoly N h) (locMaj N h) (fun P _ => maj_locPoly N h P)
  have hc := coeff_le_eval hM hs0 k
  rw [eval_prod] at hc
  have hp := prod_eval_locMaj_le hN hh
  have hsk : 0 < sqrtQ F ^ k := pow_pos hs0 k
  have hinv : (sqrtQ F)⁻¹ ^ k = (sqrtQ F ^ k)⁻¹ := inv_pow _ _
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hsk]
  exact hc.trans hp

theorem coeff_G_eq {N i : ℕ} (hiN : i ≤ N) (h : F[X]) :
    (∏ P ∈ primesUpTo F N, locPoly N h P).coeff i = bSum F i h := by
  rw [← aPoly_mul_ePoly_eq, coeff_aPoly_mul_ePoly hiN h, bSum]

/-- **The value at `1` of a local factor**: `L_P(1) = singFactor h P · (1 − |P|^{−(N+1)})`. -/
theorem eval_one_locPoly (N : ℕ) (h : F[X]) {P : F[X]} (hd : 1 ≤ P.natDegree) :
    (locPoly N h P).eval 1 = singFactor h P * (1 - (Qr P)⁻¹ ^ (N + 1)) := by
  classical
  have hQ2 := two_le_Qr (F := F) hd
  have hQ0 : Qr P ≠ 0 := by linarith
  have hx1 : (Qr P)⁻¹ ≠ 1 := by
    intro e; have := congrArg (·⁻¹) e; simp only [inv_inv, inv_one] at this; linarith
  have hE : (ePart N P).eval 1 = (1 - (Qr P)⁻¹ ^ (N + 1)) / (1 - (Qr P)⁻¹) := by
    simp only [ePart, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    rw [geom_sum_eq hx1]
    rw [div_eq_div_iff (sub_ne_zero.2 hx1) (sub_ne_zero.2 (Ne.symm hx1))]
    ring
  have h1x : 1 - (Qr P)⁻¹ ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hpn : polyNorm P = Qr P := rfl
  rw [locPoly, eval_mul, hE]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  unfold singFactor aCoef
  by_cases hdvd : P ∣ h
  · rw [if_pos hdvd, if_pos hdvd, hpn]
    field_simp
    ring
  · rw [if_neg hdvd, if_neg hdvd, hpn]
    have hQ1 : Qr P - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- `1 − Σ xᵢ ≤ Π (1 − xᵢ)` for `0 ≤ xᵢ ≤ 1`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have iha := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hxa0 := h0 a (mem_insert_self _ _)
    have hxa1 := h1 a (mem_insert_self _ _)
    have hsum0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
      mul_le_mul_of_nonneg_left iha (by linarith)
    nlinarith

/-- **`Π_{deg P ≤ N} (1 − |P|^{−(N+1)}) → 1`.** -/
theorem tendsto_prod_one_sub :
    Tendsto (fun N => ∏ P ∈ primesUpTo F N, (1 - (Qr P)⁻¹ ^ (N + 1))) atTop (𝓝 1) := by
  have hq2 := two_le_card (F := F)
  have hqi : (Fintype.card F : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqi0 : 0 ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  have hx : ∀ N, ∀ P ∈ primesUpTo F N, 0 ≤ (Qr P)⁻¹ ^ (N + 1) ∧ (Qr P)⁻¹ ^ (N + 1) ≤ 1 := by
    intro N P hP
    have hd := natDegree_pos_of_monic_irreducible (mem_primesUpTo.1 hP).1 (mem_primesUpTo.1 hP).2.1
    have hQ2 := two_le_Qr (F := F) hd
    refine ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
  -- `Σ_{deg P ≤ N} |P|^{−(N+1)} ≤ θ⁻¹ q^{−(N−1)}`
  have hbound : ∀ N, 1 ≤ N → ∑ P ∈ primesUpTo F N, (Qr P)⁻¹ ^ (N + 1) ≤
      (thetaQ F)⁻¹ * (Fintype.card F : ℝ)⁻¹ ^ (N - 1) := by
    intro N hN
    calc ∑ P ∈ primesUpTo F N, (Qr P)⁻¹ ^ (N + 1)
        ≤ ∑ P ∈ primesUpTo F N, (sqrtQ F)⁻¹ ^ (3 * P.natDegree) * (Fintype.card F : ℝ)⁻¹ ^ (N - 1) := by
          refine sum_le_sum fun P hP => ?_
          have hd := natDegree_pos_of_monic_irreducible (mem_primesUpTo.1 hP).1 (mem_primesUpTo.1 hP).2.1
          have hQ : Qr P = (sqrtQ F ^ P.natDegree) ^ 2 := Qr_eq P
          have hs := one_lt_sqrtQ (F := F)
          have hs0 := sqrtQ_pos (F := F)
          -- `Q^{−(N+1)} = Q^{−2} Q^{−(N−1)}`, `Q^{−2} = s^{−4d} ≤ s^{−3d}`, `Q^{−(N−1)} ≤ q^{−(N−1)}`
          have e : (Qr P)⁻¹ ^ (N + 1) = ((Qr P)⁻¹ ^ 2) * (Qr P)⁻¹ ^ (N - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [e]
          have hQq : (Qr P)⁻¹ ≤ (Fintype.card F : ℝ)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            calc (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ Qr P := pow_le_pow_right₀ (by linarith) hd
          have hQ2s : (Qr P)⁻¹ ^ 2 ≤ (sqrtQ F)⁻¹ ^ (3 * P.natDegree) := by
            rw [hQ]
            simp only [inv_pow]
            refine inv_anti₀ (by positivity) ?_
            rw [← pow_mul, ← pow_mul]
            exact pow_le_pow_right₀ hs.le (by omega)
          exact mul_le_mul hQ2s (pow_le_pow_left₀ (by positivity) hQq _) (by positivity) (by positivity)
      _ = (∑ P ∈ primesUpTo F N, (sqrtQ F)⁻¹ ^ (3 * P.natDegree)) * (Fintype.card F : ℝ)⁻¹ ^ (N - 1) := by
          rw [sum_mul]
      _ ≤ (thetaQ F)⁻¹ * (Fintype.card F : ℝ)⁻¹ ^ (N - 1) := by
          gcongr; exact sum_primes_le N
  have hlim : Tendsto (fun N : ℕ => (thetaQ F)⁻¹ * (Fintype.card F : ℝ)⁻¹ ^ (N - 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hqi0 hqi).comp (tendsto_sub_atTop_nat 1)
    simpa using h0.const_mul (thetaQ F)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N => 1 - (thetaQ F)⁻¹ * (Fintype.card F : ℝ)⁻¹ ^ (N - 1))
    (h := fun _ => 1) ?_ tendsto_const_nhds ?_ ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact le_trans (by linarith [hbound N hN]) (one_sub_sum_le_prod _ _ (fun P hP => (hx N P hP).1)
      (fun P hP => (hx N P hP).2))
  · filter_upwards with N
    exact prod_le_one (fun P hP => by linarith [(hx N P hP).2]) (fun P hP => by linarith [(hx N P hP).1])

/-- `G_N(1)` is the partial sum `Σ_{i ≤ N} b_i` up to `θ^{−ω} e^{4/θ²} q^{−(N+1)/2}/θ`. -/
theorem abs_eval_one_G_sub_le {N : ℕ} (hN : 2 ≤ N) {h : F[X]} (hh : h ≠ 0) :
    |(∏ P ∈ primesUpTo F N, locPoly N h P).eval 1 - ∑ i ∈ range (N + 1), bSum F i h| ≤
      bConst F h * (sqrtQ F)⁻¹ ^ (N + 1) * (thetaQ F)⁻¹ := by
  set G := ∏ P ∈ primesUpTo F N, locPoly N h P with hGdef
  have hD : G.natDegree < max G.natDegree N + 1 := by omega
  have hev : G.eval 1 = ∑ k ∈ range (max G.natDegree N + 1), G.coeff k := by
    rw [eval_eq_sum_range' hD]; simp
  have hsplit : ∑ k ∈ range (max G.natDegree N + 1), G.coeff k =
      ∑ k ∈ range (N + 1), G.coeff k + ∑ k ∈ Ico (N + 1) (max G.natDegree N + 1), G.coeff k :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  have hlow : ∑ k ∈ range (N + 1), G.coeff k = ∑ i ∈ range (N + 1), bSum F i h :=
    sum_congr rfl fun k hk => coeff_G_eq (by rw [mem_range] at hk; omega) h
  rw [hev, hsplit, hlow, add_sub_cancel_left]
  calc |∑ k ∈ Ico (N + 1) (max G.natDegree N + 1), G.coeff k|
      ≤ ∑ k ∈ Ico (N + 1) (max G.natDegree N + 1), |G.coeff k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico (N + 1) (max G.natDegree N + 1), bConst F h * (sqrtQ F)⁻¹ ^ k :=
        sum_le_sum fun k _ => abs_coeff_G_le hN hh k
    _ = bConst F h * ∑ k ∈ Ico (N + 1) (max G.natDegree N + 1), (sqrtQ F)⁻¹ ^ k := by rw [mul_sum]
    _ ≤ bConst F h * ((sqrtQ F)⁻¹ ^ (N + 1) / (1 - (sqrtQ F)⁻¹)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (inv_pos.2 sqrtQ_pos).le
          (inv_lt_one_of_one_lt₀ one_lt_sqrtQ)) (bConst_nonneg h)
    _ = bConst F h * (sqrtQ F)⁻¹ ^ (N + 1) * (thetaQ F)⁻¹ := by rw [div_eq_mul_inv, ← mul_assoc]

/-- **`𝔖_q(h) = Σ_i b_i(h)`** for `h ≠ 0`: the Euler product is `H_h(1)`. -/
theorem singSeries_eq_tsum {h : F[X]} (hh : h ≠ 0) : singSeries F h = ∑' i, bSum F i h := by
  have hsum := (summable_bSum hh).hasSum
  have hpart : Tendsto (fun N => ∑ i ∈ range (N + 1), bSum F i h) atTop (𝓝 (∑' i, bSum F i h)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun N : ℕ => bConst F h * (sqrtQ F)⁻¹ ^ (N + 1) * (thetaQ F)⁻¹) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 (sqrtQ_pos (F := F))).le
      (inv_lt_one_of_one_lt₀ one_lt_sqrtQ)).comp (tendsto_add_atTop_nat 1)
    simpa using (h0.const_mul (bConst F h)).mul_const (thetaQ F)⁻¹
  have hG1 : Tendsto (fun N => (∏ P ∈ primesUpTo F N, locPoly N h P).eval 1) atTop
      (𝓝 (∑' i, bSum F i h)) := by
    have hdiff : Tendsto (fun N => (∏ P ∈ primesUpTo F N, locPoly N h P).eval 1 -
        ∑ i ∈ range (N + 1), bSum F i h) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [Real.norm_eq_abs]; exact abs_eval_one_G_sub_le hN hh
    simpa using hdiff.add hpart
  have hG2 : Tendsto (fun N => (∏ P ∈ primesUpTo F N, locPoly N h P).eval 1) atTop
      (𝓝 (singSeries F h * 1)) := by
    have heq : ∀ N, (∏ P ∈ primesUpTo F N, locPoly N h P).eval 1 =
        (∏ P ∈ primesUpTo F N, singFactor h P) * ∏ P ∈ primesUpTo F N, (1 - (Qr P)⁻¹ ^ (N + 1)) := by
      intro N
      rw [eval_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun P hP => eval_one_locPoly N h
        (natDegree_pos_of_monic_irreducible (mem_primesUpTo.1 hP).1 (mem_primesUpTo.1 hP).2.1)
    simp_rw [heq]
    exact (tendsto_prod_singFactor hh).mul tendsto_prod_one_sub
  rw [mul_one] at hG2
  exact tendsto_nhds_unique hG2 hG1

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.summable_bSum
#print axioms RH.TwinEveryDegree.eval_one_locPoly
#print axioms RH.TwinEveryDegree.tendsto_prod_one_sub
#print axioms RH.TwinEveryDegree.singSeries_eq_tsum
