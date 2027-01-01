import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LocalFactor

/-!
# The coefficients of `H_h` are `O(θ^{−ω(h)} q^{−i/2})`

Lichtman, p. 2: "On `|z| ≤ √q`, each factor at `P ∤ h` is `1 + O_q(|P|^{−3/2})`, and the factors at `P | h` contribute at most
`(1 − q^{−1/2})^{−ω(h)}` … Cauchy's bound now gives `[z^j] A_h(z) ≪_q q^{−j/2+o(n)}`." Here in coefficients: with `s = √q` and
`θ = 1 − 1/s`, each majorant at `s` is at most `1/θ` at `P ∣ h` and `1 + (4/θ) s^{−3 deg P}` at `P ∤ h`; the product over all
primes of degree `≤ N` is at most `θ^{−ω(h)} e^{4/θ²}`; so (**`abs_bSum_le`**)

`|b_i(h)| = |Σ_{j ≤ i} a_j(h)| ≤ θ^{−ω(h)} e^{4/θ²} q^{−i/2}` for every `h ≠ 0` and every `i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- `s = √q`. -/
abbrev sqrtQ : ℝ := Real.sqrt (Fintype.card F)

variable (F) in
/-- `θ = 1 − 1/√q`. -/
abbrev thetaQ : ℝ := 1 - (sqrtQ F)⁻¹

theorem two_le_card : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)

theorem sqrtQ_sq : sqrtQ F ^ 2 = Fintype.card F := Real.sq_sqrt (by positivity)

theorem one_lt_sqrtQ : 1 < sqrtQ F :=
  (Real.lt_sqrt zero_le_one).2 (by rw [one_pow]; linarith [two_le_card (F := F)])

theorem sqrtQ_pos : 0 < sqrtQ F := lt_trans zero_lt_one one_lt_sqrtQ

theorem thetaQ_pos : 0 < thetaQ F := by
  have h := one_lt_sqrtQ (F := F)
  have : (sqrtQ F)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  unfold thetaQ; linarith

theorem Qr_eq (P : F[X]) : Qr P = (sqrtQ F ^ P.natDegree) ^ 2 := by
  rw [Qr, ← sqrtQ_sq (F := F), ← pow_mul, ← pow_mul, mul_comm]

/-- `t = s^d ≥ s > 1` for `d ≥ 1`. -/
theorem sqrtQ_le_pow {d : ℕ} (hd : 1 ≤ d) : sqrtQ F ≤ sqrtQ F ^ d := by
  calc sqrtQ F = sqrtQ F ^ 1 := (pow_one _).symm
    _ ≤ sqrtQ F ^ d := pow_le_pow_right₀ one_lt_sqrtQ.le hd

/-- `Σ_{i < n} xⁱ ≤ 1/(1 − x)` for `0 ≤ x < 1`. -/
theorem geom_le {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ i ∈ range n, x ^ i ≤ (1 - x)⁻¹ := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hx h1
  rwa [← Finset.range_eq_Ico, pow_zero, one_div] at this

/-- At `P ∣ h`: the value of `E_P` at `√q` is at most `1/θ`. -/
theorem eval_ePart_le (N : ℕ) {P : F[X]} (hd : 1 ≤ P.natDegree) : (ePart N P).eval (sqrtQ F) ≤ (thetaQ F)⁻¹ := by
  set t := sqrtQ F ^ P.natDegree with ht
  have hs := one_lt_sqrtQ (F := F)
  have hts : sqrtQ F ≤ t := sqrtQ_le_pow hd
  have ht1 : 1 < t := lt_of_lt_of_le hs hts
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have hval : (ePart N P).eval (sqrtQ F) = ∑ m ∈ range (N + 1), t⁻¹ ^ m := by
    simp only [ePart, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine sum_congr rfl fun m _ => ?_
    rw [Qr_eq, pow_mul, ← ht, ← mul_pow]
    congr 1
    field_simp
  rw [hval]
  have hlt := geom_le (inv_pos.2 ht0).le (inv_lt_one_of_one_lt₀ ht1) (N + 1)
  refine hlt.trans ?_
  have hinv : t⁻¹ ≤ (sqrtQ F)⁻¹ := inv_anti₀ sqrtQ_pos hts
  exact inv_anti₀ thetaQ_pos (by unfold thetaQ; linarith)

/-- The term `|Q^{−(m+1)} − Q^{−m}/(Q − 1)| t^{m+1} = t^{−(m+1)}/(t² − 1)`, `Q = t²`. -/
theorem term_eq {t : ℝ} (ht : 1 < t) (m : ℕ) :
    |(t ^ 2)⁻¹ ^ (m + 1) - 1 / (t ^ 2 - 1) * (t ^ 2)⁻¹ ^ m| * t ^ (m + 1) = t⁻¹ ^ (m + 1) / (t ^ 2 - 1) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have h2 : 0 < t ^ 2 - 1 := by nlinarith
  have hneg : (t ^ 2)⁻¹ ^ (m + 1) - 1 / (t ^ 2 - 1) * (t ^ 2)⁻¹ ^ m =
      -((t ^ 2)⁻¹ ^ m / (t ^ 2 * (t ^ 2 - 1))) := by
    rw [pow_succ]; field_simp; ring
  rw [hneg, abs_neg, abs_of_pos (by positivity)]
  simp only [inv_pow, ← pow_mul]
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) h2.ne']
  field_simp
  ring

/-- At `P ∤ h`: the value of the majorant at `√q` is at most `1 + (4/θ) s^{−3 deg P}`. -/
theorem eval_locMaj_le_of_not_dvd {N : ℕ} (hN : 2 ≤ N) {h P : F[X]} (hd : 1 ≤ P.natDegree) (hPh : ¬ P ∣ h) :
    (locMaj N h P).eval (sqrtQ F) ≤ 1 + 4 / thetaQ F * (sqrtQ F)⁻¹ ^ (3 * P.natDegree) := by
  classical
  set t := sqrtQ F ^ P.natDegree with ht
  have hs := one_lt_sqrtQ (F := F)
  have hts : sqrtQ F ≤ t := sqrtQ_le_pow hd
  have ht1 : 1 < t := lt_of_lt_of_le hs hts
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have h2 : 0 < t ^ 2 - 1 := by nlinarith
  have hQ : Qr P = t ^ 2 := Qr_eq P
  have ha : aCoef h P = 1 / (t ^ 2 - 1) := by rw [aCoef, if_neg hPh, hQ]
  have hval : (locMaj N h P).eval (sqrtQ F) =
      1 + ∑ m ∈ range N, t⁻¹ ^ (m + 1) / (t ^ 2 - 1) + |1 / (t ^ 2 - 1) * (t ^ 2)⁻¹ ^ N| * t ^ (N + 1) := by
    simp only [locMaj, if_neg hPh, eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [ha, hQ]
    congr 1
    · congr 1
      refine sum_congr rfl fun m _ => ?_
      rw [pow_mul, ← ht, term_eq ht1 m]
    · rw [pow_mul, ← ht]
  rw [hval]
  have hpow : t⁻¹ ^ 3 = (sqrtQ F)⁻¹ ^ (3 * P.natDegree) := by
    rw [ht, inv_pow, inv_pow, ← pow_mul, mul_comm]
  clear_value t
  -- the last term is at most `t⁻¹/(t² − 1)`
  have hlast : |1 / (t ^ 2 - 1) * (t ^ 2)⁻¹ ^ N| * t ^ (N + 1) ≤ t⁻¹ / (t ^ 2 - 1) := by
    rw [abs_of_pos (by positivity)]
    have hN' : t ^ (N + 1) * t ≤ (t ^ 2) ^ N := by
      calc t ^ (N + 1) * t = t ^ (N + 2) := by ring
        _ ≤ t ^ (2 * N) := pow_le_pow_right₀ ht1.le (by omega)
        _ = (t ^ 2) ^ N := pow_mul t 2 N
    have hpos : 0 < (t ^ 2) ^ N := by positivity
    calc 1 / (t ^ 2 - 1) * (t ^ 2)⁻¹ ^ N * t ^ (N + 1) =
          (t ^ (N + 1) * t) / (t * ((t ^ 2) ^ N * (t ^ 2 - 1))) := by
          field_simp
          rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
      _ ≤ (t ^ 2) ^ N / (t * ((t ^ 2) ^ N * (t ^ 2 - 1))) := by gcongr
      _ = t⁻¹ / (t ^ 2 - 1) := by field_simp
  -- the sum is at most `t⁻¹/((1 − t⁻¹)(t² − 1))`
  have hsum : ∑ m ∈ range N, t⁻¹ ^ (m + 1) / (t ^ 2 - 1) ≤ t⁻¹ / (1 - t⁻¹) / (t ^ 2 - 1) := by
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ h2.le
    have hg := geom_le (inv_pos.2 ht0).le (inv_lt_one_of_one_lt₀ ht1) N
    calc ∑ m ∈ range N, t⁻¹ ^ (m + 1) = t⁻¹ * ∑ m ∈ range N, t⁻¹ ^ m := by
          rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
      _ ≤ t⁻¹ * (1 - t⁻¹)⁻¹ := by gcongr
      _ = t⁻¹ / (1 - t⁻¹) := by rw [div_eq_mul_inv]
  have hinv : t⁻¹ ≤ (sqrtQ F)⁻¹ := inv_anti₀ sqrtQ_pos hts
  have hθ : thetaQ F ≤ 1 - t⁻¹ := by unfold thetaQ; linarith
  have hθ0 := thetaQ_pos (F := F)
  have hti : 0 < t⁻¹ := inv_pos.2 ht0
  have h1t : 0 < 1 - t⁻¹ := lt_of_lt_of_le hθ0 hθ
  have ht2 : t ^ 2 / 2 ≤ t ^ 2 - 1 := by
    have : (2 : ℝ) ≤ t ^ 2 := by
      calc (2 : ℝ) ≤ Fintype.card F := two_le_card
        _ = sqrtQ F ^ 2 := sqrtQ_sq.symm
        _ ≤ t ^ 2 := by gcongr
    linarith
  -- combine
  have hfinal : t⁻¹ / (1 - t⁻¹) / (t ^ 2 - 1) + t⁻¹ / (t ^ 2 - 1) ≤ 4 / thetaQ F * t⁻¹ ^ 3 := by
    have hA : t⁻¹ / (1 - t⁻¹) ≤ t⁻¹ / thetaQ F := div_le_div_of_nonneg_left hti.le hθ0 hθ
    have hB : t⁻¹ ≤ t⁻¹ / thetaQ F := by
      rw [le_div_iff₀ hθ0]
      have : thetaQ F ≤ 1 := by
        have := inv_pos.2 (sqrtQ_pos (F := F)); unfold thetaQ; linarith
      nlinarith
    have hsum2 : t⁻¹ / (1 - t⁻¹) / (t ^ 2 - 1) + t⁻¹ / (t ^ 2 - 1) ≤ 2 * (t⁻¹ / thetaQ F) / (t ^ 2 - 1) := by
      rw [← add_div, two_mul]
      exact div_le_div_of_nonneg_right (add_le_add hA hB) h2.le
    refine hsum2.trans ?_
    rw [div_le_iff₀ h2]
    calc 2 * (t⁻¹ / thetaQ F) = 4 / thetaQ F * t⁻¹ ^ 3 * (t ^ 2 / 2) := by field_simp; ring
      _ ≤ 4 / thetaQ F * t⁻¹ ^ 3 * (t ^ 2 - 1) := by gcongr
  rw [← hpow]
  linarith [hsum, hlast, hfinal]

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.eval_ePart_le
#print axioms RH.TwinEveryDegree.eval_locMaj_le_of_not_dvd
