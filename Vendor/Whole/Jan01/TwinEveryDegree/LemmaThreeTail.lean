import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LongAssembly

/-!
# Prop. 2 (c): the error term of Lemma 3

Lichtman, p. 6: "If `M/t ≤ R < √q/e`, then `z = t/M > q^{−1/2}` and the tail without the factor 2 is at most
`(q^{−1/2}/z)^{t−1} (1 + z)^M ≤ √q (eM/(t√q))^t`."

* **`tail_le`**: for `0 < x`, `xR ≤ 1`, `M ≤ Rt`, `t ≥ 1`: `Σ_{t−1 ≤ i ≤ M} C(M, i) xⁱ ≤ e^t (Rx)^{t−1}` (Rankin's trick with
  `z = t/M`: `xⁱ ≤ (x/z)^{t−1} zⁱ` for `i ≥ t − 1`, then `(1 + z)^M ≤ e^{zM} = e^t`).
* **`shortComplete_err_le`**: with `x = q^{−1/2}` and `R = 600p`, when `(600ep)² < q` and `M ≤ 600p·t`, the error of
  `ShortComplete` is at most `2√q (600ep/√q)^t`: the `O_q(q^{−ϵt})` of Lemma 3, `q^{−ϵ} = 600ep/√q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

theorem tail_le {x R : ℝ} (hx : 0 < x) (hR : 0 < R) (hxR : x * R ≤ 1) {M t : ℕ} (ht : 1 ≤ t)
    (hM : (M : ℝ) ≤ R * t) :
    ∑ i ∈ range (M + 1), (if t - 1 ≤ i then (M.choose i : ℝ) * x ^ i else 0) ≤
      Real.exp 1 ^ t * (R * x) ^ (t - 1) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    simp only [zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, pow_zero, one_mul]
    split_ifs with h
    · have h1 : t = 1 := by omega
      subst h1
      simp only [pow_one, tsub_self, pow_zero, mul_one]
      exact Real.one_le_exp zero_le_one
    · positivity
  · have hMpos' : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hMne : (M : ℝ) ≠ 0 := hMpos'.ne'
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = t / M := ⟨_, rfl⟩
    have hz0 : 0 < z := by rw [hz]; exact div_pos ht0 hMpos'
    have hxz : x ≤ z := by
      rw [hz, le_div_iff₀ hMpos']
      calc x * M ≤ x * (R * t) := mul_le_mul_of_nonneg_left hM hx.le
        _ = (x * R) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right hxR ht0.le
        _ = t := one_mul _
    have hterm : ∀ i ∈ range (M + 1), (if t - 1 ≤ i then (M.choose i : ℝ) * x ^ i else 0) ≤
        (x / z) ^ (t - 1) * ((M.choose i : ℝ) * z ^ i) := by
      intro i _
      split_ifs with hi
      · have hxi : x ^ i ≤ (x / z) ^ (t - 1) * z ^ i := by
          have e : i = (t - 1) + (i - (t - 1)) := by omega
          have h1 : x ^ (i - (t - 1)) ≤ z ^ (i - (t - 1)) := pow_le_pow_left₀ hx.le hxz _
          have hzt : z ^ (t - 1) ≠ 0 := pow_ne_zero _ hz0.ne'
          rw [e, pow_add, pow_add, div_pow,
            show x ^ (t - 1) / z ^ (t - 1) * (z ^ (t - 1) * z ^ (i - (t - 1))) =
              x ^ (t - 1) * z ^ (i - (t - 1)) by field_simp]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        calc (M.choose i : ℝ) * x ^ i ≤ (M.choose i : ℝ) * ((x / z) ^ (t - 1) * z ^ i) :=
              mul_le_mul_of_nonneg_left hxi (Nat.cast_nonneg _)
          _ = _ := by ring
      · have : 0 ≤ x / z := div_nonneg hx.le hz0.le
        positivity
    calc _ ≤ ∑ i ∈ range (M + 1), (x / z) ^ (t - 1) * ((M.choose i : ℝ) * z ^ i) := sum_le_sum hterm
      _ = (x / z) ^ (t - 1) * (z + 1) ^ M := by
          rw [← mul_sum, add_pow]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [one_pow, mul_one, mul_comm]
      _ ≤ (R * x) ^ (t - 1) * Real.exp 1 ^ t := by
          apply mul_le_mul
          · apply pow_le_pow_left₀ (div_nonneg hx.le hz0.le)
            rw [hz, div_div_eq_mul_div, div_le_iff₀ ht0]
            nlinarith [mul_le_mul_of_nonneg_left hM hx.le]
          · calc (z + 1) ^ M ≤ Real.exp z ^ M :=
                  pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp z]) _
              _ = Real.exp 1 ^ t := by
                  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hz]
                  congr 1
                  field_simp
          · positivity
          · have : 0 ≤ R * x := by positivity
            positivity
      _ = _ := mul_comm _ _

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The error of Lemma 3 is `O(q^{−ϵt})`**: for `(600ep)² < q` and `M ≤ 600p·t`, `t ≥ 1`,
`2 Σ_{i ≥ t−1} C(M, i) q^{−i/2} ≤ 2√q (600ep/√q)^t`. -/
theorem shortComplete_err_le (hq : (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ)) {M t : ℕ}
    (ht : 1 ≤ t) (hM : (M : ℝ) ≤ 600 * ringChar F * t) :
    2 * ∑ i ∈ range (M + 1), (if t - 1 ≤ i then (M.choose i : ℝ) *
        (Real.sqrt (Fintype.card F))⁻¹ ^ i else 0) ≤
      2 * Real.sqrt (Fintype.card F) * (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F)) ^ t := by
  have hp : (1 : ℝ) ≤ ringChar F := by
    have := CharP.ringChar_ne_zero_of_finite F
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card F) := Real.sqrt_pos.2 hq0
  have hs0 : Real.sqrt (Fintype.card F) ≠ 0 := hs.ne'
  set s := Real.sqrt (Fintype.card F) with hsdef
  set R : ℝ := 600 * ringChar F with hRdef
  clear_value s R
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hRs : R < s := by
    have h1 : 600 * Real.exp 1 * ringChar F < s := by
      rw [hsdef]
      have h0 : 0 ≤ 600 * Real.exp 1 * ringChar F := by positivity
      calc 600 * Real.exp 1 * ringChar F = Real.sqrt ((600 * Real.exp 1 * ringChar F) ^ 2) :=
            (Real.sqrt_sq h0).symm
        _ < Real.sqrt (Fintype.card F) := Real.sqrt_lt_sqrt (sq_nonneg _) hq
    have h2 : R ≤ 600 * Real.exp 1 * ringChar F := by
      rw [hRdef]; nlinarith
    linarith
  have hxR : s⁻¹ * R ≤ 1 := by
    rw [inv_mul_le_iff₀ hs, mul_one]; exact hRs.le
  have key := tail_le (inv_pos.2 hs) (by linarith) hxR ht hM
  have hRx : 0 < R * s⁻¹ := mul_pos (by linarith) (inv_pos.2 hs)
  -- `e^t (R x)^{t−1} = (e R x)^t / (R x) ≤ s (e R x)^t`
  have h3 : Real.exp 1 ^ t * (R * s⁻¹) ^ (t - 1) ≤ s * (Real.exp 1 * R / s) ^ t := by
    have e1 : (Real.exp 1 * R / s) ^ t = Real.exp 1 ^ t * (R * s⁻¹) ^ (t - 1) * (R * s⁻¹) := by
      have e0 : Real.exp 1 * R / s = Real.exp 1 * (R * s⁻¹) := by rw [div_eq_mul_inv, mul_assoc]
      rw [e0, mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
    rw [e1]
    have h4 : 1 ≤ s * (R * s⁻¹) := by
      rw [show s * (R * s⁻¹) = R by field_simp]; exact hR1
    have h5 : 0 ≤ Real.exp 1 ^ t * (R * s⁻¹) ^ (t - 1) := by positivity
    nlinarith
  rw [show 600 * Real.exp 1 * (ringChar F : ℝ) = Real.exp 1 * R by rw [hRdef]; ring]
  nlinarith

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.tail_le
#print axioms RH.TwinEveryDegree.shortComplete_err_le
