import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.ShortAvg

/-!
# Prop. 1 (short divisors) from the class comparison

Lichtman, p. 3: "Since `D ≥ n − J ≥ 49n/100` and `2^{1+500/49} < 1800e ≤ 600ep < √q`, averaging over `b` and absorbing `n` gives
`|S_a(1) − qⁿ/φ(g)| ≪ n 2^{5n+D} q^{(D+1)/2} + m/φ(g) ≪_q q^{(1−δ)D}`."

With `L = log q`, `a = log(600ep)`: `(1 − δ) L = 3L/4 + a/2`; the bound of `progSum_sub_avg_le` has exponent rate
`(1099/99) log 2 + L/2` per unit of `D` (`5n ≤ (1000/99) D`), which is below `3L/4 + a/2` by `c = L/4 + a/2 − (1099/99) log 2 > 0`
(`L > 2a`, `a ≥ log(1800e) > 12 log 2`). **`shortDivisors_of`**: `ClassComparison F → ShortDivisors F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `x ≤ e^x`, so `D e^{−cD} ≤ 1/c`. -/
theorem mul_exp_neg_le {c : ℝ} (hc : 0 < c) (D : ℝ) (hD : 0 ≤ D) : D * Real.exp (-(c * D)) ≤ 1 / c := by
  have h := Real.add_one_le_exp (c * D)
  have he : 0 < Real.exp (c * D) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he hc]
  nlinarith

/-- `x²/2 ≤ eˣ` for `x ≥ 0`, so `D² ≤ (2/κ²) e^{κD}`. -/
theorem sq_le_exp {κ : ℝ} (hκ : 0 < κ) (D : ℝ) (hD : 0 ≤ D) : D ^ 2 ≤ 2 / κ ^ 2 * Real.exp (κ * D) := by
  have hx : 0 ≤ κ * D := by positivity
  have h2 : (κ * D) ^ 2 / 2 ≤ Real.exp (κ * D) := by
    have := Real.quadratic_le_exp_of_nonneg hx
    nlinarith [sq_nonneg (κ * D)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem log_1800e_gt : 12 * Real.log 2 < Real.log (1800 * Real.exp 1) := by
  have he := Real.exp_one_gt_d9
  rw [← Real.log_rpow two_pos, Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_num
  nlinarith

/-- **Prop. 1 from the class comparison.** -/
theorem shortDivisors_of (hI : ClassComparison F) : ShortDivisors F := by
  intro hF hq
  set p := ringChar F with hp
  set A := 600 * Real.exp 1 * p with hA
  have hpr : p.Prime := by
    obtain ⟨n, hn, _⟩ := FiniteField.card F (ringChar F)
    exact hn
  have hp3 : (3 : ℝ) ≤ p := by
    have h2 := hpr.two_le
    have : 2 < p := lt_of_le_of_ne h2 (Ne.symm hF)
    exact_mod_cast this
  have hA0 : 0 < A := by positivity
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  set L := Real.log (Fintype.card F) with hL
  set a := Real.log A with ha
  have hLa : 2 * a < L := by
    rw [ha, hL, ← Real.log_rpow hA0, Real.log_lt_log_iff (by positivity) hq0]
    have : A ^ (2 : ℝ) = A ^ 2 := by norm_cast
    rw [this]; exact hq
  have ha12 : 12 * Real.log 2 < a := by
    refine log_1800e_gt.trans_le ?_
    rw [ha]
    exact Real.log_le_log (by positivity) (by rw [hA]; nlinarith [Real.exp_pos 1])
  have hL0 : 0 < L := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  -- `(1 − δ) L = 3L/4 + a/2`
  set κ := 3 * L / 4 + a / 2 with hκ
  have hδ : (1 - deltaQ F) * L = κ := by
    unfold deltaQ
    rw [Real.logb, Real.log_div (by positivity) hA0.ne', Real.log_sqrt hq0.le, ← hL, ← ha, hκ]
    field_simp
    ring
  set c := L / 4 + a / 2 - 1099 / 99 * Real.log 2 with hc
  have hc0 : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hκ0 : 0 < κ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  refine ⟨4 * Real.exp (L / 2) * (3 / c) + 18 / κ ^ 2, fun n g b hg hs hm1 hmJ hb => ?_⟩
  set m := g.natDegree with hm
  have hmn : m < n := by omega
  have hD3 : n ≤ 3 * (n - m) := by omega
  have hD200 : 99 * n ≤ 200 * (n - m) := by omega
  set D := n - m with hDdef
  have hpre := progSum_sub_avg_le hI hF hg hs hm1 hmn hb
  rw [← hm] at hpre
  refine hpre.trans ?_
  -- the right side as an exponential
  have hR : (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * (D : ℝ)) = Real.exp (κ * D) := by
    rw [Real.rpow_def_of_pos hq0, ← hL, ← hδ]; ring_nf
  rw [hR]
  have hDr : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hnr : (n : ℝ) ≤ 3 * D := by exact_mod_cast hD3
  have h5n : (5 * n : ℝ) ≤ 1000 / 99 * D := by
    have : (99 * n : ℝ) ≤ 200 * D := by exact_mod_cast hD200
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- term 1
  have h1 : (n : ℝ) * 2 ^ (D + 5 * n + 2) * (Fintype.card F : ℝ) ^ (((D : ℕ) + 1 : ℝ) / 2) ≤
      4 * Real.exp (L / 2) * (3 / c) * Real.exp (κ * D) := by
    have e2 : (2 : ℝ) ^ (D + 5 * n + 2) = Real.exp ((D + 5 * n + 2 : ℕ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    have eq : (Fintype.card F : ℝ) ^ (((D : ℕ) + 1 : ℝ) / 2) = Real.exp (L * ((D + 1) / 2)) := by
      rw [Real.rpow_def_of_pos hq0, ← hL]
    rw [e2, eq]
    have hexp : Real.exp ((D + 5 * n + 2 : ℕ) * Real.log 2) * Real.exp (L * ((D + 1) / 2)) ≤
        4 * Real.exp (L / 2) * Real.exp (-(c * D)) * Real.exp (κ * D) := by
      have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
          Real.exp_log two_pos]; norm_num
      rw [h4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith
    calc (n : ℝ) * Real.exp ((D + 5 * n + 2 : ℕ) * Real.log 2) * Real.exp (L * ((D + 1) / 2))
        = (n : ℝ) * (Real.exp ((D + 5 * n + 2 : ℕ) * Real.log 2) * Real.exp (L * ((D + 1) / 2))) := by ring
      _ ≤ (n : ℝ) * (4 * Real.exp (L / 2) * Real.exp (-(c * D)) * Real.exp (κ * D)) := by gcongr
      _ = 4 * Real.exp (L / 2) * ((n : ℝ) * Real.exp (-(c * D))) * Real.exp (κ * D) := by ring
      _ ≤ 4 * Real.exp (L / 2) * (3 / c) * Real.exp (κ * D) := by
          have hnD : (n : ℝ) * Real.exp (-(c * D)) ≤ 3 / c := by
            have h1 := mul_exp_neg_le hc0 D hDr
            have h2 := Real.exp_pos (-(c * D))
            calc (n : ℝ) * Real.exp (-(c * D)) ≤ 3 * D * Real.exp (-(c * D)) :=
                  mul_le_mul_of_nonneg_right hnr h2.le
              _ = 3 * (D * Real.exp (-(c * D))) := by ring
              _ ≤ 3 * (1 / c) := by linarith
              _ = 3 / c := by ring
          gcongr
  -- term 2
  have h2 : (n : ℝ) * m ≤ 18 / κ ^ 2 * Real.exp (κ * D) := by
    have hmr : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
    calc (n : ℝ) * m ≤ (3 * D) * (3 * D) := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
      _ = 9 * D ^ 2 := by ring
      _ ≤ 9 * (2 / κ ^ 2 * Real.exp (κ * D)) := by gcongr; exact sq_le_exp hκ0 D hDr
      _ = 18 / κ ^ 2 * Real.exp (κ * D) := by ring
  calc (n : ℝ) * 2 ^ (D + 5 * n + 2) * (Fintype.card F : ℝ) ^ (((D : ℕ) + 1 : ℝ) / 2) + n * m
      ≤ 4 * Real.exp (L / 2) * (3 / c) * Real.exp (κ * D) + 18 / κ ^ 2 * Real.exp (κ * D) := add_le_add h1 h2
    _ = (4 * Real.exp (L / 2) * (3 / c) + 18 / κ ^ 2) * Real.exp (κ * D) := by ring

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.shortDivisors_of
