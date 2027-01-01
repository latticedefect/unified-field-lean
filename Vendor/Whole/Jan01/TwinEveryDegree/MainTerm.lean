import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.SingLimit

/-!
# The main term: `Σ_{1 ≤ j ≤ J} j a_j(h) = −𝔖_q(h) + O_ε(q^{εn − J/2})`

Lichtman, p. 2: "Since `Σ_{j ≥ 1} j [z^j] A_h(z) = A_h′(1) = −H_h(1) = −𝔖_q(h)`, we get
`Σ_{j ≤ J} j Σ_{C ∈ M_j, (C, h) = 1} μ(C)/φ(C) = −𝔖_q(h) + O_q(n q^{−J/2 + o(n)})`."

In coefficients: `a_j = b_j − b_{j−1}`, so `Σ_{1 ≤ j ≤ J} j a_j = J b_J − Σ_{i < J} b_i` (**`sum_mul_aSum`**), and with
`𝔖_q(h) = Σ_i b_i` (`singSeries_eq_tsum`), `Σ_{1 ≤ j ≤ J} j a_j + 𝔖_q(h) = J b_J + Σ_i b_{i+J}` (**`main_identity`**), at most
`θ^{−ω(h)} e^{4/θ²} q^{−J/2} (J + θ⁻¹)` (**`main_abs_le`**, from `abs_bSum_le`). Then `ω(h) ≤ q^{K+1} + n/(K + 1)`
(`card_primeDivisors_le_pow`) with `K` large against `1/ε` gives **`mainTermBound`**: `RH.TwinEveryDegree.MainTermBound F`, for
every finite field `F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset Filter Topology

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem bSum_succ (j : ℕ) (h : F[X]) : bSum F (j + 1) h = bSum F j h + aSum F (j + 1) h := by
  unfold bSum; rw [sum_range_succ]

/-- **Summation by parts**: `Σ_{1 ≤ j ≤ J} j a_j = J b_J − Σ_{i < J} b_i`. -/
theorem sum_mul_aSum (J : ℕ) (h : F[X]) :
    ∑ j ∈ Icc 1 J, (j : ℝ) * aSum F j h = J * bSum F J h - ∑ i ∈ range J, bSum F i h := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, bSum_succ, sum_range_succ]
    push_cast; ring

/-- **`Σ_{1 ≤ j ≤ J} j a_j + 𝔖_q(h) = J b_J + Σ_i b_{i+J}`.** -/
theorem main_identity {h : F[X]} (hh : h ≠ 0) (J : ℕ) :
    ∑ j ∈ Icc 1 J, (j : ℝ) * aSum F j h + singSeries F h = J * bSum F J h + ∑' i, bSum F (i + J) h := by
  rw [sum_mul_aSum, singSeries_eq_tsum hh, ← (summable_bSum hh).sum_add_tsum_nat_add J]
  ring

/-- **`|Σ_{1 ≤ j ≤ J} j a_j + 𝔖_q(h)| ≤ θ^{−ω(h)} e^{4/θ²} q^{−J/2} (J + θ⁻¹)`.** -/
theorem main_abs_le {h : F[X]} (hh : h ≠ 0) (J : ℕ) :
    |∑ j ∈ Icc 1 J, (j : ℝ) * aSum F j h + singSeries F h| ≤
      bConst F h * (sqrtQ F)⁻¹ ^ J * (J + (thetaQ F)⁻¹) := by
  rw [main_identity hh J]
  have hs := one_lt_sqrtQ (F := F)
  have hx0 : 0 ≤ (sqrtQ F)⁻¹ := (inv_pos.2 sqrtQ_pos).le
  have hx1 : (sqrtQ F)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hM := bConst_nonneg (F := F) h
  have hgeo : Summable fun i : ℕ => bConst F h * (sqrtQ F)⁻¹ ^ J * (sqrtQ F)⁻¹ ^ i :=
    (summable_geometric_of_lt_one hx0 hx1).mul_left _
  have hsumAbs : Summable fun i => |bSum F (i + J) h| := ((summable_nat_add_iff J).2 (summable_bSum hh)).abs
  have htail : |∑' i, bSum F (i + J) h| ≤ bConst F h * (sqrtQ F)⁻¹ ^ J * (1 - (sqrtQ F)⁻¹)⁻¹ := by
    calc |∑' i, bSum F (i + J) h| ≤ ∑' i, |bSum F (i + J) h| := by
          rw [← Real.norm_eq_abs]
          exact (norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hsumAbs)).trans (by simp)
      _ ≤ ∑' i, bConst F h * (sqrtQ F)⁻¹ ^ J * (sqrtQ F)⁻¹ ^ i := by
          refine Summable.tsum_le_tsum (fun i => ?_) hsumAbs hgeo
          calc |bSum F (i + J) h| ≤ bConst F h * (sqrtQ F)⁻¹ ^ (i + J) := abs_bSum_le' hh _
            _ = bConst F h * (sqrtQ F)⁻¹ ^ J * (sqrtQ F)⁻¹ ^ i := by rw [pow_add]; ring
      _ = bConst F h * (sqrtQ F)⁻¹ ^ J * (1 - (sqrtQ F)⁻¹)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
  have hJ : |(J : ℝ) * bSum F J h| ≤ J * (bConst F h * (sqrtQ F)⁻¹ ^ J) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg J)]
    exact mul_le_mul_of_nonneg_left (abs_bSum_le' hh J) (Nat.cast_nonneg J)
  calc |(J : ℝ) * bSum F J h + ∑' i, bSum F (i + J) h|
      ≤ |(J : ℝ) * bSum F J h| + |∑' i, bSum F (i + J) h| := abs_add_le _ _
    _ ≤ J * (bConst F h * (sqrtQ F)⁻¹ ^ J) + bConst F h * (sqrtQ F)⁻¹ ^ J * (1 - (sqrtQ F)⁻¹)⁻¹ :=
        add_le_add hJ htail
    _ = bConst F h * (sqrtQ F)⁻¹ ^ J * (J + (thetaQ F)⁻¹) := by ring

/-- `(1/√q)^J = q^{−J/2}`. -/
theorem inv_sqrtQ_pow (J : ℕ) :
    (sqrtQ F)⁻¹ ^ J = Real.exp (-(J : ℝ) / 2 * Real.log (Fintype.card F)) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs : sqrtQ F = Real.exp (Real.log (Fintype.card F) / 2) := by
    rw [sqrtQ, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]; ring_nf
  rw [hs, ← Real.exp_neg, ← Real.exp_nat_mul]
  ring_nf

/-- **The main term** (Lichtman, p. 2): for every `ε > 0` there is `C` with
`|Σ_{1 ≤ j ≤ J} j a_j(h) + 𝔖_q(h)| ≤ C q^{εn − J/2}` for all `h ≠ 0` of degree `< n` and `J ≤ n`. -/
theorem mainTermBound : MainTermBound F := by
  intro ε hε
  have hq2 := two_le_card (F := F)
  have hq : (0 : ℝ) < Fintype.card F := by linarith
  set L := Real.log (Fintype.card F) with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hθ := thetaQ_pos (F := F)
  have hθ1 : 1 ≤ (thetaQ F)⁻¹ := by
    rw [le_inv_comm₀ one_pos hθ, inv_one]
    have := inv_pos.2 (sqrtQ_pos (F := F)); unfold thetaQ; linarith
  set a := Real.log (thetaQ F)⁻¹ with ha
  have ha0 : 0 ≤ a := Real.log_nonneg hθ1
  -- choose `K` with `a/(K+1) ≤ εL/2`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * a / (ε * L) ≤ K := exists_nat_ge _
  have hK1 : a / ((K : ℝ) + 1) ≤ ε * L / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  refine ⟨Real.exp (4 / thetaQ F ^ 2) * (thetaQ F)⁻¹ ^ (Fintype.card F ^ (K + 1)) *
    (2 / (ε * L) + (thetaQ F)⁻¹), fun n J h hh hdeg hJ => ?_⟩
  refine (main_abs_le hh J).trans ?_
  -- `θ^{−ω(h)} ≤ θ^{−q^{K+1}} e^{εLn/2}`
  have hω := card_primeDivisors_le_pow hh K
  have hm : ((h.natDegree / (K + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (K + 1) := by
    calc ((h.natDegree / (K + 1) : ℕ) : ℝ) ≤ (h.natDegree : ℝ) / ((K + 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ (n : ℝ) / (K + 1) := by push_cast; gcongr
  have hpow : (thetaQ F)⁻¹ ^ (primeDivisors h).card ≤
      (thetaQ F)⁻¹ ^ (Fintype.card F ^ (K + 1)) * Real.exp (ε * L / 2 * n) := by
    calc (thetaQ F)⁻¹ ^ (primeDivisors h).card
        ≤ (thetaQ F)⁻¹ ^ (Fintype.card F ^ (K + 1) + h.natDegree / (K + 1)) := pow_le_pow_right₀ hθ1 hω
      _ = (thetaQ F)⁻¹ ^ (Fintype.card F ^ (K + 1)) * (thetaQ F)⁻¹ ^ (h.natDegree / (K + 1)) := pow_add _ _ _
      _ ≤ (thetaQ F)⁻¹ ^ (Fintype.card F ^ (K + 1)) * Real.exp (ε * L / 2 * n) := by
          gcongr
          rw [← Real.exp_log (inv_pos.2 hθ), ← ha, ← Real.exp_nat_mul, Real.exp_le_exp]
          calc ((h.natDegree / (K + 1) : ℕ) : ℝ) * a ≤ (n : ℝ) / (K + 1) * a :=
                mul_le_mul_of_nonneg_right hm ha0
            _ = a / ((K : ℝ) + 1) * n := by ring
            _ ≤ ε * L / 2 * n := mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg n)
  -- `J + θ⁻¹ ≤ (2/(εL) + θ⁻¹) e^{εLn/2}`
  have hlin : (J : ℝ) + (thetaQ F)⁻¹ ≤ (2 / (ε * L) + (thetaQ F)⁻¹) * Real.exp (ε * L / 2 * n) := by
    have he1 : 1 ≤ Real.exp (ε * L / 2 * n) := Real.one_le_exp (by positivity)
    have hn : (n : ℝ) ≤ 2 / (ε * L) * Real.exp (ε * L / 2 * n) := by
      have := Real.add_one_le_exp (ε * L / 2 * n)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hJn : (J : ℝ) ≤ n := by exact_mod_cast hJ
    nlinarith
  have hrpow : (Fintype.card F : ℝ) ^ (ε * n - (J : ℝ) / 2) =
      Real.exp (ε * L / 2 * n) * Real.exp (ε * L / 2 * n) * Real.exp (-(J : ℝ) / 2 * L) := by
    rw [Real.rpow_def_of_pos hq, ← hL, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hrpow, bConst, inv_sqrtQ_pow, ← hL]
  have hE := Real.exp_pos (ε * L / 2 * n)
  have hE2 := Real.exp_pos (-(J : ℝ) / 2 * L)
  have hE3 := Real.exp_pos (4 / thetaQ F ^ 2)
  have hT : 0 ≤ (thetaQ F)⁻¹ ^ (primeDivisors h).card := by positivity
  calc (thetaQ F)⁻¹ ^ (primeDivisors h).card * Real.exp (4 / thetaQ F ^ 2) * Real.exp (-(J : ℝ) / 2 * L) *
        ((J : ℝ) + (thetaQ F)⁻¹)
      ≤ ((thetaQ F)⁻¹ ^ (Fintype.card F ^ (K + 1)) * Real.exp (ε * L / 2 * n)) * Real.exp (4 / thetaQ F ^ 2) *
          Real.exp (-(J : ℝ) / 2 * L) * ((2 / (ε * L) + (thetaQ F)⁻¹) * Real.exp (ε * L / 2 * n)) := by
        gcongr
    _ = _ := by ring

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.main_abs_le
#print axioms RH.TwinEveryDegree.mainTermBound
