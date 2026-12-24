import Vendor.Whole.Dec24.FieldWeilLevels.Formula
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues

/-!
# The completed `L`-function of a real primitive character has the shape of `ξ`

For a primitive character `χ ≠ 1` modulo `N` with `χ⁻¹ = χ` and root number `1`, put `F(s) = N^{s/2} Λ(s, χ)` (Mathlib's
`completedLFunction`) and `Ξ = F/(2F(0))`. Then `Ξ` is entire, `Ξ(0) = ½`, `Ξ(1 − s) = Ξ(s)` (the functional equation),
every zero is in `0 < Re s < 1` (Mathlib's nonvanishing on `Re s ≥ 1` and the functional equation), and
`‖Ξ(s)‖ ≤ exp(C ‖s‖ log ‖s‖)` (`ZeroData`, `zeroData`). The growth: Mathlib writes `Λ(s, χ)` through the entire parts of
the even and odd Hurwitz completed zeta functions, which are Mellin transforms of functions whose Mellin integrals converge
everywhere, so `Λ` is bounded on vertical strips (`mellin_bounded_strip`); on `Re s ≥ 2`, `Λ = Γℝ(s + a) L(s, χ)` with
`|L| ≤ ζ(2) ≤ 2` and `|Γ(z)| ≤ Γ(Re z) ≤ exp(4 Re z log Re z)`; the left is the functional equation. On `Re s > 1`,
`Ξ′/Ξ = ½ log N + Γℝ′/Γℝ(s + a) − Σ_n Λ(n) χ(n) n^{−s}` (`rightLine`). On the proof path it makes the explicit formula of
`FieldWeilLevels.Formula` the explicit formula of `L(s, χ)` for `χ₋₄`, `χ₋₃`, `χ₅`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FieldWeilLevels.LChi

open Complex MeasureTheory Set HurwitzZeta
open scoped ArithmeticFunction

/-! ## Mellin transforms are bounded on vertical strips -/

/-- If the Mellin integral of `φ` converges at every `s`, then `mellin φ` is bounded on every strip `α ≤ Re s ≤ β`. -/
theorem mellin_bounded_strip {φ : ℝ → ℂ} (hφ : ∀ s : ℂ, MellinConvergent φ s) (α β : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, α ≤ s.re → s.re ≤ β → ‖mellin φ s‖ ≤ M := by
  set Fα : ℝ → ℝ := fun t => ‖(t:ℂ) ^ ((α:ℂ) - 1) • φ t‖ with hFα
  set Fβ : ℝ → ℝ := fun t => ‖(t:ℂ) ^ ((β:ℂ) - 1) • φ t‖ with hFβ
  have hα : IntegrableOn Fα (Ioi 0) := (hφ α).norm
  have hβ : IntegrableOn Fβ (Ioi 0) := (hφ β).norm
  refine ⟨(∫ t in Ioi 0, Fα t) + ∫ t in Ioi 0, Fβ t, fun s hs1 hs2 => ?_⟩
  have hpt : ∀ t ∈ Ioi (0:ℝ), ‖(t:ℂ) ^ (s - 1) • φ t‖ ≤ Fα t + Fβ t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    simp only [hFα, hFβ, norm_smul, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, ofReal_re, one_re]
    have hn := norm_nonneg (φ t)
    have hpa := Real.rpow_nonneg ht0.le (α - 1)
    have hpb := Real.rpow_nonneg ht0.le (β - 1)
    rcases le_total t 1 with h | h
    · have hle : t ^ (s.re - 1) ≤ t ^ (α - 1) := Real.rpow_le_rpow_of_exponent_ge ht0 h (by linarith)
      nlinarith [mul_nonneg hpb hn, mul_le_mul_of_nonneg_right hle hn]
    · have hle : t ^ (s.re - 1) ≤ t ^ (β - 1) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      nlinarith [mul_nonneg hpa hn, mul_le_mul_of_nonneg_right hle hn]
  calc ‖mellin φ s‖ = ‖∫ t in Ioi (0:ℝ), (t:ℂ) ^ (s - 1) • φ t‖ := rfl
    _ ≤ ∫ t in Ioi (0:ℝ), ‖(t:ℂ) ^ (s - 1) • φ t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0:ℝ), (Fα t + Fβ t) :=
        setIntegral_mono_on (hφ s).norm (hα.add hβ) measurableSet_Ioi hpt
    _ = (∫ t in Ioi 0, Fα t) + ∫ t in Ioi 0, Fβ t := integral_add hα hβ

/-- The entire part of the even Hurwitz completed zeta function is bounded on vertical strips. -/
theorem completedHurwitzZetaEven₀_bounded (a : UnitAddCircle) (α β : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, α ≤ s.re → s.re ≤ β → ‖completedHurwitzZetaEven₀ a s‖ ≤ M := by
  obtain ⟨M, hM⟩ := mellin_bounded_strip (φ := (hurwitzEvenFEPair a).f_modif)
    (fun s => ((hurwitzEvenFEPair a).isStrongFEPair_toStrongFEPair.hasMellin s).1) (α / 2) (β / 2)
  refine ⟨M / 2, fun s h1 h2 => ?_⟩
  have h := hM (s / 2) (by simp; linarith) (by simp; linarith)
  rw [completedHurwitzZetaEven₀, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The odd Hurwitz completed zeta function is bounded on vertical strips. -/
theorem completedHurwitzZetaOdd_bounded (a : UnitAddCircle) (α β : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, α ≤ s.re → s.re ≤ β → ‖completedHurwitzZetaOdd a s‖ ≤ M := by
  obtain ⟨M, hM⟩ := mellin_bounded_strip (φ := (hurwitzOddFEPair a).f)
    (fun s => ((isStrong_hurwitzOddFEPair a).hasMellin s).1) ((α + 1) / 2) ((β + 1) / 2)
  refine ⟨M / 2, fun s h1 h2 => ?_⟩
  have h := hM ((s + 1) / 2) (by simp; linarith) (by simp; linarith)
  rw [completedHurwitzZetaOdd, (isStrong_hurwitzOddFEPair a).Λ_eq, norm_div,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-! ## Gamma bounds (the thesis's, from `xi_growth`) -/

theorem factorial_le_pow (n : ℕ) : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    calc ((k:ℝ)+1) * (Nat.factorial k : ℝ) ≤ ((k:ℝ)+1) * (k:ℝ)^k := by
            apply mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((k:ℝ)+1) * ((k:ℝ)+1)^k := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply pow_le_pow_left₀ (by positivity) (by linarith)
      _ = ((k:ℝ)+1)^(k+1) := by ring

theorem gamma_le_one_of_mem (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma
  have h1 : (1:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
  have h2 : (2:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
  have ha : (0:ℝ) ≤ 2 - x := by linarith
  have hb : (0:ℝ) ≤ x - 1 := by linarith
  have hab : (2 - x) + (x - 1) = 1 := by ring
  have hthis := hconv.2 h1 h2 ha hb hab
  simp only [smul_eq_mul] at hthis
  have hxeq : (2 - x) * 1 + (x - 1) * 2 = x := by ring
  rw [hxeq] at hthis
  rw [Real.Gamma_one, Real.Gamma_two] at hthis
  linarith [hthis]

/-- `Γ(x) ≤ exp(4 x log x)` for `x ≥ 1`. -/
theorem gamma_real_le (x : ℝ) (hx1 : 1 ≤ x) : Real.Gamma x ≤ Real.exp (4 * x * Real.log x) := by
  by_cases hx2 : x ≤ 2
  · have hg1 : Real.Gamma x ≤ 1 := gamma_le_one_of_mem x hx1 hx2
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
    calc Real.Gamma x ≤ 1 := hg1
      _ ≤ Real.exp (4 * x * Real.log x) := by
          rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
          apply Real.exp_le_exp.mpr
          positivity
  · push_neg at hx2
    have hx2' := hx2.le
    have hxn : x ≤ (⌈x⌉₊:ℝ) := Nat.le_ceil x
    have hn2 : (2:ℝ) ≤ (⌈x⌉₊:ℝ) := le_trans hx2' hxn
    have hmono : Real.Gamma x ≤ Real.Gamma (⌈x⌉₊:ℝ) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hx2') (Set.mem_Ici.mpr hn2) hxn
    have hn2' : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hn2
    obtain ⟨m, hm⟩ : ∃ m:ℕ, ⌈x⌉₊ = m+1 := ⟨⌈x⌉₊-1, by omega⟩
    have hgam_eq : Real.Gamma (⌈x⌉₊:ℝ) = (Nat.factorial m : ℝ) := by
      rw [hm]; push_cast; exact Real.Gamma_nat_eq_factorial m
    have hfact_m : (Nat.factorial m : ℝ) ≤ (m:ℝ)^m := factorial_le_pow m
    have hnx : (⌈x⌉₊:ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hm_le_2x : (m:ℝ) ≤ 2*x := by
      have hm_le_ceil : (m:ℝ) ≤ (⌈x⌉₊:ℝ) := by rw [hm]; push_cast; linarith
      linarith
    have hm_nonneg : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    have h2x_pos : (0:ℝ) < 2*x := by linarith
    have step1 : (m:ℝ)^m ≤ (2*x)^m := pow_le_pow_left₀ hm_nonneg hm_le_2x m
    have step2 : (2*x:ℝ)^m ≤ (2*x)^(2*x) := by
      rw [← Real.rpow_natCast (2*x) m]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith) hm_le_2x
    have hchain : Real.Gamma x ≤ (2*x)^(2*x) := by
      calc Real.Gamma x ≤ Real.Gamma (⌈x⌉₊:ℝ) := hmono
        _ = (Nat.factorial m :ℝ) := hgam_eq
        _ ≤ (m:ℝ)^m := hfact_m
        _ ≤ (2*x)^m := step1
        _ ≤ (2*x)^(2*x) := step2
    rw [Real.rpow_def_of_pos h2x_pos] at hchain
    have hlog2x : Real.log (2*x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog2_le_logx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    calc Real.Gamma x ≤ Real.exp (Real.log (2*x) * (2*x)) := hchain
      _ ≤ Real.exp (4 * x * Real.log x) := by
          apply Real.exp_le_exp.mpr
          rw [hlog2x]
          nlinarith [hlog2_le_logx]

/-- `‖Γ(z)‖ ≤ Γ(Re z)` for `Re z > 0` (Euler's integral). -/
theorem norm_gamma_le (z : ℂ) (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz]
  simp only [Complex.GammaIntegral]
  have hcong : ∀ x ∈ Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖
      = Real.exp (-x) * x ^ (z.re - 1) := by
    intro x hx
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    congr 1
    exact abs_of_pos (Real.exp_pos _)
  calc ‖∫ x in Set.Ioi (0:ℝ), (↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖
      ≤ ∫ x in Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)):ℂ) * (↑x:ℂ)^(z-1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x ^ (z.re - 1) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcong
    _ = Real.Gamma z.re := (Real.Gamma_eq_integral hz).symm

/-- `‖Γℝ(w)‖ ≤ exp(2 Re w log Re w)` for `Re w ≥ 2`. -/
theorem norm_Gammaℝ_le (w : ℂ) (hw : 2 ≤ w.re) :
    ‖Gammaℝ w‖ ≤ Real.exp (2 * w.re * Real.log w.re) := by
  rw [Gammaℝ_def, norm_mul]
  have hpi : ‖(Real.pi:ℂ) ^ (-w / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) Real.two_le_pi)
    simp
    linarith
  have hre : (w / 2).re = w.re / 2 := by simp
  have hg := norm_gamma_le (w / 2) (by rw [hre]; linarith)
  rw [hre] at hg
  have hg2 := gamma_real_le (w.re / 2) (by linarith)
  have hlog : Real.log (w.re / 2) ≤ Real.log w.re :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (w.re / 2) := Real.log_nonneg (by linarith)
  calc ‖(Real.pi:ℂ) ^ (-w / 2)‖ * ‖Complex.Gamma (w / 2)‖ ≤ 1 * Real.exp (4 * (w.re / 2) * Real.log (w.re / 2)) :=
        mul_le_mul hpi (hg.trans hg2) (norm_nonneg _) zero_le_one
    _ ≤ Real.exp (2 * w.re * Real.log w.re) := by
        rw [one_mul]
        apply Real.exp_le_exp.mpr
        nlinarith

/-! ## The completed `L`-function of a nontrivial character -/

section Character

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem level_ne_one (hχ : χ ≠ 1) : N ≠ 1 := fun h => hχ (χ.level_one' h)

theorem chi_zero (hχ : χ ≠ 1) : χ 0 = 0 := χ.map_zero' (level_ne_one χ hχ)

/-- For `χ ≠ 1` the completed `L`-function is its entire part. -/
theorem completedL_eq₀ (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.completedLFunction χ s = ZMod.completedLFunction₀ χ s := by
  rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_eq, chi_zero χ hχ,
    χ.sum_eq_zero_of_ne_one hχ]
  simp

/-- **`Λ(s, χ)` is bounded on vertical strips.** -/
theorem completedL_bounded_strip (hχ : χ ≠ 1) (α β : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, α ≤ s.re → s.re ≤ β →
      ‖DirichletCharacter.completedLFunction χ s‖ ≤ M := by
  classical
  choose ME hME using fun j : ZMod N => completedHurwitzZetaEven₀_bounded (ZMod.toAddCircle j) α β
  choose MO hMO using fun j : ZMod N => completedHurwitzZetaOdd_bounded (ZMod.toAddCircle j) α β
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set P : ℝ := (N:ℝ) ^ (-α) + (N:ℝ) ^ (-β) with hP
  set S : ℝ := ∑ j : ZMod N, (|ME j| + |MO j|) with hS
  have hP0 : 0 ≤ P := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨P * S, mul_nonneg hP0 hS0, fun s h1 h2 => ?_⟩
  rw [completedL_eq₀ χ hχ s, ZMod.completedLFunction₀]
  have hNpos : (0:ℝ) < N := by linarith
  have hpow : ‖(N:ℂ) ^ (-s)‖ ≤ P := by
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [neg_re]
    have : (N:ℝ) ^ (-s.re) ≤ (N:ℝ) ^ (-α) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h0 : 0 ≤ (N:ℝ) ^ (-β) := by positivity
    rw [hP]
    linarith
  have hsumE : ‖∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
      ≤ ∑ j : ZMod N, |ME j| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    calc ‖χ j‖ * ‖completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ 1 * |ME j| :=
          mul_le_mul (χ.norm_le_one j) ((hME j s h1 h2).trans (le_abs_self _)) (norm_nonneg _) zero_le_one
      _ = |ME j| := one_mul _
  have hsumO : ‖∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
      ≤ ∑ j : ZMod N, |MO j| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    calc ‖χ j‖ * ‖completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ 1 * |MO j| :=
          mul_le_mul (χ.norm_le_one j) ((hMO j s h1 h2).trans (le_abs_self _)) (norm_nonneg _) zero_le_one
      _ = |MO j| := one_mul _
  have hSsplit : S = (∑ j : ZMod N, |ME j|) + ∑ j : ZMod N, |MO j| := by
    rw [hS, Finset.sum_add_distrib]
  calc ‖(N:ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s
        + (N:ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
      ≤ ‖(N:ℂ) ^ (-s)‖ * ‖∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
        + ‖(N:ℂ) ^ (-s)‖ * ‖∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ P * (∑ j : ZMod N, |ME j|) + P * ∑ j : ZMod N, |MO j| := by
        gcongr
    _ = P * S := by rw [hSsplit]; ring

/-- `‖L(s, χ)‖ ≤ 2` for `Re s ≥ 2`. -/
theorem norm_LFunction_le (s : ℂ) (hs : 2 ≤ s.re) : ‖DirichletCharacter.LFunction χ s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1, LSeries]
  have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs1).norm
  have hbound : ∀ n : ℕ, ‖LSeries.term (fun n => χ n) s n‖ ≤ ((1:ℝ) / (n:ℝ) ^ 2) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpow : (n:ℝ) ^ (2:ℝ) ≤ (n:ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
      have hpos : (0:ℝ) < (n:ℝ) ^ (2:ℝ) := by positivity
      rw [← Real.rpow_two]
      calc ‖χ n‖ / (n:ℝ) ^ s.re ≤ 1 / (n:ℝ) ^ s.re := div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
        _ ≤ 1 / (n:ℝ) ^ (2:ℝ) := one_div_le_one_div_of_le hpos hpow
  calc ‖∑' n, LSeries.term (fun n => χ n) s n‖ ≤ ∑' n, ‖LSeries.term (fun n => χ n) s n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 := hsum.tsum_le_tsum hbound hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-! ## Real primitive characters with root number one -/

/-- A real primitive character `χ ≠ 1` with root number `1`: `Λ(1 − s, χ) = N^{s−½} Λ(s, χ)`. -/
structure RealPrim (χ : DirichletCharacter ℂ N) : Prop where
  ne_one : χ ≠ 1
  prim : χ.IsPrimitive
  inv : χ⁻¹ = χ
  root : χ.rootNumber = 1

/-- `½ log N`. -/
def halfLog (N : ℕ) : ℂ := ((Real.log N / 2 : ℝ) : ℂ)

/-- `F(s) = N^{s/2} Λ(s, χ)`, written `e^{(½ log N) s} Λ(s, χ)`. -/
def Fχ (s : ℂ) : ℂ := Complex.exp (halfLog N * s) * DirichletCharacter.completedLFunction χ s

variable {χ}

theorem natCast_cpow_eq_exp (z : ℂ) : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast NeZero.ne N)]
  congr 2
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg N)]

theorem Fχ_one_sub (hR : RealPrim χ) (s : ℂ) : Fχ χ (1 - s) = Fχ χ s := by
  unfold Fχ
  rw [hR.prim.completedLFunction_one_sub s, hR.inv, hR.root, mul_one, natCast_cpow_eq_exp, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  unfold halfLog
  push_cast
  ring

theorem differentiable_Fχ (hR : RealPrim χ) : Differentiable ℂ (Fχ χ) := by
  unfold Fχ
  exact ((differentiable_id.const_mul _).cexp).mul (DirichletCharacter.differentiable_completedLFunction hR.ne_one)

theorem completedL_ne_zero_of_one_le_re (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.completedLFunction χ s ≠ 0 := by
  intro h0
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (level_ne_one χ hχ))
  rw [h0, zero_div] at hL
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs hL

theorem Fχ_eq_zero_iff (s : ℂ) : Fχ χ s = 0 ↔ DirichletCharacter.completedLFunction χ s = 0 := by
  unfold Fχ
  rw [mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

theorem Fχ_strip (hR : RealPrim χ) (ρ : ℂ) (h : Fχ χ ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra hc
    have h1 : 1 ≤ (1 - ρ).re := by simp; linarith
    have h2 : Fχ χ (1 - ρ) = 0 := by rw [Fχ_one_sub hR]; exact h
    exact completedL_ne_zero_of_one_le_re hR.ne_one h1 ((Fχ_eq_zero_iff _).1 h2)
  · by_contra hc
    exact completedL_ne_zero_of_one_le_re hR.ne_one (not_lt.1 hc) ((Fχ_eq_zero_iff _).1 h)

theorem Fχ_zero_ne (hR : RealPrim χ) : Fχ χ 0 ≠ 0 := by
  have h := Fχ_one_sub hR 0
  rw [sub_zero] at h
  rw [← h]
  intro h1
  exact completedL_ne_zero_of_one_le_re hR.ne_one (by simp) ((Fχ_eq_zero_iff _).1 h1)

/-- The parity shift: `gammaFactor χ s = Γℝ(s + a)` with `a = 0` (even) or `a = 1` (odd). -/
theorem gammaFactor_shift (χ : DirichletCharacter ℂ N) :
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ ∀ s : ℂ, χ.gammaFactor s = Gammaℝ (s + a) := by
  rcases χ.even_or_odd with h | h
  · exact ⟨0, Or.inl rfl, fun s => by rw [h.gammaFactor_def]; simp⟩
  · exact ⟨1, Or.inr rfl, fun s => by rw [h.gammaFactor_def]; simp⟩

theorem two_log_two_le {r : ℝ} (hr : 2 ≤ r) : 2 * Real.log 2 ≤ r * Real.log r := by
  have hl : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem const_le_rlogr {K r : ℝ} (hK : 0 ≤ K) (hr : 2 ≤ r) :
    K ≤ K / (2 * Real.log 2) * r * Real.log r := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := two_log_two_le hr
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Growth on `Re s ≥ 2`. -/
theorem Fχ_growth_right (hR : RealPrim χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re → ‖Fχ χ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  obtain ⟨a, ha, hγ⟩ := gammaFactor_shift χ
  have ha0 : 0 ≤ a := by rcases ha with h | h <;> simp [h]
  have ha1 : a ≤ 1 := by rcases ha with h | h <;> simp [h]
  set c : ℝ := Real.log N / 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨9 + |c| / Real.log 2, by positivity, fun s hs => ?_⟩
  set r := ‖s‖ with hr
  have hσr : s.re ≤ r := Complex.re_le_norm s
  have hr2 : 2 ≤ r := le_trans hs hσr
  have hlogr : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr2
  have hrlogr := two_log_two_le hr2
  have hs0 : 0 < s.re := by linarith
  have hγne : χ.gammaFactor s ≠ 0 := by
    rw [hγ s]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hΛ : DirichletCharacter.completedLFunction χ s = χ.gammaFactor s * DirichletCharacter.LFunction χ s := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (level_ne_one χ hR.ne_one))]
    field_simp
  have hwre : (s + (a:ℂ)).re = s.re + a := by simp
  have hG := norm_Gammaℝ_le (s + (a:ℂ)) (by rw [hwre]; linarith)
  rw [hwre] at hG
  have hL := norm_LFunction_le χ s hs
  have hexp : ‖Complex.exp (halfLog N * s)‖ = Real.exp (c * s.re) := by
    rw [Complex.norm_exp]
    congr 1
    unfold halfLog
    rw [← hc]
    simp
  have hlogσ : Real.log (s.re + a) ≤ 2 * Real.log r := by
    have h1 : Real.log (s.re + a) ≤ Real.log (2 * r) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * r) = Real.log 2 + Real.log r := Real.log_mul (by norm_num) (by linarith)
    linarith
  have hlogσ0 : 0 ≤ Real.log (s.re + a) := Real.log_nonneg (by linarith)
  have hcs : c * s.re ≤ |c| / Real.log 2 * r * Real.log r := by
    have h1 : c * s.re ≤ |c| * r := by
      calc c * s.re ≤ |c * s.re| := le_abs_self _
        _ = |c| * s.re := by rw [abs_mul, abs_of_pos hs0]
        _ ≤ |c| * r := mul_le_mul_of_nonneg_left hσr (abs_nonneg _)
    have h2 : |c| * r ≤ |c| / Real.log 2 * r * Real.log r := by
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hl2]
      have : r * Real.log 2 ≤ r * Real.log r := mul_le_mul_of_nonneg_left hlogr (by linarith)
      nlinarith [abs_nonneg c]
    linarith
  have hG2 : 2 * (s.re + a) * Real.log (s.re + a) ≤ 8 * r * Real.log r := by
    have h1 : s.re + a ≤ 2 * r := by linarith
    have hlr0 : 0 ≤ Real.log r := by linarith
    calc 2 * (s.re + a) * Real.log (s.re + a) ≤ 2 * (2 * r) * (2 * Real.log r) := by
          apply mul_le_mul (by linarith) hlogσ hlogσ0 (by positivity)
      _ = 8 * r * Real.log r := by ring
  have h2le : (2:ℝ) ≤ Real.exp (r * Real.log r) := by
    have := Real.add_one_le_exp (r * Real.log r)
    have h9 := Real.log_two_gt_d9
    nlinarith
  calc ‖Fχ χ s‖ = Real.exp (c * s.re) * (‖Gammaℝ (s + a)‖ * ‖DirichletCharacter.LFunction χ s‖) := by
        unfold Fχ
        rw [norm_mul, hexp, hΛ, norm_mul, hγ s]
    _ ≤ Real.exp (|c| / Real.log 2 * r * Real.log r)
          * (Real.exp (8 * r * Real.log r) * Real.exp (r * Real.log r)) := by
        apply mul_le_mul (Real.exp_le_exp.mpr hcs) _ (by positivity) (by positivity)
        exact mul_le_mul (hG.trans (Real.exp_le_exp.mpr hG2)) (hL.trans h2le) (norm_nonneg _) (by positivity)
    _ = Real.exp ((9 + |c| / Real.log 2) * r * Real.log r) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- **Order-one growth of `F`.** -/
theorem Fχ_growth (hR : RealPrim χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖Fχ χ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  obtain ⟨CA, hCA, hA⟩ := Fχ_growth_right hR
  obtain ⟨M, hM0, hM⟩ := completedL_bounded_strip χ hR.ne_one (-1) 2
  set c : ℝ := Real.log N / 2 with hc
  set K : ℝ := 2 * |c| + Real.log (M + 1) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
    positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * CA + K / (2 * Real.log 2) + 1, by positivity, fun s hs => ?_⟩
  set r := ‖s‖ with hr
  have hrlogr0 : 0 ≤ r * Real.log r := by
    have := two_log_two_le hs; linarith
  have hmono : ∀ C' : ℝ, C' ≤ 4 * CA + K / (2 * Real.log 2) + 1 →
      Real.exp (C' * r * Real.log r) ≤ Real.exp ((4 * CA + K / (2 * Real.log 2) + 1) * r * Real.log r) := by
    intro C' hC'
    apply Real.exp_le_exp.mpr
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC' hrlogr0
  rcases le_or_gt 2 s.re with h2 | h2
  · refine (hA s h2).trans (hmono CA ?_)
    have : 0 ≤ K / (2 * Real.log 2) := by positivity
    linarith
  rcases le_or_gt (-1) s.re with h1 | h1
  · -- the strip
    have hb := hM s h1 h2.le
    have hexp : ‖Complex.exp (halfLog N * s)‖ ≤ Real.exp (2 * |c|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (halfLog N * s).re = c * s.re := by unfold halfLog; rw [← hc]; simp
      rw [this]
      have habs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2.le⟩
      calc c * s.re ≤ |c * s.re| := le_abs_self _
        _ = |c| * |s.re| := abs_mul _ _
        _ ≤ |c| * 2 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = 2 * |c| := by ring
    have hMle : M ≤ Real.exp (Real.log (M + 1)) := by
      rw [Real.exp_log (by linarith)]; linarith
    calc ‖Fχ χ s‖ = ‖Complex.exp (halfLog N * s)‖ * ‖DirichletCharacter.completedLFunction χ s‖ := by
          unfold Fχ; rw [norm_mul]
      _ ≤ Real.exp (2 * |c|) * Real.exp (Real.log (M + 1)) :=
          mul_le_mul hexp (hb.trans hMle) (norm_nonneg _) (by positivity)
      _ = Real.exp K := by rw [← Real.exp_add]
      _ ≤ Real.exp (K / (2 * Real.log 2) * r * Real.log r) :=
          Real.exp_le_exp.mpr (const_le_rlogr hK0 hs)
      _ ≤ _ := hmono _ (by have : 0 ≤ CA := hCA.le; linarith)
  · -- the left: the functional equation
    have hre : 2 ≤ (1 - s).re := by simp; linarith
    have hb := hA (1 - s) hre
    rw [Fχ_one_sub hR] at hb
    set r' := ‖1 - s‖ with hr'
    have hr'2 : 2 ≤ r' := le_trans hre (Complex.re_le_norm _)
    have hr'le : r' ≤ 2 * r := by
      have := norm_sub_le (1:ℂ) s
      simp at this
      rw [hr']
      linarith
    have hlogr' : Real.log r' ≤ 2 * Real.log r := by
      have h1 : Real.log r' ≤ Real.log (2 * r) := Real.log_le_log (by linarith) hr'le
      have h2 : Real.log (2 * r) = Real.log 2 + Real.log r := Real.log_mul (by norm_num) (by linarith)
      have h3 : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hs
      linarith
    have hlogr'0 : 0 ≤ Real.log r' := Real.log_nonneg (by linarith)
    have hkey : CA * r' * Real.log r' ≤ (4 * CA) * r * Real.log r := by
      have : r' * Real.log r' ≤ (2 * r) * (2 * Real.log r) :=
        mul_le_mul hr'le hlogr' hlogr'0 (by linarith)
      nlinarith
    calc ‖Fχ χ s‖ ≤ Real.exp (CA * r' * Real.log r') := hb
      _ ≤ Real.exp ((4 * CA) * r * Real.log r) := Real.exp_le_exp.mpr hkey
      _ ≤ _ := hmono _ (by have : 0 ≤ K / (2 * Real.log 2) := by positivity
                           linarith)

/-- The normalised `Ξ = F/(2F(0))`. -/
def Ξχ (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := Fχ χ s / (2 * Fχ χ 0)

/-- **`Ξχ` has the shape of `ξ`.** -/
theorem zeroData (hR : RealPrim χ) : RH.FieldWeilLevels.Xi.ZeroData (Ξχ χ) where
  differentiable := (differentiable_Fχ hR).div_const _
  zero_eq := by
    unfold Ξχ
    have h := Fχ_zero_ne hR
    field_simp
  one_sub := fun s => by unfold Ξχ; rw [Fχ_one_sub hR]
  strip := fun s hs => by
    have h0 := Fχ_zero_ne hR
    unfold Ξχ at hs
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero h0)] at hs
    exact Fχ_strip hR s hs
  growth := by
    obtain ⟨C, hC, hF⟩ := Fχ_growth hR
    set D : ℝ := ‖2 * Fχ χ 0‖ with hD
    have hD0 : 0 < D := norm_pos_iff.mpr (mul_ne_zero two_ne_zero (Fχ_zero_ne hR))
    set K : ℝ := |Real.log D| with hK
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨C + K / (2 * Real.log 2), by positivity, fun s hs => ?_⟩
    have hb := hF s hs
    have hK' := const_le_rlogr (abs_nonneg (Real.log D)) hs
    calc ‖Ξχ χ s‖ = ‖Fχ χ s‖ / D := by unfold Ξχ; rw [norm_div]
      _ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) / D := div_le_div_of_nonneg_right hb hD0.le
      _ = Real.exp (C * ‖s‖ * Real.log ‖s‖ - Real.log D) := by
          rw [Real.exp_sub, Real.exp_log hD0]
      _ ≤ Real.exp ((C + K / (2 * Real.log 2)) * ‖s‖ * Real.log ‖s‖) := by
          apply Real.exp_le_exp.mpr
          have : -Real.log D ≤ K := by rw [hK]; exact neg_le_abs _
          nlinarith

/-- The twisted von Mangoldt coefficient `Λ(n) Re χ(n)`. -/
def cχ (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ := Λ n * (χ n).re

theorem logDeriv_eventuallyEq {f g : ℂ → ℂ} {s : ℂ} (h : f =ᶠ[nhds s] g) : logDeriv f s = logDeriv g s := by
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

/-- **The right-line form of `Ξχ′/Ξχ`.** On `Re s > 1`,
`Ξχ′/Ξχ(s) = ½ log N + Γℝ′/Γℝ(s + a) − Σ_n Λ(n) χ(n) n^{−s}` for a real character `χ` of parity `a`. -/
theorem rightLine (hR : RealPrim χ) (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Gammaℝ (s + a))
    (hreal : ∀ n : ℕ, (((χ n).re : ℝ) : ℂ) = χ n) :
    RH.FieldWeilLevels.Formula.RightLine (Ξχ χ) a (Real.log N / 2) (cχ χ) where
  a_nonneg := by rcases ha with h | h <;> simp [h]
  c_bound := fun n => by
    unfold cχ
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : |(χ n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    have h0 := @ArithmeticFunction.vonMangoldt_nonneg n
    nlinarith [abs_nonneg (χ n).re]
  split := fun s hs => by
    have hχ := hR.ne_one
    have hN1 := level_ne_one χ hχ
    have hs0 : 0 < s.re := by linarith
    have ha0 : 0 ≤ a := by rcases ha with h | h <;> simp [h]
    have hΛne : DirichletCharacter.completedLFunction χ s ≠ 0 := completedL_ne_zero_of_one_le_re hχ hs.le
    -- Ξ = const * F
    have hΞ : Ξχ χ = fun z => (2 * Fχ χ 0)⁻¹ * Fχ χ z := by
      funext z; unfold Ξχ; rw [div_eq_inv_mul]
    rw [hΞ, logDeriv_const_mul s _ (inv_ne_zero (mul_ne_zero two_ne_zero (Fχ_zero_ne hR)))]
    -- F = exp · Λ
    have hF : Fχ χ = fun z => Complex.exp (halfLog N * z) * DirichletCharacter.completedLFunction χ z := rfl
    rw [hF, logDeriv_mul (f := fun z => Complex.exp (halfLog N * z))
      (g := DirichletCharacter.completedLFunction χ) s (Complex.exp_ne_zero _) hΛne (by fun_prop)
      ((DirichletCharacter.differentiable_completedLFunction hχ) s),
      RH.FieldWeilLevels.Xi.logDeriv_exp_mul]
    -- Λ = Γℝ(· + a) · L near s
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hGne : ∀ z : ℂ, 0 < z.re → Gammaℝ (z + a) ≠ 0 := fun z hz =>
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have heq : DirichletCharacter.completedLFunction χ =ᶠ[nhds s]
        fun z => Gammaℝ (z + a) * DirichletCharacter.LFunction χ z := by
      filter_upwards [hopen.mem_nhds hs0] with z hz
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN1), hγ z]
      field_simp [hGne z hz]
    rw [logDeriv_eventuallyEq heq]
    have hGdiff : DifferentiableAt ℂ (fun z : ℂ => Gammaℝ (z + a)) s :=
      (RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ (by simp; linarith)).comp s
        (differentiableAt_id.add_const _)
    have hLne : DirichletCharacter.LFunction χ s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
    rw [logDeriv_mul (f := fun z : ℂ => Gammaℝ (z + a)) (g := DirichletCharacter.LFunction χ) s (hGne s hs0) hLne hGdiff (DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ))]
    -- the Γ piece
    have hcomp : logDeriv (fun z : ℂ => Gammaℝ (z + a)) s = logDeriv Gammaℝ (s + a) := by
      have h := logDeriv_comp (f := Gammaℝ) (g := fun z : ℂ => z + a) (x := s)
        (RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ (by simp; linarith))
        (differentiableAt_id.add_const _)
      rw [show (Gammaℝ ∘ fun z : ℂ => z + a) = fun z => Gammaℝ (z + a) from rfl] at h
      rw [h, deriv_add_const, deriv_id'', mul_one]
    rw [hcomp]
    -- the L piece
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hLS : DirichletCharacter.LFunction χ =ᶠ[nhds s] LSeries (fun n => χ n) := by
      filter_upwards [hopen1.mem_nhds hs] with z hz
      exact DirichletCharacter.LFunction_eq_LSeries χ hz
    rw [logDeriv_eventuallyEq hLS]
    have htw := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
    have hsum : LSeries ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => ((Λ n : ℝ) : ℂ)) s
        = ∑' n : ℕ, ((cχ χ n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
      unfold LSeries
      refine tsum_congr fun n => ?_
      have h0 : ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => ((Λ n : ℝ) : ℂ)) 0 = 0 := by
        simp [ArithmeticFunction.map_zero]
      rw [LSeries.term_def₀ h0]
      unfold cχ
      simp only [Pi.mul_apply]
      push_cast
      rw [hreal n]
      ring
    rw [← hsum, htw, show logDeriv (LSeries fun n : ℕ => χ (n : ZMod N)) s
        = deriv (LSeries fun n : ℕ => χ (n : ZMod N)) s / LSeries (fun n : ℕ => χ (n : ZMod N)) s
        from logDeriv_apply _ _]
    unfold halfLog
    ring

end Character

end RH.FieldWeilLevels.LChi
