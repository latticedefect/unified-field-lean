import Vendor.Whole.Dec29.EichlerSelberg.PeriodPoly

/-!
# The period polynomial of `Δ`, Eichler–Shimura on `ℍ`, and Eichler–Selberg for `τ` at every prime

`ρ_j = ∫_0^∞ Δ(it) tʲ dt` (`ρΔ`, real: `ρΔ_eq`). The period polynomial is
`r_Δ(X) = Σ_{k ≤ 10} c_k X^k`, `c_k = −i^{k+1} C(10, k) ρ_{10−k}` (`periodPolyΔ`), i.e. `r_Δ(z) = −i ∫_0^∞ Δ(it)(t + iz)¹⁰ dt`.

* **`period_eq_on_upper`**: `Δ̃ − Δ̃|S = r_Δ` on `ℍ` — on `iℝ₊` by `period_I_mul` and `eval_periodPoly_I_mul`, then on
  `ℍ` by the identity theorem.
* `coeff_odd_im`, `coeff_even_re`: the odd coefficients of `r_Δ` are real, the even ones imaginary.
* `ρR_ne_zero`: every moment is nonzero — `Δ(it)` is real, continuous and never `0` on `(0, ∞)`, so of one sign
  (intermediate values). Hence `c_1 = 10 ρ_9 ≠ 0` and `c_2 = 45 i ρ_8 ≠ 0`.
* **`periodDataΔ`**: `PeriodData p` for every prime `p`, with `F = Δ̃` and the Hecke relation `gsum_eichlerΔ`
  (`τ` linked to the record's by `RH.EtaExpansion.tauLink`, `RH.HeckeTau.leech_tau_eq`).
* **`eichlerSelberg12`**: `RH.WeilES.EichlerSelberg12 p` at every prime `p`, no hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Complex Filter MeasureTheory Set Polynomial Topology
open scoped Real

/-! ## The moments are real and nonzero -/

/-- The real moments `∫_0^∞ Δ(it) tʲ dt`. -/
def ρR (j : ℕ) : ℝ := ∫ t in Ioi 0, (gΔ t).re * t ^ j

theorem ρΔ_eq (j : ℕ) : ρΔ j = (ρR j : ℂ) := by
  rw [ρΔ, ρR, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  push_cast
  rw [gΔ_ofReal ht]

theorem gΔ_re_ne_zero {t : ℝ} (ht : 0 < t) : (gΔ t).re ≠ 0 := fun h =>
  gΔ_ne_zero ht (by rw [← gΔ_ofReal ht, h]; simp)

theorem gΔ_re_neg_of_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : (gΔ a).re < 0) : (gΔ b).re < 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : uIcc a b ⊆ Ioi 0 := fun c hc => by
    rcases Set.mem_uIcc.1 hc with h | h
    · exact lt_of_lt_of_le ha h.1
    · exact lt_of_lt_of_le hb h.1
  have hc : ContinuousOn (fun t => (gΔ t).re) (uIcc a b) :=
    (Complex.continuous_re.comp_continuousOn continuousOn_gΔ).mono hsub
  obtain ⟨c, hcI, hc0⟩ := intermediate_value_uIcc hc (Set.mem_uIcc.2 (Or.inl ⟨h1.le, hcon⟩))
  exact gΔ_re_ne_zero (hsub hcI) hc0

/-- **`Δ(it)` has one sign on `(0, ∞)`.** -/
theorem gΔ_re_sign : (∀ t : ℝ, 0 < t → 0 < (gΔ t).re) ∨ (∀ t : ℝ, 0 < t → (gΔ t).re < 0) := by
  rcases lt_or_gt_of_ne (gΔ_re_ne_zero one_pos) with h1 | h1
  · exact Or.inr fun t ht => gΔ_re_neg_of_neg one_pos ht h1
  · refine Or.inl fun t ht => ?_
    by_contra hcon
    push Not at hcon
    have := gΔ_re_neg_of_neg ht one_pos (lt_of_le_of_ne hcon (gΔ_re_ne_zero ht))
    linarith

theorem integral_Ioi_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hpos : ∀ t : ℝ, 0 < t → 0 < f t) :
    0 < ∫ t in Ioi 0, f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hf]
  · have e : Function.support f ∩ Ioi 0 = Ioi 0 := by
      ext t
      exact ⟨fun h => h.2, fun ht => ⟨(hpos t ht).ne', ht⟩⟩
    rw [e]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le

theorem integrableOn_ρR (j : ℕ) : IntegrableOn (fun t : ℝ => (gΔ t).re * t ^ j) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => RCLike.re (gΔ t * (t : ℂ) ^ j)) (Ioi 0) := (integrableOn_gΔ_pow j).re
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [RCLike.re_to_complex]
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Every moment of `Δ` on the imaginary axis is nonzero.** -/
theorem ρR_ne_zero (j : ℕ) : ρR j ≠ 0 := by
  rcases gΔ_re_sign with hpos | hneg
  · exact (integral_Ioi_pos (integrableOn_ρR j) fun t ht => mul_pos (hpos t ht) (pow_pos ht j)).ne'
  · have h := integral_Ioi_pos (integrableOn_ρR j).neg fun t ht =>
      neg_pos.2 (mul_neg_of_neg_of_pos (hneg t ht) (pow_pos ht j))
    simp only [Pi.neg_apply] at h
    rw [integral_neg] at h
    rw [ρR]
    linarith

/-! ## The period polynomial -/

/-- The coefficients `c_k = −i^{k+1} C(10, k) ρ_{10−k}`. -/
def cP (k : ℕ) : ℂ := -(I ^ (k + 1)) * (Nat.choose 10 k : ℂ) * ρΔ (10 - k)

/-- `r_Δ = Σ_{k ≤ 10} c_k X^k`. -/
def periodPolyC : ℂ[X] := ∑ k ∈ Finset.range 11, C (cP k) * X ^ k

theorem periodPolyC_mem : periodPolyC ∈ degreeLT ℂ (10 + 1) := by
  rw [periodPolyC]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [mem_degreeLT]
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  have := Finset.mem_range.1 hk
  exact_mod_cast this

/-- **The period polynomial of `Δ`**, in `V₁₀`. -/
def periodPolyΔ : degreeLT ℂ (10 + 1) := ⟨periodPolyC, periodPolyC_mem⟩

theorem coeff_periodPolyΔ (k : ℕ) :
    ((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k = if k < 11 then cP k else 0 := by
  show periodPolyC.coeff k = _
  rw [periodPolyC, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- `r_Δ(iy) = −i ∫_0^∞ Δ(it)(t − y)¹⁰ dt`. -/
theorem eval_periodPoly_I_mul (y : ℝ) :
    ((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]).eval (I * y) =
      -I * ∫ t in Ioi 0, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 := by
  show periodPolyC.eval (I * y) = _
  rw [integral_gΔ_sub, periodPolyC, eval_finsetSum, Finset.mul_sum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_range_reflect (fun k => cP k * (I * (y : ℂ)) ^ k) 11]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 11 := Finset.mem_range.1 hj
  rw [show 11 - 1 - j = 10 - j by omega]
  simp only [cP]
  rw [show 10 - (10 - j) = j by omega, Nat.choose_symm (by omega : j ≤ 10)]
  push_cast
  have hII : I ^ (10 - j) * I ^ (10 - j) = (-1) ^ (10 - j) := by rw [← mul_pow, I_mul_I]
  rw [neg_pow, ← hII, mul_pow, pow_succ]
  ring

/-- **Eichler–Shimura for `Δ` on `ℍ`**: `Δ̃(z) − z¹⁰ Δ̃(−1/z) = r_Δ(z)`. -/
theorem period_eq_on_upper {z : ℂ} (hz : 0 < z.im) :
    eichlerΔ z - slashF 10 S eichlerΔ z = ((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]).eval z := by
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hU
  set Pp : ℂ[X] := ((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]) with hPp
  set f : ℂ → ℂ := fun z => eichlerΔ z - z ^ 10 * eichlerΔ (-1 / z) - Pp.eval z with hf
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : ∀ w ∈ U, w ≠ 0 := fun w hw h => by
    have : 0 < w.im := hw
    simp [h] at this
  have h1 : DifferentiableOn ℂ (fun w : ℂ => -1 / w) U :=
    (differentiableOn_const _).div differentiableOn_id hne
  have h2 : DifferentiableOn ℂ (fun w : ℂ => eichlerΔ (-1 / w)) U :=
    differentiableOn_eichlerΔ.comp h1 (fun w hw => im_neg_inv_pos hw)
  have hd : DifferentiableOn ℂ f U :=
    (differentiableOn_eichlerΔ.sub ((differentiableOn_id.pow 10).mul h2)).sub
      Pp.differentiable.differentiableOn
  have hA := hd.analyticOnNhd hUo
  have hI : (I : ℂ) ∈ U := by show 0 < (I : ℂ).im; simp
  have hfreq : ∃ᶠ w in 𝓝[≠] (I : ℂ), f w = 0 := by
    have hT : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (I : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => I * (t : ℂ) := by fun_prop
        have := hc.tendsto 1
        simp only [Complex.ofReal_one, mul_one] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        intro h
        simp only [Set.mem_singleton_iff] at h ⊢
        have : (t : ℂ) = 1 := mul_left_cancel₀ Complex.I_ne_zero (h.trans (mul_one I).symm)
        exact ht (by exact_mod_cast this)
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), f (I * (t : ℂ)) = 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), 0 < t :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hpos] with t ht
      have h := period_I_mul ht
      rw [slashF_S] at h
      simp only [hf]
      rw [h, hPp, eval_periodPoly_I_mul, sub_self]
    exact hT.frequently hev.frequently
  have hP : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have h := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP hI hfreq (show z ∈ U from hz)
  have h' : f z = 0 := h
  rw [slashF_S]
  exact sub_eq_zero.1 h'

/-! ## The coefficients -/

theorem cP_odd {k : ℕ} (hk : Odd k) :
    cP k = ((-(Nat.choose 10 k : ℝ) * ρR (10 - k) * (-1) ^ (k / 2 + 1) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (2 * m + 1) / 2 = m := by omega
  rw [cP, ρΔ_eq, hm, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, I_sq]
  push_cast
  ring

theorem cP_even {k : ℕ} (hk : Even k) :
    cP k = ((-(Nat.choose 10 k : ℝ) * ρR (10 - k) * (-1) ^ (k / 2) : ℝ) : ℂ) * I := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (m + m) / 2 = m := by omega
  rw [cP, ρΔ_eq, hm, show m + m + 1 = 2 * m + 1 by ring, pow_succ, pow_mul, I_sq]
  push_cast
  ring

theorem coeff_odd_im (k : ℕ) (hk : Odd k) : (((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k).im = 0 := by
  rw [coeff_periodPolyΔ]
  split_ifs
  · rw [cP_odd hk, Complex.ofReal_im]
  · simp

theorem coeff_even_re (k : ℕ) (hk : Even k) :
    (((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k).re = 0 := by
  rw [coeff_periodPolyΔ]
  split_ifs
  · rw [cP_even hk, Complex.re_ofReal_mul]; simp
  · simp

theorem coeff_one_ne : ((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff 1 ≠ 0 := by
  rw [coeff_periodPolyΔ, if_pos (by norm_num), cP_odd (by decide)]
  norm_num
  exact ρR_ne_zero 9

theorem coeff_two_ne : ((periodPolyΔ : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff 2 ≠ 0 := by
  rw [coeff_periodPolyΔ, if_pos (by norm_num), cP_even (by decide)]
  norm_num
  exact ⟨Nat.choose_ne_zero (by norm_num), ρR_ne_zero 8⟩

/-! ## `PeriodData p` and Eichler–Selberg -/

/-- Mathlib's `τ(p)` is the record's `τ(p)`. -/
theorem aΔ_eq_tau {n : ℕ} (hn : 0 < n) : aΔ n = ((RH.Rank16Holonomy.tau n : ℤ) : ℂ) := by
  show RH.HeckeTau.tau n = _
  rw [← RH.HeckeTau.leech_tau_eq, ← RH.EtaExpansion.tauLink n hn]

/-- **Eichler–Shimura for `Δ` at `p`**: the analytic input of `eichlerSelberg12_of_periodData`, for every prime. -/
def periodDataΔ {p : ℕ} (hp : p.Prime) : PeriodData p where
  F := eichlerΔ
  P := periodPolyΔ
  periodic := eichlerΔ_periodic
  period := fun _ hu => period_eq_on_upper hu
  hecke := fun _ hu => by
    have := Fact.mk hp
    rw [gsum_eichlerΔ p hu, aΔ_eq_tau hp.pos]
  odd_real := coeff_odd_im
  even_imag := coeff_even_re
  coeff_one := coeff_one_ne
  coeff_two := coeff_two_ne

/-- **Eichler–Selberg for `τ`, at every prime `p`**: `τ(p) = −½ Σ_{t² < 4p} h₁₀(t, p) H(4p − t²) − 1`
(`RH.WeilES.EichlerSelberg12`, the divisor term being `½ · 2` at a prime), with no hypothesis. -/
theorem eichlerSelberg12 {p : ℕ} (hp : p.Prime) : RH.WeilES.EichlerSelberg12 p :=
  eichlerSelberg12_of_periodData hp (periodDataΔ hp)

end RH.EichlerSelberg
