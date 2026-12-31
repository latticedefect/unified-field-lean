import Vendor.Whole.Dec30.QueEisenstein.RankinEdges

/-!
# `W(u) = u(u − 1) R(u) π^u/Γ(u)` grows polynomially on `−1 ≤ Re u ≤ 2`

**Hits used by name.** `rsG`, `rsG_eq`, `rsW`, `differentiable_rsW`, `norm_rsW_right`, `completedZeta_two_mul_eq`,
`Gamma_ne_zero_of_re_pos`, `norm_cpow_pi` (`RankinEdges.lean`); `pl_strip` (`StripPL.lean`); `norm_rsR_div_le`,
`completedZeta_two_mul_ne` (`ComplexUnfold.lean`); `HeckeWave.rsR_one_sub` (`RankinTheta.lean`);
`RH.FieldWeilLevels.LChi.mellin_bounded_strip`; `SelbergZeros.reciprocal_gamma_bound`;
`P2MW…Zeta23.RvM.norm_riemannZeta_le_of_two_le_re`. Mathlib: `Complex.Gamma_add_one`, `Complex.Gamma_conj`,
`Complex.Gamma_neg_nat_eq_zero`, `IsStrongFEPair.hasMellin`.

**New.** `norm_Gamma_ratio` (`‖Γ(2 − it)‖ = ‖1 − it‖ |t| ‖−1 + it‖ ‖Γ(−1 + it)‖`, exactly), `norm_rsW_left`,
`norm_rsW_growth`, **`rsW_poly`**: `‖W(u)‖ ≤ C (1 + ‖u‖)^5` on `−1 ≤ Re u ≤ 2`.

**What it teaches.** The convexity bound for the Rankin–Selberg function in the critical strip comes from two exact Gamma
identities at integer abscissae (the functional equation `R(1 − u) = R(u)` sends `Re u = −1` to `Re u = 2`, where the
Dirichlet series converges) and the maximum principle; no asymptotic formula for `Γ` is needed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **`‖Γ(2 − it)‖ = ‖1 − it‖ |t| ‖−1 + it‖ ‖Γ(−1 + it)‖`** for `t ≠ 0`. -/
theorem norm_Gamma_ratio {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (2 - t * I)‖ =
      ‖(1 : ℂ) - t * I‖ * |t| * ‖(-1 : ℂ) + t * I‖ * ‖Complex.Gamma (-1 + t * I)‖ := by
  have hre : ∀ c : ℂ, c.re ≠ 0 → c ≠ 0 := fun c hc h => hc (by rw [h, Complex.zero_re])
  have e1 : Complex.Gamma (t * I) = (-1 + t * I) * Complex.Gamma (-1 + t * I) := by
    have := Complex.Gamma_add_one (-1 + t * I) (hre _ (by simp))
    rwa [show -1 + (t : ℂ) * I + 1 = t * I by ring] at this
  have e2 : Complex.Gamma (2 - t * I) = (1 - t * I) * Complex.Gamma (1 - t * I) := by
    have := Complex.Gamma_add_one (1 - t * I) (hre _ (by simp))
    rwa [show 1 - (t : ℂ) * I + 1 = 2 - t * I by ring] at this
  have e3 : Complex.Gamma (1 - t * I) = (-(t * I)) * Complex.Gamma (-(t * I)) := by
    have := Complex.Gamma_add_one (-(t * I)) (neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 ht) I_ne_zero))
    rwa [show -((t : ℂ) * I) + 1 = 1 - t * I by ring] at this
  have e4 : Complex.Gamma (-(t * I)) = starRingEnd ℂ (Complex.Gamma (t * I)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [Complex.conj_ofReal]
  rw [e2, e3, e4, norm_mul, norm_mul, norm_neg, Complex.norm_conj, e1, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs]
  ring

theorem rsM_nonneg (ψ : ℂ → ℂ) : 0 ≤ rsM ψ := integral_nonneg fun z => by positivity

theorem integral_Fr_nonneg (ψ : ℂ → ℂ) (σ : ℝ) : 0 ≤ ∫ y in Ioi (0 : ℝ), y ^ (σ - 2) * Fr ψ y :=
  setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) => mul_nonneg (Real.rpow_nonneg hy.le _) (Fr_nonneg y)

/-- **The left edge** `Re u = −1`. -/
theorem norm_rsW_left (hw : HeckeWave ψ s lam) {u : ℂ} (hu : u.re = -1) :
    ‖rsW hw u‖ ≤ π ^ (-(3 : ℝ)) * (π ^ 2 / 6) * ((∫ y in Ioi (0 : ℝ), y ^ ((2 : ℝ) - 2) * Fr ψ y) / 2) *
      (1 + ‖u‖) ^ 5 := by
  have hI := integral_Fr_nonneg ψ 2
  set t : ℝ := u.im with htdef
  have hu' : u = -1 + t * I := Complex.ext (by simp [hu]) (by simp [htdef])
  by_cases ht : t = 0
  · have hum : u = -((1 : ℕ) : ℂ) := by rw [hu', ht]; simp
    rw [rsW, hum, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero, norm_zero]
    positivity
  have hu0 : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hu; norm_num at hu
  have hu1 : u ≠ 1 := fun h => by rw [h, Complex.one_re] at hu; norm_num at hu
  set v : ℂ := 1 - u with hv
  have hvre : v.re = 2 := by simp [hv, hu]; norm_num
  have hΓu : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero fun m h => ht (by
    have := congrArg Complex.im h; simpa [htdef] using this)
  have hΛ := completedZeta_two_mul_ne (w := v) (by rw [hvre]; norm_num)
  have key : rsW hw u = u * (u - 1) * (hw.rsR v / completedRiemannZeta (2 * v)) * riemannZeta (2 * v) *
      ((π : ℂ) ^ (-v) * (π : ℂ) ^ u) * (Complex.Gamma v / Complex.Gamma u) := by
    have hζv : riemannZeta (2 * v) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [hvre]; norm_num)
    have hΓv : Complex.Gamma v ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hvre]; norm_num)
    have hπv : (π : ℂ) ^ (-v) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => Real.pi_ne_zero (by exact_mod_cast h.1)
    rw [rsW, rsG_eq hw hu0 hu1, ← hw.rsR_one_sub u, ← hv]
    rw [completedZeta_two_mul_eq (by rw [hvre]; norm_num)] at hΛ ⊢
    field_simp
  have hv' : v = 2 - t * I := by rw [hv, hu']; ring
  have hratio : ‖Complex.Gamma v‖ / ‖Complex.Gamma u‖ ≤ (1 + ‖u‖) ^ 3 := by
    rw [hv', norm_Gamma_ratio ht, ← hu', div_le_iff₀ (norm_pos_iff.2 hΓu)]
    have h1 : ‖(1 : ℂ) - t * I‖ ≤ 1 + ‖u‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, htdef]
      linarith [Complex.abs_im_le_norm u]
    have h2 : |t| ≤ 1 + ‖u‖ := by rw [htdef]; linarith [Complex.abs_im_le_norm u]
    have h3 : ‖u‖ ≤ 1 + ‖u‖ := by linarith
    have hn := norm_nonneg (Complex.Gamma u)
    calc ‖(1 : ℂ) - t * I‖ * |t| * ‖u‖ * ‖Complex.Gamma u‖
        ≤ (1 + ‖u‖) * (1 + ‖u‖) * (1 + ‖u‖) * ‖Complex.Gamma u‖ := by gcongr
      _ = (1 + ‖u‖) ^ 3 * ‖Complex.Gamma u‖ := by ring
  have hz := P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.norm_riemannZeta_le_of_two_le_re
    (s := 2 * v) (by simp [hvre])
  have hr := norm_rsR_div_le hw (w := v) (by rw [hvre]; norm_num)
  rw [hvre] at hr
  have hπ : ‖(π : ℂ) ^ (-v) * (π : ℂ) ^ u‖ = π ^ (-(3 : ℝ)) := by
    rw [norm_mul, norm_cpow_pi, norm_cpow_pi, ← Real.rpow_add Real.pi_pos]
    congr 1; simp [hvre, hu]; norm_num
  have huu : ‖u‖ * ‖u - 1‖ ≤ (1 + ‖u‖) ^ 2 := by
    have : ‖u - 1‖ ≤ 1 + ‖u‖ := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
    nlinarith [norm_nonneg u, norm_nonneg (u - 1)]
  rw [key, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hπ, norm_div (Complex.Gamma v)]
  calc ‖u‖ * ‖u - 1‖ * ‖hw.rsR v / completedRiemannZeta (2 * v)‖ * ‖riemannZeta (2 * v)‖ * π ^ (-(3 : ℝ)) *
        (‖Complex.Gamma v‖ / ‖Complex.Gamma u‖)
      ≤ (1 + ‖u‖) ^ 2 * ((∫ y in Ioi (0 : ℝ), y ^ ((2 : ℝ) - 2) * Fr ψ y) / 2) * (π ^ 2 / 6) *
          π ^ (-(3 : ℝ)) * (1 + ‖u‖) ^ 3 := by gcongr
    _ = _ := by ring

/-- **Order two inside the strip.** -/
theorem norm_rsW_growth (hw : HeckeWave ψ s lam) :
    ∃ C₀ : ℝ, ∀ u : ℂ, -1 ≤ u.re → u.re ≤ 2 → ‖rsW hw u‖ ≤ C₀ * Real.exp (C₀ * ‖u‖ ^ 2) := by
  obtain ⟨M, hM⟩ := RH.FieldWeilLevels.LChi.mellin_bounded_strip
    (fun s => (hw.rsPair.isStrongFEPair_toStrongFEPair.hasMellin s).1) (-1) 2
  set K : ℝ := max M 0 + rsM ψ with hK
  have hK0 : 0 ≤ K := add_nonneg (le_max_right _ _) (rsM_nonneg ψ)
  set C₀ : ℝ := max (K * π ^ 2 * Real.exp 2) 3 with hC₀
  refine ⟨C₀, fun u hu1 hu2 => ?_⟩
  set x : ℝ := ‖u‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg u
  have hG : ‖rsG hw u‖ ≤ K * (1 + x) ^ 2 := by
    have hΛ : ‖hw.rsPair.Λ₀ u‖ ≤ max M 0 := (hM u hu1 hu2).trans (le_max_left _ _)
    have hu1' : ‖u - 1‖ ≤ 1 + x := by refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
    rw [rsG, norm_div, Complex.norm_ofNat]
    have h1 : ‖u * (u - 1) * hw.rsPair.Λ₀ u + (rsM ψ : ℂ)‖ ≤ x * (1 + x) * max M 0 + rsM ψ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]; gcongr
      · rw [Complex.norm_real, Real.norm_of_nonneg (rsM_nonneg ψ)]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h2 : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith
    have h3 : 1 ≤ (1 + x) ^ 2 := by nlinarith
    have h4 : x * (1 + x) * max M 0 + rsM ψ ≤ K * (1 + x) ^ 2 * 2 := by
      rw [hK]
      nlinarith [mul_le_mul_of_nonneg_right h2 (le_max_right M 0), mul_le_mul_of_nonneg_left h3 (rsM_nonneg ψ),
        le_max_right M 0, rsM_nonneg ψ]
    linarith
  have hπ : ‖(π : ℂ) ^ u‖ ≤ π ^ 2 := by
    rw [norm_cpow_pi]
    calc π ^ u.re ≤ π ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hu2
      _ = π ^ 2 := by norm_num
  have hΓ := SelbergZeros.reciprocal_gamma_bound u
  have he : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    rw [show 2 * x = x + x by ring, Real.exp_add, sq]
    have := Real.add_one_le_exp x
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
  calc ‖rsW hw u‖ = ‖rsG hw u‖ * ‖(π : ℂ) ^ u‖ * ‖(Complex.Gamma u)⁻¹‖ := by rw [rsW, norm_mul, norm_mul]
    _ ≤ K * (1 + x) ^ 2 * π ^ 2 * Real.exp (2 * x + x ^ 2) := by gcongr
    _ ≤ K * Real.exp (2 * x) * π ^ 2 * Real.exp (2 * x + x ^ 2) := by gcongr
    _ = K * π ^ 2 * Real.exp (4 * x + x ^ 2) := by
        have e : Real.exp (4 * x + x ^ 2) = Real.exp (2 * x) * Real.exp (2 * x + x ^ 2) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]; ring
    _ ≤ K * π ^ 2 * Real.exp (2 + 3 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - 1)])) (by positivity)
    _ = K * π ^ 2 * Real.exp 2 * Real.exp (3 * x ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ C₀ * Real.exp (C₀ * x ^ 2) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

/-- **`‖W(u)‖ ≤ C (1 + ‖u‖)^5` on `−1 ≤ Re u ≤ 2`** (Phragmén–Lindelöf). -/
theorem rsW_poly (hw : HeckeWave ψ s lam) :
    ∃ C : ℝ, ∀ u : ℂ, -1 ≤ u.re → u.re ≤ 2 → ‖rsW hw u‖ ≤ C * (1 + ‖u‖) ^ 5 := by
  obtain ⟨C₀, hC₀⟩ := norm_rsW_growth hw
  set I₂ : ℝ := (∫ y in Ioi (0 : ℝ), y ^ ((2 : ℝ) - 2) * Fr ψ y) / 2 with hI₂
  have hI : 0 ≤ I₂ := div_nonneg (integral_Fr_nonneg ψ 2) (by norm_num)
  set C : ℝ := (π ^ 2 / 6) * I₂ with hCdef
  have hC : 0 ≤ C := by positivity
  have hπ3 : π ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  refine pl_strip (differentiable_rsW hw) (by norm_num : (-1 : ℝ) < 2) hC₀ (C := C) (fun u hu => ?_) (fun u hu => ?_)
  · refine (norm_rsW_left hw hu).trans ?_
    rw [hCdef]
    have : 0 ≤ (π ^ 2 / 6) * I₂ * (1 + ‖u‖) ^ 5 := by positivity
    calc π ^ (-(3 : ℝ)) * (π ^ 2 / 6) * I₂ * (1 + ‖u‖) ^ 5 = π ^ (-(3 : ℝ)) * ((π ^ 2 / 6) * I₂ * (1 + ‖u‖) ^ 5) := by
          ring
      _ ≤ 1 * ((π ^ 2 / 6) * I₂ * (1 + ‖u‖) ^ 5) := by gcongr
      _ = _ := by ring
  · refine (norm_rsW_right hw hu).trans ?_
    have huu : ‖u‖ * ‖u - 1‖ ≤ (1 + ‖u‖) ^ 5 := by
      have h1 : ‖u - 1‖ ≤ 1 + ‖u‖ := by refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
      have h2 : (1 + ‖u‖) ^ 2 ≤ (1 + ‖u‖) ^ 5 := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by norm_num)
      nlinarith [norm_nonneg u, norm_nonneg (u - 1)]
    calc ‖u‖ * ‖u - 1‖ * (π ^ 2 / 6) * I₂ ≤ (1 + ‖u‖) ^ 5 * (π ^ 2 / 6) * I₂ := by gcongr
      _ = C * (1 + ‖u‖) ^ 5 := by rw [hCdef]; ring

end RH.QueEisenstein
