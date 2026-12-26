import Vendor.Whole.Dec25.ZetaDirac.MetricNotL2

/-!
# `Ξ` and `Ξ′` decay like `e^{-y|t|}` for every `y < π/4`: the rate at which the Hilbert–Pólya weights vanish (2026-12-26)

Tom: "Prove the rate", "Use Hardy's contour shift to bound Ξ′ exponentially".

`MetricNotL2` shows the weights `|Ξ′(γ)|` of the Hilbert–Pólya metric go to zero along the zeros (Riemann–Lebesgue). Here
the rate, from the analyticity of Pólya's kernel on the strip `|Im w| < π/4` (Hardy's continuation `PhiC`):

* `integral_shift`: for `|Im z| ≤ ½` and `|y| < π/4`, `∫ Φ(u) e^{izu} du = ∫ Φ(u + iy) e^{iz(u + iy)} du`, by the tree's
  `RH.Hardy.horizontal_line_shift_vendored` with `PhiC_decay_vendored` (`‖PhiC w‖ ≤ K e^{-|Re w|}` on the strip);
* **`norm_xiLine_le`**: on the strip `|Im z| ≤ ½`, `|Ξ(z)| ≤ 16πK e^{-y|Re z|}`, shifting by `y` toward the side that damps
  (`Ξ(z) = 2∫ Φ(u) e^{izu} du` is the tree's `ell_eig`);
* **`norm_deriv_xiLine_le`**: `|Ξ′(t)| ≤ C e^{-y|t|}` on the real line, by Cauchy's estimate on circles of radius `½`;
* `krein_weight_le`: the Krein norms, the weights of the Hilbert–Pólya metric, satisfy `|[Y_γ, Y_γ]_J| ≤ C e^{-y|γ|}`.

**What it teaches.** The weights of the Hilbert–Pólya metric for Laugesen's operator vanish exponentially, at every rate
below `π/4`, and the rate is the width of the strip on which Pólya's kernel is analytic: the half-width `π/4` of the
domain of `θ(i e^{2w})` is the `π|γ|/4` of `Γℝ(½ + iγ)`, the same number seen from the two sides of the Fourier transform.
So the Hilbert–Pólya space is `ℓ²` over the zeros with weights `≈ e^{-π|γ|/4}`, and the `L²` norm of a `B`-unit
eigenvector grows like `e^{π|γ|/8}`: Laugesen's lower bound `‖P_λ‖ ≳ e^{π|a|/4}` on his spectral projections, read off
the kernel rather than from Stirling.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set Metric
open RH.Thesis.Polya

noncomputable section

theorem exp_neg_half_abs_le (u : ℝ) : Real.exp (-(|u| / 2)) ≤ 8 * (1 + u ^ 2)⁻¹ := by
  have h1 : 1 + |u| / 2 + (|u| / 2) ^ 2 / 2 ≤ Real.exp (|u| / 2) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpos]
  nlinarith [abs_nonneg u]

theorem norm_cexp_mul_I (z w : ℂ) : ‖cexp (z * I * w)‖ = Real.exp (-z.im * w.re - z.re * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- **The contour shift**: `∫ Φ(u) e^{izu} du = ∫ Φ(u + iy) e^{iz(u + iy)} du` for `|Im z| ≤ ½`, `|y| < π/4`. -/
theorem integral_shift {z : ℂ} (hz : |z.im| ≤ 1 / 2) {y : ℝ} (hy : |y| < Real.pi / 4) :
    ∫ u : ℝ, cexp (z * I * u) * RH.Hardy.PhiC u = ∫ u : ℝ, cexp (z * I * (u + y * I)) * RH.Hardy.PhiC (u + y * I) := by
  obtain ⟨K, hK, hdec⟩ := RH.Hardy.PhiC_decay_vendored (abs_nonneg y) hy
  set f : ℂ → ℂ := fun w => cexp (z * I * w) * RH.Hardy.PhiC w with hf
  have hfd : ∀ s : ℂ, |s.im| ≤ |y| → DifferentiableAt ℂ f s := fun s hs =>
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => cexp (z * I * w)) s).mul
      (RH.Hardy.differentiableAt_PhiC_vendored (show |s.im| < Real.pi / 4 from lt_of_le_of_lt hs hy))
  set φ : ℝ → ℝ := fun u => Real.exp (|z.re| * |y|) * K * (8 * (1 + u ^ 2)⁻¹) with hφdef
  have hφ : Integrable φ := (integrable_inv_one_add_sq.const_mul 8).const_mul _
  have hbound : ∀ u t : ℝ, |t| ≤ |y| → ‖f (u + t * I)‖ ≤ φ u := by
    intro u t ht
    simp only [hf]
    rw [norm_mul, norm_cexp_mul_I]
    have hre : ((u : ℂ) + t * I).re = u := by simp
    have him : ((u : ℂ) + t * I).im = t := by simp
    rw [hre, him]
    have h2 := hdec (u + t * I) (by rw [him]; exact ht)
    rw [hre] at h2
    have he : Real.exp (-z.im * u - z.re * t) * Real.exp (-|u|) ≤ Real.exp (|z.re| * |y|) * Real.exp (-(|u| / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -z.im * u ≤ |u| / 2 := by
        calc -z.im * u ≤ |z.im| * |u| := by
              have := neg_abs_le (z.im * u); rw [abs_mul] at this; linarith [abs_mul z.im u, le_abs_self (-(z.im * u)),
                abs_neg (z.im * u)]
          _ ≤ 1 / 2 * |u| := mul_le_mul_of_nonneg_right hz (abs_nonneg u)
          _ = |u| / 2 := by ring
      have h3 : -z.re * t ≤ |z.re| * |y| := by
        calc -z.re * t ≤ |z.re| * |t| := by
              have := le_abs_self (-(z.re * t)); rw [abs_neg, abs_mul] at this; linarith
          _ ≤ |z.re| * |y| := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      linarith
    calc Real.exp (-z.im * u - z.re * t) * ‖RH.Hardy.PhiC (u + t * I)‖
        ≤ Real.exp (-z.im * u - z.re * t) * (K * Real.exp (-|u|)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = K * (Real.exp (-z.im * u - z.re * t) * Real.exp (-|u|)) := by ring
      _ ≤ K * (Real.exp (|z.re| * |y|) * Real.exp (-(|u| / 2))) := mul_le_mul_of_nonneg_left he hK
      _ ≤ K * (Real.exp (|z.re| * |y|) * (8 * (1 + u ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_neg_half_abs_le u) (Real.exp_pos _).le) hK
      _ = φ u := by simp only [hφdef]; ring
  have htop : Tendsto φ atTop (𝓝 0) := by
    simpa using (RH.Hardy.tendsto_inv_one_add_sq_atTop_vendored.const_mul 8).const_mul (Real.exp (|z.re| * |y|) * K)
  have hbot : Tendsto φ atBot (𝓝 0) := by
    simpa using (RH.Hardy.tendsto_inv_one_add_sq_atBot_vendored.const_mul 8).const_mul (Real.exp (|z.re| * |y|) * K)
  have hshift : ∫ u : ℝ, f (u + y * I) = ∫ u : ℝ, f (u + (0 : ℝ) * I) := by
    rcases le_total 0 y with h0 | h0
    · exact RH.Hardy.horizontal_line_shift_vendored h0
        (fun s h1 h2 => hfd s (abs_le.mpr ⟨by linarith [abs_nonneg y, le_abs_self y], by linarith [le_abs_self y]⟩)) hφ
        (fun u t h1 h2 => hbound u t (abs_le.mpr ⟨by linarith [abs_nonneg y], by linarith [le_abs_self y]⟩)) htop hbot
    · exact (RH.Hardy.horizontal_line_shift_vendored h0
        (fun s h1 h2 => hfd s (abs_le.mpr ⟨by linarith [neg_abs_le y], by linarith [abs_nonneg y]⟩)) hφ
        (fun u t h1 h2 => hbound u t (abs_le.mpr ⟨by linarith [neg_abs_le y], by linarith [abs_nonneg y]⟩))
        htop hbot).symm
  simp only [hf, Complex.ofReal_zero, zero_mul, add_zero] at hshift
  exact hshift.symm

/-- **`|Ξ(z)| ≤ 16πK e^{-y|Re z|}` on the strip `|Im z| ≤ ½`**, for each `0 ≤ y < π/4`. -/
theorem norm_xiLine_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < Real.pi / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ 1 / 2 → ‖xiLine z‖ ≤ C * Real.exp (-y * |z.re|) := by
  obtain ⟨K, hK, hdec⟩ := RH.Hardy.PhiC_decay_vendored hy0 hy1
  refine ⟨2 * (8 * K * Real.pi), by positivity, fun z hz => ?_⟩
  set y' : ℝ := if 0 ≤ z.re then y else -y with hy'def
  have hy' : |y'| = y := by rw [hy'def]; split_ifs <;> simp [abs_of_nonneg hy0]
  have hyre : -z.re * y' = -y * |z.re| := by
    rw [hy'def]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hxi : xiLine z = 2 * ∫ u : ℝ, cexp (z * I * u) * RH.Hardy.PhiC u := by
    have h := ell_eig z
    unfold ell eig at h
    have e : ∫ t : ℝ, (Phi t : ℂ) * cexp (z * I * t) = ∫ u : ℝ, cexp (z * I * u) * RH.Hardy.PhiC u := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [RH.Hardy.PhiC_eq_Phi_vendored]; ring
    rw [e] at h
    linear_combination -2 * h
  rw [hxi, integral_shift hz (show |y'| < Real.pi / 4 by rw [hy']; exact hy1), norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
  have hpt : ∀ u : ℝ, ‖cexp (z * I * (u + y' * I)) * RH.Hardy.PhiC (u + y' * I)‖ ≤
      Real.exp (-y * |z.re|) * (K * (8 * (1 + u ^ 2)⁻¹)) := by
    intro u
    rw [norm_mul, norm_cexp_mul_I]
    have hre : ((u : ℂ) + y' * I).re = u := by simp
    have him : ((u : ℂ) + y' * I).im = y' := by simp
    rw [hre, him]
    have h2 := hdec (u + y' * I) (by rw [him, hy'])
    rw [hre] at h2
    have h1 : -z.im * u ≤ |u| / 2 := by
      calc -z.im * u ≤ |z.im| * |u| := by
            have := le_abs_self (-(z.im * u)); rw [abs_neg, abs_mul] at this; linarith
        _ ≤ 1 / 2 * |u| := mul_le_mul_of_nonneg_right hz (abs_nonneg u)
        _ = |u| / 2 := by ring
    have he : Real.exp (-z.im * u - z.re * y') * Real.exp (-|u|) ≤ Real.exp (-y * |z.re|) * Real.exp (-(|u| / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : -z.re * y' = -y * |z.re| := hyre
      linarith
    calc Real.exp (-z.im * u - z.re * y') * ‖RH.Hardy.PhiC (u + y' * I)‖
        ≤ Real.exp (-z.im * u - z.re * y') * (K * Real.exp (-|u|)) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = K * (Real.exp (-z.im * u - z.re * y') * Real.exp (-|u|)) := by ring
      _ ≤ K * (Real.exp (-y * |z.re|) * Real.exp (-(|u| / 2))) := mul_le_mul_of_nonneg_left he hK
      _ ≤ K * (Real.exp (-y * |z.re|) * (8 * (1 + u ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_neg_half_abs_le u) (Real.exp_pos _).le) hK
      _ = Real.exp (-y * |z.re|) * (K * (8 * (1 + u ^ 2)⁻¹)) := by ring
  have hint : Integrable (fun u : ℝ => Real.exp (-y * |z.re|) * (K * (8 * (1 + u ^ 2)⁻¹))) :=
    ((integrable_inv_one_add_sq.const_mul 8).const_mul K).const_mul _
  calc 2 * ‖∫ u : ℝ, cexp (z * I * (u + y' * I)) * RH.Hardy.PhiC (u + y' * I)‖
      ≤ 2 * ∫ u : ℝ, Real.exp (-y * |z.re|) * (K * (8 * (1 + u ^ 2)⁻¹)) := by
        gcongr
        exact norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
    _ = 2 * (8 * K * Real.pi) * Real.exp (-y * |z.re|) := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]; ring

/-- **`|Ξ′(t)| ≤ C e^{-y|t|}` on the real line**, for each `0 ≤ y < π/4`: Cauchy's estimate on circles of radius `½`. -/
theorem norm_deriv_xiLine_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < Real.pi / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖deriv xiLine t‖ ≤ C * Real.exp (-y * |t|) := by
  obtain ⟨C, hC, h⟩ := norm_xiLine_le hy0 hy1
  refine ⟨2 * (C * Real.exp (y / 2)), by positivity, fun t => ?_⟩
  have hd : DiffContOnCl ℂ xiLine (ball (t : ℂ) (1 / 2)) := RH.Plans.FillDeBruijn.xiLine_differentiable.diffContOnCl
  have hsph : ∀ w ∈ sphere (t : ℂ) (1 / 2), ‖xiLine w‖ ≤ C * Real.exp (y / 2) * Real.exp (-y * |t|) := by
    intro w hw
    have hdist : ‖w - t‖ = 1 / 2 := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
    have him : |w.im| ≤ 1 / 2 := by
      have := Complex.abs_im_le_norm (w - t); simp at this; linarith
    have hre : |t| - 1 / 2 ≤ |w.re| := by
      have h1 := Complex.abs_re_le_norm (w - t)
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      have h2 := abs_sub_abs_le_abs_sub t w.re
      rw [abs_sub_comm] at h1
      linarith
    calc ‖xiLine w‖ ≤ C * Real.exp (-y * |w.re|) := h w him
      _ ≤ C * Real.exp (-y * (|t| - 1 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hre hy0
          linarith
      _ = C * Real.exp (y / 2) * Real.exp (-y * |t|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2) hd hsph
  calc ‖deriv xiLine t‖ ≤ C * Real.exp (y / 2) * Real.exp (-y * |t|) / (1 / 2) := this
    _ = 2 * (C * Real.exp (y / 2)) * Real.exp (-y * |t|) := by ring

/-- **The weights of the Hilbert–Pólya metric decay exponentially**: `|[Y_γ, Y_γ]_J| = |Ξ′(γ)| ≤ C e^{-y|γ|}` at every
real zero, for each `0 ≤ y < π/4`. -/
theorem krein_weight_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < Real.pi / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, xiLine γ = 0 → |(krein γ).re| ≤ C * Real.exp (-y * |γ|) := by
  obtain ⟨C, hC, h⟩ := norm_deriv_xiLine_le hy0 hy1
  refine ⟨C, hC, fun γ hγ => ?_⟩
  rw [krein_re hγ, abs_neg]
  exact (Complex.abs_re_le_norm _).trans (h γ)

end

end RH.ZetaDirac
