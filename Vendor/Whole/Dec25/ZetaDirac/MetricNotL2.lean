import Vendor.Whole.Dec25.ZetaDirac.EigenL2

/-!
# The Hilbert–Pólya metric for Laugesen's operator is not bounded below by `L²` (2026-12-26)

Tom: "keep chasing hilbert polya".

On every finite set of simple zeros, Laugesen's Dirac operator is symmetric for the positive metric
`B(Y, Z) = [C Y, Z]_J`, with `B(Y_γ, Y_γ) = |Ξ′(γ)|` (`KreinGram.hpForm_span`, `DiracEigen.hpForm_dirac_symm`), and its
eigenfunctions are in `L²` (`EigenL2`). What goes wrong at all zeros at once is a comparison of two norms:

* `integral_norm_hD_sq`: every eigenfunction has the same first component in `L²`, `∫ |u_γ|² = ∫ F = Ξ(0)`;
* `tendsto_deriv_xiLine_atTop`: `Ξ′(t) → 0` as `t → ∞`, the Riemann–Lebesgue lemma for `s Φ(s)`, since
  `Ξ′(t) = 2 ∫ i s Φ(s) e^{its} ds` (`ell_chain`);
* **`hpMetric_not_bounded_below`**: there is no `c > 0` with `c ‖Y_γ‖²_{L²} ≤ B(Y_γ, Y_γ)` at every real zero `γ`. Hardy's
  theorem (`RH.Hardy.hardy_xiLine_vendored`) puts zeros beyond every height, where the weight `|Ξ′(γ)|` is below any
  `c Ξ(0)`.

**What it teaches.** If `B` were `‖S ·‖²` for a bounded operator with bounded inverse (a bounded similarity to a normal
operator, the Hilbert–Pólya situation in `L²`), it would be bounded below by a multiple of the `L²` norm. It is not, and
the reason is visible: the eigenfunctions all carry the same weight `Ξ(0)` in `L²`, while in the metric they carry
`|Ξ′(γ)| = |ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ)|`, which goes to zero along the zeros. So the Hilbert–Pólya space for Laugesen's
operator, the completion of these spans in `B`, is a weighted `ℓ²` over the zeros whose weights decay, not a closed
subspace of `L²`; this is Laugesen's "not boundedly similar to a normal operator", seen in his own metric. How fast the
weights decay (`e^{-π|γ|/4}` from `Γℝ`, the width `π/4` of the strip on which Pólya's kernel is analytic) is not here.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya

noncomputable section

/-! ### The `L²` side: one weight for every eigenfunction -/

theorem wD_zero (x : ℝ) : wD 0 x = (kernelF x : ℂ) := by
  unfold wD eig kernelF; push_cast; simp

/-- `∫ F = Ξ(0)`. -/
theorem integral_kernelF : ∫ x, kernelF x = (xiLine 0).re := by
  have h := integral_wD 0
  simp_rw [wD_zero] at h
  rw [integral_complex_ofReal] at h
  have := congrArg Complex.re h
  simpa using this

theorem xiLine_zero_pos : 0 < (xiLine 0).re := by
  have := (RH.Plans.FillDeBruijn.posOnImagAxis_xiLine 0).1
  simpa using this

/-- **Every eigenfunction has `∫ |u_γ|² = Ξ(0)`.** -/
theorem integral_norm_hD_sq (l : ℝ) : ∫ x, ‖hD l x‖ ^ 2 = (xiLine 0).re := by
  simp_rw [norm_hD_sq]
  exact integral_kernelF

theorem integral_norm_Y_sq_ge {l : ℝ} (hl : xiLine l = 0) :
    (xiLine 0).re ≤ ∫ x, (‖hD l x‖ ^ 2 + ‖vD l x‖ ^ 2) := by
  have hu : Integrable (fun x => ‖hD l x‖ ^ 2) :=
    integrable_kernelF.congr (Eventually.of_forall fun x => (norm_hD_sq l x).symm)
  rw [integral_add hu (integrable_norm_vD_sq hl), integral_norm_hD_sq]
  have : 0 ≤ ∫ x, ‖vD l x‖ ^ 2 := integral_nonneg fun x => by positivity
  linarith

/-! ### The metric side: the weights go to zero -/

/-- **`Ξ′(t) → 0` as `t → ∞`**: Riemann–Lebesgue for `s Φ(s)`. -/
theorem tendsto_deriv_xiLine_atTop : Tendsto (fun t : ℝ => deriv xiLine t) atTop (𝓝 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact (fun s : ℝ => I * (s : ℂ) * (Phi s : ℂ))
  have hmap : Tendsto (fun t : ℝ => -t / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  have h := (hRL.comp hmap).const_mul 2
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  have hc := ell_chain (t : ℂ)
  have e : ell (chain t) = ∫ v : ℝ, Real.fourierChar (-(v * (-t / (2 * Real.pi)))) • (I * (v : ℂ) * (Phi v : ℂ)) := by
    unfold ell
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [chain, eig, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have : (t : ℂ) * I * (v : ℂ) = ((2 * Real.pi * -(v * (-t / (2 * Real.pi))) : ℝ) : ℂ) * I := by
      push_cast; field_simp
    rw [this]; ring
  simp only [Function.comp]
  rw [← e, hc]
  ring

/-! ### No lower bound -/

/-- **The Hilbert–Pólya metric is not bounded below by the `L²` norm**: no `c > 0` has
`c ‖Y_γ‖²_{L²} ≤ B(Y_γ, Y_γ) = |Ξ′(γ)|` at every real zero `γ`. -/
theorem hpMetric_not_bounded_below :
    ¬ ∃ c > 0, ∀ γ : ℝ, xiLine γ = 0 → c * ∫ x, (‖hD γ x‖ ^ 2 + ‖vD γ x‖ ^ 2) ≤ |(krein γ).re| := by
  rintro ⟨c, hc, h⟩
  have hX := xiLine_zero_pos
  have hcX : 0 < c * (xiLine 0).re := mul_pos hc hX
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_deriv_xiLine_atTop.norm).eventually (gt_mem_nhds (by simpa using hcX)))
  obtain ⟨γ, hγT, hγ⟩ := RH.Hardy.hardy_xiLine_vendored T
  have h1 := h γ hγ
  have h2 : c * (xiLine 0).re ≤ c * ∫ x, (‖hD γ x‖ ^ 2 + ‖vD γ x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (integral_norm_Y_sq_ge hγ) hc.le
  have h3 : |(krein γ).re| ≤ ‖deriv xiLine γ‖ := by
    rw [krein_re hγ, abs_neg]
    exact Complex.abs_re_le_norm _
  have h4 := hT γ hγT.le
  linarith

/-- The same in the metric's own normalisation: the `B`-unit eigenvectors `Y_γ / √|Ξ′(γ)|` are unbounded in `L²`. -/
theorem hpUnit_unbounded (M : ℝ) :
    ∃ γ : ℝ, xiLine γ = 0 ∧ M * |(krein γ).re| < ∫ x, (‖hD γ x‖ ^ 2 + ‖vD γ x‖ ^ 2) := by
  by_contra hcon
  push Not at hcon
  rcases le_or_gt M 0 with hM | hM
  · -- for `M ≤ 0` the left side is `≤ 0 < Ξ(0) ≤ ∫ ‖Y‖²`
    obtain ⟨γ, -, hγ⟩ := RH.Hardy.hardy_xiLine_vendored 0
    have := hcon γ hγ
    have h1 := integral_norm_Y_sq_ge hγ
    have h2 : M * |(krein γ).re| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM (abs_nonneg _)
    linarith [xiLine_zero_pos]
  · exact hpMetric_not_bounded_below ⟨1 / M, by positivity, fun γ hγ => by
      have := hcon γ hγ
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM]
      linarith⟩

end

end RH.ZetaDirac
