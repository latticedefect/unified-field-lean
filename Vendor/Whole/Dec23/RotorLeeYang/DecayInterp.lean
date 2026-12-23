import Mathlib

/-!
# Decay carried from a real segment to a compact set of the half-plane

* `ellipse_interp`: for a compact `C` in `Re z > 0` and a real `h₀` there are `c`, `δ > 0` and `x₀ < 1` such that every `u` holomorphic
  on `Re z > 0`, bounded by `B` on the closed ball of centre `c` and radius `c - δ`, and by `a` at the real points `h ≥ h₀`, is at
  most `a^{1-x} B^x` at each point of `C`, for some `x ∈ [0, x₀]`. The map `s ↦ c + cosh (L s)` takes the strip `0 ≤ Re s ≤ 1`
  onto a filled ellipse containing `C`, its left edge onto `[c - 1, c + 1]`, and the three-lines theorem applies.
* `norm_le_of_re_nonneg`, `norm_deriv_le_of_re_nonneg`: a holomorphic function with non-negative real part on a disc is bounded, with its
  derivative at the centre, by its value at the centre.

Why it is here: the correlations of rotors are small at strong real fields and bounded, uniformly in the volume, at complex ones; this
gives their decay in every compact set of fields with positive real part.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Filter Topology Metric

/-- Harnack's bound on a disc. -/
theorem norm_le_of_re_nonneg {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hre : ∀ z ∈ ball c R, 0 ≤ (f z).re) {z : ℂ} (hz : z ∈ ball c R) :
    ‖f z‖ ≤ ‖f c‖ * (R + ‖z - c‖) / (R - ‖z - c‖) := by
  have hz' : ‖z - c‖ < R := by simpa [dist_eq_norm] using hz
  have hpos : 0 < R - ‖z - c‖ := by linarith
  let g : ℂ → ℂ := fun w => -f (c + w)
  have hmaps : ∀ w ∈ ball (0 : ℂ) R, c + w ∈ ball c R := fun w hw => by simpa [dist_eq_norm] using hw
  have hg : DifferentiableOn ℂ g (ball 0 R) := (hf.comp (by fun_prop) hmaps).neg
  have key : ∀ M : ℝ, 0 < M → ‖f z‖ ≤ 2 * M * ‖z - c‖ / (R - ‖z - c‖) + ‖f c‖ * (R + ‖z - c‖) / (R - ‖z - c‖) := by
    intro M hM
    have := Complex.borelCaratheodory hM hg (fun w hw => by
      have := hre _ (hmaps w hw)
      simp only [g, Set.mem_ofPred_eq, Complex.neg_re]; linarith) hR (z := z - c) (by simpa using hz')
    simpa [g] using this
  have hlim : Tendsto (fun M : ℝ => 2 * M * ‖z - c‖ / (R - ‖z - c‖) + ‖f c‖ * (R + ‖z - c‖) / (R - ‖z - c‖)) (𝓝[>] 0)
      (𝓝 (2 * 0 * ‖z - c‖ / (R - ‖z - c‖) + ‖f c‖ * (R + ‖z - c‖) / (R - ‖z - c‖))) := by
    refine (Continuous.tendsto ?_ (0 : ℝ)).mono_left nhdsWithin_le_nhds
    fun_prop
  have := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with M hM using key M hM)
  simpa using this

/-- The derivative at the centre of a disc on which the real part is non-negative. -/
theorem norm_deriv_le_of_re_nonneg {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hre : ∀ z ∈ ball c R, 0 ≤ (f z).re) : ‖deriv f c‖ ≤ 6 * ‖f c‖ / R := by
  have hsub : closedBall c (R / 2) ⊆ ball c R := closedBall_subset_ball (by linarith)
  have hd : DiffContOnCl ℂ f (ball c (R / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball c (by positivity)]; exact hf.mono hsub
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 3 * ‖f c‖) (by positivity) hd (fun w hw => by
    have h1 := norm_le_of_re_nonneg hR hf hre (hsub (sphere_subset_closedBall hw))
    have h2 : ‖w - c‖ = R / 2 := by simpa [dist_eq_norm] using hw
    rw [h2] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp; ring)
  refine this.trans (le_of_eq ?_)
  field_simp; ring

/-- `|cosh w - 1| + |cosh w + 1| = 2 cosh (Re w)`. -/
theorem norm_cosh_add (w : ℂ) : ‖Complex.cosh w - 1‖ + ‖Complex.cosh w + 1‖ = 2 * Real.cosh w.re := by
  have h1 : Complex.cosh w - 1 = 2 * Complex.sinh (w / 2) ^ 2 := by
    have := Complex.cosh_two_mul (w / 2)
    rw [show 2 * (w / 2) = w by ring] at this
    rw [this]; linear_combination Complex.cosh_sq_sub_sinh_sq (w / 2)
  have h2 : Complex.cosh w + 1 = 2 * Complex.cosh (w / 2) ^ 2 := by
    have := Complex.cosh_two_mul (w / 2)
    rw [show 2 * (w / 2) = w by ring] at this
    rw [this]; linear_combination -Complex.cosh_sq_sub_sinh_sq (w / 2)
  have hpar := parallelogram_law_with_norm ℝ (Complex.cosh (w / 2)) (Complex.sinh (w / 2))
  rw [Complex.cosh_add_sinh, Complex.cosh_sub_sinh, Complex.norm_exp, Complex.norm_exp] at hpar
  have h3 : Real.exp (w / 2).re * Real.exp (w / 2).re + Real.exp (-(w / 2)).re * Real.exp (-(w / 2)).re = 2 * Real.cosh w.re := by
    rw [← Real.exp_add, ← Real.exp_add, Real.cosh_eq]
    have e1 : (w / 2).re + (w / 2).re = w.re := by rw [← Complex.add_re]; congr 1; ring
    have e2 : (-(w / 2)).re + (-(w / 2)).re = -w.re := by rw [← Complex.add_re, ← Complex.neg_re]; congr 1; ring
    rw [e1, e2]; ring
  rw [h1, h2, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
  nlinarith

theorem norm_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  have h := norm_cosh_add w
  have h2 : ‖(2 : ℂ) * Complex.cosh w‖ ≤ ‖Complex.cosh w - 1‖ + ‖Complex.cosh w + 1‖ := by
    rw [show (2 : ℂ) * Complex.cosh w = (Complex.cosh w - 1) + (Complex.cosh w + 1) by ring]; exact norm_add_le _ _
  rw [norm_mul, Complex.norm_ofNat] at h2; linarith

theorem exists_cosh (ζ : ℂ) : ∃ w : ℂ, 0 ≤ w.re ∧ Complex.cosh w = ζ := by
  obtain ⟨v, hv⟩ := Complex.cos_surjective ζ
  have h : Complex.cosh (v * Complex.I) = ζ := by rw [Complex.cosh_mul_I, hv]
  rcases le_total 0 (v * Complex.I).re with h0 | h0
  · exact ⟨_, h0, h⟩
  · exact ⟨-(v * Complex.I), by rw [Complex.neg_re]; linarith, by rw [Complex.cosh_neg, h]⟩

/-- **Interpolation between a real segment and an ellipse.** -/
theorem ellipse_interp {C : Set ℂ} (hC : IsCompact C) (hpos : C ⊆ {z | 0 < z.re}) (h₀ : ℝ) :
    ∃ c δ x₀ : ℝ, 0 < δ ∧ δ < c ∧ 0 ≤ x₀ ∧ x₀ < 1 ∧ ∀ (u : ℂ → ℂ), DifferentiableOn ℂ u {z | 0 < z.re} → ∀ a B : ℝ,
      (∀ z ∈ closedBall (c : ℂ) (c - δ), ‖u z‖ ≤ B) → (∀ h : ℝ, h₀ ≤ h → ‖u h‖ ≤ a) → ∀ z ∈ C, ∃ x, 0 ≤ x ∧ x ≤ x₀ ∧
        ‖u z‖ ≤ a ^ (1 - x) * B ^ x := by
  obtain ⟨d, hd, hdC⟩ := hC.exists_forall_le' (f := Complex.re) Complex.continuous_re.continuousOn (a := 0) hpos
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hRC : ∀ z ∈ C, ‖z‖ ≤ R' := fun z hz => (hR z hz).trans (le_max_left _ _)
  -- the centre
  set c : ℝ := max h₀ 0 + 2 + R' + d + 2 * R' ^ 2 / d with hc
  have hq : 0 < 2 * R' ^ 2 / d := by positivity
  have hm0 : 0 ≤ max h₀ 0 := le_max_right _ _
  have hc1 : 1 < c - 3 * d / 4 := by linarith
  have hc2 : c - 3 * d / 4 < c - d / 2 := by linarith
  set L := Real.arcosh (c - d / 2)
  set L₀ := Real.arcosh (c - 3 * d / 4)
  have hLc : Real.cosh L = c - d / 2 := Real.cosh_arcosh (by linarith)
  have hL₀c : Real.cosh L₀ = c - 3 * d / 4 := Real.cosh_arcosh hc1.le
  have hL₀ : 0 < L₀ := Real.arcosh_pos hc1
  have hLpos : 0 < L := Real.arcosh_pos (by linarith)
  have hLL : L₀ < L := by
    have := Real.cosh_lt_cosh.1 (by rw [hLc, hL₀c]; exact hc2 : Real.cosh L₀ < Real.cosh L)
    rwa [abs_of_pos hL₀, abs_of_pos hLpos] at this
  refine ⟨c, d / 2, L₀ / L, by positivity, by linarith, by positivity, (div_lt_one hLpos).2 hLL, fun u hu a B hB ha z hz => ?_⟩
  -- the parametrisation of the ellipse
  let φ : ℂ → ℂ := fun s => c + Complex.cosh (L * s)
  have hφre : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → φ s ∈ closedBall (c : ℂ) (c - d / 2) := by
    intro s h0 h1
    rw [mem_closedBall, dist_eq_norm]
    have : φ s - c = Complex.cosh (L * s) := by simp only [φ]; ring
    rw [this]
    refine (norm_cosh_le _).trans ?_
    rw [← hLc, Complex.re_ofReal_mul]
    refine Real.cosh_le_cosh.2 ?_
    rw [abs_of_nonneg (by positivity), abs_of_pos hLpos]; nlinarith
  have hball : ∀ w ∈ closedBall (c : ℂ) (c - d / 2), 0 < w.re := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (Complex.abs_re_le_norm (w - c)).trans hw
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
    linarith [this.1]
  have hφd : Differentiable ℂ φ := by simp only [φ]; fun_prop
  -- the point
  obtain ⟨w, hw0, hw⟩ := exists_cosh (z - c)
  have hwL : w.re ≤ L₀ := by
    have h1 := norm_cosh_add w
    rw [hw] at h1
    have hz1 := hdC z hz
    have hz2 := hRC z hz
    have him : |z.im| ≤ R' := (Complex.abs_im_le_norm z).trans hz2
    have hre : z.re ≤ R' := (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz2)
    -- the distance to a real point `p` far to the right
    have hdist : ∀ p : ℝ, c - 1 ≤ p → ‖z - p‖ ≤ p - 3 * d / 4 := by
      intro p hp
      have hpz : 0 < p - z.re := by linarith
      have h3 : 2 * R' ^ 2 / d ≤ p - R' := by linarith
      have h4 : z.im ^ 2 ≤ (p - R') * d / 2 := by
        have h5 : z.im ^ 2 ≤ R' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
        have h6 := (div_le_iff₀ hd).1 h3
        linarith
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      nlinarith
    have e1 : z - c - 1 = z - ((c + 1 : ℝ) : ℂ) := by push_cast; ring
    have e2 : z - c + 1 = z - ((c - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2] at h1
    have h5 := hdist (c + 1) (by linarith)
    have h6 := hdist (c - 1) le_rfl
    have h7 : Real.cosh w.re ≤ Real.cosh L₀ := by rw [hL₀c]; linarith
    have := Real.cosh_le_cosh.1 h7
    rwa [abs_of_nonneg hw0, abs_of_pos hL₀] at this
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  set s : ℂ := w / L with hs
  have hsre : s.re = w.re / L := by rw [hs, Complex.div_ofReal_re]
  have hφs : φ s = z := by
    simp only [φ, hs]
    rw [mul_div_cancel₀ _ hLne, hw]; ring
  have hs0 : 0 ≤ s.re := by rw [hsre]; positivity
  have hs1 : s.re ≤ L₀ / L := by rw [hsre]; exact div_le_div_of_nonneg_right hwL hLpos.le
  have hs2 : s.re ≤ 1 := hs1.trans (div_le_one_of_le₀ hLL.le hLpos.le)
  refine ⟨s.re, hs0, hs1, ?_⟩
  have hmem : ∀ t ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, φ t ∈ closedBall (c : ℂ) (c - d / 2) := fun t ht => hφre t ht.1 ht.2
  have hdiff : DiffContOnCl ℂ (u ∘ φ) (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
      closure_minimal (fun t ht => ⟨ht.1.le, ht.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re)
    refine DifferentiableOn.diffContOnCl (DifferentiableOn.comp hu hφd.differentiableOn fun t ht => hball _ (hmem t (hcl ht)))
  have hbdd : BddAbove ((norm ∘ (u ∘ φ)) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hB _ (hmem t ht)
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (u ∘ φ) (z := s) (a := a) (b := B) ⟨hs0, hs2⟩ hdiff hbdd
    (fun t ht => by
      -- the left edge goes to the real segment
      have ht' : t.re = 0 := ht
      have e : φ t = ((c + Real.cos (L * t.im) : ℝ) : ℂ) := by
        have : (L : ℂ) * t = ((L * t.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [ht']
        simp only [φ, this, Complex.cosh_mul_I]; push_cast; ring
      rw [Function.comp_apply, e]
      refine ha _ ?_
      have := Real.neg_one_le_cos (L * t.im)
      have h4 : h₀ ≤ max h₀ 0 := le_max_left _ _
      linarith)
    (fun t ht => by
      have ht' : t.re = 1 := ht
      exact hB _ (hφre t (by rw [ht']; exact zero_le_one) ht'.le))
  rw [Function.comp_apply, hφs] at h3
  exact h3

end RH.RotorLeeYang
