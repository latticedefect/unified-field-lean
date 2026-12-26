import Vendor.Whole.Dec26.DiracTwistor.DiracSeparation

/-!
# The electron's constant is a real number

Tom, 2026-12-26: "do all 3", the first being which values the electron's constant can take.

The two angular equations of the separation (`angM`, `angP` in `DiracSeparation.lean`) carry the constant `ℓ`. `AngSol a w k μ ℓ S₋ S₊` is a solution that is bounded between the poles and not zero.

* `flux_hasDerivAt`: `sin θ · 2 Re(S₊ S̄₋)` has the derivative `2 Im ℓ · sin θ (|S₋|² + |S₊|²)`.
* **`constant_real`**: so `Im ℓ = 0`, for every spin of the hole, energy, rest mass and angular momentum about the axis. The flux is zero at both poles and could only grow one way between them.

**What it teaches.** The reality of the constant is a conservation law: what would leave through the poles has nowhere to go, because `sin θ` is zero there.

**Triviality check.** `ℓ` is any complex number in `AngSol`; nothing about it is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Filter Topology Set

/-- **A regular solution of the two angular equations** with the constant `l`: differentiable between the poles, bounded, and not zero everywhere. -/
structure AngSol (a : ℝ) (w k μ : ℂ) (l : ℂ) (Sm Sp : ℝ → ℂ) : Prop where
  diffm : ∀ θ ∈ Ioo 0 Real.pi, DifferentiableAt ℝ Sm θ
  diffp : ∀ θ ∈ Ioo 0 Real.pi, DifferentiableAt ℝ Sp θ
  eqm : ∀ θ ∈ Ioo 0 Real.pi, angM a w k Sp θ = -Complex.I * (l + μ * a * (Real.cos θ : ℝ)) * Sm θ
  eqp : ∀ θ ∈ Ioo 0 Real.pi, angP a w k Sm θ = -Complex.I * (l - μ * a * (Real.cos θ : ℝ)) * Sp θ
  bdd : ∃ B : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ‖Sm θ‖ ≤ B ∧ ‖Sp θ‖ ≤ B
  ne : ∃ θ ∈ Ioo 0 Real.pi, Sm θ ≠ 0 ∨ Sp θ ≠ 0

theorem sin_mul_tendsto {f : ℝ → ℝ} {B : ℝ} (h : ∀ θ ∈ Ioo 0 Real.pi, |f θ| ≤ B) : Tendsto (fun θ => Real.sin θ * f θ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun θ => Real.sin θ * f θ) (𝓝[<] Real.pi) (𝓝 0) := by
  have key : ∀ {F : Filter ℝ}, Tendsto Real.sin F (𝓝 0) → (∀ᶠ θ in F, θ ∈ Ioo 0 Real.pi) → Tendsto (fun θ => Real.sin θ * f θ) F (𝓝 0) := fun {F} h1 h2 => by
    refine squeeze_zero_norm' (a := fun θ => |Real.sin θ| * B) (h2.mono fun θ hθ => ?_) (by simpa using h1.abs.mul_const B)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h θ hθ) (abs_nonneg _)
  constructor
  · refine key ?_ (Ioo_mem_nhdsGT Real.pi_pos)
    simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine key ?_ (Ioo_mem_nhdsLT Real.pi_pos)
    simpa using (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds

/-- A function with a derivative of one sign on an interval, zero at both ends, is zero. -/
theorem zero_of_monotone {G : ℝ → ℝ} (hG : MonotoneOn G (Ioo 0 Real.pi)) (h0 : Tendsto G (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto G (𝓝[<] Real.pi) (𝓝 0)) :
    ∀ θ ∈ Ioo 0 Real.pi, G θ = 0 := fun θ hθ => by
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hθ.2] with x hx
    exact hG hθ ⟨hθ.1.trans hx.1, hx.2⟩ hx.1.le
  · refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT hθ.1] with x hx
    exact hG ⟨hx.1, hx.2.trans hθ.2⟩ hθ hx.2.le

variable {a : ℝ} {w k μ : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ}

/-- The flux of the solution: `sin θ` times twice the real part of `S₊ S̄₋`, and its derivative, `2 Im ℓ sin θ (|S₋|² + |S₊|²)`. -/
theorem flux_hasDerivAt (h : AngSol a w k μ l Sm Sp) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun x => Real.sin x * (2 * ((Sp x).re * (Sm x).re + (Sp x).im * (Sm x).im)))
      (2 * l.im * (Real.sin θ * (Complex.normSq (Sm θ) + Complex.normSq (Sp θ)))) θ := by
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have dm := (h.diffm θ hθ).hasDerivAt
  have dp := (h.diffp θ hθ).hasDerivAt
  have e1 := h.eqm θ hθ
  have e2 := h.eqp θ hθ
  have r1 : HasDerivAt (fun x => (Sm x).re) (deriv Sm θ).re θ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ dm
  have i1 : HasDerivAt (fun x => (Sm x).im) (deriv Sm θ).im θ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ dm
  have r2 : HasDerivAt (fun x => (Sp x).re) (deriv Sp θ).re θ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ dp
  have i2 : HasDerivAt (fun x => (Sp x).im) (deriv Sp θ).im θ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ dp
  refine ((Real.hasDerivAt_sin θ).fun_mul (((r2.fun_mul r1).fun_add (i2.fun_mul i1)).const_mul 2)).congr_deriv ?_
  -- the real and imaginary parts of the two equations
  have hb : ∀ z : ℂ, (-(a * w * (Real.sin θ : ℝ)) + k / (Real.sin θ : ℝ) + (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ)) : ℂ) * z =
      ((-(a * w * Real.sin θ) + k / Real.sin θ + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * z := fun z => by push_cast; ring
  have hb' : ∀ z : ℂ, (a * w * (Real.sin θ : ℝ) - k / (Real.sin θ : ℝ) + (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ)) : ℂ) * z =
      ((a * w * Real.sin θ - k / Real.sin θ + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * z := fun z => by push_cast; ring
  have hc1 : ∀ z : ℂ, -Complex.I * (l + μ * a * (Real.cos θ : ℝ)) * z = -Complex.I * (l + ((μ * a * Real.cos θ : ℝ) : ℂ)) * z := fun z => by push_cast; ring
  have hc2 : ∀ z : ℂ, -Complex.I * (l - μ * a * (Real.cos θ : ℝ)) * z = -Complex.I * (l - ((μ * a * Real.cos θ : ℝ) : ℂ)) * z := fun z => by push_cast; ring
  rw [angM, hb, hc1] at e1
  rw [angP, hb', hc2] at e2
  have a1 := congrArg Complex.re e1
  have a2 := congrArg Complex.im e1
  have b1 := congrArg Complex.re e2
  have b2 := congrArg Complex.im e2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im] at a1 a2 b1 b2
  rw [Complex.normSq_apply, Complex.normSq_apply]
  generalize (deriv Sp θ).re = x1 at *
  generalize (deriv Sp θ).im = x2 at *
  generalize (deriv Sm θ).re = y1 at *
  generalize (deriv Sm θ).im = y2 at *
  generalize (Sp θ).re = p1 at *
  generalize (Sp θ).im = p2 at *
  generalize (Sm θ).re = m1 at *
  generalize (Sm θ).im = m2 at *
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  have he : c / (2 * s) * (2 * s) = c := by field_simp
  linear_combination 2 * s * (m1 * a1 + m2 * a2 + p1 * b1 + p2 * b2) - 2 * (p1 * m1 + p2 * m2) * he

/-- **The constant is real**: for every spin and mass of the hole, every real energy, rest mass and angular momentum about the axis. -/
theorem constant_real (h : AngSol a w k μ l Sm Sp) : l.im = 0 := by
  by_contra hl
  set G : ℝ → ℝ := fun x => Real.sin x * (2 * ((Sp x).re * (Sm x).re + (Sp x).im * (Sm x).im)) with hG
  obtain ⟨B, hB⟩ := h.bdd
  have hbd : ∀ θ ∈ Ioo 0 Real.pi, |2 * ((Sp θ).re * (Sm θ).re + (Sp θ).im * (Sm θ).im)| ≤ 4 * B ^ 2 := fun θ hθ => by
    obtain ⟨b1, b2⟩ := hB θ hθ
    have r1 := (Complex.abs_re_le_norm (Sm θ)).trans b1
    have r2 := (Complex.abs_im_le_norm (Sm θ)).trans b1
    have r3 := (Complex.abs_re_le_norm (Sp θ)).trans b2
    have r4 := (Complex.abs_im_le_norm (Sp θ)).trans b2
    have hB0 : 0 ≤ B := (norm_nonneg _).trans b1
    have t1 : |(Sp θ).re * (Sm θ).re| ≤ B * B := by rw [abs_mul]; exact mul_le_mul r3 r1 (abs_nonneg _) hB0
    have t2 : |(Sp θ).im * (Sm θ).im| ≤ B * B := by rw [abs_mul]; exact mul_le_mul r4 r2 (abs_nonneg _) hB0
    rw [abs_mul, abs_two]
    have := abs_add_le ((Sp θ).re * (Sm θ).re) ((Sp θ).im * (Sm θ).im)
    nlinarith
  obtain ⟨t0, t1⟩ := sin_mul_tendsto hbd
  have hd := fun θ hθ => flux_hasDerivAt h (θ := θ) hθ
  have hzero : ∀ θ ∈ Ioo 0 Real.pi, G θ = 0 := by
    have hN : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ Real.sin θ * (Complex.normSq (Sm θ) + Complex.normSq (Sp θ)) := fun θ hθ =>
      mul_nonneg (Real.sin_pos_of_mem_Ioo hθ).le (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    rcases lt_or_gt_of_ne hl with hl' | hl'
    · have hm : MonotoneOn (fun x => -G x) (Ioo 0 Real.pi) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun θ hθ => (hd θ hθ).fun_neg.continuousAt.continuousWithinAt)
          (fun θ hθ => (hd θ (interior_subset hθ)).fun_neg.differentiableAt.differentiableWithinAt) fun θ hθ => ?_
        rw [(hd θ (interior_subset hθ)).fun_neg.deriv]
        nlinarith [hN θ (interior_subset hθ)]
      intro θ hθ
      have := zero_of_monotone hm (by simpa using t0.neg) (by simpa using t1.neg) θ hθ
      linarith
    · have hm : MonotoneOn G (Ioo 0 Real.pi) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
          (fun θ hθ => (hd θ (interior_subset hθ)).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
        rw [(hd θ (interior_subset hθ)).deriv]
        nlinarith [hN θ (interior_subset hθ)]
      exact zero_of_monotone hm t0 t1
  obtain ⟨θ, hθ, hne⟩ := h.ne
  have h0 : HasDerivAt G 0 θ := (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hθ) fun x hx => hzero x hx)
  have h1 := (hd θ hθ).unique h0
  have h2 := Real.sin_pos_of_mem_Ioo hθ
  have h3 : Complex.normSq (Sm θ) + Complex.normSq (Sp θ) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (by linarith : l.im = 0) hl
    · exact (mul_eq_zero.1 h).resolve_left h2.ne'
  have h4 := Complex.normSq_nonneg (Sm θ)
  have h5 := Complex.normSq_nonneg (Sp θ)
  rcases hne with h | h
  · exact h (Complex.normSq_eq_zero.1 (by linarith))
  · exact h (Complex.normSq_eq_zero.1 (by linarith))

end RH.DiracTwistor
