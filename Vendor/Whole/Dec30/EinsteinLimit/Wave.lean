import Vendor.Whole.Dec30.EinsteinLimit.Defs

/-!
# Einstein's equations for the Gowdy metric as a wave map of the plane, in every copy of the table

* **`isWave_of_vacuum`**: if `gowdy P P' λ` solves the vacuum equations, with the smoothness and the period that `Root.ClassicalLimit` asks, then `(t, θ) ↦ P' + i e^{−P}` satisfies `IsWave`.
* `isWave_of_field`: this uses the two field equations for `P` and `P'` only. The equations for `λ`, among them the momentum constraint, are not in `IsWave`.
* **`isWave_smul`**: `IsWave` is kept by the reflection group `W` of the table, acting on the values.

Used by name: `gowdy_isVacuum_iff`, `waveP`, `waveQ` (`Gowdy/Ricci.lean`), `partials_height` (`Gowdy/WaveMap.lean`), `W_cases` (`BilliardBound/ReflectionGroup.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.Root RH.GravityLaw.Calculus

open RH.GravityLaw.Gowdy (pt late base gowdy gowdy_isVacuum_iff FieldEquations waveP waveQ)

open scoped Topology ComplexConjugate MatrixGroups

/-! ## 1. Derivatives along lines -/

theorem hasDerivAt_line {F : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (hF : DifferentiableAt ℝ F r) (v : ℝ × ℝ) : HasDerivAt (fun s : ℝ => F (r + s • v)) (fderiv ℝ F r v) 0 := by
  have a : HasDerivAt (fun s : ℝ => r + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add r
  have b : HasFDerivAt F (fderiv ℝ F r) (r + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact b.comp_hasDerivAt (0 : ℝ) a

theorem fderiv_of_line {F : ℝ × ℝ → ℂ} {r v : ℝ × ℝ} {d : ℂ} (hF : DifferentiableAt ℝ F r) (h : HasDerivAt (fun s : ℝ => F (r + s • v)) d 0) : fderiv ℝ F r v = d :=
  (hasDerivAt_line hF v).unique h

/-- The second derivative along `v`. -/
def dd (v : ℝ × ℝ) (F : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ := fderiv ℝ (fun r => fderiv ℝ F r v) r v

theorem dd_congr {F G : ℝ × ℝ → ℂ} {r v : ℝ × ℝ} (h : ∀ᶠ x in 𝓝 r, fderiv ℝ F x v = G x) : dd v F r = fderiv ℝ G r v := by
  rw [dd, Filter.EventuallyEq.fderiv_eq h]

theorem isOpen_after (T0 : ℝ) : IsOpen {r : ℝ × ℝ | T0 < r.1} := isOpen_lt continuous_const continuous_fst

theorem differentiableAt_first {F : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (hF : ContDiffAt ℝ 3 F r) (v : ℝ × ℝ) : DifferentiableAt ℝ (fun r => fderiv ℝ F r v) r :=
  ((hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt two_ne_zero

/-! ## 2. From Einstein's equations -/

/-- The plane of `(t, θ)` as `Coord 2`. -/
def io : ℝ × ℝ →L[ℝ] Coord 2 := ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]

theorem io_eq (r : ℝ × ℝ) : io r = pt r.1 r.2 := by
  funext i; fin_cases i <;> rfl

theorem io_t : io (1, 0) = Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [io]

theorem io_x : io (0, 1) = Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [io]

theorem fderiv_lift {F : Coord 2 → ℝ} {r : ℝ × ℝ} (hF : DifferentiableAt ℝ F (io r)) {v : ℝ × ℝ} {i : Fin 2} (hv : io v = Pi.single i 1) :
    HasFDerivAt (fun r => ((F (io r) : ℝ) : ℂ)) (Complex.ofRealCLM.comp ((fderiv ℝ F (io r)).comp io)) r ∧
      Complex.ofRealCLM.comp ((fderiv ℝ F (io r)).comp io) v = ((coordPartial i F (io r) : ℝ) : ℂ) := by
  refine ⟨Complex.ofRealCLM.hasFDerivAt.comp r (hF.hasFDerivAt.comp r io.hasFDerivAt), ?_⟩
  show ((fderiv ℝ F (io r) (io v) : ℝ) : ℂ) = _
  rw [hv]; rfl

theorem fderiv_pair {F G : Coord 2 → ℝ} {r : ℝ × ℝ} (hF : DifferentiableAt ℝ F (io r)) (hG : DifferentiableAt ℝ G (io r)) {v : ℝ × ℝ} {i : Fin 2} (hv : io v = Pi.single i 1) :
    fderiv ℝ (fun r => ((F (io r) : ℝ) : ℂ) + Complex.I * ((G (io r) : ℝ) : ℂ)) r v = ((coordPartial i F (io r) : ℝ) : ℂ) + Complex.I * ((coordPartial i G (io r) : ℝ) : ℂ) := by
  obtain ⟨a1, a2⟩ := fderiv_lift hF hv
  obtain ⟨b1, b2⟩ := fderiv_lift hG hv
  rw [(a1.fun_add (b1.const_mul Complex.I)).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, a2, b2, smul_eq_mul]

/-- **The two field equations for `P` and `P'` are the wave map equation of the plane.** The equations for `λ` do not enter. -/
theorem isWave_of_field {P P' : Coord 2 → ℝ} {T0 L : ℝ} (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hQ : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r)
    (pP : ∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x)) (pQ : ∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x))
    (hE : FieldEquations P P' (late T0)) : IsWave L T0 fun r => ((gowdyPt P P' (pt r.1 r.2) : ℍ) : ℂ) := by
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  set y : Coord 2 → ℝ := fun q => Real.exp (-P q) with hy
  have eZ : (fun r : ℝ × ℝ => ((gowdyPt P P' (pt r.1 r.2) : ℍ) : ℂ)) = fun r => ((P' (io r) : ℝ) : ℂ) + Complex.I * ((y (io r) : ℝ) : ℂ) := funext fun r => by
    rw [io_eq]
    refine Complex.ext ?_ ?_ <;> simp [gowdyPt, hy, -Complex.ofReal_exp]
  have hmem : ∀ r : ℝ × ℝ, T0 < r.1 → io r ∈ late T0 := fun r hr => by rw [io_eq]; exact hr
  have hyc : ∀ r ∈ late T0, ContDiffAt ℝ 3 y r := fun r hr => (hP r hr).neg.exp
  have hio : ∀ r : ℝ × ℝ, ContDiffAt ℝ 3 (fun r => io r) r := fun r => io.contDiff.contDiffAt
  rw [eZ]
  refine ⟨fun r hr => ?_, fun t x ht => ?_, fun r _ => ?_, fun r hr => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp r ((hQ _ (hmem r hr)).comp r (hio r))).add
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r ((hyc _ (hmem r hr)).comp r (hio r))))
  · simp only [io_eq, hy, pP t x ht, pQ t x ht]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact Real.exp_pos _
  · have first : ∀ (v : ℝ × ℝ) (i : Fin 2), io v = Pi.single i 1 → ∀ x : ℝ × ℝ, T0 < x.1 →
        fderiv ℝ (fun r => ((P' (io r) : ℝ) : ℂ) + Complex.I * ((y (io r) : ℝ) : ℂ)) x v = ((coordPartial i P' (io x) : ℝ) : ℂ) + Complex.I * ((coordPartial i y (io x) : ℝ) : ℂ) :=
      fun v i hv x hx => fderiv_pair ((hQ _ (hmem x hx)).differentiableAt three_ne_zero) ((hyc _ (hmem x hx)).differentiableAt three_ne_zero) hv
    have second : ∀ (v : ℝ × ℝ) (i : Fin 2), io v = Pi.single i 1 →
        dd v (fun r => ((P' (io r) : ℝ) : ℂ) + Complex.I * ((y (io r) : ℝ) : ℂ)) r = ((coordPartial i (coordPartial i P') (io r) : ℝ) : ℂ) + Complex.I * ((coordPartial i (coordPartial i y) (io r) : ℝ) : ℂ) :=
      fun v i hv => by
        rw [dd_congr (G := fun x => ((coordPartial i P' (io x) : ℝ) : ℂ) + Complex.I * ((coordPartial i y (io x) : ℝ) : ℂ))]
        · exact fderiv_pair (differentiableAt_coordPartial ((hQ _ (hmem r hr)).of_le h23) i) (differentiableAt_coordPartial ((hyc _ (hmem r hr)).of_le h23) i) hv
        · filter_upwards [(isOpen_after T0).mem_nhds hr] with x hx using first v i hv x hx
    have hp0 := Gowdy.partials_height ((hP _ (hmem r hr)).of_le h23) 0
    have hp1 := Gowdy.partials_height ((hP _ (hmem r hr)).of_le h23) 1
    obtain ⟨w1, w2⟩ := hE _ (hmem r hr)
    have hr0 : io r 0 = r.1 := by rw [io_eq]; rfl
    show dd (1, 0) _ r = _ * dd (0, 1) _ r - Complex.I / _ * (fderiv ℝ _ r (1, 0) ^ 2 - _ * fderiv ℝ _ r (0, 1) ^ 2)
    rw [second _ 0 io_t, second _ 1 io_x, first _ 0 io_t r hr, first _ 1 io_x r hr]
    have k0 : coordPartial 0 y (io r) = -(y (io r) * coordPartial 0 P (io r)) := hp0.1
    have k1 : coordPartial 1 y (io r) = -(y (io r) * coordPartial 1 P (io r)) := hp1.1
    have k00 : coordPartial 0 (coordPartial 0 y) (io r) = y (io r) * (coordPartial 0 P (io r) ^ 2 - coordPartial 0 (coordPartial 0 P) (io r)) := hp0.2
    have k11 : coordPartial 1 (coordPartial 1 y) (io r) = y (io r) * (coordPartial 1 P (io r) ^ 2 - coordPartial 1 (coordPartial 1 P) (io r)) := hp1.2
    rw [k0, k1, k00, k11]
    have hyp : 0 < y (io r) := Real.exp_pos _
    have him : (((P' (io r) : ℝ) : ℂ) + Complex.I * ((y (io r) : ℝ) : ℂ)).im = y (io r) := by simp
    rw [him]
    have he : (Real.exp (-r.1) : ℂ) ^ 2 = ((Real.exp (-2 * io r 0) : ℝ) : ℂ) := by
      rw [hr0, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [he]
    have hY2 : Real.exp (2 * P (io r)) * y (io r) ^ 2 = 1 := by
      rw [hy]; simp only; rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
    rw [waveP] at w1
    rw [waveQ] at w2
    set E := Real.exp (-2 * io r 0)
    set X := Real.exp (2 * P (io r))
    set Y := y (io r)
    set P0 := coordPartial 0 P (io r)
    set P1 := coordPartial 1 P (io r)
    set Q0 := coordPartial 0 P' (io r)
    set Q1 := coordPartial 1 P' (io r)
    have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hyp.ne'
    have w1c := congrArg (fun x : ℝ => (x : ℂ)) w1
    have w2c := congrArg (fun x : ℝ => (x : ℂ)) w2
    have hY2c := congrArg (fun x : ℝ => (x : ℂ)) hY2
    push_cast at w1c w2c hY2c ⊢
    field_simp
    have hI := Complex.I_sq
    linear_combination (Y : ℂ) * w2c - Complex.I * (Y : ℂ) ^ 2 * w1c - Complex.I * ((Q0 : ℂ) ^ 2 - E * (Q1 : ℂ) ^ 2) * hY2c +
      (Complex.I * (Y : ℂ) ^ 2 * ((P0 : ℂ) ^ 2 - E * (P1 : ℂ) ^ 2) - 2 * (Y : ℂ) * ((P0 : ℂ) * Q0 - E * (P1 : ℂ) * Q1)) * hI

/-- **A Gowdy metric that solves Einstein's vacuum equations is a wave map of the plane.** -/
theorem isWave_of_vacuum {P P' lam : Coord 2 → ℝ} {T0 L : ℝ} (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hQ : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r)
    (hl : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (pP : ∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x)) (pQ : ∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x))
    (hV : IsVacuum (gowdy P P' lam) (base ⁻¹' late T0)) : IsWave L T0 fun r => ((gowdyPt P P' (pt r.1 r.2) : ℍ) : ℂ) := by
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  exact isWave_of_field hP hQ pP pQ ((gowdy_isVacuum_iff (Gowdy.isOpen_late T0) (fun r hr => (hP r hr).of_le h23) (fun r hr => (hQ r hr).of_le h23) hl).1 hV).1

/-! ## 3. The symmetries of the table -/

variable {L T0 : ℝ}

/-- `z ↦ −z̄` keeps the equation. -/
theorem isWave_neg_conj {Z : ℝ × ℝ → ℂ} (h : IsWave L T0 Z) : IsWave L T0 fun r => -conj (Z r) := by
  set c : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ) with hc
  have ec : ∀ z, c z = -conj z := fun z => rfl
  have first : ∀ (v x : ℝ × ℝ), T0 < x.1 → fderiv ℝ (fun r => -conj (Z r)) x v = c (fderiv ℝ Z x v) := fun v x hx => by
    have := c.hasFDerivAt.comp x ((h.smooth x hx).differentiableAt three_ne_zero).hasFDerivAt
    rw [show (fun r => -conj (Z r)) = c ∘ Z from rfl, this.fderiv]; rfl
  have second : ∀ (v r : ℝ × ℝ), T0 < r.1 → dd v (fun r => -conj (Z r)) r = c (dd v Z r) := fun v r hr => by
    rw [dd_congr (G := fun x => c (fderiv ℝ Z x v))]
    · have := c.hasFDerivAt.comp r (differentiableAt_first (h.smooth r hr) v).hasFDerivAt
      rw [show (fun x => c (fderiv ℝ Z x v)) = c ∘ fun x => fderiv ℝ Z x v from rfl, this.fderiv]; rfl
    · filter_upwards [(isOpen_after T0).mem_nhds hr] with x hx using first v x hx
  refine ⟨fun r hr => c.contDiff.contDiffAt.comp r (h.smooth r hr), fun t x ht => by rw [h.per t x ht], fun r hr => by simpa using h.upper r hr, fun r hr => ?_⟩
  have e := h.eqn r hr
  show dd (1, 0) _ r = _ * dd (0, 1) _ r - Complex.I / _ * (fderiv ℝ _ r (1, 0) ^ 2 - _ * fderiv ℝ _ r (0, 1) ^ 2)
  rw [second _ r hr, second _ r hr, first _ r hr, first _ r hr, ec, ec, ec, ec]
  have e' : dd (1, 0) Z r = (Real.exp (-r.1) : ℂ) ^ 2 * dd (0, 1) Z r - Complex.I / ((Z r).im : ℂ) * (fderiv ℝ Z r (1, 0) ^ 2 - (Real.exp (-r.1) : ℂ) ^ 2 * fderiv ℝ Z r (0, 1) ^ 2) := e
  rw [e', show (-conj (Z r)).im = (Z r).im by simp]
  simp only [map_sub, map_mul, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- **Möbius transformations keep the equation.** -/
theorem isWave_moebius {Z : ℝ × ℝ → ℂ} (h : IsWave L T0 Z) {α β γ δ : ℝ} (hd : α * δ - β * γ = 1) :
    IsWave L T0 fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ) := by
  have hdc : (α : ℂ) * δ - β * γ = 1 := by exact_mod_cast hd
  have hD : ∀ r : ℝ × ℝ, T0 < r.1 → (γ : ℂ) * Z r + δ ≠ 0 := fun r hr e => by
    have h1 := congrArg Complex.im e
    have h2 := congrArg Complex.re e
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Complex.zero_im, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h1 h2
    have hγ : γ = 0 := (mul_eq_zero.1 h1).resolve_right (h.upper r hr).ne'
    rw [hγ, zero_mul, zero_add] at h2
    rw [hγ, h2] at hd
    norm_num at hd
  have hdiff : ∀ r : ℝ × ℝ, T0 < r.1 → ContDiffAt ℝ 3 (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) r := fun r hr => by
    have a : ContDiffAt ℝ 3 (fun r => (γ : ℂ) * Z r + δ) r := (contDiffAt_const.mul (h.smooth r hr)).add contDiffAt_const
    have b : ContDiffAt ℝ 3 (fun r => (α : ℂ) * Z r + β) r := (contDiffAt_const.mul (h.smooth r hr)).add contDiffAt_const
    simp only [div_eq_mul_inv]
    exact b.mul (a.inv (hD r hr))
  have zero : ∀ (r v : ℝ × ℝ), r + (0 : ℝ) • v = r := fun r v => by simp
  have first : ∀ (v x : ℝ × ℝ), T0 < x.1 → fderiv ℝ (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) x v = fderiv ℝ Z x v / ((γ : ℂ) * Z x + δ) ^ 2 := fun v x hx => by
    refine fderiv_of_line ((hdiff x hx).differentiableAt three_ne_zero) ?_
    have a := hasDerivAt_line ((h.smooth x hx).differentiableAt three_ne_zero) v
    have b := ((a.const_mul (α : ℂ)).add_const (β : ℂ)).div ((a.const_mul (γ : ℂ)).add_const (δ : ℂ)) (by rw [zero]; exact hD x hx)
    refine b.congr_deriv ?_
    rw [zero]
    congr 1
    linear_combination (fderiv ℝ Z x v) * hdc
  have second : ∀ (v r : ℝ × ℝ), T0 < r.1 → dd v (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) r =
      dd v Z r / ((γ : ℂ) * Z r + δ) ^ 2 - 2 * γ * fderiv ℝ Z r v ^ 2 / ((γ : ℂ) * Z r + δ) ^ 3 := fun v r hr => by
    have d1 := differentiableAt_first (h.smooth r hr) v
    have d2 := (h.smooth r hr).differentiableAt three_ne_zero
    have hDr := hD r hr
    rw [dd_congr (G := fun x => fderiv ℝ Z x v / ((γ : ℂ) * Z x + δ) ^ 2)]
    · have d3 : DifferentiableAt ℝ (fun x => fderiv ℝ Z x v / ((γ : ℂ) * Z x + δ) ^ 2) r := by
        have d4 : DifferentiableAt ℝ (fun x => ((γ : ℂ) * Z x + δ) ^ 2) r := ((d2.const_mul (γ : ℂ)).add_const (δ : ℂ)).pow 2
        simp only [div_eq_mul_inv]
        exact d1.mul (d4.inv (pow_ne_zero 2 hDr))
      refine fderiv_of_line d3 ?_
      have a := hasDerivAt_line d2 v
      have b := (hasDerivAt_line d1 v).div (((a.const_mul (γ : ℂ)).add_const (δ : ℂ)).pow 2) (by rw [Pi.pow_apply, zero]; exact pow_ne_zero 2 hDr)
      refine b.congr_deriv ?_
      simp only [Pi.pow_apply, zero]
      show (dd v Z r * _ - _) / _ = _
      field_simp
      norm_num
      ring
    · filter_upwards [(isOpen_after T0).mem_nhds hr] with x hx using first v x hx
  have him : ∀ r : ℝ × ℝ, T0 < r.1 → (((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)).im = (Z r).im / Complex.normSq ((γ : ℂ) * Z r + δ) := fun r hr => by
    have hn : Complex.normSq ((γ : ℂ) * Z r + δ) ≠ 0 := Complex.normSq_eq_zero.not.2 (hD r hr)
    rw [Complex.div_im, ← sub_div, div_eq_div_iff hn hn]
    congr 1
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linear_combination (Z r).im * hd
  refine ⟨hdiff, fun t x ht => by rw [h.per t x ht], fun r hr => ?_, fun r hr => ?_⟩
  · rw [him r hr]
    exact div_pos (h.upper r hr) (Complex.normSq_pos.2 (hD r hr))
  · show dd (1, 0) _ r = _ * dd (0, 1) _ r - Complex.I / _ * (fderiv ℝ _ r (1, 0) ^ 2 - _ * fderiv ℝ _ r (0, 1) ^ 2)
    rw [second _ r hr, second _ r hr, first _ r hr, first _ r hr, him r hr]
    have e' : dd (1, 0) Z r = (Real.exp (-r.1) : ℂ) ^ 2 * dd (0, 1) Z r - Complex.I / ((Z r).im : ℂ) * (fderiv ℝ Z r (1, 0) ^ 2 - (Real.exp (-r.1) : ℂ) ^ 2 * fderiv ℝ Z r (0, 1) ^ 2) :=
      h.eqn r hr
    rw [e']
    have hDr := hD r hr
    have hy : ((Z r).im : ℂ) ≠ 0 := by exact_mod_cast (h.upper r hr).ne'
    have hDc : conj ((γ : ℂ) * Z r + δ) ≠ 0 := (map_ne_zero _).2 hDr
    have e1 : conj ((γ : ℂ) * Z r + δ) = (γ : ℂ) * Z r + δ - 2 * Complex.I * γ * (Z r).im := by
      have : conj (Z r) = Z r - 2 * Complex.I * (Z r).im := by
        refine Complex.ext ?_ ?_ <;> simp
        ring
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, this]; ring
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, e1]
    set D := (γ : ℂ) * Z r + δ with hDdef
    set y := ((Z r).im : ℂ)
    set E := Complex.exp (-(r.1 : ℂ))
    set A := fderiv ℝ Z r (1, 0)
    set C := fderiv ℝ Z r (0, 1)
    set G := dd (0, 1) Z r
    field_simp
    linear_combination (-2 * γ * y * (A ^ 2 - E ^ 2 * C ^ 2)) * Complex.I_sq

/-- **The symmetries of the table keep the equation.** -/
theorem isWave_smul (g : W) {w : ℝ × ℝ → ℍ} (h : IsWave L T0 fun r => (w r : ℂ)) : IsWave L T0 fun r => ((g • w r : ℍ) : ℂ) := by
  have key : ∀ s : SL(2, ℤ), IsWave L T0 fun r => ((s • w r : ℍ) : ℂ) := fun s => by
    have hd : ((s 0 0 : ℤ) : ℝ) * ((s 1 1 : ℤ) : ℝ) - ((s 0 1 : ℤ) : ℝ) * ((s 1 0 : ℤ) : ℝ) = 1 := by
      have := s.2
      rw [Matrix.det_fin_two] at this
      exact_mod_cast this
    have := isWave_moebius h hd
    refine (show (fun r => ((s • w r : ℍ) : ℂ)) = _ from funext fun r => ?_) ▸ this
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  obtain ⟨s, h1 | h1⟩ := W_cases g
  · simp only [h1.2]; exact key s
  · simp only [h1.2, UpperHalfPlane.coe_J_smul]; exact isWave_neg_conj (key s)

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.isWave_of_vacuum
#print axioms RH.GravityLaw.EinsteinLimit.isWave_smul
