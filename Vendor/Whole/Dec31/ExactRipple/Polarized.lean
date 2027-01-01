import Vendor.Whole.Dec31.ExactRipple.Exist

/-!
# Universes whose points move on one line of the table

For `Escape.lean` and `Moving.lean`. If `P' = 1/4` everywhere, the points of a Gowdy universe are `1/4 + i e^P`, and the field equations are the linear equation `P_tt = e^(−2t) P_θθ`.

* `Pol`: a solution, with its derivatives. **`Pol.wave`**: it is a wave map; `Pol.pairs`: its energy is half the integral of `P_t² + e^(−2t) P_θ²`.
* `steadyU`: the universe that is the same at every point of the circle and expands at a steady speed `R`. All its energy is motion.
* **`Pol.ripple`**: a ripple added to a solution is a solution.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.GravityLaw.RootIILimit

open scoped Topology ContDiff

/-- A solution of `P_tt = e^(−2t) P_θθ` for the times after `T0`, of period `L`, with its derivatives. -/
structure Pol (L T0 : ℝ) (P Pt Ph Ptt Phh : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ r : ℝ × ℝ, T0 < r.1 → ContDiffAt ℝ 3 (fun r : ℝ × ℝ => P r.1 r.2) r
  per : ∀ t θ, T0 < t → P t (θ + L) = P t θ
  d1 : ∀ t θ, T0 < t → HasDerivAt (fun s => P s θ) (Pt t θ) t
  d2 : ∀ t θ, T0 < t → HasDerivAt (fun s => Pt s θ) (Ptt t θ) t
  h1 : ∀ t θ, T0 < t → HasDerivAt (fun s => P t s) (Ph t θ) θ
  h2 : ∀ t θ, T0 < t → HasDerivAt (fun s => Ph t s) (Phh t θ) θ
  eqn : ∀ t θ, T0 < t → Ptt t θ = Real.exp (-2 * t) * Phh t θ

/-- The points of the universe. -/
def pol (P : ℝ → ℝ → ℝ) (r : ℝ × ℝ) : ℂ := 1 / 4 + ((Real.exp (P r.1 r.2) : ℝ) : ℂ) * Complex.I

theorem pol_im (P : ℝ → ℝ → ℝ) (r : ℝ × ℝ) : (pol P r).im = Real.exp (P r.1 r.2) := by
  rw [pol, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; norm_num

theorem pol_re (P : ℝ → ℝ → ℝ) (r : ℝ × ℝ) : (pol P r).re = 1 / 4 := by
  rw [pol, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero]; norm_num

/-- The points as points of the half plane. -/
def polH (P : ℝ → ℝ → ℝ) (r : ℝ × ℝ) : ℍ := ⟨pol P r, by rw [pol_im]; exact Real.exp_pos _⟩

theorem pol_mem {P : ℝ → ℝ → ℝ} {r : ℝ × ℝ} (h : 0 < P r.1 r.2) : pol P r ∈ tileC := by
  have h1 : 1 < Real.exp (P r.1 r.2) := Real.one_lt_exp_iff.2 h
  refine ⟨by rw [pol_re]; norm_num, by rw [pol_re]; norm_num, ?_, by rw [pol_im]; linarith⟩
  rw [Complex.normSq_apply, pol_re, pol_im]; nlinarith

section pol
variable {L T0 : ℝ} {P Pt Ph Ptt Phh : ℝ → ℝ → ℝ} (h : Pol L T0 P Pt Ph Ptt Phh)
include h

theorem Pol.smoothZ {r : ℝ × ℝ} (hr : T0 < r.1) : ContDiffAt ℝ 3 (pol P) r :=
  contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp r (Real.contDiff_exp.contDiffAt.comp r (h.smooth r hr))).mul contDiffAt_const)

theorem Pol.dtZ {t : ℝ} (ht : T0 < t) (θ : ℝ) : dt (pol P) (t, θ) = ((Real.exp (P t θ) * Pt t θ : ℝ) : ℂ) * Complex.I := by
  refine dt_of_slice ((h.smoothZ (r := (t, θ)) ht).differentiableAt (by norm_num)) ?_
  exact (((h.d1 t θ ht).exp).ofReal_comp.mul_const Complex.I).const_add (1 / 4 : ℂ)

theorem Pol.dθZ {t : ℝ} (ht : T0 < t) (θ : ℝ) : dθ (pol P) (t, θ) = ((Real.exp (P t θ) * Ph t θ : ℝ) : ℂ) * Complex.I := by
  refine dθ_of_slice ((h.smoothZ (r := (t, θ)) ht).differentiableAt (by norm_num)) ?_
  exact (((h.h1 t θ ht).exp).ofReal_comp.mul_const Complex.I).const_add (1 / 4 : ℂ)

/-- **A solution of the linear equation is a wave map.** -/
theorem Pol.wave : IsWave L T0 (pol P) := by
  refine ⟨fun r hr => h.smoothZ hr, fun t x ht => by simp only [pol, h.per t x ht], fun r _ => by rw [pol_im]; exact Real.exp_pos _, fun r hr => ?_⟩
  obtain ⟨t, θ⟩ := r
  have ht : T0 < t := hr
  have sm := h.smoothZ (r := (t, θ)) ht
  have d1 : DifferentiableAt ℝ (dt (pol P)) (t, θ) := ((sm.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (dθ (pol P)) (t, θ) := ((sm.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have e1 : dt (dt (pol P)) (t, θ) = ((Real.exp (P t θ) * (Pt t θ ^ 2 + Ptt t θ) : ℝ) : ℂ) * Complex.I := by
    refine dt_of_slice d1 ?_
    have k1 := (((h.d1 t θ ht).exp).fun_mul (h.d2 t θ ht)).ofReal_comp.mul_const Complex.I
    refine (k1.congr_deriv (congrArg (fun x : ℝ => (x : ℂ) * Complex.I) (by ring))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using h.dtZ hs θ
  have e2 : dθ (dθ (pol P)) (t, θ) = ((Real.exp (P t θ) * (Ph t θ ^ 2 + Phh t θ) : ℝ) : ℂ) * Complex.I := by
    refine dθ_of_slice d2 ?_
    have k1 := (((h.h1 t θ ht).exp).fun_mul (h.h2 t θ ht)).ofReal_comp.mul_const Complex.I
    refine (k1.congr_deriv (congrArg (fun x : ℝ => (x : ℂ) * Complex.I) (by ring))).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact h.dθZ ht s
  have ex : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e1, e2, h.dtZ ht, h.dθZ ht, pol_im, h.eqn t θ ht, ex]
  have hy : Complex.exp (P t θ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg] at hy ⊢
  field_simp
  ring_nf
  simp only [hI, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, hI]; ring]
  ring

theorem Pol.pairs {t : ℝ} (ht : T0 < t) (θ : ℝ) : pair (pol P (t, θ)) (dt (pol P) (t, θ)) (dt (pol P) (t, θ)) = Pt t θ ^ 2 ∧ pair (pol P (t, θ)) (dθ (pol P) (t, θ)) (dθ (pol P) (t, θ)) = Ph t θ ^ 2 := by
  have hy := (Real.exp_pos (P t θ)).ne'
  constructor
  · rw [h.dtZ ht, Along.pair_eq, pol_im]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    field_simp; ring
  · rw [h.dθZ ht, Along.pair_eq, pol_im]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    field_simp; ring

theorem Pol.energy {t : ℝ} (ht : T0 < t) : waveE L (pol P) t = 1 / 2 * ∫ θ in (0 : ℝ)..L, (Pt t θ ^ 2 + Real.exp (-2 * t) * Ph t θ ^ 2) := by
  rw [waveE]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => by
    show pair _ _ _ + _ * pair _ _ _ = _
    rw [(h.pairs ht θ).1, (h.pairs ht θ).2]

end pol

/-- **The universe that expands at a steady speed `R`**, the same at every point of the circle. -/
theorem steadyU (L T0 a R : ℝ) : Pol L T0 (fun t _ => Real.log 2 + R * (t - a)) (fun _ _ => R) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  smooth r _ := (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).contDiffAt
  per _ _ _ := rfl
  d1 t _ _ := by simpa using (((hasDerivAt_id t).sub_const a).const_mul R).const_add (Real.log 2)
  d2 t _ _ := hasDerivAt_const t R
  h1 _ θ _ := hasDerivAt_const θ _
  h2 _ θ _ := hasDerivAt_const θ _
  eqn _ _ _ := by simp

theorem steadyU_energy (L T0 a R : ℝ) {t : ℝ} (ht : T0 < t) : waveE L (pol fun t _ => Real.log 2 + R * (t - a)) t = 1 / 2 * L * R ^ 2 := by
  rw [(steadyU L T0 a R).energy ht]
  simp; ring

/-- **A ripple added to a solution is a solution.** -/
theorem Pol.ripple {L T0 a κ : ℝ} {k : ℕ} {P Pt Ph Ptt Phh : ℝ → ℝ → ℝ} (h : Pol L T0 P Pt Ph Ptt Phh) (hL : 0 < L) (hκ : κ = 2 * Real.pi * k / L) {f g : ℝ → ℝ}
    (hf : ∀ t, a - 1 < t → HasDerivAt f (g t) t ∧ HasDerivAt g (-(κ ^ 2 * Real.exp (-2 * t)) * f t) t) :
    Pol L (max T0 (a - 1)) (fun t θ => P t θ + f t * Real.cos (κ * θ)) (fun t θ => Pt t θ + g t * Real.cos (κ * θ)) (fun t θ => Ph t θ + f t * (-(κ * Real.sin (κ * θ))))
      (fun t θ => Ptt t θ + -(κ ^ 2 * Real.exp (-2 * t)) * f t * Real.cos (κ * θ)) (fun t θ => Phh t θ + f t * (-(κ * (κ * Real.cos (κ * θ))))) where
  smooth r hr := by
    have h1 : ContDiffAt ℝ 3 (fun r : ℝ × ℝ => f r.1) r := ((mode_smooth hf 3).1.contDiffAt (isOpen_Ioi.mem_nhds ((le_max_right _ _).trans_lt hr))).comp r contDiffAt_fst
    exact (h.smooth r ((le_max_left _ _).trans_lt hr)).add (h1.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffAt)
  per t θ ht := by
    have e : κ * (θ + L) = κ * θ + k * (2 * Real.pi) := by rw [hκ]; field_simp
    rw [h.per t θ ((le_max_left _ _).trans_lt ht), e, Real.cos_add_nat_mul_two_pi]
  d1 t θ ht := (h.d1 t θ ((le_max_left _ _).trans_lt ht)).add ((hf t ((le_max_right _ _).trans_lt ht)).1.mul_const _)
  d2 t θ ht := (h.d2 t θ ((le_max_left _ _).trans_lt ht)).add ((hf t ((le_max_right _ _).trans_lt ht)).2.mul_const _)
  h1 t θ ht := by
    have c0 : HasDerivAt (fun θ => Real.cos (κ * θ)) (-(κ * Real.sin (κ * θ))) θ := (((hasDerivAt_id θ).const_mul κ).cos).congr_deriv (by (try simp only [id_eq]); ring)
    exact (h.h1 t θ ((le_max_left _ _).trans_lt ht)).add (c0.const_mul _)
  h2 t θ ht := by
    have s0 : HasDerivAt (fun θ => -(κ * Real.sin (κ * θ))) (-(κ * (κ * Real.cos (κ * θ)))) θ := (((((hasDerivAt_id θ).const_mul κ).sin).const_mul κ).neg).congr_deriv (by (try simp only [id_eq]); ring)
    exact (h.h2 t θ ((le_max_left _ _).trans_lt ht)).add (s0.const_mul _)
  eqn t θ ht := by rw [h.eqn t θ ((le_max_left _ _).trans_lt ht)]; ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Pol.wave
#print axioms RH.GravityLaw.EinsteinLimit.steadyU_energy
#print axioms RH.GravityLaw.EinsteinLimit.Pol.ripple
