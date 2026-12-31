import Vendor.Whole.Dec30.EinsteinLimit.Strict

/-!
# The lattice also follows wave maps that break Einstein's momentum constraint

`einstein_limit` says that solutions of Einstein's equations are followed. The lattice follows the field equations for `P` and `P'`. Einstein's equations for `λ` ask in addition that the total flux
`∮ 2(P_θ P_τ + e^{2P} P'_θ P'_τ) dθ`, the momentum round the circle, is zero (`Root.total_flux_zero`).

**`follows_nonzero_flux`**: `P = −Cτ + f(τ) cos θ + b(τ) sin θ`, `P' = 1/4`, with `f`, `b` two independent solutions of `f'' = −e^{−2τ} f`, is a wave map of period `2π` whose points are in the table on `[1, 2]`; its total flux is `−2π`, so no
periodic `λ` of class `C²` makes it a vacuum metric; and the quantum lattice follows it on `[1, 2]` in the sense of `Fol`, as it follows the solutions.

The theorem and its proof are an independent checker's (30 December 2026).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Calculus

open RH.GravityLaw.Gowdy (late base gowdy gowdy_isVacuum_iff coordPartial_of_lines mode modeD hasDerivAt_mode hasDerivAt_modeD contDiff_mode)

open scoped Topology InnerProductSpace

/-- The second solution of `f'' = -e^{-2t} f`. -/
def I0 (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (mode s ^ 2)⁻¹
/-- The mode of `sin θ`. -/
def bb (t : ℝ) : ℝ := mode t * I0 t
/-- Its derivative. -/
def bD (t : ℝ) : ℝ := modeD t * I0 t + (mode t)⁻¹

theorem hI0 {t : ℝ} (ht : 0 < t) : HasDerivAt I0 (mode t ^ 2)⁻¹ t := by
  have cm : Continuous mode := contDiff_mode.1.continuous
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · refine ContinuousOn.intervalIntegrable fun s hs => ?_
    rw [uIcc_of_le ht.le] at hs
    exact ((cm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (mode_pos hs.1).ne')).continuousWithinAt
  · exact ((cm.measurable.pow_const 2).inv.stronglyMeasurable).stronglyMeasurableAtFilter
  · exact (cm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (mode_pos ht.le).ne')

theorem hbb {t : ℝ} (ht : 0 < t) : HasDerivAt bb (bD t) t := by
  refine ((hasDerivAt_mode t).mul (hI0 ht)).congr_deriv ?_
  have := (mode_pos ht.le).ne'
  rw [bD]; field_simp

theorem hbD {t : ℝ} (ht : 0 < t) : HasDerivAt bD (-(Real.exp (-2 * t) * bb t)) t := by
  have hm := (mode_pos ht.le).ne'
  refine (((hasDerivAt_modeD t).mul (hI0 ht)).add ((hasDerivAt_mode t).inv hm)).congr_deriv ?_
  rw [bb]; field_simp; ring

theorem smI0 : ContDiffOn ℝ 3 I0 (Ioi 0) := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht => (hI0 ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr (f := fun t => (mode t ^ 2)⁻¹) (fun t ht => ?_) fun t ht => (hI0 ht).deriv
  exact (((contDiff_mode.1.of_le (by norm_num)).pow 2).contDiffAt.inv (pow_ne_zero 2 (mode_pos (le_of_lt ht)).ne')).contDiffWithinAt

theorem smbb {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 3 bb t := contDiff_mode.1.contDiffAt.mul (smI0.contDiffAt (Ioi_mem_nhds ht))

/-- `P = −Cτ + f(τ) cos θ + b(τ) sin θ`. -/
def pp (C : ℝ) (r : Coord 2) : ℝ := -C * r 0 + mode (r 0) * Real.cos (r 1) + bb (r 0) * Real.sin (r 1)

theorem smpp (C : ℝ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ 3 (pp C) r := by
  have c0 : ContDiffAt ℝ 3 (fun r : Coord 2 => r 0) r := (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt
  exact ((contDiffAt_const.mul c0).add ((Gowdy.contDiff_time contDiff_mode.1).contDiffAt.mul Gowdy.contDiff_cos_theta.contDiffAt)).add
    ((ContDiffAt.comp (g := bb) (f := fun r : Coord 2 => r 0) r (smbb hr) c0 : ContDiffAt ℝ 3 (fun r : Coord 2 => bb (r 0)) r).mul Gowdy.contDiff_sin_theta.contDiffAt)

theorem dpp (C : ℝ) {r : Coord 2} (hr : 0 < r 0) : coordPartial 0 (pp C) r = -C + modeD (r 0) * Real.cos (r 1) + bD (r 0) * Real.sin (r 1) ∧
    coordPartial 1 (pp C) r = -(mode (r 0) * Real.sin (r 1)) + bb (r 0) * Real.cos (r 1) := by
  refine coordPartial_of_lines ((smpp C hr).differentiableAt (by norm_num)) ?_ ?_
  · exact ((((hasDerivAt_id' (r 0)).const_mul (-C)).fun_add ((hasDerivAt_mode (r 0)).mul_const (Real.cos (r 1)))).fun_add ((hbb hr).mul_const (Real.sin (r 1)))).congr_deriv (by ring)
  · exact ((((Real.hasDerivAt_cos (r 1)).const_mul (mode (r 0))).const_add (-C * r 0)).fun_add ((Real.hasDerivAt_sin (r 1)).const_mul (bb (r 0)))).congr_deriv (by ring)

theorem cp_congr {F G : Coord 2 → ℝ} {r : Coord 2} (h : F =ᶠ[𝓝 r] G) (i : Fin 2) : coordPartial i F r = coordPartial i G r := by
  unfold coordPartial; rw [h.fderiv_eq]

theorem ddpp (C : ℝ) {r : Coord 2} (hr : 0 < r 0) :
    coordPartial 0 (coordPartial 0 (pp C)) r = -(Real.exp (-2 * r 0) * mode (r 0)) * Real.cos (r 1) + -(Real.exp (-2 * r 0) * bb (r 0)) * Real.sin (r 1) ∧
    coordPartial 1 (coordPartial 1 (pp C)) r = -(mode (r 0) * Real.cos (r 1)) - bb (r 0) * Real.sin (r 1) := by
  have hn : late 0 ∈ 𝓝 r := (Gowdy.isOpen_late 0).mem_nhds hr
  have e0 : coordPartial 0 (pp C) =ᶠ[𝓝 r] fun r => -C + modeD (r 0) * Real.cos (r 1) + bD (r 0) * Real.sin (r 1) := by
    filter_upwards [hn] with x hx using (dpp C hx).1
  have e1 : coordPartial 1 (pp C) =ᶠ[𝓝 r] fun r => -(mode (r 0) * Real.sin (r 1)) + bb (r 0) * Real.cos (r 1) := by
    filter_upwards [hn] with x hx using (dpp C hx).2
  have d0 : DifferentiableAt ℝ (fun r : Coord 2 => -C + modeD (r 0) * Real.cos (r 1) + bD (r 0) * Real.sin (r 1)) r :=
    ((differentiableAt_coordPartial ((smpp C hr).of_le (by norm_num)) 0).congr_of_eventuallyEq e0.symm)
  have d1 : DifferentiableAt ℝ (fun r : Coord 2 => -(mode (r 0) * Real.sin (r 1)) + bb (r 0) * Real.cos (r 1)) r :=
    ((differentiableAt_coordPartial ((smpp C hr).of_le (by norm_num)) 1).congr_of_eventuallyEq e1.symm)
  rw [cp_congr e0, cp_congr e1]
  constructor
  · refine (coordPartial_of_lines d0 (b := -modeD (r 0) * Real.sin (r 1) + bD (r 0) * Real.cos (r 1)) ?_ ?_).1
    · exact (((hasDerivAt_modeD (r 0)).mul_const (Real.cos (r 1))).const_add (-C)).fun_add ((hbD hr).mul_const (Real.sin (r 1)))
    · exact ((((Real.hasDerivAt_cos (r 1)).const_mul (modeD (r 0))).const_add (-C)).fun_add ((Real.hasDerivAt_sin (r 1)).const_mul (bD (r 0)))).congr_deriv (by ring)
  · refine (coordPartial_of_lines d1 (a := -(modeD (r 0) * Real.sin (r 1)) + bD (r 0) * Real.cos (r 1)) ?_ ?_).2
    · exact ((hasDerivAt_mode (r 0)).mul_const (Real.sin (r 1))).fun_neg.fun_add ((hbb hr).mul_const (Real.cos (r 1)))
    · exact (((Real.hasDerivAt_sin (r 1)).const_mul (mode (r 0))).fun_neg.fun_add ((Real.hasDerivAt_cos (r 1)).const_mul (bb (r 0)))).congr_deriv (by ring)

theorem fieldpp (C : ℝ) : Gowdy.FieldEquations (pp C) (fun _ => 1 / 4) (late 0) := fun r hr => by
  constructor
  · simp only [Gowdy.waveP, dconst, (ddpp C hr).1, (ddpp C hr).2]; ring
  · simp only [Gowdy.waveQ, dconst]; ring

theorem perpp (C t x : ℝ) : pp C (Gowdy.pt t (x + 2 * Real.pi)) = pp C (Gowdy.pt t x) := by simp [pp]

/-- The total flux at the time `1` is `−2π`. -/
theorem fluxpp (C : ℝ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt 1 θ) = -(2 * Real.pi) := by
  have hm : mode 1 ≠ 0 := (mode_pos zero_le_one).ne'
  have hw : mode 1 * bD 1 - bb 1 * modeD 1 = 1 := by rw [bD, bb]; field_simp; ring
  have h1 : (1 : ℝ) > 0 := one_pos
  set a := mode 1
  set a' := modeD 1
  set b := bb 1
  set b' := bD 1
  have hF : ∀ θ, HasDerivAt (fun θ => 2 * (-C * (a * Real.cos θ + b * Real.sin θ) - (a * a') * (Real.sin θ ^ 2 / 2) + (b * b') * (Real.sin θ ^ 2 / 2) -
      a * b' * ((θ - Real.sin θ * Real.cos θ) / 2) + b * a' * ((θ + Real.sin θ * Real.cos θ) / 2)))
      (Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt 1 θ)) θ := fun θ => by
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have hi := hasDerivAt_id' θ
    refine (((((((hc.const_mul a).fun_add (hs.const_mul b)).const_mul (-C)).fun_sub (((hs.fun_pow 2).div_const 2).const_mul (a * a'))).fun_add (((hs.fun_pow 2).div_const 2).const_mul (b * b'))).fun_sub
      (((hi.fun_sub (hs.fun_mul hc)).div_const 2).const_mul (a * b'))).fun_add (((hi.fun_add (hs.fun_mul hc)).div_const 2).const_mul (b * a'))).const_mul 2 |>.congr_deriv ?_
    have e := dpp C (r := Gowdy.pt 1 θ) one_pos
    simp only [Gowdy.flux, dconst, e.1, e.2]
    have p0 : Gowdy.pt 1 θ 0 = 1 := rfl
    have p1 : Gowdy.pt 1 θ 1 = θ := rfl
    simp only [p0, p1]
    have sc := Real.sin_sq_add_cos_sq θ
    push_cast
    linear_combination (a * b' - b * a') * sc
  have hcont : Continuous fun θ => Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt 1 θ) := by
    have e : (fun θ => Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt 1 θ)) = fun θ => 2 * ((-(a * Real.sin θ) + b * Real.cos θ) * (-C + a' * Real.cos θ + b' * Real.sin θ)) := funext fun θ => by
      have e := dpp C (r := Gowdy.pt 1 θ) one_pos
      simp only [Gowdy.flux, dconst, e.1, e.2]
      have p0 : Gowdy.pt 1 θ 0 = 1 := rfl
      have p1 : Gowdy.pt 1 θ 1 = θ := rfl
      simp only [p0, p1]; ring
    rw [e]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF θ) (hcont.intervalIntegrable _ _)]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  linear_combination (-(2 * Real.pi)) * hw

/-- **The lattice follows a wave map that is not a vacuum Gowdy metric of the circle**: no `λ` of period `2π` makes `gowdy P ¼ λ` vacuum, and the lattice follows it on `[1, 2]` as it follows the solutions of Einstein's equations. -/
theorem follows_nonzero_flux : ∃ P : Coord 2 → ℝ, IsWave (2 * Real.pi) 0 (fun r => ((gowdyPt P (fun _ => 1 / 4) (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) ∧
    (∀ lam : Coord 2 → ℝ, (∀ r ∈ late 0, ContDiffAt ℝ 2 lam r) → (∀ t x, 0 < t → lam (Gowdy.pt t (x + 2 * Real.pi)) = lam (Gowdy.pt t x)) →
      ¬ IsVacuum (gowdy P (fun _ => 1 / 4) lam) (base ⁻¹' late 0)) ∧
    (∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, gowdyPt P (fun _ => 1 / 4) (Gowdy.pt t θ) ∈ tile) ∧
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Fol.{0} (2 * Real.pi) n ħ 1 2 (fun r => ((gowdyPt P (fun _ => 1 / 4) (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) η := by
  have cb : ContinuousOn (fun t => |mode t| + |bb t|) (Icc 1 2) := fun t ht =>
    (contDiff_mode.1.continuous.continuousAt.abs.add (hbb (by linarith [ht.1])).continuousAt.abs).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨le_rfl, by norm_num⟩)
  have hW := isWave_of_field (P := pp (M + 1)) (P' := fun _ => 1 / 4) (T0 := 0) (L := 2 * Real.pi) (fun r hr => smpp _ hr) (fun _ _ => contDiffAt_const)
    (fun t x _ => perpp _ t x) (fun _ _ _ => rfl) (fieldpp _)
  have ht : ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, gowdyPt (pp (M + 1)) (fun _ => 1 / 4) (Gowdy.pt t θ) ∈ tile := fun t ht θ => by
    have h1 := (le_abs_self _).trans (hM t ht)
    have h2 : mode t * Real.cos θ ≤ |mode t| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
    have h3 : bb t * Real.sin θ ≤ |bb t| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ))
    have hP : pp (M + 1) (Gowdy.pt t θ) < 0 := by
      show -(M + 1) * t + mode t * Real.cos θ + bb t * Real.sin θ < 0
      nlinarith [ht.1]
    have hy : 1 < Real.exp (-pp (M + 1) (Gowdy.pt t θ)) := Real.one_lt_exp_iff.2 (neg_pos.2 hP)
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) < 1 / 4; norm_num
    · show (1 / 4 : ℝ) < 1 / 2; norm_num
    · show 1 < Complex.normSq ⟨1 / 4, Real.exp (-pp (M + 1) (Gowdy.pt t θ))⟩
      rw [Complex.normSq_mk]; nlinarith
  refine ⟨pp (M + 1), hW, fun lam h1 h2 hV => ?_, ht, fun η hη => fol_of_wave (by positivity) hW one_pos (by norm_num) (fun t h θ => coe_mem_tileC.2 (ht t h θ)) hη⟩
  have hL := ((gowdy_isVacuum_iff (Gowdy.isOpen_late 0) (fun r hr => (smpp (M + 1) hr).of_le (by norm_num)) (fun _ _ => contDiffAt_const) h1).1 hV).2
  have h3 := total_flux_zero h1 h2 hL (τ := 1) one_pos
  rw [fluxpp] at h3
  linarith [Real.pi_pos]

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.follows_nonzero_flux
