import Vendor.Whole.Dec23.QueensKerr.MyersPerry
import Vendor.Whole.Dec18.TurokCmHartnollMp.RungHoles

/-!
# The ergosurface of the equal-spin hole in every even dimension, and the eight-dimensional cell

The hole has `k + 1` equal spins `a > 0` in `2k + 4` spacetime dimensions and outer horizon `R`, `a² ≤ (2k + 1) R²` with equality at the
extremal spin (`MyersPerry.lean`). In the slice swept by a meridian and the common phase, `∂_t` is null at `r = ergoRad θ`
(`mpSlice_dt_iff`), and the metric induced there at a constant time is `mpErgoE dθ² + mpErgoG dφ²`. This is a two-dimensional surface
in the ergosurface, which has dimension `2k + 2`; its curvature is not that of the whole ergosurface.

* **Its total curvature** (`mpErgo_totalCurvature`) is `4π κ/√(κ² + Ω²)`, with `κ` the surface gravity and `Ω` the angular velocity of
  the horizon (`mpKappa`, `mpOmega`, closed forms; for `k = 0` those of Kerr, `mpKappa_kerr`), in every even dimension and at every
  spin up to the extremal one, where it is `0` (`mpErgo_totalCurvature_extremal`).
* **At the extremal spin the curvature at the pole** tends to `−(2k + 1)²/((2k + 2) a²)` (`tendsto_gaussK_mpErgo_extremal`).
* **For `k = 0` it is Kerr's ergosurface** (`mpErgo_kerr`).
* **The eight-dimensional cell** `k = 2`, `a = √5 r₀`, `R = r₀`: its mass parameter is `216 r₀⁵` (`cell_mass`) and its ergosurface solves
  `(r − r₀)² cellQuartic r₀ r = 5 r₀² (r² + 5 r₀²)² sin²θ` (`cell_ergosurface`), `RH.RungHoles.cellQuartic`. The horizon has total
  curvature `4π`, curvature `−7/(18 r₀²)` at the pole, and fails the embedding condition (`cell_horizon`); the ergosurface has total
  curvature `0` and curvature `−5/(6 r₀²) = −25/(6a²)` at the pole (`cell_ergo`).

On the proof path: carries `ergo_totalCurvature` and its reading as a temperature from Kerr to the holes of `RH.RungHoles`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology

variable {k : ℕ} {R a : ℝ}

/-! ## The induced metric -/

/-- **The ergosurface is where `∂_t` is null**: `statF r = a² sin²θ`. -/
theorem mpSlice_dt_iff (k : ℕ) (R a : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    mpSlice k (mpMass k R a) a r θ 1 0 0 0 = 0 ↔ statF k R a r = a ^ 2 * sin θ ^ 2 := by
  have hE := oblE_pos hr a θ
  have hB : 0 < (r ^ 2 + a ^ 2) ^ k := by positivity
  have e1 : oblE r a θ = r ^ 2 + a ^ 2 - a ^ 2 * sin θ ^ 2 := by rw [oblE]; linear_combination a ^ 2 * sin_sq_add_cos_sq θ
  have e2 : mpSlice k (mpMass k R a) a r θ 1 0 0 0 = (mpMass k R a * r / (r ^ 2 + a ^ 2) ^ k - oblE r a θ) / oblE r a θ := by
    rw [mpSlice]; field_simp; ring
  rw [e2, div_eq_zero_iff, or_iff_left hE.ne', statF, e1]
  constructor <;> intro h <;> linarith

/-- The `dθ²` coefficient induced on the ergosurface at a constant time. -/
def mpErgoE (k : ℕ) (R a θ : ℝ) : ℝ :=
  mpSlice k (mpMass k R a) a (ergoRad k R a θ) θ 0 (deriv (ergoRad k R a) θ) 1 0

/-- The `dφ²` coefficient. -/
def mpErgoG (k : ℕ) (R a θ : ℝ) : ℝ := mpSlice k (mpMass k R a) a (ergoRad k R a θ) θ 0 0 0 1

/-- On the ergosurface `μ r = (r² + a²)ᵏ (r² + a² cos²θ)`. -/
theorem mass_on_ergo (hR : 0 < R) (ha : 0 < a) (θ : ℝ) :
    mpMass k R a * ergoRad k R a θ = (ergoRad k R a θ ^ 2 + a ^ 2) ^ k * oblE (ergoRad k R a θ) a θ := by
  have h := (ergoRad_spec (k := k) hR ha θ).2
  have hB : 0 < (ergoRad k R a θ ^ 2 + a ^ 2) ^ k := by positivity
  rw [statF, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hB.ne'] at h
  rw [← h, oblE]
  linear_combination (-(a ^ 2) * (ergoRad k R a θ ^ 2 + a ^ 2) ^ k) * sin_sq_add_cos_sq θ

theorem mpErgoG_eq (hR : 0 < R) (ha : 0 < a) (θ : ℝ) :
    mpErgoG k R a θ = sin θ ^ 2 * (ergoRad k R a θ ^ 2 + a ^ 2 + a ^ 2 * sin θ ^ 2) := by
  have hr := ergoRad_pos (k := k) hR ha θ
  have hE := oblE_pos hr a θ
  have hB : 0 < (ergoRad k R a θ ^ 2 + a ^ 2) ^ k := by positivity
  rw [mpErgoG, mpSlice, mass_on_ergo hR ha, div_self (mul_pos hB hE).ne']
  ring

/-- The slope of the radius, from the equation of the surface. -/
theorem statF'_mul_deriv (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    statF' k R a (ergoRad k R a θ) * deriv (ergoRad k R a) θ = 2 * a ^ 2 * sin θ * cos θ := by
  obtain ⟨ρ, U, hU, hsub, hρ, -, heq⟩ := exists_smooth_radius hR ha hout
  have e : ergoRad k R a =ᶠ[𝓝 θ] ρ := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht using (heq t (Ioo_subset_Icc_self ht)).symm
  have d : DifferentiableAt ℝ (ergoRad k R a) θ :=
    ((hρ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hsub (Ioo_subset_Icc_self hθ)))).congr_of_eventuallyEq e
  have h1 := (hasDerivAt_statF (k := k) (R := R) ha (ergoRad k R a θ)).comp θ d.hasDerivAt
  have h2 : HasDerivAt (fun t => a ^ 2 * sin t ^ 2) (2 * a ^ 2 * sin θ * cos θ) θ :=
    (((hasDerivAt_sin θ).pow 2).const_mul (a ^ 2)).congr_deriv (by push_cast; ring)
  have h3 : statF k R a ∘ ergoRad k R a = fun t => a ^ 2 * sin t ^ 2 := funext fun t => (ergoRad_spec hR ha t).2
  rw [h3] at h1
  exact h1.unique h2

theorem mpErgoE_eq (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    mpErgoE k R a θ = oblE (ergoRad k R a θ) a θ * (statF' k R a (ergoRad k R a θ) ^ 2 + 4 * a ^ 2 * cos θ ^ 2)
      / statF' k R a (ergoRad k R a θ) ^ 2 := by
  have hr := ergoRad_pos (k := k) hR ha θ
  have hs := sin_pos_of_mem_Ioo hθ
  have hE := oblE_pos hr a θ
  have hB : 0 < (ergoRad k R a θ ^ 2 + a ^ 2) ^ k := by positivity
  have hd := statF'_pos hR ha hout (ergoRad_gt (k := k) hR ha hθ)
  have h1 := statF'_mul_deriv hR ha hout hθ
  have h2 : deriv (ergoRad k R a) θ = 2 * a ^ 2 * sin θ * cos θ / statF' k R a (ergoRad k R a θ) := by
    rw [eq_div_iff hd.ne']; linarith
  have h3 : (ergoRad k R a θ ^ 2 + a ^ 2) ^ (k + 1) - mpMass k R a * ergoRad k R a θ
      = (ergoRad k R a θ ^ 2 + a ^ 2) ^ k * (a ^ 2 * sin θ ^ 2) := by
    rw [mass_on_ergo hR ha, pow_succ, oblE]
    linear_combination (-(a ^ 2) * (ergoRad k R a θ ^ 2 + a ^ 2) ^ k) * sin_sq_add_cos_sq θ
  rw [mpErgoE, mpSlice, h3, h2, mul_div_mul_left _ _ hB.ne']
  generalize statF' k R a (ergoRad k R a θ) = w at *
  field_simp
  ring

/-! ## The total curvature -/

/-- `(statF′)² + 4a² cos²θ` times `r² + a² cos²θ`, along a radius `ρ`. -/
def ergoN (k : ℕ) (R a : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ := oblE (ρ θ) a θ * (statF' k R a (ρ θ) ^ 2 + 4 * a ^ 2 * cos θ ^ 2)

/-- The radius of the circle of latitude along `ρ`. -/
def ergoF (a : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ := sin θ * √(ρ θ ^ 2 + a ^ 2 + a ^ 2 * sin θ ^ 2)

/-- The reciprocal root of the `dθ²` coefficient along `ρ`. -/
def ergoP (k : ℕ) (R a : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ := statF' k R a (ρ θ) / √(ergoN k R a ρ θ)

theorem ergoN_smooth (ha : 0 < a) {ρ : ℝ → ℝ} {U : Set ℝ} (hρ : ContDiffOn ℝ 2 ρ U) : ContDiffOn ℝ 2 (ergoN k R a ρ) U :=
  ((hρ.pow 2).add (contDiff_const.mul (contDiff_cos.pow 2)).contDiffOn).mul
    ((((contDiff_statF' ha).comp_contDiffOn hρ).pow 2).add (contDiff_const.mul (contDiff_cos.pow 2)).contDiffOn)

theorem mpErgo_profile (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) {ρ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsub : Icc 0 π ⊆ U) (hρ : ContDiffOn ℝ 2 ρ U) (hpos : ∀ θ ∈ U, 0 < ρ θ) (heq : ∀ θ ∈ Icc 0 π, ρ θ = ergoRad k R a θ) :
    Profile (mpErgoE k R a) (mpErgoG k R a) (ergoF a ρ) (ergoP k R a ρ) (U ∩ ergoN k R a ρ ⁻¹' Ioi 0) := by
  have hN := ergoN_smooth (k := k) (R := R) ha hρ
  have hd : ∀ θ ∈ Ioo 0 π, 0 < statF' k R a (ρ θ) := fun θ hθ => by
    rw [heq θ (Ioo_subset_Icc_self hθ)]; exact statF'_pos hR ha hout (ergoRad_gt hR ha hθ)
  have hN0 : ∀ θ ∈ Icc 0 π, 0 < ergoN k R a ρ θ := fun θ hθ => by
    refine mul_pos (oblE_pos (hpos θ (hsub hθ)) a θ) ?_
    rcases eq_or_ne (sin θ) 0 with h | h
    · have : cos θ ^ 2 = 1 := by have := sin_sq_add_cos_sq θ; rw [h] at this; linarith
      rw [this]; positivity
    · have hθ' : θ ∈ Ioo 0 π := by
        refine ⟨lt_of_le_of_ne hθ.1 fun e => h (by rw [← e, sin_zero]), lt_of_le_of_ne hθ.2 fun e => h (by rw [e, sin_pi])⟩
      have := hd θ hθ'
      positivity
  exact
  { isOpen := hN.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
    sub := fun θ hθ => ⟨hsub hθ, hN0 θ hθ⟩
    smoothF := contDiff_sin.contDiffOn.mul (ContDiffOn.sqrt
      ((((hρ.pow 2).add contDiffOn_const).add (contDiff_const.mul (contDiff_sin.pow 2)).contDiffOn).mono inter_subset_left)
      fun θ hθ => by positivity)
    smoothP := (((((contDiff_statF' ha).comp_contDiffOn hρ).mono inter_subset_left).div
      (ContDiffOn.sqrt (hN.mono inter_subset_left) fun θ hθ => ne_of_gt hθ.2) fun θ hθ => (Real.sqrt_pos.2 hθ.2).ne')).of_le
        (by norm_num)
    posF := fun θ hθ => by have := sin_pos_of_mem_Ioo hθ; unfold ergoF; positivity
    posP := fun θ hθ => div_pos (hd θ hθ) (Real.sqrt_pos.2 (hN0 θ (Ioo_subset_Icc_self hθ)))
    eqG := fun θ hθ => by
      rw [mpErgoG_eq hR ha, ergoF, mul_pow, Real.sq_sqrt (by positivity), heq θ (Ioo_subset_Icc_self hθ)]
    eqE := fun θ hθ => by
      have h1 := hN0 θ (Ioo_subset_Icc_self hθ)
      rw [ergoP, div_pow, Real.sq_sqrt h1.le, inv_div, mpErgoE_eq hR ha hout hθ, ergoN, heq θ (Ioo_subset_Icc_self hθ)] }

theorem deriv_ergoF (ha : 0 < a) {ρ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hρ : ContDiffOn ℝ 2 ρ U) {θ : ℝ} (hθ : θ ∈ U)
    (hs : sin θ = 0) : deriv (ergoF a ρ) θ = cos θ * √(ρ θ ^ 2 + a ^ 2) := by
  have h1 : ContDiffOn ℝ 2 (fun t => √(ρ t ^ 2 + a ^ 2 + a ^ 2 * sin t ^ 2)) U :=
    ContDiffOn.sqrt (((hρ.pow 2).add contDiffOn_const).add (contDiff_const.mul (contDiff_sin.pow 2)).contDiffOn) fun t _ => by
      positivity
  have h2 := ((h1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hθ)).hasDerivAt
  have h3 : HasDerivAt (ergoF a ρ) _ θ := (hasDerivAt_sin θ).mul h2
  rw [h3.deriv, hs]
  simp

/-- The surface gravity of the horizon, `((2k + 1) R² − a²)/(2R (R² + a²))`. -/
def mpKappa (k : ℕ) (R a : ℝ) : ℝ := ((2 * k + 1) * R ^ 2 - a ^ 2) / (2 * R * (R ^ 2 + a ^ 2))

/-- The angular velocity of the horizon, `a/(R² + a²)`. -/
def mpOmega (R a : ℝ) : ℝ := a / (R ^ 2 + a ^ 2)

/-- **The total curvature of the ergosurface's meridian surface**, from the Myers–Perry metric, in every even dimension `2k + 4` and at
every spin up to the extremal one: `4π κ/√(κ² + Ω²)`. -/
theorem mpErgo_totalCurvature (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) :
    totalCurvature (mpErgoE k R a) (mpErgoG k R a)
      = 4 * π * (mpKappa k R a / √(mpKappa k R a ^ 2 + mpOmega R a ^ 2)) := by
  obtain ⟨ρ, U, hU, hsub, hρ, hpos, heq⟩ := exists_smooth_radius hR ha hout
  have hB : 0 < R ^ 2 + a ^ 2 := by positivity
  have slope : ∀ θ ∈ Icc 0 π, sin θ = 0 → deriv (ergoF a ρ) θ * ergoP k R a ρ θ
      = cos θ * (mpKappa k R a / √(mpKappa k R a ^ 2 + mpOmega R a ^ 2)) := fun θ hθ hs => by
    have hc : cos θ ^ 2 = 1 := by have := sin_sq_add_cos_sq θ; rw [hs] at this; linarith
    have hr : ρ θ = R := (heq θ hθ).trans (ergoRad_pole hR ha hout hs)
    have e1 : statF' k R a R = 2 * (R ^ 2 + a ^ 2) * mpKappa k R a := by rw [statF'_horizon hR, mpKappa]; field_simp
    have e2 : 2 * a = 2 * (R ^ 2 + a ^ 2) * mpOmega R a := by rw [mpOmega]; field_simp
    have e3 : ergoN k R a ρ θ = (R ^ 2 + a ^ 2) * ((2 * (R ^ 2 + a ^ 2)) ^ 2 * (mpKappa k R a ^ 2 + mpOmega R a ^ 2)) := by
      rw [ergoN, hr, oblE, hc, e1]
      linear_combination (R ^ 2 + a ^ 2) * (2 * a + 2 * (R ^ 2 + a ^ 2) * mpOmega R a) * e2
    have hO : 0 < mpOmega R a := by unfold mpOmega; positivity
    have hq : 0 < √(mpKappa k R a ^ 2 + mpOmega R a ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hb : 0 < √(R ^ 2 + a ^ 2) := Real.sqrt_pos.2 hB
    rw [deriv_ergoF ha hU hρ (hsub hθ) hs, ergoP, e3, hr, e1, Real.sqrt_mul hB.le, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    field_simp
  rw [(mpErgo_profile hR ha hout hU hsub hρ hpos heq).totalCurvature_eq, slope 0 ⟨le_rfl, pi_pos.le⟩ sin_zero,
    slope π ⟨pi_pos.le, le_rfl⟩ sin_pi, cos_zero, cos_pi]
  ring

/-- **The integral converges**, at the extremal spin too. -/
theorem mpErgo_intervalIntegrable (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) :
    IntervalIntegrable (fun θ => gaussK (mpErgoE k R a) (mpErgoG k R a) θ * √(mpErgoE k R a θ * mpErgoG k R a θ))
      MeasureTheory.volume 0 π := by
  obtain ⟨ρ, U, hU, hsub, hρ, hpos, heq⟩ := exists_smooth_radius hR ha hout
  exact (mpErgo_profile hR ha hout hU hsub hρ hpos heq).intervalIntegrable_gaussK

/-- **At the extremal spin the total curvature is `0`.** -/
theorem mpErgo_totalCurvature_extremal (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    totalCurvature (mpErgoE k R a) (mpErgoG k R a) = 0 := by
  rw [mpErgo_totalCurvature hR ha hext.le, mpKappa, hext]; simp

/-- **At the extremal spin the curvature at the pole** tends to `−(2k + 1)²/((2k + 2) a²)`. -/
theorem tendsto_gaussK_mpErgo_extremal (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    Tendsto (gaussK (mpErgoE k R a) (mpErgoG k R a)) (𝓝[>] 0) (𝓝 (-((2 * k + 1) ^ 2 / ((2 * k + 2) * a ^ 2)))) := by
  obtain ⟨J, hJ, h1, h2, h3, h4⟩ := exists_root_extremal hR ha hext
  obtain ⟨hd, h5, h6⟩ := extremal_coordinate hR ha hext hJ h1 h2 h3
  obtain ⟨ρ, U, hU, hsub, hρ, hpos, heq⟩ := exists_radius_of_coordinate hR (hJ.of_le (by norm_num)) h5
    (contDiff_const.mul contDiff_sin) h6
  have prof := mpErgo_profile hR ha hext.le hU hsub hρ (fun θ hθ => (hpos θ hθ).1) heq
  have hB : 0 < R ^ 2 + a ^ 2 := by positivity
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  have h0 : (0 : ℝ) ∈ U := hsub ⟨le_rfl, pi_pos.le⟩
  have hr : ρ 0 = R := (heq 0 ⟨le_rfl, pi_pos.le⟩).trans (ergoRad_pole hR ha hext.le sin_zero)
  have hN : ergoN k R a ρ 0 = (R ^ 2 + a ^ 2) * (2 * a) ^ 2 := by
    rw [ergoN, hr, statF'_horizon hR, hext, oblE, cos_zero, ← hext]; ring
  have hN0 : 0 < ergoN k R a ρ 0 := by rw [hN]; positivity
  have hP0 : ergoP k R a ρ 0 = 0 := by rw [ergoP, hr, statF'_horizon hR, hext]; simp
  have hF1 : deriv (ergoF a ρ) 0 = √(R ^ 2 + a ^ 2) := by rw [deriv_ergoF ha hU hρ h0 sin_zero, hr, cos_zero, one_mul]
  have hP1 : deriv (ergoP k R a ρ) 0 = deriv J R / √(R ^ 2 + a ^ 2) := by
    have e : ergoP k R a ρ =ᶠ[𝓝 0] fun θ => sin θ * (2 * a * deriv J (ρ θ) / √(ergoN k R a ρ θ)) := by
      filter_upwards [hU.mem_nhds h0] with θ hθ
      rw [ergoP, hd, (hpos θ hθ).2]; ring
    have dρ := (hρ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds h0)
    have dJ : DifferentiableAt ℝ (deriv J) (ρ 0) :=
      ((contDiff_succ_iff_deriv (n := 2)).1 hJ).2.2.differentiable (by norm_num) _
    have dN := ((ergoN_smooth (k := k) (R := R) ha hρ).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds h0)
    have dW : DifferentiableAt ℝ (fun θ => 2 * a * deriv J (ρ θ) / √(ergoN k R a ρ θ)) 0 :=
      ((dJ.comp (0 : ℝ) dρ).const_mul (2 * a)).div (dN.sqrt hN0.ne') (Real.sqrt_pos.2 hN0).ne'
    have h7 := (hasDerivAt_sin 0).mul dW.hasDerivAt
    have hb : 0 < √(R ^ 2 + a ^ 2) := Real.sqrt_pos.2 hB
    refine e.deriv_eq.trans (h7.deriv.trans ?_)
    rw [sin_zero, cos_zero, zero_mul, add_zero, one_mul, hr, hN, Real.sqrt_mul hB.le, Real.sqrt_sq (by positivity)]
    field_simp
  have key := prof.tendsto_gaussK_cusp (by simp [ergoF]) hP0 (by rw [hF1]; exact (Real.sqrt_pos.2 hB).ne')
  have e : -(deriv (ergoP k R a ρ) 0) ^ 2 = -((2 * k + 1) ^ 2 / ((2 * k + 2) * a ^ 2)) := by
    rw [hP1, div_pow, h4, Real.sq_sqrt hB.le, hext]
    field_simp
    ring
  rwa [e] at key

/-! ## Kerr is the case of one spin plane -/

/-- For one spin plane `mpKappa` and `mpOmega` at `R = r₊` are the surface gravity and angular velocity of Kerr's horizon. -/
theorem mpKappa_kerr {M : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    mpKappa 0 (RH.KerrComplexTime.rp M a) a = RH.KerrComplexTime.kp M a ∧
      mpOmega (RH.KerrComplexTime.rp M a) a = RH.KerrComplexTime.omp M a := by
  have hr := rp_pos hM a
  have h1 := RH.KerrComplexTime.rp_mul_rm h ha
  refine ⟨?_, rfl⟩
  rw [mpKappa, RH.KerrComplexTime.kp, ← h1]
  have : 0 < RH.KerrComplexTime.rp M a ^ 2 + RH.KerrComplexTime.rp M a * RH.KerrComplexTime.rm M a := by
    rw [h1]; positivity
  push_cast
  field_simp
  ring

/-- **For one spin plane the surface is Kerr's ergosurface.** -/
theorem mpErgo_kerr {M : ℝ} (ha : 0 < a) (h : a ≤ M) :
    mpErgoE 0 (RH.KerrComplexTime.rp M a) a = ergoE M a ∧ mpErgoG 0 (RH.KerrComplexTime.rp M a) a = ergoG M a := by
  have hM : 0 < M := ha.trans_le h
  have hr := rp_pos hM a
  have hm : mpMass 0 (RH.KerrComplexTime.rp M a) a = 2 * M := by
    rw [mpMass, zero_add, pow_one, RH.KerrComplexTime.rp_sq_add h ha.le]; field_simp
  have hge : a ≤ RH.KerrComplexTime.rp M a :=
    h.trans (by rw [RH.KerrComplexTime.rp]; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2), show RH.KerrComplexTime.D M a = √(M ^ 2 - a ^ 2) from rfl])
  have hrad : ergoRad 0 (RH.KerrComplexTime.rp M a) a = ergoR M a := by
    funext θ
    refine (ergoRad_unique hr ha (by push_cast; nlinarith) ?_ ?_).symm
    · rw [RH.KerrComplexTime.rp, RH.KerrComplexTime.D, ergoR]
      have : √(M ^ 2 - a ^ 2) ≤ √(M ^ 2 - a ^ 2 * cos θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 (cos_sq_le_one θ))])
      linarith
    · rw [statF, hm, pow_zero, div_one]
      linear_combination ergoR_sq ha.le h θ - a ^ 2 * sin_sq_add_cos_sq θ
  constructor <;> funext θ
  · have := mpSlice_kerr M a (ergoR_pos hM a θ) θ 0 (deriv (ergoR M a) θ) 1 0
    rw [neg_zero] at this
    rw [mpErgoE, hm, hrad, this, ergoE]
  · have := mpSlice_kerr M a (ergoR_pos hM a θ) θ 0 0 0 1
    rw [mpErgoG, hm, hrad, ergoG, ← this, mpSlice, mpSlice]; ring

/-! ## The eight-dimensional cell -/

/-- The cell has mass parameter `216 r₀⁵`. -/
theorem cell_mass {r₀ : ℝ} (h : 0 < r₀) : mpMass 2 r₀ (√5 * r₀) = 216 * r₀ ^ 5 := by
  rw [mpMass, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp; ring

theorem cell_extremal (r₀ : ℝ) : (√5 * r₀) ^ 2 = (2 * ((2 : ℕ) : ℝ) + 1) * r₀ ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

/-- **The cell's ergosurface**: its radius solves `(r − r₀)² cellQuartic r₀ r = 5 r₀² (r² + 5 r₀²)² sin²θ`. -/
theorem cell_ergosurface {r₀ : ℝ} (h : 0 < r₀) (θ : ℝ) :
    (ergoRad 2 r₀ (√5 * r₀) θ - r₀) ^ 2 * RH.RungHoles.cellQuartic r₀ (ergoRad 2 r₀ (√5 * r₀) θ)
      = 5 * r₀ ^ 2 * (ergoRad 2 r₀ (√5 * r₀) θ ^ 2 + 5 * r₀ ^ 2) ^ 2 * sin θ ^ 2 := by
  have ha : 0 < √5 * r₀ := by positivity
  have e := (ergoRad_spec (k := 2) h ha θ).2
  have h5 : (√5 * r₀) ^ 2 = 5 * r₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [statF, cell_mass h, h5] at e
  generalize ergoRad 2 r₀ (√5 * r₀) θ = r at *
  have hB : 0 < r ^ 2 + 5 * r₀ ^ 2 := by positivity
  rw [← RH.RungHoles.mp8_extremal, RH.RungHoles.mp8, h5]
  field_simp at e
  linear_combination e

/-- **The cell's horizon**: total curvature `4π`, curvature `−7/(18 r₀²)` at the pole, and it fails the embedding condition. -/
theorem cell_horizon {r₀ : ℝ} (h : 0 < r₀) :
    totalCurvature (mpHorE 2 r₀ (√5 * r₀)) (mpHorG 2 r₀ (√5 * r₀)) = 4 * π ∧
    Tendsto (gaussK (mpHorE 2 r₀ (√5 * r₀)) (mpHorG 2 r₀ (√5 * r₀))) (𝓝[>] 0) (𝓝 (-(7 / (18 * r₀ ^ 2)))) ∧
    ¬ EmbedsR3 (mpHorE 2 r₀ (√5 * r₀)) (mpHorG 2 r₀ (√5 * r₀)) := by
  have h5 : (√5 * r₀) ^ 2 = 5 * r₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨mpHor_totalCurvature 2 h _, ?_, ?_⟩
  · have := tendsto_gaussK_mpHor 2 h (√5 * r₀)
    rwa [h5, show (r₀ ^ 2 - 3 * (5 * r₀ ^ 2)) / (r₀ ^ 2 + 5 * r₀ ^ 2) ^ 2 = -(7 / (18 * r₀ ^ 2)) by field_simp; ring] at this
  · rw [mpHor_embeds_iff 2 h, h5]
    have : 0 < r₀ ^ 2 := by positivity
    linarith

/-- **The cell's ergosurface**: the meridian surface has total curvature `0`, and its curvature tends to `−5/(6 r₀²) = −25/(6a²)` at the
pole. -/
theorem cell_ergo {r₀ : ℝ} (h : 0 < r₀) :
    totalCurvature (mpErgoE 2 r₀ (√5 * r₀)) (mpErgoG 2 r₀ (√5 * r₀)) = 0 ∧
    Tendsto (gaussK (mpErgoE 2 r₀ (√5 * r₀)) (mpErgoG 2 r₀ (√5 * r₀))) (𝓝[>] 0) (𝓝 (-(25 / (6 * (√5 * r₀) ^ 2)))) := by
  have ha : 0 < √5 * r₀ := by positivity
  refine ⟨mpErgo_totalCurvature_extremal h ha (cell_extremal r₀), ?_⟩
  have := tendsto_gaussK_mpErgo_extremal h ha (cell_extremal r₀)
  rwa [show (2 * ((2 : ℕ) : ℝ) + 1) ^ 2 / ((2 * ((2 : ℕ) : ℝ) + 2) * (√5 * r₀) ^ 2) = 25 / (6 * (√5 * r₀) ^ 2) by
    push_cast; norm_num] at this

end RH.QueensKerr
