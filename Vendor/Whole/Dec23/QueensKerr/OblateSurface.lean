import Vendor.Whole.Dec23.QueensKerr.SurfaceCurvature

/-!
# The surface shared by the horizons of rotating holes

The metric `(R² + a² cos²θ) dθ² + (R² + a²)² sin²θ/(R² + a² cos²θ) dφ²` (`oblE`, `oblG`), for `R > 0` and any `a`. It is the
horizon of Kerr's hole at `R = r₊` (`HorizonMetric.lean`) and the surface swept by a meridian and the common phase in the horizon of
the equal-spin Myers–Perry hole in every even dimension (`MyersPerry.lean`).

* `oblate_totalCurvature`: its total curvature is `4π`.
* `gaussK_oblate`: `K = (R² + a²)(R² − 3a² cos²θ)/(R² + a² cos²θ)³`, tending to `(R² − 3a²)/(R² + a²)²` at the pole
  (`tendsto_gaussK_oblate`).
* `oblate_embeds_iff`: it meets the condition `(d√G/dθ)² ≤ E` for a surface of revolution in Euclidean 3-space (`EmbedsR3`) at every
  latitude exactly when `3a² ≤ R²`.

On the proof path: the one computation behind the horizons of `HorizonMetric.lean` and `MyersPerry.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology

/-- The `dθ²` coefficient `R² + a² cos² θ`. -/
def oblE (R a θ : ℝ) : ℝ := R ^ 2 + a ^ 2 * cos θ ^ 2

/-- The radius of the circle of latitude, `(R² + a²) sin θ/√(R² + a² cos² θ)`. -/
def oblF (R a θ : ℝ) : ℝ := sin θ * ((R ^ 2 + a ^ 2) / √(oblE R a θ))

/-- The `dφ²` coefficient, the square of that radius. -/
def oblG (R a θ : ℝ) : ℝ := oblF R a θ ^ 2

/-- The condition for a surface of revolution in Euclidean 3-space (Pelavas, Neary, Lake, gr-qc/0012052, (43)): with circles of
radius `√G`, the radius grows no faster than the length along the meridian, `(d√G/dθ)² ≤ E`, at every latitude between the poles. -/
def EmbedsR3 (E G : ℝ → ℝ) : Prop := ∀ θ ∈ Ioo 0 π, deriv (fun t => √(G t)) θ ^ 2 ≤ E θ

variable {R : ℝ}

theorem oblE_pos (hR : 0 < R) (a θ : ℝ) : 0 < oblE R a θ := by unfold oblE; positivity

theorem oblF_pos (hR : 0 < R) (a : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 < oblF R a θ := by
  have := sin_pos_of_mem_Ioo hθ
  have := Real.sqrt_pos.2 (oblE_pos hR a θ)
  unfold oblF; positivity

theorem hasDerivAt_oblE (R a θ : ℝ) : HasDerivAt (oblE R a) (-(2 * a ^ 2 * cos θ * sin θ)) θ :=
  ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (R ^ 2)).congr_deriv (by push_cast; ring)

theorem hasDerivAt_oblF (hR : 0 < R) (a θ : ℝ) :
    HasDerivAt (oblF R a) ((R ^ 2 + a ^ 2) ^ 2 * cos θ / (oblE R a θ * √(oblE R a θ))) θ := by
  have hS := oblE_pos hR a θ
  have hq := Real.sqrt_pos.2 hS
  have hq2 := Real.sq_sqrt hS.le
  have h2 : HasDerivAt (oblF R a) (cos θ * ((R ^ 2 + a ^ 2) / √(oblE R a θ))
      + sin θ * ((0 * √(oblE R a θ) - (R ^ 2 + a ^ 2) * (-(2 * a ^ 2 * cos θ * sin θ) / (2 * √(oblE R a θ))))
          / √(oblE R a θ) ^ 2)) θ :=
    (hasDerivAt_sin θ).mul ((hasDerivAt_const θ (R ^ 2 + a ^ 2)).div ((hasDerivAt_oblE R a θ).sqrt hS.ne') hq.ne')
  refine h2.congr_deriv ?_
  have hc := sin_sq_add_cos_sq θ
  have hE : oblE R a θ = R ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
  generalize √(oblE R a θ) = w at *
  rw [← hq2]
  field_simp
  linear_combination cos θ * (R ^ 2 + a ^ 2) * (hq2 + hE + a ^ 2 * hc)

theorem contDiff_sqrt_oblE (hR : 0 < R) (a : ℝ) : ContDiff ℝ 2 fun θ => √(oblE R a θ) :=
  ContDiff.sqrt (contDiff_const.add (contDiff_const.mul (contDiff_cos.pow 2))) fun θ => (oblE_pos hR a θ).ne'

theorem oblate_profile (hR : 0 < R) (a : ℝ) :
    Profile (oblE R a) (oblG R a) (oblF R a) (fun θ => (√(oblE R a θ))⁻¹) univ where
  isOpen := isOpen_univ
  sub := subset_univ _
  smoothF := (contDiff_sin.mul (contDiff_const.div (contDiff_sqrt_oblE hR a) fun θ =>
    (Real.sqrt_pos.2 (oblE_pos hR a θ)).ne')).contDiffOn
  smoothP := (((contDiff_sqrt_oblE hR a).of_le (by norm_num)).inv fun θ => (Real.sqrt_pos.2 (oblE_pos hR a θ)).ne').contDiffOn
  posF := fun _ hθ => oblF_pos hR a hθ
  posP := fun θ _ => inv_pos.2 (Real.sqrt_pos.2 (oblE_pos hR a θ))
  eqG := fun _ _ => rfl
  eqE := fun θ _ => by rw [inv_pow, inv_inv, Real.sq_sqrt (oblE_pos hR a θ).le]

theorem oblF_slope (hR : 0 < R) (a : ℝ) :
    (fun t => deriv (oblF R a) t * (√(oblE R a t))⁻¹) = fun t => (R ^ 2 + a ^ 2) ^ 2 * cos t / oblE R a t ^ 2 := by
  funext t
  have h1 := Real.sqrt_pos.2 (oblE_pos hR a t)
  have h2 := Real.sq_sqrt (oblE_pos hR a t).le
  rw [(hasDerivAt_oblF hR a t).deriv]
  generalize √(oblE R a t) = w at *
  rw [← h2]
  field_simp

/-- **The total curvature is `4π`.** -/
theorem oblate_totalCurvature (hR : 0 < R) (a : ℝ) : totalCurvature (oblE R a) (oblG R a) = 4 * π := by
  have h := congrFun (oblF_slope hR a)
  have h0 : oblE R a 0 = R ^ 2 + a ^ 2 := by simp [oblE]
  have hp : oblE R a π = R ^ 2 + a ^ 2 := by simp [oblE]
  have hT : R ^ 2 + a ^ 2 ≠ 0 := by positivity
  rw [(oblate_profile hR a).totalCurvature_eq, h 0, h π, h0, hp, cos_zero, cos_pi]
  field_simp
  ring

/-- **The Gauss curvature** between the poles: `(R² + a²)(R² − 3a² cos²θ)/(R² + a² cos²θ)³`. -/
theorem gaussK_oblate (hR : 0 < R) (a : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    gaussK (oblE R a) (oblG R a) θ = (R ^ 2 + a ^ 2) * (R ^ 2 - 3 * a ^ 2 * cos θ ^ 2) / oblE R a θ ^ 3 := by
  have hs := sin_pos_of_mem_Ioo hθ
  have hS := oblE_pos hR a θ
  have key := (oblate_profile hR a).area_eq hθ
  have h2 : HasDerivAt (fun t => (R ^ 2 + a ^ 2) ^ 2 * cos t / oblE R a t ^ 2)
      (((R ^ 2 + a ^ 2) ^ 2 * -sin θ * oblE R a θ ^ 2
        - (R ^ 2 + a ^ 2) ^ 2 * cos θ * (2 * oblE R a θ * -(2 * a ^ 2 * cos θ * sin θ))) / (oblE R a θ ^ 2) ^ 2) θ :=
    (((hasDerivAt_cos θ).const_mul ((R ^ 2 + a ^ 2) ^ 2)).div ((hasDerivAt_oblE R a θ).pow 2)
      (pow_ne_zero 2 hS.ne')).congr_deriv (by push_cast; simp)
  have e2 : √(oblE R a θ * oblG R a θ) = (R ^ 2 + a ^ 2) * sin θ := by
    have : oblE R a θ * oblG R a θ = ((R ^ 2 + a ^ 2) * sin θ) ^ 2 := by
      rw [oblG, oblF, mul_pow, div_pow, Real.sq_sqrt hS.le]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rw [oblF_slope hR a, h2.deriv, e2] at key
  apply mul_right_cancel₀ (show (R ^ 2 + a ^ 2) * sin θ ≠ 0 by positivity)
  have hE : oblE R a θ = R ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
  rw [key]
  field_simp
  rw [hE]
  ring

/-- **At the pole the curvature tends to `(R² − 3a²)/(R² + a²)²`.** -/
theorem tendsto_gaussK_oblate (hR : 0 < R) (a : ℝ) :
    Tendsto (gaussK (oblE R a) (oblG R a)) (𝓝[>] 0) (𝓝 ((R ^ 2 - 3 * a ^ 2) / (R ^ 2 + a ^ 2) ^ 2)) := by
  have hc : ContinuousAt (fun θ => (R ^ 2 + a ^ 2) * (R ^ 2 - 3 * a ^ 2 * cos θ ^ 2) / oblE R a θ ^ 3) 0 :=
    ContinuousAt.div (by fun_prop) ((hasDerivAt_oblE R a 0).continuousAt.pow 3) (pow_ne_zero 3 (oblE_pos hR a 0).ne')
  have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e : (R ^ 2 + a ^ 2) * (R ^ 2 - 3 * a ^ 2 * cos 0 ^ 2) / oblE R a 0 ^ 3 = (R ^ 2 - 3 * a ^ 2) / (R ^ 2 + a ^ 2) ^ 2 := by
    have hT : R ^ 2 + a ^ 2 ≠ 0 := by positivity
    simp only [oblE, cos_zero, one_pow, mul_one]
    field_simp
  rw [e] at h0
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  exact (gaussK_oblate hR a hθ).symm

/-- At one latitude the embedding condition is a polynomial inequality in `y = |cos θ|`. -/
theorem oblate_embeds_at (hR : 0 < R) (a : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    deriv (fun t => √(oblG R a t)) θ ^ 2 ≤ oblE R a θ ↔
      0 ≤ R ^ 4 - (2 * R ^ 2 * a ^ 2 + a ^ 4) * |cos θ| - a ^ 4 * |cos θ| ^ 2 - a ^ 4 * |cos θ| ^ 3 := by
  have hS := oblE_pos hR a θ
  have e : (fun t => √(oblG R a t)) =ᶠ[𝓝 θ] oblF R a := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    rw [oblG, Real.sqrt_sq (oblF_pos hR a ht).le]
  have hy1 : |cos θ| < 1 := by
    have h1 := sin_sq_add_cos_sq θ
    have h2 := sin_pos_of_mem_Ioo hθ
    rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]; nlinarith
  have hE : oblE R a θ = R ^ 2 + a ^ 2 * |cos θ| ^ 2 := by rw [sq_abs]; rfl
  rw [e.deriv_eq, (hasDerivAt_oblF hR a θ).deriv, div_pow, mul_pow (oblE R a θ), Real.sq_sqrt hS.le,
    div_le_iff₀ (by positivity), mul_pow, ← sq_abs (cos θ), hE]
  have hy0 := abs_nonneg (cos θ)
  generalize |cos θ| = y at *
  have s1 : ((R ^ 2 + a ^ 2) ^ 2) ^ 2 * y ^ 2
      ≤ (R ^ 2 + a ^ 2 * y ^ 2) * ((R ^ 2 + a ^ 2 * y ^ 2) ^ 2 * (R ^ 2 + a ^ 2 * y ^ 2)) ↔
      (R ^ 2 + a ^ 2) ^ 2 * y ≤ (R ^ 2 + a ^ 2 * y ^ 2) ^ 2 := by
    rw [← sq_le_sq₀ (show 0 ≤ (R ^ 2 + a ^ 2) ^ 2 * y by positivity) (show 0 ≤ (R ^ 2 + a ^ 2 * y ^ 2) ^ 2 by positivity)]
    constructor <;> intro h' <;> linarith
  rw [s1, ← sub_nonneg, show (R ^ 2 + a ^ 2 * y ^ 2) ^ 2 - (R ^ 2 + a ^ 2) ^ 2 * y
      = (1 - y) * (R ^ 4 - (2 * R ^ 2 * a ^ 2 + a ^ 4) * y - a ^ 4 * y ^ 2 - a ^ 4 * y ^ 3) by ring,
    mul_nonneg_iff_of_pos_left (by linarith)]

/-- **The embedding condition holds exactly when `3a² ≤ R²`**, that is when the curvature at the pole is nonnegative. -/
theorem oblate_embeds_iff (hR : 0 < R) (a : ℝ) : EmbedsR3 (oblE R a) (oblG R a) ↔ 3 * a ^ 2 ≤ R ^ 2 := by
  constructor
  · intro H
    have hlim : Tendsto (fun y : ℝ => R ^ 4 - (2 * R ^ 2 * a ^ 2 + a ^ 4) * y - a ^ 4 * y ^ 2 - a ^ 4 * y ^ 3)
        (𝓝[<] 1) (𝓝 (R ^ 4 - (2 * R ^ 2 * a ^ 2 + a ^ 4) * 1 - a ^ 4 * 1 ^ 2 - a ^ 4 * 1 ^ 3)) :=
      ((by fun_prop : Continuous fun y : ℝ => R ^ 4 - (2 * R ^ 2 * a ^ 2 + a ^ 4) * y - a ^ 4 * y ^ 2
        - a ^ 4 * y ^ 3).tendsto 1).mono_left nhdsWithin_le_nhds
    have h0 := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with y hy
      have hθ : arccos y ∈ Ioo 0 π :=
        ⟨arccos_pos.2 hy.2, lt_of_le_of_ne (arccos_le_pi y) fun e => by rw [arccos_eq_pi] at e; linarith [hy.1]⟩
      have := (oblate_embeds_at hR a hθ).1 (H _ hθ)
      rwa [cos_arccos (by linarith [hy.1]) hy.2.le, abs_of_pos hy.1] at this)
    have e : R ^ 4 - (2 * R ^ 2 * a ^ 2 + a ^ 4) * 1 - a ^ 4 * 1 ^ 2 - a ^ 4 * 1 ^ 3
        = (R ^ 2 + a ^ 2) * (R ^ 2 - 3 * a ^ 2) := by ring
    rw [e, mul_nonneg_iff_of_pos_left (by positivity)] at h0
    linarith
  · intro H θ hθ
    rw [oblate_embeds_at hR a hθ]
    have hy0 := abs_nonneg (cos θ)
    have hy1 := abs_cos_le_one θ
    have e : 0 ≤ (R ^ 2 + a ^ 2) * (R ^ 2 - 3 * a ^ 2) := mul_nonneg (by positivity) (by linarith)
    have b1 : (2 * R ^ 2 * a ^ 2 + a ^ 4) * |cos θ| ≤ 2 * R ^ 2 * a ^ 2 + a ^ 4 :=
      mul_le_of_le_one_right (by positivity) hy1
    have b2 : a ^ 4 * |cos θ| ^ 2 ≤ a ^ 4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1)
    have b3 : a ^ 4 * |cos θ| ^ 3 ≤ a ^ 4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1)
    nlinarith

end RH.QueensKerr
