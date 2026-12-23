import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The total curvature of a surface of revolution is a boundary term

For a metric `E(θ) dθ² + G(θ) dφ²`, `0 < θ < π`, `φ` of period `2π`, the Gauss curvature is written with the Christoffel symbols of
its Levi-Civita connection (`gaussK`), and the total curvature is its integral against the area `√(EG) dθ dφ`
(`totalCurvature`).

* `gaussK_mul_area`: with `G = F²` and `E = P⁻²`, `K √(EG) = −(F′ P)′`, an exact derivative.
* `totalCurvature_eq`: so if `F` and `P` extend smoothly past both poles, the total curvature is
  `2π (F′P(0) − F′P(π))`, and `intervalIntegrable_gaussK` says that the integral converges.
* `Profile.tendsto_gaussK_cusp`: the curvature at a pole where the slope `F′P` vanishes.
* `gaussK_sphere`: the round sphere of radius `R` has `K = 1/R²`.

On the proof path: the tool by which `ErgoMetric.lean` takes the ergosurface's total curvature from the Kerr metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology MeasureTheory

/-- The Christoffel symbol `Γ^θ_φφ = −G′/(2E)` of `E dθ² + G dφ²`. -/
def christoffel (E G : ℝ → ℝ) (θ : ℝ) : ℝ := -deriv G θ / (2 * E θ)

/-- The Gauss curvature of `E dθ² + G dφ²`: `R^θ_φθφ / G` with
`R^θ_φθφ = ∂_θ Γ^θ_φφ + Γ^θ_θθ Γ^θ_φφ − Γ^θ_φφ Γ^φ_θφ`, `Γ^θ_θθ = E′/(2E)`, `Γ^φ_θφ = G′/(2G)`. -/
def gaussK (E G : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (deriv (christoffel E G) θ + deriv E θ / (2 * E θ) * christoffel E G θ
    - christoffel E G θ * (deriv G θ / (2 * G θ))) / G θ

/-- The total curvature `∫₀^{2π} ∫₀^π K √(EG) dθ dφ`. -/
def totalCurvature (E G : ℝ → ℝ) : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, gaussK E G θ * √(E θ * G θ)

/-- **The curvature times the area is an exact derivative**: with `G = F²` and `E = P⁻²` near `θ`, `F, P > 0`,
`K √(EG) = −(F′ P)′`. -/
theorem gaussK_mul_area {E G F P : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hP : ContDiffOn ℝ 1 P U)
    (hG : ∀ t ∈ U, G t = F t ^ 2) (hE : ∀ t ∈ U, E t = (P t ^ 2)⁻¹) {θ : ℝ} (hθ : θ ∈ U)
    (hF0 : 0 < F θ) (hP0 : 0 < P θ) :
    gaussK E G θ * √(E θ * G θ) = -deriv (fun t => deriv F t * P t) θ := by
  have hUn : ∀ {t}, t ∈ U → U ∈ 𝓝 t := fun ht => hU.mem_nhds ht
  have dF : ∀ t ∈ U, HasDerivAt F (deriv F t) t := fun t ht =>
    ((hF.differentiableOn (by norm_num)).differentiableAt (hUn ht)).hasDerivAt
  have dP : ∀ t ∈ U, HasDerivAt P (deriv P t) t := fun t ht =>
    ((hP.differentiableOn (by norm_num)).differentiableAt (hUn ht)).hasDerivAt
  have hF' : ContDiffOn ℝ 1 (deriv F) U := hF.deriv_of_isOpen hU (by norm_num)
  have dF' : HasDerivAt (deriv F) (deriv (deriv F) θ) θ :=
    ((hF'.differentiableOn (by norm_num)).differentiableAt (hUn hθ)).hasDerivAt
  have dG : ∀ t ∈ U, deriv G t = 2 * F t * deriv F t := fun t ht => by
    have h1 : G =ᶠ[𝓝 t] fun s => F s ^ 2 := Filter.eventuallyEq_of_mem (hUn ht) hG
    have h2 : HasDerivAt (fun s => F s ^ 2) (2 * F t * deriv F t) t :=
      ((dF t ht).pow 2).congr_deriv (by push_cast; ring)
    rw [h1.deriv_eq, h2.deriv]
  have dE : deriv E θ = -(2 * P θ * deriv P θ) / (P θ ^ 2) ^ 2 := by
    have h1 : E =ᶠ[𝓝 θ] fun s => (P s ^ 2)⁻¹ := Filter.eventuallyEq_of_mem (hUn hθ) hE
    have h2 : HasDerivAt (fun s => (P s ^ 2)⁻¹) (-(2 * P θ * deriv P θ) / (P θ ^ 2) ^ 2) θ :=
      (HasDerivAt.inv ((dP θ hθ).pow 2) (pow_pos hP0 2).ne').congr_deriv (by push_cast; simp)
    rw [h1.deriv_eq, h2.deriv]
  have hc : ∀ t ∈ U, christoffel E G t = -(F t * deriv F t * P t ^ 2) := fun t ht => by
    rw [christoffel, dG t ht, hE t ht, div_eq_mul_inv, mul_inv, inv_inv]; ring
  have dc : deriv (christoffel E G) θ = -((deriv F θ * deriv F θ + F θ * deriv (deriv F) θ) * P θ ^ 2
      + F θ * deriv F θ * (2 * P θ * deriv P θ)) := by
    have h1 : christoffel E G =ᶠ[𝓝 θ] fun t => -(F t * deriv F t * P t ^ 2) := Filter.eventuallyEq_of_mem (hUn hθ) hc
    have h2 : HasDerivAt (fun t => -(F t * deriv F t * P t ^ 2)) (-((deriv F θ * deriv F θ + F θ * deriv (deriv F) θ) * P θ ^ 2
        + F θ * deriv F θ * (2 * P θ * deriv P θ))) θ :=
      ((((dF θ hθ).mul dF').mul ((dP θ hθ).pow 2)).neg).congr_deriv (by push_cast; simp)
    rw [h1.deriv_eq, h2.deriv]
  have hs : √(E θ * G θ) = F θ / P θ := by
    rw [hE θ hθ, hG θ hθ, show (P θ ^ 2)⁻¹ * F θ ^ 2 = (F θ / P θ) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  have hd : deriv (fun t => deriv F t * P t) θ = deriv (deriv F) θ * P θ + deriv F θ * deriv P θ := (dF'.mul (dP θ hθ)).deriv
  rw [hs, gaussK, dc, dE, hc θ hθ, dG θ hθ, hG θ hθ, hE θ hθ, hd]
  field_simp
  ring

variable {E G F P : ℝ → ℝ} {U : Set ℝ}

/-- The hypotheses under which the curvature integrates to a boundary term: on `(0, π)` the metric is `P⁻² dθ² + F² dφ²` with
`F, P > 0`, and `F`, `P` are smooth on an open set that contains both poles. -/
structure Profile (E G F P : ℝ → ℝ) (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  sub : Icc 0 π ⊆ U
  smoothF : ContDiffOn ℝ 2 F U
  smoothP : ContDiffOn ℝ 1 P U
  posF : ∀ t ∈ Ioo 0 π, 0 < F t
  posP : ∀ t ∈ Ioo 0 π, 0 < P t
  eqG : ∀ t ∈ Ioo 0 π, G t = F t ^ 2
  eqE : ∀ t ∈ Ioo 0 π, E t = (P t ^ 2)⁻¹

namespace Profile

theorem smooth_slope (h : Profile E G F P U) : ContDiffOn ℝ 1 (fun t => deriv F t * P t) U :=
  (h.smoothF.deriv_of_isOpen h.isOpen (by norm_num)).mul h.smoothP

theorem area_eq (h : Profile E G F P U) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    gaussK E G θ * √(E θ * G θ) = -deriv (fun t => deriv F t * P t) θ := by
  have hs : Ioo 0 π ⊆ U := Ioo_subset_Icc_self.trans h.sub
  exact gaussK_mul_area isOpen_Ioo (h.smoothF.mono hs) (h.smoothP.mono hs) h.eqG h.eqE hθ (h.posF θ hθ) (h.posP θ hθ)

theorem continuousOn_deriv (h : Profile E G F P U) :
    ContinuousOn (fun θ => -deriv (fun t => deriv F t * P t) θ) (Icc 0 π) :=
  ((h.smooth_slope.continuousOn_deriv_of_isOpen h.isOpen le_rfl).mono h.sub).neg

/-- **The curvature is integrable up to both poles.** -/
theorem intervalIntegrable_gaussK (h : Profile E G F P U) :
    IntervalIntegrable (fun θ => gaussK E G θ * √(E θ * G θ)) volume 0 π := by
  have h1 : IntervalIntegrable (fun θ => -deriv (fun t => deriv F t * P t) θ) volume 0 π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le pi_pos.le]; exact h.continuousOn_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le] at h1 ⊢
  exact h1.congr_fun (fun θ hθ => (h.area_eq hθ).symm) measurableSet_Ioo

/-- **The total curvature is a boundary term**: `2π (F′P(0) − F′P(π))`. -/
theorem totalCurvature_eq (h : Profile E G F P U) :
    totalCurvature E G = 2 * π * (deriv F 0 * P 0 - deriv F π * P π) := by
  have h1 : ∫ θ in (0 : ℝ)..π, gaussK E G θ * √(E θ * G θ) = ∫ θ in (0 : ℝ)..π, -deriv (fun t => deriv F t * P t) θ := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ => h.area_eq hθ
  have h2 : ∫ θ in (0 : ℝ)..π, -deriv (fun t => deriv F t * P t) θ = -(deriv F π * P π) - -(deriv F 0 * P 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(deriv F t * P t)) (fun θ hθ => ?_) ?_
    · rw [uIcc_of_le pi_pos.le] at hθ
      exact ((h.smooth_slope.differentiableOn (by norm_num)).differentiableAt
        (h.isOpen.mem_nhds (h.sub hθ))).hasDerivAt.neg
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le pi_pos.le]; exact h.continuousOn_deriv
  rw [totalCurvature, h1, h2, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **The slope at the north pole**: the rate `d√G/dρ` of the circles' radius against the distance `ρ` from the pole tends to
`F′P(0)`, so the circles close up with angle `2π F′P(0)`. -/
theorem tendsto_slope_zero (h : Profile E G F P U) :
    Tendsto (fun θ => deriv (fun t => √(G t)) θ / √(E θ)) (𝓝[>] 0) (𝓝 (deriv F 0 * P 0)) := by
  have h0 : (0 : ℝ) ∈ U := h.sub ⟨le_rfl, pi_pos.le⟩
  have h1 : Tendsto (fun t => deriv F t * P t) (𝓝[>] 0) (𝓝 (deriv F 0 * P 0)) :=
    ((h.smooth_slope.continuousOn.continuousAt (h.isOpen.mem_nhds h0)).tendsto).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  have e : (fun t => √(G t)) =ᶠ[𝓝 θ] F := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    rw [h.eqG t ht, Real.sqrt_sq (h.posF t ht).le]
  have hp := h.posP θ hθ
  rw [e.deriv_eq, h.eqE θ hθ, Real.sqrt_inv, Real.sqrt_sq hp.le, div_inv_eq_mul]

/-- **The curvature at a cusp**: if `P = E^(−1/2)` vanishes at the pole together with `F`, the curvature tends to `−P′(0)²`. -/
theorem tendsto_gaussK_cusp (h : Profile E G F P U) (hF0 : F 0 = 0) (hP0 : P 0 = 0) (hF1 : deriv F 0 ≠ 0) :
    Tendsto (gaussK E G) (𝓝[>] 0) (𝓝 (-(deriv P 0) ^ 2)) := by
  have h0 : (0 : ℝ) ∈ U := h.sub ⟨le_rfl, pi_pos.le⟩
  have hU := h.isOpen.mem_nhds h0
  have dF := ((h.smoothF.differentiableOn (by norm_num)).differentiableAt hU).hasDerivAt
  have dP := ((h.smoothP.differentiableOn (by norm_num)).differentiableAt hU).hasDerivAt
  have dF' := (((h.smoothF.deriv_of_isOpen h.isOpen (m := 1) (by norm_num)).differentiableOn (by norm_num)).differentiableAt
    hU).hasDerivAt
  have c1 : Tendsto (deriv fun t => deriv F t * P t) (𝓝[>] 0) (𝓝 (deriv F 0 * deriv P 0)) := by
    have e : deriv (fun t => deriv F t * P t) 0 = deriv F 0 * deriv P 0 := (dF'.mul dP).deriv.trans (by rw [hP0]; ring)
    rw [← e]
    exact ((h.smooth_slope.continuousOn_deriv_of_isOpen h.isOpen le_rfl).continuousAt hU).tendsto.mono_left nhdsWithin_le_nhds
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun x hx => ne_of_gt hx
  have c2 := ((dP.tendsto_slope.mono_left hle).div (dF.tendsto_slope.mono_left hle) hF1)
  have c3 := (c1.mul c2).neg
  have e2 : -(deriv F 0 * deriv P 0 * (deriv P 0 / deriv F 0)) = -(deriv P 0) ^ 2 := by field_simp
  rw [e2] at c3
  refine c3.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  have hf := h.posF θ hθ
  have hp := h.posP θ hθ
  have hθ0 := hθ.1
  have key := h.area_eq hθ
  have hs : √(E θ * G θ) = F θ / P θ := by
    rw [h.eqE θ hθ, h.eqG θ hθ, show (P θ ^ 2)⁻¹ * F θ ^ 2 = (F θ / P θ) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  rw [hs] at key
  have hq : gaussK E G θ = -deriv (fun t => deriv F t * P t) θ * (P θ / F θ) := by
    rw [← key]; field_simp
  rw [hq]
  simp only [Pi.div_apply, slope_def_field, hF0, hP0, sub_zero]
  field_simp

end Profile

/-- The round sphere of radius `R` has Gauss curvature `1/R²`. -/
theorem gaussK_sphere {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Ioo 0 π) :
    gaussK (fun _ => R ^ 2) (fun t => (R * Real.sin t) ^ 2) θ = 1 / R ^ 2 := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have h := gaussK_mul_area (E := fun _ => R ^ 2) (G := fun t => (R * Real.sin t) ^ 2) (F := fun t => R * Real.sin t)
    (P := fun _ => R⁻¹) (U := univ) isOpen_univ ((contDiff_const.mul Real.contDiff_sin).contDiffOn) contDiff_const.contDiffOn
    (fun _ _ => rfl) (fun _ _ => by simp) (mem_univ θ) (by positivity) (by positivity)
  have d1 : deriv (fun t => R * Real.sin t) = fun t => R * Real.cos t := by
    funext t; exact ((Real.hasDerivAt_sin t).const_mul R).deriv
  have d2 : deriv (fun t => R * Real.cos t * R⁻¹) θ = -Real.sin θ := by
    rw [(((Real.hasDerivAt_cos θ).const_mul R).mul_const R⁻¹).deriv]; field_simp
  rw [d1, d2, show R ^ 2 * (R * Real.sin θ) ^ 2 = (R ^ 2 * Real.sin θ) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
  field_simp at h ⊢
  linarith

end RH.QueensKerr
