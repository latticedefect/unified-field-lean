import Vendor.Whole.Dec23.QueensKerr.QueensKerr
import Vendor.Whole.Dec23.QueensKerr.SurfaceCurvature

/-!
# The ergosurface's total curvature from the Kerr metric

The Kerr metric in Boyer–Lindquist coordinates is a definition (`kerr`), and so is the outer ergosurface
`r_E(θ) = M + √(M² − a² cos² θ)` (`ergoR`), where `∂_t` is null (`kerr_dt_ergo`). The metric induced on it at a constant time is
`ergoE dθ² + ergoG dφ²` (`kerr_ergo_tangent`), and in closed form `2M³ r_E/(r_E − M)² dθ² + 2 sin²θ (M r_E + a² sin²θ) dφ²`
(`ergoE_eq`, `ergoG_eq`).

* **The total curvature** (`ergo_totalCurvature`): for `0 ≤ a ≤ M` the curvature of that metric, taken from its Christoffel symbols,
  integrates to `4π √(1 − (a/M)²)`, the closed form `ergoCurvature` of Pelavas, Neary and Lake (gr-qc/0012052, (19)), who had only
  a numerical demonstration; it is a boundary term (`Profile.totalCurvature_eq`). The integral converges
  (`ergo_intervalIntegrable`), at `a = M` too, where it is `0`.
* **The cone** (`ergo_cone`): the circles around the north pole close up with an angle that falls short of `2π` by `poleDeficit`.
* **The horizon** (`horizon_totalCurvature`): the same computation gives `4π` for `0 ≤ a ≤ M`.
* **On the hole of a Hecke eigenvalue** (`ergo_totalCurvature_hole`): `4π √(λ² − 4q)/λ`.

On the proof path: takes `RH.QueensKerr.ergoCurvature` and `poleDeficit`, joined there to the temperatures of `RH.KerrCFT` and to
Hecke's discriminant, from the Kerr metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology MeasureTheory

/-! ## The Kerr metric and its two surfaces -/

/-- The Kerr metric of mass `M` and spin `a` in Boyer–Lindquist coordinates, on the tangent vector `(dt, dr, dθ, dφ)` at `(r, θ)`. -/
def kerr (M a r θ dt dr dθ dφ : ℝ) : ℝ :=
  -(1 - 2 * M * r / (r ^ 2 + a ^ 2 * cos θ ^ 2)) * dt ^ 2
    - 4 * M * r * a * sin θ ^ 2 / (r ^ 2 + a ^ 2 * cos θ ^ 2) * dt * dφ
    + (r ^ 2 + a ^ 2 * cos θ ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2) * dr ^ 2
    + (r ^ 2 + a ^ 2 * cos θ ^ 2) * dθ ^ 2
    + sin θ ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * sin θ ^ 2 / (r ^ 2 + a ^ 2 * cos θ ^ 2)) * dφ ^ 2

/-- The outer ergosurface `r_E(θ) = M + √(M² − a² cos² θ)`. -/
def ergoR (M a θ : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 * cos θ ^ 2)

/-- The `dθ²` coefficient of the metric induced on the ergosurface at a constant time: the Kerr metric on `(0, r_E′, 1, 0)`.
At `a = 0` the ergosurface is the horizon, where the coordinate coefficient of `dr²` has a zero denominator; there `r_E′ = 0` and
the term is `0`. -/
def ergoE (M a θ : ℝ) : ℝ := kerr M a (ergoR M a θ) θ 0 (deriv (ergoR M a) θ) 1 0

/-- Its `dφ²` coefficient: the Kerr metric on `(0, 0, 0, 1)`. -/
def ergoG (M a θ : ℝ) : ℝ := kerr M a (ergoR M a θ) θ 0 0 0 1

/-- **The induced metric has no cross term**: on the tangent vector `(0, r_E′ u, u, v)` the Kerr metric is
`ergoE u² + ergoG v²`. -/
theorem kerr_ergo_tangent (M a θ u v : ℝ) :
    kerr M a (ergoR M a θ) θ 0 (deriv (ergoR M a) θ * u) u v = ergoE M a θ * u ^ 2 + ergoG M a θ * v ^ 2 := by
  unfold ergoE ergoG kerr; ring

variable {M a : ℝ}

theorem disc_nonneg (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) : 0 ≤ M ^ 2 - a ^ 2 * cos θ ^ 2 := by
  nlinarith [cos_sq_le_one θ, mul_nonneg (sq_nonneg a) (sub_nonneg.2 (cos_sq_le_one θ)), pow_le_pow_left₀ ha h 2]

theorem disc_pos (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 < M ^ 2 - a ^ 2 * cos θ ^ 2 := by
  have hs := sin_pos_of_mem_Ioo hθ
  have h1 := sin_sq_add_cos_sq θ
  have h2 : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha h 2
  have h3 : 0 < M ^ 2 * sin θ ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (cos θ))]

theorem ergoR_pos (hM : 0 < M) (a θ : ℝ) : 0 < ergoR M a θ := by unfold ergoR; positivity

/-- On the ergosurface `r² + a² cos² θ = 2Mr`. -/
theorem ergoR_sq (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) : ergoR M a θ ^ 2 + a ^ 2 * cos θ ^ 2 = 2 * M * ergoR M a θ := by
  have := Real.sq_sqrt (disc_nonneg ha h θ)
  unfold ergoR; linear_combination this

/-- **The ergosurface is where `∂_t` is null.** -/
theorem kerr_dt_ergo (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) : kerr M a (ergoR M a θ) θ 1 0 0 0 = 0 := by
  have hr := ergoR_pos hM a θ
  rw [kerr, ergoR_sq ha h, div_self (by positivity)]; ring

theorem deriv_ergoR (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    deriv (ergoR M a) θ = a ^ 2 * cos θ * sin θ / √(M ^ 2 - a ^ 2 * cos θ ^ 2) := by
  have hd := disc_pos hM ha h hθ
  have h1 : HasDerivAt (fun t => M ^ 2 - a ^ 2 * cos t ^ 2) (2 * (a ^ 2 * cos θ * sin θ)) θ :=
    ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_sub (M ^ 2)).congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (ergoR M a) (2 * (a ^ 2 * cos θ * sin θ) / (2 * √(M ^ 2 - a ^ 2 * cos θ ^ 2))) θ :=
    (h1.sqrt hd.ne').const_add M
  rw [h2.deriv, mul_div_mul_left _ _ two_ne_zero]

/-- **The `dθ²` coefficient in closed form** between the poles: `2M³ r_E/(r_E − M)²`. -/
theorem ergoE_eq (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ergoE M a θ = 2 * M ^ 3 * ergoR M a θ / √(M ^ 2 - a ^ 2 * cos θ ^ 2) ^ 2 := by
  have hd := disc_pos hM ha h hθ
  have hs := sin_pos_of_mem_Ioo hθ
  have hr := ergoR_pos hM a θ
  have hw := Real.sqrt_pos.2 hd
  have hw2 := Real.sq_sqrt hd.le
  have e1 := ergoR_sq ha h θ
  have e2 : ergoR M a θ ^ 2 - 2 * M * ergoR M a θ + a ^ 2 = a ^ 2 * sin θ ^ 2 := by
    linear_combination e1 - a ^ 2 * sin_sq_add_cos_sq θ
  rw [ergoE, kerr, e1, e2, deriv_ergoR hM ha h hθ]
  rcases ha.eq_or_lt with rfl | ha0
  · have : √(M ^ 2 - 0 ^ 2 * cos θ ^ 2) ^ 2 = M ^ 2 := by rw [hw2]; ring
    rw [this]; field_simp; ring
  · generalize √(M ^ 2 - a ^ 2 * cos θ ^ 2) = w at *
    field_simp
    linear_combination (4 * M * ergoR M a θ) * hw2

/-- **The `dφ²` coefficient in closed form**: `2 sin²θ (M r_E + a² sin²θ)`. -/
theorem ergoG_eq (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) :
    ergoG M a θ = sin θ ^ 2 * (2 * M * ergoR M a θ + 2 * a ^ 2 * sin θ ^ 2) := by
  have hr := ergoR_pos hM a θ
  have e1 := ergoR_sq ha h θ
  have e2 : 2 * M * ergoR M a θ * a ^ 2 * sin θ ^ 2 / (2 * M * ergoR M a θ) = a ^ 2 * sin θ ^ 2 := by field_simp
  rw [ergoG, kerr, e1, e2]
  linear_combination sin θ ^ 2 * (e1 - a ^ 2 * sin_sq_add_cos_sq θ)

/-! ## The total curvature -/

/-- The radius of the circle of latitude, continued past the poles through a root `w` of `M² − a² cos²θ`. -/
def radiusF (M a : ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℝ := sin θ * √(2 * M * (M + w θ) + 2 * a ^ 2 * sin θ ^ 2)

/-- The reciprocal root of the `dθ²` coefficient, continued the same way. -/
def recipP (M : ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℝ := w θ / (M * √(2 * M * (M + w θ)))

theorem profile_of_root (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (h0 : ∀ θ ∈ Icc 0 π, 0 ≤ w θ) (h1 : ∀ θ ∈ Ioo 0 π, √(M ^ 2 - a ^ 2 * cos θ ^ 2) = w θ) :
    Profile (ergoE M a) (ergoG M a) (radiusF M a w) (recipP M w) {θ | 0 < M + w θ} where
  isOpen := isOpen_lt continuous_const (continuous_const.add hw.continuous)
  sub := fun θ hθ => by have := h0 θ hθ; show 0 < M + w θ; linarith
  smoothF := by
    refine contDiff_sin.contDiffOn.mul (ContDiffOn.sqrt ?_ fun θ hθ => ?_)
    · exact ((contDiff_const.mul (contDiff_const.add hw)).add (contDiff_const.mul (contDiff_sin.pow 2))).contDiffOn
    · have : 0 < M + w θ := hθ
      positivity
  smoothP := by
    have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
    refine hw1.contDiffOn.div (contDiffOn_const.mul (ContDiffOn.sqrt ?_ fun θ hθ => ?_)) fun θ hθ => ?_
    · exact (contDiff_const.mul (contDiff_const.add hw1)).contDiffOn
    · have : 0 < M + w θ := hθ
      positivity
    · have : 0 < M + w θ := hθ
      positivity
  posF := fun θ hθ => by
    have hs := sin_pos_of_mem_Ioo hθ
    have := h0 θ (Ioo_subset_Icc_self hθ)
    unfold radiusF; positivity
  posP := fun θ hθ => by
    have : 0 < w θ := by rw [← h1 θ hθ]; exact Real.sqrt_pos.2 (disc_pos hM ha h hθ)
    unfold recipP; positivity
  eqG := fun θ hθ => by
    have := h0 θ (Ioo_subset_Icc_self hθ)
    rw [ergoG_eq hM ha h, radiusF, mul_pow, Real.sq_sqrt (by positivity), ergoR, h1 θ hθ]
  eqE := fun θ hθ => by
    have hp : 0 < w θ := by rw [← h1 θ hθ]; exact Real.sqrt_pos.2 (disc_pos hM ha h hθ)
    rw [ergoE_eq hM ha h hθ, ergoR, h1 θ hθ, recipP, div_pow, mul_pow,
      Real.sq_sqrt (show 0 ≤ 2 * M * (M + w θ) by positivity)]
    field_simp

/-- The slope of `radiusF` at a pole times `recipP`. -/
theorem slope_at (hM : 0 < M) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {θ : ℝ} (hs : sin θ = 0) (hθ : 0 ≤ w θ) :
    deriv (radiusF M a w) θ * recipP M w θ = cos θ * (w θ / M) := by
  have hd : DifferentiableAt ℝ (fun t => √(2 * M * (M + w t) + 2 * a ^ 2 * sin t ^ 2)) θ := by
    refine DifferentiableAt.sqrt ?_ ?_
    · exact ((((hw.differentiable (by norm_num)) θ).const_add M).const_mul (2 * M)).add
        (((differentiable_sin θ).pow 2).const_mul _)
    · rw [hs]; positivity
  have h1 : HasDerivAt (radiusF M a w) (cos θ * √(2 * M * (M + w θ) + 2 * a ^ 2 * sin θ ^ 2)
      + sin θ * deriv (fun t => √(2 * M * (M + w t) + 2 * a ^ 2 * sin t ^ 2)) θ) θ := (hasDerivAt_sin θ).mul hd.hasDerivAt
  have h2 : 0 < √(2 * M * (M + w θ)) := by positivity
  rw [h1.deriv, hs, recipP]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_mul]
  field_simp

/-- A smooth root `w` of `M² − a² cos²θ`: the square root itself below extremality, `M sin θ` at it. -/
theorem exists_root (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) : ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ (∀ θ ∈ Icc 0 π, 0 ≤ w θ) ∧
    (∀ θ ∈ Ioo 0 π, √(M ^ 2 - a ^ 2 * cos θ ^ 2) = w θ) ∧ w 0 = √(M ^ 2 - a ^ 2) ∧ w π = √(M ^ 2 - a ^ 2) := by
  rcases h.eq_or_lt with rfl | hlt
  · refine ⟨fun θ => a * sin θ, contDiff_const.mul contDiff_sin, fun θ hθ => mul_nonneg ha (sin_nonneg_of_mem_Icc hθ),
      fun θ hθ => ?_, by simp, by simp⟩
    rw [show a ^ 2 - a ^ 2 * cos θ ^ 2 = (a * sin θ) ^ 2 by linear_combination -a ^ 2 * sin_sq_add_cos_sq θ,
      Real.sqrt_sq (mul_nonneg ha (sin_nonneg_of_mem_Icc (Ioo_subset_Icc_self hθ)))]
  · refine ⟨fun θ => √(M ^ 2 - a ^ 2 * cos θ ^ 2), ?_, fun _ _ => Real.sqrt_nonneg _, fun _ _ => rfl, by simp, by simp⟩
    refine ContDiff.sqrt (contDiff_const.sub (contDiff_const.mul (contDiff_cos.pow 2))) fun θ => ?_
    have h1 : a ^ 2 < M ^ 2 := pow_lt_pow_left₀ hlt ha two_ne_zero
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 (cos_sq_le_one θ))]

/-- **The total curvature of the ergosurface**, for every spin `0 ≤ a ≤ M`: the curvature of the metric that Kerr induces on it at a
constant time integrates to `4π √(1 − (a/M)²)`. -/
theorem ergo_totalCurvature (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    totalCurvature (ergoE M a) (ergoG M a) = ergoCurvature M a := by
  obtain ⟨w, hw, h0, h1, hw0, hwπ⟩ := exists_root hM ha h
  rw [(profile_of_root hM ha h hw h0 h1).totalCurvature_eq, slope_at hM hw sin_zero (h0 0 ⟨le_rfl, pi_pos.le⟩),
    slope_at hM hw sin_pi (h0 π ⟨pi_pos.le, le_rfl⟩), hw0, hwπ, cos_zero, cos_pi, ergoCurvature, sqrt_one_sub_sq hM,
    RH.KerrComplexTime.D]
  ring

/-- **That integral converges** up to both poles, at the extremal spin too. -/
theorem ergo_intervalIntegrable (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    IntervalIntegrable (fun θ => gaussK (ergoE M a) (ergoG M a) θ * √(ergoE M a θ * ergoG M a θ)) volume 0 π := by
  obtain ⟨w, hw, h0, h1, -, -⟩ := exists_root hM ha h
  exact (profile_of_root hM ha h hw h0 h1).intervalIntegrable_gaussK

/-- **The cone at the north pole**: with `ρ` the distance along a meridian, the circles of radius `√ergoG` close up around the pole with
the angle `2π d√ergoG/dρ`, and `2π` less that angle tends to `poleDeficit`. -/
theorem ergo_cone (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    Tendsto (fun θ => 2 * π - 2 * π * (deriv (fun t => √(ergoG M a t)) θ / √(ergoE M a θ))) (𝓝[>] 0) (𝓝 (poleDeficit M a)) := by
  obtain ⟨w, hw, h0, h1, hw0, -⟩ := exists_root hM ha h
  have h2 := (profile_of_root hM ha h hw h0 h1).tendsto_slope_zero
  rw [slope_at hM hw sin_zero (h0 0 ⟨le_rfl, pi_pos.le⟩), hw0, cos_zero, one_mul] at h2
  have e : poleDeficit M a = 2 * π - 2 * π * (√(M ^ 2 - a ^ 2) / M) := by
    rw [poleDeficit, sqrt_one_sub_sq hM, RH.KerrComplexTime.D]; ring
  rw [e]
  exact (h2.const_mul (2 * π)).const_sub (2 * π)

/-- **On the hole of a Hecke eigenvalue** `λ ≥ 2√q`: `4π √(λ² − 4q)/λ`, the root of Hecke's discriminant. -/
theorem ergo_totalCurvature_hole {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) :
    totalCurvature (ergoE (lam / 4) (√q / 2)) (ergoG (lam / 4) (√q / 2)) = 4 * π * (√(lam ^ 2 - 4 * q) / lam) := by
  rw [ergo_totalCurvature (by linarith) (by positivity) ?_, ergoCurvature_hole hq hl]
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, Real.sq_sqrt hq.le]
  linarith

/-! ## The horizon -/

/-- The metric induced on the outer horizon `r = r₊` at a constant time: the `dθ²` coefficient. -/
def horE (M a θ : ℝ) : ℝ := kerr M a (RH.KerrComplexTime.rp M a) θ 0 0 1 0

/-- Its `dφ²` coefficient. -/
def horG (M a θ : ℝ) : ℝ := kerr M a (RH.KerrComplexTime.rp M a) θ 0 0 0 1

/-- The `dθ²` coefficient is `r₊² + a² cos² θ`. -/
theorem horE_eq (M a θ : ℝ) : horE M a θ = RH.KerrComplexTime.rp M a ^ 2 + a ^ 2 * cos θ ^ 2 := by
  unfold horE kerr; ring

/-- The horizon's outer radius is positive. -/
theorem rp_pos (hM : 0 < M) (a : ℝ) : 0 < RH.KerrComplexTime.rp M a := by
  rw [RH.KerrComplexTime.rp, RH.KerrComplexTime.D]; positivity

/-- The `dφ²` coefficient is the square of `2M r₊ sin θ/√(r₊² + a² cos² θ)`. -/
theorem horG_eq (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) :
    horG M a θ =
      (sin θ * (2 * M * RH.KerrComplexTime.rp M a / √(RH.KerrComplexTime.rp M a ^ 2 + a ^ 2 * cos θ ^ 2))) ^ 2 := by
  have hr := rp_pos hM a
  have e0 := RH.KerrComplexTime.rp_sq_add h ha
  generalize hR : RH.KerrComplexTime.rp M a = R at *
  have hS : 0 < R ^ 2 + a ^ 2 * cos θ ^ 2 := by positivity
  have := hS.ne'
  rw [mul_pow, div_pow, Real.sq_sqrt hS.le, horG, kerr, hR]
  field_simp
  linear_combination sin θ ^ 2 * ((R ^ 2 + a ^ 2 + 2 * M * R - a ^ 2 * sin θ ^ 2) * e0
    + a ^ 2 * (R ^ 2 + a ^ 2) * sin_sq_add_cos_sq θ)

/-- **The horizon's total curvature is `4π`** for every spin `0 ≤ a ≤ M`. -/
theorem horizon_totalCurvature (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) : totalCurvature (horE M a) (horG M a) = 4 * π := by
  set R := RH.KerrComplexTime.rp M a with hR
  have hr : 0 < R := rp_pos hM a
  have e0 : R ^ 2 + a ^ 2 = 2 * M * R := RH.KerrComplexTime.rp_sq_add h ha
  have hS : ∀ θ, 0 < R ^ 2 + a ^ 2 * cos θ ^ 2 := fun θ => by positivity
  have eE : ∀ θ, horE M a θ = R ^ 2 + a ^ 2 * cos θ ^ 2 := horE_eq M a
  have eG : ∀ θ, horG M a θ = (sin θ * (2 * M * R / √(R ^ 2 + a ^ 2 * cos θ ^ 2))) ^ 2 := horG_eq hM ha h
  have sm : ContDiff ℝ 2 fun θ => √(R ^ 2 + a ^ 2 * cos θ ^ 2) :=
    ContDiff.sqrt (contDiff_const.add (contDiff_const.mul (contDiff_cos.pow 2))) fun θ => (hS θ).ne'
  have sq : ∀ θ, 0 < √(R ^ 2 + a ^ 2 * cos θ ^ 2) := fun θ => Real.sqrt_pos.2 (hS θ)
  have prof : Profile (horE M a) (horG M a) (fun θ => sin θ * (2 * M * R / √(R ^ 2 + a ^ 2 * cos θ ^ 2)))
      (fun θ => (√(R ^ 2 + a ^ 2 * cos θ ^ 2))⁻¹) univ :=
    { isOpen := isOpen_univ
      sub := subset_univ _
      smoothF := (contDiff_sin.mul (contDiff_const.div sm fun θ => (sq θ).ne')).contDiffOn
      smoothP := ((sm.of_le (by norm_num)).inv fun θ => (sq θ).ne').contDiffOn
      posF := fun θ hθ => by have := sin_pos_of_mem_Ioo hθ; have := sq θ; positivity
      posP := fun θ _ => inv_pos.2 (sq θ)
      eqG := fun θ _ => eG θ
      eqE := fun θ _ => by rw [eE, inv_pow, inv_inv, Real.sq_sqrt (hS θ).le] }
  have sl : ∀ θ, sin θ = 0 → deriv (fun t => sin t * (2 * M * R / √(R ^ 2 + a ^ 2 * cos t ^ 2))) θ
      * (√(R ^ 2 + a ^ 2 * cos θ ^ 2))⁻¹ = cos θ := fun θ hs => by
    have hd : DifferentiableAt ℝ (fun t => 2 * M * R / √(R ^ 2 + a ^ 2 * cos t ^ 2)) θ :=
      ((contDiff_const.div sm fun θ => (sq θ).ne').differentiable (by norm_num)) θ
    have h1 : HasDerivAt (fun t => sin t * (2 * M * R / √(R ^ 2 + a ^ 2 * cos t ^ 2)))
        (cos θ * (2 * M * R / √(R ^ 2 + a ^ 2 * cos θ ^ 2)) + sin θ * deriv (fun t => 2 * M * R / √(R ^ 2 + a ^ 2 * cos t ^ 2)) θ)
        θ := (hasDerivAt_sin θ).mul hd.hasDerivAt
    have hc : cos θ ^ 2 = 1 := by have := sin_sq_add_cos_sq θ; rw [hs] at this; linarith
    have h2 : √(R ^ 2 + a ^ 2 * cos θ ^ 2) ^ 2 = 2 * M * R := by rw [Real.sq_sqrt (hS θ).le, hc, mul_one, e0]
    have h3 := (sq θ).ne'
    rw [h1.deriv, hs, zero_mul, add_zero, ← h2]
    field_simp
  rw [prof.totalCurvature_eq, sl 0 sin_zero, sl π sin_pi, cos_zero, cos_pi]
  ring

end RH.QueensKerr
