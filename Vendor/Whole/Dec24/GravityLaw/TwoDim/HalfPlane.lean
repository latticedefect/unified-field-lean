import Vendor.Whole.Dec24.GravityLaw.TwoDim.Conformal

/-!
# The half-plane metric is an Einstein metric, and it is the target of the Gowdy wave map

* `halfPlane κ`: the metric `(dx² + dy²)/(κ y²)` as a `MetricField 2`, with the conformal factor
  `LadderGap.halfPlaneFactor κ`; `christoffel_halfPlane` gives its Christoffel symbols.
* `isEinstein_halfPlane`: `Ric = −κ g` on `{y > 0}`.
* `pullback_toHP`: its pullback under `LadderGap.toHalfPlane κ` is OpenAI's warped metric `ds² + e^{2√κ s} dv²`, which is
  Einstein on all of `ℝ²` with the same constant (`isEinstein_warped`).
* `pullback_gowdyMap`, `isEinstein_gowdyTarget`: `dP² + e^{2P} dQ²` is the pullback of `(dx² + dy²)/y²` under
  `(P, Q) ↦ (Q, e^{−P})`, a bijection onto the half-plane, and `Ric = −g`.

On the proof path: the space the billiard moves on and the space the Gowdy wave map goes to are one Einstein metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open Filter Topology LadderGap
open OAI.SmoothLocal.Geometry (gaussianCurvature warpedMetric warpedMetric_smoothPositiveOn)
open scoped Matrix ContDiff

/-! ## 1. The half-plane metric -/

/-- The metric `(dx² + dy²)/(κ y²)`. -/
def halfPlane (κ : ℝ) : MetricField 2 := conformal (onCoord (halfPlaneFactor κ))

/-- The open upper half-plane `{y > 0}`. -/
def upperHalf : Set (Coord 2) := {p | 0 < p 1}

theorem upperHalf_nonempty : upperHalf.Nonempty := ⟨![0, 1], by simp [upperHalf]⟩

theorem isOpen_upperHalf : IsOpen upperHalf := isOpen_lt continuous_const (continuous_apply 1)

theorem halfPlane_apply (κ : ℝ) (p : Coord 2) (i j : Fin 2) :
    halfPlane κ p i j = if i = j then 1 / (κ * p 1 ^ 2) else 0 := conformal_apply _ _ _ _

theorem onCoord_factor (κ : ℝ) (p : Coord 2) : onCoord (halfPlaneFactor κ) p = 1 / (κ * p 1 ^ 2) := rfl

theorem onCoord_factor_ne {κ : ℝ} (hκ : κ ≠ 0) {p : Coord 2} (hp : p 1 ≠ 0) :
    onCoord (halfPlaneFactor κ) p ≠ 0 := by
  rw [onCoord_factor]; positivity

theorem contDiffAt_factor {κ : ℝ} (hκ : κ ≠ 0) {p : Coord 2} (hp : p 1 ≠ 0) :
    ContDiffAt ℝ 2 (onCoord (halfPlaneFactor κ)) p := by
  have h1 : ContDiffAt ℝ 2 (fun q : Coord 2 => κ * q 1 ^ 2) p :=
    contDiffAt_const.mul ((contDiffAt_apply ℝ ℝ 1 p).pow 2)
  exact contDiffAt_const.div h1 (mul_ne_zero hκ (pow_ne_zero 2 hp))

/-- The half-plane metric is regular at every point off the boundary. -/
theorem regularAt_halfPlane {κ : ℝ} (hκ : κ ≠ 0) {p : Coord 2} (hp : p 1 ≠ 0) : RegularAt (halfPlane κ) p :=
  regularAt_conformal (contDiffAt_factor hκ hp) (onCoord_factor_ne hκ hp)

/-- The half-plane metric is positive definite on `{y > 0}`. -/
theorem posDef_halfPlane {κ : ℝ} (hκ : 0 < κ) {p : Coord 2} (hp : p ∈ upperHalf) : (halfPlane κ p).PosDef := by
  have h : 0 < p 1 := hp
  refine Matrix.PosDef.diagonal fun _ => ?_
  rw [onCoord_factor]; positivity

theorem coordPartial_factor {κ : ℝ} (hκ : κ ≠ 0) {p : Coord 2} (hp : p 1 ≠ 0) (i : Fin 2) :
    coordPartial i (onCoord (halfPlaneFactor κ)) p = if i = 1 then -2 / (κ * p 1 ^ 3) else 0 := by
  have h1 : HasFDerivAt (fun q : Coord 2 => q 1) (ContinuousLinearMap.proj 1 : Coord 2 →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 1 p
  have h2 : HasDerivAt (fun y : ℝ => 1 / (κ * y ^ 2)) (-2 / (κ * p 1 ^ 3)) (p 1) := by
    have h3 : HasDerivAt (fun y : ℝ => κ * y ^ 2) (κ * (2 * p 1)) (p 1) := by
      simpa using (hasDerivAt_pow 2 (p 1)).const_mul κ
    have h4 := (hasDerivAt_const (p 1) (1 : ℝ)).div h3 (mul_ne_zero hκ (pow_ne_zero 2 hp))
    refine h4.congr_deriv ?_
    field_simp
    ring
  have h5 := h2.comp_hasFDerivAt p h1
  have e : coordPartial i (onCoord (halfPlaneFactor κ)) p =
      ((-2 / (κ * p 1 ^ 3)) • (ContinuousLinearMap.proj 1 : Coord 2 →L[ℝ] ℝ)) (Pi.single i 1) :=
    congrArg (fun L : Coord 2 →L[ℝ] ℝ => L (Pi.single i 1)) h5.fderiv
  rw [e]
  fin_cases i <;> simp

/-- **The Christoffel symbols of the half-plane metric**: `Γ^x_{xy} = Γ^x_{yx} = Γ^y_{yy} = −1/y`, `Γ^y_{xx} = 1/y`, the
others zero. -/
theorem christoffel_halfPlane {κ : ℝ} (hκ : κ ≠ 0) {p : Coord 2} (hp : p 1 ≠ 0) (k i j : Fin 2) :
    christoffel (halfPlane κ) k i j p = -(p 1)⁻¹ *
      ((if j = k ∧ i = 1 then 1 else 0) + (if i = k ∧ j = 1 then 1 else 0) - (if i = j ∧ k = 1 then 1 else 0)) := by
  unfold halfPlane
  rw [christoffel_conformal (onCoord_factor_ne hκ hp)]
  simp only [coordPartial_factor hκ hp, onCoord_factor]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- **The Gauss curvature of `(dx² + dy²)/(κ y²)`, from the Riemann tensor, is `−κ`**: `LadderGap.halfPlane_curvature`
through `gaussianCurvature_eq_conformalCurvature`. -/
theorem gaussianCurvature_halfPlane {κ : ℝ} (hκ : 0 < κ) {p : Coord 2} (hp : p ∈ upperHalf) :
    gaussianCurvature (halfPlane κ) p = -κ := by
  have h : 0 < p 1 := hp
  rw [halfPlane, gaussianCurvature_eq_conformalCurvature (contDiffAt_factor hκ.ne' h.ne') (onCoord_factor_ne hκ.ne' h.ne')]
  exact halfPlane_curvature hκ (p 0, p 1) h

/-- **The half-plane metric `(dx² + dy²)/(κ y²)` is Einstein on `{y > 0}`: `Ric = −κ g`.** -/
theorem isEinstein_halfPlane {κ : ℝ} (hκ : 0 < κ) : IsEinstein (halfPlane κ) (-κ) upperHalf := by
  intro p hp k j
  have h : 0 < p 1 := hp
  rw [ricci_eq_of_regular (regularAt_halfPlane hκ.ne' h.ne'), gaussianCurvature_halfPlane hκ hp]

theorem scalarCurvature_halfPlane {κ : ℝ} (hκ : 0 < κ) {p : Coord 2} (hp : p ∈ upperHalf) :
    scalarCurvature (halfPlane κ) p = -2 * κ := by
  have h : 0 < p 1 := hp
  rw [scalarCurvature_eq_of_regular (regularAt_halfPlane hκ.ne' h.ne'), gaussianCurvature_halfPlane hκ hp]
  ring

/-! ## 2. The warped coordinates -/

/-- `LadderGap.toHalfPlane κ` as a change of coordinates of `ℝ²`: `(s, v) ↦ (√κ v, e^{−√κ s})`. -/
def toHP (κ : ℝ) (p : Coord 2) : Coord 2 := ![(toHalfPlane κ p).1, (toHalfPlane κ p).2]

theorem toHP_mem (κ : ℝ) (p : Coord 2) : toHP κ p ∈ upperHalf := toHalfPlane_snd_pos κ p

theorem jacobian_toHP (κ : ℝ) (p : Coord 2) (i : Fin 2) :
    jacobian (toHP κ) p 0 i = (fderiv ℝ (toHalfPlane κ) p (Pi.single i 1)).1 ∧
      jacobian (toHP κ) p 1 i = (fderiv ℝ (toHalfPlane κ) p (Pi.single i 1)).2 := by
  have h := (hasFDerivAt_toHalfPlane κ p).differentiableAt.hasFDerivAt
  exact ⟨congrArg (fun L : Coord 2 →L[ℝ] ℝ => L (Pi.single i 1)) h.fst.fderiv,
    congrArg (fun L : Coord 2 →L[ℝ] ℝ => L (Pi.single i 1)) h.snd.fderiv⟩

/-- **The pullback of the half-plane metric under `toHalfPlane κ` is the warped metric `ds² + e^{2√κ s} dv²`**, as metric
fields: `LadderGap.halfPlane_pullback` in the components of `RH.GravityLaw.pullback`. -/
theorem pullback_toHP {κ : ℝ} (hκ : 0 < κ) :
    pullback (toHP κ) (halfPlane κ) = warpedMetric (hyperbolicWarp κ) := by
  funext p
  ext i j
  have h := halfPlane_pullback hκ p (Pi.single i 1) (Pi.single j 1)
  have hr : (Pi.single i 1 : Coord 2) ⬝ᵥ (warpedMetric (hyperbolicWarp κ) p *ᵥ Pi.single j 1) =
      warpedMetric (hyperbolicWarp κ) p i j := by
    simp
  rw [hr] at h
  rw [← h]
  simp only [pullback, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, (jacobian_toHP κ p _).1,
    (jacobian_toHP κ p _).2, halfPlane_apply]
  have e : halfPlaneFactor κ (toHalfPlane κ p) = 1 / (κ * toHP κ p 1 ^ 2) := rfl
  rw [e]
  simp
  ring

theorem regularAt_warped (κ : ℝ) (p : Coord 2) : RegularAt (warpedMetric (hyperbolicWarp κ)) p := by
  have hsm : ContDiff ℝ ∞ (hyperbolicWarp κ) := by unfold hyperbolicWarp; fun_prop
  have h := warpedMetric_smoothPositiveOn hsm.contDiffOn (U := Set.univ) fun q _ => (hyperbolicWarp_pos κ q).ne'
  refine .of_posDef (fun i j => ?_) (Eventually.of_forall fun q => Matrix.isSymm_diagonal _)
    (Eventually.of_forall fun q => h.2 q trivial)
  exact ((h.1 i j).contDiffAt univ_mem).of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))

/-- **The warped metric `ds² + e^{2√κ s} dv²` is Einstein on `ℝ²`: `Ric = −κ g`**, by
`LadderGap.gaussianCurvature_hyperbolic`. -/
theorem isEinstein_warped {κ : ℝ} (hκ : 0 < κ) :
    IsEinstein (warpedMetric (hyperbolicWarp κ)) (-κ) Set.univ := by
  intro p _ k j
  rw [ricci_eq_of_regular (regularAt_warped κ p), gaussianCurvature_hyperbolic hκ]

/-! ## 3. The target of the Gowdy wave map -/

/-- The metric `dP² + e^{2P} dQ²`. -/
def gowdyTarget : MetricField 2 := fun p => Matrix.diagonal ![1, Real.exp (2 * p 0)]

/-- The change of coordinates `(P, Q) ↦ (Q, e^{−P})`. -/
def gowdyMap (p : Coord 2) : Coord 2 := ![p 1, Real.exp (-p 0)]

theorem gowdyTarget_eq : gowdyTarget = warpedMetric (hyperbolicWarp 1) := by
  funext p
  simp only [gowdyTarget, warpedMetric, hyperbolicWarp, Real.sqrt_one, one_mul, ← Real.exp_nat_mul]
  norm_num

theorem gowdyMap_eq : gowdyMap = toHP 1 := by
  funext p; simp [gowdyMap, toHP, toHalfPlane]

/-- **`dP² + e^{2P} dQ²` is the pullback of `(dx² + dy²)/y²` under `(P, Q) ↦ (Q, e^{−P})`.** -/
theorem pullback_gowdyMap : pullback gowdyMap (halfPlane 1) = gowdyTarget := by
  rw [gowdyMap_eq, gowdyTarget_eq, pullback_toHP one_pos]

/-- `(P, Q) ↦ (Q, e^{−P})` is a bijection of `ℝ²` onto the upper half-plane. -/
theorem gowdyMap_bijOn : Set.BijOn gowdyMap Set.univ upperHalf := by
  refine ⟨fun p _ => ?_, fun p _ q _ h => ?_, fun q hq => ?_⟩
  · exact Real.exp_pos _
  · have h0 : p 1 = q 1 := congrFun h 0
    have h1 : Real.exp (-p 0) = Real.exp (-q 0) := congrFun h 1
    ext i
    fin_cases i
    · exact neg_injective (Real.exp_injective h1)
    · exact h0
  · refine ⟨![-Real.log (q 1), q 0], trivial, ?_⟩
    ext i
    fin_cases i
    · simp [gowdyMap]
    · simp [gowdyMap, Real.exp_log (show 0 < q 1 from hq)]

/-- **The metric `dP² + e^{2P} dQ²` is Einstein on `ℝ²` with constant `−1`.** -/
theorem isEinstein_gowdyTarget : IsEinstein gowdyTarget (-1) Set.univ := by
  rw [gowdyTarget_eq]; exact isEinstein_warped one_pos

end RH.GravityLaw.TwoDim
