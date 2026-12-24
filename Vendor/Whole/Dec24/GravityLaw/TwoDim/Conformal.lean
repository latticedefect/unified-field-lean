import Vendor.Whole.Dec24.GravityLaw.TwoDim.Ricci
import Vendor.Whole.Nov17.YmGapNewer.LadderGap

/-!
# Conformal metrics on the plane: Christoffel symbols, Liouville's formula and the wave operator

For the metric `λ(dx² + dy²)` on `ℝ²`:

* `christoffel_conformal`: its Christoffel symbols;
* `waveOp_conformal`, `waveOpC_conformal`: `□Φ = λ⁻¹(∂_x²Φ + ∂_y²Φ)`;
* `gaussianCurvature_conformal`: `K = −(1/(2λ))(∂_x² + ∂_y²) log λ`, with `K` taken from the Riemann tensor;
* `gaussianCurvature_eq_conformalCurvature`: the tree's `LadderGap.conformalCurvature`, defined by Liouville's formula, is
  the Gauss curvature of the metric.

On the proof path: the half-plane's curvature, its geodesics and the billiard's operator are read off these.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open Filter Topology
open OAI.SmoothLocal.Geometry (gaussianCurvature)
open scoped Matrix

/-! ## 1. Partial derivatives as one-variable derivatives -/

section Slice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasDerivAt_slice0 (b s : ℝ) : HasDerivAt (fun s : ℝ => (![s, b] : Coord 2)) (Pi.single 0 1) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_id' s
  · simpa using hasDerivAt_const s b

theorem hasDerivAt_slice1 (a s : ℝ) : HasDerivAt (fun s : ℝ => (![a, s] : Coord 2)) (Pi.single 1 1) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_const s a
  · simpa using hasDerivAt_id' s

theorem eta2 (p : Coord 2) : (![p 0, p 1] : Coord 2) = p := by
  ext i; fin_cases i <;> rfl

theorem coordPartial0_eq_deriv {f : Coord 2 → V} (a b : ℝ) (hf : DifferentiableAt ℝ f ![a, b]) :
    coordPartial 0 f ![a, b] = deriv (fun s => f ![s, b]) a :=
  ((hf.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_slice0 b a)).deriv).symm

theorem coordPartial1_eq_deriv {f : Coord 2 → V} (a b : ℝ) (hf : DifferentiableAt ℝ f ![a, b]) :
    coordPartial 1 f ![a, b] = deriv (fun s => f ![a, s]) b :=
  ((hf.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_slice1 a b)).deriv).symm

theorem eventually_differentiableAt {f : Coord 2 → V} {p : Coord 2} (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  (hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)

/-- The second partial derivative in `x` as an iterated one-variable derivative. -/
theorem coordPartial00_eq_deriv {f : Coord 2 → V} (a b : ℝ) (hf : ContDiffAt ℝ 2 f ![a, b]) :
    coordPartial 0 (coordPartial 0 f) ![a, b] = deriv (fun t => deriv (fun s => f ![s, b]) t) a := by
  rw [coordPartial0_eq_deriv a b ((contDiffAt_coordPartial hf 0).differentiableAt (by norm_num))]
  apply EventuallyEq.deriv_eq
  filter_upwards [(hasDerivAt_slice0 b a).continuousAt.eventually (eventually_differentiableAt hf)] with t ht
  exact coordPartial0_eq_deriv t b ht

/-- The second partial derivative in `y` as an iterated one-variable derivative. -/
theorem coordPartial11_eq_deriv {f : Coord 2 → V} (a b : ℝ) (hf : ContDiffAt ℝ 2 f ![a, b]) :
    coordPartial 1 (coordPartial 1 f) ![a, b] = deriv (fun t => deriv (fun s => f ![a, s]) t) b := by
  rw [coordPartial1_eq_deriv a b ((contDiffAt_coordPartial hf 1).differentiableAt (by norm_num))]
  apply EventuallyEq.deriv_eq
  filter_upwards [(hasDerivAt_slice1 a b).continuousAt.eventually (eventually_differentiableAt hf)] with t ht
  exact coordPartial1_eq_deriv a t ht

end Slice

/-! ## 2. The metric `λ(dx² + dy²)` -/

/-- The metric `λ(dx² + dy²)`. -/
def conformal (lam : Coord 2 → ℝ) : MetricField 2 := fun p => Matrix.diagonal fun _ => lam p

theorem conformal_apply (lam : Coord 2 → ℝ) (p : Coord 2) (i j : Fin 2) :
    conformal lam p i j = if i = j then lam p else 0 := by
  simp [conformal, Matrix.diagonal_apply]

theorem conformal_det (lam : Coord 2 → ℝ) (p : Coord 2) : (conformal lam p).det = lam p ^ 2 := by
  simp [conformal, Matrix.det_diagonal, sq]

theorem coordPartial_conformal (lam : Coord 2 → ℝ) (p : Coord 2) (a i j : Fin 2) :
    coordPartial a (fun q => conformal lam q i j) p = if i = j then coordPartial a lam p else 0 := by
  simp only [conformal_apply]
  split_ifs
  · rfl
  · simp [coordPartial]

theorem inverseMetric_conformal {lam : Coord 2 → ℝ} {p : Coord 2} (h : lam p ≠ 0) (i j : Fin 2) :
    inverseMetric (conformal lam) p i j = if i = j then (lam p)⁻¹ else 0 := by
  rw [inverseMetric_eq, conformal_det]
  fin_cases i <;> fin_cases j <;> simp [conformal_apply] <;> field_simp

theorem regularAt_conformal {lam : Coord 2 → ℝ} {p : Coord 2} (hs : ContDiffAt ℝ 2 lam p) (h : lam p ≠ 0) :
    RegularAt (conformal lam) p := by
  refine ⟨fun i j => ?_, Eventually.of_forall fun q => Matrix.isSymm_diagonal _, ?_⟩
  · simp only [conformal_apply]
    split_ifs
    · exact hs
    · exact contDiffAt_const
  · rw [conformal_det]; exact pow_ne_zero 2 h

/-- The Christoffel symbols of `λ(dx² + dy²)`:
`Γ^k_{ij} = (1/(2λ))(δ_{jk} ∂_iλ + δ_{ik} ∂_jλ − δ_{ij} ∂_kλ)`. -/
theorem christoffel_conformal {lam : Coord 2 → ℝ} {p : Coord 2} (h : lam p ≠ 0) (k i j : Fin 2) :
    christoffel (conformal lam) k i j p = 1 / (2 * lam p) *
      ((if j = k then coordPartial i lam p else 0) + (if i = k then coordPartial j lam p else 0) -
        (if i = j then coordPartial k lam p else 0)) := by
  simp only [christoffel, inverseMetric_conformal h, coordPartial_conformal, Fin.sum_univ_two]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- **The wave operator of `λ(dx² + dy²)` is `λ⁻¹(∂_x² + ∂_y²)`.** -/
theorem waveOp_conformal {lam : Coord 2 → ℝ} {p : Coord 2} (h : lam p ≠ 0) (Φ : Coord 2 → ℝ) :
    waveOp (conformal lam) Φ p =
      (lam p)⁻¹ * (coordPartial 0 (coordPartial 0 Φ) p + coordPartial 1 (coordPartial 1 Φ) p) := by
  simp only [waveOp, inverseMetric_conformal h, christoffel_conformal h, Fin.sum_univ_two]
  simp
  ring

/-- The wave operator of `λ(dx² + dy²)` on complex functions. -/
theorem waveOpC_conformal {lam : Coord 2 → ℝ} {p : Coord 2} (h : lam p ≠ 0) (Φ : Coord 2 → ℂ) :
    waveOpC (conformal lam) Φ p =
      ((lam p)⁻¹ : ℂ) * (coordPartial 0 (coordPartial 0 Φ) p + coordPartial 1 (coordPartial 1 Φ) p) := by
  simp only [waveOpC, inverseMetric_conformal h, christoffel_conformal h, Fin.sum_univ_two]
  simp
  ring

/-! ## 3. Liouville's formula -/

theorem coordPartial_log {lam : Coord 2 → ℝ} {p : Coord 2} (hd : DifferentiableAt ℝ lam p) (h : lam p ≠ 0)
    (i : Fin 2) : coordPartial i (fun q => Real.log (lam q)) p = (lam p)⁻¹ * coordPartial i lam p := by
  unfold coordPartial
  rw [(hd.hasFDerivAt.log h).fderiv]
  simp

/-- **Liouville's formula, from the Riemann tensor**: the Gauss curvature of `λ(dx² + dy²)` is
`−(1/(2λ))(∂_x² + ∂_y²) log λ`. -/
theorem gaussianCurvature_conformal {lam : Coord 2 → ℝ} {p : Coord 2} (hs : ContDiffAt ℝ 2 lam p) (h : lam p ≠ 0) :
    gaussianCurvature (conformal lam) p = -(1 / (2 * lam p)) *
      (coordPartial 0 (coordPartial 0 fun q => Real.log (lam q)) p +
        coordPartial 1 (coordPartial 1 fun q => Real.log (lam q)) p) := by
  set L : Coord 2 → ℝ := fun q => Real.log (lam q) with hL
  have hLs : ContDiffAt ℝ 2 L p := hs.log h
  have hev : ∀ᶠ q in 𝓝 p, lam q ≠ 0 ∧ ∀ i, coordPartial i L q = (lam q)⁻¹ * coordPartial i lam q := by
    filter_upwards [hs.continuousAt.eventually_ne h, eventually_differentiableAt hs] with q h1 h2
    exact ⟨h1, coordPartial_log h2 h1⟩
  have G : ∀ᶠ q in 𝓝 p, ∀ k i j, christoffel (conformal lam) k i j q = (1 / 2 : ℝ) *
      ((if j = k then coordPartial i L q else 0) + (if i = k then coordPartial j L q else 0) -
        (if i = j then coordPartial k L q else 0)) := by
    filter_upwards [hev] with q ⟨h1, h2⟩ k i j
    rw [christoffel_conformal h1]
    simp only [h2]
    split_ifs <;> field_simp <;> ring
  have dL : ∀ i, DifferentiableAt ℝ (coordPartial i L) p := fun i =>
    (contDiffAt_coordPartial hLs i).differentiableAt (by norm_num)
  have hc : ∀ (c : ℝ) (a i : Fin 2), coordPartial a (fun q => c * coordPartial i L q) p =
      c * coordPartial a (coordPartial i L) p := by
    intro c a i
    change fderiv ℝ (fun q => c * coordPartial i L q) p _ = _
    rw [fderiv_const_mul (dL i)]
    rfl
  have d0 : coordPartial 0 (christoffel (conformal lam) 0 1 1) p = (-1 / 2 : ℝ) * coordPartial 0 (coordPartial 0 L) p := by
    rw [← hc]
    refine coordPartial_congr (G.mono fun q hq => ?_) 0
    rw [hq]; simp; ring
  have d1 : coordPartial 1 (christoffel (conformal lam) 0 0 1) p = (1 / 2 : ℝ) * coordPartial 1 (coordPartial 1 L) p := by
    rw [← hc]
    refine coordPartial_congr (G.mono fun q hq => ?_) 1
    rw [hq]; simp
  have hp := G.self_of_nhds
  have R : riemann (conformal lam) 0 1 0 1 p =
      (-1 / 2 : ℝ) * (coordPartial 0 (coordPartial 0 L) p + coordPartial 1 (coordPartial 1 L) p) := by
    simp only [riemann, d0, d1, hp, Fin.sum_univ_two]
    simp
    ring
  unfold gaussianCurvature
  simp only [Fin.sum_univ_two, ← riemann_two, R]
  rw [conformal_det]
  simp only [conformal_apply]
  simp
  field_simp

/-- The conformal factor of a function on `ℝ × ℝ`, in coordinates. -/
def onCoord (lam : ℝ × ℝ → ℝ) : Coord 2 → ℝ := fun p => lam (p 0, p 1)

/-- **The tree's `LadderGap.conformalCurvature` is the Gauss curvature of the metric**: Liouville's closed formula equals
the curvature taken from the Riemann tensor of `λ(dx² + dy²)`. -/
theorem gaussianCurvature_eq_conformalCurvature {lam : ℝ × ℝ → ℝ} {p : Coord 2}
    (hs : ContDiffAt ℝ 2 (onCoord lam) p) (h : lam (p 0, p 1) ≠ 0) :
    gaussianCurvature (conformal (onCoord lam)) p = LadderGap.conformalCurvature lam (p 0, p 1) := by
  rw [gaussianCurvature_conformal hs h]
  have hLs : ContDiffAt ℝ 2 (fun q => Real.log (onCoord lam q)) ![p 0, p 1] := by
    rw [eta2]; exact hs.log h
  have e0 := coordPartial00_eq_deriv (p 0) (p 1) hLs
  have e1 := coordPartial11_eq_deriv (p 0) (p 1) hLs
  rw [eta2] at e0 e1
  rw [e0, e1]
  rfl

end RH.GravityLaw.TwoDim
