import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Polar
import AlpogeZeros.P.M82827
import AlpogeZeros.P.M11015
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# OpenAI's price and Alpöge's price charge the same width

Two proof engines run on a price for tensors placed at points of the plane, and each charges a shared tensor the *width* of
its points.

- **OpenAI** (`OAI.NumberTheory.Transcendence.Tensor.Flat.width`): the Gaussian mean width, `√(2π)` times the mean of
  `max_v ⟪g, y_v⟫` over a standard Gaussian vector `g` of the plane.
- **Alpöge** (`w357961.Flat.w844658`): half the integral over the angle `θ ∈ [0, 2π]` of
  `max_v (y_v 0 cos θ + y_v 1 sin θ)`, which is half the perimeter of the convex hull (Cauchy's formula).

`width_eq_w844658` says they are one number: the first Lean statement that the two prices charge the same thing.

OpenAI's own `width_eq_angular` carries the radial part: it writes the Gaussian width as an integral against `angular`, half
the arc length on the unit circle. What is added here is that measure in the angle coordinate (`angular_eq_map_circlePt`),
from OpenAI's `lintegral_polar` and Mathlib's `lintegral_comp_polarCoord_symm`.

`w830936_shared_eq_label_cost` is the join for the shared tensor: Alpöge's price of it is `log 2` times OpenAI's
`Label.cost` (natural logarithm on one side, bits on the other).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PictureJoins

open MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis (angular lintegral_polar ae_norm_angular width_eq_angular)
open scoped ENNReal RealInnerProductSpace

local notation "Pl" => EuclideanSpace ℝ (Fin 2)

/-- The point of the unit circle at angle `θ`. -/
def circlePt (θ : ℝ) : Pl := !₂[Real.cos θ, Real.sin θ]

@[simp] lemma circlePt_zero (θ : ℝ) : circlePt θ 0 = Real.cos θ := rfl

@[simp] lemma circlePt_one (θ : ℝ) : circlePt θ 1 = Real.sin θ := rfl

lemma continuous_circlePt : Continuous circlePt := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

lemma norm_circlePt (θ : ℝ) : ‖circlePt θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Half of `dθ` on `(−π, π)`, carried to the unit circle. -/
def halfAngle : Measure Pl :=
  (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).map circlePt

lemma ae_norm_halfAngle : ∀ᵐ x ∂halfAngle, ‖x‖ = 1 := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff continuous_circlePt.measurable.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall norm_circlePt

/-- A pair of real numbers as a point of the Euclidean plane; this map preserves area. -/
lemma measurePreserving_pair :
    MeasurePreserving (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Pl)) volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- Polar coordinates in the plane with the angle as a real number, in the shape of OpenAI's `lintegral_polar`. -/
lemma lintegral_polar_halfAngle {f : Pl → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ x, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • x) ∂volume ∂halfAngle := by
  have hc := continuous_circlePt.measurable
  have hm : Measurable fun x : Pl => ∫⁻ r in Set.Ioi (0 : ℝ), 2 * ENNReal.ofReal r * f (r • x) := by
    apply Measurable.lintegral_prod_right'
      (f := fun z : Pl × ℝ => 2 * ENNReal.ofReal z.2 * f (z.2 • z.1))
    fun_prop
  have hpt (p : ℝ × ℝ) : (!₂[(polarCoord.symm p).1, (polarCoord.symm p).2] : Pl) = p.1 • circlePt p.2 := by
    ext i
    fin_cases i <;> simp [polarCoord_symm_apply, circlePt]
  rw [halfAngle, lintegral_smul_measure, lintegral_map hm hc, smul_eq_mul,
    ← measurePreserving_pair.lintegral_comp hf,
    ← lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ => f (!₂[p.1, p.2] : Pl))]
  simp only [hpt, polarCoord_target, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm' _ (by fun_prop),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- The area of the unit disc sector over a set `s` of directions, as a function to integrate. -/
def sector (s : Set Pl) (x : Pl) : ℝ≥0∞ :=
  (Set.Iio (1 : ℝ)).indicator 1 ‖x‖ * s.indicator 1 (‖x‖⁻¹ • x)

lemma measurable_sector {s : Set Pl} (hs : MeasurableSet s) : Measurable (sector s) :=
  ((measurable_one.indicator measurableSet_Iio).comp measurable_norm).mul
    ((measurable_one.indicator hs).comp (by fun_prop))

lemma radial_mass :
    ∫⁻ r in Set.Ioi (0 : ℝ), 2 * ENNReal.ofReal r * (Set.Iio (1 : ℝ)).indicator 1 r = 1 := by
  have h1 (r : ℝ) : 2 * ENNReal.ofReal r * (Set.Iio (1 : ℝ)).indicator 1 r =
      (Set.Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (2 * r)) r := by
    by_cases h : r ∈ Set.Iio (1 : ℝ)
    · simp [Set.indicator_of_mem h, ENNReal.ofReal_mul]
    · simp [Set.indicator_of_notMem h]
  simp only [h1]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  · exact ((by fun_prop : Continuous fun r : ℝ => 2 * r).integrableOn_Icc (a := 0) (b := 1)).mono_set
      Set.Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg zero_le_two hr.1.le

/-- A measure on the unit circle that gives polar coordinates measures a set of directions by the area of its sector. -/
lemma apply_eq_sector {m : Measure Pl} (hn : ∀ᵐ x ∂m, ‖x‖ = 1)
    (hp : ∀ {f : Pl → ℝ≥0∞}, Measurable f → ∫⁻ x, f x = ∫⁻ x, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • x) ∂volume ∂m) {s : Set Pl} (hs : MeasurableSet s) :
    m s = ∫⁻ x, sector s x := by
  rw [hp (measurable_sector hs), ← lintegral_indicator_one hs]
  refine lintegral_congr_ae ?_
  filter_upwards [hn] with x hx
  have h : ∀ r ∈ Set.Ioi (0 : ℝ), 2 * ENNReal.ofReal r * sector s (r • x) =
      2 * ENNReal.ofReal r * (Set.Iio (1 : ℝ)).indicator 1 r * s.indicator 1 x := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    have hnr : ‖r • x‖ = r := by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hr']
    rw [sector, hnr, smul_smul, inv_mul_cancel₀ hr'.ne', one_smul, mul_assoc, mul_assoc, mul_assoc]
  have hfin : s.indicator (1 : Pl → ℝ≥0∞) x ≠ ⊤ := by
    by_cases hxs : x ∈ s <;> simp [hxs]
  rw [setLIntegral_congr_fun measurableSet_Ioi h, lintegral_mul_const' _ _ hfin, radial_mass, one_mul]

/-- OpenAI's `angular` (half the arc length on the unit circle) is half of `dθ`. -/
theorem angular_eq_map_circlePt : angular = halfAngle := by
  ext s hs
  rw [apply_eq_sector ae_norm_angular lintegral_polar hs,
    apply_eq_sector ae_norm_halfAngle lintegral_polar_halfAngle hs]

/-- The integral of a continuous function against `angular` is half its integral over the angle from `0` to `2π`. -/
theorem integral_angular_eq {f : Pl → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂angular = (∫ θ in (0 : ℝ)..2 * Real.pi, f (circlePt θ)) / 2 := by
  have hper : Function.Periodic (fun θ => f (circlePt θ)) (2 * Real.pi) := fun θ => by
    simp only [circlePt, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  rw [angular_eq_map_circlePt, halfAngle, integral_smul_measure,
    integral_map continuous_circlePt.measurable.aemeasurable hf.aestronglyMeasurable, ← h,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **The two widths are one number.** For finitely many points `y v` of the plane, OpenAI's Gaussian mean width of the set
of points is Alpöge's half perimeter of their convex hull. This is the first Lean statement that the two prices (OpenAI's,
behind their ERH, abc, Beal and BSD-rank proofs, and Alpöge's, behind his) charge the same thing. -/
theorem width_eq_w844658 {V : Type} [Fintype V] [Nonempty V] [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (y : V → EuclideanSpace ℝ (Fin 2)) :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width (Finset.univ.image y) = w357961.Flat.w844658 y := by
  have hne : (Finset.univ.image y).Nonempty := Finset.univ_nonempty.image y
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) => (Finset.univ.image y).sup' hne fun v => ⟪v, x⟫ :=
    Continuous.finset_sup'_apply hne fun _ _ => continuous_const.inner continuous_id
  rw [width_eq_angular hne, integral_angular_eq hc, w357961.Flat.w844658]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Finset.sup'_image, Finset.sup'_univ_eq_ciSup, Function.comp_apply]
  refine iSup_congr fun v => ?_
  simp only [PiLp.inner_apply, Fin.sum_univ_two, circlePt_zero, circlePt_one, RCLike.inner_apply, conj_trivial]
  ring

/-- The same with no condition on the index type: for no points at all both widths are `0`. -/
theorem width_eq_w844658_of_fintype {V : Type} [Fintype V] [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (y : V → EuclideanSpace ℝ (Fin 2)) :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width (Finset.univ.image y) = w357961.Flat.w844658 y := by
  cases isEmpty_or_nonempty V
  · simp [OAI.NumberTheory.Transcendence.Tensor.Flat.width, w357961.Flat.w844658]
  · exact width_eq_w844658 y

/-- **The shared tensor costs the same.** Put one shared letter of an alphabet `M` (at least two letters) at the points
`y v`. In every flat model `F`, Alpöge's price of that tensor is `log 2` times OpenAI's `Label.cost` of the label with the
same points and the same alphabet size: Alpöge counts in natural logarithms, OpenAI in bits. -/
theorem w830936_shared_eq_label_cost (F : w357961.Flat) {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] (M : Type) [Fintype M] (hM : 2 ≤ Fintype.card M)
    (y : V → EuclideanSpace ℝ (Fin 2)) :
    (w357961.v174784.w930260.v791575 M y).w830936 F =
      Real.log 2 * (OAI.NumberTheory.Transcendence.Tensor.Flat.Label.mk (Finset.univ.image y)
        (Finset.univ_nonempty.image y) (Fintype.card M) hM).cost := by
  have : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [w357961.v174784.w930260.w383758, OAI.NumberTheory.Transcendence.Tensor.Flat.Label.cost,
    width_eq_w844658, Real.logb]
  field_simp

end RH.PictureJoins

end
