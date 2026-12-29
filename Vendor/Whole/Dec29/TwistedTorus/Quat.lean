import Vendor.Whole.Dec29.TwistedTorus.Laplace
import Vendor.Whole.Dec25.WeakCoupling.SharedLink
import Vendor.Whole.Dec23.TransferOperator.SliceKernel
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Haar measure on `SU(2)` as an integral over the quaternions

`qu : SU(2) → ℍ` is the unit quaternion of a matrix, in the coordinates `c0 … c3` of `RH.SharedLink` (`qu_mul`, `qu_inv`, `norm_qu`, `one_sub_re_qu`), and `rt x` is the element of `SU(2)` in the direction of `x ≠ 0`.

* `map_rad`: the measure `e^{−½β(|x| − 1)²} dx` on `ℍ` goes to `gam β` times Haar measure under `rt`. Both are invariant on the left, and there is one such measure.
* **`integral_links`**: for a function of the links of a finite lattice, its Haar integral times `(gam β)^{number of links}` is an integral over `ℍ^{links}` with that weight on each link; `integral_sites` the same for
  one element at each site.

Why it is here: Laplace's method is then used on a vector space, with no chart of the group and no density.

`lint_pi`, `pi_dens` are `lint_pi` and the first half of `lint_pi_density` of `Vendor/Whole/Dec25/CircleBox/{SpaceLoops, SpaceLoopSpace}.lean`, restated because those files import the whole gravity folder.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory Filter Topology Real StatementsV3 RH.SharedLink
open scoped Quaternion ENNReal

/-- The Borel sets of the quaternions. -/
scoped instance instMeasQuat : MeasurableSpace ℍ[ℝ] := borel _
scoped instance instBorelQuat : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-! ## The unit quaternion of a matrix -/

/-- The unit quaternion of an element of `SU(2)`. -/
def qu (g : SUN 2) : ℍ[ℝ] := ⟨c0 g, c1 g, c2 g, -c3 g⟩

theorem qu_mul (g h : SUN 2) : qu (g * h) = qu g * qu h := by
  apply Quaternion.ext
  · rw [Quaternion.re_mul]; simp only [qu, c0_mul]; ring
  · rw [Quaternion.imI_mul]; simp only [qu, c1_mul]; ring
  · rw [Quaternion.imJ_mul]; simp only [qu, c2_mul]; ring
  · rw [Quaternion.imK_mul]; simp only [qu, c3_mul]; ring

theorem normSq_qu (g : SUN 2) : Quaternion.normSq (qu g) = 1 := by
  rw [Quaternion.normSq_def']
  have := sum_sq g
  simp only [qu]
  linarith

theorem norm_qu (g : SUN 2) : ‖qu g‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (qu g)
  rw [normSq_qu] at h
  nlinarith [norm_nonneg (qu g)]

theorem qu_ne_zero (g : SUN 2) : qu g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_qu]; exact one_ne_zero)

theorem qu_one : qu 1 = 1 := by
  have h := qu_mul 1 1
  rw [mul_one] at h
  exact (mul_left_cancel₀ (qu_ne_zero 1) (by rw [← h, mul_one])).symm

theorem qu_inv (g : SUN 2) : qu g⁻¹ = star (qu g) := by
  apply Quaternion.ext
  · rw [Quaternion.re_star]; simp only [qu, c0_inv]
  · rw [Quaternion.imI_star]; simp only [qu, c1_inv]
  · rw [Quaternion.imJ_star]; simp only [qu, c2_inv]
  · rw [Quaternion.imK_star]; simp only [qu, c3_inv]

theorem continuous_qu : Continuous qu := by
  have h : qu = fun g => Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 ![c0 g, c1 g, c2 g, -c3 g]) := by
    funext g; ext <;> simp [qu]
  rw [h]
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact continuous_c0
  · exact continuous_c1
  · exact continuous_c2
  · exact continuous_c3.neg

theorem qu_injective : Function.Injective qu := fun g h e => by
  have a0 : c0 g = c0 h := congrArg QuaternionAlgebra.re e
  have a1 : c1 g = c1 h := congrArg QuaternionAlgebra.imI e
  have a2 : c2 g = c2 h := congrArg QuaternionAlgebra.imJ e
  have a3 : c3 g = c3 h := neg_injective (congrArg QuaternionAlgebra.imK e)
  have b0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := Complex.ext a0 a1
  have b1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := Complex.ext a2 a3
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j
  · exact b0
  · show (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [YMIRBasin.ConcreteHaar.entry_zero_one, YMIRBasin.ConcreteHaar.entry_zero_one, b1]
  · exact b1
  · show (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [YMIRBasin.ConcreteHaar.entry_one_one, YMIRBasin.ConcreteHaar.entry_one_one, b0]

/-- One plaquette's action in the quaternion of its holonomy. -/
theorem plaq_eq (g : SUN 2) : RH.TransferOperator.plaq 2 g = 1 - (qu g).re := by
  have h := halfReTr_eq g
  unfold YMCentre.Compactified.halfReTr at h
  unfold RH.TransferOperator.plaq
  show _ = 1 - c0 g
  rw [← h]
  push_cast
  ring

theorem plaq_eq_norm (g : SUN 2) : RH.TransferOperator.plaq 2 g = 1 / 2 * ‖qu g - 1‖ ^ 2 := by
  have h1 := normSq_qu g
  rw [Quaternion.normSq_def'] at h1
  rw [plaq_eq, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  linarith

theorem measurableEmbedding_qu : MeasurableEmbedding qu :=
  (continuous_qu.isClosedEmbedding qu_injective).measurableEmbedding

/-! ## The direction of a quaternion -/

theorem unit_sq {x : ℍ[ℝ]} (hx : x ≠ 0) : (x.re / ‖x‖) ^ 2 + (x.imI / ‖x‖) ^ 2 + (x.imJ / ‖x‖) ^ 2 + (-x.imK / ‖x‖) ^ 2 = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self x
  rw [Quaternion.normSq_def'] at h
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp
  nlinarith

open Classical in
/-- The element of `SU(2)` in the direction of `x`. -/
def rt (x : ℍ[ℝ]) : SUN 2 :=
  if hx : x = 0 then 1 else su2 (x.re / ‖x‖) (x.imI / ‖x‖) (x.imJ / ‖x‖) (-x.imK / ‖x‖) (unit_sq hx)

theorem qu_rt {x : ℍ[ℝ]} (hx : x ≠ 0) : qu (rt x) = ‖x‖⁻¹ • x := by
  unfold rt qu
  rw [dif_neg hx]
  ext <;> simp [c0_su2, c1_su2, c2_su2, c3_su2] <;> ring

theorem rt_qu (g : SUN 2) : rt (qu g) = g := qu_injective (by rw [qu_rt (qu_ne_zero g), norm_qu, inv_one, one_smul])

theorem rt_mul (g : SUN 2) {x : ℍ[ℝ]} (hx : x ≠ 0) : rt (qu g * x) = g * rt x := by
  refine qu_injective ?_
  rw [qu_mul, qu_rt hx, qu_rt (mul_ne_zero (qu_ne_zero g) hx), norm_mul, norm_qu, one_mul, mul_smul_comm]

theorem measurable_rt : Measurable rt := by
  classical
  refine (measurableEmbedding_qu.measurable_comp_iff).1 ?_
  have e : qu ∘ rt = fun x => if x = 0 then 1 else ‖x‖⁻¹ • x := by
    funext x
    by_cases hx : x = 0
    · simp only [Function.comp_apply, if_pos hx, rt, dif_pos hx, qu_one]
    · simp only [Function.comp_apply, if_neg hx, qu_rt hx]
  rw [e]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_norm.inv.smul measurable_id)

/-! ## The radial weight -/

/-- The weight of one link at the inverse coupling `β`: `e^{−½β(|x| − 1)²}`. -/
def wt (β : ℝ) (x : ℍ[ℝ]) : ℝ := exp (-(β * (1 / 2 * (‖x‖ - 1) ^ 2)))

theorem wt_pos (β : ℝ) (x : ℍ[ℝ]) : 0 < wt β x := exp_pos _

theorem continuous_wt (β : ℝ) : Continuous (wt β) := by unfold wt; fun_prop

theorem integrable_wt {β : ℝ} (hβ : 0 < β) : Integrable (wt β) := by
  have h := (integrable_exp_norm_sq (volume : Measure ℍ[ℝ]) (c := β / 4) (by positivity)).const_mul (exp (β / 2))
  refine h.mono' (continuous_wt β).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (wt_pos β x), ← exp_add, wt, exp_le_exp]
  nlinarith [mul_nonneg hβ.le (sq_nonneg (‖x‖ - 2))]

/-- The mass of the weight. -/
def gam (β : ℝ) : ℝ := ∫ x, wt β x

theorem gam_pos {β : ℝ} (hβ : 0 < β) : 0 < gam β := integral_exp_pos (integrable_wt hβ)

theorem gam_le {β : ℝ} (hβ : 1 ≤ β) : gam β ≤ gam 1 := by
  refine integral_mono (integrable_wt (by linarith)) (integrable_wt one_pos) fun x => ?_
  unfold wt
  rw [exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hβ (by positivity)

/-- The weight as a measure. -/
def rad (β : ℝ) : Measure ℍ[ℝ] := volume.withDensity fun x => ENNReal.ofReal (wt β x)

theorem rad_univ {β : ℝ} (hβ : 0 < β) : rad β Set.univ = ENNReal.ofReal (gam β) := by
  rw [rad, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, gam,
    ofReal_integral_eq_lintegral_ofReal (integrable_wt hβ) (Eventually.of_forall fun x => (wt_pos β x).le)]

theorem isFinite_rad {β : ℝ} (hβ : 0 < β) : IsFiniteMeasure (rad β) := ⟨by rw [rad_univ hβ]; exact ENNReal.ofReal_lt_top⟩

theorem rad_left (β : ℝ) (g : SUN 2) : MeasurePreserving (fun x => qu g * x) (rad β) (rad β) := by
  have hiso : Isometry fun x : ℍ[ℝ] => qu g * x := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_qu, one_mul]
  let e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    { toFun := fun x => qu g * x
      invFun := fun x => qu g⁻¹ * x
      left_inv := fun x => by show qu g⁻¹ * (qu g * x) = x; rw [← mul_assoc, ← qu_mul, inv_mul_cancel, qu_one, one_mul]
      right_inv := fun x => by show qu g * (qu g⁻¹ * x) = x; rw [← mul_assoc, ← qu_mul, mul_inv_cancel, qu_one, one_mul]
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => mul_smul_comm _ _ _
      norm_map' := fun x => by show ‖qu g * x‖ = ‖x‖; rw [norm_mul, norm_qu, one_mul] }
  have h1 : MeasurePreserving (fun x => qu g * x) (volume : Measure ℍ[ℝ]) volume := e.measurePreserving
  refine ⟨h1.measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  have hw : ∀ x, wt β (qu g * x) = wt β x := fun x => by unfold wt; rw [norm_mul, norm_qu, one_mul]
  have hm : Measurable fun x => ENNReal.ofReal (wt β x) := (continuous_wt β).measurable.ennreal_ofReal
  rw [Measure.map_apply h1.measurable hs, rad, withDensity_apply _ (h1.measurable hs), withDensity_apply _ hs,
    ← h1.setLIntegral_comp_preimage hs hm]
  simp only [hw]

/-- **The radial measure goes to Haar measure.** -/
theorem map_rad {β : ℝ} (hβ : 0 < β) : (rad β).map rt = ENNReal.ofReal (gam β) • sunHaar 2 := by
  have := isFinite_rad hβ
  have h0 : ∀ᵐ x ∂rad β, x ≠ 0 := by
    have h : ∀ᵐ x : ℍ[ℝ], x ≠ 0 := by simp [ae_iff]
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  have hinv : ((rad β).map rt).IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_const_mul g) measurable_rt]
    have e : (fun x => g * rt x) =ᵐ[rad β] fun x => rt (qu g * x) := h0.mono fun x hx => (rt_mul g hx).symm
    rw [show ((fun x => g * x) ∘ rt) = fun x => g * rt x from rfl, Measure.map_congr e,
      show (fun x => rt (qu g * x)) = rt ∘ fun x => qu g * x from rfl, ← Measure.map_map measurable_rt (rad_left β g).measurable, (rad_left β g).map_eq]⟩
  have hfin : IsFiniteMeasure ((rad β).map rt) := inferInstance
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ((rad β).map rt) (sunHaar 2)
  have h1 := congrArg (fun m : Measure (SUN 2) => m Set.univ) h
  simp only [Measure.map_apply measurable_rt MeasurableSet.univ, Set.preimage_univ, rad_univ hβ, Measure.smul_apply, measure_univ] at h1
  rw [h]
  refine Measure.ext fun s _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [h1, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one]

/-! ## Products -/

section products

variable {κ A B : Type} [Fintype κ] [MeasurableSpace A] [MeasurableSpace B]

/-- Tonelli's theorem for a product of functions of the coordinates. -/
theorem lint_pi (ν : Measure A) [SigmaFinite ν] {f : κ → A → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : κ => ν) = ∏ i, ∫⁻ x, f i x ∂ν := by
  classical
  rcases isEmpty_or_nonempty A with h | h
  · rcases isEmpty_or_nonempty κ with h' | h'
    · simp
    · have : IsEmpty (κ → A) := ⟨fun x => h.false (x h'.some)⟩
      rw [Measure.eq_zero_of_isEmpty (Measure.pi fun _ : κ => ν), lintegral_zero_measure, Measure.eq_zero_of_isEmpty ν]
      simp
  · exact (lintegral_eq_lmarginal_univ (Classical.arbitrary (κ → A))).trans (Finset.univ.induction (by simp)
      (by simp +contextual (disch := first | fun_prop | grind) [↓lmarginal_insert', lmarginal, lintegral_mul_const]))

/-- A density on each factor is their product on the product. -/
theorem pi_dens (ν : Measure A) [SigmaFinite ν] {D : A → ℝ≥0∞} (hD : Measurable D) [SigmaFinite (ν.withDensity D)] :
    Measure.pi (fun _ : κ => ν.withDensity D) = (Measure.pi fun _ : κ => ν).withDensity fun x => ∏ j, D (x j) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ x : κ → A, (Set.pi Set.univ s).indicator (fun x => ∏ j, D (x j)) x = ∏ j, (s j).indicator D (x j) := fun x => by
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun j _ => (Set.indicator_of_mem (hx j trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨j, hj⟩ : ∃ j, x j ∉ s j := by simpa [Set.mem_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  simp only [e]
  rw [lint_pi ν fun j => hD.indicator (hs j)]
  exact Finset.prod_congr rfl fun j _ => by rw [withDensity_apply _ (hs j), lintegral_indicator (hs j)]

/-- A map that takes one measure to a multiple of another does so on products. -/
theorem pi_map_smul {m : Measure A} {h : Measure B} [IsFiniteMeasure m] [IsFiniteMeasure h] {r : A → B} (hr : Measurable r) {c : ℝ≥0∞}
    (e : m.map r = c • h) : (Measure.pi fun _ : κ => m).map (fun x i => r (x i)) = c ^ Fintype.card κ • Measure.pi fun _ : κ => h := by
  rw [Measure.pi_map_pi fun _ => hr.aemeasurable, e]
  have : IsFiniteMeasure (c • h) := by rw [← e]; infer_instance
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end products

variable {X : Type} [Fintype X]

/-- **One group element at each site, as an integral over the quaternions.** -/
theorem integral_sites {β : ℝ} (hβ : 0 < β) {F : (X → SUN 2) → ℝ} (hF : Measurable F) :
    ∫ x : X → ℍ[ℝ], (∏ i, wt β (x i)) * F (fun i => rt (x i)) = gam β ^ Fintype.card X * ∫ g, F g ∂Measure.pi fun _ : X => sunHaar 2 := by
  have := isFinite_rad hβ
  have hD : Measurable fun x => ENNReal.ofReal (wt β x) := (continuous_wt β).measurable.ennreal_ofReal
  have hsf : IsFiniteMeasure ((volume : Measure ℍ[ℝ]).withDensity fun x => ENNReal.ofReal (wt β x)) := isFinite_rad hβ
  have h1 : Measure.pi (fun _ : X => rad β) = (volume : Measure (X → ℍ[ℝ])).withDensity fun x => ENNReal.ofReal (∏ i, wt β (x i)) := by
    unfold rad
    rw [pi_dens volume hD]
    simp only [ENNReal.ofReal_prod_of_nonneg fun i _ => (wt_pos β _).le]
    rfl
  have h2 := pi_map_smul (κ := X) measurable_rt (map_rad hβ)
  have hrt : Measurable fun (x : X → ℍ[ℝ]) i => rt (x i) := measurable_pi_lambda _ fun i => measurable_rt.comp (measurable_pi_apply i)
  have h3 : ∫ g, F g ∂((Measure.pi fun _ : X => rad β).map fun x i => rt (x i)) = ∫ x, F (fun i => rt (x i)) ∂Measure.pi fun _ : X => rad β :=
    integral_map hrt.aemeasurable hF.aestronglyMeasurable
  have hw : Measurable fun x : X → ℍ[ℝ] => ∏ i, wt β (x i) :=
    Finset.measurable_fun_prod _ fun i _ => (continuous_wt β).measurable.comp (measurable_pi_apply i)
  rw [h2, h1, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (gam_pos hβ).le, smul_eq_mul] at h3
  rw [h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (wt_pos β _).le)]

/-- **The links of a lattice, as an integral over the quaternions.** -/
theorem integral_links {β : ℝ} (hβ : 0 < β) {F : (X → Fin 4 → SUN 2) → ℝ} (hF : Measurable F) :
    ∫ x : X → Fin 4 → ℍ[ℝ], (∏ i, ∏ μ, wt β (x i μ)) * F (fun i μ => rt (x i μ)) =
      gam β ^ (4 * Fintype.card X) * ∫ U, F U ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar 2 := by
  have := isFinite_rad hβ
  have hD : Measurable fun x => ENNReal.ofReal (wt β x) := (continuous_wt β).measurable.ennreal_ofReal
  have hsf : IsFiniteMeasure ((volume : Measure ℍ[ℝ]).withDensity fun x => ENNReal.ofReal (wt β x)) := isFinite_rad hβ
  have hw1 : Measurable fun x : Fin 4 → ℍ[ℝ] => ∏ i, wt β (x i) :=
    Finset.measurable_fun_prod _ fun i _ => (continuous_wt β).measurable.comp (measurable_pi_apply i)
  have h1 : Measure.pi (fun _ : Fin 4 => rad β) = (volume : Measure (Fin 4 → ℍ[ℝ])).withDensity fun x => ENNReal.ofReal (∏ i, wt β (x i)) := by
    unfold rad
    rw [pi_dens volume hD]
    simp only [ENNReal.ofReal_prod_of_nonneg fun i _ => (wt_pos β _).le]
    rfl
  have hsf2 : IsFiniteMeasure ((volume : Measure (Fin 4 → ℍ[ℝ])).withDensity fun x => ENNReal.ofReal (∏ i, wt β (x i))) := by rw [← h1]; infer_instance
  have h1' : Measure.pi (fun _ : X => Measure.pi fun _ : Fin 4 => rad β) =
      (volume : Measure (X → Fin 4 → ℍ[ℝ])).withDensity fun x => ENNReal.ofReal (∏ i, ∏ μ, wt β (x i μ)) := by
    rw [h1, pi_dens volume hw1.ennreal_ofReal]
    simp only [ENNReal.ofReal_prod_of_nonneg fun i _ => Finset.prod_nonneg fun μ _ => (wt_pos β _).le]
    rfl
  have hr1 : Measurable fun (x : Fin 4 → ℍ[ℝ]) i => rt (x i) := measurable_pi_lambda _ fun i => measurable_rt.comp (measurable_pi_apply i)
  have h2 := pi_map_smul (κ := X) hr1 (pi_map_smul (κ := Fin 4) measurable_rt (map_rad hβ))
  have hrt : Measurable fun (x : X → Fin 4 → ℍ[ℝ]) i μ => rt (x i μ) := measurable_pi_lambda _ fun i => hr1.comp (measurable_pi_apply i)
  have h3 : ∫ g, F g ∂((Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => rad β).map fun x i μ => rt (x i μ)) =
      ∫ x, F (fun i μ => rt (x i μ)) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => rad β :=
    integral_map hrt.aemeasurable hF.aestronglyMeasurable
  have hw : Measurable fun x : X → Fin 4 → ℍ[ℝ] => ∏ i, ∏ μ, wt β (x i μ) :=
    Finset.measurable_fun_prod _ fun i _ => hw1.comp (measurable_pi_apply i)
  rw [h2, h1', integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
  rw [ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (gam_pos hβ).le, smul_eq_mul, Fintype.card_fin, ← pow_mul] at h3
  rw [h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun μ _ => (wt_pos β _).le)]

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.integral_sites
#print axioms RH.TwistedTorus.integral_links
