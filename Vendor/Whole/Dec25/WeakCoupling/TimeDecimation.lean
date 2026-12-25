import Vendor.Whole.Dec25.WeakCoupling.BlockGap

/-!
# The exact half of a blocking step: a convolved time weight is more time slices with no spatial plaquettes between them

`linkW τ (U, V)` is the weight of the time plaquettes between two slices, the time links integrated out.

* `timeOne_conv`: with every time link `1`, the weight `τ * τ` between `U` and `V` is the integral over a slice `X` of the weight `τ` between
  `U` and `X` and between `X` and `V`.
* **`linkW_conv`**: the same for `linkW`: `linkW (convW τ)(U, V) = ∫ linkW τ (U, X) linkW τ (X, V) dX`.
* **`linkW_mkStep`**: the time plaquettes of `mkStep ω` are four time steps with the weight `ω⁴` and no spatial plaquettes on the three
  slices between.
* **`kernelW_mkStep`**: the transfer kernel of `mkStep ω` in these terms; `kerOp_linkC_mkStep`, `act_kernelW_mkStep`: as operators, `S G⁴ S`.

Used by name: `timeOne`, `sliceRotate`, `measurePreserving_sliceRotate`, `linkW_rotate_right` (`SpectralWeight/TemporalGauge.lean`).

An identity, at every weight and every side. It says nothing about the spatial plaquettes: moving them off the slices between is the
inexact half (`BondMoving.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.TransferOperator RH.SpectralWeight

variable {L : ℕ} [NeZero L]

/-- A convolution as an integral over the element between. -/
theorem convW_between (τ : PlaqWeight 2) (u v : SUN 2) :
    (convW τ).w (v * u⁻¹) = ∫ x, τ.w (x * u⁻¹) * τ.w (v * x⁻¹) ∂sunHaar 2 := by
  rw [convW_w, ← integral_inv_eq_self (fun g => τ.w g * τ.w (g⁻¹ * (v * u⁻¹))),
    ← integral_mul_right_eq_self (fun g => τ.w g⁻¹ * τ.w (g⁻¹⁻¹ * (v * u⁻¹))) v⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show τ.w (x * v⁻¹)⁻¹ * τ.w ((x * v⁻¹)⁻¹⁻¹ * (v * u⁻¹)) = _
  rw [show (x * v⁻¹)⁻¹ = v * x⁻¹ by group, show (v * x⁻¹)⁻¹ * (v * u⁻¹) = x * u⁻¹ by group, mul_comm]

theorem timeOne_conv (τ : PlaqWeight 2) (U V : SliceConfig 2 L) :
    timeOne (convW τ) (U, V) = ∫ X, timeOne τ (U, X) * timeOne τ (X, V) ∂sliceHaar 2 L := by
  have h1 : ∀ X : SliceConfig 2 L, timeOne τ (U, X) * timeOne τ (X, V) =
      ∏ x : SliceSite L, ∏ i : Fin 3, τ.w (X x i * (U x i)⁻¹) * τ.w (V x i * (X x i)⁻¹) := fun X => by
    unfold timeOne
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by rw [← Finset.prod_mul_distrib]
  simp only [h1]
  unfold sliceHaar
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun x (Y : Fin 3 → SUN 2) =>
    ∏ i : Fin 3, τ.w (Y i * (U x i)⁻¹) * τ.w (V x i * (Y i)⁻¹))]
  unfold timeOne
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i (y : SUN 2) => τ.w (y * (U x i)⁻¹) * τ.w (V x i * y⁻¹))]
  exact Finset.prod_congr rfl fun i _ => convW_between τ (U x i) (V x i)

/-- The time links rotated into the later slice. -/
theorem timeW_eq_one (τ : PlaqWeight 2) (U V : SliceConfig 2 L) (W : SliceGauge 2 L) :
    timeW τ U W V = timeOne τ (U, sliceRotate W V) := rfl

theorem timeOne_rotate (τ : PlaqWeight 2) (g : SliceGauge 2 L) (U V : SliceConfig 2 L) :
    timeOne τ (sliceRotate g U, sliceRotate g V) = timeOne τ (U, V) := by
  unfold timeOne
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← τ.conj (g x) (V x i * (U x i)⁻¹)]
  congr 1
  unfold sliceRotate
  group

theorem sliceRotate_mul (g h : SliceGauge 2 L) (U : SliceConfig 2 L) :
    sliceRotate g (sliceRotate h U) = sliceRotate (fun x => g x * h x) U := by
  funext x i
  unfold sliceRotate
  group

/-- **The time plaquettes with the weight `τ * τ` are two time steps with the weight `τ`.** -/
theorem linkW_conv (τ : PlaqWeight 2) (U V : SliceConfig 2 L) :
    linkW (convW τ) U V = ∫ X, linkW τ U X * linkW τ X V ∂sliceHaar 2 L := by
  have cOne : Continuous (timeOne (L := L) τ) := continuous_timeOne τ
  -- for one rotation `A` of the slice between
  have key : ∀ A : SliceGauge 2 L, ∫ X, timeW τ U A X * linkW τ X V ∂sliceHaar 2 L = linkW (convW τ) U V := fun A => by
    have e1 : ∀ X, linkW τ X V = linkW τ (sliceRotate A X) V := fun X => by
      rw [linkW_symm, linkW_symm τ (sliceRotate A X), linkW_rotate_right]
    have e2 : ∫ X, timeW τ U A X * linkW τ X V ∂sliceHaar 2 L = ∫ X, timeOne τ (U, X) * linkW τ X V ∂sliceHaar 2 L := by
      have hc : Continuous fun X : SliceConfig 2 L => timeOne τ (U, X) * linkW τ X V :=
        (cOne.comp (by fun_prop)).mul ((continuous_linkW τ).comp (f := fun X : SliceConfig 2 L => (X, V)) (by fun_prop))
      rw [← (measurePreserving_sliceRotate A).map_eq,
        integral_map (measurePreserving_sliceRotate A).measurable.aemeasurable hc.aestronglyMeasurable,
        (measurePreserving_sliceRotate A).map_eq]
      exact integral_congr_ae (Eventually.of_forall fun X => by simp only [timeW_eq_one, ← e1 X])
    rw [e2]
    unfold linkW
    have hc2 : Continuous fun p : SliceConfig 2 L × SliceGauge 2 L => timeOne τ (U, p.1) * timeW τ p.1 p.2 V :=
      (cOne.comp (by fun_prop)).mul ((continuous_timeW τ).comp
        (f := fun p : SliceConfig 2 L × SliceGauge 2 L => ((p.1, V), p.2)) (by fun_prop))
    simp only [← integral_const_mul]
    rw [integral_integral_swap (int_cont _ hc2)]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    show ∫ X, timeOne τ (U, X) * timeW τ X W V ∂sliceHaar 2 L = timeW (convW τ) U W V
    rw [timeW_eq_one, timeOne_conv]
    rfl
  have hc3 : Continuous fun p : SliceConfig 2 L × SliceGauge 2 L => timeW τ U p.2 p.1 * linkW τ p.1 V :=
    ((continuous_timeW τ).comp (f := fun p : SliceConfig 2 L × SliceGauge 2 L => ((U, p.1), p.2)) (by fun_prop)).mul
      ((continuous_linkW τ).comp (f := fun p : SliceConfig 2 L × SliceGauge 2 L => (p.1, V)) (by fun_prop))
  have e3 : ∀ X, linkW τ U X * linkW τ X V = ∫ A, timeW τ U A X * linkW τ X V ∂gaugeHaar 2 L := fun X => by
    rw [integral_mul_const]; rfl
  simp only [e3]
  rw [integral_integral_swap (int_cont _ hc3)]
  simp only [key, integral_const, probReal_univ, one_smul]

/-- **The time plaquettes of a Migdal–Kadanoff step are four time steps with the weight `ω⁴`.** -/
theorem linkW_mkStep (ω : PlaqWeight 2) (U V : SliceConfig 2 L) :
    linkW (mkStep ω) U V = ∫ Y, (∫ X, linkW (powW ω) U X * linkW (powW ω) X Y ∂sliceHaar 2 L) *
      (∫ X, linkW (powW ω) Y X * linkW (powW ω) X V ∂sliceHaar 2 L) ∂sliceHaar 2 L := by
  unfold mkStep
  rw [linkW_conv]
  simp only [linkW_conv]

/-- **The transfer kernel of a Migdal–Kadanoff step.** Left: one time step; every time plaquette and every spatial plaquette has the weight
`mkStep ω` (the spatial ones shared by the two steps next to their slice, a square root each). Right: four time steps; every time plaquette
has the weight `ω⁴`, the spatial plaquettes of the two end slices have the square root of `mkStep ω` as on the left, and the spatial
plaquettes of the three slices between have the weight `1`. -/
theorem kernelW_mkStep (ω : PlaqWeight 2) (U V : SliceConfig 2 L) :
    kernelW (mkStep ω) L (U, V) = sliceW (mkStep ω) U *
      (∫ Y, (∫ X, linkW (powW ω) U X * linkW (powW ω) X Y ∂sliceHaar 2 L) *
        (∫ X, linkW (powW ω) Y X * linkW (powW ω) X V ∂sliceHaar 2 L) ∂sliceHaar 2 L) * sliceW (mkStep ω) V := by
  rw [kernelW_apply, linkW_mkStep]

/-- The kernel of the time plaquettes alone. -/
def linkC (τ : PlaqWeight 2) (L : ℕ) [NeZero L] : C(SliceConfig 2 L × SliceConfig 2 L, ℝ) :=
  ⟨fun p => linkW τ p.1 p.2, continuous_linkW τ⟩

theorem linkC_conv (τ : PlaqWeight 2) : linkC (convW τ) L = comp (sliceHaar 2 L) (linkC τ L) (linkC τ L) := by
  ext ⟨U, V⟩; exact linkW_conv τ U V

/-- **The operator of the time plaquettes of a Migdal–Kadanoff step is the fourth power** of the one with the weight `ω⁴`. -/
theorem kerOp_linkC_mkStep (ω : PlaqWeight 2) :
    kerOp (sliceHaar 2 L) (linkC (mkStep ω) L) = kerOp (sliceHaar 2 L) (linkC (powW ω) L) ^ 4 := by
  unfold mkStep
  rw [linkC_conv, kerOp_comp, linkC_conv, kerOp_comp]
  rfl

/-- **`transferW` of a Migdal–Kadanoff step**: `S G⁴ S`, with `S` the multiplication by the half weights of the spatial plaquettes of `mkStep ω`
and `G` the step of the time plaquettes with the weight `ω⁴`. Stated on continuous functions. -/
theorem act_kernelW_mkStep (ω : PlaqWeight 2) (b : C(SliceConfig 2 L, ℝ)) :
    act (sliceHaar 2 L) (kernelW (mkStep ω) L) b =
      sC (mkStep ω) L * act (sliceHaar 2 L) (linkC (mkStep ω) L) (sC (mkStep ω) L * b) := by
  ext U
  rw [ContinuousMap.mul_apply, act_apply, act_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show sliceW (mkStep ω) U * linkW (mkStep ω) U V * sliceW (mkStep ω) V * b V =
    sliceW (mkStep ω) U * (linkW (mkStep ω) U V * (sliceW (mkStep ω) V * b V))
  ring

end RH.WeakCoupling

#print axioms RH.WeakCoupling.timeOne_conv
#print axioms RH.WeakCoupling.linkW_conv
#print axioms RH.WeakCoupling.linkW_mkStep
#print axioms RH.WeakCoupling.kernelW_mkStep
#print axioms RH.WeakCoupling.kerOp_linkC_mkStep
#print axioms RH.WeakCoupling.act_kernelW_mkStep
