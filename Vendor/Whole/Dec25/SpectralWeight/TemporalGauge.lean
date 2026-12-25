import Vendor.Whole.Dec25.HurwitzGauge.WeightGap

/-!
# The transfer kernel of a general plaquette weight with the time links rotated away

`kernelW ω L (U, V)` integrates the time links between the slices `U` and `V`. A time link can be rotated into the second slice,
so on functions that a gauge rotation of the slice leaves unchanged the operator is the one of the kernel with every time link
equal to `1`:

* `kernelT ω L (U, V) = S(U) · ∏ w(V_l U_l⁻¹) · S(V)`, `S` the product of the half weights of the spatial plaquettes.
* `act_kernelW_rotate`: `act K b` is gauge invariant for every `b`. **`act_kernelT`**: for a gauge invariant `b`,
  `act kernelT b = act kernelW b`.
* `kernelS ω L (U, V) = ∏ w(V_l U_l⁻¹) · S(V)²`: one step with the full weight of the spatial plaquettes of the slice it enters;
  **`act_kernelS`**: `act kernelT (S b) = S · act kernelS b`.
* `eigen_kernelS`: an eigenfunction `f` of `kernelW` with eigenvalue `κ ≠ 0` gives the eigenfunction `f/S` of `kernelS`.

A link of the slab then has two time neighbours and twelve spatial ones, `14` in place of `18`.

Used by name: `kernelW`, `sliceW`, `timeW`, `linkW` (`HurwitzGauge/WeightKernel.lean`); `sliceRotate`, `slicePlaquette_rotate`,
`gaugeHaar_mul_right`, `rightEquiv`, `act`, `act_apply` (`Dec23/TransferOperator/`). The argument for `act_kernelW_rotate` is that of
`RH.CentreFlux.transfer_gauge` (`Dec24/CentreFlux/GaussVacuum.lean`), there for Wilson's weight.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge

variable {N L : ℕ} [NeZero L] (ω : PlaqWeight N)

theorem int_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Rotations -/

theorem continuous_sliceRotate :
    Continuous fun p : SliceGauge N L × SliceConfig N L => sliceRotate p.1 p.2 := by
  unfold sliceRotate; fun_prop

theorem continuous_rotate_swap :
    Continuous fun p : SliceConfig N L × SliceGauge N L => sliceRotate p.2 p.1 := by
  unfold sliceRotate; fun_prop

/-- A gauge rotation preserves the product Haar measure of the slice. -/
theorem measurePreserving_sliceRotate (g : SliceGauge N L) :
    MeasurePreserving (fun U : SliceConfig N L => sliceRotate g U) (sliceHaar N L) (sliceHaar N L) := by
  refine measurePreserving_pi (fun _ => Measure.pi fun _ : Fin 3 => sunHaar N) (fun _ => Measure.pi fun _ : Fin 3 => sunHaar N)
    (f := fun x (u : Fin 3 → SUN N) i => g x * u i * (g (sliceShift x i))⁻¹) fun x => ?_
  exact measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N)
    (f := fun i (u : SUN N) => g x * u * (g (sliceShift x i))⁻¹) fun i =>
      (measurePreserving_mul_right (sunHaar N) _).comp (measurePreserving_mul_left (sunHaar N) (g x))

theorem v_conj (g h : SUN N) : ω.v (g * h * g⁻¹) = ω.v h := by unfold PlaqWeight.v; rw [ω.conj]

theorem sliceW_rotate (g : SliceGauge N L) (U : SliceConfig N L) : sliceW ω (sliceRotate g U) = sliceW ω U := by
  unfold sliceW
  simp only [slicePlaquette_rotate, v_conj]

theorem timeW_rotate_right (g : SliceGauge N L) (U V : SliceConfig N L) (W : SliceGauge N L) :
    timeW ω U W (sliceRotate g V) = timeW ω U (fun x => W x * g x) V := by
  unfold timeW
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp only [timePlaquette, sliceRotate]
  group

theorem linkW_rotate_right (g : SliceGauge N L) (U V : SliceConfig N L) : linkW ω U (sliceRotate g V) = linkW ω U V := by
  unfold linkW
  simp only [timeW_rotate_right]
  exact (gaugeHaar_mul_right g).integral_comp' (f := rightEquiv g) fun W => timeW ω U W V

theorem kernelW_rotate_left (g : SliceGauge N L) (U V : SliceConfig N L) :
    kernelW ω L (sliceRotate g U, V) = kernelW ω L (U, V) := by
  rw [kernelW_symm, kernelW_symm ω U V, kernelW_apply, kernelW_apply, linkW_rotate_right, sliceW_rotate]

/-! ## The kernels -/

/-- The half weights of the spatial plaquettes, as a continuous function. -/
def sC (L : ℕ) [NeZero L] : C(SliceConfig N L, ℝ) := ⟨sliceW ω, continuous_sliceW ω⟩

/-- The weight of the time plaquettes when the time links are `1`. -/
def timeOne (p : SliceConfig N L × SliceConfig N L) : ℝ := ∏ x : SliceSite L, ∏ i : Fin 3, ω.w (p.2 x i * (p.1 x i)⁻¹)

theorem timeW_one (U V : SliceConfig N L) : timeW ω U 1 V = timeOne ω (U, V) := by
  unfold timeW timeOne timePlaquette
  simp

theorem continuous_timeOne : Continuous (timeOne (L := L) ω) := by
  unfold timeOne
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => ?_
  exact ω.cont.comp (by fun_prop)

theorem timeOne_pos (p : SliceConfig N L × SliceConfig N L) : 0 < timeOne ω p :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => ω.w_pos _

/-- **The kernel with the time links equal to `1`.** -/
def kernelT (L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => sliceW ω p.1 * timeOne ω p * sliceW ω p.2,
    (((continuous_sliceW ω).comp continuous_fst).mul (continuous_timeOne ω)).mul ((continuous_sliceW ω).comp continuous_snd)⟩

/-- **The kernel of one step with the full weight of the plaquettes of the slice it enters.** -/
def kernelS (L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => timeOne ω p * sliceW ω p.2 ^ 2, (continuous_timeOne ω).mul (((continuous_sliceW ω).comp continuous_snd).pow 2)⟩

theorem kernelW_eq_average (U V : SliceConfig N L) :
    kernelW ω L (U, V) = ∫ W, kernelT ω L (U, sliceRotate W V) ∂gaugeHaar N L := by
  have h : ∀ W : SliceGauge N L, kernelT ω L (U, sliceRotate W V) = sliceW ω U * timeW ω U W V * sliceW ω V := fun W => by
    show sliceW ω U * timeOne ω (U, sliceRotate W V) * sliceW ω (sliceRotate W V) = _
    rw [← timeW_one, timeW_rotate_right, sliceW_rotate]
    simp
  simp only [h]
  rw [integral_mul_const, integral_const_mul]
  rfl

/-- `act K b` does not see a gauge rotation. -/
theorem act_kernelW_rotate (b : C(SliceConfig N L, ℝ)) (g : SliceGauge N L) (U : SliceConfig N L) :
    act (sliceHaar N L) (kernelW ω L) b (sliceRotate g U) = act (sliceHaar N L) (kernelW ω L) b U := by
  rw [act_apply, act_apply]
  simp only [kernelW_rotate_left]

/-- A kernel that is the average of `T` over a family of measure preserving maps of its second variable acts as `T` on the
functions the maps leave unchanged. -/
theorem act_of_average {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure Y) [IsProbabilityMeasure η] {r : Y → X → X}
    (hr : Continuous fun p : X × Y => r p.2 p.1) (hm : ∀ W, MeasurePreserving (r W) μ μ) {K T : C(X × X, ℝ)}
    (hK : ∀ U V, K (U, V) = ∫ W, T (U, r W V) ∂η) (b : C(X, ℝ)) (hb : ∀ W U, b (r W U) = b U) :
    act μ T b = act μ K b := by
  ext U
  rw [act_apply, act_apply]
  have hF : Continuous fun V => T (U, V) * b V := (T.continuous.comp (Continuous.prodMk_right U)).mul b.continuous
  have hc : Continuous (Function.uncurry fun (V : X) (W : Y) => T (U, r W V) * b (r W V)) := hF.comp hr
  have h2 : ∀ V, K (U, V) * b V = ∫ W, T (U, r W V) * b (r W V) ∂η := fun V => by
    simp only [hb]
    rw [integral_mul_const, ← hK]
  have h5 : ∀ W, ∫ V, T (U, r W V) * b (r W V) ∂μ = ∫ V, T (U, V) * b V ∂μ := fun W => by
    conv_rhs => rw [← (hm W).map_eq]
    exact (integral_map (hm W).measurable.aemeasurable hF.aestronglyMeasurable).symm
  simp only [h2]
  rw [integral_integral_swap (int_cont (μ.prod η) hc)]
  simp only [h5, integral_const, probReal_univ, one_smul]

attribute [local irreducible] kernelT kernelW sliceHaar gaugeHaar sliceRotate in
/-- **On gauge invariant functions the time links can be put equal to `1`.** -/
theorem act_kernelT (b : C(SliceConfig N L, ℝ)) (hb : ∀ g U, b (sliceRotate g U) = b U) :
    act (sliceHaar N L) (kernelT ω L) b = act (sliceHaar N L) (kernelW ω L) b :=
  act_of_average (X := SliceConfig N L) (Y := SliceGauge N L) (sliceHaar N L) (gaugeHaar N L) (r := sliceRotate)
    continuous_rotate_swap measurePreserving_sliceRotate (K := kernelW ω L) (T := kernelT ω L) (kernelW_eq_average ω) b hb

theorem act_kernelS (b : C(SliceConfig N L, ℝ)) :
    act (sliceHaar N L) (kernelT ω L) (sC ω L * b) = sC ω L * act (sliceHaar N L) (kernelS ω L) b := by
  ext U
  rw [ContinuousMap.mul_apply, act_apply, act_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show sliceW ω U * timeOne ω (U, V) * sliceW ω V * (sliceW ω V * b V) = sliceW ω U * (timeOne ω (U, V) * sliceW ω V ^ 2 * b V)
  ring

/-- `f/S`. -/
def overS (f : C(SliceConfig N L, ℝ)) : C(SliceConfig N L, ℝ) :=
  ⟨fun U => f U / sliceW ω U, f.continuous.div (continuous_sliceW ω) fun U => (sliceW_pos ω U).ne'⟩

theorem sC_mul_overS (f : C(SliceConfig N L, ℝ)) : sC ω L * overS ω f = f := by
  ext U
  show sliceW ω U * (f U / sliceW ω U) = f U
  exact mul_div_cancel₀ _ (sliceW_pos ω U).ne'

/-- **An eigenfunction of the transfer kernel, divided by `S`, is an eigenfunction of `kernelS`.** -/
theorem eigen_kernelS {f : C(SliceConfig N L, ℝ)} {κ : ℝ} (hκ : κ ≠ 0) (hf : act (sliceHaar N L) (kernelW ω L) f = κ • f) :
    act (sliceHaar N L) (kernelS ω L) (overS ω f) = κ • overS ω f := by
  have hinv : ∀ g U, f (sliceRotate g U) = f U := fun g U => by
    have h1 : ∀ V, f V = κ⁻¹ * act (sliceHaar N L) (kernelW ω L) f V := fun V => by
      rw [hf, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hκ]
    rw [h1, h1 U, act_kernelW_rotate]
  have h2 := act_kernelS ω (overS ω f)
  rw [sC_mul_overS, act_kernelT ω f hinv, hf] at h2
  ext U
  have h3 := congrArg (fun F : C(SliceConfig N L, ℝ) => F U) h2
  have h4 : κ * f U = sliceW ω U * act (sliceHaar N L) (kernelS ω L) (overS ω f) U := h3
  show act (sliceHaar N L) (kernelS ω L) (overS ω f) U = κ * (f U / sliceW ω U)
  have h5 := (sliceW_pos ω U).ne'
  field_simp
  linarith

/-- The steps from the constant function: `S · (act kernelS)^n 1 = (act kernelW)^n S`. -/
theorem iterate_kernelS_one (n : ℕ) :
    sC ω L * (act (sliceHaar N L) (kernelS ω L))^[n] 1 = (act (sliceHaar N L) (kernelW ω L))^[n] (sC ω L) ∧
      ∀ g U, ((act (sliceHaar N L) (kernelW ω L))^[n] (sC ω L)) (sliceRotate g U) =
        ((act (sliceHaar N L) (kernelW ω L))^[n] (sC ω L)) U := by
  induction n with
  | zero => exact ⟨mul_one _, fun g U => sliceW_rotate ω g U⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨by rw [← act_kernelS, ih.1, act_kernelT ω _ ih.2], fun g U => act_kernelW_rotate ω _ g U⟩

end RH.SpectralWeight

#print axioms RH.SpectralWeight.act_kernelT
#print axioms RH.SpectralWeight.eigen_kernelS
