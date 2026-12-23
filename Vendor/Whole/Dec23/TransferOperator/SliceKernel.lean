import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The transfer kernel of the 4D Wilson lattice

The lattice is `LatticeSite L = (ℤ/L)⁴` with links in `SU(N)` and the Wilson action `wilsonAction N L β` of
`Statements.lean`. Time is the coordinate `0`; a time slice carries the spatial links of `(ℤ/L)³`.

* `sliceAction U`: the action density of the spatial plaquettes of a slice.
* `timeAction U W V`: the action density of the plaquettes between a slice `U` and the next slice `V`, with the time
  links `W` between them.
* `linkKernel β U V = ∫ exp(-β timeAction U W V) dW`: the time links integrated out over Haar measure.
* `transferKernel β (U, V) = exp(-β sliceAction U / 2) linkKernel β U V exp(-β sliceAction V / 2)`.

Proved: continuity, `0 < transferKernel`, `transferKernel ≤ 1` for `β ≥ 0`, symmetry (`transferKernel_symm`, from the
inversion invariance of Haar measure and `Re tr g⁻¹ = Re tr g`), and invariance under a gauge transformation of either
slice alone (`transferKernel_gauge_left`, `transferKernel_gauge_right`: Gauss's law).

Why it is here: this is the kernel of the time transfer operator, whose spectral ratio is the lattice mass gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory StatementsV3

/-- A site of a time slice, `(ℤ/L)³`. -/
abbrev SliceSite (L : ℕ) : Type := Fin 3 → ZMod L

/-- The spatial links of a time slice. -/
abbrev SliceConfig (N L : ℕ) : Type := SliceSite L → Fin 3 → SUN N

/-- The time links between two slices; also a gauge transformation of a slice. -/
abbrev SliceGauge (N L : ℕ) : Type := SliceSite L → SUN N

instance (L : ℕ) [NeZero L] : Countable (SliceSite L) := inferInstance
instance (N L : ℕ) [NeZero L] : BorelSpace (SliceConfig N L) := inferInstance
instance (N L : ℕ) [NeZero L] : BorelSpace (SliceGauge N L) := inferInstance
instance (N L : ℕ) [NeZero L] : SecondCountableTopology (SliceConfig N L) := inferInstance
instance (N L : ℕ) [NeZero L] : SecondCountableTopology (SliceGauge N L) := inferInstance

/-- The neighbour of a slice site in the direction `i`. -/
def sliceShift {L : ℕ} (x : SliceSite L) (i : Fin 3) : SliceSite L := x + Pi.single i 1

/-- `1 - Re tr g / N`, the Wilson density of one plaquette with holonomy `g`. -/
noncomputable def plaq (N : ℕ) (g : SUN N) : ℝ := 1 - (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / (N : ℝ)

theorem continuous_plaq (N : ℕ) : Continuous (plaq N) :=
  continuous_const.sub ((Complex.continuous_re.comp continuous_subtype_val.matrix_trace).div_const _)

theorem plaq_nonneg (N : ℕ) (g : SUN N) : 0 ≤ plaq N g := by
  have h := (abs_le.1 (abs_re_trace_le g)).2
  have : (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / (N : ℝ) ≤ 1 := div_le_one_of_le₀ h (Nat.cast_nonneg N)
  unfold plaq
  linarith

theorem plaq_conj (N : ℕ) (g h : SUN N) : plaq N (g * h * g⁻¹) = plaq N h := by
  unfold plaq
  rw [trace_conj_SUN]

theorem plaq_mul_comm (N : ℕ) (g h : SUN N) : plaq N (g * h) = plaq N (h * g) := by
  have := plaq_conj N g (h * g)
  rwa [show g * (h * g) * g⁻¹ = g * h by group] at this

theorem plaq_inv (N : ℕ) (g : SUN N) : plaq N g⁻¹ = plaq N g := by
  unfold plaq
  have h : ((g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) = star (g : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

variable {N L : ℕ}

/-- The holonomy of the spatial plaquette at `x` in the directions `i`, `j`. -/
def slicePlaquette (U : SliceConfig N L) (x : SliceSite L) (i j : Fin 3) : SUN N :=
  U x i * U (sliceShift x i) j * (U (sliceShift x j) i)⁻¹ * (U x j)⁻¹

/-- The holonomy of the plaquette at `x` in the time direction and the direction `i`, between the slices `U` and `V`. -/
def timePlaquette (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) (x : SliceSite L) (i : Fin 3) :
    SUN N :=
  W x * V x i * (W (sliceShift x i))⁻¹ * (U x i)⁻¹

variable [NeZero L]

/-- The action density of the spatial plaquettes of a slice. -/
noncomputable def sliceAction (U : SliceConfig N L) : ℝ :=
  ∑ x : SliceSite L, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), plaq N (slicePlaquette U x i j)

/-- The action density of the plaquettes between two slices. -/
noncomputable def timeAction (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) : ℝ :=
  ∑ x : SliceSite L, ∑ i : Fin 3, plaq N (timePlaquette U W V x i)

theorem sliceAction_nonneg (U : SliceConfig N L) : 0 ≤ sliceAction U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _

theorem timeAction_nonneg (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) : 0 ≤ timeAction U W V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _

theorem continuous_sliceAction : Continuous (sliceAction (N := N) (L := L)) := by
  unfold sliceAction slicePlaquette
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_plaq N).comp (by fun_prop)

theorem continuous_timeAction :
    Continuous fun p : (SliceConfig N L × SliceConfig N L) × SliceGauge N L => timeAction p.1.1 p.2 p.1.2 := by
  unfold timeAction timePlaquette
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
  exact (continuous_plaq N).comp (by fun_prop)

/-! ## Haar measure on a slice -/

/-- Product Haar measure on the spatial links of a slice. -/
noncomputable def sliceHaar (N L : ℕ) [NeZero L] : Measure (SliceConfig N L) :=
  Measure.pi fun _ : SliceSite L => Measure.pi fun _ : Fin 3 => sunHaar N

/-- Product Haar measure on the time links between two slices. -/
noncomputable def gaugeHaar (N L : ℕ) [NeZero L] : Measure (SliceGauge N L) :=
  Measure.pi fun _ : SliceSite L => sunHaar N

instance : IsProbabilityMeasure (sliceHaar N L) := by unfold sliceHaar; infer_instance
instance : IsProbabilityMeasure (gaugeHaar N L) := by unfold gaugeHaar; infer_instance
instance : (sliceHaar N L).IsOpenPosMeasure := by unfold sliceHaar; infer_instance
instance : (gaugeHaar N L).IsOpenPosMeasure := by unfold gaugeHaar; infer_instance

theorem gaugeHaar_inv : MeasurePreserving (fun W : SliceGauge N L => fun x => (W x)⁻¹) (gaugeHaar N L) (gaugeHaar N L) :=
  measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) fun _ => Measure.measurePreserving_inv (sunHaar N)

theorem gaugeHaar_mul_left (g : SliceGauge N L) :
    MeasurePreserving (fun W : SliceGauge N L => fun x => g x * W x) (gaugeHaar N L) (gaugeHaar N L) :=
  measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) fun x => measurePreserving_mul_left (sunHaar N) (g x)

theorem gaugeHaar_mul_right (g : SliceGauge N L) :
    MeasurePreserving (fun W : SliceGauge N L => fun x => W x * g x) (gaugeHaar N L) (gaugeHaar N L) :=
  measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) fun x => measurePreserving_mul_right (sunHaar N) (g x)

/-- The inversion of the time links, as a measurable equivalence. -/
def invEquiv (N L : ℕ) [NeZero L] : SliceGauge N L ≃ᵐ SliceGauge N L where
  toFun W x := (W x)⁻¹
  invFun W x := (W x)⁻¹
  left_inv W := by funext x; exact inv_inv _
  right_inv W := by funext x; exact inv_inv _
  measurable_toFun := gaugeHaar_inv.measurable
  measurable_invFun := gaugeHaar_inv.measurable

/-- Left translation of the time links, as a measurable equivalence. -/
def leftEquiv (g : SliceGauge N L) : SliceGauge N L ≃ᵐ SliceGauge N L where
  toFun W x := g x * W x
  invFun W x := (g x)⁻¹ * W x
  left_inv W := by funext x; simp
  right_inv W := by funext x; simp
  measurable_toFun := (gaugeHaar_mul_left g).measurable
  measurable_invFun := (gaugeHaar_mul_left fun x => (g x)⁻¹).measurable

/-- Right translation of the time links, as a measurable equivalence. -/
def rightEquiv (g : SliceGauge N L) : SliceGauge N L ≃ᵐ SliceGauge N L where
  toFun W x := W x * g x
  invFun W x := W x * (g x)⁻¹
  left_inv W := by funext x; simp
  right_inv W := by funext x; simp
  measurable_toFun := (gaugeHaar_mul_right g).measurable
  measurable_invFun := (gaugeHaar_mul_right fun x => (g x)⁻¹).measurable

/-! ## The kernel -/

/-- The kernel of one time step with the time links integrated out. -/
noncomputable def linkKernel (β : ℝ) (U V : SliceConfig N L) : ℝ :=
  ∫ W, Real.exp (-(β * timeAction U W V)) ∂gaugeHaar N L

theorem continuous_linkIntegrand (β : ℝ) :
    Continuous fun p : (SliceConfig N L × SliceConfig N L) × SliceGauge N L =>
      Real.exp (-(β * timeAction p.1.1 p.2 p.1.2)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_timeAction).neg

theorem continuous_linkKernel (β : ℝ) :
    Continuous fun p : SliceConfig N L × SliceConfig N L => linkKernel β p.1 p.2 := by
  unfold linkKernel
  have h := continuous_parametric_integral_of_continuous (μ := gaugeHaar N L) (s := Set.univ)
    (f := fun (p : SliceConfig N L × SliceConfig N L) (W : SliceGauge N L) =>
      Real.exp (-(β * timeAction p.1 W p.2))) (continuous_linkIntegrand β) isCompact_univ
  simpa using h

theorem integrable_linkIntegrand (β : ℝ) (U V : SliceConfig N L) :
    Integrable (fun W => Real.exp (-(β * timeAction U W V))) (gaugeHaar N L) :=
  ((continuous_linkIntegrand β).comp (Continuous.prodMk_right (U, V))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem linkKernel_pos (β : ℝ) (U V : SliceConfig N L) : 0 < linkKernel β U V :=
  integral_exp_pos (integrable_linkIntegrand β U V)

theorem linkKernel_le_one {β : ℝ} (hβ : 0 ≤ β) (U V : SliceConfig N L) : linkKernel β U V ≤ 1 := by
  have h : linkKernel β U V ≤ ∫ _W, (1 : ℝ) ∂gaugeHaar N L :=
    integral_mono (integrable_linkIntegrand β U V) (integrable_const _) fun W =>
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (timeAction_nonneg U W V)))
  simpa using h

theorem timeAction_symm (U V : SliceConfig N L) (W : SliceGauge N L) :
    timeAction V (fun x => (W x)⁻¹) U = timeAction U W V := by
  unfold timeAction
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← plaq_inv N (timePlaquette U W V x i)]
  have h : (timePlaquette U W V x i)⁻¹ =
      (W x) * ((W x)⁻¹ * (U x i * W (sliceShift x i) * (V x i)⁻¹)) * (W x)⁻¹ := by
    unfold timePlaquette; group
  rw [h, plaq_conj]
  congr 1
  unfold timePlaquette; group

theorem linkKernel_symm (β : ℝ) (U V : SliceConfig N L) : linkKernel β U V = linkKernel β V U := by
  unfold linkKernel
  rw [← gaugeHaar_inv.integral_comp' (f := invEquiv N L)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show Real.exp (-(β * timeAction U (fun x => (W x)⁻¹) V)) = _
  rw [timeAction_symm]

/-- A gauge transformation of a slice: `U(x, i) ↦ g(x) U(x, i) g(x + e_i)⁻¹`. -/
def sliceRotate (g : SliceGauge N L) (U : SliceConfig N L) : SliceConfig N L :=
  fun x i => g x * U x i * (g (sliceShift x i))⁻¹

theorem slicePlaquette_rotate (g : SliceGauge N L) (U : SliceConfig N L) (x : SliceSite L) (i j : Fin 3) :
    slicePlaquette (sliceRotate g U) x i j = g x * slicePlaquette U x i j * (g x)⁻¹ := by
  have h : sliceShift (sliceShift x j) i = sliceShift (sliceShift x i) j := by
    simp only [sliceShift]; exact add_right_comm _ _ _
  simp only [slicePlaquette, sliceRotate, h]
  group

theorem sliceAction_rotate (g : SliceGauge N L) (U : SliceConfig N L) : sliceAction (sliceRotate g U) = sliceAction U := by
  unfold sliceAction
  simp only [slicePlaquette_rotate, plaq_conj]

theorem timeAction_rotate_right (g : SliceGauge N L) (U V : SliceConfig N L) (W : SliceGauge N L) :
    timeAction U W (sliceRotate g V) = timeAction U (fun x => W x * g x) V := by
  unfold timeAction
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [timePlaquette, sliceRotate]
  group

theorem linkKernel_gauge_right (β : ℝ) (g : SliceGauge N L) (U V : SliceConfig N L) :
    linkKernel β U (sliceRotate g V) = linkKernel β U V := by
  unfold linkKernel
  simp only [timeAction_rotate_right]
  exact (gaugeHaar_mul_right g).integral_comp' (f := rightEquiv g) fun W => Real.exp (-(β * timeAction U W V))

/-- **The transfer kernel of the 4D Wilson lattice**, as a continuous function of a pair of slices. -/
noncomputable def transferKernel (N L : ℕ) [NeZero L] (β : ℝ) : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => Real.exp (-(β / 2 * sliceAction p.1)) * linkKernel β p.1 p.2 * Real.exp (-(β / 2 * sliceAction p.2)),
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_sliceAction.comp continuous_fst)).neg).mul
      (continuous_linkKernel β)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_sliceAction.comp continuous_snd)).neg)⟩

theorem transferKernel_apply (β : ℝ) (U V : SliceConfig N L) :
    transferKernel N L β (U, V) =
      Real.exp (-(β / 2 * sliceAction U)) * linkKernel β U V * Real.exp (-(β / 2 * sliceAction V)) := rfl

theorem transferKernel_pos (β : ℝ) (U V : SliceConfig N L) : 0 < transferKernel N L β (U, V) :=
  mul_pos (mul_pos (Real.exp_pos _) (linkKernel_pos β U V)) (Real.exp_pos _)

theorem transferKernel_le_one {β : ℝ} (hβ : 0 ≤ β) (U V : SliceConfig N L) : transferKernel N L β (U, V) ≤ 1 := by
  have he : ∀ U : SliceConfig N L, Real.exp (-(β / 2 * sliceAction U)) ≤ 1 := fun U =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sliceAction_nonneg U)))
  rw [transferKernel_apply]
  exact mul_le_one₀ (mul_le_one₀ (he U) (linkKernel_pos β U V).le (linkKernel_le_one hβ U V)) (Real.exp_pos _).le (he V)

/-- **The transfer kernel is symmetric.** -/
theorem transferKernel_symm (β : ℝ) (U V : SliceConfig N L) :
    transferKernel N L β (U, V) = transferKernel N L β (V, U) := by
  rw [transferKernel_apply, transferKernel_apply, linkKernel_symm]
  ring

/-- **Gauss's law**: the kernel does not see a gauge transformation of the second slice. -/
theorem transferKernel_gauge_right (β : ℝ) (g : SliceGauge N L) (U V : SliceConfig N L) :
    transferKernel N L β (U, sliceRotate g V) = transferKernel N L β (U, V) := by
  rw [transferKernel_apply, transferKernel_apply, linkKernel_gauge_right, sliceAction_rotate]

/-- **Gauss's law**: the kernel does not see a gauge transformation of the first slice. -/
theorem transferKernel_gauge_left (β : ℝ) (g : SliceGauge N L) (U V : SliceConfig N L) :
    transferKernel N L β (sliceRotate g U, V) = transferKernel N L β (U, V) := by
  rw [transferKernel_symm, transferKernel_gauge_right, transferKernel_symm]

end RH.TransferOperator
