import Vendor.Whole.Dec23.TransferOperator.SlabWeight

/-!
# The transfer kernel of the 4D lattice for a general plaquette weight

`RH.TransferOperator` (`Vendor/Whole/Dec23/TransferOperator/`) builds the time transfer kernel of the 4D lattice for Wilson's
weight `e^{-β (1 - Re tr U/N)}`. Here the plaquette carries any weight `w : SU(N) → ℝ` that is continuous, a class function,
invariant under inversion, with `0 < c ≤ w ≤ 1` (`PlaqWeight`).

* `kernelW w L (U, V) = ∏_{plaq of U} √w · (∫ ∏_{time plaq} w dW) · ∏_{plaq of V} √w`: the spatial plaquettes of a slice are
  shared by the two steps next to it.
* `kernelW_symm`, `kernelW_ge`: it is symmetric and at least a positive constant.
* `wilson N β`: Wilson's weight as a `PlaqWeight` with `c = e^{-2β}`; **`kernelW_wilson`**: its kernel is the tree's
  `transferKernel N L β`. So the general theory is the tree's 4D theory with the weight as a parameter.

Used by name: `slicePlaquette`, `timePlaquette`, `sliceHaar`, `gaugeHaar`, `gaugeHaar_inv`, `invEquiv`, `pl1`, `pl2`,
`sum_planes`, `plaq_conj`, `plaq_inv`, `plaq_nonneg`, `plaq_le_two`, `transferKernel`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter RH.TransferOperator

/-- **A plaquette weight**: a continuous class function on `SU(N)`, invariant under inversion, with values in `[c, 1]`,
`c > 0`. -/
structure PlaqWeight (N : ℕ) where
  /-- The weight of a plaquette with holonomy `g`. -/
  w : SUN N → ℝ
  cont : Continuous w
  conj : ∀ g h, w (g * h * g⁻¹) = w h
  inv : ∀ g, w g⁻¹ = w g
  /-- The lower bound. -/
  c : ℝ
  c_pos : 0 < c
  lo : ∀ g, c ≤ w g
  hi : ∀ g, w g ≤ 1

namespace PlaqWeight

variable {N : ℕ} (ω : PlaqWeight N)

theorem c_le_one : ω.c ≤ 1 := (ω.lo 1).trans (ω.hi 1)

theorem w_pos (g : SUN N) : 0 < ω.w g := ω.c_pos.trans_le (ω.lo g)

/-- Half of the weight, for the plaquettes shared by two steps. -/
def v (g : SUN N) : ℝ := Real.sqrt (ω.w g)

theorem cont_v : Continuous ω.v := Real.continuous_sqrt.comp ω.cont

theorem lo_v (g : SUN N) : ω.c ≤ ω.v g := by
  refine Real.le_sqrt_of_sq_le ?_
  have := ω.lo g
  have h1 := ω.c_le_one
  nlinarith [ω.c_pos]

theorem hi_v (g : SUN N) : ω.v g ≤ 1 := Real.sqrt_le_one.2 (ω.hi g)

theorem v_pos (g : SUN N) : 0 < ω.v g := ω.c_pos.trans_le (ω.lo_v g)

end PlaqWeight

variable {N L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-- The half weight of the spatial plaquettes of a slice. -/
def sliceW (U : SliceConfig N L) : ℝ :=
  ∏ x : SliceSite L, ∏ j : Fin 3, ω.v (slicePlaquette U x (pl1 j) (pl2 j))

/-- The weight of the plaquettes between two slices. -/
def timeW (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) : ℝ :=
  ∏ x : SliceSite L, ∏ i : Fin 3, ω.w (timePlaquette U W V x i)

theorem continuous_sliceW : Continuous (sliceW (L := L) ω) := by
  unfold sliceW slicePlaquette
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => ?_
  exact ω.cont_v.comp (by fun_prop)

theorem continuous_timeW :
    Continuous fun p : (SliceConfig N L × SliceConfig N L) × SliceGauge N L => timeW ω p.1.1 p.2 p.1.2 := by
  unfold timeW timePlaquette
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => ?_
  exact ω.cont.comp (by fun_prop)

/-- The weight of one time step with the time links integrated out. -/
def linkW (U V : SliceConfig N L) : ℝ := ∫ W, timeW ω U W V ∂gaugeHaar N L

theorem continuous_linkW : Continuous fun p : SliceConfig N L × SliceConfig N L => linkW ω p.1 p.2 := by
  unfold linkW
  have h := continuous_parametric_integral_of_continuous (μ := gaugeHaar N L) (s := Set.univ)
    (f := fun (p : SliceConfig N L × SliceConfig N L) (W : SliceGauge N L) => timeW ω p.1 W p.2)
    (continuous_timeW ω) isCompact_univ
  simpa using h

/-- **The transfer kernel of the 4D lattice with the plaquette weight `ω`.** -/
def kernelW (L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => sliceW ω p.1 * linkW ω p.1 p.2 * sliceW ω p.2,
    (((continuous_sliceW ω).comp continuous_fst).mul (continuous_linkW ω)).mul
      ((continuous_sliceW ω).comp continuous_snd)⟩

theorem kernelW_apply (U V : SliceConfig N L) :
    kernelW ω L (U, V) = sliceW ω U * linkW ω U V * sliceW ω V := rfl

theorem timeW_symm (U V : SliceConfig N L) (W : SliceGauge N L) :
    timeW ω V (fun x => (W x)⁻¹) U = timeW ω U W V := by
  unfold timeW
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← ω.inv (timePlaquette U W V x i)]
  have h : (timePlaquette U W V x i)⁻¹ =
      (W x) * ((W x)⁻¹ * (U x i * W (sliceShift x i) * (V x i)⁻¹)) * (W x)⁻¹ := by
    unfold timePlaquette; group
  rw [h, ω.conj]
  congr 1
  unfold timePlaquette; group

theorem linkW_symm (U V : SliceConfig N L) : linkW ω U V = linkW ω V U := by
  unfold linkW
  rw [← gaugeHaar_inv.integral_comp' (f := invEquiv N L)]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show timeW ω U (fun x => (W x)⁻¹) V = _
  rw [timeW_symm]

/-- **The kernel is symmetric.** -/
theorem kernelW_symm (U V : SliceConfig N L) : kernelW ω L (U, V) = kernelW ω L (V, U) := by
  rw [kernelW_apply, kernelW_apply, linkW_symm]; ring

theorem sliceW_pos (U : SliceConfig N L) : 0 < sliceW ω U :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => ω.v_pos _

theorem timeW_pos (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) : 0 < timeW ω U W V :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => ω.w_pos _

theorem linkW_pos (U V : SliceConfig N L) : 0 < linkW ω U V := by
  have hc : Continuous fun W => timeW ω U W V :=
    (continuous_timeW ω).comp (f := fun W : SliceGauge N L => ((U, V), W)) (by fun_prop)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun W => (timeW_pos ω U W V).le) (x := 1) (timeW_pos ω U 1 V).ne'

theorem kernelW_pos (p : SliceConfig N L × SliceConfig N L) : 0 < kernelW ω L p :=
  mul_pos (mul_pos (sliceW_pos ω p.1) (linkW_pos ω p.1 p.2)) (sliceW_pos ω p.2)

/-- On a compact space the kernel is at least a positive constant. -/
theorem kernelW_ge (L : ℕ) [NeZero L] : ∃ c, 0 < c ∧ ∀ p, c ≤ kernelW ω L p := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig N L × SliceConfig N L))
    (kernelW ω L).continuous.continuousOn
  exact ⟨kernelW ω L p, kernelW_pos ω p, fun q => hp (Set.mem_univ q)⟩

/-! ## Wilson's weight is one of them -/

/-- **Wilson's weight** `e^{-β (1 - Re tr U/N)}`, `β ≥ 0`, with the lower bound `e^{-2β}`. -/
def wilson (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : PlaqWeight N where
  w g := Real.exp (-(β * plaq N g))
  cont := Real.continuous_exp.comp (continuous_const.mul (continuous_plaq N)).neg
  conj g h := by rw [plaq_conj]
  inv g := by rw [plaq_inv]
  c := Real.exp (-(2 * β))
  c_pos := Real.exp_pos _
  lo g := Real.exp_le_exp.2 (by nlinarith [plaq_le_two N g])
  hi g := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (plaq_nonneg N g)))

theorem wilson_v {β : ℝ} (hβ : 0 ≤ β) (g : SUN N) : (wilson N hβ).v g = Real.exp (-(β / 2 * plaq N g)) := by
  show Real.sqrt (Real.exp (-(β * plaq N g))) = _
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
  congr 1; ring

/-- **With Wilson's weight the kernel is the tree's transfer kernel.** -/
theorem kernelW_wilson {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] : kernelW (wilson N hβ) L = transferKernel N L β := by
  have hS : ∀ U : SliceConfig N L, sliceW (wilson N hβ) U = Real.exp (-(β / 2 * sliceAction U)) := fun U => by
    have h1 : sliceAction U = ∑ x : SliceSite L, ∑ j : Fin 3, plaq N (slicePlaquette U x (pl1 j) (pl2 j)) :=
      Finset.sum_congr rfl fun x _ => sum_planes fun i j => plaq N (slicePlaquette U x i j)
    unfold sliceW
    simp only [wilson_v, ← Real.exp_sum]
    rw [h1]
    simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  have hT : ∀ U W V, timeW (L := L) (wilson N hβ) U W V = Real.exp (-(β * timeAction U W V)) := fun U W V => by
    show ∏ x : SliceSite L, ∏ i : Fin 3, Real.exp (-(β * plaq N (timePlaquette U W V x i))) = _
    simp only [← Real.exp_sum]
    unfold timeAction
    simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  ext ⟨U, V⟩
  rw [kernelW_apply, transferKernel_apply, hS, hS]
  unfold linkW linkKernel
  simp only [hT]

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.kernelW_symm
#print axioms RH.HurwitzGauge.kernelW_ge
#print axioms RH.HurwitzGauge.kernelW_wilson
