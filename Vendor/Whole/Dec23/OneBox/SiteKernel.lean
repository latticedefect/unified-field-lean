import Vendor.Whole.Dec23.TransferOperator.LatticeGap

/-!
# The transfer kernel of a Wilson lattice on any finite slice

`S` is a finite set of sites with three shift maps `sh i : S → S`; a slice carries a link in `SU(N)` at each site in each of
the three directions. The definitions are those of `RH.TransferOperator` with `sh` in place of `sliceShift`, and at
`S = (ℤ/L)³` they are the same (`siteKernel_cube`).

* `sAct`, `tAct`: the action of the plaquettes in a slice, and between a slice and the next.
* `siteKernel N sh β`: the transfer kernel, with the time links integrated out over Haar measure.
* `siteKernel_symm`, `siteKernel_nonneg`: for `β ≥ 0` its operator is symmetric and positive.

Why it is here: the four-direction doubling criterion (`RH.OneBox.Box`) needs the partition function on boxes with
different sides, each a trace of powers of a positive operator in every direction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.OneBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator

/-- The links of a slice with sites `S`. -/
abbrev Links (N : ℕ) (S : Type) : Type := S → Fin 3 → SUN N

/-- The time links between two slices. -/
abbrev Rungs (N : ℕ) (S : Type) : Type := S → SUN N

section

variable {N : ℕ} {S : Type} (sh : Fin 3 → S → S)

/-- The holonomy of the plaquette of a slice at `x` in the directions `i`, `j`. -/
def sPlaq (U : Links N S) (x : S) (i j : Fin 3) : SUN N := U x i * U (sh i x) j * (U (sh j x) i)⁻¹ * (U x j)⁻¹

/-- The holonomy of the plaquette at `x` in the time direction and the direction `i`. -/
def tPlaq (U : Links N S) (W : Rungs N S) (V : Links N S) (x : S) (i : Fin 3) : SUN N :=
  W x * V x i * (W (sh i x))⁻¹ * (U x i)⁻¹

/-- The gauge transformation of a slice. -/
def turn (g : Rungs N S) (U : Links N S) : Links N S := fun x i => g x * U x i * (g (sh i x))⁻¹

variable [Fintype S]

/-- The action density of the plaquettes of a slice. -/
noncomputable def sAct (U : Links N S) : ℝ :=
  ∑ x : S, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), plaq N (sPlaq sh U x i j)

/-- The action density of the plaquettes between two slices. -/
noncomputable def tAct (U : Links N S) (W : Rungs N S) (V : Links N S) : ℝ :=
  ∑ x : S, ∑ i : Fin 3, plaq N (tPlaq sh U W V x i)

theorem sAct_nonneg (U : Links N S) : 0 ≤ sAct sh U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _

theorem tAct_nonneg (U : Links N S) (W : Rungs N S) (V : Links N S) : 0 ≤ tAct sh U W V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _

theorem continuous_sAct : Continuous (sAct (N := N) sh) := by
  unfold sAct sPlaq
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_plaq N).comp (by fun_prop)

theorem continuous_tAct :
    Continuous fun p : (Links N S × Links N S) × Rungs N S => tAct sh p.1.1 p.2 p.1.2 := by
  unfold tAct tPlaq
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
  exact (continuous_plaq N).comp (by fun_prop)

/-- Product Haar measure on the links of a slice. -/
noncomputable def linkHaar (N : ℕ) (S : Type) [Fintype S] : Measure (Links N S) :=
  Measure.pi fun _ : S => Measure.pi fun _ : Fin 3 => sunHaar N

/-- Product Haar measure on the time links. -/
noncomputable def rungHaar (N : ℕ) (S : Type) [Fintype S] : Measure (Rungs N S) := Measure.pi fun _ : S => sunHaar N

instance : IsProbabilityMeasure (linkHaar N S) := by unfold linkHaar; infer_instance
instance : IsProbabilityMeasure (rungHaar N S) := by unfold rungHaar; infer_instance

theorem rungHaar_inv : MeasurePreserving (fun W : Rungs N S => fun x => (W x)⁻¹) (rungHaar N S) (rungHaar N S) :=
  measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) fun _ => Measure.measurePreserving_inv (sunHaar N)

theorem rungHaar_mul_left (g : Rungs N S) :
    MeasurePreserving (fun W : Rungs N S => fun x => g x * W x) (rungHaar N S) (rungHaar N S) :=
  measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) fun x => measurePreserving_mul_left (sunHaar N) (g x)

/-- The inversion of the time links. -/
def rungInv (N : ℕ) (S : Type) [Fintype S] : Rungs N S ≃ᵐ Rungs N S where
  toFun W x := (W x)⁻¹
  invFun W x := (W x)⁻¹
  left_inv W := by funext x; exact inv_inv _
  right_inv W := by funext x; exact inv_inv _
  measurable_toFun := rungHaar_inv.measurable
  measurable_invFun := rungHaar_inv.measurable

/-- Left translation of the time links. -/
def rungLeft (g : Rungs N S) : Rungs N S ≃ᵐ Rungs N S where
  toFun W x := g x * W x
  invFun W x := (g x)⁻¹ * W x
  left_inv W := by funext x; simp
  right_inv W := by funext x; simp
  measurable_toFun := (rungHaar_mul_left g).measurable
  measurable_invFun := (rungHaar_mul_left fun x => (g x)⁻¹).measurable

/-! ## The kernel -/

/-- The kernel of one time step with the time links integrated out. -/
noncomputable def stepKernel (β : ℝ) (U V : Links N S) : ℝ := ∫ W, Real.exp (-(β * tAct sh U W V)) ∂rungHaar N S

theorem continuous_stepIntegrand (β : ℝ) :
    Continuous fun p : (Links N S × Links N S) × Rungs N S => Real.exp (-(β * tAct sh p.1.1 p.2 p.1.2)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_tAct sh)).neg

theorem continuous_stepKernel (β : ℝ) : Continuous fun p : Links N S × Links N S => stepKernel sh β p.1 p.2 := by
  unfold stepKernel
  have h := continuous_parametric_integral_of_continuous (μ := rungHaar N S) (s := Set.univ)
    (f := fun (p : Links N S × Links N S) (W : Rungs N S) => Real.exp (-(β * tAct sh p.1 W p.2)))
    (continuous_stepIntegrand sh β) isCompact_univ
  simpa using h

theorem tAct_symm (U V : Links N S) (W : Rungs N S) : tAct sh V (fun x => (W x)⁻¹) U = tAct sh U W V := by
  unfold tAct
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← plaq_inv N (tPlaq sh U W V x i)]
  have h : (tPlaq sh U W V x i)⁻¹ = (W x) * ((W x)⁻¹ * (U x i * W (sh i x) * (V x i)⁻¹)) * (W x)⁻¹ := by
    unfold tPlaq; group
  rw [h, plaq_conj]
  congr 1
  unfold tPlaq; group

theorem stepKernel_symm (β : ℝ) (U V : Links N S) : stepKernel sh β U V = stepKernel sh β V U := by
  unfold stepKernel
  rw [← rungHaar_inv.integral_comp' (f := rungInv N S)]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show Real.exp (-(β * tAct sh U (fun x => (W x)⁻¹) V)) = _
  rw [tAct_symm]

theorem tAct_turn_right (g : Rungs N S) (U V : Links N S) (W : Rungs N S) :
    tAct sh U W (turn sh g V) = tAct sh U (fun x => W x * g x) V := by
  unfold tAct
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [tPlaq, turn]
  group

/-- **The transfer kernel** on the slice `S`. -/
noncomputable def siteKernel (N : ℕ) (sh : Fin 3 → S → S) (β : ℝ) : C(Links N S × Links N S, ℝ) :=
  ⟨fun p => Real.exp (-(β / 2 * sAct sh p.1)) * stepKernel sh β p.1 p.2 * Real.exp (-(β / 2 * sAct sh p.2)),
    ((Real.continuous_exp.comp (continuous_const.mul ((continuous_sAct sh).comp continuous_fst)).neg).mul
      (continuous_stepKernel sh β)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_sAct sh).comp continuous_snd)).neg)⟩

theorem siteKernel_apply (β : ℝ) (U V : Links N S) :
    siteKernel N sh β (U, V) =
      Real.exp (-(β / 2 * sAct sh U)) * stepKernel sh β U V * Real.exp (-(β / 2 * sAct sh V)) := rfl

/-- **The transfer kernel is symmetric.** -/
theorem siteKernel_symm (β : ℝ) (U V : Links N S) : siteKernel N sh β (U, V) = siteKernel N sh β (V, U) := by
  rw [siteKernel_apply, siteKernel_apply, stepKernel_symm]
  ring

/-! ## Positivity -/

/-- The real and imaginary parts of the link matrices of a turned slice, scaled by `√(β/N)`. -/
noncomputable def feat (β : ℝ) (j : S × Fin 3 × Fin N × Fin N × Bool) (y : Rungs N S × Links N S) : ℝ :=
  Real.sqrt (β / N) * (if j.2.2.2.2 then ((turn sh y.1 y.2 j.1 j.2.1 : Matrix (Fin N) (Fin N) ℂ) j.2.2.1 j.2.2.2.1).re
    else ((turn sh y.1 y.2 j.1 j.2.1 : Matrix (Fin N) (Fin N) ℂ) j.2.2.1 j.2.2.2.1).im)

theorem continuous_feat (β : ℝ) (j : S × Fin 3 × Fin N × Fin N × Bool) : Continuous (feat (N := N) sh β j) := by
  have h : Continuous fun y : Rungs N S × Links N S =>
      (turn sh y.1 y.2 j.1 j.2.1 : Matrix (Fin N) (Fin N) ℂ) j.2.2.1 j.2.2.2.1 := by
    have h1 : Continuous fun y : Rungs N S × Links N S => turn sh y.1 y.2 j.1 j.2.1 := by
      unfold turn; fun_prop
    exact (continuous_subtype_val.comp h1).matrix_elem _ _
  unfold feat
  refine continuous_const.mul ?_
  split_ifs
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

theorem abs_feat_le (β : ℝ) (j : S × Fin 3 × Fin N × Fin N × Bool) (y : Rungs N S × Links N S) :
    |feat sh β j y| ≤ Real.sqrt (β / N) := by
  have hn := entry_norm_bound_of_unitary (turn sh y.1 y.2 j.1 j.2.1).2.1 j.2.2.1 j.2.2.2.1
  unfold feat
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans hn
  · exact (Complex.abs_im_le_norm _).trans hn

/-- The time links between two slices can be turned away: only `A⁻¹ B` is left. -/
theorem tAct_turn (A B : Rungs N S) (U V : Links N S) :
    tAct sh (turn sh A U) (fun _ => 1) (turn sh B V) = tAct sh U (fun x => (A x)⁻¹ * B x) V := by
  rw [tAct_turn_right, ← tAct_symm, tAct_turn_right, ← tAct_symm]
  congr 1
  funext x
  simp

theorem exp_tAct_eq {β : ℝ} (hβ : 0 ≤ β) (A B : Rungs N S) (U V : Links N S) :
    Real.exp (-(β * tAct sh U (fun x => (A x)⁻¹ * B x) V)) =
      Real.exp (-(β * (Fintype.card S * 3))) * Real.exp (∑ j, feat (N := N) sh β j (A, U) * feat sh β j (B, V)) := by
  rw [← tAct_turn, ← Real.exp_add]
  refine congrArg Real.exp ?_
  have hsq : Real.sqrt (β / N) * Real.sqrt (β / N) = β / N := Real.mul_self_sqrt (div_nonneg hβ (Nat.cast_nonneg N))
  have hJ : ∑ j, feat (N := N) sh β j (A, U) * feat sh β j (B, V) =
      ∑ x : S, ∑ i : Fin 3, β / N *
        (Matrix.trace ((turn sh B V x i * (turn sh A U x i)⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)).re := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    rw [re_trace_mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_bool]
    simp only [feat, if_true, Bool.false_eq_true, if_false]
    linear_combination (((turn sh A U x i : Matrix (Fin N) (Fin N) ℂ) a b).re *
      ((turn sh B V x i : Matrix (Fin N) (Fin N) ℂ) a b).re +
      ((turn sh A U x i : Matrix (Fin N) (Fin N) ℂ) a b).im *
      ((turn sh B V x i : Matrix (Fin N) (Fin N) ℂ) a b).im) * hsq
  have hT : β * tAct sh (turn sh A U) (fun _ => 1) (turn sh B V) =
      ∑ x : S, ∑ i : Fin 3, (β - β / N *
        (Matrix.trace ((turn sh B V x i * (turn sh A U x i)⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)).re) := by
    unfold tAct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : tPlaq sh (turn sh A U) (fun _ => 1) (turn sh B V) x i = turn sh B V x i * (turn sh A U x i)⁻¹ := by
      unfold tPlaq; group
    rw [this]
    unfold plaq
    ring
  rw [hT, hJ]
  simp only [Finset.sum_sub_distrib]
  simp
  ring

/-- The kernel of one time step between two turned slices. -/
noncomputable def turnKernel (β : ℝ) (y z : Rungs N S × Links N S) : ℝ :=
  Real.exp (-(β * tAct sh y.2 (fun x => (y.1 x)⁻¹ * z.1 x) z.2))

theorem continuous_turnKernel (β : ℝ) :
    Continuous fun p : (Rungs N S × Links N S) × (Rungs N S × Links N S) => turnKernel sh β p.1 p.2 :=
  (continuous_stepIntegrand sh β).comp
    (f := fun p : (Rungs N S × Links N S) × (Rungs N S × Links N S) =>
      ((p.1.2, p.2.2), fun x => (p.1.1 x)⁻¹ * p.2.1 x)) (by fun_prop)

theorem norm_turnKernel_le {β : ℝ} (hβ : 0 ≤ β) (y z : Rungs N S × Links N S) : ‖turnKernel sh β y z‖ ≤ 1 := by
  unfold turnKernel
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (tAct_nonneg _ _ _ _)))

theorem turnForm_nonneg {β : ℝ} (hβ : 0 ≤ β) {G : Rungs N S × Links N S → ℝ}
    (hG : Integrable G ((rungHaar N S).prod (linkHaar N S))) :
    0 ≤ ∫ p, turnKernel sh β p.1 p.2 * (G p.1 * G p.2)
      ∂(((rungHaar N S).prod (linkHaar N S)).prod ((rungHaar N S).prod (linkHaar N S))) := by
  have h := exp_form_nonneg ((rungHaar N S).prod (linkHaar N S)) (feat (N := N) sh β)
    (fun j => (continuous_feat sh β j).measurable) (abs_feat_le sh β) hG
  have he : ∀ p : (Rungs N S × Links N S) × (Rungs N S × Links N S),
      turnKernel sh β p.1 p.2 * (G p.1 * G p.2) = Real.exp (-(β * (Fintype.card S * 3))) *
        (Real.exp (∑ j, feat (N := N) sh β j p.1 * feat sh β j p.2) * (G p.1 * G p.2)) := fun p => by
    have h1 : turnKernel sh β p.1 p.2 = _ := exp_tAct_eq sh hβ p.1.1 p.2.1 p.1.2 p.2.2
    rw [h1, mul_assoc]
  simp only [he]
  rw [integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le h

theorem integral_turnKernel_rungs (β : ℝ) (A : Rungs N S) (U V : Links N S) :
    ∫ W, turnKernel sh β (A, U) (W, V) ∂rungHaar N S = stepKernel sh β U V :=
  (rungHaar_mul_left fun x => (A x)⁻¹).integral_comp' (f := rungLeft fun x => (A x)⁻¹)
    fun W => Real.exp (-(β * tAct sh U W V))

theorem integrable_turnKernel {β : ℝ} (hβ : 0 ≤ β) {g : Links N S → ℝ} (hg : Integrable g (linkHaar N S))
    (y : Rungs N S × Links N S) (c : ℝ) :
    Integrable (fun z : Rungs N S × Links N S => turnKernel sh β y z * (c * g z.2))
      ((rungHaar N S).prod (linkHaar N S)) := by
  have hc : Continuous fun z => turnKernel sh β y z :=
    (continuous_turnKernel sh β).comp (f := fun z : Rungs N S × Links N S => (y, z)) (by fun_prop)
  have hs : Integrable (fun z : Rungs N S × Links N S => c * g z.2) ((rungHaar N S).prod (linkHaar N S)) :=
    (hg.comp_snd (rungHaar N S)).const_mul c
  exact hs.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun z => norm_turnKernel_le sh hβ y z)

theorem integral_turnKernel {β : ℝ} (hβ : 0 ≤ β) {g : Links N S → ℝ} (hg : Integrable g (linkHaar N S))
    (y : Rungs N S × Links N S) :
    ∫ z, turnKernel sh β y z * (g y.2 * g z.2) ∂(rungHaar N S).prod (linkHaar N S) =
      ∫ V, stepKernel sh β y.2 V * (g y.2 * g V) ∂linkHaar N S := by
  have h := integral_prod_symm (μ := rungHaar N S) (ν := linkHaar N S)
    (fun z : Rungs N S × Links N S => turnKernel sh β y z * (g y.2 * g z.2)) (integrable_turnKernel sh hβ hg y (g y.2))
  refine h.trans (integral_congr_ae (Eventually.of_forall fun V => ?_))
  have h1 : ∫ W, turnKernel sh β y (W, V) * (g y.2 * g V) ∂rungHaar N S =
      (∫ W, turnKernel sh β y (W, V) ∂rungHaar N S) * (g y.2 * g V) := integral_mul_const _ _
  have h2 : ∫ W, turnKernel sh β y (W, V) ∂rungHaar N S = stepKernel sh β y.2 V :=
    integral_turnKernel_rungs sh β y.1 y.2 V
  rw [h2] at h1
  exact h1

/-- The form of the link kernel is positive. -/
theorem stepForm_nonneg {β : ℝ} (hβ : 0 ≤ β) {g : Links N S → ℝ} (hg : Integrable g (linkHaar N S)) :
    0 ≤ ∫ U, ∫ V, stepKernel sh β U V * (g U * g V) ∂linkHaar N S ∂linkHaar N S := by
  have hG : Integrable (fun y : Rungs N S × Links N S => g y.2) ((rungHaar N S).prod (linkHaar N S)) :=
    hg.comp_snd (rungHaar N S)
  have h := turnForm_nonneg sh hβ hG
  have hi : Integrable (fun p : (Rungs N S × Links N S) × (Rungs N S × Links N S) =>
      turnKernel sh β p.1 p.2 * (g p.1.2 * g p.2.2))
      (((rungHaar N S).prod (linkHaar N S)).prod ((rungHaar N S).prod (linkHaar N S))) :=
    (hG.mul_prod hG).bdd_mul (c := 1) (continuous_turnKernel sh β).aestronglyMeasurable
      (Eventually.of_forall fun p => norm_turnKernel_le sh hβ p.1 p.2)
  rw [integral_prod _ hi] at h
  have h1 : ∀ y : Rungs N S × Links N S,
      ∫ z, turnKernel sh β y z * (g y.2 * g z.2) ∂(rungHaar N S).prod (linkHaar N S) =
        ∫ V, stepKernel sh β y.2 V * (g y.2 * g V) ∂linkHaar N S := integral_turnKernel sh hβ hg
  simp only [h1] at h
  have h2 : ∫ y, (∫ V, stepKernel sh β y.2 V * (g y.2 * g V) ∂linkHaar N S) ∂(rungHaar N S).prod (linkHaar N S) =
      ∫ U, ∫ V, stepKernel sh β U V * (g U * g V) ∂linkHaar N S ∂linkHaar N S := by
    rw [integral_fun_snd (μ := rungHaar N S) (ν := linkHaar N S)
      fun U => ∫ V, stepKernel sh β U V * (g U * g V) ∂linkHaar N S, probReal_univ, one_smul]
  rwa [h2] at h

/-- **The operator of the transfer kernel is positive.** -/
theorem siteKernel_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : L2 (linkHaar N S)) :
    0 ≤ inner ℝ f (kerOp (linkHaar N S) (siteKernel N sh β) f) := by
  have hg : Integrable (fun U => Real.exp (-(β / 2 * sAct sh U)) * f U) (linkHaar N S) := by
    refine (integrable_L2 _ f).bdd_mul (c := 1)
      (Real.continuous_exp.comp (continuous_const.mul (continuous_sAct sh)).neg).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sAct_nonneg sh U)))
  have h : inner ℝ f (kerOp (linkHaar N S) (siteKernel N sh β) f) = ∫ U, ∫ V, stepKernel sh β U V *
      ((Real.exp (-(β / 2 * sAct sh U)) * f U) * (Real.exp (-(β / 2 * sAct sh V)) * f V))
        ∂linkHaar N S ∂linkHaar N S := by
    rw [inner_kerOp, integral_prod _ (integrable_form _ _ f f)]
    refine integral_congr_ae (Eventually.of_forall fun U => integral_congr_ae (Eventually.of_forall fun V => ?_))
    show siteKernel N sh β (U, V) * (f U * f V) = _
    rw [siteKernel_apply]
    ring
  rw [h]
  exact stepForm_nonneg sh hβ hg

end

/-- **On `(ℤ/L)³` this is the transfer kernel of `RH.TransferOperator`.** -/
theorem siteKernel_cube (N L : ℕ) [NeZero L] (β : ℝ) :
    siteKernel N (fun i (x : SliceSite L) => sliceShift x i) β = transferKernel N L β := rfl

end RH.OneBox
