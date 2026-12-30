import Vendor.Whole.Dec29.ColourMorph.Block
import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# Reflection positivity with one colour held

Tom, 2026-12-29: "Prove reflection positivity with the colour held, turning one box into a true gap".

The time step of `RH.OneBox.siteKernel` for `SU(N+1)`, with the weight `e^{κ hold}` on every link, the time links included.

* `hold_inv`: the weight does not see the direction of a link. **`heldKernel_symm`**: so the step is symmetric.
* **`hold_turn`**: `hold (A⁻¹ B) + 1` is the inner product of the last columns of `A` and `B`. With a time link written as `A⁻¹ B` the whole step is `e` to a sum of products of features, `feat` of `RH.OneBox` for the plaquettes and `edge` for the held colour.
* **`heldKernel_nonneg`**: so for `β ≥ 0`, `κ ≥ 0` its operator is positive.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.ColourMorph

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox

/-- The weight does not see the direction of a link. -/
theorem hold_inv {N : ℕ} (g : SUN (N + 1)) : hold g⁻¹ = hold g := by
  unfold hold
  show (star (g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N)).re - 1 = _
  rw [Matrix.star_apply, Complex.star_def, Complex.conj_re]

/-- **The held colour of `A⁻¹ B`** is the inner product of the last columns. -/
theorem hold_turn {N : ℕ} (A B : SUN (N + 1)) : hold (A⁻¹ * B) + 1 =
    ∑ k, (((A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).re * ((B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).re +
      ((A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).im * ((B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).im) := by
  unfold hold
  rw [sub_add_cancel]
  show ((star (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) (Fin.last N) (Fin.last N)).re = _
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

section

variable {N : ℕ} {S : Type} (sh : Fin 3 → S → S) [Fintype S]

/-- The held colour on the time links. -/
noncomputable def holdT (W : Rungs (N + 1) S) : ℝ := ∑ x, hold (W x)

/-- The held colour on the links of a slice. -/
noncomputable def holdS (U : Links (N + 1) S) : ℝ := ∑ x, ∑ i, hold (U x i)

theorem continuous_holdT : Continuous (holdT (N := N) (S := S)) := continuous_finsetSum _ fun x _ => continuous_hold.comp (continuous_apply x)

theorem continuous_holdS : Continuous (holdS (N := N) (S := S)) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_hold.comp ((continuous_apply i).comp (continuous_apply x))

theorem holdT_nonpos (W : Rungs (N + 1) S) : holdT W ≤ 0 := Finset.sum_nonpos fun _ _ => hold_nonpos _

theorem holdS_nonpos (U : Links (N + 1) S) : holdS U ≤ 0 := Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hold_nonpos _

/-- The weight of one time step before the time links are integrated out. -/
noncomputable def stepW (β κ : ℝ) (U V : Links (N + 1) S) (W : Rungs (N + 1) S) : ℝ := Real.exp (-(β * tAct sh U W V)) * Real.exp (κ * holdT W)

theorem continuous_stepW (β κ : ℝ) : Continuous fun p : (Links (N + 1) S × Links (N + 1) S) × Rungs (N + 1) S => stepW sh β κ p.1.1 p.1.2 p.2 :=
  (continuous_stepIntegrand sh β).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_holdT.comp continuous_snd)))

/-- One time step with the time links integrated out. -/
noncomputable def heldStep (β κ : ℝ) (U V : Links (N + 1) S) : ℝ := ∫ W, stepW sh β κ U V W ∂rungHaar (N + 1) S

theorem continuous_heldStep (β κ : ℝ) : Continuous fun p : Links (N + 1) S × Links (N + 1) S => heldStep sh β κ p.1 p.2 := by
  unfold heldStep
  have h := continuous_parametric_integral_of_continuous (μ := rungHaar (N + 1) S) (s := Set.univ)
    (f := fun (p : Links (N + 1) S × Links (N + 1) S) (W : Rungs (N + 1) S) => stepW sh β κ p.1 p.2 W) (continuous_stepW sh β κ) isCompact_univ
  simpa using h

theorem heldStep_symm (β κ : ℝ) (U V : Links (N + 1) S) : heldStep sh β κ U V = heldStep sh β κ V U := by
  unfold heldStep
  rw [← rungHaar_inv.integral_comp' (f := rungInv (N + 1) S)]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show Real.exp (-(β * tAct sh U (fun x => (W x)⁻¹) V)) * Real.exp (κ * holdT fun x => (W x)⁻¹) = _
  rw [tAct_symm]
  unfold holdT stepW
  simp only [hold_inv]; rfl

/-- **The time step with one colour held**, half of the weight of each slice on each side. -/
noncomputable def heldKernel (N : ℕ) (sh : Fin 3 → S → S) (β κ : ℝ) : C(Links (N + 1) S × Links (N + 1) S, ℝ) :=
  ⟨fun p => Real.exp (-(β / 2 * sAct sh p.1) + κ / 2 * holdS p.1) * heldStep sh β κ p.1 p.2 * Real.exp (-(β / 2 * sAct sh p.2) + κ / 2 * holdS p.2), by
    have h := continuous_heldStep (N := N) sh β κ
    have hs := continuous_sAct (N := N + 1) sh
    have hh := continuous_holdS (N := N) (S := S)
    exact ((Real.continuous_exp.comp (((continuous_const.mul (hs.comp continuous_fst)).neg).add (continuous_const.mul (hh.comp continuous_fst)))).mul h).mul
      (Real.continuous_exp.comp (((continuous_const.mul (hs.comp continuous_snd)).neg).add (continuous_const.mul (hh.comp continuous_snd))))⟩

theorem heldKernel_apply (β κ : ℝ) (U V : Links (N + 1) S) : heldKernel N sh β κ (U, V) =
    Real.exp (-(β / 2 * sAct sh U) + κ / 2 * holdS U) * heldStep sh β κ U V * Real.exp (-(β / 2 * sAct sh V) + κ / 2 * holdS V) := rfl

theorem heldKernel_symm (β κ : ℝ) (U V : Links (N + 1) S) : heldKernel N sh β κ (U, V) = heldKernel N sh β κ (V, U) := by
  rw [heldKernel_apply, heldKernel_apply, heldStep_symm]; ring

/-- With nothing held it is the transfer kernel of `SU(N+1)`. -/
theorem heldKernel_zero (β : ℝ) : heldKernel N sh β 0 = siteKernel (N + 1) sh β := by
  ext ⟨U, V⟩
  rw [heldKernel_apply, siteKernel_apply]
  unfold heldStep stepW stepKernel
  simp

/-! ## Positivity -/

/-- The last columns of the time links, scaled by `√κ`. -/
noncomputable def edge (κ : ℝ) (j : S × Fin (N + 1) × Bool) (y : Rungs (N + 1) S × Links (N + 1) S) : ℝ :=
  Real.sqrt κ * (if j.2.2 then ((y.1 j.1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j.2.1 (Fin.last N)).re else ((y.1 j.1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j.2.1 (Fin.last N)).im)

theorem continuous_edge (κ : ℝ) (j : S × Fin (N + 1) × Bool) : Continuous (edge (N := N) κ j) := by
  have h : Continuous fun y : Rungs (N + 1) S × Links (N + 1) S => (y.1 j.1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j.2.1 (Fin.last N) :=
    (continuous_subtype_val.comp ((continuous_apply j.1).comp continuous_fst)).matrix_elem _ _
  unfold edge
  refine continuous_const.mul ?_
  split_ifs
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

theorem abs_edge_le (κ : ℝ) (j : S × Fin (N + 1) × Bool) (y : Rungs (N + 1) S × Links (N + 1) S) : |edge κ j y| ≤ Real.sqrt κ := by
  have hn := entry_norm_bound_of_unitary (y.1 j.1).2.1 j.2.1 (Fin.last N)
  unfold edge
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans hn
  · exact (Complex.abs_im_le_norm _).trans hn

theorem exp_holdT_eq {κ : ℝ} (hκ : 0 ≤ κ) (A B : Rungs (N + 1) S) (U V : Links (N + 1) S) :
    Real.exp (κ * holdT fun x => (A x)⁻¹ * B x) = Real.exp (-(κ * Fintype.card S)) * Real.exp (∑ j, edge (N := N) κ j (A, U) * edge κ j (B, V)) := by
  rw [← Real.exp_add]
  refine congrArg Real.exp ?_
  have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ
  have h1 : ∀ x, hold ((A x)⁻¹ * B x) = ∑ k, (((A x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).re * ((B x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).re +
      ((A x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).im * ((B x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).im) - 1 := fun x => by rw [← hold_turn]; ring
  unfold holdT
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub, Fintype.sum_prod_type]
  rw [Finset.mul_sum, sub_eq_neg_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  simp only [edge, if_true, Bool.false_eq_true, if_false]
  linear_combination -(((A x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).re * ((B x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).re +
      ((A x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).im * ((B x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) k (Fin.last N)).im) * hsq

/-- One time step between two turned slices. -/
noncomputable def heldTurn (β κ : ℝ) (y z : Rungs (N + 1) S × Links (N + 1) S) : ℝ := stepW sh β κ y.2 z.2 fun x => (y.1 x)⁻¹ * z.1 x

theorem continuous_heldTurn (β κ : ℝ) :
    Continuous fun p : (Rungs (N + 1) S × Links (N + 1) S) × (Rungs (N + 1) S × Links (N + 1) S) => heldTurn sh β κ p.1 p.2 :=
  (continuous_stepW sh β κ).comp (f := fun p : (Rungs (N + 1) S × Links (N + 1) S) × (Rungs (N + 1) S × Links (N + 1) S) =>
    ((p.1.2, p.2.2), fun x => (p.1.1 x)⁻¹ * p.2.1 x)) (by fun_prop)

theorem norm_heldTurn_le {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (y z : Rungs (N + 1) S × Links (N + 1) S) : ‖heldTurn sh β κ y z‖ ≤ 1 := by
  unfold heldTurn stepW
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  exact mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (tAct_nonneg _ _ _ _)))) (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hκ (holdT_nonpos _)))

theorem heldForm_nonneg {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {G : Rungs (N + 1) S × Links (N + 1) S → ℝ}
    (hG : Integrable G ((rungHaar (N + 1) S).prod (linkHaar (N + 1) S))) :
    0 ≤ ∫ p, heldTurn sh β κ p.1 p.2 * (G p.1 * G p.2)
      ∂(((rungHaar (N + 1) S).prod (linkHaar (N + 1) S)).prod ((rungHaar (N + 1) S).prod (linkHaar (N + 1) S))) := by
  set c := max (Real.sqrt (β / ((N + 1 : ℕ) : ℝ))) (Real.sqrt κ) with hc
  set φ : (S × Fin 3 × Fin (N + 1) × Fin (N + 1) × Bool) ⊕ (S × Fin (N + 1) × Bool) → Rungs (N + 1) S × Links (N + 1) S → ℝ :=
    Sum.elim (feat (N := N + 1) sh β) (edge (N := N) κ) with hφ
  have hm : ∀ j, Measurable (φ j) := fun j => by
    rcases j with j | j
    · exact (continuous_feat sh β j).measurable
    · exact (continuous_edge κ j).measurable
  have hb : ∀ j y, |φ j y| ≤ c := fun j y => by
    rcases j with j | j
    · exact (abs_feat_le sh β j y).trans (le_max_left _ _)
    · exact (abs_edge_le κ j y).trans (le_max_right _ _)
  have h := exp_form_nonneg ((rungHaar (N + 1) S).prod (linkHaar (N + 1) S)) φ hm hb hG
  have he : ∀ p : (Rungs (N + 1) S × Links (N + 1) S) × (Rungs (N + 1) S × Links (N + 1) S), heldTurn sh β κ p.1 p.2 * (G p.1 * G p.2) =
      Real.exp (-(β * (Fintype.card S * 3))) * Real.exp (-(κ * Fintype.card S)) * (Real.exp (∑ j, φ j p.1 * φ j p.2) * (G p.1 * G p.2)) := fun p => by
    have h1 : heldTurn sh β κ p.1 p.2 = _ := congrArg₂ (· * ·) (exp_tAct_eq sh hβ p.1.1 p.2.1 p.1.2 p.2.2) (exp_holdT_eq hκ p.1.1 p.2.1 p.1.2 p.2.2)
    rw [h1, Fintype.sum_sum_type, Real.exp_add]
    simp only [hφ, Sum.elim_inl, Sum.elim_inr]
    ring
  simp only [he]
  rw [integral_const_mul]
  exact mul_nonneg (by positivity) h

theorem integral_heldTurn_rungs (β κ : ℝ) (A : Rungs (N + 1) S) (U V : Links (N + 1) S) :
    ∫ W, heldTurn sh β κ (A, U) (W, V) ∂rungHaar (N + 1) S = heldStep sh β κ U V :=
  (rungHaar_mul_left fun x => (A x)⁻¹).integral_comp' (f := rungLeft fun x => (A x)⁻¹) fun W => stepW sh β κ U V W

theorem integrable_heldTurn {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {g : Links (N + 1) S → ℝ} (hg : Integrable g (linkHaar (N + 1) S))
    (y : Rungs (N + 1) S × Links (N + 1) S) (c : ℝ) :
    Integrable (fun z : Rungs (N + 1) S × Links (N + 1) S => heldTurn sh β κ y z * (c * g z.2)) ((rungHaar (N + 1) S).prod (linkHaar (N + 1) S)) := by
  have hc : Continuous fun z => heldTurn sh β κ y z :=
    (continuous_heldTurn sh β κ).comp (f := fun z : Rungs (N + 1) S × Links (N + 1) S => (y, z)) (by fun_prop)
  exact ((hg.comp_snd (rungHaar (N + 1) S)).const_mul c).bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun z => norm_heldTurn_le sh hβ hκ y z)

theorem integral_heldTurn {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {g : Links (N + 1) S → ℝ} (hg : Integrable g (linkHaar (N + 1) S))
    (y : Rungs (N + 1) S × Links (N + 1) S) :
    ∫ z, heldTurn sh β κ y z * (g y.2 * g z.2) ∂(rungHaar (N + 1) S).prod (linkHaar (N + 1) S) = ∫ V, heldStep sh β κ y.2 V * (g y.2 * g V) ∂linkHaar (N + 1) S := by
  refine (integral_prod_symm (μ := rungHaar (N + 1) S) (ν := linkHaar (N + 1) S)
    (fun z : Rungs (N + 1) S × Links (N + 1) S => heldTurn sh β κ y z * (g y.2 * g z.2)) (integrable_heldTurn sh hβ hκ hg y (g y.2))).trans
      (integral_congr_ae (Eventually.of_forall fun V => ?_))
  have h1 : ∫ W, heldTurn sh β κ y (W, V) * (g y.2 * g V) ∂rungHaar (N + 1) S = (∫ W, heldTurn sh β κ y (W, V) ∂rungHaar (N + 1) S) * (g y.2 * g V) := integral_mul_const _ _
  have h2 : ∫ W, heldTurn sh β κ y (W, V) ∂rungHaar (N + 1) S = heldStep sh β κ y.2 V := integral_heldTurn_rungs sh β κ y.1 y.2 V
  rw [h2] at h1
  exact h1

/-- The form of the held step is positive. -/
theorem heldStepForm_nonneg {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {g : Links (N + 1) S → ℝ} (hg : Integrable g (linkHaar (N + 1) S)) :
    0 ≤ ∫ U, ∫ V, heldStep sh β κ U V * (g U * g V) ∂linkHaar (N + 1) S ∂linkHaar (N + 1) S := by
  have hG : Integrable (fun y : Rungs (N + 1) S × Links (N + 1) S => g y.2) ((rungHaar (N + 1) S).prod (linkHaar (N + 1) S)) := hg.comp_snd (rungHaar (N + 1) S)
  have h := heldForm_nonneg sh hβ hκ hG
  have hi : Integrable (fun p : (Rungs (N + 1) S × Links (N + 1) S) × (Rungs (N + 1) S × Links (N + 1) S) => heldTurn sh β κ p.1 p.2 * (g p.1.2 * g p.2.2))
      (((rungHaar (N + 1) S).prod (linkHaar (N + 1) S)).prod ((rungHaar (N + 1) S).prod (linkHaar (N + 1) S))) :=
    (hG.mul_prod hG).bdd_mul (c := 1) (continuous_heldTurn sh β κ).aestronglyMeasurable (Eventually.of_forall fun p => norm_heldTurn_le sh hβ hκ p.1 p.2)
  rw [integral_prod _ hi] at h
  have h1 : ∀ y : Rungs (N + 1) S × Links (N + 1) S, ∫ z, heldTurn sh β κ y z * (g y.2 * g z.2) ∂(rungHaar (N + 1) S).prod (linkHaar (N + 1) S) =
      ∫ V, heldStep sh β κ y.2 V * (g y.2 * g V) ∂linkHaar (N + 1) S := integral_heldTurn sh hβ hκ hg
  simp only [h1] at h
  have h2 : ∫ y, (∫ V, heldStep sh β κ y.2 V * (g y.2 * g V) ∂linkHaar (N + 1) S) ∂(rungHaar (N + 1) S).prod (linkHaar (N + 1) S) =
      ∫ U, ∫ V, heldStep sh β κ U V * (g U * g V) ∂linkHaar (N + 1) S ∂linkHaar (N + 1) S := by
    rw [integral_fun_snd (μ := rungHaar (N + 1) S) (ν := linkHaar (N + 1) S) fun U => ∫ V, heldStep sh β κ U V * (g U * g V) ∂linkHaar (N + 1) S, probReal_univ, one_smul]
  rwa [h2] at h

/-- **Reflection positivity with one colour held**: the operator of the time step is positive. -/
theorem heldKernel_nonneg {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (f : L2 (linkHaar (N + 1) S)) :
    0 ≤ inner ℝ f (kerOp (linkHaar (N + 1) S) (heldKernel N sh β κ) f) := by
  have hc : Continuous fun U : Links (N + 1) S => Real.exp (-(β / 2 * sAct sh U) + κ / 2 * holdS U) :=
    Real.continuous_exp.comp (((continuous_const.mul (continuous_sAct sh)).neg).add (continuous_const.mul continuous_holdS))
  have hg : Integrable (fun U => Real.exp (-(β / 2 * sAct sh U) + κ / 2 * holdS U) * f U) (linkHaar (N + 1) S) := by
    refine (integrable_L2 _ f).bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 ?_
    have h1 := mul_nonneg (by linarith : 0 ≤ β / 2) (sAct_nonneg sh U)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ κ / 2) (holdS_nonpos U)
    linarith
  have h : inner ℝ f (kerOp (linkHaar (N + 1) S) (heldKernel N sh β κ) f) = ∫ U, ∫ V, heldStep sh β κ U V *
      ((Real.exp (-(β / 2 * sAct sh U) + κ / 2 * holdS U) * f U) * (Real.exp (-(β / 2 * sAct sh V) + κ / 2 * holdS V) * f V)) ∂linkHaar (N + 1) S ∂linkHaar (N + 1) S := by
    rw [inner_kerOp, integral_prod _ (integrable_form _ _ f f)]
    refine integral_congr_ae (Eventually.of_forall fun U => integral_congr_ae (Eventually.of_forall fun V => ?_))
    show heldKernel N sh β κ (U, V) * (f U * f V) = _
    rw [heldKernel_apply]; ring
  rw [h]
  exact heldStepForm_nonneg sh hβ hκ hg

end

end RH.ColourMorph

#print axioms RH.ColourMorph.heldKernel_nonneg
