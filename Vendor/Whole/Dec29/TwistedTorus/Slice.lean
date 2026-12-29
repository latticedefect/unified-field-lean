import Vendor.Whole.Dec29.TwistedTorus.Limit
import Vendor.Whole.Dec29.TwistedTorus.Criterion
import Vendor.Whole.Dec24.CentreFlux.FluxDuality

/-!
# The transfer kernel of a slice that carries a twist

`A` is any continuous nonnegative action on the links of a slice; `aKernel A` is the transfer kernel of `RH.OneBox.siteKernel` with `A` in the place of the plaquettes of the slice. It is symmetric, positive, and its operator is positive
(`aKernel_symm`, `aKernel_pos`, `aKernel_nonneg`), by the same proofs. With central signs `s₃` on the faces of the slice, `A = sAct3 s₃`:

* `sigZ_steps`: the partition function on `n` slices with the signs `s₃` in the slices and the signs `c` on the time faces of the last step is the cyclic integral of the kernel with that step twisted by `c`.

Why it is here: the twist of the small torus lies in the slice, and the flip across the long direction reads the electric flux.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory StatementsV3 Filter Real RH.TransferOperator RH.OneBox RH.ToricCode RH.CentreFlux

section kernel

variable {N : ℕ} {S : Type} [Fintype S] (sh : Fin 3 → S → S)

/-- **The transfer kernel with the slice action `A`.** -/
def aKernel (β : ℝ) (A : Links N S → ℝ) (hA : Continuous A) : C(Links N S × Links N S, ℝ) :=
  ⟨fun p => exp (-(β / 2 * A p.1)) * stepKernel sh β p.1 p.2 * exp (-(β / 2 * A p.2)),
    ((continuous_exp.comp (continuous_const.mul (hA.comp continuous_fst)).neg).mul (continuous_stepKernel sh β)).mul
      (continuous_exp.comp (continuous_const.mul (hA.comp continuous_snd)).neg)⟩

/-- With the plaquettes of the slice for `A` it is the transfer kernel of Wilson's theory, `RH.OneBox.siteKernel`. -/
theorem aKernel_wilson (β : ℝ) : aKernel sh β (sAct (N := N) sh) (continuous_sAct sh) = siteKernel N sh β := rfl

variable {β : ℝ} {A : Links N S → ℝ} (hA : Continuous A)

theorem aKernel_apply (U V : Links N S) : aKernel sh β A hA (U, V) = exp (-(β / 2 * A U)) * stepKernel sh β U V * exp (-(β / 2 * A V)) := rfl

theorem aKernel_symm (U V : Links N S) : aKernel sh β A hA (U, V) = aKernel sh β A hA (V, U) := by
  rw [aKernel_apply, aKernel_apply, stepKernel_symm]; ring

theorem aKernel_pos (p : Links N S × Links N S) : 0 < aKernel sh β A hA p := mul_pos (mul_pos (exp_pos _) (stepKernel_pos β p.1 p.2)) (exp_pos _)

theorem aKernel_nonneg (hβ : 0 ≤ β) (hA0 : ∀ U, 0 ≤ A U) (f : L2 (linkHaar N S)) : 0 ≤ inner ℝ f (kerOp (linkHaar N S) (aKernel sh β A hA) f) := by
  have hg : Integrable (fun U => exp (-(β / 2 * A U)) * f U) (linkHaar N S) := by
    refine (integrable_L2 _ f).bdd_mul (c := 1) (continuous_exp.comp (continuous_const.mul hA).neg).aestronglyMeasurable (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (hA0 U)))
  have h : inner ℝ f (kerOp (linkHaar N S) (aKernel sh β A hA) f) = ∫ U, ∫ V, stepKernel sh β U V * ((exp (-(β / 2 * A U)) * f U) * (exp (-(β / 2 * A V)) * f V)) ∂linkHaar N S ∂linkHaar N S := by
    rw [inner_kerOp, integral_prod _ (integrable_form _ _ f f)]
    refine integral_congr_ae (Eventually.of_forall fun U => integral_congr_ae (Eventually.of_forall fun V => ?_))
    show aKernel sh β A hA (U, V) * (f U * f V) = _
    rw [aKernel_apply]; ring
  rw [h]
  exact stepForm_nonneg sh hβ hg

variable {sh} {c : S → Fin 3 → SUN N}

/-- A flip of the links that keeps `A` is a twist of the kernel. -/
def aTwist (hc : CentreTwist sh c) (hAc : ∀ U, A (twistLinks c U) = A U) : Twist (linkHaar N S) (aKernel sh β A hA) where
  κ := twistEquiv hc
  cont := continuous_twistLinks
  invol := twistLinks_twistLinks hc
  mp := measurePreserving_twistLinks
  inv := fun U V => by
    show aKernel sh β A hA (twistLinks c U, twistLinks c V) = _
    rw [aKernel_apply, aKernel_apply, hAc, hAc]
    unfold stepKernel
    simp only [tAct_twist hc]

end kernel

/-! ## Signs in the slice and on the last step -/

section steps

variable {N n : ℕ} {S : Type} {sh : Fin 3 → S → S}

/-- The action of a slice with central signs on its faces. -/
def sAct3 (sh : Fin 3 → S → S) [Fintype S] (s₃ : S → Fin 3 → Fin 3 → SUN N) (U : Links N S) : ℝ :=
  ∑ x : S, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), plaq N (s₃ x i j * sPlaq sh U x i j)

/-- The signs `s₃` on the faces of the slices, and `c` on the time faces of the step into the time `0`. -/
def bothSign (n : ℕ) (s₃ : S → Fin 3 → Fin 3 → SUN N) (c : S → Fin 3 → SUN N) (x : ZMod n × S) (μ ν : Fin 4) : SUN N :=
  Fin.cases (motive := fun _ => SUN N) (Fin.cases (motive := fun _ => SUN N) 1 (fun i => if x.1 + 1 = 0 then c x.2 i else 1) ν)
    (fun i => Fin.cases (motive := fun _ => SUN N) (if x.1 + 1 = 0 then c x.2 i else 1) (fun j => s₃ x.2 i j) ν) μ

theorem bothSign_time (s₃ : S → Fin 3 → Fin 3 → SUN N) (c : S → Fin 3 → SUN N) (x : ZMod n × S) (i : Fin 3) : bothSign n s₃ c x 0 i.succ = if x.1 + 1 = 0 then c x.2 i else 1 := rfl
theorem bothSign_space (s₃ : S → Fin 3 → Fin 3 → SUN N) (c : S → Fin 3 → SUN N) (x : ZMod n × S) (i j : Fin 3) : bothSign n s₃ c x i.succ j.succ = s₃ x.2 i j := rfl

variable [Fintype S] {s₃ : S → Fin 3 → Fin 3 → SUN N} {c : S → Fin 3 → SUN N}

theorem continuous_sAct3 (s₃ : S → Fin 3 → Fin 3 → SUN N) : Continuous (sAct3 sh s₃) := by
  unfold sAct3 sPlaq
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_plaq N).comp (by fun_prop)

theorem sAct3_nonneg (s₃ : S → Fin 3 → Fin 3 → SUN N) (U : Links N S) : 0 ≤ sAct3 sh s₃ U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _

theorem sAct3_twist (hc : CentreTwist sh c) (U : Links N S) : sAct3 sh s₃ (twistLinks c U) = sAct3 sh s₃ U := by
  unfold sAct3
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [sPlaq_twist hc U p (ne_of_lt (Finset.mem_filter.1 hj).2)]

theorem sAct3_seamStep (hc : CentreTwist sh c) (t : ZMod n) (V : Links N S) : sAct3 sh s₃ (seamStep c t V) = sAct3 sh s₃ V := by
  unfold seamStep
  split_ifs
  · exact sAct3_twist hc V
  · rfl

variable [NeZero n]

theorem bothAct_cut (hc : CentreTwist sh c) (U : ZMod n × S → Fin 4 → SUN N) :
    sigAct (timeSh n sh) (bothSign n s₃ c) U = ∑ t : ZMod n, (sAct3 sh s₃ ((cut N n S U).2 t) + tAct sh ((cut N n S U).2 t) ((cut N n S U).1 t) (seamStep c t ((cut N n S U).2 (t + 1)))) := by
  unfold sigAct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sAct3 tAct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ (n := 3), add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff, bothSign_space]
    exact Finset.sum_congr rfl fun j _ => rfl
  · rw [Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tPlaq_seamStep hc]
    rfl

/-- **The partition function with signs in the slices and on the last step, as steps of the kernel.** -/
theorem sigZ_steps (hc : CentreTwist sh c) (β : ℝ) :
    sigZ (timeSh n sh) (bothSign n s₃ c) β = ∫ u, ∏ t : ZMod n, aKernel sh β (sAct3 sh s₃) (continuous_sAct3 s₃) (u t, seamStep c t (u (t + 1))) ∂(Measure.pi fun _ : ZMod n => linkHaar N S) := by
  let F : (ZMod n → Rungs N S) × (ZMod n → Links N S) → ℝ := fun p =>
    exp (-(β * ∑ t : ZMod n, (sAct3 sh s₃ (p.2 t) + tAct sh (p.2 t) (p.1 t) (seamStep c t (p.2 (t + 1))))))
  have h1 : sigZ (timeSh n sh) (bothSign n s₃ c) β = ∫ p, F p ∂((Measure.pi fun _ : ZMod n => rungHaar N S).prod (Measure.pi fun _ : ZMod n => linkHaar N S)) := by
    rw [← (measurePreserving_cutLinks (N := N) (n := n) (S := S)).integral_comp' (f := cut N n S)]
    unfold sigZ
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F, bothAct_cut hc]
  have hF0 : Continuous F := by
    refine continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg
    refine ((continuous_sAct3 s₃).comp (by fun_prop)).add ?_
    exact (continuous_tAct sh).comp
      (f := fun p : (ZMod n → Rungs N S) × (ZMod n → Links N S) => ((p.2 t, seamStep c t (p.2 (t + 1))), p.1 t))
      (((continuous_apply t).comp continuous_snd).prodMk ((continuous_seamStep t).comp ((continuous_apply (t + 1)).comp continuous_snd)) |>.prodMk ((continuous_apply t).comp continuous_fst))
  rw [h1, integral_prod_symm _ (hF0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod n => rungHaar N S) = ∏ t, aKernel sh β (sAct3 sh s₃) (continuous_sAct3 s₃) (U t, seamStep c t (U (t + 1)))
  have hF : ∀ W : ZMod n → Rungs N S, F (W, U) = (∏ t, exp (-(β * sAct3 sh s₃ (U t)))) * ∏ t, exp (-(β * tAct sh (U t) (W t) (seamStep c t (U (t + 1))))) := fun W => by
    rw [← exp_sum, ← exp_sum, ← exp_add]
    refine congrArg exp ?_
    show -(β * ∑ t : ZMod n, (sAct3 sh s₃ (U t) + tAct sh (U t) (W t) (seamStep c t (U (t + 1))))) = _
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (f := fun t (W : Rungs N S) => exp (-(β * tAct sh (U t) W (seamStep c t (U (t + 1))))))]
  have hsq : ∏ t, exp (-(β * sAct3 sh s₃ (U t))) = (∏ t, exp (-(β / 2 * sAct3 sh s₃ (U t)))) * ∏ t, exp (-(β / 2 * sAct3 sh s₃ (U (t + 1)))) := by
    have hr : ∏ t, exp (-(β / 2 * sAct3 sh s₃ (U (t + 1)))) = ∏ t, exp (-(β / 2 * sAct3 sh s₃ (U t))) := Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) fun t => exp (-(β / 2 * sAct3 sh s₃ (U t)))
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← exp_add]; congr 1; ring
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [aKernel_apply, sAct3_seamStep hc]
  unfold stepKernel
  ring

omit [NeZero n] in
/-- With the last step twisted it is the twisted trace. -/
theorem tw_steps (hc : CentreTwist sh c) (β : ℝ) (m : ℕ) :
    (aTwist (β := β) (continuous_sAct3 s₃) hc (sAct3_twist hc)).tw (m + 1) = sigZ (timeSh (m + 1) sh) (bothSign (m + 1) s₃ c) β := by
  rw [sigZ_steps hc, Twist.tw, Nat.add_sub_cancel]
  exact (twisted_eq_iter (linkHaar N S) (aKernel sh β (sAct3 sh s₃) (continuous_sAct3 s₃)) (continuous_twistLinks (c := c)) m).symm

omit [NeZero n] in
/-- With no twist on the last step it is the trace. -/
theorem trZ_steps (β : ℝ) (m : ℕ) :
    trZ (linkHaar N S) (aKernel sh β (sAct3 sh s₃) (continuous_sAct3 s₃)) (m + 1) = sigZ (timeSh (m + 1) sh) (bothSign (m + 1) s₃ fun _ _ => 1) β := by
  have hc : CentreTwist sh (fun (_ : S) (_ : Fin 3) => (1 : SUN N)) := ⟨fun _ _ g => by rw [one_mul, mul_one], fun _ _ => one_mul 1, fun _ _ _ _ => rfl⟩
  have h1 : ∀ (t : ZMod (m + 1)) (V : Links N S), seamStep (fun _ _ => 1) t V = V := fun t V => by
    unfold seamStep twistLinks
    split_ifs
    · funext x i; exact one_mul _
    · rfl
  rw [sigZ_steps hc, trZ_eq_cyclic]
  simp only [h1]
  rfl

end steps

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.tw_steps
#print axioms RH.TwistedTorus.trZ_steps
