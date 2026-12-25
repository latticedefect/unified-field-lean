import Vendor.Whole.Dec23.OneBox.BoxTorus

/-!
# A closed loop cut in two halves

The transfer kernel of `RH.OneBox` integrates the time links out. Here they are kept: `loopKer` is the kernel of one time step
on pairs (rungs, slice), so that a chain of `k + 1` steps between `(1, U)` and `(h, V)` carries the product `h` of its rungs
(`integral_chain`). A closed chain of `2m` steps is two chains of `m` steps between the same two slices, and the second,
reflected, is a copy of the first. So for the square of the trace of the loop at one site:

* **`loop_sq_ge`**: if `f(g⁻¹ h) = ∑_{j < d} v_j(g) v_j(h)` with `∑ v_j² = 1`, then the integral over the closed chains of even
  length of `f(loop)²` times the weight is at least `1/d` times the integral of the weight.

This is reflection positivity of one Polyakov loop, `⟨|half ⊗ half|²⟩`, with the constant kept.

Used by name: `siteKernel`'s parts `sAct`, `tAct`, `turnKernel`, `continuous_turnKernel`, `tAct_symm`, `iter`, `rungHaar`,
`linkHaar`. New: all statements of this file.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox

section compact

variable {A B : Type} [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  (α : Measure A) [IsFiniteMeasure α] (β : Measure B) [IsFiniteMeasure β]

theorem cintF {f : A → ℝ} (hf : Continuous f) : Integrable f α :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem swapF {f : A → B → ℝ} (hf : Continuous fun p : A × B => f p.1 p.2) :
    ∫ a, ∫ b, f a b ∂β ∂α = ∫ b, ∫ a, f a b ∂α ∂β :=
  integral_integral_swap (cintF (α.prod β) hf)

theorem prodF {f : A × B → ℝ} (hf : Continuous f) : ∫ p, f p ∂(α.prod β) = ∫ a, ∫ b, f (a, b) ∂β ∂α :=
  integral_prod _ (cintF (α.prod β) hf)

theorem contF {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P] {f : P → B → ℝ}
    (hf : Continuous fun p : P × B => f p.1 p.2) : Continuous fun a => ∫ b, f a b ∂β := by
  have h := continuous_parametric_integral_of_continuous (μ := β) (s := Set.univ) (f := f) hf isCompact_univ
  simpa using h

end compact

section semigroup

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (K : C(X × X, ℝ))

/-- The iterated kernels compose. -/
theorem iter_add (a b : ℕ) (x y : X) :
    iter μ K (a + b + 1) (x, y) = ∫ z, iter μ K a (x, z) * iter μ K b (z, y) ∂μ := by
  induction a generalizing x with
  | zero => rw [zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b + 1 = (a + b + 1) + 1 by ring]
    show ∫ w, K (x, w) * iter μ K (a + b + 1) (w, y) ∂μ = ∫ z, (∫ w, K (x, w) * iter μ K a (w, z) ∂μ) * iter μ K b (z, y) ∂μ
    have c1 := (iter μ K a).continuous
    have c2 := (iter μ K b).continuous
    have hc : Continuous fun p : X × X => K (x, p.1) * iter μ K a (p.1, p.2) * iter μ K b (p.2, y) := by fun_prop
    calc _ = ∫ w, ∫ z, K (x, w) * iter μ K a (w, z) * iter μ K b (z, y) ∂μ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only
          rw [ih, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = ∫ z, ∫ w, K (x, w) * iter μ K a (w, z) * iter μ K b (z, y) ∂μ ∂μ := swapF μ μ hc
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => integral_mul_const _ _)

theorem iter_symm (hK : ∀ x y, K (x, y) = K (y, x)) (n : ℕ) (x y : X) : iter μ K n (x, y) = iter μ K n (y, x) := by
  induction n generalizing x y with
  | zero => exact hK x y
  | succ n ih =>
    have h1 := iter_add μ K n 0 x y
    rw [add_zero] at h1
    rw [h1]
    show _ = ∫ z, K (y, z) * iter μ K n (z, x) ∂μ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show iter μ K n (x, z) * K (z, y) = K (y, z) * iter μ K n (z, x)
    rw [ih, hK, mul_comm]

theorem iter_nonneg (hK : ∀ p, 0 ≤ K p) (n : ℕ) (p : X × X) : 0 ≤ iter μ K n p := by
  induction n generalizing p with
  | zero => exact hK p
  | succ n ih => exact integral_nonneg fun z => mul_nonneg (hK _) (ih _)

end semigroup

/-! ## The chain with its rungs -/

section chain

variable {N : ℕ} {S : Type} [Fintype S] (sh : Fin 3 → S → S) (β : ℝ)

/-- The weight of one step from the slice `U` to the slice `V` through the rungs `W`. -/
def stepW (U : Links N S) (W : Rungs N S) (V : Links N S) : ℝ :=
  Real.exp (-(β / 2 * sAct sh U)) * Real.exp (-(β * tAct sh U W V)) * Real.exp (-(β / 2 * sAct sh V))

theorem continuous_stepW : Continuous fun p : Links N S × Rungs N S × Links N S => stepW sh β p.1 p.2.1 p.2.2 := by
  unfold stepW
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · exact Real.continuous_exp.comp (continuous_const.mul ((continuous_sAct sh).comp continuous_fst)).neg
  · exact (continuous_stepIntegrand sh β).comp
      (f := fun p : Links N S × Rungs N S × Links N S => ((p.1, p.2.2), p.2.1)) (by fun_prop)
  · exact Real.continuous_exp.comp (continuous_const.mul ((continuous_sAct sh).comp (by fun_prop))).neg

/-- One step on pairs (rungs so far, slice): from `(A, U)` to `(B, V)` through the rungs `A⁻¹ B`. -/
def loopKer : C((Rungs N S × Links N S) × (Rungs N S × Links N S), ℝ) :=
  ⟨fun p => stepW sh β p.1.2 (fun x => (p.1.1 x)⁻¹ * p.2.1 x) p.2.2,
    (continuous_stepW sh β).comp (f := fun p : (Rungs N S × Links N S) × (Rungs N S × Links N S) =>
      (p.1.2, (fun x => (p.1.1 x)⁻¹ * p.2.1 x), p.2.2)) (by fun_prop)⟩

theorem loopKer_apply (A B : Rungs N S) (U V : Links N S) :
    loopKer sh β ((A, U), (B, V)) = stepW sh β U (fun x => (A x)⁻¹ * B x) V := rfl

theorem loopKer_nonneg (p : (Rungs N S × Links N S) × (Rungs N S × Links N S)) : 0 ≤ loopKer sh β p := by
  show 0 ≤ stepW sh β _ _ _
  unfold stepW; positivity

theorem loopKer_symm (y z : Rungs N S × Links N S) : loopKer sh β (y, z) = loopKer sh β (z, y) := by
  show stepW sh β _ _ _ = stepW sh β _ _ _
  unfold stepW
  rw [← tAct_symm sh y.2 z.2 (fun x => (y.1 x)⁻¹ * z.1 x)]
  simp only [mul_inv_rev, inv_inv]
  ring

/-- The measure on pairs (rungs, slice). -/
abbrev pairM (N : ℕ) (S : Type) [Fintype S] : Measure (Rungs N S × Links N S) := (rungHaar N S).prod (linkHaar N S)

/-- A left translation of the rungs preserves the measure on pairs. -/
theorem pairM_left (g : Rungs N S) (F : Rungs N S × Links N S → ℝ) (hF : Continuous F) :
    ∫ z, F ((fun x => g x * z.1 x), z.2) ∂pairM N S = ∫ z, F z ∂pairM N S := by
  rw [prodF _ _ (f := fun z : Rungs N S × Links N S => F ((fun x => g x * z.1 x), z.2)) (hF.comp (by fun_prop)),
    prodF _ _ hF]
  exact (rungHaar_mul_left g).integral_comp' (f := rungLeft g) fun W => ∫ V, F (W, V) ∂linkHaar N S

theorem iter_left (n : ℕ) (g A B : Rungs N S) (U V : Links N S) :
    iter (pairM N S) (loopKer sh β) n (((fun x => g x * A x), U), ((fun x => g x * B x), V)) =
      iter (pairM N S) (loopKer sh β) n ((A, U), (B, V)) := by
  induction n generalizing A U with
  | zero =>
    show loopKer sh β _ = loopKer sh β _
    rw [loopKer_apply, loopKer_apply]
    congr 1
    funext x; group
  | succ n ih =>
    show ∫ z, loopKer sh β (((fun x => g x * A x), U), z) * iter (pairM N S) (loopKer sh β) n (z, ((fun x => g x * B x), V))
      ∂pairM N S = ∫ z, loopKer sh β ((A, U), z) * iter (pairM N S) (loopKer sh β) n (z, (B, V)) ∂pairM N S
    have c1 := (loopKer (N := N) sh β).continuous
    have c2 := (iter (pairM N S) (loopKer sh β) n).continuous
    have hF : Continuous fun z => loopKer sh β (((fun x => g x * A x), U), z) *
        iter (pairM N S) (loopKer sh β) n (z, ((fun x => g x * B x), V)) :=
      (c1.comp (continuous_const.prodMk continuous_id)).mul (c2.comp (continuous_id.prodMk continuous_const))
    refine (pairM_left g _ hF).symm.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    show loopKer sh β (((fun x => g x * A x), U), ((fun x => g x * z.1 x), z.2)) *
        iter (pairM N S) (loopKer sh β) n (((fun x => g x * z.1 x), z.2), ((fun x => g x * B x), V)) =
      loopKer sh β ((A, U), (z.1, z.2)) * iter (pairM N S) (loopKer sh β) n ((z.1, z.2), (B, V))
    rw [ih, loopKer_apply, loopKer_apply]
    congr 2
    funext x; group

/-- The weight of a chain of `k + 1` steps from `U` to `V` with rungs `W` and slices `z` between. -/
def chainW : (k : ℕ) → Links N S → Links N S → (Fin (k + 1) → Rungs N S) → (Fin k → Links N S) → ℝ
  | 0, U, V, W, _ => stepW sh β U (W 0) V
  | k + 1, U, V, W, z => stepW sh β U (W 0) (z 0) * chainW k (z 0) V (Fin.tail W) (Fin.tail z)

/-- The product of the rungs of a chain. -/
def chainP : (k : ℕ) → (Fin (k + 1) → Rungs N S) → Rungs N S
  | 0, W => W 0
  | k + 1, W => fun x => W 0 x * chainP k (Fin.tail W) x

theorem continuous_tail {Y : Type*} [TopologicalSpace Y] (k : ℕ) :
    Continuous fun W : Fin (k + 1) → Y => (Fin.tail W : Fin k → Y) :=
  continuous_pi fun i => continuous_apply i.succ

theorem continuous_chainP (k : ℕ) : Continuous (chainP (N := N) (S := S) k) := by
  induction k with
  | zero => exact continuous_apply 0
  | succ k ih =>
    have h := ih.comp (continuous_tail (Y := Rungs N S) (k + 1))
    exact continuous_pi fun x => ((continuous_apply x).comp (continuous_apply 0)).mul ((continuous_apply x).comp h)

theorem continuous_chainW (k : ℕ) :
    Continuous fun p : Links N S × Links N S × (Fin (k + 1) → Rungs N S) × (Fin k → Links N S) =>
      chainW sh β k p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  induction k with
  | zero =>
    exact (continuous_stepW sh β).comp (f := fun p : Links N S × Links N S × (Fin (0 + 1) → Rungs N S) ×
      (Fin 0 → Links N S) => (p.1, p.2.2.1 0, p.2.1)) (continuous_fst.prodMk
        (((continuous_apply 0).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_fst.comp continuous_snd)))
  | succ k ih =>
    refine ((continuous_stepW sh β).comp (f := fun p : Links N S × Links N S × (Fin (k + 1 + 1) → Rungs N S) ×
      (Fin (k + 1) → Links N S) => (p.1, p.2.2.1 0, p.2.2.2 0)) (continuous_fst.prodMk
        (((continuous_apply 0).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          ((continuous_apply 0).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).mul (ih.comp
        (f := fun p : Links N S × Links N S × (Fin (k + 1 + 1) → Rungs N S) × (Fin (k + 1) → Links N S) =>
          (p.2.2.2 0, p.2.1, Fin.tail p.2.2.1, Fin.tail p.2.2.2)) ?_)
    refine Continuous.prodMk ((continuous_apply 0).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      (Continuous.prodMk (continuous_fst.comp continuous_snd) (Continuous.prodMk ?_ ?_))
    · exact (continuous_tail (k + 1)).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    · exact (continuous_tail k).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- An integral over `k + 1` variables, the first one apart. -/
theorem integral_cons {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (k : ℕ) {F : (Fin (k + 1) → Y) → ℝ} (hF : Continuous F) :
    ∫ W, F W ∂(Measure.pi fun _ : Fin (k + 1) => ν) =
      ∫ y, ∫ W, F (Fin.cons y W) ∂(Measure.pi fun _ : Fin k => ν) ∂ν := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => Y) 0).symm)]
  have hv : ∀ p : Y × (Fin k → Y), F ((MeasurableEquiv.piFinSuccAbove (fun _ => Y) 0).symm p) = F (Fin.cons p.1 p.2) :=
    fun p => congrArg F (Fin.insertNth_zero' p.1 p.2)
  simp only [hv]
  exact prodF _ _ (f := fun p : Y × (Fin k → Y) => F (Fin.cons p.1 p.2)) (hF.comp (by fun_prop))

/-- **A chain with its rungs is the iterated kernel on pairs**, the product of the rungs kept. -/
theorem integral_chain (k : ℕ) {Φ : Rungs N S → ℝ} (hΦ : Continuous Φ) (U V : Links N S) :
    ∫ W, ∫ z, Φ (chainP k W) * chainW sh β k U V W z ∂(Measure.pi fun _ : Fin k => linkHaar N S)
        ∂(Measure.pi fun _ : Fin (k + 1) => rungHaar N S) =
      ∫ h, Φ h * iter (pairM N S) (loopKer sh β) k ((fun _ => 1, U), (h, V)) ∂rungHaar N S := by
  induction k generalizing Φ U with
  | zero =>
    rw [integral_cons _ 0 (contF _ (f := fun (W : Fin 1 → Rungs N S) (z : Fin 0 → Links N S) =>
      Φ (chainP 0 W) * chainW sh β 0 U V W z) ((hΦ.comp ((continuous_chainP 0).comp continuous_fst)).mul
        ((continuous_chainW sh β 0).comp (f := fun p : (Fin 1 → Rungs N S) × (Fin 0 → Links N S) =>
          (U, V, p.1, p.2)) (by fun_prop))))]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show ∫ W : Fin 0 → Rungs N S, ∫ z : Fin 0 → Links N S, Φ h * stepW sh β U h V ∂_ ∂_ = Φ h * loopKer sh β _
    rw [loopKer_apply]
    simp
  | succ k ih =>
    set ℓ := iter (pairM N S) (loopKer sh β) k with hℓ
    have cℓ := ℓ.continuous
    have cL := (loopKer (N := N) sh β).continuous
    have cs := continuous_stepW (N := N) sh β
    have cW := continuous_chainW (N := N) sh β k
    have cP := continuous_chainP (N := N) (S := S) k
    -- peel off the first rungs and the first slice
    have hc0 : Continuous fun p : (Fin (k + 1 + 1) → Rungs N S) × (Fin (k + 1) → Links N S) =>
        Φ (chainP (k + 1) p.1) * chainW sh β (k + 1) U V p.1 p.2 :=
      (hΦ.comp ((continuous_chainP (k + 1)).comp continuous_fst)).mul ((continuous_chainW sh β (k + 1)).comp
        (f := fun p : (Fin (k + 1 + 1) → Rungs N S) × (Fin (k + 1) → Links N S) => (U, V, p.1, p.2)) (by fun_prop))
    rw [integral_cons _ (k + 1) (contF _ (f := fun W z => Φ (chainP (k + 1) W) * chainW sh β (k + 1) U V W z) hc0)]
    have hR : ∀ h, Φ h * iter (pairM N S) (loopKer sh β) (k + 1) ((fun _ => 1, U), (h, V)) =
        ∫ W, ∫ z, Φ h * (stepW sh β U W z * ℓ ((W, z), (h, V))) ∂linkHaar N S ∂rungHaar N S := fun h => by
      show Φ h * ∫ y, loopKer sh β ((fun _ => 1, U), y) * ℓ (y, (h, V)) ∂pairM N S = _
      rw [← integral_const_mul, prodF _ _ (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun W => integral_congr_ae (Eventually.of_forall fun z => ?_))
      simp only [loopKer_apply, inv_one, one_mul]
    simp only [hR]
    have cR : Continuous fun p : Rungs N S × Rungs N S × Links N S =>
        Φ p.1 * (stepW sh β U p.2.1 p.2.2 * ℓ ((p.2.1, p.2.2), (p.1, V))) :=
      (hΦ.comp continuous_fst).mul ((cs.comp (f := fun p : Rungs N S × Rungs N S × Links N S => (U, p.2.1, p.2.2))
        (by fun_prop)).mul (cℓ.comp (by fun_prop)))
    rw [swapF _ _ (f := fun h W => ∫ z, Φ h * (stepW sh β U W z * ℓ ((W, z), (h, V))) ∂linkHaar N S)
      (contF _ (f := fun (p : Rungs N S × Rungs N S) z => Φ p.1 * (stepW sh β U p.2 z * ℓ ((p.2, z), (p.1, V))))
        (cR.comp (f := fun q : (Rungs N S × Rungs N S) × Links N S => (q.1.1, q.1.2, q.2)) (by fun_prop)))]
    refine integral_congr_ae (Eventually.of_forall fun W₀ => ?_)
    simp only
    rw [swapF _ _ (f := fun h z => Φ h * (stepW sh β U W₀ z * ℓ ((W₀, z), (h, V))))
      (cR.comp (f := fun q : Rungs N S × Links N S => (q.1, W₀, q.2)) (by fun_prop))]
    -- the left side, the first slice apart
    have hcons : Continuous fun q : (Fin (k + 1) → Rungs N S) × Links N S × (Fin k → Links N S) =>
        Φ (fun x => W₀ x * chainP k q.1 x) * (stepW sh β U W₀ q.2.1 * chainW sh β k q.2.1 V q.1 q.2.2) := by
      refine (hΦ.comp (continuous_pi fun x => continuous_const.mul ((continuous_apply x).comp (cP.comp continuous_fst)))).mul
        ((cs.comp (f := fun q : (Fin (k + 1) → Rungs N S) × Links N S × (Fin k → Links N S) => (U, W₀, q.2.1))
          (by fun_prop)).mul (cW.comp (f := fun q : (Fin (k + 1) → Rungs N S) × Links N S × (Fin k → Links N S) =>
            (q.2.1, V, q.1, q.2.2)) (by fun_prop)))
    have hL : ∀ W : Fin (k + 1) → Rungs N S,
        ∫ z, Φ (chainP (k + 1) (Fin.cons W₀ W : Fin (k + 1 + 1) → Rungs N S)) *
            chainW sh β (k + 1) U V (Fin.cons W₀ W : Fin (k + 1 + 1) → Rungs N S) z
              ∂(Measure.pi fun _ : Fin (k + 1) => linkHaar N S) =
          ∫ z₀, ∫ z, Φ (fun x => W₀ x * chainP k W x) * (stepW sh β U W₀ z₀ * chainW sh β k z₀ V W z)
            ∂(Measure.pi fun _ : Fin k => linkHaar N S) ∂linkHaar N S := fun W => by
      rw [integral_cons _ k (F := fun z => Φ (chainP (k + 1) (Fin.cons W₀ W : Fin (k + 1 + 1) → Rungs N S)) *
        chainW sh β (k + 1) U V (Fin.cons W₀ W : Fin (k + 1 + 1) → Rungs N S) z)
        (hc0.comp (f := fun z => ((Fin.cons W₀ W : Fin (k + 1 + 1) → Rungs N S), z)) (by fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun z₀ => integral_congr_ae (Eventually.of_forall fun z => ?_))
      simp only [chainP, chainW, Fin.cons_zero, Fin.tail_cons]
    simp only [hL]
    rw [swapF _ _ (f := fun W z₀ => ∫ z, Φ (fun x => W₀ x * chainP k W x) * (stepW sh β U W₀ z₀ * chainW sh β k z₀ V W z)
      ∂(Measure.pi fun _ : Fin k => linkHaar N S)) (contF _ (f := fun (p : (Fin (k + 1) → Rungs N S) × Links N S) z =>
        Φ (fun x => W₀ x * chainP k p.1 x) * (stepW sh β U W₀ p.2 * chainW sh β k p.2 V p.1 z))
        (hcons.comp (f := fun q : ((Fin (k + 1) → Rungs N S) × Links N S) × (Fin k → Links N S) =>
          (q.1.1, q.1.2, q.2)) (by fun_prop)))]
    refine integral_congr_ae (Eventually.of_forall fun z₀ => ?_)
    have h1 : ∀ (W : Fin (k + 1) → Rungs N S) (z : Fin k → Links N S),
        Φ (fun x => W₀ x * chainP k W x) * (stepW sh β U W₀ z₀ * chainW sh β k z₀ V W z) =
          stepW sh β U W₀ z₀ * (Φ (fun x => W₀ x * chainP k W x) * chainW sh β k z₀ V W z) := fun W z => by ring
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun W =>
      (integral_congr_ae (Eventually.of_forall fun z => h1 W z)).trans (integral_const_mul _ _))) ?_
    rw [integral_const_mul, ih (Φ := fun h => Φ fun x => W₀ x * h x) (hΦ.comp (by fun_prop)) z₀]
    have h2 : ∀ h, Φ h * (stepW sh β U W₀ z₀ * ℓ ((W₀, z₀), (h, V))) =
        stepW sh β U W₀ z₀ * (Φ h * ℓ ((W₀, z₀), (h, V))) := fun h => by ring
    simp only [h2, integral_const_mul]
    congr 1
    rw [← (rungHaar_mul_left W₀).integral_comp' (f := rungLeft W₀) fun h => Φ h * ℓ ((W₀, z₀), (h, V))]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show Φ (fun x => W₀ x * h x) * ℓ ((fun _ => 1, z₀), (h, V)) =
      Φ (fun x => W₀ x * h x) * ℓ ((W₀, z₀), ((fun x => W₀ x * h x), V))
    have h3 := iter_left sh β k W₀ (fun _ => 1) h z₀ V
    simp only [mul_one] at h3
    rw [hℓ, h3]

/-! ## Two halves -/

/-- **Two copies of one measure**: `∫∫ ⟨v(A), v(h)⟩² f(A) f(h) ≥ (1/d) ∫∫ f(A) f(h)` for unit vectors `v` in `ℝ^d`. -/
theorem halves {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {ι : Type} [Fintype ι] {v : ι → Y → ℝ} (hv : ∀ j, Continuous (v j))
    (h1 : ∀ y, ∑ j, v j y * v j y = 1) {f : Y → ℝ} (hf : Continuous f) :
    ∫ A, ∫ h, f A * f h ∂ν ∂ν ≤ Fintype.card ι * ∫ A, ∫ h, (∑ j, v j A * v j h) ^ 2 * (f A * f h) ∂ν ∂ν := by
  set m : ι → ι → ℝ := fun i j => ∫ y, v i y * v j y * f y ∂ν with hm
  have ci : ∀ i j, Continuous fun y => v i y * v j y * f y := fun i j => ((hv i).mul (hv j)).mul hf
  have e1 : ∫ A, ∫ h, (∑ j, v j A * v j h) ^ 2 * (f A * f h) ∂ν ∂ν = ∑ i, ∑ j, m i j ^ 2 := by
    have h2 : ∀ A h, (∑ j, v j A * v j h) ^ 2 * (f A * f h) =
        ∑ i, ∑ j, (v i A * v j A * f A) * (v i h * v j h * f h) := fun A h => by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∀ A, ∫ h, (∑ j, v j A * v j h) ^ 2 * (f A * f h) ∂ν = ∑ i, ∑ j, (v i A * v j A * f A) * m i j := fun A => by
      simp only [h2]
      have c3 : ∀ i j, Continuous fun h => v i A * v j A * f A * (v i h * v j h * f h) := fun i j =>
        continuous_const.mul (ci i j)
      have c4 : ∀ i, Continuous fun h => ∑ j, v i A * v j A * f A * (v i h * v j h * f h) := fun i =>
        continuous_finsetSum _ fun j _ => c3 i j
      rw [integral_finsetSum _ fun i _ => cintF ν (c4 i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => cintF ν (c3 i j)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    simp only [h3]
    have c3 : ∀ i j, Continuous fun A => v i A * v j A * f A * m i j := fun i j => (ci i j).mul continuous_const
    have c4 : ∀ i, Continuous fun A => ∑ j, v i A * v j A * f A * m i j := fun i => continuous_finsetSum _ fun j _ => c3 i j
    rw [integral_finsetSum _ fun i _ => cintF ν (c4 i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => cintF ν (c3 i j)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, sq]
  have e2 : ∫ A, ∫ h, f A * f h ∂ν ∂ν = (∑ j, m j j) ^ 2 := by
    have h2 : ∑ j, m j j = ∫ y, f y ∂ν := by
      rw [← integral_finsetSum _ fun j _ => cintF ν (ci j j)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← Finset.sum_mul, h1, one_mul]
    rw [h2, sq, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun A => integral_const_mul _ _)
  rw [e1, e2]
  calc (∑ j, m j j) ^ 2 ≤ Fintype.card ι * ∑ j, m j j ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) fun j => m j j
        simpa using this
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (f := fun l => m j l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)) (Nat.cast_nonneg _)

variable {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ} {f : SUN N → ℝ}

/-- The integral over the closed chains of `k + 1` steps of a function of the product of the rungs. -/
def loopZ (k : ℕ) (Φ : Rungs N S → ℝ) : ℝ :=
  ∫ U, ∫ h, Φ h * iter (pairM N S) (loopKer sh β) k ((fun _ => 1, U), (h, U)) ∂rungHaar N S ∂linkHaar N S

/-- **An even closed chain is two copies of its half**, seen by any function of the loop. -/
theorem loopZ_halves (m : ℕ) {Φ : Rungs N S → ℝ} (hΦ : Continuous Φ) :
    loopZ sh β (m + m + 1) Φ = ∫ U, ∫ y, ∫ A, ∫ h, Φ (fun x => (A x)⁻¹ * h x) *
      (iter (pairM N S) (loopKer sh β) m ((A, U), y) * iter (pairM N S) (loopKer sh β) m ((h, U), y))
        ∂rungHaar N S ∂rungHaar N S ∂pairM N S ∂linkHaar N S := by
  unfold loopZ
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  set ℓ := iter (pairM N S) (loopKer (N := N) sh β) m with hℓ
  have cℓ := ℓ.continuous
  have cF : Continuous fun q : (Rungs N S × Links N S) × Rungs N S × Rungs N S =>
      Φ (fun x => (q.2.1 x)⁻¹ * q.2.2 x) * (ℓ ((q.2.1, U), q.1) * ℓ ((q.2.2, U), q.1)) :=
    (hΦ.comp (by fun_prop)).mul ((cℓ.comp (by fun_prop)).mul (cℓ.comp (by fun_prop)))
  have key : ∀ A : Rungs N S, ∫ h, Φ h * iter (pairM N S) (loopKer sh β) (m + m + 1) ((fun _ => 1, U), (h, U))
      ∂rungHaar N S = ∫ y, ∫ h, Φ (fun x => (A x)⁻¹ * h x) * (ℓ ((A, U), y) * ℓ ((h, U), y)) ∂rungHaar N S ∂pairM N S :=
    fun A => by
    rw [← swapF (rungHaar N S) (pairM N S) (f := fun h y => Φ (fun x => (A x)⁻¹ * h x) * (ℓ ((A, U), y) * ℓ ((h, U), y)))
      (cF.comp (f := fun p : Rungs N S × Rungs N S × Links N S => (p.2, A, p.1)) (by fun_prop))]
    rw [← (rungHaar_mul_left A).integral_comp' (f := rungLeft A) fun h =>
      ∫ y, Φ (fun x => (A x)⁻¹ * h x) * (ℓ ((A, U), y) * ℓ ((h, U), y)) ∂pairM N S]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show _ = ∫ y, Φ (fun x => (A x)⁻¹ * (A x * h x)) * (ℓ ((A, U), y) * ℓ (((fun x => A x * h x), U), y)) ∂pairM N S
    simp only [inv_mul_cancel_left]
    rw [integral_const_mul]
    congr 1
    have h3 := iter_left sh β (m + m + 1) A (fun _ => 1) h U U
    simp only [mul_one] at h3
    rw [← h3, iter_add]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [iter_symm _ _ (loopKer_symm sh β) m y]
  simp only
  have h4 := integral_congr_ae (μ := rungHaar N S) (Eventually.of_forall key)
  rw [integral_const, probReal_univ, one_smul] at h4
  rw [h4]
  exact swapF (rungHaar N S) (pairM N S) (f := fun A y => ∫ h, Φ (fun x => (A x)⁻¹ * h x) * (ℓ ((A, U), y) * ℓ ((h, U), y))
    ∂rungHaar N S) (contF _ (f := fun (p : Rungs N S × Rungs N S × Links N S) h => Φ (fun x => (p.1 x)⁻¹ * h x) *
      (ℓ ((p.1, U), p.2) * ℓ ((h, U), p.2))) (cF.comp (f := fun q : (Rungs N S × Rungs N S × Links N S) × Rungs N S =>
        (q.1.2, q.1.1, q.2)) (by fun_prop)))

/-- **The square of a loop does not vanish on average**: at least `1/d` on every even closed chain. -/
theorem loop_sq_ge (hv : ∀ j, Continuous (v j)) (h1 : ∀ g, ∑ j, v j g * v j g = 1)
    (hf : ∀ g h, f (g⁻¹ * h) = ∑ j, v j g * v j h) (hfc : Continuous f) (m : ℕ) (p : S) :
    loopZ (N := N) sh β (m + m + 1) (fun _ => 1) ≤
      Fintype.card ι * loopZ (N := N) sh β (m + m + 1) fun h => f (h p) ^ 2 := by
  rw [loopZ_halves sh β m continuous_const, loopZ_halves sh β m (Φ := fun h : Rungs N S => f (h p) ^ 2) (by fun_prop)]
  set ℓ := iter (pairM N S) (loopKer (N := N) sh β) m with hℓ
  have cℓ := ℓ.continuous
  have c1 : Continuous fun q : ((Links N S × Rungs N S × Links N S) × Rungs N S) × Rungs N S =>
      (1 : ℝ) * (ℓ ((q.1.2, q.1.1.1), q.1.1.2) * ℓ ((q.2, q.1.1.1), q.1.1.2)) := by fun_prop
  have c2 : Continuous fun q : ((Links N S × Rungs N S × Links N S) × Rungs N S) × Rungs N S =>
      f ((q.1.2 p)⁻¹ * q.2 p) ^ 2 * (ℓ ((q.1.2, q.1.1.1), q.1.1.2) * ℓ ((q.2, q.1.1.1), q.1.1.2)) := by fun_prop
  have d1 := contF (rungHaar N S) (f := fun (q : Links N S × Rungs N S × Links N S) A => ∫ h,
    (1 : ℝ) * (ℓ ((A, q.1), q.2) * ℓ ((h, q.1), q.2)) ∂rungHaar N S) (contF (rungHaar N S)
      (f := fun (q : (Links N S × Rungs N S × Links N S) × Rungs N S) h =>
        (1 : ℝ) * (ℓ ((q.2, q.1.1), q.1.2) * ℓ ((h, q.1.1), q.1.2))) c1)
  have d2 := contF (rungHaar N S) (f := fun (q : Links N S × Rungs N S × Links N S) A => ∫ h,
    f ((A p)⁻¹ * h p) ^ 2 * (ℓ ((A, q.1), q.2) * ℓ ((h, q.1), q.2)) ∂rungHaar N S) (contF (rungHaar N S)
      (f := fun (q : (Links N S × Rungs N S × Links N S) × Rungs N S) h =>
        f ((q.2 p)⁻¹ * h p) ^ 2 * (ℓ ((q.2, q.1.1), q.1.2) * ℓ ((h, q.1.1), q.1.2))) c2)
  have e1 := contF (pairM N S) (f := fun (U : Links N S) (y : Rungs N S × Links N S) => ∫ A, ∫ h,
    (1 : ℝ) * (ℓ ((A, U), y) * ℓ ((h, U), y)) ∂rungHaar N S ∂rungHaar N S) d1
  have e2 := contF (pairM N S) (f := fun (U : Links N S) (y : Rungs N S × Links N S) => ∫ A, ∫ h,
    f ((A p)⁻¹ * h p) ^ 2 * (ℓ ((A, U), y) * ℓ ((h, U), y)) ∂rungHaar N S ∂rungHaar N S) d2
  rw [← integral_const_mul]
  refine integral_mono (cintF _ e1) (cintF _ (continuous_const.mul e2)) fun U => ?_
  simp only
  rw [← integral_const_mul]
  refine integral_mono (cintF _ (d1.comp (f := fun y => (U, y)) (by fun_prop)))
    (cintF _ (continuous_const.mul (d2.comp (f := fun y => (U, y)) (by fun_prop)))) fun y => ?_
  have h := halves (rungHaar N S) (v := fun j (A : Rungs N S) => v j (A p)) (fun j => (hv j).comp (continuous_apply p))
    (fun A => h1 (A p)) (f := fun A => ℓ ((A, U), y)) (by fun_prop)
  simp only [one_mul, hf]
  exact h

end chain

end RH.YmChainJoins

#print axioms RH.YmChainJoins.loop_sq_ge
