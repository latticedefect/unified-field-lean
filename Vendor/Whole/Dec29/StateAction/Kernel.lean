import Vendor.Whole.Dec23.TransferOperator.KernelTrace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The trace of a kernel that moves with a parameter: the derivative as a sum over the states

Tom, 2026-12-29: "Spectral form. Write the difference over the excited states of the box and see what must be bounded".

`K s` is a continuous kernel on a compact space that moves with `s`, with derivative `K'` at `β`. Its cyclic integrals `cyclic (K s) n` are the traces of the powers of its operator.

* `hasDerivAt_kerOp`: the operator moves with the derivative `kerOp K'`, in the operator norm.
* `hasDerivAt_cyclic`: so do the cyclic integrals (`iterD`).
* **`hasSum_cyclicD`**: over a basis of eigenvectors `e_i` of `K β`, with eigenvalues `λ_i`, the derivative of the trace is `∑ n λ_i^{n−1} ⟪e_i, K' e_i⟫`. The states stay fixed: no derivative of an eigenvalue is used.
* `hasDerivAt_curve`, `hasDerivAt_expKer`: the kernels `∫ e^{−s E(y, w)} dν(w)` move with the derivative `−∫ E e^{−s E}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.StateAction

open MeasureTheory Filter Topology RH.TransferOperator

section kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem int_cpt {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The composition of kernels, as a continuous bilinear map. -/
def compL : C(X × X, ℝ) →L[ℝ] C(X × X, ℝ) →L[ℝ] C(X × X, ℝ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (comp μ)
    (fun K₁ K₂ K' => by
      ext ⟨x, y⟩
      show ∫ z, (K₁ (x, z) + K₂ (x, z)) * K' (z, y) ∂μ = ∫ z, K₁ (x, z) * K' (z, y) ∂μ + ∫ z, K₂ (x, z) * K' (z, y) ∂μ
      rw [← integral_add (int_cpt (by fun_prop)) (int_cpt (by fun_prop))]
      exact integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _))
    (fun c K K' => by
      ext ⟨x, y⟩
      show ∫ z, (c * K (x, z)) * K' (z, y) ∂μ = c * ∫ z, K (x, z) * K' (z, y) ∂μ
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_assoc _ _ _))
    (fun K K₁ K₂ => by
      ext ⟨x, y⟩
      show ∫ z, K (x, z) * (K₁ (z, y) + K₂ (z, y)) ∂μ = ∫ z, K (x, z) * K₁ (z, y) ∂μ + ∫ z, K (x, z) * K₂ (z, y) ∂μ
      rw [← integral_add (int_cpt (by fun_prop)) (int_cpt (by fun_prop))]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _))
    (fun c K K' => by
      ext ⟨x, y⟩
      show ∫ z, K (x, z) * (c * K' (z, y)) ∂μ = c * ∫ z, K (x, z) * K' (z, y) ∂μ
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)))
    (μ.real Set.univ) fun K K' => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
      show ‖∫ z, K (p.1, z) * K' (z, p.2) ∂μ‖ ≤ _
      refine (norm_integral_le_of_norm_le_const (C := ‖K‖ * ‖K'‖) (Eventually.of_forall fun z => ?_)).trans (le_of_eq (by ring))
      rw [norm_mul]
      exact mul_le_mul (K.norm_coe_le_norm _) (K'.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

theorem compL_apply (K K' : C(X × X, ℝ)) : compL μ K K' = comp μ K K' := rfl

/-- The operator, as a continuous linear map of the kernel. -/
def kerOpL : C(X × X, ℝ) →L[ℝ] (L2 μ →L[ℝ] L2 μ) :=
  LinearMap.mkContinuous
    { toFun := kerOp μ
      map_add' := fun K K' => by
        refine ContinuousLinearMap.ext fun f => ext_inner_left ℝ fun g => ?_
        rw [ContinuousLinearMap.add_apply, inner_add_right, inner_kerOp, inner_kerOp, inner_kerOp, ← integral_add (integrable_form μ K f g) (integrable_form μ K' f g)]
        exact integral_congr_ae (Eventually.of_forall fun p => add_mul _ _ _)
      map_smul' := fun c K => by
        refine ContinuousLinearMap.ext fun f => ext_inner_left ℝ fun g => ?_
        rw [RingHom.id_apply, ContinuousLinearMap.smul_apply, inner_smul_right, inner_kerOp, inner_kerOp, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p => mul_assoc _ _ _) }
    (‖BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ‖ * ‖ContinuousMap.toLp (E := ℝ) 2 μ ℝ‖) fun K => by
      show ‖(BoundedContinuousFunction.toLp 2 μ ℝ).comp (smooth μ K)‖ ≤ _
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans ?_) (norm_nonneg _)
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      show ‖ContinuousMap.toLp 2 μ ℝ (K.curry x)‖ ≤ _
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => K.norm_coe_le_norm (x, y)

theorem kerOpL_apply (K : C(X × X, ℝ)) : kerOpL μ K = kerOp μ K := rfl

/-- **The operator moves with the operator of the derivative.** -/
theorem hasDerivAt_kerOp {K : ℝ → C(X × X, ℝ)} {K' : C(X × X, ℝ)} {β : ℝ} (h : HasDerivAt K K' β) : HasDerivAt (fun s => kerOp μ (K s)) (kerOp μ K') β :=
  (kerOpL μ).hasFDerivAt.comp_hasDerivAt β h

/-- The derivative of the iterated kernel. -/
def iterD (K K' : C(X × X, ℝ)) : ℕ → C(X × X, ℝ)
  | 0 => K'
  | n + 1 => comp μ K (iterD K K' n) + comp μ K' (iter μ K n)

theorem hasDerivAt_iter {K : ℝ → C(X × X, ℝ)} {K' : C(X × X, ℝ)} {β : ℝ} (h : HasDerivAt K K' β) (n : ℕ) : HasDerivAt (fun s => iter μ (K s) n) (iterD μ (K β) K' n) β := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hb : IsBoundedBilinearMap ℝ fun p : C(X × X, ℝ) × C(X × X, ℝ) => comp μ p.1 p.2 := (compL μ).isBoundedBilinearMap
    exact (hb.hasFDerivAt (K β, iter μ (K β) n)).comp_hasDerivAt β (h.prodMk ih)

/-- The integral over the diagonal. -/
def diagL : C(X × X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun K => ∫ x, K (x, x) ∂μ
      map_add' := fun K K' => integral_add (int_cpt (by fun_prop)) (int_cpt (by fun_prop))
      map_smul' := fun c K => integral_const_mul c _ }
    (μ.real Set.univ) fun K => (norm_integral_le_of_norm_le_const (C := ‖K‖) (Eventually.of_forall fun x => K.norm_coe_le_norm _)).trans (le_of_eq (mul_comm _ _))

theorem hasDerivAt_cyclic {K : ℝ → C(X × X, ℝ)} {K' : C(X × X, ℝ)} {β : ℝ} (h : HasDerivAt K K' β) (n : ℕ) :
    HasDerivAt (fun s => cyclic μ (K s) (n + 1)) (∫ x, iterD μ (K β) K' n (x, x) ∂μ) β := by
  have h1 := (diagL μ).hasFDerivAt.comp_hasDerivAt β (hasDerivAt_iter μ h n)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact cyclic_eq_iter μ (K s) n

/-- The trace of a product over a basis. -/
theorem hasSum_comp {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (L2 μ)) (P Q : C(X × X, ℝ)) :
    HasSum (fun i => inner ℝ (kerOp μ Q (kerOp μ P (e i))) (e i)) (∫ x, comp μ P Q (x, x) ∂μ) :=
  (hasSum_inner_kerOp μ e P (swapKer Q)).congr_fun fun i => (inner_kerOp_swap μ Q (e i) (kerOp μ P (e i))).symm

variable {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (L2 μ)) {K K' : C(X × X, ℝ)} {lam : ι → ℝ}

theorem iter_eig (he : ∀ i, kerOp μ K (e i) = lam i • e i) (n : ℕ) (i : ι) : kerOp μ (iter μ K n) (e i) = lam i ^ (n + 1) • e i := by
  induction n with
  | zero => simpa [iter] using he i
  | succ n ih => rw [iter, kerOp_comp, ContinuousLinearMap.comp_apply, ih, map_smul, he, smul_smul, ← pow_succ]

/-- The derivative of the iterated kernel in the state `i`. -/
theorem iterD_eig (hK : ∀ x y, K (x, y) = K (y, x)) (he : ∀ i, kerOp μ K (e i) = lam i • e i) (n : ℕ) (i : ι) :
    inner ℝ (kerOp μ (iterD μ K K' n) (e i)) (e i) = (n + 1) * lam i ^ n * inner ℝ (kerOp μ K' (e i)) (e i) := by
  induction n with
  | zero => simp [iterD]
  | succ n ih =>
    have h1 : kerOp μ (iterD μ K K' (n + 1)) = (kerOp μ K).comp (kerOp μ (iterD μ K K' n)) + (kerOp μ K').comp (kerOp μ (iter μ K n)) := by
      rw [← kerOp_comp, ← kerOp_comp]; exact (kerOpL μ).map_add _ _
    have h2 : inner ℝ (kerOp μ K (kerOp μ (iterD μ K K' n) (e i))) (e i) = lam i * inner ℝ (kerOp μ (iterD μ K K' n) (e i)) (e i) := by
      have := kerOp_symm μ hK (kerOp μ (iterD μ K K' n) (e i)) (e i)
      refine this.trans ?_
      show inner ℝ _ (kerOp μ K (e i)) = _
      rw [he, inner_smul_right]
    rw [h1, ContinuousLinearMap.add_apply, inner_add_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, ih, iter_eig μ e he, map_smul, real_inner_smul_left]
    push_cast; ring

/-- **The derivative of the trace as a sum over the states**, for the power `n + 2`. -/
theorem hasSum_cyclicD (hK : ∀ x y, K (x, y) = K (y, x)) (he : ∀ i, kerOp μ K (e i) = lam i • e i) (n : ℕ) :
    HasSum (fun i => (n + 2) * lam i ^ (n + 1) * inner ℝ (e i) (kerOp μ K' (e i))) (∫ x, iterD μ K K' (n + 1) (x, x) ∂μ) := by
  have h1 := (hasSum_comp μ e K (iterD μ K K' n)).add (hasSum_comp μ e K' (iter μ K n))
  have e1 : ∫ x, iterD μ K K' (n + 1) (x, x) ∂μ = ∫ x, comp μ K (iterD μ K K' n) (x, x) ∂μ + ∫ x, comp μ K' (iter μ K n) (x, x) ∂μ := (diagL μ).map_add _ _
  rw [e1]
  refine h1.congr_fun fun i => ?_
  have h3 : inner ℝ (kerOp μ (iter μ K n) (kerOp μ K' (e i))) (e i) = lam i ^ (n + 1) * inner ℝ (kerOp μ K' (e i)) (e i) := by
    have hp : ∀ m : ℕ, ∀ f : L2 μ, inner ℝ ((kerOp μ K ^ m) f) (e i) = lam i ^ m * inner ℝ f (e i) := fun m => by
      induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [pow_succ', show (kerOp μ K * kerOp μ K ^ m) f = kerOp μ K ((kerOp μ K ^ m) f) from rfl]
        refine (kerOp_symm μ hK ((kerOp μ K ^ m) f) (e i)).trans ?_
        show inner ℝ _ (kerOp μ K (e i)) = _
        rw [he, inner_smul_right, ih, pow_succ]; ring
    rw [kerOp_iter, hp]
  rw [he, map_smul, real_inner_smul_left, iterD_eig μ e hK he, h3, real_inner_comm (kerOp μ K' (e i)) (e i)]
  ring

end kernel

/-! ## Kernels of the form `∫ e^{−s E}` -/

/-- A family of continuous functions with a jointly continuous derivative moves in the uniform norm. -/
theorem hasDerivAt_curve {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {K : ℝ → C(Y, ℝ)} {k' : ℝ × Y → ℝ} (hk' : Continuous k') (hd : ∀ s y, HasDerivAt (fun s => K s y) (k' (s, y)) s) (β : ℝ) :
    HasDerivAt K ⟨fun y => k' (β, y), hk'.comp (by fun_prop)⟩ β := by
  set κ : C(ℝ, C(Y, ℝ)) := ContinuousMap.curry ⟨k', hk'⟩ with hκ
  have h1 : HasDerivAt (fun u => K β + ∫ s in β..u, κ s) (κ β) β := (κ.continuous.integral_hasStrictDerivAt β β).hasDerivAt.const_add (K β)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  ext y
  have h2 : (∫ s in β..u, κ s) y = ∫ s in β..u, k' (s, y) :=
    ((ContinuousMap.evalCLM ℝ y).intervalIntegral_comp_comm (κ.continuous.intervalIntegrable β u)).symm
  have h3 : ∫ s in β..u, k' (s, y) = K u y - K β y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s y) ((hk'.comp (by fun_prop : Continuous fun s : ℝ => (s, y))).intervalIntegrable β u)
  show K u y = K β y + (∫ s in β..u, κ s) y
  rw [h2, h3]; ring

section expKer

variable {W : Type*} [TopologicalSpace W] [CompactSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W] {ν : Measure W} [IsFiniteMeasure ν]

theorem hasDerivAt_int_exp {f : W → ℝ} (hf : Continuous f) (β : ℝ) : HasDerivAt (fun s => ∫ w, Real.exp (-(s * f w)) ∂ν) (-∫ w, f w * Real.exp (-(β * f w)) ∂ν) β := by
  have hu : ProbabilityTheory.integrableExpSet f ν = Set.univ := Set.eq_univ_of_forall fun t => by
    show Integrable (fun w => Real.exp (t * f w)) ν
    exact int_cpt (by fun_prop)
  have h1 := ProbabilityTheory.hasDerivAt_mgf (X := f) (μ := ν) (t := -β) (by rw [hu, interior_univ]; trivial)
  have h2 := h1.scomp β (hasDerivAt_neg β)
  have e1 : (fun s => ∫ w, Real.exp (-(s * f w)) ∂ν) = ProbabilityTheory.mgf f ν ∘ Neg.neg := by
    funext s
    show ∫ w, Real.exp (-(s * f w)) ∂ν = ∫ w, Real.exp (-s * f w) ∂ν
    simp only [neg_mul]
  have e2 : (-1 : ℝ) • ∫ w, f w * Real.exp (-β * f w) ∂ν = -∫ w, f w * Real.exp (-(β * f w)) ∂ν := by simp only [neg_mul, neg_smul, one_smul]
  rw [e1]
  exact h2.congr_deriv e2

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y] {E : Y × W → ℝ}

theorem continuous_expD (hE : Continuous E) : Continuous fun p : ℝ × Y => -∫ w, E (p.2, w) * Real.exp (-(p.1 * E (p.2, w))) ∂ν := by
  have h := continuous_parametric_integral_of_continuous (μ := ν) (f := fun (p : ℝ × Y) (w : W) => E (p.2, w) * Real.exp (-(p.1 * E (p.2, w)))) (by fun_prop) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h.neg

/-- **The kernels `∫ e^{−s E(y, w)} dν(w)` move with the derivative `−∫ E e^{−s E}`.** -/
theorem hasDerivAt_expKer (hE : Continuous E) {K : ℝ → C(Y, ℝ)} (hK : ∀ s y, K s y = ∫ w, Real.exp (-(s * E (y, w))) ∂ν) (β : ℝ) :
    HasDerivAt K ⟨fun y => -∫ w, E (y, w) * Real.exp (-(β * E (y, w))) ∂ν, (continuous_expD (ν := ν) hE).comp (by fun_prop : Continuous fun y : Y => (β, y))⟩ β := by
  refine hasDerivAt_curve (K := K) (k' := fun p : ℝ × Y => -∫ w, E (p.2, w) * Real.exp (-(p.1 * E (p.2, w))) ∂ν) (continuous_expD hE) (fun s y => ?_) β
  have h := hasDerivAt_int_exp (ν := ν) (f := fun w => E (y, w)) (by fun_prop) s
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => hK u y)

/-- The kernel `∫ E e^{−β E} dν`, with the exponent inserted. -/
def insKer (ν : Measure W) [IsFiniteMeasure ν] (hE : Continuous E) (β : ℝ) : C(Y, ℝ) :=
  -⟨fun y => -∫ w, E (y, w) * Real.exp (-(β * E (y, w))) ∂ν, (continuous_expD (ν := ν) hE).comp (by fun_prop : Continuous fun y : Y => (β, y))⟩

theorem insKer_apply (hE : Continuous E) (β : ℝ) (y : Y) : insKer ν hE β y = ∫ w, E (y, w) * Real.exp (-(β * E (y, w))) ∂ν := neg_neg _

theorem hasDerivAt_insKer (hE : Continuous E) {K : ℝ → C(Y, ℝ)} (hK : ∀ s y, K s y = ∫ w, Real.exp (-(s * E (y, w))) ∂ν) (β : ℝ) : HasDerivAt K (-insKer ν hE β) β :=
  (hasDerivAt_expKer (ν := ν) hE hK β).congr_deriv (neg_neg _).symm

end expKer

end RH.StateAction

end

#print axioms RH.StateAction.hasDerivAt_kerOp
#print axioms RH.StateAction.hasDerivAt_cyclic
#print axioms RH.StateAction.hasSum_cyclicD
#print axioms RH.StateAction.hasDerivAt_expKer
