import Vendor.Whole.Dec24.TransferCluster.VacuumCluster

/-!
# Two slice observables as a trace over the spectrum of the transfer operator

For a continuous symmetric kernel `K` on a compact space with a finite measure `μ`, and continuous `A`, `B`:

* `mulOp μ A`: multiplication by `A` on the real `L²(μ)`, symmetric, of norm at most `‖A‖`.
* `iterV`, `pathV`: the composition of a sequence of kernels and the weight of an open path through it;
  `cyclicV_eq`: the cyclic integral of a sequence of kernels is the integral of their composition over the diagonal.
* `hasSum_cyclicPair_eigen`: on a cyclic chain of length `n + 2`, `∫ A(u_0) B(u_t) ∏ K(u_τ, u_{τ+1})` is
  `∑_i λ_i^t ⟪B e_i, T^{n+2-t} A e_i⟫` over any Hilbert basis of eigenvectors `T e_i = λ_i e_i`, for `0 < t < n + 2`.
* `hasSum_slicePair_eigen`: the same for the 4D Wilson lattice: `∫ A(U_0) B(U_t) e^{-S} dU` over `(ℤ/L)⁴`, with `T` the
  transfer operator and `U_s` the spatial links of the slice at the time `s`.
* `sliceObs_reflection_nonneg`: for `β ≥ 0`, `⟨A(U_{-s}) A(U_s)⟩ ≥ 0`.

Why it is here: it is the insertion formula for observables on time slices of the 4D lattice of `Statements.lean`, the
input both of reflection positivity for slice observables (from the positivity of `RH.TransferOperator.transfer`) and of
clustering on the torus (`RH.TransferCluster.torus_cluster`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferCluster

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator

section kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-! ## Multiplication by a continuous function -/

theorem memLp_mul (A : C(X, ℝ)) (f : L2 μ) : MemLp (fun x => A x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (c := ‖A‖) (A.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))

/-- **Multiplication by a continuous function** on the real `L²(X, μ)`. -/
noncomputable def mulOp (A : C(X, ℝ)) : L2 μ →L[ℝ] L2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul μ A f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul μ A (f + g)), Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mul μ A f).toLp _) ((memLp_mul μ A g).toLp _),
          MemLp.coeFn_toLp (memLp_mul μ A f), MemLp.coeFn_toLp (memLp_mul μ A g)] with x h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul μ A (c • f)), Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul μ A f).toLp _), MemLp.coeFn_toLp (memLp_mul μ A f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    ‖A‖ fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mul μ A f)] with x hx
      show ‖((memLp_mul μ A f).toLp _ : L2 μ) x‖ ≤ ‖A‖ * ‖f x‖
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _)

theorem mulOp_ae (A : C(X, ℝ)) (f : L2 μ) : (mulOp μ A f : X → ℝ) =ᵐ[μ] fun x => A x * f x :=
  MemLp.coeFn_toLp (memLp_mul μ A f)

theorem norm_mulOp_le (A : C(X, ℝ)) (f : L2 μ) : ‖mulOp μ A f‖ ≤ ‖A‖ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mulOp_ae μ A f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _)

/-- Multiplication by a real function is a symmetric operator. -/
theorem mulOp_symm (A : C(X, ℝ)) : ((mulOp μ A : L2 μ →L[ℝ] L2 μ) : L2 μ →ₗ[ℝ] L2 μ).IsSymmetric := fun f g => by
  show inner ℝ (mulOp μ A f) g = inner ℝ f (mulOp μ A g)
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae μ A f, mulOp_ae μ A g] with x h1 h2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h1, h2]
  ring

theorem mulOp_one : mulOp μ (1 : C(X, ℝ)) = ContinuousLinearMap.id ℝ (L2 μ) := by
  ext1 f
  apply Lp.ext
  filter_upwards [mulOp_ae μ 1 f] with x hx
  rw [hx]
  simp

/-- The kernel `A(x) K(x, y)`. -/
noncomputable def leftMul (A : C(X, ℝ)) (K : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => A p.1 * K p, (A.continuous.comp continuous_fst).mul K.continuous⟩

theorem leftMul_apply (A : C(X, ℝ)) (K : C(X × X, ℝ)) (x y : X) : leftMul A K (x, y) = A x * K (x, y) := rfl

/-- The operator of `A(x) K(x, y)` is multiplication by `A` after the operator of `K`. -/
theorem kerOp_leftMul (A : C(X, ℝ)) (K : C(X × X, ℝ)) : kerOp μ (leftMul A K) = mulOp μ A * kerOp μ K := by
  ext1 f
  apply Lp.ext
  filter_upwards [kerOp_ae μ (leftMul A K) f, mulOp_ae μ A (kerOp μ K f), kerOp_ae μ K f] with x h1 h2 h3
  rw [h1, mul_apply_eq_comp, h2, h3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [leftMul_apply]
  ring

/-! ## A sequence of kernels -/

/-- The composition of the kernels `Ks 0, Ks 1, …, Ks n`. -/
noncomputable def iterV : (ℕ → C(X × X, ℝ)) → ℕ → C(X × X, ℝ)
  | Ks, 0 => Ks 0
  | Ks, n + 1 => comp μ (Ks 0) (iterV (fun k => Ks (k + 1)) n)

theorem iterV_zero (Ks : ℕ → C(X × X, ℝ)) : iterV μ Ks 0 = Ks 0 := rfl

theorem iterV_succ (Ks : ℕ → C(X × X, ℝ)) (n : ℕ) :
    iterV μ Ks (n + 1) = comp μ (Ks 0) (iterV μ (fun k => Ks (k + 1)) n) := rfl

/-- The weight of an open path from `x` to `y` through `z 0, …, z (n - 1)`, the step `k` with the kernel `Ks k`. -/
def pathV : (ℕ → C(X × X, ℝ)) → (n : ℕ) → X → X → (Fin n → X) → ℝ
  | Ks, 0, x, y, _ => Ks 0 (x, y)
  | Ks, n + 1, x, y, z => Ks 0 (x, z 0) * pathV (fun k => Ks (k + 1)) n (z 0) y (Fin.tail z)

theorem continuous_pathV (Ks : ℕ → C(X × X, ℝ)) (n : ℕ) :
    Continuous fun p : X × X × (Fin n → X) => pathV Ks n p.1 p.2.1 p.2.2 := by
  induction n generalizing Ks with
  | zero => exact (Ks 0).continuous.comp (by fun_prop)
  | succ n ih =>
    have h1 : Continuous fun p : X × X × (Fin (n + 1) → X) => Ks 0 (p.1, p.2.2 0) :=
      (Ks 0).continuous.comp (by fun_prop)
    have h2 : Continuous fun p : X × X × (Fin (n + 1) → X) => (p.2.2 0, p.2.1, Fin.tail p.2.2) := by
      refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
      exact continuous_pi fun i => (continuous_apply i.succ).comp (continuous_snd.comp continuous_snd)
    exact h1.mul ((ih fun k => Ks (k + 1)).comp h2)

/-- **The integral over the interior of an open path is the composed kernel.** -/
theorem integral_pathV (Ks : ℕ → C(X × X, ℝ)) (n : ℕ) (x y : X) :
    ∫ z, pathV Ks n x y z ∂(Measure.pi fun _ : Fin n => μ) = iterV μ Ks n (x, y) := by
  induction n generalizing Ks x with
  | zero =>
    simp only [pathV, iterV]
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ) default, integral_dirac]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
    have hv : ∀ p : X × (Fin n → X), pathV Ks (n + 1) x y ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p) =
        Ks 0 (x, p.1) * pathV (fun k => Ks (k + 1)) n p.1 y p.2 := fun p => by
      have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) =
          Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
      rw [e, pathV, Fin.cons_zero, Fin.tail_cons]
    simp only [hv]
    have hc : Continuous fun p : X × (Fin n → X) => Ks 0 (x, p.1) * pathV (fun k => Ks (k + 1)) n p.1 y p.2 :=
      ((Ks 0).continuous.comp (by fun_prop)).mul ((continuous_pathV (fun k => Ks (k + 1)) n).comp
        (f := fun p : X × (Fin n → X) => (p.1, y, p.2)) (by fun_prop))
    rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), iterV_succ,
      comp_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_const_mul, ih (fun k => Ks (k + 1)) z]

theorem pathV_eq_prod (Ks : ℕ → C(X × X, ℝ)) (n : ℕ) (x y : X) (z : Fin n → X) :
    pathV Ks n x y z =
      ∏ t : Fin (n + 1), Ks t ((Fin.cons x z : Fin (n + 1) → X) t, (Fin.snoc z y : Fin (n + 1) → X) t) := by
  induction n generalizing Ks x with
  | zero => simp [pathV, Fin.snoc]
  | succ n ih =>
    have hs : (Fin.snoc z y : Fin (n + 2) → X) = Fin.cons (z 0) (Fin.snoc (Fin.tail z) y : Fin (n + 1) → X) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [pathV, ih, hs, Fin.prod_univ_succ (n := n + 1), Fin.cons_self_tail]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]

theorem prod_cyclicV (Ks : ℕ → C(X × X, ℝ)) (n : ℕ) (u : Fin (n + 1) → X) :
    ∏ t : Fin (n + 1), Ks t (u t, u (t + 1)) = pathV Ks n (u 0) (u 0) (Fin.tail u) := by
  rw [pathV_eq_prod, Fin.cons_self_tail]
  refine Finset.prod_congr rfl fun t _ => congrArg (Ks t) (Prod.ext rfl ?_)
  refine Fin.lastCases ?_ (fun i => ?_) t
  · show u (Fin.last n + 1) = (Fin.snoc (Fin.tail u) (u 0) : Fin (n + 1) → X) (Fin.last n)
    rw [Fin.last_add_one, Fin.snoc_last]
  · show u (Fin.castSucc i + 1) = (Fin.snoc (Fin.tail u) (u 0) : Fin (n + 1) → X) (Fin.castSucc i)
    rw [Fin.coeSucc_eq_succ, Fin.snoc_castSucc]; rfl

/-- **The cyclic integral of a sequence of kernels is the integral of their composition over the diagonal.** -/
theorem cyclicV_eq (Ks : ℕ → C(X × X, ℝ)) (n : ℕ) :
    ∫ u, ∏ t : Fin (n + 1), Ks t (u t, u (t + 1)) ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ x, iterV μ Ks n (x, x) ∂μ := by
  simp only [prod_cyclicV]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
  have hv : ∀ p : X × (Fin n → X),
      pathV Ks n (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
        (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
        (Fin.tail ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X)) =
      pathV Ks n p.1 p.1 p.2 := fun p => by
    have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) =
        Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
    rw [e, Fin.cons_zero, Fin.tail_cons]
  simp only [hv]
  have hc : Continuous fun p : X × (Fin n → X) => pathV Ks n p.1 p.1 p.2 := (continuous_pathV Ks n).comp
    (f := fun p : X × (Fin n → X) => (p.1, p.1, p.2)) (by fun_prop)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_pathV μ Ks n x x)

/-- **The diagonal integral of a composition of kernels is a trace**, over any countable Hilbert basis. -/
theorem hasSum_traceV {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (L2 μ)) (Ks : ℕ → C(X × X, ℝ)) (n : ℕ) :
    HasSum (fun i => inner ℝ (kerOp μ (iterV μ (fun k => Ks (k + 1)) n) (kerOp μ (Ks 0) (e i))) (e i))
      (∫ x, iterV μ Ks (n + 1) (x, x) ∂μ) := by
  have h := hasSum_inner_kerOp μ e (Ks 0) (swapKer (iterV μ (fun k => Ks (k + 1)) n))
  have hZ : ∫ x, iterV μ Ks (n + 1) (x, x) ∂μ =
      ∫ x, ∫ y, Ks 0 (x, y) * swapKer (iterV μ (fun k => Ks (k + 1)) n) (x, y) ∂μ ∂μ := rfl
  rw [hZ]
  refine h.congr_fun fun i => ?_
  rw [inner_kerOp_swap]

theorem iterV_const (K : C(X × X, ℝ)) :
    ∀ (n : ℕ) (Ks : ℕ → C(X × X, ℝ)), (∀ k, Ks k = K) → iterV μ Ks n = iter μ K n
  | 0, Ks, h => h 0
  | n + 1, Ks, h => by
    rw [iterV_succ, h 0, iterV_const K n _ fun k => h (k + 1)]
    rfl

/-- A sequence of copies of `K` with one `B(x) K(x, y)` at the step `j` has the operator `T^j M_B T^{n+1-j}`. -/
theorem kerOp_iterV_single (K : C(X × X, ℝ)) (B : C(X, ℝ)) :
    ∀ (j n : ℕ) (Ks : ℕ → C(X × X, ℝ)), j ≤ n → Ks j = leftMul B K → (∀ k, k ≠ j → Ks k = K) →
      kerOp μ (iterV μ Ks n) = kerOp μ K ^ j * mulOp μ B * kerOp μ K ^ (n + 1 - j)
  | 0, 0, Ks, _, hj, _ => by
    rw [iterV_zero, hj, kerOp_leftMul, pow_zero, one_mul, Nat.sub_zero, zero_add, pow_one]
  | 0, n + 1, Ks, _, hj, hk => by
    rw [iterV_succ, kerOp_comp, hj, kerOp_leftMul, iterV_const μ K n _ (fun k => hk (k + 1) (by omega)), kerOp_iter,
      pow_zero, one_mul, Nat.sub_zero, ← ContinuousLinearMap.mul_def, mul_assoc, ← pow_succ']
  | j + 1, 0, Ks, hjn, _, _ => absurd hjn (by omega)
  | j + 1, n + 1, Ks, hjn, hj, hk => by
    rw [iterV_succ, kerOp_comp, hk 0 (by omega),
      kerOp_iterV_single K B j n (fun k => Ks (k + 1)) (by omega) hj (fun k hkj => hk (k + 1) (by omega)),
      ← ContinuousLinearMap.mul_def, show n + 1 + 1 - (j + 1) = n + 1 - j by omega, pow_succ' _ j, mul_assoc,
      mul_assoc, mul_assoc]

/-- The kernels of a cyclic chain with `A` inserted at the step `0` and `B` at the step `t`. -/
noncomputable def insKer (K : C(X × X, ℝ)) (A B : C(X, ℝ)) (t : ℕ) : ℕ → C(X × X, ℝ) :=
  fun k => if k = 0 then leftMul A K else if k = t then leftMul B K else K

theorem prod_insKer (K : C(X × X, ℝ)) (A B : C(X, ℝ)) (n t : ℕ) (τ₀ : Fin (n + 2)) (hτ : (τ₀ : ℕ) = t)
    (ht0 : 0 < t) (u : Fin (n + 2) → X) :
    ∏ τ : Fin (n + 2), insKer K A B t τ (u τ, u (τ + 1)) =
      A (u 0) * B (u τ₀) * ∏ τ : Fin (n + 2), K (u τ, u (τ + 1)) := by
  have h0 : τ₀ ≠ 0 := fun h => by rw [h, Fin.val_zero] at hτ; omega
  have h : ∀ τ : Fin (n + 2), insKer K A B t τ (u τ, u (τ + 1)) =
      ((if τ = 0 then A (u 0) else 1) * (if τ = τ₀ then B (u τ₀) else 1)) * K (u τ, u (τ + 1)) := fun τ => by
    by_cases ha : τ = 0
    · subst ha
      simp [insKer, leftMul_apply, Ne.symm h0]
    · by_cases hb : τ = τ₀
      · subst hb
        simp [insKer, leftMul_apply, ha, hτ, ht0.ne']
      · have h1 : (τ : ℕ) ≠ 0 := fun h' => ha (Fin.ext h')
        have h2 : (τ : ℕ) ≠ t := fun h' => hb (Fin.ext (h'.trans hτ.symm))
        simp [insKer, ha, hb, h1, h2]
  rw [Finset.prod_congr rfl fun τ _ => h τ, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq']
  simp

/-- A power of a symmetric operator is symmetric. -/
theorem inner_pow_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}
    (hs : (T : H →ₗ[ℝ] H).IsSymmetric) (m : ℕ) (f g : H) : inner ℝ ((T ^ m) f) g = inner ℝ f ((T ^ m) g) := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [pow_succ, mul_apply_eq_comp, ih]
    conv_rhs => rw [pow_succ', mul_apply_eq_comp]
    exact hs _ _

/-- **The insertion formula on a cyclic chain.** For a symmetric kernel `K` and a Hilbert basis of eigenvectors of its
operator `T`, `∫ A(u_0) B(u_{τ₀}) ∏ K(u_τ, u_{τ+1}) = ∑_i λ_i^t ⟪B e_i, T^{n+2-t} A e_i⟫` when `τ₀ = t`, `0 < t`. -/
theorem hasSum_cyclicPair_eigen (K : C(X × X, ℝ)) (hK : ∀ x y, K (x, y) = K (y, x)) (A B : C(X, ℝ)) {ι : Type*}
    [Countable ι] (e : HilbertBasis ι ℝ (L2 μ)) (lam : ι → ℝ) (he : ∀ i, kerOp μ K (e i) = lam i • e i) (n t : ℕ)
    (τ₀ : Fin (n + 2)) (hτ : (τ₀ : ℕ) = t) (ht0 : 0 < t) :
    HasSum (fun i => lam i ^ t * inner ℝ (mulOp μ B (e i)) ((kerOp μ K ^ (n + 2 - t)) (mulOp μ A (e i))))
      (∫ u, A (u 0) * B (u τ₀) * ∏ τ : Fin (n + 2), K (u τ, u (τ + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => μ)) := by
  have htn : t < n + 2 := hτ ▸ τ₀.isLt
  have e1 : ∫ u, A (u 0) * B (u τ₀) * ∏ τ : Fin (n + 2), K (u τ, u (τ + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => μ) =
      ∫ u, ∏ τ : Fin (n + 2), insKer K A B t τ (u τ, u (τ + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => μ) :=
    integral_congr_ae (Eventually.of_forall fun u => (prod_insKer K A B n t τ₀ hτ ht0 u).symm)
  rw [e1, cyclicV_eq]
  have h0 : insKer K A B t 0 = leftMul A K := if_pos rfl
  have hj : (fun k => insKer K A B t (k + 1)) (t - 1) = leftMul B K := by
    show insKer K A B t (t - 1 + 1) = _
    rw [Nat.sub_add_cancel ht0]
    simp [insKer, ht0.ne']
  have hk : ∀ k, k ≠ t - 1 → (fun k => insKer K A B t (k + 1)) k = K := fun k hk => by
    show insKer K A B t (k + 1) = K
    simp [insKer, show k + 1 ≠ t by omega]
  have hop := kerOp_iterV_single μ K B (t - 1) n (fun k => insKer K A B t (k + 1)) (by omega) hj hk
  refine (hasSum_traceV μ e (insKer K A B t) n).congr_fun fun i => ?_
  have hB : ∀ x y, inner ℝ (mulOp μ B x) y = inner ℝ x (mulOp μ B y) := fun x y => mulOp_symm μ B x y
  rw [hop, h0, kerOp_leftMul, show n + 1 - (t - 1) = n + 2 - t by omega]
  simp only [mul_apply_eq_comp]
  rw [he i]
  simp only [map_smul]
  rw [real_inner_smul_left, inner_pow_comm (kerOp_symm μ hK), pow_apply_eigen (he i), real_inner_smul_right, hB,
    real_inner_comm (e i)]
  have hp : lam i ^ t = lam i * lam i ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel ht0]
  rw [hp]
  ring

end kernel

/-! ## The 4D Wilson lattice -/

section lattice

/-- The slice observable `A` read on the spatial links of the slice at the time `s`. -/
noncomputable def sliceObs {N L : ℕ} [NeZero L] (A : C(SliceConfig N L, ℝ)) (s : ZMod L) (U : LatticeConfig N L) :
    ℝ :=
  A ((slices N L U).2 s)

/-- **A function of the slices in the Wilson integral**: `∫ F(U_·) e^{-S} dU = ∫ F(u) ∏_t K(u_t, u_{t+1}) du`, with `K`
the transfer kernel. -/
theorem integral_slices_mul (N L : ℕ) [NeZero L] (β : ℝ) {F : (ZMod L → SliceConfig N L) → ℝ} (hF : Continuous F) :
    ∫ U, F (slices N L U).2 * Real.exp (-wilsonAction N L β U) ∂latticeHaar N L =
      ∫ u, F u * ∏ t, transferKernel N L β (u t, u (t + 1)) ∂(Measure.pi fun _ : ZMod L => sliceHaar N L) := by
  let G : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) → ℝ := fun p =>
    F p.2 * Real.exp (-(β * ∑ t : ZMod L, (sliceAction (p.2 t) + timeAction (p.2 t) (p.1 t) (p.2 (t + 1)))))
  have h1 : ∫ U, F (slices N L U).2 * Real.exp (-wilsonAction N L β U) ∂latticeHaar N L =
      ∫ p, G p ∂((Measure.pi fun _ : ZMod L => gaugeHaar N L).prod (Measure.pi fun _ : ZMod L => sliceHaar N L)) := by
    rw [← (measurePreserving_slices N L).integral_comp' (f := slices N L)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [G, wilsonAction_slices]
  have hc : Continuous G := by
    refine (hF.comp continuous_snd).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg)
    refine (continuous_sliceAction.comp (by fun_prop)).add ?_
    exact continuous_timeAction.comp
      (f := fun p : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) => ((p.2 t, p.2 (t + 1)), p.1 t))
      (by fun_prop)
  rw [h1, integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ∫ W, F U * Real.exp (-(β * ∑ t : ZMod L, (sliceAction (U t) + timeAction (U t) (W t) (U (t + 1)))))
      ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) = F U * ∏ t, transferKernel N L β (U t, U (t + 1))
  rw [integral_const_mul]
  congr 1
  have hF' : ∀ W : ZMod L → SliceGauge N L,
      Real.exp (-(β * ∑ t : ZMod L, (sliceAction (U t) + timeAction (U t) (W t) (U (t + 1))))) =
      (∏ t, Real.exp (-(β * sliceAction (U t)))) * ∏ t, Real.exp (-(β * timeAction (U t) (W t) (U (t + 1)))) :=
    fun W => by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      refine congrArg Real.exp ?_
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
  simp only [hF']
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun t (W : SliceGauge N L) => Real.exp (-(β * timeAction (U t) W (U (t + 1)))))]
  have hsq : ∏ t, Real.exp (-(β * sliceAction (U t))) =
      (∏ t, Real.exp (-(β / 2 * sliceAction (U t)))) * ∏ t, Real.exp (-(β / 2 * sliceAction (U (t + 1)))) := by
    have hr : ∏ t, Real.exp (-(β / 2 * sliceAction (U (t + 1)))) = ∏ t, Real.exp (-(β / 2 * sliceAction (U t))) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) fun t => Real.exp (-(β / 2 * sliceAction (U t)))
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [transferKernel_apply]
  unfold linkKernel
  ring

/-- **Two slice observables of the 4D Wilson lattice as a trace over the spectrum of the transfer operator.** For a
countable Hilbert basis of eigenvectors `transfer e_i = λ_i e_i` and `0 < t < L`,
`∫ A(U_0) B(U_t) e^{-S} dU = ∑_i λ_i^t ⟪B e_i, transfer^{L-t} A e_i⟫`. -/
theorem hasSum_slicePair_eigen (N L : ℕ) [NeZero L] (β : ℝ) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) (lam : ι → ℝ) (he : ∀ i, transfer N L β (e i) = lam i • e i)
    (A B : C(SliceConfig N L, ℝ)) {t : ℕ} (ht0 : 0 < t) (htL : t < L) :
    HasSum (fun i => lam i ^ t *
        inner ℝ (mulOp (sliceHaar N L) B (e i)) ((transfer N L β ^ (L - t)) (mulOp (sliceHaar N L) A (e i))))
      (∫ U, sliceObs A 0 U * sliceObs B t U * Real.exp (-wilsonAction N L β U) ∂latticeHaar N L) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  have hF : Continuous fun u : ZMod (n + 2) → SliceConfig N (n + 2) => A (u 0) * B (u t) := by fun_prop
  have h1 := integral_slices_mul N (n + 2) β hF
  have hv : @Fin.val (n + 2) (t : ZMod (n + 2)) = t := by
    have h := ZMod.val_natCast (n := n + 2) t
    rw [Nat.mod_eq_of_lt htL] at h
    exact h
  have h2 := hasSum_cyclicPair_eigen (sliceHaar N (n + 2)) (transferKernel N (n + 2) β) (transferKernel_symm β) A B
    e lam he n t (t : ZMod (n + 2)) hv ht0
  rw [show (∫ U, sliceObs A 0 U * sliceObs B t U * Real.exp (-wilsonAction N (n + 2) β U) ∂latticeHaar N (n + 2)) =
    ∫ U, (fun u : ZMod (n + 2) → SliceConfig N (n + 2) => A (u 0) * B (u t)) (slices N (n + 2) U).2 *
      Real.exp (-wilsonAction N (n + 2) β U) ∂latticeHaar N (n + 2) from rfl, h1]
  exact h2

/-- **The weight of a cyclic chain is invariant under a shift of time**:
`∫ F(u) ∏_t K(u_t, u_{t+1}) du = ∫ F(u_{· + s}) ∏_t K(u_t, u_{t+1}) du`. -/
theorem integral_cyclic_shift {L : ℕ} [NeZero L] {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (K : X × X → ℝ) (F : (ZMod L → X) → ℝ) (s : ZMod L) :
    ∫ u, F u * ∏ t, K (u t, u (t + 1)) ∂(Measure.pi fun _ : ZMod L => μ) =
      ∫ u, F (fun t => u (t + s)) * ∏ t, K (u t, u (t + 1)) ∂(Measure.pi fun _ : ZMod L => μ) := by
  let e : ZMod L ≃ ZMod L := Equiv.addRight (-s)
  have hmp := measurePreserving_piCongrLeft (fun _ : ZMod L => μ) e
  have hσ : ∀ u : ZMod L → X, (MeasurableEquiv.piCongrLeft (fun _ => X) e u) = fun t => u (t + s) := fun u => by
    funext t
    have ht : t = e (t + s) := by simp [e]
    conv_lhs => rw [ht]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ZMod L => X) e u (t + s)
  have h := hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ => X) e)
    (fun v => F v * ∏ t, K (v t, v (t + 1)))
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hσ]
  congr 1
  have hp := Equiv.prod_comp (Equiv.addRight s) (fun t => K (u t, u (t + 1)))
  simp only [Equiv.coe_addRight] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [add_right_comm]

/-- `⟪f, T^m f⟫ ≥ 0` for the transfer operator at `β ≥ 0`. -/
theorem transfer_pow_nonneg (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (f : L2 (sliceHaar N L)) :
    0 ≤ inner ℝ f ((transfer N L β ^ m) f) := by
  have hs := transfer_symm N L β
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [two_mul, pow_add, mul_apply_eq_comp, ← inner_pow_comm hs]
    exact real_inner_self_nonneg
  · rw [show 2 * k + 1 = k + (1 + k) by ring, pow_add, pow_add, pow_one, mul_apply_eq_comp, mul_apply_eq_comp,
      ← inner_pow_comm hs]
    exact transfer_nonneg N L hβ _

/-- **Reflection positivity for slice observables of the 4D Wilson lattice**: for `β ≥ 0`, every continuous function
`A` of the spatial links of a slice and every time `s`, `⟨A(U_{-s}) A(U_s)⟩ ≥ 0`. -/
theorem sliceObs_reflection_nonneg {N L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (A : C(SliceConfig N L, ℝ))
    (s : ZMod L) : 0 ≤ wilsonExpectation N L β (fun U => sliceObs A (-s) U * sliceObs A s U) := by
  unfold wilsonExpectation
  refine div_nonneg ?_ (wilsonPartitionFunction_pos N L β).le
  have hF : Continuous fun u : ZMod L → SliceConfig N L => A (u (-s)) * A (u s) := by fun_prop
  rw [show (∫ U, sliceObs A (-s) U * sliceObs A s U * Real.exp (-wilsonAction N L β U) ∂latticeHaar N L) =
    ∫ U, (fun u : ZMod L → SliceConfig N L => A (u (-s)) * A (u s)) (slices N L U).2 *
      Real.exp (-wilsonAction N L β U) ∂latticeHaar N L from rfl, integral_slices_mul N L β hF,
    integral_cyclic_shift (sliceHaar N L) (fun p => transferKernel N L β p) _ s]
  simp only [neg_add_cancel]
  by_cases ha : (s + s).val = 0
  · rw [(ZMod.val_eq_zero _).1 ha]
    refine integral_nonneg fun u => ?_
    exact mul_nonneg (mul_self_nonneg _) (Finset.prod_nonneg fun t _ => (transferKernel_pos β _ _).le)
  · have haL : (s + s).val < L := ZMod.val_lt _
    have hs2 : s + s = (((s + s).val : ℕ) : ZMod L) := (ZMod.natCast_zmod_val (s + s)).symm
    rw [hs2]
    generalize (s + s).val = a at ha haL
    obtain ⟨ι, hι, e, lam, he, -⟩ :=
      hasSum_eigenvalues (sliceHaar N L) (K := transferKernel N L β) (transferKernel_symm β)
    have hnn : ∀ i, 0 ≤ lam i := fun i => by
      have h : 0 ≤ inner ℝ (e i) (transfer N L β (e i)) := transfer_nonneg N L hβ (e i)
      rw [show transfer N L β (e i) = lam i • e i from he i, inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 i] at h
      simpa using h
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
    have hv : @Fin.val (n + 2) (a : ZMod (n + 2)) = a := by
      have h := ZMod.val_natCast (n := n + 2) a
      rw [Nat.mod_eq_of_lt haL] at h
      exact h
    have h := hasSum_cyclicPair_eigen (sliceHaar N (n + 2)) (transferKernel N (n + 2) β) (transferKernel_symm β) A A
      e lam he n a (a : ZMod (n + 2)) hv (Nat.pos_of_ne_zero ha)
    exact h.nonneg fun i => mul_nonneg (pow_nonneg (hnn i) a) (by
      have := transfer_pow_nonneg N (n + 2) hβ (n + 2 - a) (mulOp (sliceHaar N (n + 2)) A (e i))
      exact this)

end lattice

end RH.TransferCluster
