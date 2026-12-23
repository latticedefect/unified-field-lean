import Vendor.Whole.Dec23.TransferOperator.KernelOperator
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The cyclic integral of a kernel is the trace of the power of its operator

For a continuous kernel `K` on a compact space with a finite measure `μ` and `T ≥ 1`,
`cyclic μ K T = ∫ ∏_{t ∈ ℤ/T} K(u_t, u_{t+1}) dμ(u)`.

* `iter μ K n`: the iterated kernel, whose operator is the power `n + 1` (`kerOp_iter`).
* `cyclic_eq_iter`: `cyclic μ K (n + 1) = ∫ (iter n)(x, x) dμ(x)`.
* `hasSum_trace`: for `T ≥ 2` and any countable Hilbert basis `e`, `∑ ⟪e_i, (kerOp K)^T e_i⟫ = cyclic μ K T`.
* `exists_eigenbasis`: a compact symmetric operator on a separable real Hilbert space has a countable Hilbert basis of
  eigenvectors.
* `hasSum_eigenvalues`: for a symmetric kernel, one countable Hilbert basis with `T e_i = λ_i e_i` has
  `∑ λ_i ^ T = cyclic μ K T` for every `T ≥ 2`.

Why it is here: with the transfer kernel, `cyclic` is the partition function of the 4D Wilson lattice, so its spectrum is
read off the partition function.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory Filter Topology

section kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The iterated kernel: `iter 0 = K`, `iter (n + 1) = K ⋆ iter n`. -/
noncomputable def iter (K : C(X × X, ℝ)) : ℕ → C(X × X, ℝ)
  | 0 => K
  | n + 1 => comp μ K (iter K n)

theorem kerOp_iter (K : C(X × X, ℝ)) (n : ℕ) : kerOp μ (iter μ K n) = kerOp μ K ^ (n + 1) := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, kerOp_comp, ih, pow_succ' _ (n + 1)]; rfl

/-- The weight of an open path from `x` to `y` through `z 0, …, z (n - 1)`. -/
def path (K : C(X × X, ℝ)) : (n : ℕ) → X → X → (Fin n → X) → ℝ
  | 0, x, y, _ => K (x, y)
  | n + 1, x, y, z => K (x, z 0) * path K n (z 0) y (Fin.tail z)

theorem continuous_path (K : C(X × X, ℝ)) (n : ℕ) :
    Continuous fun p : X × X × (Fin n → X) => path K n p.1 p.2.1 p.2.2 := by
  induction n with
  | zero => exact K.continuous.comp (by fun_prop)
  | succ n ih =>
    have h1 : Continuous fun p : X × X × (Fin (n + 1) → X) => K (p.1, p.2.2 0) := K.continuous.comp (by fun_prop)
    have h2 : Continuous fun p : X × X × (Fin (n + 1) → X) => (p.2.2 0, p.2.1, Fin.tail p.2.2) := by
      refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
      exact continuous_pi fun i => (continuous_apply i.succ).comp (continuous_snd.comp continuous_snd)
    exact h1.mul (ih.comp h2)

/-- **The integral over the interior of an open path is the iterated kernel.** -/
theorem integral_path (K : C(X × X, ℝ)) (n : ℕ) (x y : X) :
    ∫ z, path K n x y z ∂(Measure.pi fun _ : Fin n => μ) = iter μ K n (x, y) := by
  induction n generalizing x with
  | zero =>
    simp only [path, iter]
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ) default, integral_dirac]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
    have hv : ∀ p : X × (Fin n → X), path K (n + 1) x y ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p) =
        K (x, p.1) * path K n p.1 y p.2 := fun p => by
      have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) =
          Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
      rw [e, path, Fin.cons_zero, Fin.tail_cons]
    simp only [hv]
    have hc : Continuous fun p : X × (Fin n → X) => K (x, p.1) * path K n p.1 y p.2 :=
      (K.continuous.comp (by fun_prop)).mul ((continuous_path K n).comp
        (f := fun p : X × (Fin n → X) => (p.1, y, p.2)) (by fun_prop))
    rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), iter, comp_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_const_mul, ih z]

theorem path_eq_prod (K : C(X × X, ℝ)) (n : ℕ) (x y : X) (z : Fin n → X) :
    path K n x y z = ∏ t : Fin (n + 1), K ((Fin.cons x z : Fin (n + 1) → X) t, (Fin.snoc z y : Fin (n + 1) → X) t) := by
  induction n generalizing x with
  | zero => simp [path, Fin.snoc]
  | succ n ih =>
    have hs : (Fin.snoc z y : Fin (n + 2) → X) = Fin.cons (z 0) (Fin.snoc (Fin.tail z) y : Fin (n + 1) → X) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [path, ih, hs, Fin.prod_univ_succ (n := n + 1), Fin.cons_self_tail]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- The cyclic integral `∫ ∏_{t ∈ ℤ/T} K(u_t, u_{t+1}) dμ(u)`. -/
noncomputable def cyclic (K : C(X × X, ℝ)) (T : ℕ) [NeZero T] : ℝ :=
  ∫ u, ∏ t : ZMod T, K (u t, u (t + 1)) ∂(Measure.pi fun _ : ZMod T => μ)

theorem prod_cyclic (K : C(X × X, ℝ)) (n : ℕ) (u : Fin (n + 1) → X) :
    ∏ t : Fin (n + 1), K (u t, u (t + 1)) = path K n (u 0) (u 0) (Fin.tail u) := by
  rw [path_eq_prod, Fin.cons_self_tail]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 2
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.last_add_one, Fin.snoc_last]
  · rw [Fin.coeSucc_eq_succ, Fin.snoc_castSucc]; rfl

/-- **The cyclic integral is the integral of the iterated kernel over the diagonal.** -/
theorem cyclic_eq_iter (K : C(X × X, ℝ)) (n : ℕ) : cyclic μ K (n + 1) = ∫ x, iter μ K n (x, x) ∂μ := by
  show ∫ u : Fin (n + 1) → X, ∏ t : Fin (n + 1), K (u t, u (t + 1)) ∂(Measure.pi fun _ : Fin (n + 1) => μ) = _
  simp only [prod_cyclic]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
  have hv : ∀ p : X × (Fin n → X),
      path K n (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
        (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
        (Fin.tail ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X)) =
      path K n p.1 p.1 p.2 := fun p => by
    have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) =
        Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
    rw [e, Fin.cons_zero, Fin.tail_cons]
  simp only [hv]
  have hc : Continuous fun p : X × (Fin n → X) => path K n p.1 p.1 p.2 := (continuous_path K n).comp
    (f := fun p : X × (Fin n → X) => (p.1, p.1, p.2)) (by fun_prop)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_path μ K n x x)

/-- The kernel with its two arguments exchanged. -/
def swapKer (K : C(X × X, ℝ)) : C(X × X, ℝ) := K.comp ⟨Prod.swap, continuous_swap⟩

/-- The operator of the exchanged kernel is the adjoint. -/
theorem inner_kerOp_swap (K : C(X × X, ℝ)) (f g : L2 μ) :
    inner ℝ g (kerOp μ (swapKer K) f) = inner ℝ (kerOp μ K g) f := by
  rw [real_inner_comm f, inner_kerOp, inner_kerOp, ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  show K p.swap.swap * _ = _
  rw [Prod.swap_swap]
  ring

/-- **The cyclic integral is the trace of the power of the operator**, over any countable Hilbert basis, for `T ≥ 2`. -/
theorem hasSum_trace {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (L2 μ)) (K : C(X × X, ℝ)) (n : ℕ) :
    HasSum (fun i => inner ℝ (e i) ((kerOp μ K ^ (n + 2)) (e i))) (cyclic μ K (n + 2)) := by
  have h := hasSum_inner_kerOp μ e K (swapKer (iter μ K n))
  have hZ : cyclic μ K (n + 2) = ∫ x, ∫ y, K (x, y) * swapKer (iter μ K n) (x, y) ∂μ ∂μ := cyclic_eq_iter μ K (n + 1)
  rw [hZ]
  refine h.congr_fun fun i => ?_
  rw [inner_kerOp_swap, kerOp_iter, real_inner_comm, pow_succ (kerOp μ K) (n + 1)]
  rfl

end kernel

/-! ## Eigenbasis -/

section eigenbasis

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- An orthonormal family in a separable space is countable. -/
theorem countable_of_orthonormal {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v) : Countable ι := by
  have hd : Pairwise (Function.onFun Disjoint fun i => Metric.ball (v i) (1 / 2)) := fun i j hij => by
    refine Metric.ball_disjoint_ball ?_
    have h : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  exact Pairwise.countable_of_isOpen_disjoint hd (fun i => Metric.isOpen_ball)
    fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩

/-- **A compact symmetric operator has a countable Hilbert basis of eigenvectors.** -/
theorem exists_eigenbasis {T : H →L[ℝ] H} (hT : IsCompactOperator T) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) :
    ∃ (ι : Type u) (_ : Countable ι) (e : HilbertBasis ι ℝ H) (lam : ι → ℝ), ∀ i, T (e i) = lam i • e i := by
  classical
  set E : ℝ → Submodule ℝ H := fun c => Module.End.eigenspace (T : Module.End ℝ H) c with hE
  have hmem : ∀ (c : ℝ) (x : H), x ∈ E c ↔ T x = c • x := fun c x => Module.End.mem_eigenspace_iff
  have hcl : ∀ c, IsClosed (E c : Set H) := fun c => by
    have : (E c : Set H) = {x | T x = c • x} := Set.ext fun x => hmem c x
    rw [this]
    exact isClosed_eq T.continuous (continuous_const_smul c)
  have hcs : ∀ c, CompleteSpace (E c) := fun c => (hcl c).completeSpace_coe
  choose w b hb using fun c => exists_hilbertBasis ℝ (E c)
  have hfam : OrthogonalFamily ℝ (fun c => E c) fun c => (E c).subtypeₗᵢ := hs.orthogonalFamily_eigenspaces
  have hon : Orthonormal ℝ fun a : Σ c, w c => ((b a.1 a.2 : E a.1) : H) :=
    hfam.orthonormal_sigma_orthonormal fun c => (b c).orthonormal
  have hperp : (Submodule.span ℝ (Set.range fun a : Σ c, w c => ((b a.1 a.2 : E a.1) : H)))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : ∀ a : Σ c, w c, inner ℝ ((b a.1 a.2 : E a.1) : H) x = 0 := fun a =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self a)) hx
    have h : x ∈ (⨆ c, E c)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.iSup_induction (fun c => E c) (motive := fun u => inner ℝ u x = 0) hu ?_ (by simp) ?_
      · intro c u hu
        have hd := (b c).hasSum_repr ⟨u, hu⟩
        have hd' := (((innerSL ℝ x).comp (E c).subtypeL).hasSum hd)
        have hz : ∀ i, ((innerSL ℝ x).comp (E c).subtypeL) ((b c).repr ⟨u, hu⟩ i • b c i) = 0 := fun i => by
          have := hx' ⟨c, i⟩
          simp only at this
          rw [map_smul]
          show _ • inner ℝ x ((b c i : E c) : H) = 0
          rw [real_inner_comm, this, smul_zero]
        simp only [hz] at hd'
        rw [real_inner_comm]
        exact hd'.unique hasSum_zero
      · intro u v hu hv
        rw [inner_add_left, hu, hv, add_zero]
    have h0 : (⨆ c, E c)ᗮ = ⊥ := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs
    rwa [h0] at h
  have hc : Countable (Σ c, w c) := countable_of_orthonormal hon
  let e := HilbertBasis.mkOfOrthogonalEqBot hon hperp
  have he : ∀ a, e a = ((b a.1 a.2 : E a.1) : H) := fun a => by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  refine ⟨Σ c, w c, hc, e, fun a => a.1, fun a => ?_⟩
  rw [he a]
  exact (hmem a.1 _).1 (b a.1 a.2 : E a.1).2

end eigenbasis

section spectrum

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- **The spectrum of a symmetric kernel computes its cyclic integrals.** One countable Hilbert basis of eigenvectors
`T e_i = λ_i e_i` has `∑ λ_i ^ T = cyclic μ K T` for every `T ≥ 2`. -/
theorem hasSum_eigenvalues {K : C(X × X, ℝ)} (hK : ∀ x y, K (x, y) = K (y, x)) :
    ∃ (ι : Type u) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 μ)) (lam : ι → ℝ),
      (∀ i, kerOp μ K (e i) = lam i • e i) ∧ ∀ n : ℕ, HasSum (fun i => lam i ^ (n + 2)) (cyclic μ K (n + 2)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, hι, e, lam, he⟩ := exists_eigenbasis (kerOp_compact μ K) (kerOp_symm μ hK)
  refine ⟨ι, hι, e, lam, he, fun n => ?_⟩
  refine (hasSum_trace μ e K n).congr_fun fun i => ?_
  have hp : ∀ m : ℕ, (kerOp μ K ^ m) (e i) = lam i ^ m • e i := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he i, smul_smul, pow_succ]
  rw [hp, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]
  simp

end spectrum

end RH.TransferOperator
