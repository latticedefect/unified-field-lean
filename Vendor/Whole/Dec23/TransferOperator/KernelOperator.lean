import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The operator of a continuous kernel on a compact space

`X` is a compact, second countable space with a finite Borel measure `μ`, and `K : C(X × X, ℝ)`.

* `kerOp μ K`: the operator `(T f)(x) = ∫ K(x, y) f(y) dμ(y)` on the real `L²(X, μ)` (`kerOp_ae`).
* `inner_kerOp`: `⟪g, T f⟫ = ∫∫ g(x) K(x, y) f(y)`; `kerOp_symm`: a symmetric kernel gives a symmetric operator.
* `kerOp_compact`: the operator is compact (Arzelà–Ascoli: the images of the unit ball are equicontinuous).
* `comp K K'`, `kerOp_comp`: the operator of `∫ K(x, z) K'(z, y) dμ(z)` is the composition.
* `hasSum_inner_kerOp`: for a countable Hilbert basis `e`, `∑ ⟪T e_i, T' e_i⟫ = ∫∫ K K'` (Hilbert–Schmidt pairing).

Why it is here: the time transfer operator of the 4D Wilson lattice (`RH.TransferOperator.transfer`) is the operator of
the slice kernel, and the pairing is what makes the partition function the trace of its powers.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory Filter Topology
open scoped ENNReal

section kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The real `L²` of a measure. -/
abbrev L2 {X : Type*} [MeasurableSpace X] (μ : Measure X) : Type _ := Lp ℝ 2 μ

/-- The row `y ↦ K(x, y)` as a vector of `L²`, continuous in `x`. -/
noncomputable def rowVec (K : C(X × X, ℝ)) : C(X, L2 μ) :=
  ⟨fun x => ContinuousMap.toLp 2 μ ℝ (K.curry x), (ContinuousMap.toLp 2 μ ℝ).continuous.comp K.curry.continuous⟩

theorem rowVec_ae (K : C(X × X, ℝ)) (x : X) : (rowVec μ K x : X → ℝ) =ᵐ[μ] fun y => K (x, y) :=
  ContinuousMap.coeFn_toLp μ (K.curry x)

theorem inner_rowVec (K : C(X × X, ℝ)) (x : X) (f : L2 μ) : inner ℝ (rowVec μ K x) f = ∫ y, K (x, y) * f y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rowVec_ae μ K x] with y hy
  rw [hy]
  simp [mul_comm]

theorem inner_rowVec_rowVec (K K' : C(X × X, ℝ)) (x x' : X) :
    inner ℝ (rowVec μ K x) (rowVec μ K' x') = ∫ y, K (x, y) * K' (x', y) ∂μ := by
  rw [inner_rowVec]
  refine integral_congr_ae ?_
  filter_upwards [rowVec_ae μ K' x'] with y hy
  rw [hy]

/-- The image of an `L²` function, as a bounded continuous function: `x ↦ ⟪K(x, ·), f⟫`. -/
noncomputable def smooth (K : C(X × X, ℝ)) : L2 μ →L[ℝ] BoundedContinuousFunction X ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => inner ℝ (rowVec μ K x) f, (rowVec μ K).continuous.inner continuous_const⟩
      map_add' := fun f g => by ext x; simp [inner_add_right]
      map_smul' := fun c f => by ext x; simp [inner_smul_right] }
    ‖rowVec μ K‖ fun f => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((rowVec μ K).norm_coe_le_norm x) (norm_nonneg f))

theorem smooth_apply (K : C(X × X, ℝ)) (f : L2 μ) (x : X) : smooth μ K f x = inner ℝ (rowVec μ K x) f := rfl

/-- **The operator of a continuous kernel** on the real `L²(X, μ)`. -/
noncomputable def kerOp (K : C(X × X, ℝ)) : L2 μ →L[ℝ] L2 μ :=
  (BoundedContinuousFunction.toLp 2 μ ℝ).comp (smooth μ K)

theorem kerOp_ae_smooth (K : C(X × X, ℝ)) (f : L2 μ) : (kerOp μ K f : X → ℝ) =ᵐ[μ] fun x => smooth μ K f x :=
  BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) ℝ (smooth μ K f)

/-- `(T f)(x) = ∫ K(x, y) f(y) dμ(y)`. -/
theorem kerOp_ae (K : C(X × X, ℝ)) (f : L2 μ) : (kerOp μ K f : X → ℝ) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂μ := by
  filter_upwards [kerOp_ae_smooth μ K f] with x hx
  rw [hx, smooth_apply, inner_rowVec]

theorem integrable_L2 (f : L2 μ) : Integrable (fun x => f x) μ := (Lp.memLp f).integrable (by norm_num)

theorem integrable_form (K : C(X × X, ℝ)) (f g : L2 μ) :
    Integrable (fun p : X × X => K p * (g p.1 * f p.2)) (μ.prod μ) :=
  ((integrable_L2 μ g).mul_prod (integrable_L2 μ f)).bdd_mul (c := ‖K‖) K.continuous.aestronglyMeasurable
    (Eventually.of_forall fun p => K.norm_coe_le_norm p)

/-- `⟪g, T f⟫ = ∫∫ K(x, y) g(x) f(y)`. -/
theorem inner_kerOp (K : C(X × X, ℝ)) (f g : L2 μ) :
    inner ℝ g (kerOp μ K f) = ∫ p, K p * (g p.1 * f p.2) ∂(μ.prod μ) := by
  rw [integral_prod _ (integrable_form μ K f g), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kerOp_ae μ K f] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

/-- **A symmetric kernel gives a symmetric operator.** -/
theorem kerOp_symm {K : C(X × X, ℝ)} (hK : ∀ x y, K (x, y) = K (y, x)) :
    ((kerOp μ K : L2 μ →L[ℝ] L2 μ) : L2 μ →ₗ[ℝ] L2 μ).IsSymmetric := fun f g => by
  show inner ℝ (kerOp μ K f) g = inner ℝ f (kerOp μ K g)
  rw [real_inner_comm, inner_kerOp, inner_kerOp, ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show K p.swap = K p from hK p.2 p.1]
  ring

/-- **The operator of a continuous kernel is compact.** -/
theorem kerOp_compact (K : C(X × X, ℝ)) : IsCompactOperator (kerOp μ K) := by
  have hS : IsCompactOperator (smooth μ K) := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall ((smooth μ K : L2 μ →L[ℝ] BoundedContinuousFunction X ℝ) : L2 μ →ₗ[ℝ] BoundedContinuousFunction X ℝ) one_pos).2 ?_
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖smooth μ K‖) (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      rw [mem_closedBall_zero_iff] at hf ⊢
      calc ‖smooth μ K f x‖ ≤ ‖smooth μ K f‖ := (smooth μ K f).norm_coe_le_norm x
        _ ≤ ‖smooth μ K‖ * ‖f‖ := (smooth μ K).le_opNorm f
        _ ≤ ‖smooth μ K‖ := mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hf
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hc : Tendsto (fun x => ‖rowVec μ K x₀ - rowVec μ K x‖) (𝓝 x₀) (𝓝 0) := by
        have h := (continuous_const.sub (rowVec μ K).continuous).norm.tendsto (f := fun x => ‖rowVec μ K x₀ - rowVec μ K x‖) x₀
        simpa using h
      filter_upwards [hc.eventually (gt_mem_nhds hε)] with x hx
      rintro ⟨_, f, hf, rfl⟩
      rw [mem_closedBall_zero_iff] at hf
      show dist (smooth μ K f x₀) (smooth μ K f x) < ε
      rw [smooth_apply, smooth_apply, Real.dist_eq, ← inner_sub_left]
      calc |inner ℝ (rowVec μ K x₀ - rowVec μ K x) f| ≤ ‖rowVec μ K x₀ - rowVec μ K x‖ * ‖f‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖rowVec μ K x₀ - rowVec μ K x‖ := mul_le_of_le_one_right (norm_nonneg _) hf
        _ < ε := hx
  exact hS.clm_comp (BoundedContinuousFunction.toLp 2 μ ℝ)

/-! ## Composition -/

theorem continuous_comp_aux (K K' : C(X × X, ℝ)) :
    Continuous fun p : X × X => ∫ z, K (p.1, z) * K' (z, p.2) ∂μ := by
  have h : ∀ p : X × X, ∫ z, K (p.1, z) * K' (z, p.2) ∂μ =
      inner ℝ (rowVec μ K p.1) (rowVec μ (K'.comp ⟨Prod.swap, continuous_swap⟩) p.2) := fun p => by
    rw [inner_rowVec_rowVec]; rfl
  simp only [h]
  exact ((rowVec μ K).continuous.comp continuous_fst).inner ((rowVec μ _).continuous.comp continuous_snd)

/-- The composition of two kernels: `(K ⋆ K')(x, y) = ∫ K(x, z) K'(z, y) dμ(z)`. -/
noncomputable def comp (K K' : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => ∫ z, K (p.1, z) * K' (z, p.2) ∂μ, continuous_comp_aux μ K K'⟩

theorem comp_apply (K K' : C(X × X, ℝ)) (x y : X) : comp μ K K' (x, y) = ∫ z, K (x, z) * K' (z, y) ∂μ := rfl

/-- **The operator of a composition is the composition of the operators.** -/
theorem kerOp_comp (K K' : C(X × X, ℝ)) : kerOp μ (comp μ K K') = (kerOp μ K).comp (kerOp μ K') := by
  ext1 f
  apply Lp.ext
  filter_upwards [kerOp_ae μ (comp μ K K') f, kerOp_ae μ K (kerOp μ K' f)] with x h1 h2
  rw [h1, ContinuousLinearMap.comp_apply, h2]
  have hint : Integrable (Function.uncurry fun y z => K (x, z) * K' (z, y) * f y) (μ.prod μ) := by
    have h := ((integrable_const (1 : ℝ) (μ := μ)).mul_prod (integrable_L2 μ f)).swap
    refine (h.bdd_mul (c := ‖K‖ * ‖K'‖) (f := fun p : X × X => K (x, p.2) * K' (p.2, p.1)) ?_ ?_).congr ?_
    · exact ((K.continuous.comp (by fun_prop)).mul (K'.continuous.comp (by fun_prop))).aestronglyMeasurable
    · exact Eventually.of_forall fun p => (norm_mul_le _ _).trans
        (mul_le_mul (K.norm_coe_le_norm _) (K'.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    · exact Eventually.of_forall fun p => by simp [Function.uncurry]
  calc ∫ y, comp μ K K' (x, y) * f y ∂μ = ∫ y, ∫ z, K (x, z) * K' (z, y) * f y ∂μ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y => by simp only [comp_apply]; rw [integral_mul_const])
    _ = ∫ z, ∫ y, K (x, z) * K' (z, y) * f y ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ z, K (x, z) * (kerOp μ K' f) z ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [kerOp_ae μ K' f] with z hz
        rw [hz, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

/-! ## The Hilbert–Schmidt pairing -/

/-- **The Hilbert–Schmidt pairing**: over a countable Hilbert basis, `∑ ⟪T e_i, T' e_i⟫ = ∫∫ K(x, y) K'(x, y)`. -/
theorem hasSum_inner_kerOp {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (L2 μ)) (K K' : C(X × X, ℝ)) :
    HasSum (fun i => inner ℝ (kerOp μ K (e i)) (kerOp μ K' (e i))) (∫ x, ∫ y, K (x, y) * K' (x, y) ∂μ ∂μ) := by
  have hF : ∀ i, inner ℝ (kerOp μ K (e i)) (kerOp μ K' (e i)) =
      ∫ x, inner ℝ (rowVec μ K x) (e i) * inner ℝ (rowVec μ K' x) (e i) ∂μ := fun i => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [kerOp_ae_smooth μ K (e i), kerOp_ae_smooth μ K' (e i)] with x h1 h2
    rw [h1, h2, smooth_apply, smooth_apply]
    simp [mul_comm]
  have hsq : ∀ (k : C(X × X, ℝ)) (x : X), HasSum (fun i => inner ℝ (rowVec μ k x) (e i) ^ 2) (‖rowVec μ k x‖ ^ 2) :=
    fun k x => by
      have h := e.hasSum_inner_mul_inner (rowVec μ k x) (rowVec μ k x)
      rw [real_inner_self_eq_norm_sq] at h
      refine h.congr_fun fun i => ?_
      rw [real_inner_comm (rowVec μ k x) (e i), sq]
  simp only [hF]
  have hb : ∀ x, HasSum (fun i => (inner ℝ (rowVec μ K x) (e i) ^ 2 + inner ℝ (rowVec μ K' x) (e i) ^ 2) / 2)
      ((‖rowVec μ K x‖ ^ 2 + ‖rowVec μ K' x‖ ^ 2) / 2) := fun x => ((hsq K x).add (hsq K' x)).div_const 2
  refine hasSum_integral_of_dominated_convergence
    (fun i x => (inner ℝ (rowVec μ K x) (e i) ^ 2 + inner ℝ (rowVec μ K' x) (e i) ^ 2) / 2) ?_ ?_ ?_ ?_ ?_
  · intro i
    exact (((rowVec μ K).continuous.inner continuous_const).mul
      ((rowVec μ K').continuous.inner continuous_const)).aestronglyMeasurable
  · intro i
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|inner ℝ (rowVec μ K x) (e i)| - |inner ℝ (rowVec μ K' x) (e i)|),
      sq_abs (inner ℝ (rowVec μ K x) (e i)), sq_abs (inner ℝ (rowVec μ K' x) (e i))]
  · exact Eventually.of_forall fun x => (hb x).summable
  · simp only [fun x => (hb x).tsum_eq]
    exact ((((rowVec μ K).continuous.norm.pow 2).add ((rowVec μ K').continuous.norm.pow 2)).div_const
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine Eventually.of_forall fun x => ?_
    rw [← inner_rowVec_rowVec]
    refine (e.hasSum_inner_mul_inner (rowVec μ K x) (rowVec μ K' x)).congr_fun fun i => ?_
    rw [real_inner_comm (rowVec μ K' x) (e i)]

end kernel

end RH.TransferOperator
