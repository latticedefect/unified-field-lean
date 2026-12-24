import Vendor.Whole.Dec23.TransferOperator.KernelChain

/-!
# A kernel with an orthonormal series

`X` is a compact, second countable space with a finite Borel measure `μ`. `φ k` is an orthonormal family of continuous
functions with `|φ k| ≤ B k`, `1 ≤ B k`, and `K(x, y) = ∑ₖ cₖ φₖ(x) φₖ(y)` with `∑ₖ |cₖ| Bₖ² < ∞` (`SeriesKernel`).

* `SeriesKernel.hasSum_inner`: `⟪g, T f⟫ = ∑ₖ cₖ ⟪φₖ, g⟫ ⟪φₖ, f⟫` for the operator `T = kerOp μ K` on `L²(μ)`.
* `SeriesKernel.kerOp_cls`: `T φⱼ = cⱼ φⱼ`; `SeriesKernel.hasSum_norm_sq`: `‖T f‖² = ∑ₖ cₖ² ⟪φₖ, f⟫²`.
* `SeriesKernel.hasRatio`: `c₀ > 0` and `|cₖ| ≤ r c₀` for `k ≠ 0` give `HasRatio T r` with `Ω = φ₀`.
* `SeriesKernel.kerComp`, `SeriesKernel.kerIter`: the composed kernel has coefficients `cₖ c'ₖ`, the iterated one `cₖⁿ⁺¹`;
  `SeriesKernel.hasSum_cyclic`: `cyclic μ K (n + 1) = ∑ₖ cₖⁿ⁺¹`.
* `OrthoFamily.embed`: for an injective `σ`, the isometry `ℓ² → L²(μ)`, `eⱼ ↦ φ_{σ j}`; `SeriesKernel.kerOp_embed`: `T` acts
  on its image as the diagonal operator `cₖ ∘ σ`.

Why it is here: the transfer kernel of 2D lattice Yang–Mills is such a kernel with `φₖ` the characters of the holonomy of a
slice, so its spectrum, gap and traces are read off its coefficients in the `RH.TransferOperator` notions used in 4D.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoDTransfer

open MeasureTheory Filter Topology
open RH.TransferOperator (L2 kerOp cls cls_ae inner_kerOp integrable_L2 inner_cls comp_apply cyclic cyclic_eq_iter
  HasRatio)

section series

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- An orthonormal family of continuous functions with `|φ k| ≤ B k` and `1 ≤ B k`. -/
structure OrthoFamily (μ : Measure X) (φ : ℕ → C(X, ℝ)) (B : ℕ → ℝ) : Prop where
  bound : ∀ k x, |φ k x| ≤ B k
  one_le : ∀ k, 1 ≤ B k
  orth : ∀ j k, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0

/-- **A kernel with a series in the family**: `K(x, y) = ∑ₖ cₖ φₖ(x) φₖ(y)`, with `∑ₖ |cₖ| Bₖ² < ∞`. -/
structure SeriesKernel (φ : ℕ → C(X, ℝ)) (B : ℕ → ℝ) (c : ℕ → ℝ) (K : C(X × X, ℝ)) : Prop where
  summable : Summable fun k => |c k| * B k ^ 2
  hasSum : ∀ x y, HasSum (fun k => c k * (φ k x * φ k y)) (K (x, y))

variable {φ : ℕ → C(X, ℝ)} {B : ℕ → ℝ}

theorem integrable_cont {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_bdd_mul {f : X → ℝ} (hf : Integrable f μ) (a : C(X, ℝ)) : Integrable (fun x => a x * f x) μ :=
  hf.bdd_mul (c := ‖a‖) a.continuous.aestronglyMeasurable (Eventually.of_forall fun x => a.norm_coe_le_norm x)

theorem inner_cls_left (a : C(X, ℝ)) (f : L2 μ) : inner ℝ (cls μ a) f = ∫ x, a x * f x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cls_ae μ a] with x hx
  rw [hx]
  simp [mul_comm]

theorem OrthoFamily.orthonormal (hφ : OrthoFamily μ φ B) : Orthonormal ℝ fun k => cls μ (φ k) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_cls]
  exact hφ.orth i j

theorem OrthoFamily.B_nonneg (hφ : OrthoFamily μ φ B) (k : ℕ) : 0 ≤ B k := by linarith [hφ.one_le k]

/-- **Integration against a series of the family**: `∫ (∑ₖ aₖ φₖ) ψ = ∑ₖ aₖ ∫ φₖ ψ` for integrable `ψ`. -/
theorem OrthoFamily.hasSum_integral (hφ : OrthoFamily μ φ B) {a : ℕ → ℝ} (ha : Summable fun k => |a k| * B k)
    {S : X → ℝ} (hS : ∀ z, HasSum (fun k => a k * φ k z) (S z)) {ψ : X → ℝ} (hψ : Integrable ψ μ) :
    HasSum (fun k => a k * ∫ z, φ k z * ψ z ∂μ) (∫ z, S z * ψ z ∂μ) := by
  have hI : ∀ k, Integrable (fun z => a k * (φ k z * ψ z)) μ := fun k =>
    (integrable_bdd_mul hψ (φ k)).const_mul (a k)
  have hb : ∀ k, ∫ z, ‖a k * (φ k z * ψ z)‖ ∂μ ≤ |a k| * B k * ∫ z, ‖ψ z‖ ∂μ := fun k => by
    rw [← integral_const_mul]
    refine integral_mono (hI k).norm (hψ.norm.const_mul _) fun z => ?_
    calc ‖a k * (φ k z * ψ z)‖ = |a k| * (|φ k z| * ‖ψ z‖) := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs (a k), Real.norm_eq_abs (φ k z)]
      _ ≤ |a k| * (B k * ‖ψ z‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hφ.bound k z) (norm_nonneg _)) (abs_nonneg _)
      _ = |a k| * B k * ‖ψ z‖ := by ring
  have hs : Summable fun k => ∫ z, ‖a k * (φ k z * ψ z)‖ ∂μ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun z => norm_nonneg _) hb (ha.mul_right _)
  have h := hasSum_integral_of_summable_integral_norm hI hs
  have e : ∀ z, ∑' k, a k * (φ k z * ψ z) = S z * ψ z := fun z => by
    have := (hS z).mul_right (ψ z)
    simp only [mul_assoc] at this
    exact this.tsum_eq
  simp only [e, integral_const_mul] at h
  exact h

theorem OrthoFamily.summable_eval (hφ : OrthoFamily μ φ B) {c : ℕ → ℝ} (hc : Summable fun k => |c k| * B k ^ 2)
    (x : X) : Summable fun k => |c k * φ k x| * B k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hφ.B_nonneg k)) (fun k => ?_) hc
  rw [abs_mul, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ.bound k x) (abs_nonneg _)) (hφ.B_nonneg k)

variable {c : ℕ → ℝ} {K : C(X × X, ℝ)}

/-- **The form of the operator in the family**: `⟪g, T f⟫ = ∑ₖ cₖ ⟪φₖ, g⟫ ⟪φₖ, f⟫`. -/
theorem SeriesKernel.hasSum_inner (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) (f g : L2 μ) :
    HasSum (fun k => c k * (inner ℝ (cls μ (φ k)) g * inner ℝ (cls μ (φ k)) f)) (inner ℝ g (kerOp μ K f)) := by
  rw [inner_kerOp]
  have hgf : Integrable (fun p : X × X => g p.1 * f p.2) (μ.prod μ) := (integrable_L2 μ g).mul_prod (integrable_L2 μ f)
  have hI : ∀ k, Integrable (fun p : X × X => c k * ((φ k p.1 * g p.1) * (φ k p.2 * f p.2))) (μ.prod μ) := fun k =>
    ((integrable_bdd_mul (integrable_L2 μ g) (φ k)).mul_prod (integrable_bdd_mul (integrable_L2 μ f) (φ k))).const_mul (c k)
  have hb : ∀ k, ∫ p, ‖c k * ((φ k p.1 * g p.1) * (φ k p.2 * f p.2))‖ ∂(μ.prod μ) ≤
      |c k| * B k ^ 2 * ∫ p, ‖g p.1 * f p.2‖ ∂(μ.prod μ) := fun k => by
    rw [← integral_const_mul]
    refine integral_mono (hI k).norm (hgf.norm.const_mul _) fun p => ?_
    have e : ‖c k * ((φ k p.1 * g p.1) * (φ k p.2 * f p.2))‖ = |c k| * (|φ k p.1| * |φ k p.2|) * ‖g p.1 * f p.2‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (c k), Real.norm_eq_abs (φ k p.1),
        Real.norm_eq_abs (φ k p.2)]
      ring
    rw [e, sq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (norm_nonneg _)
    exact mul_le_mul (hφ.bound k p.1) (hφ.bound k p.2) (abs_nonneg _) (hφ.B_nonneg k)
  have hs : Summable fun k => ∫ p, ‖c k * ((φ k p.1 * g p.1) * (φ k p.2 * f p.2))‖ ∂(μ.prod μ) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun p => norm_nonneg _) hb (hK.summable.mul_right _)
  have h := hasSum_integral_of_summable_integral_norm hI hs
  have e1 : ∀ p : X × X, ∑' k, c k * ((φ k p.1 * g p.1) * (φ k p.2 * f p.2)) = K p * (g p.1 * f p.2) := fun p => by
    have h1 := (hK.hasSum p.1 p.2).mul_right (g p.1 * f p.2)
    rw [Prod.mk.eta] at h1
    exact (h1.congr_fun fun k => by ring).tsum_eq
  have e2 : ∀ k, ∫ p, c k * ((φ k p.1 * g p.1) * (φ k p.2 * f p.2)) ∂(μ.prod μ) =
      c k * (inner ℝ (cls μ (φ k)) g * inner ℝ (cls μ (φ k)) f) := fun k => by
    rw [integral_const_mul, integral_prod_mul (fun x => φ k x * g x) (fun y => φ k y * f y), inner_cls_left,
      inner_cls_left]
  simp only [e1, e2] at h
  exact h

/-- `⟪φₖ, T f⟫ = cₖ ⟪φₖ, f⟫`. -/
theorem SeriesKernel.inner_cls_kerOp (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) (k : ℕ) (f : L2 μ) :
    inner ℝ (cls μ (φ k)) (kerOp μ K f) = c k * inner ℝ (cls μ (φ k)) f := by
  have h := hK.hasSum_inner hφ f (cls μ (φ k))
  have e : ∀ j, c j * (inner ℝ (cls μ (φ j)) (cls μ (φ k)) * inner ℝ (cls μ (φ j)) f) =
      if j = k then c k * inner ℝ (cls μ (φ k)) f else 0 := fun j => by
    rw [inner_cls, hφ.orth]
    split_ifs with hj
    · subst hj; ring
    · ring
  simp only [e] at h
  exact h.unique (hasSum_ite_eq k _)

/-- **The family diagonalises the operator**: `T φⱼ = cⱼ φⱼ`. -/
theorem SeriesKernel.kerOp_cls (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) (j : ℕ) :
    kerOp μ K (cls μ (φ j)) = c j • cls μ (φ j) := by
  refine ext_inner_left ℝ fun g => ?_
  have h := hK.hasSum_inner hφ (cls μ (φ j)) g
  have e : ∀ k, c k * (inner ℝ (cls μ (φ k)) g * inner ℝ (cls μ (φ k)) (cls μ (φ j))) =
      if k = j then c j * inner ℝ (cls μ (φ j)) g else 0 := fun k => by
    rw [inner_cls, hφ.orth]
    split_ifs with hk
    · subst hk; ring
    · ring
  simp only [e] at h
  rw [h.unique (hasSum_ite_eq j _), inner_smul_right, real_inner_comm]

/-- The kernel is symmetric. -/
theorem SeriesKernel.symm (hK : SeriesKernel φ B c K) (x y : X) : K (x, y) = K (y, x) :=
  (hK.hasSum x y).unique ((hK.hasSum y x).congr_fun fun k => by ring)

/-- **`‖T f‖² = ∑ₖ cₖ² ⟪φₖ, f⟫²`.** -/
theorem SeriesKernel.hasSum_norm_sq (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) (f : L2 μ) :
    HasSum (fun k => c k ^ 2 * inner ℝ (cls μ (φ k)) f ^ 2) (‖kerOp μ K f‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (hK.hasSum_inner hφ f (kerOp μ K f)).congr_fun fun k => ?_
  rw [hK.inner_cls_kerOp hφ k f]
  ring

/-- **The ratio from the coefficients**: if `c₀ > 0` and `|cₖ| ≤ r c₀` for `k ≠ 0`, the operator has the ratio `r`, with
top eigenvector `φ₀` and top eigenvalue `c₀`. -/
theorem SeriesKernel.hasRatio (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) {r : ℝ} (h0 : 0 < c 0)
    (hr : ∀ k, k ≠ 0 → |c k| ≤ r * c 0) : HasRatio (kerOp μ K) r := by
  have hon := hφ.orthonormal
  refine ⟨c 0, cls μ (φ 0), h0, hon.1 0, hK.kerOp_cls hφ 0, fun f hf => ?_⟩
  have hr0 : 0 ≤ r * c 0 := (abs_nonneg _).trans (hr 1 one_ne_zero)
  refine le_of_sq_le_sq ?_ (mul_nonneg hr0 (norm_nonneg f))
  rw [mul_pow]
  have hs : Summable fun k => ‖inner ℝ (cls μ (φ k)) f‖ ^ 2 := hon.inner_products_summable f
  have hB : ∑' k, ‖inner ℝ (cls μ (φ k)) f‖ ^ 2 ≤ ‖f‖ ^ 2 := hon.tsum_inner_products_le f
  have hle : ‖kerOp μ K f‖ ^ 2 ≤ ∑' k, (r * c 0) ^ 2 * ‖inner ℝ (cls μ (φ k)) f‖ ^ 2 := by
    refine hasSum_le (fun k => ?_) (hK.hasSum_norm_sq hφ f) (hs.mul_left _).hasSum
    rw [Real.norm_eq_abs, sq_abs]
    by_cases hk : k = 0
    · subst hk
      rw [hf]
      simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (c k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hr k hk) 2
  calc ‖kerOp μ K f‖ ^ 2 ≤ ∑' k, (r * c 0) ^ 2 * ‖inner ℝ (cls μ (φ k)) f‖ ^ 2 := hle
    _ = (r * c 0) ^ 2 * ∑' k, ‖inner ℝ (cls μ (φ k)) f‖ ^ 2 := tsum_mul_left
    _ ≤ (r * c 0) ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hB (sq_nonneg _)

/-- **The integral over the diagonal is the sum of the coefficients.** -/
theorem SeriesKernel.hasSum_integral_diag (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) :
    HasSum c (∫ x, K (x, x) ∂μ) := by
  have hI : ∀ k, Integrable (fun x => c k * (φ k x * φ k x)) μ := fun k =>
    (integrable_cont ((φ k).continuous.mul (φ k).continuous)).const_mul _
  have hb : ∀ k, ∫ x, ‖c k * (φ k x * φ k x)‖ ∂μ ≤ |c k| * B k ^ 2 * μ.real Set.univ := fun k => by
    have h1 : ∫ x, ‖c k * (φ k x * φ k x)‖ ∂μ ≤ ∫ _x, |c k| * B k ^ 2 ∂μ := by
      refine integral_mono (hI k).norm (integrable_const _) fun x => ?_
      show ‖c k * (φ k x * φ k x)‖ ≤ |c k| * B k ^ 2
      rw [norm_mul, norm_mul, Real.norm_eq_abs (c k), Real.norm_eq_abs (φ k x), sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hφ.bound k x) (hφ.bound k x) (abs_nonneg _) (hφ.B_nonneg k))
        (abs_nonneg _)
    rwa [integral_const, smul_eq_mul, mul_comm] at h1
  have hs : Summable fun k => ∫ x, ‖c k * (φ k x * φ k x)‖ ∂μ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) hb (hK.summable.mul_right _)
  have h := hasSum_integral_of_summable_integral_norm hI hs
  have e1 : ∀ x, ∑' k, c k * (φ k x * φ k x) = K (x, x) := fun x => (hK.hasSum x x).tsum_eq
  have e2 : ∀ k, ∫ x, c k * (φ k x * φ k x) ∂μ = c k := fun k => by
    rw [integral_const_mul, hφ.orth, if_pos rfl, mul_one]
  simp only [e1, e2] at h
  exact h

/-- **The composed kernel has the product coefficients.** -/
theorem SeriesKernel.kerComp (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) {c' : ℕ → ℝ} {K' : C(X × X, ℝ)}
    (hK' : SeriesKernel φ B c' K') : SeriesKernel φ B (fun k => c k * c' k) (RH.TransferOperator.comp μ K K') where
  summable := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun k => ?_)
      (hK.summable.mul_right (∑' j, |c' j| * B j ^ 2))
    have h1 : |c' k| ≤ ∑' j, |c' j| * B j ^ 2 :=
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (hφ.one_le k))).trans
        (hK'.summable.le_tsum k fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    rw [abs_mul]
    calc |c k| * |c' k| * B k ^ 2 = |c k| * B k ^ 2 * |c' k| := by ring
      _ ≤ |c k| * B k ^ 2 * ∑' j, |c' j| * B j ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  hasSum x y := by
    rw [comp_apply]
    have hrow : ∀ k, ∫ z, φ k z * K' (z, y) ∂μ = c' k * φ k y := fun k => by
      have h := hφ.hasSum_integral (a := fun j => c' j * φ j y) (hφ.summable_eval hK'.summable y)
        (S := fun z => K' (z, y)) (fun z => (hK'.hasSum z y).congr_fun fun j => by ring)
        (integrable_cont (φ k).continuous)
      have e : ∀ j, c' j * φ j y * ∫ z, φ j z * φ k z ∂μ = if j = k then c' k * φ k y else 0 := fun j => by
        rw [hφ.orth]
        split_ifs with hj
        · subst hj; ring
        · ring
      simp only [e] at h
      rw [← h.unique (hasSum_ite_eq k _)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
    have h := hφ.hasSum_integral (a := fun k => c k * φ k x) (hφ.summable_eval hK.summable x)
      (S := fun z => K (x, z)) (fun z => (hK.hasSum x z).congr_fun fun k => by ring) (ψ := fun z => K' (z, y))
      (integrable_cont (K'.continuous.comp (by fun_prop : Continuous fun z : X => (z, y))))
    simp only [hrow] at h
    exact h.congr_fun fun k => by ring

/-- **The iterated kernel has the powers of the coefficients.** -/
theorem SeriesKernel.kerIter (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) :
    ∀ n, SeriesKernel φ B (fun k => c k ^ (n + 1)) (RH.TransferOperator.iter μ K n)
  | 0 => by
    have e : (fun k => c k ^ (0 + 1)) = c := funext fun k => by ring
    rw [e]
    exact hK
  | n + 1 => by
    have h := hK.kerComp hφ (hK.kerIter hφ n)
    have e : (fun k => c k * c k ^ (n + 1)) = fun k => c k ^ (n + 1 + 1) := funext fun k => by ring
    rw [e] at h
    exact h

/-- **The cyclic integral is the sum of the powers of the coefficients**: `cyclic μ K (n + 1) = ∑ₖ cₖⁿ⁺¹`. -/
theorem SeriesKernel.hasSum_cyclic (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) (n : ℕ) :
    HasSum (fun k => c k ^ (n + 1)) (cyclic μ K (n + 1)) := by
  rw [cyclic_eq_iter]
  exact (hK.kerIter hφ n).hasSum_integral_diag hφ

/-! ## The isometry from `ℓ²` onto a subfamily -/

/-- The isometry `ℓ²(ℕ) → L²(μ)` sending the `j`-th basis vector to `φ (σ j)`. -/
def OrthoFamily.embed (hφ : OrthoFamily μ φ B) (σ : ℕ → ℕ) (hσ : Function.Injective σ) :
    lp (fun _ : ℕ => ℝ) 2 →ₗᵢ[ℝ] L2 μ :=
  (hφ.orthonormal.comp σ hσ).orthogonalFamily.linearIsometry

theorem OrthoFamily.hasSum_embed (hφ : OrthoFamily μ φ B) (σ : ℕ → ℕ) (hσ : Function.Injective σ)
    (f : lp (fun _ : ℕ => ℝ) 2) : HasSum (fun j => f j • cls μ (φ (σ j))) (hφ.embed σ hσ f) :=
  ((hφ.orthonormal.comp σ hσ).orthogonalFamily.hasSum_linearIsometry f).congr_fun fun _ => rfl

theorem OrthoFamily.embed_single (hφ : OrthoFamily μ φ B) (σ : ℕ → ℕ) (hσ : Function.Injective σ) (i : ℕ) (x : ℝ) :
    hφ.embed σ hσ (lp.single 2 i x) = x • cls μ (φ (σ i)) :=
  (hφ.orthonormal.comp σ hσ).orthogonalFamily.linearIsometry_apply_single x

/-- **The operator on the image of the isometry is diagonal**: `T (ι f) = ι f'` when `f'ⱼ = c_{σ j} fⱼ`. -/
theorem SeriesKernel.kerOp_embed (hK : SeriesKernel φ B c K) (hφ : OrthoFamily μ φ B) (σ : ℕ → ℕ)
    (hσ : Function.Injective σ) (f f' : lp (fun _ : ℕ => ℝ) 2) (h : ∀ j, f' j = c (σ j) * f j) :
    kerOp μ K (hφ.embed σ hσ f) = hφ.embed σ hσ f' := by
  have h1 := (kerOp μ K).hasSum (hφ.hasSum_embed σ hσ f)
  refine h1.unique ((hφ.hasSum_embed σ hσ f').congr_fun fun j => ?_)
  rw [map_smul, hK.kerOp_cls hφ, smul_smul, h, mul_comm]

end series

end RH.TwoDTransfer
