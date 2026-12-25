import Vendor.Whole.Dec25.HurwitzGauge.ClassStep
import Vendor.Whole.Dec25.HurwitzGauge.WeightGap
import Vendor.Whole.Dec23.CubeGlue.CubeFlux

/-!
# An even number of class steps gives a positive transfer operator

`WeightGap.lean` proves the 4D gap for a general plaquette weight with no positivity of the transfer operator `transferW ω L`. For
Wilson's weight the tree has it (`RH.TransferOperator.transfer_nonneg`), by an exponential of a Gram kernel. That proof is about the
exponential and does not carry over. What does is its use of the time links: they rotate the two slices independently.

* `HasRoot ω`: the weight is a convolution square, `w(h g⁻¹) = ∫ S(h k) S(g k) dk` with `S` continuous.
* `linkW_gram`: then the kernel of the time links is a Gram kernel, `linkW ω U V = ∫ Ψ(U, K) Ψ(V, K) dK` over slices `K`.
* **`transferW_nonneg`**: `0 ≤ ⟪f, transferW ω L f⟫` for every weight with a root, at every side `L`. So `transferW ω L = e^{-H}` on the
  complement of its kernel with `H` self-adjoint, and the ratio of `weight_hasRatio` is a gap of `H`.
* **`dens_root`**: `dens_{2k}(h g⁻¹) = ∫ dens_k(h K) dens_k(g K) dK` for `k ≥ 4`: `2k` steps are `k` steps and `k` steps back. So the
  weight of an even number `≥ 8` of steps has a root, whatever the points (`hasRoot_of_dens`), and `transferW_dens_nonneg`.

**Triviality.** The positivity is that of the even powers `coef^{2k} ≥ 0`; it holds for any points of `SU(2)`. At odd `k` a coefficient
can be negative (`hurwitzKappa 3 8 = -13/243`), and nothing is claimed.

Used by name: `kernelW_apply`, `continuous_sliceW`, `linkW`, `timeW` (`WeightKernel.lean`), `transferW` (`WeightGap.lean`), `inner_kerOp`,
`sliceRotate`, `gaugeHaar_mul_left`, `leftEquiv` (`Dec23/TransferOperator`), `RH.CubeGlue.glue_link` (`Dec23/CubeGlue/CubeFlux.lean`),
`norm_dens_term_le`, `integral_tsum_of_bound` (`ClassStep.lean`). New: `HasRoot`, `linkW_gram`, `transferW_nonneg`, `dens_root`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

/-- **The weight is a convolution square.** -/
def HasRoot {N : ℕ} (ω : PlaqWeight N) : Prop :=
  ∃ S : SUN N → ℝ, Continuous S ∧ ∀ g h, ω.w (h * g⁻¹) = ∫ k, S (h * k) * S (g * k) ∂sunHaar N

section gram

variable {N L : ℕ} [NeZero L]

/-- The root on every link of a rotated slice. -/
def rootProd (S : SUN N → ℝ) (A : SliceGauge N L) (U K : SliceConfig N L) : ℝ :=
  ∏ x : SliceSite L, ∏ i : Fin 3, S (sliceRotate A U x i * K x i)

theorem continuous_rootProd {S : SUN N → ℝ} (hS : Continuous S) :
    Continuous fun p : SliceGauge N L × SliceConfig N L × SliceConfig N L => rootProd S p.1 p.2.1 p.2.2 := by
  unfold rootProd sliceRotate
  exact continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => hS.comp (by fun_prop)

/-- The mean of `rootProd` over the rotations of the slice. -/
def rootMean (S : SUN N → ℝ) (U K : SliceConfig N L) : ℝ := ∫ A, rootProd S A U K ∂gaugeHaar N L

theorem continuous_rootMean {S : SUN N → ℝ} (hS : Continuous S) :
    Continuous fun p : SliceConfig N L × SliceConfig N L => rootMean S p.1 p.2 := by
  unfold rootMean
  have h := continuous_parametric_integral_of_continuous (μ := gaugeHaar N L) (s := Set.univ)
    (f := fun (p : SliceConfig N L × SliceConfig N L) (A : SliceGauge N L) => rootProd S A p.1 p.2)
    ((continuous_rootProd hS).comp
      (f := fun q : (SliceConfig N L × SliceConfig N L) × SliceGauge N L => (q.2, q.1.1, q.1.2)) (by fun_prop)) isCompact_univ
  simpa using h

theorem timeW_rotate {ω : PlaqWeight N} {S : SUN N → ℝ}
    (hr : ∀ g h, ω.w (h * g⁻¹) = ∫ k, S (h * k) * S (g * k) ∂sunHaar N) (A B : SliceGauge N L) (U V : SliceConfig N L) :
    timeW ω U (fun x => (A x)⁻¹ * B x) V = ∫ K, rootProd S B V K * rootProd S A U K ∂sliceHaar N L := by
  have e : ∀ (x : SliceSite L) (i : Fin 3), ω.w (timePlaquette U (fun x => (A x)⁻¹ * B x) V x i) =
      ∫ k, S (sliceRotate B V x i * k) * S (sliceRotate A U x i * k) ∂sunHaar N := fun x i => by
    rw [← hr, ← ω.conj (A x)]
    congr 1
    simp only [timePlaquette, sliceRotate]; group
  unfold timeW rootProd RH.TransferOperator.sliceHaar
  simp only [e]
  have h1 : ∀ x : SliceSite L, ∏ i : Fin 3, ∫ k, S (sliceRotate B V x i * k) * S (sliceRotate A U x i * k) ∂sunHaar N =
      ∫ κ : Fin 3 → SUN N, ∏ i, (S (sliceRotate B V x i * κ i) * S (sliceRotate A U x i * κ i))
        ∂(Measure.pi fun _ : Fin 3 => sunHaar N) := fun x =>
    (integral_fintype_prod_eq_prod (fun (i : Fin 3) (k : SUN N) =>
      S (sliceRotate B V x i * k) * S (sliceRotate A U x i * k))).symm
  simp only [h1]
  rw [← integral_fintype_prod_eq_prod (fun (x : SliceSite L) (κ : Fin 3 → SUN N) =>
    ∏ i, (S (sliceRotate B V x i * κ i) * S (sliceRotate A U x i * κ i)))]
  refine integral_congr_ae (Eventually.of_forall fun K => ?_)
  simp only [Finset.prod_mul_distrib]

theorem integrable_cpt {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The kernel of the time links is a Gram kernel.** -/
theorem linkW_gram {ω : PlaqWeight N} {S : SUN N → ℝ} (hS : Continuous S)
    (hr : ∀ g h, ω.w (h * g⁻¹) = ∫ k, S (h * k) * S (g * k) ∂sunHaar N) (U V : SliceConfig N L) :
    linkW ω U V = ∫ K, rootMean S U K * rootMean S V K ∂sliceHaar N L := by
  have h1 : ∀ A : SliceGauge N L, linkW ω U V = ∫ B, timeW ω U (fun x => (A x)⁻¹ * B x) V ∂gaugeHaar N L := fun A =>
    ((gaugeHaar_mul_left fun x => (A x)⁻¹).integral_comp' (f := leftEquiv fun x => (A x)⁻¹) fun W => timeW ω U W V).symm
  have hB : ∀ A : SliceGauge N L, linkW ω U V = ∫ K, rootMean S V K * rootProd S A U K ∂sliceHaar N L := fun A => by
    rw [h1 A]
    simp only [timeW_rotate hr]
    rw [integral_integral_swap (f := fun (B : SliceGauge N L) (K : SliceConfig N L) => rootProd S B V K * rootProd S A U K)
      (integrable_cpt (((continuous_rootProd hS).comp
        (f := fun q : SliceGauge N L × SliceConfig N L => (q.1, V, q.2)) (by fun_prop)).mul ((continuous_rootProd hS).comp
        (f := fun q : SliceGauge N L × SliceConfig N L => (A, U, q.2)) (by fun_prop))))]
    refine integral_congr_ae (Eventually.of_forall fun K => ?_)
    simp only [rootMean, integral_mul_const]
  calc linkW ω U V = ∫ _A, linkW ω U V ∂gaugeHaar N L := by simp
    _ = ∫ A, ∫ K, rootMean S V K * rootProd S A U K ∂sliceHaar N L ∂gaugeHaar N L :=
        integral_congr_ae (Eventually.of_forall fun A => hB A)
    _ = ∫ K, ∫ A, rootMean S V K * rootProd S A U K ∂gaugeHaar N L ∂sliceHaar N L :=
        integral_integral_swap (f := fun (A : SliceGauge N L) (K : SliceConfig N L) => rootMean S V K * rootProd S A U K)
          (integrable_cpt (((continuous_rootMean hS).comp
            (f := fun q : SliceGauge N L × SliceConfig N L => (V, q.2)) (by fun_prop)).mul ((continuous_rootProd hS).comp
            (f := fun q : SliceGauge N L × SliceConfig N L => (q.1, U, q.2)) (by fun_prop))))
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun K => ?_)
        simp only [integral_const_mul]
        rw [mul_comm]; rfl

/-- A Gram kernel is a positive form. -/
theorem gram_form_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {Ψ : X → X → ℝ}
    (hΨ : Continuous fun p : X × X => Ψ p.1 p.2) {φ : X → ℝ} (hφ : Integrable φ μ) :
    0 ≤ ∫ p, (∫ K, Ψ p.1 K * Ψ p.2 K ∂μ) * (φ p.1 * φ p.2) ∂(μ.prod μ) := by
  let Φ : C(X × X, ℝ) := ⟨_, hΨ⟩
  have hint : Integrable (fun q : (X × X) × X => (Ψ q.1.1 q.2 * Ψ q.1.2 q.2) * (φ q.1.1 * φ q.1.2)) ((μ.prod μ).prod μ) := by
    refine ((hφ.mul_prod hφ).comp_fst μ).bdd_mul (c := ‖Φ‖ * ‖Φ‖) ?_ (Eventually.of_forall fun q => ?_)
    · exact ((hΨ.comp (f := fun q : (X × X) × X => (q.1.1, q.2)) (by fun_prop)).mul
        (hΨ.comp (f := fun q : (X × X) × X => (q.1.2, q.2)) (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (Φ.norm_coe_le_norm (q.1.1, q.2)) (Φ.norm_coe_le_norm (q.1.2, q.2)) (norm_nonneg _) (norm_nonneg _)
  have h1 : ∫ p, (∫ K, Ψ p.1 K * Ψ p.2 K ∂μ) * (φ p.1 * φ p.2) ∂(μ.prod μ) =
      ∫ K, ∫ p, (Ψ p.1 K * φ p.1) * (Ψ p.2 K * φ p.2) ∂(μ.prod μ) ∂μ := by
    simp only [← integral_mul_const]
    rw [integral_integral_swap (f := fun (p : X × X) (K : X) => (Ψ p.1 K * Ψ p.2 K) * (φ p.1 * φ p.2)) hint]
    refine integral_congr_ae (Eventually.of_forall fun K => integral_congr_ae (Eventually.of_forall fun p => ?_))
    simp only; ring
  rw [h1]
  refine integral_nonneg fun K => ?_
  simp only
  rw [integral_prod_mul (fun x => Ψ x K * φ x) (fun x => Ψ x K * φ x)]
  exact mul_self_nonneg _

/-- **The transfer operator of the 4D lattice is positive when the plaquette weight is a convolution square.** -/
theorem transferW_nonneg {ω : PlaqWeight N} (h : HasRoot ω) (L : ℕ) [NeZero L] (f : L2 (sliceHaar N L)) :
    0 ≤ inner ℝ f (transferW ω L f) := by
  obtain ⟨S, hS, hr⟩ := h
  let σ : C(SliceConfig N L, ℝ) := ⟨_, continuous_sliceW ω⟩
  have hφ : Integrable (fun U => sliceW ω U * f U) (sliceHaar N L) :=
    (integrable_L2 _ f).bdd_mul (c := ‖σ‖) (continuous_sliceW ω).aestronglyMeasurable
      (Eventually.of_forall fun U => σ.norm_coe_le_norm U)
  have h1 := gram_form_nonneg (sliceHaar N L) (continuous_rootMean (L := L) hS) hφ
  unfold transferW
  rw [inner_kerOp]
  refine h1.trans_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))
  show _ = kernelW ω L (p.1, p.2) * _
  simp only
  rw [kernelW_apply, linkW_gram hS hr]
  ring

/-- Every eigenvalue of the transfer operator is then at least zero. -/
theorem transferW_eigenvalue_nonneg {ω : PlaqWeight N} (h : HasRoot ω) (L : ℕ) [NeZero L] {κ : ℝ} {η : L2 (sliceHaar N L)}
    (hη1 : ‖η‖ = 1) (hη : transferW ω L η = κ • η) : 0 ≤ κ := by
  have h1 := transferW_nonneg h L η
  rw [hη, inner_smul_right, real_inner_self_eq_norm_sq, hη1] at h1
  simpa using h1

end gram

/-! ## An even number of steps -/

variable {ι : Type*} {s : Finset ι} {u : ι → SUN 2}

/-- `∫ χ_m(h K) χ_n(g K) dK = δ χ_n(h g⁻¹)/(n+1)`. -/
theorem integral_chiK_right (m n : ℕ) (g h : SUN 2) :
    ∫ K, chiK m (h * K) * chiK n (g * K) ∂sunHaar 2 = if m = n then chiK n (h * g⁻¹) / ((n : ℝ) + 1) else 0 := by
  have e : ∀ K, chiK m (h * K) * chiK n (g * K) = chiK m (K * h) * chiK n (K⁻¹ * g⁻¹) := fun K => by
    rw [chiK_mul_comm m h K, ← chiK_inv n (g * K), mul_inv_rev]
  simp only [e]
  rw [RH.CubeGlue.glue_link]
  split_ifs
  · rw [chiK_mul_comm]
  · rfl

/-- **`2k` steps are `k` steps and `k` steps back**: `dens_{2k}(h g⁻¹) = ∫ dens_k(h K) dens_k(g K) dK`. -/
theorem dens_root (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ} (hk : 4 ≤ k)
    (a b : SUN 2) : dens s u (2 * k) (b * a⁻¹) = ∫ K, dens s u k (b * K) * dens s u k (a * K) ∂sunHaar 2 := by
  have hd := continuous_dens hs hσ h hk
  have inner1 : ∀ m : ℕ, ∫ K, chiK m (b * K) * dens s u k (a * K) ∂sunHaar 2 = coef s u m ^ k * chiK m (b * a⁻¹) := fun m => by
    have e : ∀ K, chiK m (b * K) * dens s u k (a * K) =
        ∑' n : ℕ, chiK m (b * K) * (((n : ℝ) + 1) * coef s u n ^ k * chiK n (a * K)) := fun K => by
      rw [dens, tsum_mul_left]
    simp_rw [e]
    rw [integral_tsum_of_bound (F := fun n K => chiK m (b * K) * (((n : ℝ) + 1) * coef s u n ^ k * chiK n (a * K))) (sunHaar 2)
      ((summable_tb0 σ k).mul_left ((m : ℝ) + 1))
      (fun n => integrable_sunHaar (((continuous_chiK m).comp (by fun_prop)).mul
        (continuous_const.mul ((continuous_chiK n).comp (by fun_prop)))))
      (fun n K => by
        rw [norm_mul]
        exact mul_le_mul (abs_chiK_le_dim m _) (norm_dens_term_le hs hσ h hk n _) (norm_nonneg _) (by positivity))]
    have e2 : ∀ n : ℕ, ∫ K, chiK m (b * K) * (((n : ℝ) + 1) * coef s u n ^ k * chiK n (a * K)) ∂sunHaar 2 =
        if n = m then coef s u m ^ k * chiK m (b * a⁻¹) else 0 := fun n => by
      have e3 : ∀ K, chiK m (b * K) * (((n : ℝ) + 1) * coef s u n ^ k * chiK n (a * K)) =
          ((n : ℝ) + 1) * coef s u n ^ k * (chiK m (b * K) * chiK n (a * K)) := fun K => by ring
      simp only [e3]
      rw [integral_const_mul, integral_chiK_right]
      by_cases hnm : n = m
      · subst hnm
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [if_pos rfl, if_pos rfl]; field_simp
      · rw [if_neg (Ne.symm hnm), if_neg hnm, mul_zero]
    simp_rw [e2]
    exact tsum_ite_eq m _
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SUN 2)) hd.abs.continuousOn
  have e : ∀ K, dens s u k (b * K) * dens s u k (a * K) =
      ∑' m : ℕ, ((m : ℝ) + 1) * coef s u m ^ k * chiK m (b * K) * dens s u k (a * K) := fun K => by
    rw [dens, tsum_mul_right]
  simp_rw [e]
  rw [integral_tsum_of_bound (F := fun m K => ((m : ℝ) + 1) * coef s u m ^ k * chiK m (b * K) * dens s u k (a * K)) (sunHaar 2)
    ((summable_tb0 σ k).mul_right |dens s u k p|)
    (fun m => integrable_sunHaar ((continuous_const.mul ((continuous_chiK m).comp (by fun_prop))).mul (hd.comp (by fun_prop))))
    (fun m K => by
      rw [norm_mul]
      exact mul_le_mul (norm_dens_term_le hs hσ h hk m _) (hp (Set.mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_dens_term_le hs hσ h hk m 1)))]
  rw [dens]
  refine tsum_congr fun m => ?_
  have e3 : ∀ K, ((m : ℝ) + 1) * coef s u m ^ k * chiK m (b * K) * dens s u k (a * K) =
      ((m : ℝ) + 1) * coef s u m ^ k * (chiK m (b * K) * dens s u k (a * K)) := fun K => by ring
  simp only [e3]
  rw [integral_const_mul, inner1]; ring

/-- **A weight that is the density of an even number `2k ≥ 8` of steps, over a constant, has a root.** -/
theorem hasRoot_of_dens (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ}
    (hk : 4 ≤ k) {a : ℝ} (ha : 0 < a) {ω : PlaqWeight 2} (hω : ∀ U, ω.w U = dens s u (2 * k) U / a) : HasRoot ω := by
  refine ⟨fun U => dens s u k U / Real.sqrt a, (continuous_dens hs hσ h hk).div_const _, fun g h' => ?_⟩
  have e : ∀ K, dens s u k (h' * K) / Real.sqrt a * (dens s u k (g * K) / Real.sqrt a) =
      dens s u k (h' * K) * dens s u k (g * K) / a := fun K => by
    rw [div_mul_div_comm, Real.mul_self_sqrt ha.le]
  simp only [e]
  rw [hω, dens_root hs hσ h hk, integral_div]

/-- **The 4D transfer operator with the weight of an even number `≥ 8` of class steps is positive**, at every side `L`. -/
theorem transferW_dens_nonneg (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ}
    (hk : 4 ≤ k) {a : ℝ} (ha : 0 < a) {ω : PlaqWeight 2} (hω : ∀ U, ω.w U = dens s u (2 * k) U / a) (L : ℕ) [NeZero L]
    (f : L2 (sliceHaar 2 L)) : 0 ≤ inner ℝ f (transferW ω L f) :=
  transferW_nonneg (hasRoot_of_dens hs hσ h hk ha hω) L f

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.linkW_gram
#print axioms RH.HurwitzGauge.transferW_nonneg
#print axioms RH.HurwitzGauge.transferW_eigenvalue_nonneg
#print axioms RH.HurwitzGauge.dens_root
#print axioms RH.HurwitzGauge.transferW_dens_nonneg
