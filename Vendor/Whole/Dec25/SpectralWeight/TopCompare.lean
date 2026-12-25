import Vendor.Whole.Dec23.TransferOperator.KernelChain
import Mathlib.Analysis.MeanInequalities

/-!
# Two kernels on one space: the top eigenvalue under the pointwise order, and the cross ratio of a geometric mean

`X` compact with a probability measure `μ`, kernels continuous on `X × X`.

* **`lam_le_of_le`**: if `0 ≤ K ≤ K'` pointwise, the eigenvalue `λ` of a unit eigenvector of `kerOp μ K` is at most any bound `λ'` of
  the norm of `kerOp μ K'`. The test vector is `|Ω|`: `λ = ⟪Ω, T Ω⟫ ≤ ⟪|Ω|, T' |Ω|⟫ ≤ λ'`.
* **`lam_le_of_sum`**: if `K ≤ ∑_g c_g K_g`, `c_g ≥ 0`, then `λ ≤ ∑_g c_g λ_g`.
* **`lam_le_of_geom`**: if `K = ∏_g K_g^{c_g}` pointwise with `∑ c_g = 1` (the kernel of the fine lattice as the geometric mean of moved
  ones), then `λ ≤ ∑ c_g λ_g`: the operator form of `RH.WeakCoupling.partW_le_of_average`, for the top eigenvalue.
* **`cross_geom`**: if every `K_g` has the cross ratio `K_g(x, y') K_g(x', y) ≤ E_g K_g(x, y) K_g(x', y')`, so has `∏ K_g^{c_g}` with
  `∏ E_g^{c_g}`.

**Where the comparison of the second eigenvalues stops.** The goal is `∀ f, ⟪Ω, f⟫ = 0 → ‖kerOp μ K f‖ ≤ r λ ‖f‖` from the same for the
`K_g`. The test vector of `lam_le_of_le` is `|f|`, and `|f|` is not orthogonal to the vacuum, so the argument gives no bound off it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory Filter Topology RH.TransferOperator

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem form_abs (K : C(X × X, ℝ)) (u : L2 μ) :
    inner ℝ (|u| : L2 μ) (kerOp μ K |u|) = ∫ p, K p * (|u p.1| * |u p.2|) ∂(μ.prod μ) := by
  have hab : (|u| : L2 μ) =ᵐ[μ] fun x => |u x| := Lp.coeFn_abs u
  rw [inner_kerOp]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hab,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hab] with p h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2]

theorem integrable_kform (K : C(X × X, ℝ)) {v w : X → ℝ} (hv : Integrable v μ) (hw : Integrable w μ) :
    Integrable (fun p : X × X => K p * (v p.1 * w p.2)) (μ.prod μ) :=
  (hv.mul_prod hw).bdd_mul (c := ‖K‖) K.continuous.aestronglyMeasurable (Eventually.of_forall fun p => K.norm_coe_le_norm p)

/-- The eigenvalue of a unit eigenvector is at most the form at `|Ω|` of any pointwise larger function. -/
theorem lam_le_absform {K : C(X × X, ℝ)} (hK0 : ∀ p, 0 ≤ K p) {F : X × X → ℝ} (hle : ∀ p, K p ≤ F p)
    {lam : ℝ} {Ω : L2 μ} (hF : Integrable (fun p : X × X => F p * (|Ω p.1| * |Ω p.2|)) (μ.prod μ))
    (hΩ1 : ‖Ω‖ = 1) (hT : kerOp μ K Ω = lam • Ω) :
    lam ≤ ∫ p, F p * (|Ω p.1| * |Ω p.2|) ∂(μ.prod μ) := by
  have hiu := integrable_L2 μ Ω
  have hlam : lam = inner ℝ Ω (kerOp μ K Ω) := by
    rw [hT, inner_smul_right, real_inner_self_eq_norm_sq, hΩ1]; ring
  rw [hlam, inner_kerOp]
  refine integral_mono (integrable_kform μ K hiu hiu) hF fun p => ?_
  show K p * (Ω p.1 * Ω p.2) ≤ F p * (|Ω p.1| * |Ω p.2|)
  have h1 : Ω p.1 * Ω p.2 ≤ |Ω p.1| * |Ω p.2| := by rw [← abs_mul]; exact le_abs_self _
  exact (mul_le_mul_of_nonneg_left h1 (hK0 p)).trans (mul_le_mul_of_nonneg_right (hle p) (by positivity))

theorem absform_le {K : C(X × X, ℝ)} {lam : ℝ} (h : ∀ g : L2 μ, ‖kerOp μ K g‖ ≤ lam * ‖g‖) {Ω : L2 μ} (hΩ1 : ‖Ω‖ = 1) :
    ∫ p, K p * (|Ω p.1| * |Ω p.2|) ∂(μ.prod μ) ≤ lam := by
  rw [← form_abs]
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_abs_eq_norm, hΩ1, one_mul]
  have := h |Ω|
  rwa [norm_abs_eq_norm, hΩ1, mul_one] at this

/-- **The top eigenvalue is monotone under the pointwise order of positive kernels.** -/
theorem lam_le_of_le {K K' : C(X × X, ℝ)} (hK0 : ∀ p, 0 ≤ K p) (hle : ∀ p, K p ≤ K' p) {lam lam' : ℝ} {Ω : L2 μ}
    (hΩ1 : ‖Ω‖ = 1) (hT : kerOp μ K Ω = lam • Ω) (h' : ∀ g : L2 μ, ‖kerOp μ K' g‖ ≤ lam' * ‖g‖) : lam ≤ lam' := by
  have hia := (integrable_L2 μ Ω).abs
  exact (lam_le_absform μ hK0 hle (integrable_kform μ K' hia hia) hΩ1 hT).trans (absform_le μ h' hΩ1)

/-- **A sum of kernels**: `K ≤ ∑ c_g K_g` gives `λ ≤ ∑ c_g λ_g`. -/
theorem lam_le_of_sum {G : Type*} (s : Finset G) {K : C(X × X, ℝ)} (Kg : G → C(X × X, ℝ)) (c lamg : G → ℝ)
    (hK0 : ∀ p, 0 ≤ K p) (hc : ∀ g ∈ s, 0 ≤ c g) (hle : ∀ p, K p ≤ ∑ g ∈ s, c g * Kg g p)
    (hg : ∀ g ∈ s, ∀ x : L2 μ, ‖kerOp μ (Kg g) x‖ ≤ lamg g * ‖x‖) {lam : ℝ} {Ω : L2 μ} (hΩ1 : ‖Ω‖ = 1)
    (hT : kerOp μ K Ω = lam • Ω) : lam ≤ ∑ g ∈ s, c g * lamg g := by
  have hia := (integrable_L2 μ Ω).abs
  have hI : ∀ g, Integrable (fun p : X × X => Kg g p * (|Ω p.1| * |Ω p.2|)) (μ.prod μ) := fun g =>
    integrable_kform μ (Kg g) hia hia
  have e : ∀ p : X × X, (∑ g ∈ s, c g * Kg g p) * (|Ω p.1| * |Ω p.2|) = ∑ g ∈ s, c g * (Kg g p * (|Ω p.1| * |Ω p.2|)) :=
    fun p => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by ring
  have hF : Integrable (fun p : X × X => (∑ g ∈ s, c g * Kg g p) * (|Ω p.1| * |Ω p.2|)) (μ.prod μ) := by
    simp only [e]; exact integrable_finsetSum _ fun g _ => (hI g).const_mul _
  refine (lam_le_absform μ hK0 hle hF hΩ1 hT).trans ?_
  simp only [e]
  rw [integral_finsetSum _ fun g _ => (hI g).const_mul _]
  refine Finset.sum_le_sum fun g hgs => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (absform_le μ (hg g hgs) hΩ1) (hc g hgs)

/-- **A geometric mean of kernels**: `K = ∏ K_g^{c_g}`, `∑ c_g = 1`, gives `λ ≤ ∑ c_g λ_g`. -/
theorem lam_le_of_geom {G : Type*} (s : Finset G) {K : C(X × X, ℝ)} (Kg : G → C(X × X, ℝ)) (c lamg : G → ℝ)
    (hc : ∀ g ∈ s, 0 ≤ c g) (hc1 : ∑ g ∈ s, c g = 1) (hKg : ∀ g p, 0 ≤ Kg g p) (hK : ∀ p, K p = ∏ g ∈ s, Kg g p ^ c g)
    (hg : ∀ g ∈ s, ∀ x : L2 μ, ‖kerOp μ (Kg g) x‖ ≤ lamg g * ‖x‖) {lam : ℝ} {Ω : L2 μ} (hΩ1 : ‖Ω‖ = 1)
    (hT : kerOp μ K Ω = lam • Ω) : lam ≤ ∑ g ∈ s, c g * lamg g := by
  refine lam_le_of_sum μ s Kg c lamg (fun p => ?_) hc (fun p => ?_) hg hΩ1 hT
  · rw [hK]; exact Finset.prod_nonneg fun g _ => Real.rpow_nonneg (hKg g p) _
  · rw [hK]
    exact Real.geom_mean_le_arith_mean_weighted s c (fun g => Kg g p) hc hc1 fun g _ => hKg g p

/-- **The cross ratio of a geometric mean is at most the geometric mean of the cross ratios.** -/
theorem cross_geom {G : Type*} (s : Finset G) (c : G → ℝ) (hc : ∀ g ∈ s, 0 ≤ c g) {A B C D E : G → ℝ}
    (hA : ∀ g, 0 ≤ A g) (hB : ∀ g, 0 ≤ B g) (hC : ∀ g, 0 ≤ C g) (hD : ∀ g, 0 ≤ D g) (hE : ∀ g, 0 ≤ E g)
    (h : ∀ g ∈ s, A g * B g ≤ E g * (C g * D g)) :
    (∏ g ∈ s, A g ^ c g) * (∏ g ∈ s, B g ^ c g) ≤
      (∏ g ∈ s, E g ^ c g) * ((∏ g ∈ s, C g ^ c g) * (∏ g ∈ s, D g ^ c g)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun g _ => mul_nonneg (Real.rpow_nonneg (hA g) _) (Real.rpow_nonneg (hB g) _)) fun g hg => ?_
  rw [← Real.mul_rpow (hA g) (hB g), ← Real.mul_rpow (hC g) (hD g), ← Real.mul_rpow (hE g) (mul_nonneg (hC g) (hD g))]
  exact Real.rpow_le_rpow (mul_nonneg (hA g) (hB g)) (h g hg) (hc g hg)

end RH.SpectralWeight

#print axioms RH.SpectralWeight.lam_le_of_le
#print axioms RH.SpectralWeight.lam_le_of_sum
#print axioms RH.SpectralWeight.lam_le_of_geom
#print axioms RH.SpectralWeight.cross_geom
