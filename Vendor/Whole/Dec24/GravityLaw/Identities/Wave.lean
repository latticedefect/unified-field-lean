import Vendor.Whole.Dec24.GravityLaw.Identities.Bianchi
import Vendor.Whole.Dec24.GravityLaw.Covariance.Fields
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The wave operator in divergence form

`∂_i det g = det g · tr(g⁻¹ ∂_i g)`, so `∂_i √|det g| = √|det g| ∑_k Γ^k_{ik}`, and the wave operator of a `C²` metric is
`□_g f = |det g|^{-1/2} ∑_i ∂_i(|det g|^{1/2} ∑_j g^{ij} ∂_j f)`.

On the proof path: in this form the wave operator is symmetric for the measure `√|det g| dx`, which is how the billiard's
Laplacian and the waves on a hole are paired. The derivative of the determinant follows
`Ports/OpenaiErh/OAI/LinearAlgebra/Determinant/Jacobi.lean`, with the partial derivative at a point for the derivation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Identities

open scoped BigOperators Matrix Topology ContDiff
open RH.GravityLaw.Covariance

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordPartial_prod {J : Type*} [DecidableEq J] (s : Finset J) {x : J → Coord n → ℝ} {p : Coord n} (i : Fin n)
    (hx : ∀ a, DifferentiableAt ℝ (x a) p) :
    coordPartial i (fun q => ∏ a ∈ s, x a q) p =
      ∑ b ∈ s, ∏ a ∈ s, if a = b then coordPartial i (x a) p else x a p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hd : DifferentiableAt ℝ (fun q => ∏ a ∈ s, x a q) p := (HasFDerivAt.finsetProd fun b _ => (hx b).hasFDerivAt).differentiableAt
    simp only [Finset.prod_insert ha]
    rw [Calculus.coordPartial_mul (hx a) hd, ih, Finset.sum_insert ha, if_pos rfl, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.prod_congr rfl fun j hj => (if_neg (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (by rintro rfl; contradiction)]

/-- **The derivative of a determinant**: `∂_i det A = tr(adj(A) ∂_i A)`. -/
theorem coordPartial_det {A : MetricField n} {p : Coord n} (hA : DiffM A p) (i : Fin n) :
    coordPartial i (fun q => (A q).det) p = ((A p).adjugate * dM i A p).trace := by
  change _ = ∑ k, (A p).adjugate.mulVec (fun j => dM i A p j k) k
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply, Matrix.updateCol_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n), DifferentiableAt ℝ (fun q => ∏ a, A q (σ a) a) p := fun σ =>
    (HasFDerivAt.finsetProd fun a _ => (hA (σ a) a).hasFDerivAt).differentiableAt
  rw [Calculus.coordPartial_sum Finset.univ
    (F := fun (σ : Equiv.Perm (Fin n)) q => Equiv.Perm.sign σ • ∏ a, A q (σ a) a), Finset.sum_comm]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    rw [Calculus.coordPartial_const_mul, coordPartial_prod Finset.univ (x := fun a q => A q (σ a) a) i
      (fun a => hA (σ a) a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    split_ifs with h
    · subst h; rfl
    · rfl
  · intro σ _
    simp only [Units.smul_def, zsmul_eq_mul]
    exact (hprod σ).const_mul _

section OnOpen

variable {g : MetricField n} {V : Set (Coord n)} {p : Coord n}

/-- `∂_i det g = 2 det g ∑_k Γ^k_{ik}`. -/
theorem coordPartial_det_metric (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (i : Fin n) :
    coordPartial i (fun q => (g q).det) p = 2 * (g p).det * ∑ k, christoffel g k i k p := by
  have hu : IsUnit (g p).det := isUnit_iff_ne_zero.2 (hg.nondeg p hp)
  rw [coordPartial_det ((hg.smooth p hp).diffM (by norm_num)), dM_metric hV hg hp, Matrix.mul_add, Matrix.trace_add,
    ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.trace_mul_comm (g p).adjugate, Matrix.mul_assoc,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_transpose]
  simp only [Matrix.trace, Matrix.diag, gammaM, Matrix.of_apply, smul_eq_mul]
  ring

/-- `∂_i √|det g| = √|det g| ∑_k Γ^k_{ik}`. -/
theorem coordPartial_volume (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (i : Fin n) :
    DifferentiableAt ℝ (fun q => √|(g q).det|) p ∧
      coordPartial i (fun q => √|(g q).det|) p = √|(g p).det| * ∑ k, christoffel g k i k p := by
  have hd := hg.nondeg p hp
  have hD : DifferentiableAt ℝ (fun q => (g q).det) p :=
    (smooth_det (hg.smooth p hp)).differentiableAt (by norm_num)
  have ha : 0 < |(g p).det| := abs_pos.2 hd
  have hf : HasDerivAt (fun x : ℝ => √|x|) ((SignType.sign (g p).det : ℝ) / (2 * √|(g p).det|)) (g p).det :=
    (hasDerivAt_abs hd).sqrt ha.ne'
  refine ⟨DifferentiableAt.comp (g := fun x : ℝ => √|x|) p hf.differentiableAt hD, ?_⟩
  rw [Calculus.coordPartial_real_comp (φ := fun x : ℝ => √|x|) hf.differentiableAt hD, hf.deriv,
    coordPartial_det_metric hV hg hp]
  have hs : √|(g p).det| ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have h1 : (SignType.sign (g p).det : ℝ) * (g p).det = √|(g p).det| * √|(g p).det| := by
    rw [Real.mul_self_sqrt ha.le, sign_mul_self]
  field_simp
  linear_combination (∑ k, christoffel g k i k p) * h1

/-- **The divergence form of the wave operator**, for functions with values in any real normed space. -/
theorem wave_divergence (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) {f : Coord n → E}
    (hf : ContDiffAt ℝ 2 f p) :
    ∑ i, ∑ j, inverseMetric g p i j • hess g f i j p =
      (√|(g p).det|)⁻¹ • ∑ i, coordPartial i
        (fun q => √|(g q).det| • ∑ j, inverseMetric g q i j • coordPartial j f q) p := by
  have hd := hg.nondeg p hp
  have hs : √|(g p).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hd)).ne'
  have hH : DiffM (fun q => (g q)⁻¹) p := ((hg.smooth p hp).inv hd).diffM (by norm_num)
  have hdf := fun j => Calculus.differentiableAt_coordPartial hf j
  have hin : ∀ i j, DifferentiableAt ℝ (fun q => inverseMetric g q i j • coordPartial j f q) p :=
    fun i j => (hH i j).smul (hdf j)
  have dH : ∀ i j, coordPartial i (fun q => inverseMetric g q i j) p =
      -(∑ s, christoffel g i i s p * inverseMetric g p s j) - ∑ s, inverseMetric g p i s * christoffel g j i s p :=
    fun i j => by
      have h := congrFun (congrFun (dM_inv hV hg hp i) i) j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, gammaM,
        Matrix.of_apply] at h
      exact h
  have step : ∀ i, coordPartial i (fun q => √|(g q).det| • ∑ j, inverseMetric g q i j • coordPartial j f q) p =
      √|(g p).det| • (∑ j, ((∑ k, christoffel g k i k p) * inverseMetric g p i j) • coordPartial j f p +
        ∑ j, (inverseMetric g p i j • coordPartial i (coordPartial j f) p +
          (-(∑ s, christoffel g i i s p * inverseMetric g p s j) -
            ∑ s, inverseMetric g p i s * christoffel g j i s p) • coordPartial j f p)) := fun i => by
    rw [Calculus.coordPartial_smul (coordPartial_volume hV hg hp i).1 (DifferentiableAt.fun_sum fun j _ => hin i j),
      (coordPartial_volume hV hg hp i).2, Calculus.coordPartial_sum Finset.univ fun j _ => hin i j, add_comm, mul_smul,
      ← smul_add, Finset.smul_sum]
    simp only [smul_smul]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by
      rw [Calculus.coordPartial_smul (c := fun q => inverseMetric g q i j) (hH i j) (hdf j), ← dH]
  simp only [step, ← Finset.smul_sum]
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  simp only [Finset.sum_add_distrib, sub_smul, neg_smul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hess,
    smul_sub, Finset.smul_sum, smul_smul]
  have t1 : ∑ i, ∑ j, ((∑ k, christoffel g k i k p) * inverseMetric g p i j) • coordPartial j f p =
      ∑ i, ∑ j, (∑ s, christoffel g i i s p * inverseMetric g p s j) • coordPartial j f p := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j =>
      (∑ s, christoffel g i i s p * inverseMetric g p s j) • coordPartial j f p)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [gammaM_comm hV hg hp k i k]
  have t2 : ∑ i, ∑ j, (∑ s, inverseMetric g p i s * christoffel g j i s p) • coordPartial j f p =
      ∑ i, ∑ j, ∑ k, (inverseMetric g p i j * christoffel g k i j p) • coordPartial k f p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_smul
  rw [t1, t2]
  abel

/-- **The divergence form of the wave operator**:
`□_g f = |det g|^{-1/2} ∑_i ∂_i(|det g|^{1/2} ∑_j g^{ij} ∂_j f)`. -/
theorem waveOp_divergence (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) {f : Coord n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    waveOp g f p = (√|(g p).det|)⁻¹ * ∑ i, coordPartial i
      (fun q => √|(g q).det| * ∑ j, inverseMetric g q i j * coordPartial j f q) p :=
  (waveOp_eq g f p).trans (wave_divergence hV hg hp hf)

/-- The divergence form of the wave operator on complex functions. -/
theorem waveOpC_divergence (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) {f : Coord n → ℂ}
    (hf : ContDiffAt ℝ 2 f p) :
    waveOpC g f p = ((√|(g p).det|)⁻¹ : ℝ) * ∑ i, coordPartial i
      (fun q => (√|(g q).det| : ℂ) * ∑ j, (inverseMetric g q i j : ℂ) * coordPartial j f q) p := by
  rw [waveOpC_eq, wave_divergence hV hg hp hf]
  simp only [Complex.real_smul]

end OnOpen

end RH.GravityLaw.Identities
