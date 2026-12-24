import Vendor.Whole.Dec24.GravityLaw.Covariance.Curvature
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Waves, geodesics, Killing fields and signature under a change of coordinates

The covariant Hessian, the geodesic equation, the Lie derivative of the metric, the signature and the quadratic form of a
pulled-back metric, each in terms of the metric. On the proof path: a wave equation, a geodesic or a symmetry computed in
one chart of a hole is carried to another chart by these.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Covariance

open scoped BigOperators Matrix ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Congruence by an invertible matrix -/

theorem congr_eq_zero {J X : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnit J.det) : Jᵀ * X * J = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h1 := congrArg (fun M => M * J⁻¹) h
  simp only [Matrix.mul_nonsing_inv_cancel_right _ _ hu, Matrix.zero_mul] at h1
  have h2 := congrArg (fun M => (Jᵀ)⁻¹ * M) h1
  have hu' : IsUnit (Jᵀ).det := by rwa [Matrix.det_transpose]
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hu', Matrix.mul_zero] using h2

theorem congr_inj {J X Y : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnit J.det) :
    Jᵀ * X * J = Jᵀ * Y * J ↔ X = Y := by
  rw [← sub_eq_zero, ← Matrix.sub_mul, ← Matrix.mul_sub, congr_eq_zero hu, sub_eq_zero]

/-- `J (Jᵀ G J)⁻¹ Jᵀ = G⁻¹`. -/
theorem jac_inv_congr {J : Matrix (Fin n) (Fin n) ℝ} (G : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit J.det) :
    J * (Jᵀ * G * J)⁻¹ * Jᵀ = G⁻¹ := by
  have hu' : IsUnit (Jᵀ).det := by rwa [Matrix.det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
    Matrix.nonsing_inv_mul_cancel_right _ _ hu']

/-- Contraction with the inverse metric does not depend on the coordinates. -/
theorem contract_congr {J : Matrix (Fin n) (Fin n) ℝ} (G : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit J.det)
    (X : Fin n → Fin n → E) :
    ∑ i, ∑ j, (Jᵀ * G * J)⁻¹ i j • ∑ a, ∑ b, (J a i * J b j) • X a b = ∑ a, ∑ b, G⁻¹ a b • X a b := by
  rw [← jac_inv_congr G hu]
  set H := (Jᵀ * G * J)⁻¹
  have e : ∀ a b, (J * H * Jᵀ) a b = ∑ i, ∑ j, H i j * (J a i * J b j) := fun a b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Finset.sum_smul, Finset.smul_sum, smul_smul]
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, (H i j * (J a i * J b j)) • X a b :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, (H i j * (J a i * J b j)) • X a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, (H i j * (J a i * J b j)) • X a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-! ### Signature and quadratic form -/

/-- `quad (φ^* g) p v = quad g (φ p) (J v)`, for every map `φ`. -/
theorem quad_pullback (φ : Coord n → Coord n) (g : MetricField n) (p v : Coord n) :
    quad (pullback φ g) p v = quad g (φ p) (jacobian φ p *ᵥ v) := by
  simp only [quad, pullback, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The signature of a metric is the same in all coordinates with invertible Jacobian. -/
theorem isLorentzianAt_pullback {φ : Coord n → Coord n} {g : MetricField n} {p : Coord n}
    (hu : IsUnit (jacobian φ p).det) : IsLorentzianAt (pullback φ g) p ↔ IsLorentzianAt g (φ p) := by
  set J := jacobian φ p with hJ
  have hh : pullback φ g p = Jᵀ * g (φ p) * J := rfl
  have hs : (pullback φ g p).IsSymm ↔ (g (φ p)).IsSymm := by
    unfold Matrix.IsSymm
    rw [hh, ← congr_inj hu (X := (g (φ p))ᵀ)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  unfold IsLorentzianAt
  rw [hs, hh]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨P, i₀, hP, e⟩
    refine ⟨J * P, i₀, by rw [Matrix.det_mul]; exact hu.mul hP, ?_⟩
    rw [← e]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · rintro ⟨P, i₀, hP, e⟩
    refine ⟨J⁻¹ * P, i₀, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact ((Matrix.isUnit_nonsing_inv_det_iff).2 hu).mul hP
    · rw [← e]
      have h1 : J * (J⁻¹ * P) = P := Matrix.mul_nonsing_inv_cancel_left _ _ hu
      calc (J⁻¹ * P)ᵀ * (Jᵀ * g (φ p) * J) * (J⁻¹ * P)
          = (J * (J⁻¹ * P))ᵀ * g (φ p) * (J * (J⁻¹ * P)) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [h1]

section Change

variable {φ : Coord n → Coord n} {U V : Set (Coord n)} {g : MetricField n}

/-- **The transformation law of the Christoffel symbols**:
`∑_k J^c_k Γ̃^k_{ij} = ∑_{a,b} J^a_i J^b_j Γ^c_{ab}(φ p) + ∂_i ∂_j φ^c`. -/
theorem christoffel_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    (c i j : Fin n) :
    ∑ k, jacobian φ p c k * christoffel (pullback φ g) k i j p =
      (∑ a, ∑ b, jacobian φ p a i * jacobian φ p b j * christoffel g c a b (φ p)) +
        coordPartial i (coordPartial j (fun q => φ q c)) p := by
  have h := congrFun (congrFun (jac_mul_gammaM hφ hg hp i) c) j
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply] at h
  refine h.trans ?_
  congr 1
  simp only [connM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [gammaM, Matrix.of_apply]; ring

/-- The covariant Hessian `∂_i ∂_j f − Γ^k_{ij} ∂_k f`. -/
def hess (g : MetricField n) (f : Coord n → E) (i j : Fin n) (p : Coord n) : E :=
  coordPartial i (coordPartial j f) p - ∑ k, christoffel g k i j p • coordPartial k f p

/-- The covariant Hessian is a tensor. -/
theorem hess_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    {f : Coord n → E} (hf : ContDiffAt ℝ 2 f (φ p)) (i j : Fin n) :
    hess (pullback φ g) (fun q => f (φ q)) i j p =
      ∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) • hess g f a b (φ p) := by
  have hφd := hφ.differentiableAt hp
  have hJ : DiffM (jacobian φ) p := (hφ.smooth_jac hp).diffM (by norm_num)
  have hfd : ∀ᶠ q in nhds p, DifferentiableAt ℝ f (φ q) :=
    hφd.continuousAt.eventually ((hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num))
  have hdf : ∀ b, DifferentiableAt ℝ (coordPartial b f) (φ p) := fun b =>
    (contDiffAt_coordPartial (m := 1) hf (by norm_num) b).differentiableAt (by norm_num)
  have first : ∀ j, coordPartial j (fun q => f (φ q)) =ᶠ[nhds p]
      fun q => ∑ b, jacobian φ q b j • coordPartial b f (φ q) := fun j => by
    filter_upwards [hfd, hφ.isOpen_source.mem_nhds hp] with q hq hqU
    exact coordPartial_comp j hq (hφ.differentiableAt hqU)
  have second : coordPartial i (coordPartial j (fun q => f (φ q))) p =
      (∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) • coordPartial a (coordPartial b f) (φ p)) +
        ∑ b, dM i (jacobian φ) p b j • coordPartial b f (φ p) := by
    rw [coordPartial_congr i (first j),
      coordPartial_sum Finset.univ (f := fun b q => jacobian φ q b j • coordPartial b f (φ q)) i
        fun b _ => (hJ b j).smul ((hdf b).comp p hφd), Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coordPartial_smul (f := fun q => coordPartial b f (φ q)) i (hJ b j) ((hdf b).comp p hφd),
      coordPartial_comp i (hdf b) hφd, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
  have third : ∑ k, christoffel (pullback φ g) k i j p • coordPartial k (fun q => f (φ q)) p =
      (∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) •
        ∑ c, christoffel g c a b (φ p) • coordPartial c f (φ p)) +
        ∑ c, dM i (jacobian φ) p c j • coordPartial c f (φ p) := by
    have e : ∀ k, coordPartial k (fun q => f (φ q)) p = ∑ c, jacobian φ p c k • coordPartial c f (φ p) :=
      fun k => coordPartial_comp k (hf.differentiableAt (by norm_num)) hφd
    simp only [e, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc _ = ∑ c, (∑ k, jacobian φ p c k * christoffel (pullback φ g) k i j p) • coordPartial c f (φ p) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      _ = (∑ c, ∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j * christoffel g c a b (φ p)) •
            coordPartial c f (φ p)) + ∑ c, dM i (jacobian φ) p c j • coordPartial c f (φ p) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [christoffel_pullback hφ hg hp, add_smul, Finset.sum_smul]
          simp only [Finset.sum_smul]
          rfl
      _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hess, second, third, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [hess, smul_sub]

theorem wave_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    {f : Coord n → E} (hf : ContDiffAt ℝ 2 f (φ p)) :
    ∑ i, ∑ j, inverseMetric (pullback φ g) p i j • hess (pullback φ g) (fun q => f (φ q)) i j p =
      ∑ i, ∑ j, inverseMetric g (φ p) i j • hess g f i j (φ p) := by
  simp only [hess_pullback hφ hg hp hf]
  exact contract_congr (g (φ p)) (hφ.isUnit hp) _

theorem waveOp_eq (g : MetricField n) (f : Coord n → ℝ) (p : Coord n) :
    waveOp g f p = ∑ i, ∑ j, inverseMetric g p i j • hess g f i j p := rfl

theorem waveOpC_eq (g : MetricField n) (f : Coord n → ℂ) (p : Coord n) :
    waveOpC g f p = ∑ i, ∑ j, inverseMetric g p i j • hess g f i j p := by
  simp only [waveOpC, hess, Complex.real_smul]

/-! ### Geodesics -/

/-- The left side `γ̈^k + Γ^k_{ij} γ̇^i γ̇^j` of the geodesic equation. -/
def geodesicResidual (g : MetricField n) (γ : ℝ → Coord n) (t : ℝ) (k : Fin n) : ℝ :=
  deriv (fun u => deriv (fun v => γ v k) u) t +
    ∑ i, ∑ j, christoffel g k i j (γ t) * deriv (fun v => γ v i) t * deriv (fun v => γ v j) t

theorem hasDerivAt_along {f : Coord n → ℝ} {γ : ℝ → Coord n} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun u => f (γ u)) (∑ i, deriv (fun v => γ v i) t * coordPartial i f (γ t)) t := by
  have h1 : HasDerivAt γ (fun i => deriv (fun v => γ v i) t) t :=
    hasDerivAt_pi.2 fun i => (differentiableAt_pi.1 hγ i).hasDerivAt
  have := hf.hasFDerivAt.comp_hasDerivAt t h1
  rw [fderiv_vec] at this
  exact this

/-- The left side of the geodesic equation is a vector: `D(φ ∘ γ) = J D̃γ`. -/
theorem geodesicResidual_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {γ : ℝ → Coord n} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (ht : γ t ∈ U) :
    geodesicResidual g (fun u => φ (γ u)) t =
      jacobian φ (γ t) *ᵥ geodesicResidual (pullback φ g) γ t := by
  have hγd : DifferentiableAt ℝ γ t := hγ.differentiableAt (by norm_num)
  have hJ : DiffM (jacobian φ) (γ t) := (hφ.smooth_jac ht).diffM (by norm_num)
  set v : Fin n → ℝ → ℝ := fun i u => deriv (fun w => γ w i) u with hv
  have hvd : ∀ i, DifferentiableAt ℝ (v i) t := fun i => by
    have h : ContDiffAt ℝ 2 (fun w => γ w i) t := contDiffAt_pi.1 hγ i
    have h1 : ContDiffAt ℝ 1 (fun u => fderiv ℝ (fun w => γ w i) u 1) t :=
      (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.differentiableAt (by norm_num)
  have first : ∀ a, ∀ᶠ u in nhds t, deriv (fun w => φ (γ w) a) u = ∑ i, v i u * jacobian φ (γ u) a i := by
    intro a
    filter_upwards [hγ.eventually (by simp),
      hγd.continuousAt.eventually (hφ.isOpen_source.mem_nhds ht)] with u hu hU
    exact (hasDerivAt_along (f := fun q => φ q a) (differentiableAt_pi.1 (hφ.differentiableAt hU) a)
      (hu.differentiableAt (by norm_num))).deriv
  have second : ∀ a, deriv (fun u => deriv (fun w => φ (γ w) a) u) t =
      ∑ i, (deriv (v i) t * jacobian φ (γ t) a i +
        v i t * ∑ j, v j t * dM j (jacobian φ) (γ t) a i) := by
    intro a
    rw [(Filter.EventuallyEq.deriv_eq (first a))]
    exact (HasDerivAt.fun_sum fun i _ => (hvd i).hasDerivAt.mul
      (hasDerivAt_along (f := fun q => jacobian φ q a i) (hJ a i) hγd)).deriv
  ext c
  have hv1 : ∀ a, deriv (fun w => φ (γ w) a) t = ∑ i, v i t * jacobian φ (γ t) a i :=
    fun a => (first a).self_of_nhds
  simp only [geodesicResidual, second, hv1, Matrix.mulVec, dotProduct]
  change _ = ∑ k, jacobian φ (γ t) c k * (deriv (v k) t + ∑ i, ∑ j,
    christoffel (pullback φ g) k i j (γ t) * v i t * v j t)
  have L : ∑ a, ∑ b, christoffel g c a b (φ (γ t)) * (∑ i, v i t * jacobian φ (γ t) a i) *
      (∑ j, v j t * jacobian φ (γ t) b j) =
      ∑ i, ∑ j, v i t * v j t *
        ∑ a, ∑ b, jacobian φ (γ t) a i * jacobian φ (γ t) b j * christoffel g c a b (φ (γ t)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ a, ∑ b, ∑ i, ∑ j, christoffel g c a b (φ (γ t)) * (v i t * jacobian φ (γ t) a i) *
          (v j t * jacobian φ (γ t) b j) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, christoffel g c a b (φ (γ t)) * (v i t * jacobian φ (γ t) a i) *
          (v j t * jacobian φ (γ t) b j) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, christoffel g c a b (φ (γ t)) * (v i t * jacobian φ (γ t) a i) *
          (v j t * jacobian φ (γ t) b j) := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, christoffel g c a b (φ (γ t)) * (v i t * jacobian φ (γ t) a i) *
          (v j t * jacobian φ (γ t) b j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, christoffel g c a b (φ (γ t)) * (v i t * jacobian φ (γ t) a i) *
          (v j t * jacobian φ (γ t) b j) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have R : ∑ k, jacobian φ (γ t) c k * ∑ i, ∑ j, christoffel (pullback φ g) k i j (γ t) * v i t * v j t =
      ∑ i, ∑ j, v i t * v j t * ∑ k, jacobian φ (γ t) c k * christoffel (pullback φ g) k i j (γ t) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have S : ∑ i, v i t * ∑ j, v j t * dM j (jacobian φ) (γ t) c i =
      ∑ i, ∑ j, v i t * v j t * coordPartial i (coordPartial j (fun q => φ q c)) (γ t) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ = v i t * v j t * dM i (jacobian φ) (γ t) c j
    ring
  rw [L]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [R, S]
  simp only [christoffel_pullback hφ hg ht, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (deriv (v i) t) (jacobian φ (γ t) c i)]
  ring

/-! ### Killing fields -/

/-- The Lie derivative of the metric as a matrix. -/
def lieM (g : MetricField n) (ξ : Coord n → Coord n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => lieMetric g ξ i j p

theorem lieM_eq (g : MetricField n) (ξ : Coord n → Coord n) (p : Coord n) :
    lieM g ξ p = (∑ k, ξ p k • dM k g p) + (jacobian ξ p)ᵀ * g p + g p * jacobian ξ p := by
  ext i j
  simp only [lieM, lieMetric, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, dM, jacobian, Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem jacobian_comp {η φ : Coord n → Coord n} {p : Coord n} (hη : DifferentiableAt ℝ η (φ p))
    (hφ : DifferentiableAt ℝ φ p) :
    jacobian (fun q => η (φ q)) p = jacobian η (φ p) * jacobian φ p := by
  ext a i
  rw [Matrix.mul_apply]
  refine (coordPartial_comp (f := fun q => η q a) i (differentiableAt_pi.1 hη a) hφ).trans ?_
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The Lie derivative of the metric is a tensor: if `η ∘ φ = J ξ` near `p`, then `L_ξ(φ^* g) = Jᵀ (L_η g ∘ φ) J`. -/
theorem lieM_pullback {p : Coord n} (hφ : ContDiffAt ℝ 2 φ p) (hg : DiffM g (φ p))
    {ξ η : Coord n → Coord n} (hξ : DifferentiableAt ℝ ξ p) (hη : DifferentiableAt ℝ η (φ p))
    (e : (fun q => η (φ q)) =ᶠ[nhds p] fun q => jacobian φ q *ᵥ ξ q) :
    lieM (pullback φ g) ξ p = (jacobian φ p)ᵀ * lieM g η (φ p) * jacobian φ p := by
  have hJ : DiffM (jacobian φ) p := (smooth_jacobian (m := 1) hφ (by norm_num)).diffM le_rfl
  have e0 : η (φ p) = jacobian φ p *ᵥ ξ p := e.self_of_nhds
  have hD : jacobian η (φ p) * jacobian φ p =
      (∑ k, ξ p k • dM k (jacobian φ) p) + jacobian φ p * jacobian ξ p := by
    rw [← jacobian_comp hη (hφ.differentiableAt (by norm_num))]
    ext a j
    have : jacobian (fun q => η (φ q)) p a j =
        coordPartial j (fun q => ∑ k, jacobian φ q a k * ξ q k) p :=
      coordPartial_congr j (e.mono fun q hq => congrFun hq a)
    rw [this, coordPartial_sum Finset.univ (f := fun k q => jacobian φ q a k * ξ q k) j
      fun k _ => (hJ a k).mul (differentiableAt_pi.1 hξ k), Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coordPartial_mul j (hJ a k) (differentiableAt_pi.1 hξ k), Matrix.smul_apply, smul_eq_mul,
      dM_jacobian_comm hφ k j a, mul_comm (ξ p k)]
    rfl
  have hS : ∑ k, ξ p k • ∑ a, jacobian φ p a k • dM a g (φ p) = ∑ a, η (φ p) a • dM a g (φ p) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [e0, Matrix.mulVec, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  set J := jacobian φ p with hJd
  set W := ∑ k, ξ p k • dM k (jacobian φ) p with hW
  have h1 : ∑ k, ξ p k • dM k (pullback φ g) p =
      Wᵀ * g (φ p) * J + Jᵀ * (∑ a, η (φ p) a • dM a g (φ p)) * J + Jᵀ * g (φ p) * W := by
    rw [← hS, hW]
    simp only [dM_pullback hφ hg, ← hJd, smul_add, Finset.sum_add_distrib, Matrix.transpose_sum,
      Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  have hDt := congrArg Matrix.transpose hD
  simp only [Matrix.transpose_mul, Matrix.transpose_add] at hDt
  rw [lieM_eq, lieM_eq, h1, show pullback φ g p = Jᵀ * g (φ p) * J from rfl]
  calc _ = (Wᵀ + (jacobian ξ p)ᵀ * Jᵀ) * g (φ p) * J + Jᵀ * (∑ a, η (φ p) a • dM a g (φ p)) * J +
        Jᵀ * g (φ p) * (W + J * jacobian ξ p) := by noncomm_ring
    _ = _ := by rw [← hDt, ← hD]; noncomm_ring

end Change

end RH.GravityLaw.Covariance
