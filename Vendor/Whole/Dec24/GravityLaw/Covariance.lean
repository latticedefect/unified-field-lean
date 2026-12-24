import Vendor.Whole.Dec24.GravityLaw.Covariance.Fields
import Mathlib.Tactic.FinCases

/-!
# The equations do not depend on the coordinates

For a `C³` change of coordinates `φ : U → V` and a `C²` metric `g` on `V` (symmetric, nonzero determinant): the Riemann,
Ricci and Einstein tensors of `φ^* g` are the transforms of those of `g` by the Jacobian, the scalar curvature is the same
function, and the vacuum equations, the Einstein condition and Einstein's equations with source hold for `φ^* g` on `U`
exactly when they hold for `g` on `φ(U)`. The wave operator, geodesics, Killing fields, the signature and the quadratic
form are carried along in the same way.

On the proof path: a hole's metric is checked against the field equations in the chart where the computation is shortest,
and these theorems carry the result to its other charts.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Covariance

open scoped BigOperators Matrix ContDiff

variable {n : ℕ}

/-- `φ` is a `C³` map from the open set `U` onto the open set `V` with `C³` inverse `ψ`. -/
structure CoordChange (φ ψ : Coord n → Coord n) (U V : Set (Coord n)) : Prop where
  isOpen_source : IsOpen U
  isOpen_target : IsOpen V
  mapsTo : Set.MapsTo φ U V
  mapsTo_inv : Set.MapsTo ψ V U
  left_inv : Set.LeftInvOn ψ φ U
  right_inv : Set.RightInvOn ψ φ V
  contDiffOn : ContDiffOn ℝ 3 φ U
  contDiffOn_inv : ContDiffOn ℝ 3 ψ V

variable {φ ψ : Coord n → Coord n} {U V : Set (Coord n)} {g : MetricField n}

theorem jacobian_id (p : Coord n) : jacobian (fun q : Coord n => q) p = 1 := by
  ext a i
  have h : fderiv ℝ (fun q : Coord n => q a) p = ContinuousLinearMap.proj a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).fderiv
  simp only [jacobian, coordPartial, Matrix.of_apply, h, ContinuousLinearMap.proj_apply, Matrix.one_apply,
    Pi.single_apply]

theorem CoordChange.symm (h : CoordChange φ ψ U V) : CoordChange ψ φ V U :=
  ⟨h.isOpen_target, h.isOpen_source, h.mapsTo_inv, h.mapsTo, h.right_inv, h.left_inv, h.contDiffOn_inv, h.contDiffOn⟩

theorem CoordChange.image_eq (h : CoordChange φ ψ U V) : φ '' U = V :=
  Set.Subset.antisymm (Set.image_subset_iff.2 h.mapsTo) fun q hq => ⟨ψ q, h.mapsTo_inv hq, h.right_inv hq⟩

theorem CoordChange.contDiffAt (h : CoordChange φ ψ U V) {p : Coord n} (hp : p ∈ U) : ContDiffAt ℝ 3 φ p :=
  h.contDiffOn.contDiffAt (h.isOpen_source.mem_nhds hp)

/-- The Jacobians of a change of coordinates and of its inverse are inverse matrices. -/
theorem CoordChange.jacobian_mul (h : CoordChange φ ψ U V) {p : Coord n} (hp : p ∈ U) :
    jacobian ψ (φ p) * jacobian φ p = 1 := by
  rw [← jacobian_comp ((h.symm.contDiffAt (h.mapsTo hp)).differentiableAt (by norm_num))
    ((h.contDiffAt hp).differentiableAt (by norm_num)), ← jacobian_id p]
  ext a i
  exact coordPartial_congr i (Filter.eventually_of_mem (h.isOpen_source.mem_nhds hp)
    fun q hq => congrFun (h.left_inv hq) a)

/-- A `C³` map with a `C³` inverse has nonzero Jacobian determinant. -/
theorem CoordChange.isLocalChange (h : CoordChange φ ψ U V) : IsLocalChange φ U V where
  isOpen_source := h.isOpen_source
  isOpen_target := h.isOpen_target
  mapsTo := h.mapsTo
  smooth _ hp := h.contDiffAt hp
  det_ne p hp h0 := by
    have := congrArg Matrix.det (h.jacobian_mul hp)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this

/-! ### Curvature -/

/-- The transformation law of the Christoffel symbols, solved for the new symbols:
`Γ̃^k_{ij} = ∑_c (J⁻¹)^k_c (∑_{a,b} J^a_i J^b_j Γ^c_{ab}(φ p) + ∂_i ∂_j φ^c)`. -/
theorem christoffel_pullback_eq (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    (k i j : Fin n) :
    christoffel (pullback φ g) k i j p = ∑ c, (jacobian φ p)⁻¹ k c *
      ((∑ a, ∑ b, jacobian φ p a i * jacobian φ p b j * christoffel g c a b (φ p)) +
        coordPartial i (coordPartial j (fun q => φ q c)) p) := by
  have h : (jacobian φ p)⁻¹ *ᵥ (jacobian φ p *ᵥ fun k => christoffel (pullback φ g) k i j p) =
      fun k => christoffel (pullback φ g) k i j p := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hφ.isUnit hp), Matrix.one_mulVec]
  rw [← congrFun h k]
  simp only [← christoffel_pullback hφ hg hp]
  rfl

/-- **The Riemann tensor is a tensor**:
`∑_l J^c_l R̃^l_{kij} = ∑_{a,b,d} J^a_i J^b_j J^d_k R^c_{dab}(φ p)`. -/
theorem riemann_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    (c k i j : Fin n) :
    ∑ l, jacobian φ p c l * riemann (pullback φ g) l k i j p =
      ∑ a, ∑ b, ∑ d, jacobian φ p a i * jacobian φ p b j * jacobian φ p d k * riemann g c d a b (φ p) := by
  have h := congrFun (congrFun (jac_mul_riemM hφ hg hp i j) c) k
  rw [Matrix.mul_apply] at h
  refine h.trans ?_
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by
    simp only [riemM, Matrix.of_apply]; ring

/-- `(Jᵀ X J)_{kj} = ∑_{a,b} J^a_k J^b_j X_{ab}`. -/
theorem congr_apply (J X : Matrix (Fin n) (Fin n) ℝ) (k j : Fin n) :
    (Jᵀ * X * J) k j = ∑ a, ∑ b, J a k * J b j * X a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The Ricci tensor is a tensor**: `R̃_{kj}(p) = ∑_{a,b} J^a_k J^b_j R_{ab}(φ p)`. -/
theorem ricci_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    (k j : Fin n) :
    ricci (pullback φ g) k j p =
      ∑ a, ∑ b, jacobian φ p a k * jacobian φ p b j * ricci g a b (φ p) := by
  have h := congrFun (congrFun (ricM_pullback hφ hg hp) k) j
  rw [congr_apply] at h
  exact h

/-- **The scalar curvature is a scalar.** -/
theorem scalarCurvature_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U) :
    scalarCurvature (pullback φ g) p = scalarCurvature g (φ p) := by
  simp only [scalarCurvature, ricci_pullback hφ hg hp]
  exact contract_congr (E := ℝ) (g (φ p)) (hφ.isUnit hp) fun a b => ricci g a b (φ p)

/-- The Einstein tensor as a matrix. -/
def einM (g : MetricField n) : MetricField n := fun p => Matrix.of fun k j => einsteinTensor g k j p

theorem einM_eq (g : MetricField n) (p : Coord n) :
    einM g p = ricM g p - ((1 / 2 : ℝ) * scalarCurvature g p) • g p := rfl

theorem einM_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U) :
    einM (pullback φ g) p = (jacobian φ p)ᵀ * einM g (φ p) * jacobian φ p := by
  rw [einM_eq, einM_eq, ricM_pullback hφ hg hp, scalarCurvature_pullback hφ hg hp, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- **The Einstein tensor is a tensor**: `G̃_{kj}(p) = ∑_{a,b} J^a_k J^b_j G_{ab}(φ p)`. -/
theorem einsteinTensor_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    (k j : Fin n) :
    einsteinTensor (pullback φ g) k j p =
      ∑ a, ∑ b, jacobian φ p a k * jacobian φ p b j * einsteinTensor g a b (φ p) := by
  have h := congrFun (congrFun (einM_pullback hφ hg hp) k) j
  rw [congr_apply] at h
  exact h

/-! ### The field equations -/

/-- **The vacuum equations do not depend on the coordinates.** -/
theorem isVacuum_pullback_iff (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) :
    IsVacuum (pullback φ g) U ↔ IsVacuum g (φ '' U) := by
  have e : ∀ (h : MetricField n) q, (∀ k j, ricci h k j q = 0) ↔ ricM h q = 0 := fun h q =>
    ⟨fun H => Matrix.ext H, fun H k j => congrFun (congrFun H k) j⟩
  unfold IsVacuum
  rw [Set.forall_mem_image]
  refine forall₂_congr fun p hp => ?_
  rw [e, e, ricM_pullback hφ hg hp, congr_eq_zero (hφ.isUnit hp)]

/-- **The Einstein condition `Ric = c g` does not depend on the coordinates.** -/
theorem isEinstein_pullback_iff (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) (c : ℝ) :
    IsEinstein (pullback φ g) c U ↔ IsEinstein g c (φ '' U) := by
  have e : ∀ (h : MetricField n) q, (∀ k j, ricci h k j q = c * h q k j) ↔ ricM h q = c • h q := fun h q =>
    ⟨fun H => Matrix.ext H, fun H k j => congrFun (congrFun H k) j⟩
  unfold IsEinstein
  rw [Set.forall_mem_image]
  refine forall₂_congr fun p hp => ?_
  rw [e, e, ricM_pullback hφ hg hp, ← congr_inj (hφ.isUnit hp) (X := ricM g (φ p)), Matrix.mul_smul,
    Matrix.smul_mul]
  rfl

/-- **Einstein's equations with source do not depend on the coordinates**: `φ^* g` solves them on `U` with source
`φ^* T` exactly when `g` solves them on `φ(U)` with source `T`. -/
theorem einsteinEquation_pullback_iff (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) (Λ κ : ℝ)
    (T : Coord n → Matrix (Fin n) (Fin n) ℝ) :
    EinsteinEquation (pullback φ g) Λ κ (pullback φ T) U ↔ EinsteinEquation g Λ κ T (φ '' U) := by
  have e : ∀ (h S : MetricField n) q, (∀ k j, einsteinTensor h k j q + Λ * h q k j = κ * S q k j) ↔
      einM h q + Λ • h q = κ • S q := fun h S q =>
    ⟨fun H => Matrix.ext H, fun H k j => congrFun (congrFun H k) j⟩
  unfold EinsteinEquation
  rw [Set.forall_mem_image]
  refine forall₂_congr fun p hp => ?_
  rw [e, e, einM_pullback hφ hg hp, ← congr_inj (hφ.isUnit hp) (X := einM g (φ p) + Λ • g (φ p)), Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-! ### Waves, geodesics, Killing fields, signature -/

/-- **The wave operator does not depend on the coordinates**, on real functions. -/
theorem waveOp_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    {f : Coord n → ℝ} (hf : ContDiffAt ℝ 2 f (φ p)) :
    waveOp (pullback φ g) (f ∘ φ) p = waveOp g f (φ p) := by
  rw [waveOp_eq, waveOp_eq]; exact wave_pullback hφ hg hp hf

/-- **The wave operator does not depend on the coordinates**, on complex functions. -/
theorem waveOpC_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    {f : Coord n → ℂ} (hf : ContDiffAt ℝ 2 f (φ p)) :
    waveOpC (pullback φ g) (f ∘ φ) p = waveOpC g f (φ p) := by
  rw [waveOpC_eq, waveOpC_eq]; exact wave_pullback hφ hg hp hf

/-- **Geodesics are carried to geodesics**: for a `C²` curve in `U`. -/
theorem isGeodesic_comp_iff (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {γ : ℝ → Coord n}
    (hγ : ContDiff ℝ 2 γ) (hU : ∀ t, γ t ∈ U) :
    IsGeodesic g (φ ∘ γ) ↔ IsGeodesic (pullback φ g) γ := by
  have e : ∀ (h : MetricField n) c, IsGeodesic h c ↔ ∀ t, geodesicResidual h c t = 0 := fun h c =>
    forall_congr' fun t => ⟨fun H => funext H, fun H k => congrFun H k⟩
  rw [e, e]
  refine forall_congr' fun t => ?_
  rw [show φ ∘ γ = fun u => φ (γ u) from rfl, geodesicResidual_pullback hφ hg hγ.contDiffAt (hU t)]
  refine ⟨fun H => ?_, fun H => by rw [H, Matrix.mulVec_zero]⟩
  have := congrArg (fun v => (jacobian φ (γ t))⁻¹ *ᵥ v) H
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hφ.isUnit (hU t)), Matrix.one_mulVec,
    Matrix.mulVec_zero] using this

/-- The push-forward of a vector field: `(φ_* ξ)(q) = J(ψ q) ξ(ψ q)` with `ψ` the inverse of `φ`. -/
def pushforward (φ ψ : Coord n → Coord n) (ξ : Coord n → Coord n) : Coord n → Coord n :=
  fun q => jacobian φ (ψ q) *ᵥ ξ (ψ q)

/-- The Lie derivative of the metric along a pushed-forward field. -/
theorem lieMetric_pullback (h : CoordChange φ ψ U V) (hg : IsMetricOn g V) {ξ : Coord n → Coord n} {p : Coord n}
    (hp : p ∈ U) (hξ : DifferentiableAt ℝ ξ p) (i j : Fin n) :
    lieMetric (pullback φ g) ξ i j p =
      ∑ a, ∑ b, jacobian φ p a i * jacobian φ p b j * lieMetric g (pushforward φ ψ ξ) a b (φ p) := by
  have hq := h.mapsTo hp
  have hψp : ψ (φ p) = p := h.left_inv hp
  have hψ : DifferentiableAt ℝ ψ (φ p) := (h.symm.contDiffAt hq).differentiableAt (by norm_num)
  have hJ : DiffM (jacobian φ) p := (h.isLocalChange.smooth_jac hp).diffM (by norm_num)
  have hη : DifferentiableAt ℝ (pushforward φ ψ ξ) (φ p) := by
    refine differentiableAt_pi.2 fun a => ?_
    have h1 : DifferentiableAt ℝ (fun x => ∑ k, jacobian φ x a k * ξ x k) (ψ (φ p)) := by
      rw [hψp]
      exact DifferentiableAt.fun_sum fun k _ => (hJ a k).mul (differentiableAt_pi.1 hξ k)
    exact h1.comp (φ p) hψ
  have key := lieM_pullback ((h.contDiffAt hp).of_le (by norm_num)) ((hg.smooth _ hq).diffM (by norm_num)) hξ hη
    (Filter.eventually_of_mem (h.isOpen_source.mem_nhds hp) fun q hqU => by
      simp only [pushforward, h.left_inv hqU])
  have := congrFun (congrFun key i) j
  rw [congr_apply] at this
  exact this

/-- **Killing fields push forward to Killing fields**, and only they do. -/
theorem isKilling_pushforward_iff (h : CoordChange φ ψ U V) (hg : IsMetricOn g V) {ξ : Coord n → Coord n}
    (hξ : ∀ p ∈ U, DifferentiableAt ℝ ξ p) :
    IsKilling g (pushforward φ ψ ξ) (φ '' U) ↔ IsKilling (pullback φ g) ξ U := by
  have e : ∀ (m : MetricField n) η q, (∀ i j, lieMetric m η i j q = 0) ↔ lieM m η q = 0 := fun m η q =>
    ⟨fun H => Matrix.ext H, fun H k j => congrFun (congrFun H k) j⟩
  unfold IsKilling
  rw [Set.forall_mem_image]
  refine forall₂_congr fun p hp => ?_
  have key : lieM (pullback φ g) ξ p = (jacobian φ p)ᵀ * lieM g (pushforward φ ψ ξ) (φ p) * jacobian φ p := by
    ext i j
    rw [congr_apply]
    exact lieMetric_pullback h hg hp (hξ p hp) i j
  rw [e, e, key, congr_eq_zero (h.isLocalChange.isUnit hp)]

/-- **The Lorentzian signature is preserved.** -/
theorem isLorentzianAt_pullback_iff (hφ : IsLocalChange φ U V) {p : Coord n} (hp : p ∈ U) :
    IsLorentzianAt (pullback φ g) p ↔ IsLorentzianAt g (φ p) := isLorentzianAt_pullback (hφ.isUnit hp)

/-! ### The whole statement for a diffeomorphism -/

/-- **The equations do not depend on the coordinates.** For `φ : U → V` of class `C³` with `C³` inverse and `g` a `C²`
metric on `V`: the pulled-back metric is a metric on `U`, and it solves the vacuum equations, `Ric = c g`, or Einstein's
equations with the pulled-back source on `U` exactly when `g` solves the same equations on `V`. -/
theorem equations_coordinate_free (h : CoordChange φ ψ U V) (hg : IsMetricOn g V) :
    IsMetricOn (pullback φ g) U ∧
    (IsVacuum (pullback φ g) U ↔ IsVacuum g V) ∧
    (∀ c, IsEinstein (pullback φ g) c U ↔ IsEinstein g c V) ∧
    (∀ Λ κ T, EinsteinEquation (pullback φ g) Λ κ (pullback φ T) U ↔ EinsteinEquation g Λ κ T V) := by
  have hφ := h.isLocalChange
  refine ⟨hg.pullback hφ, ?_, fun c => ?_, fun Λ κ T => ?_⟩
  · rw [isVacuum_pullback_iff hφ hg, h.image_eq]
  · rw [isEinstein_pullback_iff hφ hg, h.image_eq]
  · rw [einsteinEquation_pullback_iff hφ hg, h.image_eq]

/-! ### The hypotheses are met: flat space in curved coordinates -/

/-- A metric with constant components has zero Ricci tensor. -/
theorem isVacuum_const (G : Matrix (Fin n) (Fin n) ℝ) (V : Set (Coord n)) : IsVacuum (fun _ => G) V := by
  have hc : ∀ (i : Fin n) (c : ℝ) (p : Coord n), coordPartial i (fun _ : Coord n => c) p = 0 := fun i c p => by
    simp [coordPartial]
  have hΓ : ∀ k i j : Fin n, christoffel (fun _ => G) k i j = fun _ => 0 := fun k i j => by
    funext p; simp [christoffel, hc]
  intro p _ k j
  simp [ricci, riemann, hΓ, hc]

theorem isMetricOn_const {G : Matrix (Fin n) (Fin n) ℝ} (hs : G.IsSymm) (hd : G.det ≠ 0) (V : Set (Coord n)) :
    IsMetricOn (fun _ => G) V :=
  ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ => hs, fun _ _ => hd⟩

/-- Flat space in any coordinates solves the vacuum equations. -/
theorem isVacuum_pullback_const (hφ : IsLocalChange φ U V) {G : Matrix (Fin n) (Fin n) ℝ} (hs : G.IsSymm)
    (hd : G.det ≠ 0) : IsVacuum (pullback φ fun _ => G) U :=
  (isVacuum_pullback_iff hφ (isMetricOn_const hs hd V)).2 (isVacuum_const G _)

/-- The shear `(t, x) ↦ (t, x + s t²)`: uniformly accelerated coordinates on the plane. -/
def shear (s : ℝ) (p : Coord 2) : Coord 2 := ![p 0, p 1 + s * p 0 ^ 2]

/-- The shear is a change of coordinates of the whole plane that is not linear. -/
theorem shear_coordChange (s : ℝ) : CoordChange (shear s) (shear (-s)) Set.univ Set.univ := by
  have hc : ∀ s, ContDiff ℝ 3 (shear s) := fun s => by
    refine contDiff_pi.2 fun a => ?_
    fin_cases a
    · exact contDiff_apply ℝ ℝ (0 : Fin 2)
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).add (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2))
  refine ⟨isOpen_univ, isOpen_univ, fun _ _ => trivial, fun _ _ => trivial, fun p _ => ?_, fun p _ => ?_,
    (hc s).contDiffOn, (hc (-s)).contDiffOn⟩ <;>
  · ext a; fin_cases a <;> simp [shear]

/-- In the sheared coordinates the time-time component of the Minkowski metric is `−1 + 4 s² t²`. -/
theorem shear_minkowski_00 (s : ℝ) (p : Coord 2) :
    pullback (shear s) (fun _ => !![-1, 0; 0, 1]) p 0 0 = -1 + 4 * s ^ 2 * p 0 ^ 2 := by
  have h0 : HasFDerivAt (fun q : Coord 2 => q 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Coord 2 => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have j0 : jacobian (shear s) p 0 0 = 1 := by
    change fderiv ℝ (fun q : Coord 2 => q 0) p (Pi.single 0 1) = 1
    rw [h0.fderiv]; simp
  have j1 : jacobian (shear s) p 1 0 = 2 * s * p 0 := by
    change fderiv ℝ (fun q : Coord 2 => q 1 + s * q 0 ^ 2) p (Pi.single 0 1) = _
    have h2 : HasFDerivAt (fun q : Coord 2 => q 1 + s * q 0 ^ 2) _ p := h1.add ((h0.pow 2).const_mul s)
    rw [h2.fderiv]
    simp; ring
  refine (congr_apply (jacobian (shear s) p) !![-1, 0; 0, 1] 0 0).trans ?_
  simp [Fin.sum_univ_two, j0, j1]; ring

/-- The Minkowski plane in the sheared coordinates solves the vacuum equations everywhere, though its components are not
constant for `s ≠ 0`. -/
theorem shear_minkowski_isVacuum (s : ℝ) :
    IsVacuum (pullback (shear s) fun _ => !![-1, 0; 0, 1]) Set.univ :=
  isVacuum_pullback_const (shear_coordChange s).isLocalChange
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (by simp [Matrix.det_fin_two])

end RH.GravityLaw.Covariance
