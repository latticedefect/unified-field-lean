import Vendor.Whole.Dec24.GravityLaw.Covariance.Calculus
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# The Christoffel symbols and the curvature under a change of coordinates

`Γ_i` denotes the matrix `(Γ_i)^k_j = Γ^k_{ij}`. The Christoffel symbols of a metric are the only symmetric symbols that
are compatible with it (`gammaM_unique`), so those of a pulled-back metric are read off from the ones of the metric:
`J Γ̃_i = A_i J + ∂_i J` with `A_i = ∑_a J^a_i Γ_a ∘ φ`. Differentiating this once and using that second derivatives of `J`
commute gives the tensor law of the Riemann tensor, and its contraction gives that of the Ricci tensor.

On the proof path: this is what makes the vacuum equations a statement about the metric and not about its coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Covariance

open scoped BigOperators Matrix ContDiff

variable {n : ℕ}

/-- `g` is a `C²` metric on `V`: symmetric, with nonzero determinant. -/
structure IsMetricOn (g : MetricField n) (V : Set (Coord n)) : Prop where
  smooth : ∀ p ∈ V, SmoothM 2 g p
  symm : ∀ p ∈ V, (g p).IsSymm
  nondeg : ∀ p ∈ V, (g p).det ≠ 0

/-- `φ` is a `C³` map from the open set `U` to the open set `V` whose Jacobian determinant has no zero on `U`. -/
structure IsLocalChange (φ : Coord n → Coord n) (U V : Set (Coord n)) : Prop where
  isOpen_source : IsOpen U
  isOpen_target : IsOpen V
  mapsTo : Set.MapsTo φ U V
  smooth : ∀ p ∈ U, ContDiffAt ℝ 3 φ p
  det_ne : ∀ p ∈ U, (jacobian φ p).det ≠ 0

/-- The matrix `(Γ_i)^k_j = Γ^k_{ij}`. -/
def gammaM (g : MetricField n) (i : Fin n) : MetricField n :=
  fun p => Matrix.of fun k j => christoffel g k i j p

/-- The symbols `½(∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})` as a matrix in `l, j`. -/
def lowerM (g : MetricField n) (i : Fin n) : MetricField n :=
  fun p => Matrix.of fun l j => (1 / 2 : ℝ) * (dM i g p j l + dM j g p i l - dM l g p i j)

/-- The matrix `(R_{ij})^l_k = R^l_{kij}`. -/
def riemM (g : MetricField n) (i j : Fin n) : MetricField n :=
  fun p => Matrix.of fun l k => riemann g l k i j p

/-- The Ricci tensor as a matrix. -/
def ricM (g : MetricField n) : MetricField n := fun p => Matrix.of fun k j => ricci g k j p

theorem gammaM_eq (g : MetricField n) (i : Fin n) (p : Coord n) :
    gammaM g i p = (g p)⁻¹ * lowerM g i p := by
  ext k j
  simp only [gammaM, christoffel, lowerM, dM, Matrix.of_apply, Matrix.mul_apply, inverseMetric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem mul_gammaM {g : MetricField n} {p : Coord n} (hd : (g p).det ≠ 0) (i : Fin n) :
    g p * gammaM g i p = lowerM g i p := by
  rw [gammaM_eq, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hd)]

theorem IsMetricOn.dM_symm {g : MetricField n} {V : Set (Coord n)} (hg : IsMetricOn g V) (hV : IsOpen V)
    {p : Coord n} (hp : p ∈ V) (i a b : Fin n) : dM i g p a b = dM i g p b a := by
  have : (fun q => (g q)ᵀ) =ᶠ[nhds p] g :=
    Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => hg.symm q hq
  have h := dM_congr i this
  rw [dM_transpose] at h
  exact (congrFun (congrFun h b) a)

/-- Metric compatibility: `∂_i g = g Γ_i + (g Γ_i)ᵀ`. -/
theorem dM_eq_gammaM {g : MetricField n} {p : Coord n} (hd : (g p).det ≠ 0)
    (hs : ∀ i a b, dM i g p a b = dM i g p b a) (i : Fin n) :
    dM i g p = g p * gammaM g i p + (g p * gammaM g i p)ᵀ := by
  rw [mul_gammaM hd]
  ext a b
  simp only [lowerM, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  linear_combination (1 / 2 : ℝ) * hs i a b

/-- `Γ^k_{ij} = Γ^k_{ji}`. -/
theorem gammaM_symm {g : MetricField n} {p : Coord n} (hs : ∀ i a b, dM i g p a b = dM i g p b a)
    (i j k : Fin n) : gammaM g i p k j = gammaM g j p k i := by
  rw [gammaM_eq, gammaM_eq]
  simp only [Matrix.mul_apply, lowerM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hs l i j]; ring

/-- The Christoffel symbols are the only symmetric symbols compatible with the metric. -/
theorem gammaM_unique {h : MetricField n} {p : Coord n} (hd : (h p).det ≠ 0)
    (K : Fin n → Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i, dM i h p = h p * K i + (h p * K i)ᵀ)
    (hsym : ∀ i j k, K i k j = K j k i) (i : Fin n) : K i = gammaM h i p := by
  have hT : ∀ i j l, (h p * K i) l j = (h p * K j) l i := fun i j l => by
    simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [hsym]
  have : h p * K i = lowerM h i p := by
    ext l j
    simp only [lowerM, Matrix.of_apply, hK, Matrix.add_apply, Matrix.transpose_apply]
    linear_combination (1 / 2 : ℝ) * (hT i j l - hT i l j - hT j l i)
  rw [gammaM_eq, ← this, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hd)]

/-- `A_i = ∑_a J^a_i Γ_a ∘ φ`, the Christoffel symbols of `g` along `φ`. -/
def connM (φ : Coord n → Coord n) (g : MetricField n) (i : Fin n) : MetricField n :=
  fun p => ∑ a, jacobian φ p a i • gammaM g a (φ p)

section Change

variable {φ : Coord n → Coord n} {U V : Set (Coord n)} {g : MetricField n}

theorem IsLocalChange.isUnit (hφ : IsLocalChange φ U V) {p : Coord n} (hp : p ∈ U) :
    IsUnit (jacobian φ p).det := isUnit_iff_ne_zero.2 (hφ.det_ne p hp)

theorem IsLocalChange.differentiableAt (hφ : IsLocalChange φ U V) {p : Coord n} (hp : p ∈ U) :
    DifferentiableAt ℝ φ p := (hφ.smooth p hp).differentiableAt (by norm_num)

theorem IsLocalChange.smooth_jac (hφ : IsLocalChange φ U V) {p : Coord n} (hp : p ∈ U) :
    SmoothM 2 (jacobian φ) p := smooth_jacobian (hφ.smooth p hp) (by norm_num)

/-- A pulled-back metric is a metric. -/
theorem IsMetricOn.pullback (hg : IsMetricOn g V) (hφ : IsLocalChange φ U V) :
    IsMetricOn (pullback φ g) U where
  smooth p hp := by
    have hJ := hφ.smooth_jac hp
    have hG : SmoothM 2 (fun q => g (φ q)) p := fun a b =>
      (hg.smooth _ (hφ.mapsTo hp) a b).comp p ((hφ.smooth p hp).of_le (by norm_num))
    exact (hJ.transpose.mul hG).mul hJ
  symm p hp := by
    have := hg.symm _ (hφ.mapsTo hp)
    unfold Matrix.IsSymm at this ⊢
    simp only [RH.GravityLaw.pullback, Matrix.transpose_mul, Matrix.transpose_transpose, this, Matrix.mul_assoc]
  nondeg p hp := by
    simp only [RH.GravityLaw.pullback, Matrix.det_mul, Matrix.det_transpose]
    have h1 := hφ.det_ne p hp
    have h2 := hg.nondeg _ (hφ.mapsTo hp)
    positivity

/-- The derivative of a pulled-back matrix field:
`∂_i(Jᵀ (g∘φ) J) = ∂_iJᵀ (g∘φ) J + Jᵀ (∑_a J^a_i ∂_a g ∘ φ) J + Jᵀ (g∘φ) ∂_iJ`. -/
theorem dM_pullback {p : Coord n} (hφ : ContDiffAt ℝ 2 φ p) (hg : DiffM g (φ p)) (i : Fin n) :
    dM i (pullback φ g) p = (dM i (jacobian φ) p)ᵀ * g (φ p) * jacobian φ p +
      (jacobian φ p)ᵀ * (∑ a, jacobian φ p a i • dM a g (φ p)) * jacobian φ p +
      (jacobian φ p)ᵀ * g (φ p) * dM i (jacobian φ) p := by
  have hφd : DifferentiableAt ℝ φ p := hφ.differentiableAt (by norm_num)
  have hJ : DiffM (jacobian φ) p := (smooth_jacobian (m := 1) hφ (by norm_num)).diffM le_rfl
  have hG : DiffM (fun q => g (φ q)) p := fun a b => (hg a b).comp p hφd
  have : pullback φ g = fun q => ((jacobian φ q)ᵀ * g (φ q)) * jacobian φ q := rfl
  rw [this, dM_mul (F := fun q => (jacobian φ q)ᵀ * g (φ q)) i (hJ.transpose.mul hG) hJ,
    dM_mul (F := fun q => (jacobian φ q)ᵀ) (G := fun q => g (φ q)) i hJ.transpose hG,
    dM_transpose, dM_comp i hg hφd]
  noncomm_ring

/-- **The transformation law of the Christoffel symbols**, as matrices: `J Γ̃_i = A_i J + ∂_i J`. -/
theorem jac_mul_gammaM (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U) (i : Fin n) :
    jacobian φ p * gammaM (pullback φ g) i p =
      connM φ g i p * jacobian φ p + dM i (jacobian φ) p := by
  have hq := hφ.mapsTo hp
  have hu := hφ.isUnit hp
  have h2 : ContDiffAt ℝ 2 φ p := (hφ.smooth p hp).of_le (by norm_num)
  have hs := fun i a b => hg.dM_symm hφ.isOpen_target hq i a b
  have hgs : (g (φ p))ᵀ = g (φ p) := hg.symm _ hq
  set J := jacobian φ p with hJ
  have key := gammaM_unique ((hg.pullback hφ).nondeg p hp)
    (fun i => J⁻¹ * (connM φ g i p * J + dM i (jacobian φ) p)) ?_ ?_ i
  · rw [← key, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  · intro i
    have e : pullback φ g p * (J⁻¹ * (connM φ g i p * J + dM i (jacobian φ) p)) =
        Jᵀ * g (φ p) * (connM φ g i p * J + dM i (jacobian φ) p) := by
      rw [show pullback φ g p = Jᵀ * g (φ p) * J from rfl, Matrix.mul_assoc _ J,
        Matrix.mul_nonsing_inv_cancel_left _ _ hu]
    have c : (∑ a, J a i • dM a g (φ p)) = g (φ p) * connM φ g i p + (connM φ g i p)ᵀ * g (φ p) := by
      simp only [connM, Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dM_eq_gammaM (hg.nondeg _ hq) hs a, Matrix.transpose_mul, hgs, smul_add, Matrix.mul_smul,
        Matrix.transpose_smul, Matrix.smul_mul]
    rw [e, dM_pullback h2 ((hg.smooth _ hq).diffM (by norm_num)) i, ← hJ, c]
    simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, hgs]
    noncomm_ring
  · intro i j k
    have t : ∀ c, (connM φ g i p * J + dM i (jacobian φ) p) c j =
        (connM φ g j p * J + dM j (jacobian φ) p) c i := by
      intro c
      rw [Matrix.add_apply, Matrix.add_apply, dM_jacobian_comm h2 i j c]
      congr 1
      simp only [connM, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [gammaM_symm hs b a c, hJ]; ring
    simp only [Matrix.mul_apply (M := J⁻¹), t]

theorem riemM_eq (g : MetricField n) (i j : Fin n) (p : Coord n) :
    riemM g i j p = dM i (gammaM g j) p - dM j (gammaM g i) p +
      (gammaM g i p * gammaM g j p - gammaM g j p * gammaM g i p) := by
  ext l k
  simp only [riemM, riemann, dM, gammaM, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The Christoffel symbols of a `C²` metric are `C¹`. -/
theorem IsMetricOn.smooth_gammaM (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ V) (i : Fin n) :
    SmoothM 1 (gammaM g i) p := by
  have h : gammaM g i = fun q => (g q)⁻¹ * lowerM g i q := funext fun q => gammaM_eq g i q
  have hs := hg.smooth p hp
  rw [h]
  refine ((hs.inv (hg.nondeg p hp)).of_le (by norm_num)).mul fun l j => ?_
  have d := fun a => hs.dM (m := 1) (by norm_num) a
  exact contDiffAt_const.mul (((d i j l).add (d j i l)).sub (d l i j))

theorem dM_connM (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U) (i j : Fin n) :
    dM j (connM φ g i) p = ∑ a, (dM j (jacobian φ) p a i • gammaM g a (φ p) +
      jacobian φ p a i • ∑ b, jacobian φ p b j • dM b (gammaM g a) (φ p)) := by
  have hφd := hφ.differentiableAt hp
  have hJ : DiffM (jacobian φ) p := (hφ.smooth_jac hp).diffM (by norm_num)
  have hΓ : ∀ a, DiffM (gammaM g a) (φ p) := fun a => (hg.smooth_gammaM (hφ.mapsTo hp) a).diffM le_rfl
  have hc : ∀ a b c, DifferentiableAt ℝ (fun q => gammaM g a (φ q) b c) p := fun a b c =>
    (hΓ a b c).comp p hφd
  ext b c
  have e : (fun q => connM φ g i q b c) = fun q => ∑ a, jacobian φ q a i * gammaM g a (φ q) b c := by
    funext q; simp [connM, Matrix.sum_apply]
  change coordPartial j (fun q => connM φ g i q b c) p = _
  rw [e, coordPartial_sum Finset.univ (f := fun a q => jacobian φ q a i * gammaM g a (φ q) b c) j
    fun a _ => (hJ a i).mul (hc a b c), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coordPartial_mul j (hJ a i) (hc a b c), ← dM_comp j (hΓ a) hφd]
  rfl

theorem connM_curv (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U) (i j : Fin n) :
    dM i (connM φ g j) p - dM j (connM φ g i) p +
      (connM φ g i p * connM φ g j p - connM φ g j p * connM φ g i p) =
    ∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) • riemM g a b (φ p) := by
  have h2 : ContDiffAt ℝ 2 φ p := (hφ.smooth p hp).of_le (by norm_num)
  have e1 : dM i (connM φ g j) p - dM j (connM φ g i) p =
      ∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) •
        (dM a (gammaM g b) (φ p) - dM b (gammaM g a) (φ p)) := by
    rw [dM_connM hφ hg hp, dM_connM hφ hg hp]
    simp only [Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun a b => (jacobian φ p a j * jacobian φ p b i) • dM b (gammaM g a) (φ p))]
    have : ∀ a, dM i (jacobian φ) p a j = dM j (jacobian φ) p a i := dM_jacobian_comm h2 i j
    simp only [this, add_sub_add_left_eq_sub]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  have e2 : ∀ i j, connM φ g i p * connM φ g j p = ∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) •
      (gammaM g a (φ p) * gammaM g b (φ p)) := fun i j => by
    simp only [connM, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  have e3 : connM φ g j p * connM φ g i p = ∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) •
      (gammaM g b (φ p) * gammaM g a (φ p)) := by
    rw [e2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (jacobian φ p b j)]
  rw [e1, e2 i j, e3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub, ← smul_add, riemM_eq]

/-- **The Riemann tensor is a tensor**, as matrices: `J R̃_{ij} = (∑ J^a_i J^b_j R_{ab} ∘ φ) J`. -/
theorem jac_mul_riemM (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U)
    (i j : Fin n) :
    jacobian φ p * riemM (pullback φ g) i j p =
      (∑ a, ∑ b, (jacobian φ p a i * jacobian φ p b j) • riemM g a b (φ p)) * jacobian φ p := by
  have hh := hg.pullback hφ
  have hJ : DiffM (jacobian φ) p := (hφ.smooth_jac hp).diffM (by norm_num)
  have hG : ∀ i, DiffM (gammaM (pullback φ g) i) p := fun i => (hh.smooth_gammaM hp i).diffM le_rfl
  have hA : ∀ i, DiffM (connM φ g i) p := by
    intro i b c
    have e : (fun q => connM φ g i q b c) = fun q => ∑ a, jacobian φ q a i * gammaM g a (φ q) b c := by
      funext q; simp [connM, Matrix.sum_apply]
    rw [e]
    exact DifferentiableAt.fun_sum fun a _ => (hJ a i).mul
      (((hg.smooth_gammaM (hφ.mapsTo hp) a).diffM le_rfl b c).comp p (hφ.differentiableAt hp))
  have law : ∀ i, ∀ q ∈ U, dM i (jacobian φ) q =
      jacobian φ q * gammaM (pullback φ g) i q - connM φ g i q * jacobian φ q := fun i q hq => by
    rw [jac_mul_gammaM hφ hg hq i]; abel
  have second : ∀ i j, dM j (dM i (jacobian φ)) p =
      dM j (jacobian φ) p * gammaM (pullback φ g) i p + jacobian φ p * dM j (gammaM (pullback φ g) i) p -
      (dM j (connM φ g i) p * jacobian φ p + connM φ g i p * dM j (jacobian φ) p) := fun i j => by
    rw [dM_congr j (Filter.eventually_of_mem (hφ.isOpen_source.mem_nhds hp) (law i)),
      dM_sub (F := fun q => jacobian φ q * gammaM (pullback φ g) i q)
        (G := fun q => connM φ g i q * jacobian φ q) j (hJ.mul (hG i)) ((hA i).mul hJ),
      dM_mul j hJ (hG i), dM_mul j (hA i) hJ]
  have comm := dM_dM_comm (hφ.smooth_jac hp) i j
  rw [second j i, second i j, law i p hp, law j p hp] at comm
  rw [← connM_curv hφ hg hp, riemM_eq]
  rw [← sub_eq_zero] at comm ⊢
  rw [← comm]
  noncomm_ring

/-- **The Ricci tensor is a tensor**, as matrices: `R̃ic = Jᵀ (Ric ∘ φ) J`. -/
theorem ricM_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) {p : Coord n} (hp : p ∈ U) :
    ricM (pullback φ g) p = (jacobian φ p)ᵀ * ricM g (φ p) * jacobian φ p := by
  have hu := hφ.isUnit hp
  set J := jacobian φ p with hJ
  have hR : ∀ i j, riemM (pullback φ g) i j p =
      ∑ a, ∑ b, (J a i * J b j) • (J⁻¹ * (riemM g a b (φ p) * J)) := fun i j => by
    have := congrArg (fun M => J⁻¹ * M) (jac_mul_riemM hφ hg hp i j)
    simp only [← hJ, Matrix.nonsing_inv_mul_cancel_left _ _ hu] at this
    rw [this]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  have hJJ : ∀ a c, ∑ l, J a l * J⁻¹ l c = if a = c then 1 else 0 := fun a c => by
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
  ext k j
  calc ricM (pullback φ g) p k j = ∑ l, riemM (pullback φ g) l j p l k := rfl
    _ = ∑ l, ∑ a, ∑ b, ∑ c, (J a l * J⁻¹ l c) * (J b j * (riemM g a b (φ p) * J) c k) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hR]
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply (M := J⁻¹), smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ a, ∑ b, ∑ c, (∑ l, J a l * J⁻¹ l c) * (J b j * (riemM g a b (φ p) * J) c k) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, J b j * (riemM g a b (φ p) * J) a k := by
        simp only [hJJ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ b, ∑ d, ∑ a, J b j * (riemann g a d a b (φ p) * J d k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        rfl
    _ = (Jᵀ * ricM g (φ p) * J) k j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ricM, Matrix.of_apply, ricci, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun a _ => by ring

end Change

end RH.GravityLaw.Covariance
