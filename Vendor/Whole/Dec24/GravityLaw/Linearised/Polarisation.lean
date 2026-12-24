import Vendor.Whole.Dec24.GravityLaw.Linearised.Frame
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The two polarisations and the helicity of the weak gravitational field and of the photon

For a null `k ≠ 0`, `Graviton k` is the space of symmetric amplitudes solving the linearised vacuum equations modulo pure
gauge amplitudes, and `Photon k` the space of amplitudes solving Maxwell's equations modulo gradients. Both have
dimension 2. The rotation by `z` about the direction of propagation acts on the first with eigenvalues `e^{∓2iz}` and on the
second with eigenvalues `e^{∓iz}`; the eigenvectors of the first are the squares of the eigenvectors of the second.

On the proof path: this is the statement that the weak field of the vacuum equations is massless of spin 2.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Matrix Calculus

/-! ## Linear algebra of a quotient with two coordinates -/

section Quotient

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If two functionals `f i` are dual to two elements `E j` of `P` and their common kernel in `P` is `G`, then the classes of
the `E j` are a basis of `P` modulo `G`. -/
theorem exists_quotient_basis (P G : Submodule ℂ V) (E : Fin 2 → V) (hE : ∀ i, E i ∈ P) (f : Fin 2 → V →ₗ[ℂ] ℂ)
    (hf : ∀ i j, f i (E j) = if i = j then 1 else 0) (hG : ∀ x ∈ P, x ∈ G ↔ ∀ i, f i x = 0) :
    ∃ b : Module.Basis (Fin 2) ℂ (P ⧸ G.submoduleOf P), ∀ i, b i = Submodule.Quotient.mk ⟨E i, hE i⟩ := by
  let Φ : P →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi fun i => (f i).comp P.subtype
  have hΦ : ∀ j, Φ ⟨E j, hE j⟩ = Pi.single j 1 := by
    intro j; funext i
    simp [Φ, hf, Pi.single_apply]
  have hker : G.submoduleOf P = LinearMap.ker Φ := by
    ext x
    rw [LinearMap.mem_ker]
    refine (hG x x.2).trans ?_
    exact ⟨fun h => funext fun i => h i, fun h i => congrFun h i⟩
  have hsurj : Function.Surjective Φ := by
    intro c
    refine ⟨∑ i, c i • ⟨E i, hE i⟩, ?_⟩
    rw [map_sum]
    simp only [map_smul, hΦ]
    funext i
    simp [Pi.single_apply]
  let e := (Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hsurj)
  have he : ∀ x : P, e (Submodule.Quotient.mk x) = Φ x := fun x => rfl
  refine ⟨Module.Basis.ofEquivFun e, fun i => e.injective ?_⟩
  rw [he, hΦ, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem trace_of_diagonal (b : Module.Basis (Fin 2) ℂ W) (T : W →ₗ[ℂ] W) (μ : Fin 2 → ℂ)
    (h : ∀ i, T (b i) = μ i • b i) : LinearMap.trace ℂ W T = μ 0 + μ 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply, h]

/-- On a space with a basis of two eigenvectors, a vector satisfies `T x = ν x` exactly when each nonzero coordinate has
eigenvalue `ν`. -/
theorem eigen_iff (b : Module.Basis (Fin 2) ℂ W) (T : W →ₗ[ℂ] W) (μ : Fin 2 → ℂ) (h : ∀ i, T (b i) = μ i • b i)
    (x : W) (ν : ℂ) : T x = ν • x ↔ ∀ i, b.repr x i * (μ i - ν) = 0 := by
  have hx : T x = ∑ i, (b.repr x i * μ i) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, smul_smul]
  have hy : ν • x = ∑ i, (b.repr x i * ν) • b i := by
    conv_lhs => rw [← b.sum_repr x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  constructor
  · intro e i
    have := congrArg (fun y => b.repr y i) (hx.symm.trans (e.trans hy))
    simp only [Module.Basis.repr_sum_self] at this
    rw [mul_sub, this, sub_self]
  · intro e
    rw [hx, hy]
    exact Finset.sum_congr rfl fun i _ => by rw [← sub_eq_zero, ← sub_smul, ← mul_sub, e i, zero_smul]

theorem hasEigenvalue_iff (b : Module.Basis (Fin 2) ℂ W) (T : W →ₗ[ℂ] W) (μ : Fin 2 → ℂ)
    (h : ∀ i, T (b i) = μ i • b i) (ν : ℂ) : Module.End.HasEigenvalue T ν ↔ ν = μ 0 ∨ ν = μ 1 := by
  constructor
  · intro hν
    obtain ⟨x, hx, hx0⟩ := hν.exists_hasEigenvector
    have he := (eigen_iff b T μ h x ν).1 (Module.End.mem_eigenspace_iff.1 hx)
    by_contra hc
    push Not at hc
    apply hx0
    have h0 : ∀ i, b.repr x i = 0 := by
      intro i
      have h1 : μ i - ν ≠ 0 := by
        fin_cases i
        · exact sub_ne_zero.2 (Ne.symm hc.1)
        · exact sub_ne_zero.2 (Ne.symm hc.2)
      exact (mul_eq_zero.1 (he i)).resolve_right h1
    rw [← b.sum_repr x]; simp [h0]
  · rintro (rfl | rfl)
    · exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (h 0), b.ne_zero 0⟩
    · exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (h 1), b.ne_zero 1⟩

end Quotient

/-! ## The spaces -/

/-- Amplitudes `A` of plane waves solving the linearised vacuum equations. -/
def polarisations (k : Fin 4 → ℂ) : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | A.IsSymm ∧ symbol k A = 0}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨hA.add hB, ?_⟩
    have : symbol k (A + B) = symbol k A + symbol k B := by
      simp only [symbol, Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.trace_add, add_smul]; abel
    rw [this, hA', hB', add_zero]
  zero_mem' := ⟨Matrix.isSymm_zero, by simp [symbol]⟩
  smul_mem' := by
    rintro c A ⟨hA, hA'⟩
    refine ⟨hA.smul c, ?_⟩
    have : symbol k (c • A) = c • symbol k A := by
      simp only [symbol, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_sub, smul_add, smul_eq_mul,
        mul_smul, smul_comm (sq k) c]
    rw [this, hA', smul_zero]

/-- Amplitudes `k ⊗ ξ + ξ ⊗ k` of pure gauge plane waves. -/
def gaugeTensors (k : Fin 4 → ℂ) : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | ∃ ξ, A = pureGauge k ξ}
  add_mem' := by
    rintro _ _ ⟨ξ, rfl⟩ ⟨ζ, rfl⟩
    exact ⟨ξ + ζ, by ext a b; simp [pureGauge_apply]; ring⟩
  zero_mem' := ⟨0, by ext a b; simp [pureGauge_apply]⟩
  smul_mem' := by
    rintro c _ ⟨ξ, rfl⟩
    exact ⟨c • ξ, by ext a b; simp [pureGauge_apply]; ring⟩

/-- The amplitudes solving the linearised vacuum equations, modulo pure gauge. -/
abbrev Graviton (k : Fin 4 → ℂ) := polarisations k ⧸ (gaugeTensors k).submoduleOf (polarisations k)

/-- The space `polarisations k` is the solution space of the first-order Ricci equation among plane waves. -/
theorem mem_polarisations_iff (k : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ polarisations (toC k) ↔ A.IsSymm ∧ ∀ x l j, linRicci (eta 4) (planeWave k A) l j x = 0 :=
  ⟨fun h => ⟨h.1, (planeWave_vacuum_iff k h.1).2 h.2⟩, fun h => ⟨h.1, (planeWave_vacuum_iff k h.1).1 h.2⟩⟩

/-- The space `gaugeTensors k` is the space of plane waves that are coordinate changes of flat space to first order. -/
theorem mem_gaugeTensors_iff {k : Fin 4 → ℝ} (hk : k ≠ 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ gaugeTensors (toC k) ↔
      ∃ ξ : Coord 4 → Coord 4, (∀ a, ContDiff ℝ 4 fun q => ξ q a) ∧ planeWave k A = symGrad ξ :=
  (planeWave_gauge_iff hk A).symm

theorem gaugeTensors_le (k : Fin 4 → ℂ) : gaugeTensors k ≤ polarisations k := by
  rintro _ ⟨ξ, rfl⟩
  exact ⟨by ext a b; simp [pureGauge_apply]; ring, symbol_pureGauge k ξ⟩

/-- Maxwell's operator on a covector field: `∂^c (∂_c a_b − ∂_b a_c)`. -/
def maxwell (a : Coord 4 → Coord 4) (b : Fin 4) (p : Coord 4) : ℝ :=
  ∑ c, ∑ d, inverseMetric (minkowski 4) p c d *
    (coordPartial c (coordPartial d fun q => a q b) p - coordPartial c (coordPartial b fun q => a q d) p)

/-- Amplitudes `a` of plane waves solving Maxwell's equations: `k² a = (k·a) k`. -/
def photonPolarisations (k : Fin 4 → ℂ) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {a | sq k • a = (k ⬝ᵥ (etaC *ᵥ a)) • k}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb, Matrix.mulVec_add, dotProduct_add, add_smul]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_comm, ha, Matrix.mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul]

/-- The plane wave `Re(a_b e^{i k·x})` solves Maxwell's equations exactly when `a` lies in `photonPolarisations k`. -/
theorem mem_photonPolarisations_iff {k : Fin 4 → ℝ} (hk : k ≠ 0) (a : Fin 4 → ℂ) :
    a ∈ photonPolarisations (toC k) ↔ ∀ x b, maxwell (fun x b => wave k (a b) x) b x = 0 := by
  have key : ∀ x b, maxwell (fun x b => wave k (a b) x) b x =
      wave k ((toC k ⬝ᵥ (etaC *ᵥ a)) * toC k b - sq (toC k) * a b) x := by
    intro x b
    have hc : ∀ i j b, coordPartial i (coordPartial j fun q => wave k (a b) q) x = wave k (-(k i * k j * a b)) x :=
      fun i j b => coordPartial_two_wave k (a b) i j x
    simp only [maxwell, hc, inverseMetric, minkowski_eq, eta_inv, ← wave_sub, ← wave_real_mul, ← wave_sum]
    congr 1
    simp [eta, Matrix.diagonal_apply, Fin.sum_univ_four, sq_eq, etaC, dotProduct, Matrix.mulVec_diagonal, toC]
    ring
  simp only [key]
  constructor
  · intro h x b
    have := congrFun h b
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, sub_self]; simp [wave]
  · intro h
    funext b
    have := (wave_eq_zero_iff hk _).1 fun x => h x b
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (sub_eq_zero.1 this).symm

/-- The amplitudes solving Maxwell's equations, modulo gradients `λ k`. -/
abbrev Photon (k : Fin 4 → ℂ) := photonPolarisations k ⧸ (ℂ ∙ k).submoduleOf (photonPolarisations k)

/-! ## The rotation about the direction of propagation -/

section Rotation

variable {k : Fin 4 → ℝ}

theorem isFrame_rotation (hk : IsNull k) (z : ℂ) : IsFrame (rotation (direction k) z) := by
  obtain ⟨F, hF, -, hR⟩ := exists_frame hk
  rw [hR]; exact (hF.mul (isFrame_rotZ z)).mul hF.transpose

/-- The rotation about the direction of propagation fixes `k`. -/
theorem rotation_mulVec_self (hk : IsNull k) (z : ℂ) : rotation (direction k) z *ᵥ toC k = toC k := by
  obtain ⟨F, hF, hFk, hR⟩ := exists_frame hk
  have h1 : rotZ z *ᵥ ![(k 0 : ℂ), 0, 0, -(k 0 : ℂ)] = ![(k 0 : ℂ), 0, 0, -(k 0 : ℂ)] := by
    funext i; fin_cases i <;> simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hR, hFk, Matrix.mulVec_mulVec, Matrix.mul_assoc, hF.left, Matrix.mul_one, ← Matrix.mulVec_mulVec, h1]

/-- The action `A ↦ Λ A Λᵀ` of a matrix on tensors. -/
def conj (Λ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun A := Λ * A * Λᵀ
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

theorem conj_vecMulVec (Λ : Matrix (Fin 4) (Fin 4) ℂ) (a b : Fin 4 → ℂ) :
    conj Λ (vecMulVec a b) = vecMulVec (Λ *ᵥ a) (Λ *ᵥ b) := by
  change Λ * vecMulVec a b * Λᵀ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem conj_mem_polarisations (hk : IsNull k) (z : ℂ) :
    ∀ A ∈ polarisations (toC k), conj (rotation (direction k) z) A ∈ polarisations (toC k) := by
  rintro A ⟨hA, hA'⟩
  have h := symbol_conj (isFrame_rotation hk z).transpose (toC k) A
  rw [transpose_transpose, rotation_mulVec_self hk, hA', Matrix.mul_zero, Matrix.zero_mul] at h
  refine ⟨?_, h⟩
  change (_ * A * _)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, ← Matrix.mul_assoc]; rfl

theorem conj_mem_gauge (hk : IsNull k) (z : ℂ) :
    ∀ A ∈ gaugeTensors (toC k), conj (rotation (direction k) z) A ∈ gaugeTensors (toC k) := by
  rintro _ ⟨ξ, rfl⟩
  exact ⟨rotation (direction k) z *ᵥ ξ, by
    rw [pureGauge, map_add, conj_vecMulVec, conj_vecMulVec, rotation_mulVec_self hk]; rfl⟩

/-- The rotation by `z` about the direction of propagation, acting on the gravitational polarisations modulo gauge. -/
def gravitonRotation (hk : IsNull k) (z : ℂ) : Graviton (toC k) →ₗ[ℂ] Graviton (toC k) :=
  Submodule.mapQ _ _ ((conj (rotation (direction k) z)).restrict (conj_mem_polarisations hk z))
    fun A hA => conj_mem_gauge hk z A hA

theorem rotation_mem_photon (hk : IsNull k) (z : ℂ) : ∀ a ∈ photonPolarisations (toC k),
    (Matrix.mulVecLin (rotation (direction k) z)) a ∈ photonPolarisations (toC k) := by
  intro a ha
  have hR := isFrame_rotation hk z
  have hf := rotation_mulVec_self hk z
  change sq (toC k) • (rotation (direction k) z *ᵥ a) = _
  change sq (toC k) • a = _ at ha
  have h1 : toC k ⬝ᵥ (etaC *ᵥ (rotation (direction k) z *ᵥ a)) = toC k ⬝ᵥ (etaC *ᵥ a) := by
    conv_lhs => rw [← hf]
    rw [Matrix.mulVec_mulVec, ← hR.comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      hR.left, Matrix.vecMul_one]
  rw [Matrix.mulVecLin_apply, h1, ← Matrix.mulVec_smul, ha, Matrix.mulVec_smul, hf]

theorem rotation_mem_span (hk : IsNull k) (z : ℂ) : ∀ a ∈ (ℂ ∙ toC k),
    (Matrix.mulVecLin (rotation (direction k) z)) a ∈ (ℂ ∙ toC k) := by
  intro a ha
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [map_smul, Matrix.mulVecLin_apply, rotation_mulVec_self hk]
  exact ha

/-- The rotation by `z` about the direction of propagation, acting on the photon's polarisations modulo gauge. -/
def photonRotation (hk : IsNull k) (z : ℂ) : Photon (toC k) →ₗ[ℂ] Photon (toC k) :=
  Submodule.mapQ _ _ ((Matrix.mulVecLin (rotation (direction k) z)).restrict (rotation_mem_photon hk z))
    fun a ha => rotation_mem_span hk z a ha

end Rotation

end RH.GravityLaw.Linearised
