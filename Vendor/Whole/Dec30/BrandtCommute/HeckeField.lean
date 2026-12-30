import Vendor.Whole.Dec30.BrandtCommute.CommonEigenform

/-!
# The Hecke field at every level: one eigenform's eigenvalues are algebraic integers in one number field

Tom, 2026-12-30: "Hecke field, every level". At 167 the golden plane gave `a + bφ` (`RH.OneRule.golden_traces`,
`RH.OneRule.HeckeFamily.golden_every_n`): every eigenvalue in `ℤ[φ]`. This is the same statement at every prime level and for
every eigenform, with the field not fixed in advance.

**In general** (any family of whole matrices with a common eigenvector `v ≠ 0` over `ℂ`):
* **`eigen_isIntegral`**: each eigenvalue is an algebraic integer, a root of the matrix's characteristic polynomial (monic in
  `ℤ[X]`; Cayley–Hamilton on the eigenvector, `pow_mulVec_eigen`).
* `eigAlg v`: the rational matrices that have `v` as an eigenvector, a `ℚ`-subalgebra of `Matrix n n ℚ`; `eigChar v`: the
  eigenvalue, a `ℚ`-algebra map `eigAlg v → ℂ`.
* **`eigen_number_field`**: all the eigenvalues lie in one subalgebra `K` of `ℂ` that is finite-dimensional over `ℚ` and is a
  field (`eigChar`'s range; finite because `eigAlg v` is, a field because it is a domain integral over `ℚ`): a number field.

**At every prime level** (`hecke_field_every_level`): when `X₀(p)` has genus at least one there is a cusp vector of the Brandt
module that is an eigenvector of every `B(ℓ)`, `ℓ ≠ p` (`common_cusp_eigenvector`), and its eigenvalues `c ℓ`, one for each
good prime, are algebraic integers in one number field `K`. At 167 on the golden wave `K = ℚ(√5)` and the eigenvalues are in
`ℤ[φ]` (LMFDB 167.2.a.a, Hecke ring index 1).

**Triviality check.** Integrality is Cayley–Hamilton; the number field is the image of a finite-dimensional commutative algebra.
The content is that it holds at every level for one eigenvector of all the `B(ℓ)` at once, which needs their commutation
(`ss_hecke_comm_every_level`) and the invariant cusp space.
-/

set_option autoImplicit false

open Matrix Polynomial

namespace RH.BrandtCommute

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On an eigenvector, the powers act by the powers of the eigenvalue. -/
theorem pow_mulVec_eigen {A : Matrix n n ℂ} {v : n → ℂ} {c : ℂ} (h : A *ᵥ v = c • v) (k : ℕ) :
    (A ^ k) *ᵥ v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- On an eigenvector, a polynomial in the matrix acts by the polynomial at the eigenvalue. -/
theorem aeval_mulVec_eigen {A : Matrix n n ℂ} {v : n → ℂ} {c : ℂ} (h : A *ᵥ v = c • v) (q : ℂ[X]) :
    (aeval A q) *ᵥ v = q.eval c • v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      pow_mulVec_eigen h, smul_smul]

/-- **Each eigenvalue of a whole matrix is an algebraic integer.** -/
theorem eigen_isIntegral (A : Matrix n n ℤ) {v : n → ℂ} (hv : v ≠ 0) {c : ℂ}
    (h : (A.map (Int.castRingHom ℂ)) *ᵥ v = c • v) : IsIntegral ℤ c := by
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  have h1 : (A.map (Int.castRingHom ℂ)).charpoly.eval c • v = 0 := by
    rw [← aeval_mulVec_eigen h, aeval_self_charpoly, zero_mulVec]
  have h2 : (A.map (Int.castRingHom ℂ)).charpoly.eval c = 0 := (smul_eq_zero.1 h1).resolve_right hv
  rw [charpoly_map, eval_map] at h2
  exact h2

/-- **The rational matrices that have `v` as an eigenvector.** -/
def eigAlg (v : n → ℂ) : Subalgebra ℚ (Matrix n n ℚ) where
  carrier := {M | ∃ c : ℂ, (M.map (algebraMap ℚ ℂ)) *ᵥ v = c • v}
  mul_mem' := by
    rintro M N ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [Matrix.map_mul, ← mulVec_mulVec, hb, mulVec_smul, ha, smul_smul, mul_comm]⟩
  add_mem' := by
    rintro M N ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [Matrix.map_add _ (map_add (algebraMap ℚ ℂ)), add_mulVec, ha, hb, add_smul]⟩
  algebraMap_mem' := by
    intro r
    refine ⟨algebraMap ℚ ℂ r, ?_⟩
    ext i
    simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]

variable {v : n → ℂ}

/-- A place where `v` is not zero. -/
theorem exists_ne_zero (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

/-- The eigenvalue read at a place where `v` is not zero. -/
noncomputable def eigVal (hv : v ≠ 0) (M : Matrix n n ℚ) : ℂ :=
  ((M.map (algebraMap ℚ ℂ)) *ᵥ v) (exists_ne_zero hv).choose / v (exists_ne_zero hv).choose

theorem eigVal_eq (hv : v ≠ 0) {M : Matrix n n ℚ} {c : ℂ} (h : (M.map (algebraMap ℚ ℂ)) *ᵥ v = c • v) :
    eigVal hv M = c := by
  rw [eigVal, h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self (exists_ne_zero hv).choose_spec, mul_one]

/-- **The eigenvalue as a `ℚ`-algebra map.** -/
noncomputable def eigChar (hv : v ≠ 0) : eigAlg v →ₐ[ℚ] ℂ where
  toFun M := eigVal hv M.1
  map_one' := eigVal_eq hv (c := 1) (by simp)
  map_mul' M N := by
    obtain ⟨a, ha⟩ := M.2
    obtain ⟨b, hb⟩ := N.2
    have hab : (((M * N : eigAlg v) : Matrix n n ℚ).map (algebraMap ℚ ℂ)) *ᵥ v = (a * b) • v := by
      rw [Subalgebra.coe_mul, Matrix.map_mul, ← mulVec_mulVec, hb, mulVec_smul, ha, smul_smul, mul_comm]
    rw [eigVal_eq hv hab, eigVal_eq hv ha, eigVal_eq hv hb]
  map_zero' := eigVal_eq hv (c := 0) (by simp)
  map_add' M N := by
    obtain ⟨a, ha⟩ := M.2
    obtain ⟨b, hb⟩ := N.2
    have hab : (((M + N : eigAlg v) : Matrix n n ℚ).map (algebraMap ℚ ℂ)) *ᵥ v = (a + b) • v := by
      rw [Subalgebra.coe_add, Matrix.map_add _ (map_add (algebraMap ℚ ℂ)), add_mulVec, ha, hb, add_smul]
    rw [eigVal_eq hv hab, eigVal_eq hv ha, eigVal_eq hv hb]
  commutes' r := eigVal_eq hv (by ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal])

/-- **All the eigenvalues of a family of whole matrices on one eigenvector lie in one number field**, and each is an algebraic
integer. -/
theorem eigen_number_field {ι : Type*} (A : ι → Matrix n n ℤ) (hv : v ≠ 0) (c : ι → ℂ)
    (hc : ∀ i, ((A i).map (Int.castRingHom ℂ)) *ᵥ v = c i • v) :
    (∀ i, IsIntegral ℤ (c i)) ∧
      ∃ K : Subalgebra ℚ ℂ, FiniteDimensional ℚ K ∧ IsField K ∧ ∀ i, c i ∈ K := by
  refine ⟨fun i => eigen_isIntegral (A i) hv (hc i), (eigChar hv).range, ?_, ?_, fun i => ?_⟩
  · have : FiniteDimensional ℚ (eigAlg v) :=
      FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (eigAlg v))
    exact Module.Finite.of_surjective (eigChar hv).rangeRestrict.toLinearMap (eigChar hv).rangeRestrict_surjective
  · have hfin : FiniteDimensional ℚ (eigChar hv).range :=
      have : FiniteDimensional ℚ (eigAlg v) :=
        FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (eigAlg v))
      Module.Finite.of_surjective (eigChar hv).rangeRestrict.toLinearMap (eigChar hv).rangeRestrict_surjective
    have : Algebra.IsIntegral ℚ (eigChar hv).range := Algebra.IsIntegral.of_finite ℚ _
    exact isField_of_isIntegral_of_isField' (R := ℚ) (Field.toIsField ℚ)
  · have hmap : (((A i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ ℂ)) = (A i).map (Int.castRingHom ℂ) := by
      rw [Matrix.map_map]; congr 1
    have hmem : (A i).map (Int.cast : ℤ → ℚ) ∈ eigAlg v := ⟨c i, by rw [hmap]; exact hc i⟩
    refine ⟨⟨_, hmem⟩, ?_⟩
    show eigVal hv _ = c i
    exact eigVal_eq hv (by rw [hmap]; exact hc i)

end General

/-! ## At every prime level -/

open ModularCurve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] [Fintype ↥(ssPlaces p 1 κ)]

open ModularCurve in
/-- **The Hecke field at every prime level.** When `X₀(p)` has genus at least one, there is a cusp vector of the Brandt module
that is an eigenvector of every `B(ℓ)`, `ℓ ≠ p`, and its eigenvalues are algebraic integers lying in one number field. -/
theorem hecke_field_every_level (h2 : 1 < Fintype.card ↥(ssPlaces p 1 κ)) :
    ∃ v : ↥(ssPlaces p 1 κ) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧ ∃ c : Good p → ℂ, (∀ ℓ, BC κ p ℓ v = c ℓ • v) ∧
      (∀ ℓ, IsIntegral ℤ (c ℓ)) ∧ ∃ K : Subalgebra ℚ ℂ, FiniteDimensional ℚ K ∧ IsField K ∧ ∀ ℓ, c ℓ ∈ K := by
  classical
  obtain ⟨v, hv0, hsum, hc⟩ := common_cusp_eigenvector p h2
  choose c hc using hc
  have hc' : ∀ ℓ, ((B κ p ℓ).map (Int.castRingHom ℂ)) *ᵥ v = c ℓ • v := fun ℓ => by
    have := hc ℓ
    simpa [BC, Matrix.toLin'_apply, RingHom.mapMatrix_apply] using this
  obtain ⟨hint, K, hK⟩ := eigen_number_field (B κ p) hv0 c hc'
  exact ⟨v, hv0, hsum, c, hc, hint, K, hK⟩

end RH.BrandtCommute
