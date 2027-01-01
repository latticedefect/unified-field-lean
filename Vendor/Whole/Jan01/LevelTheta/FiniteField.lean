import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The Gauss sum of a quadratic form over a finite field

Tom, 2027-01-01: "Go on" (the phase of `G_c(a, 0)`, `dag/plans/2027-01-01_level_N_theta_plan.md`, 4e).

For `F` a finite field of odd characteristic, `ψ` a primitive additive character into `ℂ`, `χ` the quadratic character
(into `ℂ`, as the tree's `Dec25/SymSqEntire/Shimura/GaussSign.quad`), and `g = ∑ χ(t)ψ(t)`:

* **`sum_sq_char`**: `∑_t ψ(ut²) = χ(u) g` for `u ≠ 0` (count the square roots, `quadraticChar_card_sqrts`).
* **`sum_quadForm`**: for a quadratic form `Q` on `F^ι` with `det Q ≠ 0` and `|ι| = 2k`,
  `∑_x ψ(Q(x)) = χ((−1)^k det Q) |F|^k`. An orthogonal basis (`exists_orthogonal_basis`) splits the sum into one-variable
  sums; the change of basis multiplies the determinant by a square; `g² = χ(−1)|F|` (`gaussSum_sq`). Only `g²` enters, so
  Gauss's sign is not needed in even rank.
-/

set_option autoImplicit false

open Module Finset
open scoped Matrix

namespace RH.LevelTheta

section FF

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The quadratic character with values in `ℂ`. -/
noncomputable def chiC (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

theorem chiC_apply (a : F) : chiC F a = ((quadraticChar F a : ℤ) : ℂ) := rfl

theorem chiC_isQuadratic : (chiC F).IsQuadratic := (quadraticChar_isQuadratic F).comp _

theorem chiC_ne_one (hF : ringChar F ≠ 2) : chiC F ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).2 (quadraticChar_ne_one hF)

theorem chiC_sq {a : F} (ha : a ≠ 0) : chiC F (a ^ 2) = 1 := by
  rw [chiC_apply, quadraticChar_sq_one' ha]; simp

/-- `∑_t ψ(ut²) = χ(u) g` for `u ≠ 0`. -/
theorem sum_sq_char (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {u : F} (hu : u ≠ 0) :
    ∑ t : F, ψ (u * t ^ 2) = chiC F u * gaussSum (chiC F) ψ := by
  have hcard : ∀ s : F, ((univ.filter fun t : F => t ^ 2 = s).card : ℂ) = chiC F s + 1 := fun s => by
    have h := quadraticChar_card_sqrts hF s
    rw [chiC_apply]
    have : (univ.filter fun t : F => t ^ 2 = s) = {x : F | x ^ 2 = s}.toFinset := by ext; simp
    rw [this]
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) h
  have h1 : ∑ t : F, ψ (u * t ^ 2) = ∑ s : F, (chiC F s + 1) * ψ (u * s) := by
    rw [← Finset.sum_fiberwise univ (fun t : F => t ^ 2) (fun t => ψ (u * t ^ 2))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hcard s, Finset.sum_congr rfl (g := fun _ => ψ (u * s)) (fun t ht => by
      rw [(Finset.mem_filter.1 ht).2]), Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ s : F, ψ (u * s) = 0 := by
    have := AddChar.sum_eq_zero_of_ne_one (hψ hu)
    simpa [AddChar.mulShift_apply] using this
  rw [h0, add_zero]
  have hg := gaussSum_mulShift_eq (chiC F) ψ (Units.mk0 u hu)
  simp only [gaussSum, AddChar.mulShift_apply, Units.val_mk0] at hg
  rw [hg, chiC_isQuadratic.inv]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem char_sum (ψ : AddChar F ℂ) (s : Finset ι) (f : ι → F) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **The Gauss sum of a quadratic form**: `∑_x ψ(Q(x)) = χ((−1)^k det Q) |F|^k` for `det Q ≠ 0`, `|ι| = 2k`. -/
theorem sum_quadForm [Invertible (2 : F)] (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (Q : QuadraticForm F (ι → F)) (hQ : Q.discr' ≠ 0) (k : ℕ) (hk : Fintype.card ι = 2 * k) :
    ∑ x : ι → F, ψ (Q x) = chiC F ((-1) ^ k * Q.discr') * (Fintype.card F : ℂ) ^ k := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := QuadraticMap.associated (R := F) Q) ⟨QuadraticMap.associated_isSymm F Q⟩
  have hfr : finrank F (ι → F) = Fintype.card ι := Module.finrank_fintype_fun_eq_card F
  let σ : Fin (finrank F (ι → F)) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hfr])
  let w := v.reindex σ
  have hw : (QuadraticMap.associated (R := F) Q).IsOrthoᵢ w := fun i j hij => by
    change (QuadraticMap.associated (R := F) Q) (w i) (w j) = 0
    rw [show w i = v (σ.symm i) from Basis.reindex_apply v σ i, show w j = v (σ.symm j) from Basis.reindex_apply v σ j]
    exact hv (fun h => hij (σ.symm.injective h))
  -- The matrix in the basis `w` is diagonal, and its determinant is `det P² · det Q`.
  let D : Matrix ι ι F := QuadraticForm.toMatrix w Q
  have hD : D = Matrix.diagonal fun i => Q (w i) := by
    ext i j
    simp only [D, QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; exact QuadraticMap.associated_eq_self_apply F Q (w i)
    · exact hw h
  let P := (Pi.basisFun F ι).toMatrix w
  have hPD : Pᵀ * Q.toMatrix' * P = D := by
    have := LinearMap.toMatrix₂_mul_basis_toMatrix (Pi.basisFun F ι) (Pi.basisFun F ι) w w
      (QuadraticMap.associated (R := F) Q)
    rw [← QuadraticForm.toMatrix_eq_toMatrix']
    exact this
  have hdet : ∏ i, Q (w i) = P.det ^ 2 * Q.discr' := by
    have := congrArg Matrix.det hPD
    rw [hD, Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    rw [← this, QuadraticForm.discr']; ring
  have hP : P.det ≠ 0 := by
    haveI := (Pi.basisFun F ι).invertibleToMatrix w
    exact (Matrix.isUnit_det_of_invertible P).ne_zero
  have hne : ∀ i, Q (w i) ≠ 0 := fun i h => by
    have : ∏ j, Q (w j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hdet] at this
    exact mul_ne_zero (pow_ne_zero 2 hP) hQ this
  -- Split the sum.
  have hsplit : ∑ x : ι → F, ψ (Q x) = ∏ i, ∑ t : F, ψ (Q (w i) * t ^ 2) := by
    rw [← Equiv.sum_comp w.equivFun.symm.toEquiv]
    have hrep : ∀ y : ι → F, Q (w.equivFun.symm y) = ∑ i, Q (w i) * y i ^ 2 := fun y => by
      have := congrArg (fun q => q y) (QuadraticMap.basisRepr_eq_of_iIsOrtho Q w hw)
      simp only [QuadraticMap.basisRepr, QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_apply,
        smul_eq_mul] at this
      refine Eq.trans (by exact this) ?_
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [LinearEquiv.coe_toEquiv] at hrep ⊢
    simp only [hrep, char_sum]
    exact (Fintype.prod_sum fun i t => ψ (Q (w i) * t ^ 2)).symm
  rw [hsplit]
  simp only [sum_sq_char hF hψ (hne _)]
  have hsq : chiC F (P.det ^ 2) = 1 := chiC_sq hP
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hk, pow_mul,
    gaussSum_sq (chiC_ne_one hF) chiC_isQuadratic hψ, ← map_prod, hdet, map_mul, hsq, one_mul, map_mul, map_pow,
    mul_pow]
  ring

end FF

end RH.LevelTheta
