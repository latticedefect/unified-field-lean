import Mathlib

/-!
# Moving one leg at a time: the Hecke equations of an area form

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*: paper VII (*The grand Riemann hypothesis
and the generalized Ramanujan conjecture*), §1.6, and the guide, §2.2, "the simultaneous Hecke equations". For a
representation `ρ`, let `d_ρ(g₁, …, g_n)` be the determinant whose `i`-th row is the `i`-th row of `ρ(g_i)`. Then
moving one argument by `z` and adding over the arguments multiplies `d_ρ` by `tr ρ(z)`, and the whole polynomial in
`u` over all sets of moved arguments is `det(1 + u ρ(z))` times `d_ρ`. In rank two: move either argument of an area
form and add, and the area is multiplied by the trace; move both, and by the determinant. It is Drinfeld's partial
Frobenius, one leg at a time, in its smallest case.

Proved here, with no hypothesis, over every commutative ring:

* **`one_leg`**: `∑ i, det(A with row i replaced by row i of A Z) = tr Z · det A`.
* **`all_legs`**: `∑_S u^{|S|} det(A with the rows in S replaced by those of A Z) = det(1 + u Z) · det A`.
* **`every_leg`**: moving every leg multiplies the area by `det Z`.
* **`hecke_linear`**, **`hecke_poly`**, **`hecke_all`**: the same three for `d_ρ` of a monoid map `ρ` into matrices:
  OpenAI's two Hecke equations `∑_i R_i(z) m = tr m`, `∏_i (1 + u R_i(z)) m = det(1 + u ρ(z)) m`, satisfied by `d_ρ`.
* **`two_legs`**: rank two, the statement of the guide word for word.

**What it teaches.** The Hecke polynomial at a prime is a statement about one volume form with each of its legs moved
on its own: the trace is the sum over single legs, the determinant is all legs at once, and the coefficients between are
the sets of legs. On the network's vacuum (trace `q + 1`, determinant `q`, `RH.OnePrimeDecides.adjoint_test`), moving
one leg and adding multiplies the area by the hole `q + 1`, moving both by `q`.

**Not proved here.** OpenAI's direction is the converse: from the numbers `tr A_v` alone they construct a function `m`
satisfying these equations and recover `ρ` from it (VII, Theorems 2.1, 3.1). That construction is not here; only the
algebra that makes `d_ρ` a solution.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeLegs

open Matrix Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A determinant with one row replaced, by the adjugate. -/
theorem det_updateRow_adj (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (v : Fin n → R) :
    (A.updateRow i v).det = ∑ j, v j * A.adjugate j i := by
  have h : A.updateRow i v = (Matrix.updateCol Aᵀ i v)ᵀ := by
    rw [← updateRow_transpose, transpose_transpose]
  rw [h, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec, dotProduct,
    ← adjugate_transpose]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_apply, mul_comm]

/-- **Moving one leg and adding multiplies the area by the trace.** -/
theorem one_leg (A Z : Matrix (Fin n) (Fin n) R) :
    ∑ i, (A.updateRow i ((A * Z) i)).det = Z.trace * A.det := by
  simp only [det_updateRow_adj]
  have h : ∑ i, ∑ j, (A * Z) i j * A.adjugate j i = ((A * Z) * A.adjugate).trace := by
    simp [trace, mul_apply]
  rw [h, trace_mul_comm, ← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul, trace_smul,
    smul_eq_mul, mul_comm]

/-- **All the legs: the whole polynomial.** The coefficient of `u^k` is the sum over the sets of `k` moved legs. -/
theorem all_legs (A Z : Matrix (Fin n) (Fin n) R) (u : R) :
    ∑ S : Finset (Fin n), u ^ S.card * (Matrix.of fun i => if i ∈ S then (A * Z) i else A i).det =
      (1 + u • Z).det * A.det := by
  classical
  have hrows : A * (1 + u • Z) = (fun i => u • (A * Z) i) + (fun i => A i) := by
    ext i j; simp [Matrix.mul_add, add_comm]
  rw [mul_comm, ← det_mul, hrows]
  symm
  change (detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R) _ = _
  rw [AlternatingMap.map_add_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  set M : Fin n → Fin n → R := S.piecewise (fun i => (A * Z) i) (fun i => A i) with hM
  have hp : S.piecewise (fun i => u • (A * Z) i) (fun i => A i) =
      S.piecewise (fun i => (fun _ => u) i • M i) M := by
    ext i j
    by_cases hi : i ∈ S <;> simp [M, Finset.piecewise, hi]
  rw [hp]
  change (detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).toMultilinearMap _ = _
  rw [MultilinearMap.map_piecewise_smul, Finset.prod_const, smul_eq_mul]
  congr 1

/-- **Every leg moved at once multiplies the area by the determinant.** -/
theorem every_leg (A Z : Matrix (Fin n) (Fin n) R) : (A * Z).det = Z.det * A.det := by
  rw [det_mul, mul_comm]

/-! ## The same for a representation: OpenAI's `d_ρ` -/

section Rep

variable {G : Type*} [Monoid G]

/-- **`d_ρ(g₁, …, g_n)`**: the determinant whose `i`-th row is the `i`-th row of `ρ(g_i)`. -/
def dρ (ρ : G →* Matrix (Fin n) (Fin n) R) (g : Fin n → G) : R :=
  (Matrix.of fun i j => ρ (g i) i j).det

/-- The matrix of `d_ρ`. -/
def rows (ρ : G →* Matrix (Fin n) (Fin n) R) (g : Fin n → G) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ρ (g i) i j

theorem rows_mul (ρ : G →* Matrix (Fin n) (Fin n) R) (g : Fin n → G) (z : G) (i : Fin n) :
    (fun j => ρ (g i * z) i j) = (rows ρ g * ρ z) i := by
  ext j; simp [rows, map_mul, mul_apply]

/-- **OpenAI's first Hecke equation**: `∑_i d_ρ(…, g_i z, …) = tr ρ(z) · d_ρ(g)`. -/
theorem hecke_linear (ρ : G →* Matrix (Fin n) (Fin n) R) (g : Fin n → G) (z : G) :
    ∑ i, dρ ρ (Function.update g i (g i * z)) = (ρ z).trace * dρ ρ g := by
  classical
  have h : ∀ i, dρ ρ (Function.update g i (g i * z)) = ((rows ρ g).updateRow i ((rows ρ g * ρ z) i)).det := by
    intro i
    unfold dρ
    congr 1
    ext i' j
    by_cases hi : i' = i
    · subst hi
      rw [updateRow_self, ← rows_mul]
      simp
    · rw [updateRow_ne hi]
      simp [rows, Function.update_of_ne hi]
  simp only [h]
  exact one_leg _ _

/-- **OpenAI's second Hecke equation**: `∏_i (1 + u R_i(z)) d_ρ = det(1 + u ρ(z)) d_ρ`, expanded over the sets of moved
legs. -/
theorem hecke_poly (ρ : G →* Matrix (Fin n) (Fin n) R) (g : Fin n → G) (z : G) (u : R) :
    ∑ S : Finset (Fin n), u ^ S.card * dρ ρ (fun i => if i ∈ S then g i * z else g i) =
      (1 + u • ρ z).det * dρ ρ g := by
  classical
  have h : ∀ S : Finset (Fin n), dρ ρ (fun i => if i ∈ S then g i * z else g i) =
      (Matrix.of fun i => if i ∈ S then (rows ρ g * ρ z) i else (rows ρ g) i).det := by
    intro S
    unfold dρ
    congr 1
    ext i j
    by_cases hi : i ∈ S
    · simp only [hi, if_true, of_apply, ← rows_mul]
    · simp [hi, rows]
  simp only [h]
  exact all_legs _ _ _

/-- **All legs at once**: `d_ρ(g₁z, …, g_nz) = det ρ(z) · d_ρ(g)`. -/
theorem hecke_all (ρ : G →* Matrix (Fin n) (Fin n) R) (g : Fin n → G) (z : G) :
    dρ ρ (fun i => g i * z) = (ρ z).det * dρ ρ g := by
  have h : rows ρ (fun i => g i * z) = rows ρ g * ρ z := by
    ext i j; exact congrFun (rows_mul ρ g z i) j
  unfold dρ
  rw [show (Matrix.of fun i j => ρ (g i * z) i j) = rows ρ (fun i => g i * z) from rfl, h]
  exact every_leg _ _

/-- **Rank two, as in the guide**: moving either argument and adding multiplies the area by the trace, moving both by the
determinant. -/
theorem two_legs (ρ : G →* Matrix (Fin 2) (Fin 2) R) (g₁ g₂ z : G) :
    dρ ρ ![g₁ * z, g₂] + dρ ρ ![g₁, g₂ * z] = (ρ z).trace * dρ ρ ![g₁, g₂] ∧
      dρ ρ ![g₁ * z, g₂ * z] = (ρ z).det * dρ ρ ![g₁, g₂] := by
  constructor
  · rw [← hecke_linear ρ ![g₁, g₂] z, Fin.sum_univ_two]
    congr 2
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  · rw [← hecke_all ρ ![g₁, g₂] z]
    congr 1
    ext i; fin_cases i <;> simp

end Rep

end RH.HeckeLegs

#print axioms RH.HeckeLegs.one_leg
#print axioms RH.HeckeLegs.all_legs
#print axioms RH.HeckeLegs.every_leg
#print axioms RH.HeckeLegs.hecke_linear
#print axioms RH.HeckeLegs.hecke_poly
#print axioms RH.HeckeLegs.hecke_all
#print axioms RH.HeckeLegs.two_legs
