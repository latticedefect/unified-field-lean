import Vendor.Whole.Dec26.GrassmannCluster.GrassmannE8
import Vendor.Whole.Dec20.LisiTriality.Triality

/-!
# Triality is the shift by two of `Gr(3, 6)`, and Lisi's `E₈` triality is two of them

Tom 2026-12-26: "shouldn't we just propose the method for triality", "Prove and join".

**The Grassmannian side.** The cluster algebra of `Gr(3, 6)` is of type `D₄` (`so(8)`). Two mutations take its rectangle
seed to the star `Bstar` (`gr36_star`), centre `0` and legs `1, 2, 3`, whose Cartan companion is Mathlib's `D 4`
(`companion_Bstar`). In Plücker coordinates of a `3 × 6` matrix over any commutative ring (`pl`, columns `0, …, 5`), the
star is the seed `{Δ₁₃₅; Δ₁₂₅, Δ₁₃₄, Δ₃₅₆}` (`starVar`, labels counted from 1 here): each leg's exchange relation has the
centre as its only mutable neighbour (`exchange_leg1`, `exchange_leg2`, `exchange_leg3`), and the centre's has all three
legs in one monomial, with the quadratic cluster variable `X` (the lines `12, 34, 56` concurrent) as its partner
(`exchange_centre`). Relabelling the six columns `i ↦ i + 2` (`rot2`, `sh_eq`) fixes the centre and `X` and turns the legs
`Δ₁₂₅ → Δ₁₃₄ → Δ₃₅₆ → Δ₁₂₅` (`starVar_rot2`, `X_rot2`): the order-3 rotation `ρ4` of the `D₄` diagram, which is a
symmetry of the seed (`Bstar_rot`). That is triality, read off the cyclic order of six labels.

**The join with `RH.LisiTriality`.** Lisi's triality `tri` on the doubled `E₈` lattice (`Vendor/Whole/Dec20/LisiTriality`)
is block diagonal on coordinates `0–3` and `4–7`, the two `D₄` of `D₄ ⊕ D₄ ⊂ E₈`. In each block there is a basis of four
roots (`bas1`, `bas2`, all in the 240-root shell, `bas_roots`) with Gram matrix `4 · companion Bstar` (`gram_bas1`,
`gram_bas2`), the blocks orthogonal (`orth_bas`), on which `tri` acts by the same `ρ4` (`tri_bas1`, `tri_bas2`).
**`lisi_tri_eq_rot2`**: Lisi's triality, on each `D₄` of `E₈`, is the shift by two of the six columns of `Gr(3, 6)`.

All by kernel `decide` or `det_fin_three` and `ring`; standard axioms.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-! ## `Gr(3, 6)`: the `D₄` star seed -/

/-- The `D₄` star: centre `0`, legs `1, 2, 3` (the seed `{Δ₁₃₅; Δ₁₂₅, Δ₁₃₄, Δ₃₅₆}` of `Gr(3, 6)`). -/
def Bstar : Matrix (Fin 4) (Fin 4) ℤ := !![0, -1, -1, -1; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]

/-- Two mutations take the rectangle seed of `Gr(3, 6)` to the star. -/
theorem gr36_star : mutateList [0, 3] (grid 2 2) = Bstar := by decide

/-- The rotation of the legs: the centre fixed, `1 → 2 → 3 → 1`. -/
def ρ4 : Fin 4 ≃ Fin 4 where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- The rotation is a symmetry of the seed. -/
theorem Bstar_rot : Bstar.submatrix ρ4 ρ4 = Bstar := by decide

/-- The nodes of Mathlib's `D 4` (centre `1`) as vertices of the star (centre `0`). -/
def πD : Fin 4 ≃ Fin 4 where
  toFun := ![1, 0, 2, 3]
  invFun := ![1, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The star's Cartan companion is `D₄`. -/
theorem companion_Bstar : (companion Bstar).submatrix πD πD = CartanMatrix.D 4 := by decide

/-! ## Plücker coordinates and the shift by two -/

section Plucker

variable {R : Type*} [CommRing R]

/-- The Plücker coordinate on the columns `a, b, c` of a `3 × 6` matrix: the minor, expanded (`pl_eq_det`). -/
def pl (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) : R :=
  M 0 a * (M 1 b * M 2 c - M 1 c * M 2 b) - M 0 b * (M 1 a * M 2 c - M 1 c * M 2 a) +
    M 0 c * (M 1 a * M 2 b - M 1 b * M 2 a)

theorem pl_eq_det (M : Matrix (Fin 3) (Fin 6) R) (a b c : Fin 6) :
    pl M a b c = (Matrix.of ![![M 0 a, M 0 b, M 0 c], ![M 1 a, M 1 b, M 1 c], ![M 2 a, M 2 b, M 2 c]]).det := by
  simp [det_fin_three, pl]
  ring

/-- The relabelling `i ↦ i + 2` of the six columns. -/
def sh : Fin 6 → Fin 6 := ![2, 3, 4, 5, 0, 1]

theorem sh_0 : sh 0 = 2 := rfl
theorem sh_1 : sh 1 = 3 := rfl
theorem sh_2 : sh 2 = 4 := rfl
theorem sh_3 : sh 3 = 5 := rfl
theorem sh_4 : sh 4 = 0 := rfl
theorem sh_5 : sh 5 = 1 := rfl

theorem sh_eq (j : Fin 6) : sh j = j + 2 := by fin_cases j <;> rfl

/-- Relabel the six columns `i ↦ i + 2`: column `j` of `rot2 M` is column `j + 2` of `M`. -/
def rot2 (M : Matrix (Fin 3) (Fin 6) R) : Matrix (Fin 3) (Fin 6) R := Matrix.of fun r j => M r (sh j)

/-- The star seed's cluster variables, `Δ₁₃₅, Δ₁₂₅, Δ₁₃₄, Δ₃₅₆` (columns counted from `0`). -/
def starVar (M : Matrix (Fin 3) (Fin 6) R) : Fin 4 → R := ![pl M 0 2 4, pl M 0 1 4, pl M 0 2 3, pl M 2 4 5]

/-- The quadratic cluster variable `X = Δ₁₂₄Δ₃₅₆ − Δ₁₂₃Δ₄₅₆`: the lines `12, 34, 56` meet in a point. -/
def X (M : Matrix (Fin 3) (Fin 6) R) : R := pl M 0 1 3 * pl M 2 4 5 - pl M 0 1 2 * pl M 3 4 5

/-- The centre's exchange relation: `Δ₁₃₅ X = Δ₁₂₅ Δ₁₃₄ Δ₃₅₆ + Δ₁₂₃ Δ₃₄₅ Δ₁₅₆`. -/
theorem exchange_centre (M : Matrix (Fin 3) (Fin 6) R) :
    pl M 0 2 4 * X M = pl M 0 1 4 * pl M 0 2 3 * pl M 2 4 5 + pl M 0 1 2 * pl M 2 3 4 * pl M 0 4 5 := by
  simp only [X, pl]
  ring

/-- Leg `Δ₁₂₅`: `Δ₁₂₅ Δ₁₃₆ = Δ₁₂₃ Δ₁₅₆ + Δ₁₂₆ Δ₁₃₅`. -/
theorem exchange_leg1 (M : Matrix (Fin 3) (Fin 6) R) :
    pl M 0 1 4 * pl M 0 2 5 = pl M 0 1 2 * pl M 0 4 5 + pl M 0 1 5 * pl M 0 2 4 := by
  simp only [pl]
  ring

/-- Leg `Δ₁₃₄`: `Δ₁₃₄ Δ₂₃₅ = Δ₃₄₅ Δ₁₂₃ + Δ₂₃₄ Δ₁₃₅`. -/
theorem exchange_leg2 (M : Matrix (Fin 3) (Fin 6) R) :
    pl M 0 2 3 * pl M 1 2 4 = pl M 2 3 4 * pl M 0 1 2 + pl M 1 2 3 * pl M 0 2 4 := by
  simp only [pl]
  ring

/-- Leg `Δ₃₅₆`: `Δ₃₅₆ Δ₁₄₅ = Δ₁₅₆ Δ₃₄₅ + Δ₄₅₆ Δ₁₃₅`. -/
theorem exchange_leg3 (M : Matrix (Fin 3) (Fin 6) R) :
    pl M 2 4 5 * pl M 0 3 4 = pl M 0 4 5 * pl M 2 3 4 + pl M 3 4 5 * pl M 0 2 4 := by
  simp only [pl]
  ring

theorem rot2_centre (M : Matrix (Fin 3) (Fin 6) R) : pl (rot2 M) 0 2 4 = pl M 0 2 4 := by
  simp only [pl, rot2, of_apply, sh_0, sh_2, sh_4]
  ring

theorem rot2_leg1 (M : Matrix (Fin 3) (Fin 6) R) : pl (rot2 M) 0 1 4 = pl M 0 2 3 := by
  simp only [pl, rot2, of_apply, sh_0, sh_1, sh_4]; ring

theorem rot2_leg2 (M : Matrix (Fin 3) (Fin 6) R) : pl (rot2 M) 0 2 3 = pl M 2 4 5 := by
  simp only [pl, rot2, of_apply, sh_0, sh_2, sh_3]

theorem rot2_leg3 (M : Matrix (Fin 3) (Fin 6) R) : pl (rot2 M) 2 4 5 = pl M 0 1 4 := by
  simp only [pl, rot2, of_apply, sh_2, sh_4, sh_5]; ring

/-- **The shift by two turns the star**: it fixes the centre `Δ₁₃₅` and sends `Δ₁₂₅ → Δ₁₃₄ → Δ₃₅₆ → Δ₁₂₅`. -/
theorem starVar_rot2 (M : Matrix (Fin 3) (Fin 6) R) (i : Fin 4) : starVar (rot2 M) i = starVar M (ρ4 i) := by
  fin_cases i
  · exact rot2_centre M
  · exact rot2_leg1 M
  · exact rot2_leg2 M
  · exact rot2_leg3 M

/-- The shift by two fixes `X`. -/
theorem X_rot2 (M : Matrix (Fin 3) (Fin 6) R) : X (rot2 M) = X M := by
  simp only [X, pl, rot2, of_apply, sh_0, sh_1, sh_2, sh_3, sh_4, sh_5]
  ring

end Plucker

/-! ## The join: Lisi's triality on the two `D₄` of `E₈` -/

open RH.LisiTriality RH.E8Anisotropy RH.GluedGenus

/-- A star basis of the `D₄` on doubled coordinates `0–3`: the centre fixed by `tri`, the legs cycled. -/
def bas1 : Fin 4 → Fin 8 → ℤ :=
  ![![-2, 0, -2, 0, 0, 0, 0, 0], ![0, -2, 2, 0, 0, 0, 0, 0], ![2, 0, 0, -2, 0, 0, 0, 0], ![0, 2, 2, 0, 0, 0, 0, 0]]

/-- A star basis of the `D₄` on doubled coordinates `4–7`. -/
def bas2 : Fin 4 → Fin 8 → ℤ :=
  ![![0, 0, 0, 0, 0, -2, 0, 2], ![0, 0, 0, 0, -2, 0, 0, -2], ![0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 2, 0, 0, -2]]

theorem tri_bas1 (i : Fin 4) : tri (bas1 i) = bas1 (ρ4 i) := by fin_cases i <;> decide

theorem tri_bas2 (i : Fin 4) : tri (bas2 i) = bas2 (ρ4 i) := by fin_cases i <;> decide

theorem gram_bas1 (i j : Fin 4) : bas1 i ⬝ᵥ bas1 j = 4 * companion Bstar i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem gram_bas2 (i j : Fin 4) : bas2 i ⬝ᵥ bas2 j = 4 * companion Bstar i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem orth_bas (i j : Fin 4) : bas1 i ⬝ᵥ bas2 j = 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- The eight basis vectors are roots of `E₈` (doubled coordinates, norm `8`). -/
theorem bas_roots (i : Fin 4) : bas1 i ∈ e8ShellDbl 1 ∧ bas2 i ∈ e8ShellDbl 1 := by
  rw [mem_e8ShellDbl, mem_e8ShellDbl]
  fin_cases i <;> decide

/-- **Lisi's triality is the shift by two of `Gr(3, 6)`, on each `D₄` of `E₈`.** The shift `rot2` of the six columns acts
on the star seed of `Gr(3, 6)` (the `D₄` seed `Bstar`, reached from the rectangle seed by two mutations) by the leg
rotation `ρ4`; Lisi's `tri` acts by the same `ρ4` on a star basis of each of the two orthogonal `D₄` of the `E₈` lattice,
whose Gram matrix is `4 ·` the star's Cartan companion. -/
theorem lisi_tri_eq_rot2 :
    mutateList [0, 3] (grid 2 2) = Bstar ∧
    (∀ M : Matrix (Fin 3) (Fin 6) ℤ, (∀ i, starVar (rot2 M) i = starVar M (ρ4 i)) ∧ X (rot2 M) = X M) ∧
    (∀ i, tri (bas1 i) = bas1 (ρ4 i) ∧ tri (bas2 i) = bas2 (ρ4 i)) ∧
    (∀ i j, bas1 i ⬝ᵥ bas1 j = 4 * companion Bstar i j ∧ bas2 i ⬝ᵥ bas2 j = 4 * companion Bstar i j ∧
      bas1 i ⬝ᵥ bas2 j = 0) :=
  ⟨gr36_star, fun M => ⟨starVar_rot2 M, X_rot2 M⟩, fun i => ⟨tri_bas1 i, tri_bas2 i⟩,
    fun i j => ⟨gram_bas1 i j, gram_bas2 i j, orth_bas i j⟩⟩

end RH.GrassmannCluster
