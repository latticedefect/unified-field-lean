import Mathlib
import Vendor.Whole.Dec30.BrandtCommute.CommonEigenform
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 8 (September text), §8.1.4b and §8.5.4: the photon `ℓ + 1` at every level

Tom, 2027-01-01: "work on the open items of chapter 8". Work list items #17, #131.

The chapter measures (receipts `045`, `067`) that "the photon eigenvalue `q + 1 = 3` is exact at every one of ~190 levels".
In the tree it is a theorem at every prime level and every good prime: every column of the supersingular `ℓ`-Hecke matrix
of `X₀(1)` mod `p` sums to `ℓ + 1` (`RH.SorryFill.sum_ssHeckeMatrixC_one_col`, in `RH.BrandtCommute.B_col` with FLT's
integrality supplied, no hypothesis).

**What is proved here.**
* **`photon_every_level`**: for every prime `p` and prime `ℓ ≠ p`, the constant vector is a left eigenvector of `B(ℓ)` with
  eigenvalue `ℓ + 1`: `1ᵀ B(ℓ) = (ℓ + 1) 1ᵀ`.
* **`photon_is_eigenvalue`**: so `ℓ + 1` is an eigenvalue of `B(ℓ)` itself (over `ℚ`; a matrix and its transpose share
  eigenvalues), at every level: `det((ℓ + 1)I − B(ℓ)) = 0`.

**What it teaches.** The photon is level-invariant because it counts: each supersingular curve has `ℓ + 1` cyclic
`ℓ`-isogenies, wherever `p` is. This is the chapter's "the singlet belongs to no rung", as a theorem; the Ramanujan band on
the rest is `RH.FltInputs.ramanujan_every_level`.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix ModularCurve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] [Fintype ↥(ssPlaces p 1 κ)]

/-- **The photon at every level**: `1ᵀ B(ℓ) = (ℓ + 1) 1ᵀ`. -/
theorem photon_every_level (ℓ : RH.BrandtCommute.Good p) :
    vecMul (fun _ => (1 : ℤ)) (RH.BrandtCommute.B κ p ℓ) = fun _ => (ℓ.1 : ℤ) + 1 := by
  funext x
  simp only [vecMul, dotProduct, one_mul]
  exact RH.BrandtCommute.B_col p ℓ x

/-- **`ℓ + 1` is an eigenvalue of `B(ℓ)` at every level**: `det((ℓ + 1)I − B(ℓ)) = 0`. -/
theorem photon_is_eigenvalue [Nonempty ↥(ssPlaces p 1 κ)] (ℓ : RH.BrandtCommute.Good p) :
    (((ℓ.1 : ℤ) + 1) • (1 : Matrix ↥(ssPlaces p 1 κ) ↥(ssPlaces p 1 κ) ℤ) - RH.BrandtCommute.B κ p ℓ).det = 0 := by
  classical
  set M := ((ℓ.1 : ℤ) + 1) • (1 : Matrix ↥(ssPlaces p 1 κ) ↥(ssPlaces p 1 κ) ℤ) - RH.BrandtCommute.B κ p ℓ
  have hv : vecMul (fun _ => (1 : ℤ)) M = 0 := by
    simp only [M, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, photon_every_level]
    funext x; simp
  have hne : (fun _ => (1 : ℤ)) ≠ (0 : ↥(ssPlaces p 1 κ) → ℤ) := by
    have : Nonempty ↥(ssPlaces p 1 κ) := inferInstance
    obtain ⟨x⟩ := this
    intro h; have := congrFun h x; simp at this
  exact Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hne, hv⟩

end RH.ThesisCh8.Sept
