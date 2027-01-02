import Vendor.Whole.Jan01.ZerosBalance.Curves
import Vendor.Whole.Jan01.ZerosBalance.Three
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_phi_eq_phiThree

/-!
# At `3` too, the ideal arrows at `11` are the isogenies between `j = 1728` and `j = 0`

Tom, 2027-01-01: "Do ℓ = 3".

`Curves.lean` matched the two classes with the curves `j = 1728`, `j = 0` at `ℓ = 2`. Here the same at `ℓ = 3`, on the same
places (`placeEquiv`):

* **`fibre3_sj`**: for every modular polynomial of level `3` (FLT's `ModularPolynomialData.phi_eq_phiThree`), in characteristic
  `11`, `Φ₃(1728, Y) = (Y − 1728)² Y²` and `Φ₃(0, Y) = (Y − 1728)³ Y`: the matrix `[[2, 2], [3, 1]]` on `(1728, 0)`.
* **`hecke_entry3`**: FLT's supersingular Hecke matrix at `(11, 3)` is `[[2, 2], [3, 1]]`, transposed, on `(1728, 0)`.
* **`classes_are_curves3`**: the eight ideal arrows at `3` built from the lattices, all of them (`exhaustive3`), are FLT's
  `3`-isogenies between the curves, with `O ↦ 1728`, `I ↦ 0`: the matching found at `2` carries the matrix at `3` as well.

**Triviality check.** Certificates in characteristic `11`; the rest is FLT's theorems and the lattice count, used by name.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.ZerosBalance.Curves

open Polynomial ModularCurve RH.JL167

/-- The Brandt matrix at `3` on `(1728, 0)`. -/
def B3 : Fin 2 → Fin 2 → ℤ := ![![2, 2], ![3, 1]]

section Places

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K 11]

omit [DecidableEq K] [IsAlgClosed K] in
/-- `Φ₃(c, Y)` with its coefficients at `c`. -/
theorem fibre_phiThree (c : K) : fibrePoly phiThree c = X ^ 4 +
    C (-c ^ 3 + 2232 * c ^ 2 - 1069956 * c + 36864000) * X ^ 3 +
    C (2232 * c ^ 3 + 2587918086 * c ^ 2 + 8900222976000 * c + 452984832000000) * X ^ 2 +
    C (-1069956 * c ^ 3 + 8900222976000 * c ^ 2 - 770845966336000000 * c + 1855425871872000000000) * X +
    C (c ^ 4 + 36864000 * c ^ 3 + 452984832000000 * c ^ 2 + 1855425871872000000000 * c) := by
  simp only [fibrePoly, phiThree, phiThreeC3, phiThreeC2, phiThreeC1, phiThreeC0, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, coe_eval₂RingHom]
  congr 4 <;> simp

theorem fibre3_sj0 (d : ModularPolynomialData 3) :
    fibrePoly d.Φ (sj (K := K) 0) = ∏ j, (X - C (sj (K := K) j)) ^ (B3 0 j).toNat := by
  have hs0 : sj (K := K) 0 = 1728 := rfl
  have hs1 : sj (K := K) 1 = 0 := rfl
  rw [ModularPolynomialData.phi_eq_phiThree d, fibre_phiThree, Fin.prod_univ_two, hs0, hs1]
  have e3 : -(1728 : K) ^ 3 + 2232 * 1728 ^ 2 - 1069956 * 1728 + 36864000 = -(2 * 1728) := by
    linear_combination (-27916416 : K) * h11 (K := K)
  have e2 : 2232 * (1728 : K) ^ 3 + 2587918086 * 1728 ^ 2 + 8900222976000 * 1728 + 452984832000000 = 1728 ^ 2 := by
    linear_combination (2142869887217664 : K) * h11 (K := K)
  have e1 : -1069956 * (1728 : K) ^ 3 + 8900222976000 * 1728 ^ 2 - 770845966336000000 * 1728 + 1855425871872000000000 = 0 := by
    linear_combination (49997676791655825408 : K) * h11 (K := K)
  have e0 : (1728 : K) ^ 4 + 36864000 * 1728 ^ 3 + 452984832000000 * 1728 ^ 2 + 1855425871872000000000 * 1728 = 0 := by
    linear_combination (291593518388588153143296 : K) * h11 (K := K)
  rw [e3, e2, e1, e0]
  have b0 : (B3 0 0).toNat = 2 := by decide
  have b1 : (B3 0 1).toNat = 2 := by decide
  rw [b0, b1, C_0, C_neg, C_mul, C_pow, map_ofNat C 2]
  ring

theorem fibre3_sj1 (d : ModularPolynomialData 3) :
    fibrePoly d.Φ (sj (K := K) 1) = ∏ j, (X - C (sj (K := K) j)) ^ (B3 1 j).toNat := by
  have hs0 : sj (K := K) 0 = 1728 := rfl
  have hs1 : sj (K := K) 1 = 0 := rfl
  rw [ModularPolynomialData.phi_eq_phiThree d, fibre_phiThree, Fin.prod_univ_two, hs0, hs1]
  have e3 : -(0 : K) ^ 3 + 2232 * 0 ^ 2 - 1069956 * 0 + 36864000 = -(3 * 1728) := by
    linear_combination (3351744 : K) * h11 (K := K)
  have e2 : 2232 * (0 : K) ^ 3 + 2587918086 * 0 ^ 2 + 8900222976000 * 0 + 452984832000000 = 3 * 1728 ^ 2 := by
    linear_combination (41180438458368 : K) * h11 (K := K)
  have e1 : -1069956 * (0 : K) ^ 3 + 8900222976000 * 0 ^ 2 - 770845966336000000 * 0 + 1855425871872000000000 = -(1728 ^ 3) := by
    linear_combination (168675079261559980032 : K) * h11 (K := K)
  have e0 : (0 : K) ^ 4 + 36864000 * 0 ^ 3 + 452984832000000 * 0 ^ 2 + 1855425871872000000000 * 0 = 0 := by ring
  rw [e3, e2, e1, e0]
  have b0 : (B3 1 0).toNat = 3 := by decide
  have b1 : (B3 1 1).toNat = 1 := by decide
  rw [b0, b1, C_0, C_neg, C_neg, C_mul, C_mul, C_pow, C_pow, map_ofNat C 3]
  ring

/-- **`Φ₃(1728, Y) = (Y − 1728)² Y²` and `Φ₃(0, Y) = (Y − 1728)³ Y` in characteristic `11`.** -/
theorem fibre3_sj (d : ModularPolynomialData 3) (i : Fin 2) :
    fibrePoly d.Φ (sj (K := K) i) = ∏ j, (X - C (sj (K := K) j)) ^ (B3 i j).toNat := by
  fin_cases i
  · exact fibre3_sj0 d
  · exact fibre3_sj1 d

theorem B3_nonneg (i k : Fin 2) : 0 ≤ B3 i k := by fin_cases i <;> fin_cases k <;> decide

theorem rootMult3_sj (d : ModularPolynomialData 3) (i k : Fin 2) :
    ((fibrePoly d.Φ (sj (K := K) i)).rootMultiplicity (sj k) : ℤ) = B3 i k := by
  rw [fibre3_sj, rootMult_prod_pow _ sj_injective]
  exact Int.toNat_of_nonneg (B3_nonneg i k)

end Places

/-- **FLT's supersingular Hecke matrix at `(11, 3)` is `[[2, 2], [3, 1]]` on `(1728, 0)`**, transposed. -/
theorem hecke_entry3 (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    [DecidableEq (IsLocalRing.ResidueField A)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 11]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 3).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 3).toRingHom.IsIntegral) (i k : Fin 2) :
    ssHeckeMatrixC 11 (IsLocalRing.ResidueField A) 1 3 hα hβ (placeEquiv k) (placeEquiv i) = B3 i k := by
  obtain ⟨d⟩ := nonempty_modularPolynomialData 3
  rw [RH.PastExtremal.EntryMult.entry_eq_rootMult (p := 11) (by norm_num) A hA (by norm_num) hα hβ d,
    placeEquiv_j, placeEquiv_j]
  exact rootMult3_sj d i k

open RH.ZerosBalance.Eleven in
theorem arrows3_eq_B3 (x y : Fin 2) :
    (((Finset.univ.filter fun e => src3 e = x ∧ tgt3 e = y).card : ℕ) : ℤ) = B3 x y := by
  have h := congrFun (congrFun brandt3 x) y
  beta_reduce at h
  rw [h]
  fin_cases x <;> fin_cases y <;> rfl

open RH.ZerosBalance.Eleven in
/-- **At `3` the ideal arrows at `11` are FLT's `3`-isogenies between `j = 1728` and `j = 0`**, with the matching found at `2`:
`O ↦ 1728`, `I ↦ 0`. -/
theorem classes_are_curves3 (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    [DecidableEq (IsLocalRing.ResidueField A)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 11]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 3).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 3).toRingHom.IsIntegral) :
    ∀ x y : Fin 2, (((Finset.univ.filter fun e => src3 e = x ∧ tgt3 e = y).card : ℕ) : ℤ) =
      ssHeckeMatrixC 11 (IsLocalRing.ResidueField A) 1 3 hα hβ (placeEquiv y) (placeEquiv x) := by
  intro x y
  rw [arrows3_eq_B3, hecke_entry3 A hA hα hβ x y]

end RH.ZerosBalance.Curves
