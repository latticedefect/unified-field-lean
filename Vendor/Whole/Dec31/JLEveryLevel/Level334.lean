import Vendor.Whole.Dec31.JLEveryLevel.EveryLevel
import Vendor.Whole.Dec31.ThesisCh5.VacuumPrime
import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_ssCountFormula_of_ssPlaces
import Vendor.FLT.Theorems.Thm_ModularCurve_dedekindPsi_prime
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_finite
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The Eichler order of level 2 at 167: 42 supersingular places, `S₂(Γ₀(334))` of dimension 41, and Jacquet–Langlands

Thesis chapter 5, item 236: "`BrandtModule(167, 2)` (the Eichler order of level 2) has dimension 42 = 1 + 28 + 13".

The class set of an Eichler order of level 2 in the quaternion algebra ramified at 167 and `∞` is, in the FLT tree, the
supersingular locus of `X₀(2)` mod 167 (`ssPlaces 167 2 κ`; FLT's `QuaternionAlgebra.IsEichlerOrder` is the order-side definition).

* **`card_places`**: there are exactly **42** such places (FLT's `card_eq_ssCountFormula_of_ssPlaces`: the Eichler mass
  `166 · ψ(2)/12 = 83/2` plus the elliptic correction `(2 − ν₂(167)) ν₂(2)/4 = 1/2`).
* **`dim_334`**: `dim S₂(Γ₀(334)) = 41`, so `42 = 1 + 41` (the constants and the cusp forms), and **`split_334`**:
  `41 = 2 · 14 + 13` with `14 = dim S₂(Γ₀(167))`: two old copies of level 167 and thirteen dimensions new at 334.
* **`jl_334`**: every real eigenvalue of the level-2 supersingular Hecke matrix at a prime `ℓ ≠ 167`, on a vector of sum zero, is
  an eigenvalue of `T_ℓ` on `S₂(Γ₀(334))`, and at `ℓ = 2` of `U₂` (`RH.JLEveryLevel.jl_every_level_real`).

**On the thesis's eigenvalues.** Sage's `BrandtModule(167, 2).hecke_matrix(2)` has characteristic polynomial
`(x − 5)(x − 1)⁶(x + 1)⁷(x² − 3x + 1)(x² + 5x + 5)·(two factors of degree 12)` (run 12-31): the thesis's "5 (Eisenstein), `a_f ± 2`
on the old part, `±1` with multiplicities (6, 7)". The `(6, 7)` is `U₂` on the newforms of level 334 (Sage: `(x − 1)⁶(x + 1)⁷`).
The old-part values `a_f ± 2` and the 5 are Sage's normalisation of the operator at `2 ∣ N`, not `U₂`: on the old part `U₂` has
the roots of `x² − a_f x + 2`. FLT's matrix at `ℓ = 2` is the one that `jl_334` pairs with `U₂`. So the item's dimension count is
proved here, and its eigenvalue list is Sage's normalisation; the `U₂` form of it is what the Lean pairs.

**Not here.** The spectrum of the level-2 matrices themselves (the `1 + 28 + 13` as eigenvalue multiplicities), which needs the
converse of `jl_334`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JLEveryLevel

open ModularCurve RH.ThesisCh5.VacuumPrime
open scoped Matrix

theorem nuTwo_two : nuTwo 2 = 1 := by rw [nuTwo, nu_card]; decide
theorem nuThree_two : nuThree 2 = 0 := by rw [nuThree, nu_card]; decide
theorem nuTwo_167 : nuTwo 167 = 0 := by rw [nuTwo, nu_card]; decide
theorem nuThree_167 : nuThree 167 = 0 := by rw [nuThree, nu_card]; decide

/-- **The Eichler mass count at level 2 and `p = 167` is 42.** -/
theorem ssCount_2_167 : ssCountFormula 2 167 = 42 := by
  rw [ssCountFormula, eichlerMass, dedekindPsi_prime (by norm_num), nuTwo_two, nuThree_two, nuTwo_167, nuThree_167]
  norm_num

/-- **42 supersingular places of `X₀(2)` mod 167**: the class number of the Eichler order of level 2. -/
theorem card_places (κ : Type) [Field κ] [CharP κ 167] [IsAlgClosed κ] [DecidableEq κ]
    [Fintype ↥(ssPlaces 167 2 κ)] :
    Fintype.card ↥(ssPlaces 167 2 κ) = 42 := by
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have h := card_eq_ssCountFormula_of_ssPlaces 167 2 (by norm_num) κ (ssPlaces 167 2 κ).toFinset
    (fun w => Set.mem_toFinset)
  rw [ssCount_2_167, Set.toFinset_card] at h
  exact_mod_cast h

theorem nuTwo_334 : nuTwo 334 = 0 := by rw [nuTwo, nu_card]; decide
theorem nuThree_334 : nuThree 334 = 0 := by rw [nuThree, nu_card]; decide
theorem cusps_334 : cuspCount 334 = 4 := by decide +kernel

theorem psi_334 : dedekindPsi 334 = 504 := by
  have hsq : Squarefree (2 * 167 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).2 ⟨Nat.prime_two.squarefree, (by norm_num : Nat.Prime 167).squarefree⟩
  rw [show (334 : ℕ) = 2 * 167 from rfl, dedekindPsi_of_squarefree hsq,
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  rfl

/-- **`g(X₀(334)) = 41`**: `1 + 504/12 − 0 − 0 − 4/2`. -/
theorem genus_334 : genusFormula 334 = 41 := by
  rw [genusFormula, psi_334, nuTwo_334, nuThree_334, cusps_334]; norm_num

/-- **`dim S₂(Γ₀(334)) = 41`.** -/
theorem dim_334 : Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 334) 2) = 41 := by
  have h := CuspForm.finrank_gamma0_weight_two_eq_genusFormula 334
  rw [genus_334] at h
  exact_mod_cast h

/-- **`42 = 1 + 41` and `41 = 2 · 14 + 13`**: the places are the constants and the cusp forms of level 334, and these are two
old copies of level 167 and thirteen new dimensions. -/
theorem split_334 (κ : Type) [Field κ] [CharP κ 167] [IsAlgClosed κ] [DecidableEq κ]
    [Fintype ↥(ssPlaces 167 2 κ)] :
    Fintype.card ↥(ssPlaces 167 2 κ) = 1 + Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 334) 2) ∧
      Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 334) 2) =
        2 * Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2) + 13 := by
  rw [card_places κ, dim_334, cusp_dims.1]
  exact ⟨rfl, rfl⟩

open ModularCurve in
/-- **Jacquet–Langlands for the Eichler order of level 2 at 167**: every real eigenvalue of its Brandt matrix at a prime
`ℓ ≠ 167` on a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(334))`, of `U₂` at `ℓ = 2`. -/
theorem jl_334 (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 167)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 167 2 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces 167 2 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓ : (ℓ : ℕ) ≠ 167) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 2 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 2 ℓ).toRingHom.IsIntegral)
    (v : ↥(ssPlaces 167 2 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℝ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC 167 (IsLocalRing.ResidueField A) 2 ℓ hα hβ).map (Int.cast : ℤ → ℂ)) *ᵥ v = (μ : ℂ) • v) :
    Module.End.HasEigenvalue (heckeOp (2 * 167) ℓ) (μ : ℂ) :=
  jl_every_level_real 167 (by norm_num) 2 (by norm_num) A hA ℓ hℓ hα hβ v μ hv hsum hev

end RH.JLEveryLevel
