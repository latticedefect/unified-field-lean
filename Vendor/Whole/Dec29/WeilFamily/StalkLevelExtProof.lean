import Vendor.Whole.Dec29.WeilFamily.StalkLevelWiring
import Vendor.Whole.Dec29.WeilFamily.TowerOrbits

/-!
# `τ`'s monodromy with its Frobenius traces and determinants, from the degree-zero comparison

Tom, 2026-12-29: "build the universal curve for tau too".

`StalkLevelWiring.lean` proves `StalkLevelExt p ℓ h2 hℓ` from one named statement in degree zero,
`DegreeZeroFrobenius p`: proper base change for `toU_*` at `ȳ` in degree zero, with the Frobenius (Tags 0A3T and
03ST in degree zero). Degree one is not assumed: it is derived (`DegreeOne.lean`, dimension shifting).

* **`stalkLevelExt_of_degreeZero`**: `StalkLevelExt` for `p ≥ 5`, `ℓ ≠ p`.
* **`exists_monodromy_rep_frobenius_of_degreeZero`**: the continuous `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` of `τ`'s
  universal curve has `Tr σ(F_y) = a_{E_y}` and `det σ(F_y) = #κ(y)` at every closed point.
* **`towerSum_eq_pointSum_sym10_of_degreeZero`**: `towerSum p N` is the point side of the trace formula on `U` for
  `Sym¹⁰ σ`, the traces and determinants discharged.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
open RH.TowerCancellation RH.LefschetzTau

namespace RH.WeilFamily

variable (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]

/-- **`StalkLevelExt` for `p ≥ 5`, `ℓ ≠ p`, from the degree-zero comparison.** -/
theorem stalkLevelExt_of_degreeZero (hp : 5 ≤ p) (hℓp : ℓ ≠ p) (H : DegreeZeroFrobenius p) :
    StalkLevelExt p ℓ (two_ne_zero_zmod_of_five_le hp) (ell_ne_zero_zmod hℓp) :=
  stalkLevelExt_of_degreeZeroFrobenius p ℓ _ _ hℓp H

/-- **The monodromy of `τ`'s universal curve with its Frobenius traces and determinants**, from the degree-zero
comparison: the continuous `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` of `exists_monodromy_rep_univ` has `Tr σ(F_y) = a_{E_y}` and
`det σ(F_y) = #κ(y)` at every closed point `y` of `U_{𝔽_p}`, `p ≥ 5`, `ℓ ≠ p`. -/
theorem exists_monodromy_rep_frobenius_of_degreeZero (hp : 5 ≤ p) (hℓp : ℓ ≠ p) (H : DegreeZeroFrobenius p)
    (x : GeometricPoint (UBase (ZMod p))) :
    ∃ σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      MonodromyFrobeniusTrace p ℓ x σ ∧
      ∀ y : closedPoints (UBase (ZMod p)),
        (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
          ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]) :=
  exists_monodromy_rep_frobenius_of_stalkLevelExt p ℓ _ _ hℓp (stalkLevelExt_of_degreeZero p ℓ hp hℓp H) x

/-- **The tower sum is the point side of the trace formula for `Sym¹⁰ σ`, traces and determinants discharged**:
from the degree-zero comparison, for `p ≥ 5`, `ℓ ≠ p`, there is a continuous `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` (the
monodromy of `τ`'s universal curve) such that for every `ρ` with character `Sym¹⁰ σ` and `N ≥ 1`,
`towerSum p N = pointSum ℓ (UToSpec 𝔽_p) x ρ N` (`towerSum_eq_pointSum_sym10_orbits`). -/
theorem towerSum_eq_pointSum_sym10_of_degreeZero (hp : 5 ≤ p) (hℓp : ℓ ≠ p) (H : DegreeZeroFrobenius p)
    (x : GeometricPoint (UBase (ZMod p))) :
    ∃ σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      ∀ {r : ℕ} (ρ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin r) ℚ_[ℓ]),
        (∀ g, (ρ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace = sym10Char p ℓ x σ g) →
        ∀ N : ℕ, 1 ≤ N →
          ((towerSum p N : ℤ) : ℚ_[ℓ]) = RH.TauWeilII.pointSum ℓ (UToSpec (ZMod p)) x ρ N := by
  obtain ⟨σ, hc, htr, hdet⟩ := exists_monodromy_rep_frobenius_of_degreeZero p ℓ hp hℓp H x
  exact ⟨σ, hc, fun ρ hρ N hN => towerSum_eq_pointSum_sym10_orbits p ℓ x σ hp htr hdet ρ hρ N hN⟩

end RH.WeilFamily
