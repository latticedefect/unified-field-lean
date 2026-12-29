import Mathlib

/-!
# The `ℤ/ℓⁿ → ℚ_ℓ` passage, named

Tom, 2026-12-29: "build the universal curve for tau too". On the route from the universal curve `E → U` to a
representation `ρ` of `π₁(U)` (the input of `RH.TauWeilII.pointSum_eq_alternating`), the port supplies, at each finite level
`Λ = ℤ/ℓⁿ⁺¹`, the equivalence between finite type locally constant sheaves of `Λ`-modules and finite `Λ`-modules with a
continuous `π₁`-action (`AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafEquivalence`, Stacks 0DV5 (3)). What it
does not supply is the passage from a compatible system of such levels to one continuous `ρ : π₁ → GL_r(ℚ_ℓ)`. That step is
stated here, in matrix form, for any topological group `G`:

* `LAdicPassage ℓ G r`: every compatible system `ρₙ : G →* GL_r(ℤ/ℓⁿ⁺¹)` (open kernels; `ρₙ₊₁` reduces to `ρₙ`) is the
  reduction of one continuous `σ : G →* GL_r(ℚ_ℓ)` with entries in `ℤ_ℓ`.

It is a statement about profinite completions of matrices (`ℤ_ℓ = lim ℤ/ℓⁿ⁺¹`), with no geometry in it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeilFamily

/-- **The `ℤ/ℓⁿ → ℚ_ℓ` passage** (named input): a compatible system of representations `ρₙ : G →* GL_r(ℤ/ℓⁿ⁺¹)` with
open kernels is the reduction of one continuous `σ : G →* GL_r(ℚ_ℓ)` with entries in `ℤ_ℓ`. -/
def LAdicPassage (ℓ : ℕ) [Fact ℓ.Prime] (G : Type*) [Group G] [TopologicalSpace G] (r : ℕ) : Prop :=
  ∀ ρ : ∀ n : ℕ, G →* GL (Fin r) (ZMod (ℓ ^ (n + 1))),
    (∀ n, IsOpen ((ρ n).ker : Set G)) →
    (∀ n g, Matrix.GeneralLinearGroup.map
        (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))) (ρ (n + 1) g) = ρ n g) →
    ∃ σ : G →* GL (Fin r) ℚ_[ℓ], Continuous σ ∧
      ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j‖ ≤ 1,
        ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
          (ρ n g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j

end RH.WeilFamily
