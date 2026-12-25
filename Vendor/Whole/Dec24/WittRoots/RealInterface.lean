import Vendor.Whole.Dec24.WittRoots.Interface
import Vendor.Whole.Dec24.D16Rung.Reciprocity

/-!
# WittRoots over ℝ: the statements for `IsGenusOfLattices` at rank 16

`RH.GlobalShtuka.IsGenusOfLattices` (`Vendor/Whole/Dec15/GlobalShtuka/GlobalShtuka.lean`) asks for the genus of the actual
lattices of `ℝⁿ` (carrier `Fin n → ℝ`, dot product, form `½ x · y`). At rank 16 its pieces taken here
(Tom: "yes take Witt over ℝ and the aut orders"):

* `WittR`: every even unimodular lattice of `ℝ¹⁶` with 480 roots is isometric to `E8 ⊕ E8` or `D16⁺` (the root data of the
  real theta series is `RH.WittSixteen.rootDataR_of_evenUnimodular`, another job);
* `NotIsoR`: `E8 ⊕ E8` and `D16⁺` are not isometric;
* `AutE8E8`, `AutD16`: their isometry groups have orders `2 · 696729600²` and `2¹⁵ · 16!`.

The models are the real points of the rational lattices `latA H2`, `latA d16Gen`. `EvenUnimodR`, `IsometricR` and `autCard`
are `RH.GlobalShtuka.IsEvenUnimodular`, `RH.GlobalShtuka.Isometric` and the `aut` clause of `IsGenusOfLattices` at
`n = 16`, written out here because importing `GlobalShtuka` makes `Classical.decEq` an instance, which stops `decide`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix

/-- `ℚ¹⁶ → ℝ¹⁶`. -/
noncomputable def realOf : (Fin 16 → ℚ) →+ (Fin 16 → ℝ) :=
  AddMonoidHom.compLeft (Rat.castHom ℝ).toAddMonoidHom (Fin 16)

theorem realOf_apply (x : Fin 16 → ℚ) (i : Fin 16) : realOf x i = (x i : ℝ) := rfl

/-- `E8 ⊕ E8` in `ℝ¹⁶`: the real points of `latA H2`. -/
noncomputable def e8e8R : AddSubgroup (Fin 16 → ℝ) := (RH.D16Rung.latA RH.D16Rung.H2).map realOf

/-- `D16⁺` in `ℝ¹⁶`: the real points of `latA d16Gen`. -/
noncomputable def d16R : AddSubgroup (Fin 16 → ℝ) := (RH.D16Rung.latA RH.CodeLadder.d16Gen).map realOf

/-- `RH.GlobalShtuka.IsEvenUnimodular` at `n = 16`. -/
def EvenUnimodR (L : AddSubgroup (Fin 16 → ℝ)) : Prop :=
  (∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) ∧ ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L

/-- `RH.GlobalShtuka.Isometric` at `n = 16`. -/
def IsometricR (L₁ L₂ : AddSubgroup (Fin 16 → ℝ)) : Prop :=
  ∃ g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
    L₂ = L₁.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))

/-- The order of the isometry group of `L`, as in the `aut` clause of `IsGenusOfLattices`. -/
noncomputable def autCard (L : AddSubgroup (Fin 16 → ℝ)) : ℕ :=
  Nat.card {g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ) //
    (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ L.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) = L}

/-- The roots of a lattice of `ℝ¹⁶`: its vectors with `x · x = 4` (as `RH.WittSixteen.rootsOfR`). -/
def rootsR (L : AddSubgroup (Fin 16 → ℝ)) : Set (Fin 16 → ℝ) := {r | r ∈ L ∧ r ⬝ᵥ r = 4}

/-! ## The statements -/

/-- **Witt over ℝ** (target of `WittReal.lean`). -/
def WittR : Prop :=
  ∀ L : AddSubgroup (Fin 16 → ℝ), EvenUnimodR L → (rootsR L).Finite → (rootsR L).ncard = 480 →
    IsometricR L e8e8R ∨ IsometricR L d16R

/-- **The two classes differ** (target of `AutD16.lean`). -/
def NotIsoR : Prop := ¬ IsometricR e8e8R d16R

/-- **`|Aut(E8 ⊕ E8)| = 2 · 696729600²`** (target of `AutE8.lean`). -/
def AutE8E8 : Prop := autCard e8e8R = 2 * 696729600 ^ 2

/-- **`|Aut(D16⁺)| = 2¹⁵ · 16!`** (target of `AutD16.lean`). -/
def AutD16 : Prop := autCard d16R = 2 ^ 15 * Nat.factorial 16

end RH.WittRoots
