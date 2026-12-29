import Vendor.Whole.Dec29.WeilFamily.UniversalSmooth
import Vendor.Whole.Dec29.WeilFamily.UniversalFibres

/-!
# Tau's tower sum over the universal curve, with smoothness proved

Tom, 2026-12-29: "build the universal curve for tau too".

* **`univSmooth_of_two_ne_zero`**: `UnivSmooth k` (`UniversalFibres.lean`) holds whenever `2 ≠ 0` in `k`
  (`smoothOfRelativeDimension_toU`, `UniversalSmooth.lean`); in particular for `ZMod p`, `p ≥ 5`.
* **`towerSum_eq_sum_sym10_H1_univ_smooth`**: `towerSum_eq_sum_sym10_H1_univ` with the smoothness input discharged; the
  inputs left are `UnivFibreCount` and `UnivFibreGeomIrred`.
* `singular_fibre_char_two`: in characteristic two the hypothesis is needed. Over `(A, B) = (0, 1)`, a point of `U`
  there (`4·0 + 27·1 = 1`), the fibre `y² = x³ + 1` has the point `(0, 1)`, which is singular: both partial
  derivatives `−3x²` and `2y` vanish at it.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry ComplexConjugate Finset
open RH.TowerCancellation RH.WeilDischarge RH.WeilHodge

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

/-- **`UnivSmooth` holds whenever `2 ≠ 0`.** -/
theorem univSmooth_of_two_ne_zero (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) : UnivSmooth k :=
  smoothOfRelativeDimension_toU k h2

theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- **The tower sum is the sum over the points of `U` of `Tr(Frob | Sym¹⁰ H¹)` of the fibres of the universal curve**,
smoothness of `E → U` now proved: only the fibre count and geometric irreducibility remain as inputs. -/
theorem towerSum_eq_sum_sym10_H1_univ_smooth {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : n ≠ 0)
    (hC : UnivFibreCount (ZMod p)) (hI : UnivFibreGeomIrred (ZMod p)) :
    (∃ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
        ∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) ∧
    ∀ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
      (∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) →
      ∃ π : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℂ,
        (∀ φ, A φ 1 = {π φ, conj (π φ)} ∧ ‖π φ‖ = √((p : ℝ) ^ n)) ∧
        (towerSum p n : ℂ) = ∑ᶠ φ, ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s) :=
  towerSum_eq_sum_sym10_H1_univ hp hn (univSmooth_of_two_ne_zero (ZMod p) (two_ne_zero_zmod hp)) hC hI

/-- **In characteristic two a fibre over `U` is singular**: over the point `(A, B) = (0, 1)` of `U`
(`4·0³ + 27·1² = 1 ≠ 0`), the fibre `y² = x³ + 1` contains `(0, 1)` and is singular there. -/
theorem singular_fibre_char_two (k : Type u) [Field k] [CharP k 2] :
    ∃ φ : Coord k →ₐ[k] k, (fibre k k φ).toAffine.Equation 0 1 ∧ ¬ (fibre k k φ).toAffine.Nonsingular 0 1 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hU : 4 * (0 : k) ^ 3 + 27 * (1 : k) ^ 2 ≠ 0 := by
    have : 4 * (0 : k) ^ 3 + 27 * (1 : k) ^ 2 = 1 + 13 * 2 := by ring
    rw [this, h2]
    simp
  refine ⟨ofPair k k ⟨(0, 1), hU⟩, ?_, ?_⟩
  · rw [fibre_ofPair, WeierstrassCurve.Affine.equation_iff']
    simp [shortW]
  · rw [fibre_ofPair, WeierstrassCurve.Affine.nonsingular_iff']
    simp [shortW, h2]

end RH.WeilFamily
