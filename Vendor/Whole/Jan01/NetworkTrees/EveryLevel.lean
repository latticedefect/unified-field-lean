import Vendor.Whole.Jan01.NetworkTrees.MassTrees
import Vendor.Whole.Dec23.FltInputs.EveryLevel

/-!
# The spanning trees of the supersingular network at every prime level

On the tree's network at every prime `p` and every prime `ℓ ≠ p` (`RH.FltInputs.ramanujan_every_level`, no FLT hypothesis:
the half-step family on the supersingular places of level 1 mod `p`, counts the supersingular Hecke matrix
`ssHeckeMatrixC`, masses `1/placeWidthChar`, `ward`: `ℓ + 1` out of every place, `balance`: detailed balance), the
numerator of the mass `Σ 1/width` divides the number of rooted spanning trees of the `ℓ`-isogeny network
(**`trees_every_level`**, by `massNum_dvd_trees`).

**Not here.** `Σ 1/width = (p − 1)/12` on the places (Eichler's mass, in the tree on the quaternion side,
`RH.EichlerTrace.mass_formula`); with it the numerator is Mazur's `numerator((p − 1)/12)`, as at 167 (`Mazur167`).
-/

set_option autoImplicit false

open ModularCurve

namespace RH.NetworkTrees

/-- **At every prime level the mass divides the trees.** -/
theorem trees_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∑ i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), (1 : ℚ) / placeWidthChar p 1 i.1).num ∣
        ∑ j, treeCount (Matrix.of fun i j => (F.count i j : ℤ)) j := by
  obtain ⟨F, hq, hc, hm, -⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  refine ⟨F, hq, hc, ?_⟩
  have hw : ∀ i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), (0 : ℝ) < placeWidthChar p 1 i.1 := fun i => by
    have := F.mass_pos i
    rw [hm i] at this
    exact one_div_pos.mp this
  have hrec : ∀ i j : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), (Matrix.of fun i j => (F.count i j : ℤ)) i j * (placeWidthChar p 1 j.1 : ℕ) =
      (Matrix.of fun i j => (F.count i j : ℤ)) j i * (placeWidthChar p 1 i.1 : ℕ) := by
    intro i j
    have h := F.balance i j
    rw [hm i, hm j, one_div_mul_eq_div, one_div_mul_eq_div, div_eq_div_iff (hw i).ne' (hw j).ne'] at h
    simp only [Matrix.of_apply]
    exact_mod_cast h
  have hrow : ∀ i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), ∑ k, (Matrix.of fun i j => (F.count i j : ℤ)) i k = ((F.q + 1 : ℕ) : ℤ) := fun i => by
    simp only [Matrix.of_apply]
    exact_mod_cast F.ward i
  exact massNum_dvd_trees (fun i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) => placeWidthChar p 1 i.1) (fun i => by exact_mod_cast hw i) _ _ hrow hrec

end RH.NetworkTrees
