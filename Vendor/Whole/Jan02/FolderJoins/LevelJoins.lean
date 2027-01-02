import Vendor.Whole.Jan02.FolderJoins.RamanujanLevel
import Vendor.Whole.Jan02.FolderJoins.NetworkOpen
import Vendor.Whole.Dec27.PastExtremal.Root
import Vendor.Whole.Jan01.NetworkTrees.MassTrees

/-!
# The networks of every level: a root of the one statement, trees divisible by the mass, no bottleneck

`RH.FolderJoins.ramanujan_level` (Ramanujan's bound on the supersingular places of `X₀(L)` mod `p`, `p ∤ L`, at every prime `ℓ ∤ Lp`) put into
the three theorems that had it at level 1 only.

* **`level_root`**: the step is a root of the one statement, `RH.PastExtremal.Step.Root` (`every_level_root` at `L = 1`).
* **`trees_level`**: the numerator of the mass `Σ 1/width` divides the rooted spanning trees (`RH.NetworkTrees.trees_every_level` at `L = 1`).
* **`level_sends_out`**: curves with at most half the mass have at least `(√ℓ − 1)²/2` times their mass of `ℓ`-isogenies to the others, with a
  constant that sees neither `p` nor `L` (`every_level_sends_out` at `L = 1`).

No hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FolderJoins

open ModularCurve YangMills

variable (p : ℕ) (hp : p.Prime) (L : ℕ) [NeZero L] (hpL : ¬ p ∣ L) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
  [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
  [DecidableEq ↥(ssPlaces p L (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) (hℓL : ¬ (ℓ : ℕ) ∣ L)
  [NeZero (ℓ : ℕ)]

include hp hpL hA hℓp hℓL

/-- **The network of every level is a root of the one statement.** -/
theorem level_root :
    ∃ F : HalfStepFamily ↥(ssPlaces p L (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧
      (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ L ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ L ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p L i.1 : ℝ)) ∧ (RH.PastExtremal.brandtStep F).Root := by
  obtain ⟨F, h1, h2, h3, h4⟩ := ramanujan_level p hp L hpL A hA ℓ hℓp hℓL
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ L ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ L ℓ)
  exact ⟨F, h1, h2, h3, RH.PastExtremal.brandt_root F h4⟩

/-- **At every level the mass divides the trees.** -/
theorem trees_level (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p L (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hαc hβc j i) ∧
      (∑ i : ↥(ssPlaces p L (IsLocalRing.ResidueField A)), (1 : ℚ) / placeWidthChar p L i.1).num ∣
        ∑ j, RH.NetworkTrees.treeCount (Matrix.of fun i j => (F.count i j : ℤ)) j := by
  obtain ⟨F, hq, hc, hm, -⟩ := ramanujan_level p hp L hpL A hA ℓ hℓp hℓL hαc hβc
  refine ⟨F, hq, hc, ?_⟩
  have hw : ∀ i : ↥(ssPlaces p L (IsLocalRing.ResidueField A)), (0 : ℝ) < placeWidthChar p L i.1 := fun i => by
    have := F.mass_pos i
    rw [hm i] at this
    exact one_div_pos.mp this
  have hrec : ∀ i j : ↥(ssPlaces p L (IsLocalRing.ResidueField A)),
      (Matrix.of fun i j => (F.count i j : ℤ)) i j * (placeWidthChar p L j.1 : ℕ) =
        (Matrix.of fun i j => (F.count i j : ℤ)) j i * (placeWidthChar p L i.1 : ℕ) := by
    intro i j
    have h := F.balance i j
    rw [hm i, hm j, one_div_mul_eq_div, one_div_mul_eq_div, div_eq_div_iff (hw i).ne' (hw j).ne'] at h
    simp only [Matrix.of_apply]
    exact_mod_cast h
  have hrow : ∀ i : ↥(ssPlaces p L (IsLocalRing.ResidueField A)),
      ∑ k, (Matrix.of fun i j => (F.count i j : ℤ)) i k = ((F.q + 1 : ℕ) : ℤ) := fun i => by
    simp only [Matrix.of_apply]
    exact_mod_cast F.ward i
  exact RH.NetworkTrees.massNum_dvd_trees (fun i : ↥(ssPlaces p L (IsLocalRing.ResidueField A)) => placeWidthChar p L i.1)
    (fun i => by exact_mod_cast hw i) _ _ hrow hrec

/-- **No bottleneck at any level**, with a constant that sees neither `p` nor `L`. -/
theorem level_sends_out (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (S : Finset ↥(ssPlaces p L (IsLocalRing.ResidueField A)))
    (hS : 2 * ∑ i ∈ S, 1 / (placeWidthChar p L i.1 : ℝ) ≤
      ∑ i : ↥(ssPlaces p L (IsLocalRing.ResidueField A)), 1 / (placeWidthChar p L i.1 : ℝ)) :
    (√((ℓ : ℕ) : ℝ) - 1) ^ 2 / 2 * ∑ i ∈ S, 1 / (placeWidthChar p L i.1 : ℝ) ≤
      ∑ i ∈ S, ∑ j ∈ Sᶜ, 1 / (placeWidthChar p L i.1 : ℝ) * (ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hαc hβc j i : ℝ) := by
  obtain ⟨F, hq, hc, hm, hR⟩ := ramanujan_level p hp L hpL A hA ℓ hℓp hℓL hαc hβc
  have h := network_sends_out F hR S (by simpa only [hm] using hS)
  have hc' : ∀ i j, (F.count i j : ℝ) = (ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hαc hβc j i : ℝ) := fun i j => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (hc i j)
  simpa only [hm, hc', hq] using h

end RH.FolderJoins

#print axioms RH.FolderJoins.level_root
#print axioms RH.FolderJoins.trees_level
#print axioms RH.FolderJoins.level_sends_out
