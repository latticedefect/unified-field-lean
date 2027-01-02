import Vendor.Whole.Jan02.FolderJoins.NetworkOpen
import Vendor.Whole.Dec23.FltInputs.EveryLevel

/-!
# No supersingular network has a bottleneck, with one constant for every prime level

`RH.FolderJoins.network_sends_out` on the Fermat tree's networks (`RH.FltInputs.ramanujan_every_level`), no hypothesis.

* **`every_level_sends_out`**: at every prime `p` and every prime `ℓ ≠ p`, a set of supersingular curves with at most half the mass has at least
  `(√ℓ − 1)²/2` times its mass of `ℓ`-isogenies to the curves outside it. The constant does not see `p`, so it is the same for every size of
  network: what `RH.Bottleneck.uniformGap_iff_noBottleneck` asks of the lattice at every volume.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FolderJoins

open YangMills ModularCurve

/-- **No bottleneck at any prime level.** -/
theorem every_level_sends_out (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (S : Finset ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)))
    (hS : 2 * ∑ i ∈ S, 1 / (placeWidthChar p 1 i.1 : ℝ) ≤ ∑ i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), 1 / (placeWidthChar p 1 i.1 : ℝ)) :
    (√((ℓ : ℕ) : ℝ) - 1) ^ 2 / 2 * ∑ i ∈ S, 1 / (placeWidthChar p 1 i.1 : ℝ) ≤
      ∑ i ∈ S, ∑ j ∈ Sᶜ, 1 / (placeWidthChar p 1 i.1 : ℝ) * (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ j i : ℝ) := by
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hα hβ
  have h := network_sends_out F hR S (by simpa only [hm] using hS)
  have hc' : ∀ i j, (F.count i j : ℝ) = (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ j i : ℝ) := fun i j => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (hc i j)
  simpa only [hm, hc', hq] using h

end RH.FolderJoins

#print axioms RH.FolderJoins.every_level_sends_out
