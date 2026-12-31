import Vendor.Whole.Dec30.ThesisCh5.Family
import Vendor.Whole.Dec23.FltInputs.EveryLevel

/-!
# Chapter 5 at every prime level

Tom, 2026-12-30: "see what we need and see how it builds in the tree more elegantly".

`RH.FltInputs.ramanujan_every_level` gives, at every prime level `p` and every prime `ℓ ≠ p`, a half-step family on the
supersingular places with `q = ℓ`, the supersingular Hecke matrix as its counts, and `F.Ramanujan`. `Family.lean` turns
`F.Ramanujan` into chapter 5's statements. This file is that one step: at every prime level the photon condenses first by
`(√ℓ − 1)²/(ℓ + 1)`, and no other mode condenses at a real hopping.

This is the only chapter 5 file that needs the FLT every-level chain, about 9 GB of compiled modules. `Family.lean` and the 167
instance are about 2 GB.

**Used by name.** `RH.FltInputs.ramanujan_every_level`; `photon_first_family`, `family_never_condenses`.

**Triviality check.** A corollary: the every-level Ramanujan theorem and the family statements, joined by name.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh5

open ModularCurve RH.OpenEnd

/-- **At every prime level the photon condenses first and no other mode condenses at a real hopping.** -/
theorem photon_first_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      ∀ (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ), u ≠ 0 → (∀ i, WindingFamily.hop F u i = lam * u i) →
        lam ≠ ((ℓ : ℕ) : ℝ) + 1 →
          ((√((ℓ : ℕ) : ℝ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1) ≤ 1 - lam / (((ℓ : ℕ) : ℝ) + 1)) ∧
            ∀ t : ℝ, 0 ≤ 1 - lam * hop ((ℓ : ℕ) : ℝ) t := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  refine ⟨F, hq, hc, fun u lam hne he hl => ?_⟩
  have hl' : lam ≠ (F.q : ℝ) + 1 := by rw [hq]; exact hl
  have h1 := (photon_first_family F hR (by rw [hq]; exact ℓ.2.one_lt) hne he hl').1
  have h2 := family_never_condenses F hR (by rw [hq]; exact ℓ.2.pos) hne he hl'
  rw [hq] at h1 h2
  exact ⟨h1, h2⟩

end RH.ThesisCh5
