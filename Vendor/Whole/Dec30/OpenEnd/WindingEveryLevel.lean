import Vendor.Whole.Dec30.OpenEnd.WindingFamily
import Vendor.Whole.Dec23.FltInputs.EveryLevel

/-!
# At every prime level the walls of the supersingular Hecke family are at `σ = 0`, `½`, `1`

Tom, 2026-12-30: "Every level", "Wire the winding to ramanujan_every_level: walls only at 0, ½, 1 at every prime level".

`RH.FltInputs.ramanujan_every_level` gives, for every prime `p`, every valuation ring of `ℚ̄` over `p` and every prime `ℓ ≠ p`, a
half-step family on the supersingular places of level 1 mod `p` whose counts are the transposed supersingular Hecke matrix at `ℓ`
and which satisfies the Ramanujan bound, with no FLT hypothesis. `RH.OpenEnd.WindingFamily.mode_walls` turns the bound into walls.

* **`every_level_walls`**: at every prime level, every eigenvalue `λ` of the Hecke family at `ℓ` is the vacuum's `ℓ + 1`, whose
  Ihara factor winds `2, 1, 0` round `|u| = ℓ^{−σ}` with walls at `σ = 0` and `σ = 1`, or its factor winds `2` for `σ < ½` and `0`
  for `σ > ½`.

**What it teaches.** The three integer jumps of Tom's paper at 167 (`RH.OpenEnd.Winding.cusp_winding`, `photon_walls`) hold at every
prime level and for every Hecke operator prime to it, unconditionally: the vacuum walls the strip at its edges, every other mode
jumps at the critical line.

**Triviality check.** A corollary: the every-level Ramanujan theorem and `mode_walls`, joined by name. Not here: the zeros of `ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.WindingEveryLevel

open ModularCurve RH.OpenEnd.Winding RH.OpenEnd.WindingFamily

/-- **At every prime level the walls are at `0`, `½` and `1`.** -/
theorem every_level_walls (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      ∀ (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ), u ≠ 0 → (∀ i, hop F u i = lam * u i) →
        (lam = ((ℓ : ℕ) : ℝ) + 1 ∧ ∀ σ : ℝ, σ ≠ 0 → σ ≠ 1 →
            wind (iharaLog ((ℓ : ℕ) : ℝ) lam) (((ℓ : ℕ) : ℝ) ^ (-σ)) =
              (if σ < 0 then 1 else 0) + (if σ < 1 then 1 else 0)) ∨
          ∀ σ : ℝ, σ ≠ 1 / 2 → wind (iharaLog ((ℓ : ℕ) : ℝ) lam) (((ℓ : ℕ) : ℝ) ^ (-σ)) = if σ < 1 / 2 then 2 else 0 := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  refine ⟨F, hq, hc, fun u lam hne he => ?_⟩
  have h := mode_walls F hR (by rw [hq]; exact ℓ.prop.one_lt) hne he
  rw [hq] at h
  exact h

end RH.OpenEnd.WindingEveryLevel
