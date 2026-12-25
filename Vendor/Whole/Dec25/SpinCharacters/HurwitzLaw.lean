import Vendor.Whole.Dec25.SpinCharacters.HurwitzMoments
import Vendor.Whole.Dec25.SpinCharacters.WeylCriterion

/-!
# The spin characters, 7: the Hurwitz angles tend to the Sato–Tate law (conditional on Ramanujan)

The mean over the `24(p + 1)` Hurwitz quaternions of norm `p` (`hurwitzMean`, `HurwitzMoments.lean`) is a family of
means in the sense of `WeylCriterion.lean` along the odd primes (`hurwitzMean_family`). Its constant has mean `1`
(`hurwitzMean_one`), and under `HurwitzRamanujan` every moment `n ≥ 1` tends to `0` (`moment_tendsto_zero`). So by
Weyl's criterion (`law_of_moments`):

**`hurwitz_satoTate`** (conditional on `HurwitzRamanujan`): for every continuous `f`,
`(1 / 24(p + 1)) ∑_{N x = p} f(θ_x) → ∫₀^π f(θ) (2/π) sin²θ dθ` as `p → ∞` through the odd primes.
**`hurwitz_satoTate_of_forms`** (conditional on `FormsRamanujan`, Deligne's bound for the eigenforms of level 2): the
same.

What this law is, against the tree's `RH.PrimeLayer.SatoTateLaw`: see `HurwitzMoments.lean`.

**Used by name.** `HurwitzMoments.lean`: `hurwitzMean`, `hurwitzMean_add`, `hurwitzMean_smul`, `abs_hurwitzMean_le`,
`hurwitzMean_one`, `moment_tendsto_zero`, `HurwitzRamanujan`, `FormsRamanujan`, `hurwitzRamanujan_of_forms`;
`WeylCriterion.lean`: `MeanFamily`, `law_of_moments`; `RH.HeckeAngleLaw.haar`.

The instances: as in Part C (grh-compact's `Classical.decEq` erased).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.SpinCharacters

open Real
open RH.HeckeAngleLaw (haar)

/-- The Hurwitz means are a family of means along the odd primes. -/
theorem hurwitzMean_family : MeanFamily hurwitzMean (fun p => p.Prime ∧ p ≠ 2) where
  add p f g := hurwitzMean_add p f g
  smul p a f := hurwitzMean_smul p a f
  bound _ hp _ _ hB := abs_hurwitzMean_le hp.1 hp.2 hB

/-- **The Hurwitz angles tend to the Sato–Tate law** (conditional on `HurwitzRamanujan`). -/
theorem hurwitz_satoTate (hR : HurwitzRamanujan) {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p →
      |hurwitzMean p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ| < ε := by
  have h := law_of_moments hurwitzMean_family (fun p hp => hurwitzMean_one hp.1 hp.2)
    (fun k hk ε hε => by
      obtain ⟨P, hP⟩ := moment_tendsto_zero (hR k hk) ε hε
      exact ⟨P, fun p hp hPp => hP p hp.1 hp.2 hPp⟩) hf
  intro ε hε
  obtain ⟨P, hP⟩ := h ε hε
  exact ⟨P, fun p hp hp2 hPp => hP p ⟨hp, hp2⟩ hPp⟩

/-- **Deligne for the eigenforms of level 2 gives the Sato–Tate law of the Hurwitz angles** (conditional on
`FormsRamanujan`). -/
theorem hurwitz_satoTate_of_forms (h : FormsRamanujan) {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p →
      |hurwitzMean p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ| < ε :=
  hurwitz_satoTate (hurwitzRamanujan_of_forms h) hf

end RH.SpinCharacters

#print axioms RH.SpinCharacters.hurwitzMean_family
#print axioms RH.SpinCharacters.hurwitz_satoTate
#print axioms RH.SpinCharacters.hurwitz_satoTate_of_forms
