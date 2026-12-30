import Vendor.Whole.Dec30.OneRule.FifthTurn
import Vendor.Whole.Dec30.OneRule.GoldenPlane
import Vendor.Whole.Dec30.ConfinedPeak.ConfinedPeak

/-!
# The picture in one statement

Tom, 2026-12-30: "see if you can put it all in lean". `whole_picture` puts the pieces of `Rule.lean`, `FifthTurn.lean`,
`GoldenPlane.lean` and `RH.ConfinedPeak` side by side, in the order of the conversation:

1. multiplying by `φ` is adding (`phi_add`);
2. Frobenius at `p` fixes `φ` or flips it to `1 − φ`, by `p mod 5` (`phi_frobenius`);
3. a Frobenius inside Hasse's bound is a turn of size `√p` whose shadow is its trace (`hasse_is_turn`);
4. the shadow of the fifth-turn cannot tell `11` from `19`, the turn can (`shadow_cannot_tell`);
5. at 167 every operator commuting with the step at 2 has its traces in `ℤ[φ]`, exchanged by `φ ↦ 1 − φ` (`golden_traces`);
6. at every prime, light is trapped and the body at rest exactly where confinement is strongest, `s = ½`, and confinement
   ends exactly where the value is free light's, `s = 1` (`RH.ConfinedPeak.chain`).

**Triviality check.** It is a conjunction of the theorems named; it adds no mathematics. What is not in Lean: that the gauge
theory on `S³` is the four-dimensional one; that `B_p(167)` commutes with `B₂(167)` at every `p` (checked at `p = 3`); that
the waves of nature are these waves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneRule

open Real Matrix

theorem whole_picture {p : ℝ} (hp : 1 < p) {B : ℝ} (hB : 0 < B) :
    (∀ n : ℕ, goldenRatio ^ (n + 2) = goldenRatio ^ (n + 1) + goldenRatio ^ n) ∧
      (∀ (K : Type) [Field K] (q : ℕ) [Fact q.Prime] [CharP K q], q ≠ 2 → q ≠ 5 → ∀ x : K, x ^ 2 = x + 1 →
        ((q % 5 = 1 ∨ q % 5 = 4) → x ^ q = x) ∧ ((q % 5 = 2 ∨ q % 5 = 3) → x ^ q = 1 - x)) ∧
      (∀ (a : ℝ) (z : ℂ), a ^ 2 < 4 * p → z ^ 2 - a * z + p = 0 →
        z.im ≠ 0 ∧ Complex.normSq z = p ∧ z + (starRingEnd ℂ) z = a) ∧
      (zeta ^ 11 + (starRingEnd ℂ) (zeta ^ 11) = zeta ^ 19 + (starRingEnd ℂ) (zeta ^ 19) ∧ zeta ^ 11 ≠ zeta ^ 19) ∧
      (∀ T : Matrix (Fin 15) (Fin 15) ℤ, T * RH.Connect.BrandtGolden.brandt167 = RH.Connect.BrandtGolden.brandt167 * T →
        ∃ a b : ℤ, matR T *ᵥ wave (-goldenRatio) = ((a : ℝ) + b * goldenRatio) • wave (-goldenRatio) ∧
          matR T *ᵥ wave (goldenRatio - 1) = ((a : ℝ) + b * (1 - goldenRatio)) • wave (goldenRatio - 1)) ∧
      ((∀ σ : ℂ, 1 / 4 ≤ σ.re → (RH.TrappedLight.Trapped σ ↔ RH.ConfinedPeak.loopMass σ.re = 1)) ∧
        (∀ s : ℝ, 1 / 4 ≤ s → (YangMills.SurfaceGravity.velocity (p ^ s) (p ^ (1 - s)) = 0 ↔ RH.ConfinedPeak.loopMass s = 1)) ∧
        ∀ s : ℝ, 1 / 2 < s → (IsLocalMin (RH.Hysteresis.landau (RH.ConfinedPeak.loopMass s) B) 0 ↔ s < 1) ∧
          (p ^ s + p ^ (1 - s) = p + 1 ↔ s = 1)) := by
  obtain ⟨c1, c2, -, c4⟩ := RH.ConfinedPeak.chain hp hB
  obtain ⟨s1, s2, s3, -, -⟩ := shadow_cannot_tell.{0}
  refine ⟨phi_add, fun K _ q _ _ h2 h5 x hx => phi_frobenius q h2 h5 hx, fun a z ha hz => hasse_is_turn ha hz,
    ⟨s1, ?_⟩, golden_traces, c1, c2, fun s hs => ⟨(c4 s hs).1, (c4 s hs).2.2⟩⟩
  rw [s2, s3]
  intro h
  have : zeta.im = -zeta.im := by conv_rhs => rw [h]; simp
  linarith [zeta_im_pos]

end RH.OneRule
