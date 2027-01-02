import Mathlib
import Vendor.Nov01.E8Fold
import Vendor.Whole.Dec30.ThesisCh8.Roots
import Vendor.Whole.Dec26.LightCoupling.OneUnit
import Vendor.Whole.Dec31.ThesisCh6.Wires2
import Vendor.Whole.Dec31.ThesisCh4.PhiIdentities
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins3
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 6 (September text, α from the 167 network): the last wires — one line each

* **The resolvent as shares** (item 10): `Σ_k σ_k/β^k = β Σ_i 1/(β − λ_i) − 15` (`OneUnit.steps_eq_shares`).
* **The temperature coordinate** (item 11): `q^s + q^{1−s} = 2√q cosh((2s − 1)η_q)`, and the α domain `1/(q^s + q^{1−s}) <
  1/(q + 1)` is exactly `s > 1` (`GapSurvival.spectral_rapidity`, `alpha_domain_spectral`).
* **The cavity as a Hecke trace** (item 19): `tr T₆₄ = tr p₆(B) = 144` (`GapSurvival.trace_p6_two`).
* **The E₈ fourth moment** (item 27): `Σ_β (α·β)⁴ = 144` at every root, with no Brandt input (`ThesisCh8.fourth_moment`).
* **The golden identities** (items 31, 38, 39, 40, 125): `(q − φ²)(q − ψ²) = q² − 3q + 1`; `tan²(Wick) − tan²(magic) = 1/φ`;
  `cos²θ_W = (3 − φ)/5`; `1/φ + 1/φ² = 1`; the `[111]` odds `2 + √3` (`ThesisCh4`).
* **Newton on the walk counts** (item 57): the Faddeev–LeVerrier list on `σ₁ … σ₁₅` ends in `det B₂(167) = −27`
  (`Framework.Brandt.det167_from_walkCounts`, on `NewtonBridge`).
* **The golden operator on E₈** (item 97): `G² + G − 1 = 0` for `G = C⁶ + C²⁴` (`E8Fold.goldE8_golden_vendored`).
* **214 = 2·107** (item 145, `ThesisCh4.Phi.i144`).

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test.
-/

namespace RH.ThesisCh6.Wires3

open Real Matrix

/-- **Item 10: the resolvent as shares.** -/
theorem steps_shares {β : ℝ} (hβ : 3 < β) :
    RH.DressedLight.steps β = β * ∑ i, 1 / (β - RH.GapSurvival.spec167 i) - 15 :=
  RH.OneUnit.steps_eq_shares hβ

/-- **Item 11: the temperature coordinate and the α domain.** -/
theorem temperature {q : ℝ} (hq : 1 < q) :
    (∀ s : ℝ, q ^ s + q ^ (1 - s) = 2 * √q * cosh ((2 * s - 1) * RH.BoostRotation.rapidity q)) ∧
      ∀ s : ℝ, 1 / 2 ≤ s → (1 / (q ^ s + q ^ (1 - s)) < 1 / (q + 1) ↔ 1 < s) :=
  ⟨fun s => RH.GapSurvival.spectral_rapidity (by linarith) s, fun _ hs => RH.GapSurvival.alpha_domain_spectral hq hs⟩

/-- **Item 19: the cavity is the Hecke trace `tr T₆₄ = 144`.** -/
theorem cavity_hecke : (RH.GapSurvival.heckeMat (2 : ℤ) RH.Thesis.Framework.Brandt.B167 6).trace = 144 :=
  RH.GapSurvival.trace_p6_two

/-- **Item 27: the E₈ fourth moment 144 at every root.** -/
theorem e8_fourth {x : Fin 8 → ℤ} (hx : x ∈ RH.Thesis.PackingE8.e8RootsDbl) :
    ∑ y ∈ RH.Thesis.PackingE8.e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 4 = 144 :=
  RH.ThesisCh8.fourth_moment hx

/-- **Items 31, 38, 39, 40, 125: the golden identities.** -/
theorem golden_identities :
    (∀ q : ℝ, (q - goldenRatio ^ 2) * (q - goldenConj ^ 2) = q ^ 2 - 3 * q + 1) ∧
      goldenRatio ^ 2 - √2 ^ 2 = goldenRatio⁻¹ ∧ 1 / (1 + goldenRatio ^ 2) = (3 - goldenRatio) / 5 ∧
      goldenRatio⁻¹ + (goldenRatio ^ 2)⁻¹ = 1 ∧ (1 + 1 / √3) / (1 - 1 / √3) = 2 + √3 :=
  ⟨RH.ThesisCh4.norm_q_sub_phi_sq, RH.ThesisCh4.wick_magic_gap, RH.ThesisCh4.Phi.i110', RH.ThesisCh4.golden_partition,
    RH.ThesisCh4.Phi.i126⟩

/-- **Item 57: Newton's recursion on the walk counts gives `det B₂(167) = −27`.** -/
theorem newton_det : (RH.WalkCounts.elemList RH.Thesis.Framework.Brandt.walkCounts167).getLast! = -27 :=
  RH.Thesis.Framework.Brandt.det167_from_walkCounts

/-- **Item 97: the golden operator on E₈**, `G = C⁶ + C²⁴` with `G² + G − 1 = 0`. -/
theorem golden_e8 : RH.Connect.E8Fold.goldE8 * RH.Connect.E8Fold.goldE8 + RH.Connect.E8Fold.goldE8 - 1 = 0 :=
  RH.Connect.E8Fold.goldE8_golden_vendored

/-- **Item 145: `214 = 2·107`.** -/
theorem depth_214 : (214 : ℕ) = 2 * 107 ∧ (25 / 27 : ℚ) = (25 / 21) * (21 / 27) := RH.ThesisCh4.Phi.i144

end RH.ThesisCh6.Wires3
