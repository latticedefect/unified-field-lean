import Vendor.Whole.Dec31.RootTriangle.DeuringLow
import Vendor.Whole.Dec28.RadiationEntropy.ExactEnergy
import Vendor.Whole.Nov01.E8Theta

/-!
# The derivation chain's Casimir `240` is E₈'s

Tom, 2026-12-31: "anything else you see search its a big document", then "Prove it".

`docs/DERIVATION_CHAIN_CLEAN.md` §4.1.6 writes the Casimir force `F/A = −π²ℏc/(240 d⁴)` and "240 = 2⁴ × 3 × 5". Its derivation there,
`240 = (5/3) · 144`, is a fit; the number is exact, and the tree has it four ways:

* **`casimir_is_zeta`**: `240 = 2/ζ(−3)`, so `π²/240 = π² ζ(−3)/2`: the Casimir coefficient is the zeta value (the tree's zero-point energy
  `RH.RadiationEntropy.scalar_zero`: `√κ/240 = √κ ζ(−3)/2`).
* **`casimir_is_e8`**: `240` is the number of roots of E₈ (`RH.Thesis.PackingE8.e8RootsDbl_card`), and the coefficient of `E₄ = 1 + 240 Σ σ₃(n) qⁿ`, E₈'s
  theta series, on the axis (`RH.RadiationEntropy.cub_eq_E4`).
* **`casimir_is_two_three_five`**: `240 = 2⁴ · 3 · 5` is the largest number dividing `p⁴ − 1` for every prime `p ∉ {2, 3, 5}`, and `2, 3, 5` are exactly
  the primes with `p − 1 ∣ 4` (`eight`).

**What it teaches.** The chain's factorisation is right for a reason it does not give: the primes of `240` are the primes at rank `8`, the ones with
`p − 1 ∣ 4`, and `240 = 2/ζ(−3)` is von Staudt at weight `4` (`B₄ = −1/30`, `30 = 2 · 3 · 5`).

**Not here.** The chain's mechanism (mode suppression between plates) and its `(5/3) · 144`.
-/

set_option autoImplicit false

namespace RH.RootTriangle

/-- **`240 = 2/ζ(−3)`, and the Casimir coefficient is `π² ζ(−3)/2`.** -/
theorem casimir_is_zeta :
    (240 : ℂ) = 2 / riemannZeta (-3) ∧ ((Real.pi : ℂ) ^ 2 / 240 = (Real.pi : ℂ) ^ 2 * riemannZeta (-3) / 2) := by
  have h := RH.ZetaLadder.riemannZeta_neg_odd_values.2.1
  rw [h]
  constructor <;> ring

/-- **`240` is E₈'s: its roots, and the coefficient of its theta series `E₄`.** -/
theorem casimir_is_e8 :
    RH.Thesis.PackingE8.e8RootsDbl.card = 240 ∧
      ∀ {y : ℝ} (hy : 0 < y), SPPort.E₄ (RH.GravityLaw.RootIILimit.Planck.axis y hy) = ((1 + 240 * RH.RadiationEntropy.cub y : ℝ) : ℂ) :=
  ⟨RH.Thesis.PackingE8.e8RootsDbl_card, fun hy => RH.RadiationEntropy.cub_eq_E4 hy⟩

/-- **`240 = 2⁴ · 3 · 5` is the number of `2, 3, 5`.** -/
theorem casimir_is_two_three_five :
    240 = 2 ^ 4 * 3 * 5 ∧
      (∀ p : ℕ, p.Prime → (p - 1 ∣ 4 ↔ p ∈ ({2, 3, 5} : Finset ℕ))) ∧
      (∀ p : ℕ, p.Prime → p ∉ ({2, 3, 5} : Finset ℕ) → 240 ∣ p ^ 4 - 1) ∧
      (∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∉ ({2, 3, 5} : Finset ℕ) → n ∣ p ^ 4 - 1) → n ∣ 240) :=
  ⟨by norm_num, eight⟩

end RH.RootTriangle
