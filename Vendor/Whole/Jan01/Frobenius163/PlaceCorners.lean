import Vendor.Whole.Dec22.HartnollAdelic.FluxCornerSupersingular
import Vendor.Whole.Jan01.Frobenius163.PlaceSteps

/-!
# Deuring on the steps: the place that enters across a cousin pair is the corner `j = 0`

Tom, 2027-01-01: "apply duering", "it is" (in the tree).

Deuring's criterion at the two corners with complex multiplication is proved in the tree:
* `RH.BilliardBound.flux_hasse_eq_zero_iff`: the flux corner `y² = x³ + 1` (`j = 0`, CM by `ℤ[ζ₃]`) is supersingular at a prime
  `ℓ ≥ 5` exactly when `ℓ ≡ 2 mod 3`;
* `RH.BilliardBound.schwarzschild_hasse_eq_zero_iff`: the Schwarzschild epoch `y² = x³ − x` (`j = 1728`, CM by `ℤ[i]`) is
  supersingular at an odd prime `ℓ` exactly when `ℓ ≡ 3 mod 4`;
(and their ideal forms, inert in `ℚ(ζ₃)` and `ℚ(i)`, `RH.EisensteinTorus.flux_supersingular_iff_inertiaDegIn`,
`schwarzschild_supersingular_iff_inertiaDegIn`).

Here they are put into the count of `PlaceSteps.lean`:

* **`ssCount_corners`**: `ssCountFormula 1 q = (q − 1)/12 + ½·[j = 1728 supersingular at q] + ⅔·[j = 0 supersingular at q]`:
  the two correction terms of the count are exactly the two corners, read by their Hasse invariants.
* **`cousin_corners`**: across a cousin pair `p, p + 4` (`p ≥ 5`), the corner `j = 0` is ordinary at `p` and supersingular at
  `p + 4`, and the corner `j = 1728` is supersingular at both or at neither. So the one more place of `cousin_step` is the mass
  `⅓` and the corner `j = 0` entering, `⅔`.
* **`twin_corners`**: across a twin pair `p, p + 2` (`p ≥ 5`), the corner `j = 0` is supersingular at `p` and ordinary at
  `p + 2`, and the corner `j = 1728` is supersingular at exactly one of the two.

**What it teaches.** Deuring reads the steps: the gap `4` carries the hexagonal corner into the supersingular locus, the gap
`2` carries it out and moves the square corner across.

**What it is not.** Which place of the shtuka is the corner: the count of `ssPlaces` sees the corners through their weights
`2` and `3`, not by name. A count of pairs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Frobenius163

open ModularCurve RH.BilliardBound RH.FreyStitch

open Classical in
/-- **The count by the two corners.** The `½` and the `⅔` of the supersingular count are the corners `j = 1728` and `j = 0`,
by Deuring's criterion. -/
theorem ssCount_corners (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) :
    ssCountFormula 1 q = ((q : ℚ) - 1) / 12
      + (if WeierstrassCurve.hasseInvariant q (freyAB (1 : ZMod q) 1) = 0 then 1 / 2 else 0)
      + (if WeierstrassCurve.hasseInvariant q (fluxCurve (ZMod q)) = 0 then 2 / 3 else 0) := by
  have h1 := schwarzschild_hasse_eq_zero_iff (ℓ := q) (by omega)
  have h2 := flux_hasse_eq_zero_iff (ℓ := q) hq
  rw [ssCount_prime q hq]
  simp only [h1, h2]

/-- **Across a cousin pair the corner `j = 0` enters**; the corner `j = 1728` stays as it was. -/
theorem cousin_corners {p : ℕ} (hp : p.Prime) (hq : (p + 4).Prime) (h5 : 5 ≤ p) :
    (WeierstrassCurve.hasseInvariant p (fluxCurve (ZMod p)) ≠ 0 ∧ WeierstrassCurve.hasseInvariant (p + 4) (fluxCurve (ZMod (p + 4))) = 0) ∧
    (WeierstrassCurve.hasseInvariant p (freyAB (1 : ZMod p) 1) = 0 ↔ WeierstrassCurve.hasseInvariant (p + 4) (freyAB (1 : ZMod (p + 4)) 1) = 0) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hp3 : p % 3 ≠ 0 := by
    intro h0; have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hq3 : (p + 4) % 3 ≠ 0 := by
    intro h0; have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  simp only [ne_eq]
  rw [flux_hasse_eq_zero_iff (ℓ := p) h5, flux_hasse_eq_zero_iff (ℓ := p + 4) (by omega),
    schwarzschild_hasse_eq_zero_iff (ℓ := p) (by omega), schwarzschild_hasse_eq_zero_iff (ℓ := p + 4) (by omega)]
  omega

/-- **Across a twin pair the corner `j = 0` leaves, and the corner `j = 1728` is supersingular at exactly one of the two.** -/
theorem twin_corners {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 ≤ p) :
    (WeierstrassCurve.hasseInvariant p (fluxCurve (ZMod p)) = 0 ∧ WeierstrassCurve.hasseInvariant (p + 2) (fluxCurve (ZMod (p + 2))) ≠ 0) ∧
    (WeierstrassCurve.hasseInvariant p (freyAB (1 : ZMod p) 1) = 0 ↔ ¬ WeierstrassCurve.hasseInvariant (p + 2) (freyAB (1 : ZMod (p + 2)) 1) = 0) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hp3 : p % 3 ≠ 0 := by
    intro h0; have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hq3 : (p + 2) % 3 ≠ 0 := by
    intro h0; have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  simp only [ne_eq]
  rw [flux_hasse_eq_zero_iff (ℓ := p) h5, flux_hasse_eq_zero_iff (ℓ := p + 2) (by omega),
    schwarzschild_hasse_eq_zero_iff (ℓ := p) (by omega), schwarzschild_hasse_eq_zero_iff (ℓ := p + 2) (by omega)]
  omega

end RH.Frobenius163

#print axioms RH.Frobenius163.ssCount_corners
#print axioms RH.Frobenius163.cousin_corners
#print axioms RH.Frobenius163.twin_corners
