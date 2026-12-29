import Vendor.Whole.Dec28.DensityFabric.DeepCentre
import Vendor.Whole.Dec28.DensityFabric.MertensThird

/-!
# Mertens' product discharged: at the centre only the deep form is left

Tom, 2026-12-28: "Prove Mertens".

`DeepCentre.lean` stated Mertens' product as the named hypothesis `MertensProduct`. It is proved here from Mertens' third theorem
(`RH.MertensProd.mertens_product_nat`, `MertensThird.lean`), so the truncated product of a curve's densities at the centre falls like
`(log x)^{−(rank+1)}` under the deep form alone.

* **`mertensProduct_holds`**: `MertensProduct`.
* **`density_centre_asymptotic_deep`**, **`density_centre_exponent_deep`**: the asymptotic and the exponent under `DeepRHCentre` only.
* **`curve_density_centre_deep`**: for every elliptic curve over ℚ, the order `rank + 1` of the continuation and, under the deep form
  with exponent the rank, the truncated product's `e^{−γ}/C · (log x)^{−(rank+1)}`.

**What it teaches.** The `+1` at the centre, Mertens' `(log x)^{−1}` for the condensate fractions `1 − 1/p`, is now a theorem in the
tree: the photon's part of the product needs no hypothesis. What is left for the truncated product is the curve's part, the deep form
at the centre.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology

/-- **Mertens' product theorem**, the named hypothesis of `DeepCentre.lean`, proved. -/
theorem mertensProduct_holds : MertensProduct := by
  unfold MertensProduct
  refine RH.MertensProd.mertens_product_nat.congr fun x => ?_
  unfold mertensProduct primesUpTo
  congr 2
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
  exact and_congr_left fun _ => by omega

/-- **Under the deep form alone** the truncated product of the densities at the centre falls like `(log x)^{−(r+1)}`. -/
theorem density_centre_asymptotic_deep {c : ℕ → ℝ} (hc : ∀ p, |c p| ≤ 2) {r : ℕ} {C : ℝ} (hD : DeepRHCentre c r C) :
    Tendsto (fun x : ℕ => densityCentreProduct c x * Real.log x ^ (r + 1)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / C)) :=
  density_centre_asymptotic hc hD mertensProduct_holds

theorem density_centre_exponent_deep {c : ℕ → ℝ} (hc : ∀ p, |c p| ≤ 2) {r : ℕ} {C : ℝ} (hD : DeepRHCentre c r C) :
    Tendsto (fun x : ℕ => Real.log (densityCentreProduct c x) / Real.log (Real.log x)) atTop (𝓝 (-((r : ℝ) + 1))) :=
  density_centre_exponent hc hD mertensProduct_holds

/-- **For every elliptic curve over ℚ, under the deep form at the centre alone**, the truncated product of its densities at the
centre falls like `e^{−γ}/C · (log x)^{−(rank + 1)}`, the order of the continuation. -/
theorem curve_density_centre_deep (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), (∀ p, |c p| ≤ 2) ∧
      meromorphicOrderAt (densityL (RH.DensityFunctional.curveL E) G) 1 =
        ((((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) ∧
      ∀ C : ℝ, DeepRHCentre (onNat c) (Module.finrank ℤ E.toAffine.Point) C →
        Tendsto (fun x : ℕ => densityCentreProduct (onNat c) x * Real.log x ^ (Module.finrank ℤ E.toAffine.Point + 1))
          atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / C)) ∧
        Tendsto (fun x : ℕ => Real.log (densityCentreProduct (onNat c) x) / Real.log (Real.log x)) atTop
          (𝓝 (-(((Module.finrank ℤ E.toAffine.Point : ℕ) : ℝ) + 1))) := by
  obtain ⟨c, G, hc, -, hord, h⟩ := curve_density_centre E
  exact ⟨c, G, hc, hord, fun C hD => h C hD mertensProduct_holds⟩

end RH.DensityFabric
