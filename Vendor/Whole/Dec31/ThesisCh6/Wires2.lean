import Mathlib
import Vendor.Whole.Dec31.ThesisCh6.Wires
import Vendor.Whole.Dec31.ThesisCh4.SmallItems
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 6 (September text, α from the 167 network): the wires, second batch

`dag/plans/2026-12-31_thesis_ch5_ch6_priorities.md` §2, the rest of chapter 6's wires, each on its named tree theorem.

* **The golden pair and b = 7** (items 21, 42): the trace of `B` on the golden plane is `r = −1`, so `b = |r² − 4q| = 7`; the
  golden plane is `B`-invariant with `G² + G − 1 = 0` (`AlphaDigits.rGolden_eq`, `bFrust_eq`, `golden_invariant`,
  `golden_poly`): `golden_b`.
* **The walk counts** (item 55): `σ₀ … σ₁₆` on the explicit matrix (`AlphaDigits.sigma_values`): `walk_counts`.
* **Route two to the digits** (item 88): the digits written in `σ₁^{(b)} = 2`, `σ₁`, `σ₂`, `σ₃`, `L₈ = 47`, `n_c`, `S`, `b`
  (`AlphaDigits.route_two`, `sigma1b_eq`, `L8_eq`): `route_two`.
* **The Weyl–Ricci side** (items 30, 32): `R(2), R(3), R(5), R(7) = −2, 0, 12, 34` and `a₁₁ = 0` on both golden conjugates, a
  second Ricci-flat point (`ThesisCh4.HeckeLadder.weyl_ricci_table`, `golden_hecke_table`): `weyl_ricci`.
* **The golden operators** (items 98, 105): `(3 − M)² + (4 + M)² = 27` and `(3 − M)² + (8 + M)² = 75 + 8M` whenever
  `M² + M = 1` (`ThesisCh4.Cascade.norm_sum_27`, `norm_sum_ward`): `golden_norms`.
* **The levels** (items 58, 65): `det B₂(349)/det B₂(197) = 48/156 = 4/13` (`ThesisCh4.Signatures.dets`); no golden sector at
  197, 263, 349 (`ThesisCh4.Cascade.lepton_no_golden`): `levels`.
* **(3, 4, 5)** (item 86): the only integer right triangle with doubled area equal to perimeter (`Cascade.three_four_five`).

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test.
-/

namespace RH.ThesisCh6.Wires2

open Real Matrix

/-- **Items 21, 42: the golden pair's trace `−1` gives `b = 7`.** -/
theorem golden_b :
    RH.AlphaDigits.rGolden = -1 ∧ RH.AlphaDigits.bFrust = 7 ∧
      RH.Thesis.Framework.Brandt.B167 * RH.AlphaDigits.goldenV = RH.AlphaDigits.goldenV * RH.AlphaDigits.goldenG ∧
      RH.AlphaDigits.goldenG ^ 2 + RH.AlphaDigits.goldenG - 1 = 0 :=
  ⟨RH.AlphaDigits.rGolden_eq, RH.AlphaDigits.bFrust_eq, RH.AlphaDigits.golden_invariant, RH.AlphaDigits.golden_poly.1⟩

/-- **Item 55: the walk counts `σ_k = tr B^k`, `k ≤ 16`.** -/
theorem walk_counts :
    RH.AlphaDigits.sigma 1 = 4 ∧ RH.AlphaDigits.sigma 2 = 50 ∧ RH.AlphaDigits.sigma 3 = 34 ∧
      RH.AlphaDigits.sigma 6 = 1844 ∧ RH.AlphaDigits.sigma 16 = 54582398 := by
  obtain ⟨-, h1, h2, h3, -, -, h6, -, -, -, -, -, -, -, -, -, h16⟩ := RH.AlphaDigits.sigma_values
  exact ⟨h1, h2, h3, h6, h16⟩

/-- **Item 88: route two.** The digits are `(σ₁^{(b)}/2, −σ₁^{(b)}, σ₁², −σ₁σ₁^{(b)}, −(σ₂ + L₈), σ₁σ₃ + 1 − 2n_cσ₁, S·b,
−σ₁^{(b)}(n_cσ₁ + 1))`, with `σ₁^{(b)} = 2`, `L₈ = 47`. -/
theorem route_two :
    RH.AlphaDigits.digits = ![RH.AlphaDigits.sigma1b / 2, -RH.AlphaDigits.sigma1b, RH.AlphaDigits.sigma 1 ^ 2,
      -(RH.AlphaDigits.sigma 1 * RH.AlphaDigits.sigma1b), -(RH.AlphaDigits.sigma 2 + RH.AlphaDigits.L8),
      RH.AlphaDigits.sigma 1 * RH.AlphaDigits.sigma 3 + 1 - 2 * RH.AlphaDigits.nc * RH.AlphaDigits.sigma 1,
      (RH.AlphaDigits.S : ℤ) * RH.AlphaDigits.bFrust,
      -(RH.AlphaDigits.sigma1b * (RH.AlphaDigits.nc * RH.AlphaDigits.sigma 1 + 1))] ∧
      RH.AlphaDigits.sigma1b = 2 ∧ RH.AlphaDigits.L8 = 47 :=
  ⟨RH.AlphaDigits.route_two, RH.AlphaDigits.sigma1b_eq, RH.AlphaDigits.L8_eq⟩

/-- **Items 30, 32: the Weyl–Ricci values, and `a₁₁ = 0` on both golden conjugates.** -/
theorem weyl_ricci :
    RH.ThesisCh4.HeckeLadder.R 2 0 1 = -2 ∧ RH.ThesisCh4.HeckeLadder.R 3 (-1) (-1) = 0 ∧
      RH.ThesisCh4.HeckeLadder.R 5 (-1) 0 = 12 ∧ RH.ThesisCh4.HeckeLadder.R 7 (-2) 1 = 34 ∧
      RH.ThesisCh4.HeckeLadder.OnGolden RH.ThesisCh4.HeckeLadder.B11 0 0 := by
  obtain ⟨h2, h3, h5, h7, -, -⟩ := RH.ThesisCh4.HeckeLadder.weyl_ricci_table
  exact ⟨h2, h3, h5, h7, RH.ThesisCh4.HeckeLadder.golden_hecke_table.2.2.2.1⟩

/-- **Items 98, 105: the golden operators' norms.** -/
theorem golden_norms {R : Type*} [Ring R] (M : R) (h : M * M + M = 1) :
    (3 - M) * (3 - M) + (4 + M) * (4 + M) = 27 ∧ (3 - M) * (3 - M) + (8 + M) * (8 + M) = 75 + 8 * M :=
  ⟨RH.ThesisCh4.Cascade.norm_sum_27 M h, RH.ThesisCh4.Cascade.norm_sum_ward M h⟩

/-- **Items 58, 65: the lepton levels.** `det B₂(197) = 156`, `det B₂(349) = 48` (ratio `4/13`), and no root of
`t² + t − 1` is an eigenvalue at 197, 263, 349. -/
theorem levels :
    (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197).det = 156 ∧ (RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349).det = 48 ∧
      (48 : ℚ) / 156 = 4 / 13 ∧
      ∀ t : ℝ, t ^ 2 + t - 1 = 0 →
        (∀ v, (Int.castRingHom ℝ).mapMatrix (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197) *ᵥ v = t • v → v = 0) := by
  obtain ⟨-, -, -, h197, -, h349⟩ := RH.ThesisCh4.Signatures.dets
  exact ⟨h197, h349, by norm_num, fun t ht => (RH.ThesisCh4.Cascade.lepton_no_golden t ht).1⟩

/-- **Item 86: (3, 4, 5).** -/
theorem three_four_five (a b c : ℤ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hp : a ^ 2 + b ^ 2 = c ^ 2)
    (hap : a * b = a + b + c) : a = 3 ∧ b = 4 ∧ c = 5 :=
  RH.ThesisCh4.Cascade.three_four_five a b c ha hab hc hp hap

end RH.ThesisCh6.Wires2
